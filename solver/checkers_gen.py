"""Untrusted certificate generator for N×N checkers (N = 4, 6, 8).

This is an implementation independent of the Lean one (same rules, see Checkers/Rules.lean;
same square numbering). Pipeline:
  1. enumerate every position reachable from the start (BFS);
  2. build a padded successor matrix;
  3. retrograde analysis (numpy, or JAX on GPU with --jax) -> win d / loss d / draw;
  4. write a certificate: a Lean source table (small boards) or a binary file (large boards).

Nothing here is trusted: Lean re-checks every label locally (Checkers/Certificate.lean).

Usage:
  python -I solver/checkers_gen.py perft 8 6
  python -I solver/checkers_gen.py solve 4 --lean Checkers/Small4Table.lean
  python -I solver/checkers_gen.py solve 6 --bin OUT.bin [--jax]
"""
from __future__ import annotations

import argparse
import struct
import sys
import time

import numpy as np

# Directions: (up, right). up = rank + 1 (Black's forward direction).
DIRS = [(True, False), (True, True), (False, False), (False, True)]


class Rules:
    def __init__(self, n: int):
        assert n % 2 == 0 and n >= 4
        self.n, self.w, self.s = n, n // 2, n * n // 2
        self.nbr = [[self._nbr(sq, u, r) for (u, r) in DIRS] for sq in range(self.s)]
        k = (n - 2) // 2 * self.w
        self.initial = ((1 << k) - 1, ((1 << k) - 1) << (self.s - k), 0, 0)

    def rank(self, sq):
        return sq // self.w

    def col(self, sq):
        r = self.rank(sq)
        return 2 * (sq % self.w) + (1 if r % 2 == 0 else 0)

    def _nbr(self, sq, up, right):
        r, c, n = self.rank(sq), self.col(sq), self.n
        if (up and r == n - 1) or (not up and r == 0) or (right and c == n - 1) or (not right and c == 0):
            return -1
        r2 = r + 1 if up else r - 1
        c2 = c + 1 if right else c - 1
        return r2 * self.w + c2 // 2

    # position = (black, white, kings, turn) with turn 0 = Black, 1 = White
    def moves(self, pos):
        black, white, kings, turn = pos
        own, foe = (black, white) if turn == 0 else (white, black)
        occ = black | white
        promo = self.n - 1 if turn == 0 else 0
        fwd = [0, 1] if turn == 0 else [2, 3]
        jumps = []
        for sq in range(self.s):
            if not (own >> sq) & 1:
                continue
            king = (kings >> sq) & 1
            dirs = range(4) if king else fwd
            occ0 = occ & ~(1 << sq)

            def dfs(cur, caps):
                found = False
                for d in dirs:
                    mid = self.nbr[cur][d]
                    if mid < 0 or not (foe >> mid) & 1 or (caps >> mid) & 1:
                        continue
                    land = self.nbr[mid][d]
                    if land < 0 or (occ0 >> land) & 1:
                        continue
                    found = True
                    caps2 = caps | (1 << mid)
                    if not king and self.rank(land) == promo:
                        jumps.append((sq, land, caps2))
                    elif not dfs(land, caps2):
                        jumps.append((sq, land, caps2))
                return found

            dfs(sq, 0)
        if jumps:
            return list(dict.fromkeys(jumps))  # dedupe, keep order
        steps = []
        for sq in range(self.s):
            if not (own >> sq) & 1:
                continue
            dirs = range(4) if (kings >> sq) & 1 else fwd
            for d in dirs:
                t = self.nbr[sq][d]
                if t >= 0 and not (occ >> t) & 1:
                    steps.append((sq, t, 0))
        return steps

    def play(self, pos, mv):
        black, white, kings, turn = pos
        src, dst, caps = mv
        own, foe = (black, white) if turn == 0 else (white, black)
        was_king = (kings >> src) & 1
        promo = self.n - 1 if turn == 0 else 0
        own = (own & ~(1 << src)) | (1 << dst)
        foe &= ~caps
        kings &= ~(1 << src) & ~caps
        if was_king or self.rank(dst) == promo:
            kings |= 1 << dst
        if turn == 0:
            return (own, foe, kings, 1)
        return (foe, own, kings, 0)

    def successors(self, pos):
        return [self.play(pos, m) for m in self.moves(pos)]

    def key(self, pos):
        b, w, k, t = pos
        s = self.s
        return b | (w << s) | (k << 2 * s) | (t << 3 * s)

    def unkey(self, key):
        s, m = self.s, (1 << self.s) - 1
        return (key & m, (key >> s) & m, (key >> 2 * s) & m, key >> 3 * s)


def perft(rules, pos, depth):
    if depth == 0:
        return 1
    return sum(perft(rules, q, depth - 1) for q in rules.successors(pos))


def enumerate_reachable(rules):
    start = rules.initial
    index = {start: 0}
    order = [start]
    succ = []
    i = 0
    t0 = time.time()
    while i < len(order):
        p = order[i]
        row = []
        for q in rules.successors(p):
            j = index.get(q)
            if j is None:
                j = len(order)
                index[q] = j
                order.append(q)
            row.append(j)
        succ.append(row)
        i += 1
        if i % 1_000_000 == 0:
            print(f"  expanded {i:,} / seen {len(order):,}  ({time.time()-t0:.0f}s)", file=sys.stderr)
    maxb = max((len(r) for r in succ), default=0)
    mat = np.full((len(order), max(maxb, 1)), -1, dtype=np.int64)
    for i, r in enumerate(succ):
        mat[i, : len(r)] = r
    return order, mat


def retrograde_numpy(mat):
    """status: 0 = unknown/draw, 1 = win, 2 = loss (for the side to move). dist = iteration."""
    n = mat.shape[0]
    valid = mat >= 0
    safe = np.where(valid, mat, 0)
    status = np.zeros(n, dtype=np.int8)
    dist = np.zeros(n, dtype=np.int32)
    it = 0
    while True:
        s = status[safe]
        any_loss = np.any(valid & (s == 2), axis=1)
        all_win = np.all(~valid | (s == 1), axis=1)
        unk = status == 0
        new_win = unk & any_loss
        new_loss = unk & all_win & ~any_loss
        if not new_win.any() and not new_loss.any():
            break
        status[new_win] = 1
        status[new_loss] = 2
        dist[new_win | new_loss] = it
        it += 1
    return status, dist, it


def retrograde_jax(mat):
    import jax
    import jax.numpy as jnp

    print(f"  jax devices: {jax.devices()}", file=sys.stderr)
    m = jnp.asarray(mat, dtype=jnp.int32)
    valid = m >= 0
    safe = jnp.where(valid, m, 0)

    @jax.jit
    def step(state):
        status, dist, it, _ = state
        s = status[safe]
        any_loss = jnp.any(valid & (s == 2), axis=1)
        all_win = jnp.all(~valid | (s == 1), axis=1)
        unk = status == 0
        new_win = unk & any_loss
        new_loss = unk & all_win & ~any_loss
        changed = jnp.any(new_win | new_loss)
        status = jnp.where(new_win, 1, jnp.where(new_loss, 2, status)).astype(jnp.int8)
        dist = jnp.where(new_win | new_loss, it, dist)
        return status, dist, it + 1, changed

    state = (jnp.zeros(mat.shape[0], jnp.int8), jnp.zeros(mat.shape[0], jnp.int32), jnp.int32(0), jnp.bool_(True))
    state = jax.lax.while_loop(lambda st: st[3], step, state)
    status, dist, it, _ = state
    return np.asarray(status), np.asarray(dist), int(it) - 1


def label_lean(status, dist, i):
    if status[i] == 1:
        return f".win {dist[i]}"
    if status[i] == 2:
        return f".loss {dist[i]}"
    return ".draw"


def write_lean(path, n, order, status, dist):
    name = f"table{n}"
    with open(path, "w") as f:
        f.write("import Checkers.Certificate\n")
        f.write(f"/- GENERATED by solver/checkers_gen.py: untrusted certificate for {n}x{n} checkers,\n")
        f.write(f"   {len(order)} positions reachable from the start. Checked in Checkers/Small{n}.lean. -/\n")
        f.write("namespace Checkers\n\n")
        f.write(f"set_option maxRecDepth 1000000 in\ndef {name} : List (Pos × Label) := [\n")
        rows = []
        for i, (b, w, k, t) in enumerate(order):
            col = ".black" if t == 0 else ".white"
            rows.append(f"  (⟨{b}, {w}, {k}, {col}⟩, {label_lean(status, dist, i)})")
        f.write(",\n".join(rows))
        f.write("]\n\nend Checkers\n")


BIN_MAGIC = b"CKCERT1\0"


def write_bin(path, rules, order, status, dist):
    """Header: magic, N (u32), count (u64). Records: key (u64), status (u8), dist (u32).
    status: 0 = draw, 1 = win, 2 = loss. Record 0 is the start position."""
    keys = np.fromiter((rules.key(p) for p in order), dtype=np.uint64, count=len(order))
    rec = np.zeros(len(order), dtype=np.dtype([("key", "<u8"), ("st", "u1"), ("d", "<u4")]))
    rec["key"], rec["st"], rec["d"] = keys, status, dist
    with open(path, "wb") as f:
        f.write(BIN_MAGIC + struct.pack("<IQ", rules.n, len(order)))
        f.write(rec.tobytes())


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p1 = sub.add_parser("perft")
    p1.add_argument("n", type=int)
    p1.add_argument("depth", type=int)
    p2 = sub.add_parser("solve")
    p2.add_argument("n", type=int)
    p2.add_argument("--lean")
    p2.add_argument("--bin")
    p2.add_argument("--jax", action="store_true")
    a = ap.parse_args()
    rules = Rules(a.n)
    if a.cmd == "perft":
        print([perft(rules, rules.initial, d) for d in range(a.depth + 1)])
        return
    t0 = time.time()
    order, mat = enumerate_reachable(rules)
    print(f"reachable positions: {len(order):,}  max branching: {mat.shape[1]}  ({time.time()-t0:.1f}s)")
    t1 = time.time()
    status, dist, iters = (retrograde_jax if a.jax else retrograde_numpy)(mat)
    names = {0: "draw", 1: "win", 2: "loss"}
    counts = {names[v]: int((status == v).sum()) for v in (0, 1, 2)}
    print(f"retrograde: {iters} iterations ({time.time()-t1:.1f}s); counts {counts}")
    print(f"START POSITION ({a.n}x{a.n}, Black to move): {names[int(status[0])]}"
          + (f" in {dist[0]} plies" if status[0] else ""))
    if a.lean:
        write_lean(a.lean, a.n, order, status, dist)
        print(f"wrote {a.lean}")
    if a.bin:
        write_bin(a.bin, rules, order, status, dist)
        print(f"wrote {a.bin}")


if __name__ == "__main__":
    main()
