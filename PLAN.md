# Plan: Lean proof that checkers is a draw

## 0. Findings (2026-11-29), which correct the starting assumption

**There is no existing Lean, Coq or Isabelle proof that checkers is a draw that we can download.**

* **Schaeffer et al., "Checkers Is Solved", Science 2007** (`Checkers-solved-2007.pdf`).
  * Result: 8×8 English draughts is a **draw**, but only *weakly* solved. The value of the
    start position is proved; many other positions are not solved.
  * Method: a forward proof-number / alpha-beta search (~10^14 positions) whose leaves are
    endgame databases. The databases cover every position with ≤10 pieces, 3.9×10^13 positions.
  * Artifacts: the full proof tree was *not* saved, because it would take "tens of terabytes".
    Only the top ~10^7 positions were stored. Correctness evidence is "anecdotal" (their word),
    plus internal consistency checks. No independent re-verification has been published.
  * Public data: Chinook's databases are downloadable only up to **8 pieces**
    (~4.4×10^11 positions, 2.7 GB zipped). The 9- and 10-piece databases used in the proof
    are not public.
* **TACITVS/Theorem_Prover_Formalization_of_Board_Games**, `checkers` branch, commit
  `6de56f0`, MIT licence. The README says "Checkers: exact draw, 15 Lean theorems,
  0 sorry". Its `lean4/Checkers.lean` actually proves only **board-geometry facts**:
  square numbering, diagonal-step bounds, 180° rotation. It contains no move generation,
  no game semantics and no draw theorem, so the "exact draw" is cited, not proved.
* The only formal-methods discussion found is a 2014 FOM mailing-list thread asking how
  to formalize "checkers is a draw". It was never done.

**Consequence:** "get the checkers Lean proof working" cannot mean downloading it. It means
building one. Proving the full theorem in Lean means certifying about 10^14 search positions
and roughly 10^13 database entries. That is a research-scale compute project, and it is
infeasible with the Lean kernel alone. It needs a verified checker compiled to native code
(`native_decide` / `Lean.ofReduceBool`, which adds the compiler to the trusted base) plus
regenerating the 9–10-piece databases.

## 1. Strategy: certificate checking, not proof search in Lean

Lean should *check* a certificate produced by fast external solvers, not search itself.

```
          external (untrusted, fast C/C++ / CUDA)           Lean (trusted)
  ┌──────────────────────────────────────┐   ┌────────────────────────────────────┐
  │ retrograde DB generator (≤ N pieces)  │──▶│ verified DB-consistency checker    │
  │ forward proof-tree search             │──▶│ verified proof-tree checker        │
  └──────────────────────────────────────┘   │  ⇒ theorem checkers_is_draw        │
                                              └────────────────────────────────────┘
```

The soundness theorem we prove once, by hand in Lean: *if the checker accepts certificate C,
then the start position is a draw under the formal rules.*

## 2. Phases

| # | Phase | Deliverable | Status |
|---|-------|-------------|--------|
| P0 | Toolchain | elan + Lean 4 installed, local Lake project builds | **done** |
| P1 | Vendor prior work | TACITVS geometry lemmas compiled locally (attributed copy) | **done** |
| P2 | Formal rules | `Checkers/Rules.lean`: board, men/kings, mandatory capture, multi-jumps, promotion ends the move, loss when there is no legal move | **done** |
| P3 | Rules validation | perft counts from the start position match the published values (7, 49, 302, 1469, …), checked in Lean | **done** |
| P4 | Game semantics + statement | `Checkers/Game.lean`: inductive `Win`/`Loss` (forced outcome in finitely many moves), `Draw := ¬Win ∧ ¬Loss`, and the target statement `CheckersIsDraw : Prop` | **done** |
| P5 | End-to-end proof on a small variant | **4×4 checkers is a draw**: `Checkers.small4_draw` (Checkers/Small4.lean). Python solver → 2,409-entry certificate → Lean check | **done** |
| P6 | Verified certificate checker | `Checkers/Certificate.lean`: local win d / loss d / draw conditions, soundness proved (`table_win/loss/draw`). Still to do: a streaming, compiled checker for binary certificates too large for Lean source | **core done** |
| P7 | Scale | external solver emits certificates; Lean checks endgames of growing size (2–8 pieces vs. Chinook DBs), then the 9–10-piece DBs and the forward tree | long-term, needs cluster compute and storage |
| P8 | Chess | out of scope until P7 works; chess is unsolved and many orders of magnitude larger | — |

## 2a. Results log

* 2026-11-29: rules generalized to N×N. A second, independent Python implementation matches
  perft 8×8 depths 1–6. **4×4 (2 men each): draw**, 2,409 reachable positions
  (500 win / 351 loss / 1,558 draw for the side to move), certificate checked in Lean.
* 6×6 sizing: 1.28×10^11 legal positions (per piece count: 8 → 2.6e9, 9 → 9.3e9,
  10 → 2.4e10, 11 → 4.4e10, 12 → 4.7e10). BFS from the start reaches 3×10^6 positions by
  ply 15 and roughly doubles each ply. 6×6 needs the 8×8 architecture (endgame slices +
  forward search + streaming checker), so it is the right pilot for 8×8.

* 2026-11-30: **tic-tac-toe: draw**, `TicTacToe.tictactoe_draw`. Full-tree minimax evaluated by
  the kernel (`decide +kernel`, ~3 min), with a soundness proof for the evaluator. No
  `native_decide`, no certificate file. This works because the game always ends within 9 moves.

## 2b. Phase P7 at scale: GPU cluster

The compute is large but bounded, so a GPU cluster can do it:

| Piece | Size | GPU estimate (order of magnitude) |
|---|---|---|
| ≤10-piece retrograde DBs | 3.9×10^13 positions; ~10 TB at 2 bits/pos raw, far less compressed | at 10^9–10^10 positions/s per GPU, about 1–10 GPU-hours per pass per GPU-trillion. Many passes, so days on tens of GPUs |
| Forward proof search | ~10^14 nodes in 2007 (less with today's DBs and pruning) | about a day at 10^9 nodes/s aggregate |
| Lean certificate check | one local consistency pass over every DB entry, plus the proof tree | native-compiled Lean at ~10^7 pos/s/core gives ~10^3–10^4 core-hours. Parallelizes trivially by DB slice |

Design decisions:
* **Certificates carry distance-to-win/loss, not just W/L/D.** A Win/Loss label is then
  checked locally: some successor has smaller distance with the opposite label, or all of
  them do. A Draw label is checked by "no successor is a Loss for the mover, and some
  successor is a Draw". A single Lean induction on the `Win`/`Loss` derivations proves
  such a labelling sound. This is the key P6 lemma.
* **JAX vs CUDA.** Retrograde analysis over *indexed* slices (rank index → position →
  fixed-width padded successor/predecessor lists → scatter) is regular. `vmap` over index
  ranges with uint32 bitboard ops is a reasonable JAX prototype. The forward search needs
  hash tables and variable branching, which JAX handles poorly, so CUDA/C++ is the safer
  choice there. Plan: prototype the DB generator in JAX on 2–6 pieces, validate it against
  Chinook's public ≤8-piece DBs, then decide whether to port hot loops to CUDA.
* The solver stays untrusted. Only the Lean checker (P6) and the rules (P2, validated
  by perft) are trusted.

## 3. Trust base, stated explicitly

* P2–P5 kernel proofs (`decide`) trust only Lean's kernel.
* Large computations (P3 deeper perft, P6–P7) use `native_decide`, which also trusts the
  Lean compiler and runtime. `#print axioms` shows `Lean.ofReduceBool` for these.
* Rule fidelity is a modelling assumption. P3's perft cross-check against independent
  engines is the main evidence that the formal rules are English draughts.

## 4. Sources

* Schaeffer et al., Science 317 (2007): https://www.cs.cornell.edu/courses/cs6700/2013sp/readings/06-b-Checkers-Solved-Science-2007.pdf
* Chinook endgame databases: http://webdocs.cs.ualberta.ca/~chinook/databases/
* TACITVS repo: https://github.com/TACITVS/Theorem_Prover_Formalization_of_Board_Games (branch `checkers`)
* FOM thread: https://cs.nyu.edu/pipermail/fom/2014-August/018057.html
