# lean-boardgames

Lean 4 formalization of board games, starting with checkers. See `PLAN.md` for the plan and status.

**Status:** tic-tac-toe is proved to be a draw (`TicTacToe.tictactoe_draw`, checked by the Lean
kernel alone, ~3 min). 4×4 checkers is proved to be a draw (`Checkers.small4_draw`). 8×8 checkers is stated
(`Checkers.CheckersIsDraw`) but not yet proved.

```
lake build                                            # needs elan; the toolchain is pinned in lean-toolchain
python3 -I solver/checkers_gen.py perft 8 6           # independent rules cross-check
python3 -I solver/checkers_gen.py solve 4 --lean Checkers/Small4Table.lean   # regenerate the 4×4 certificate
```

* `Checkers/Rules.lean`        N×N checkers rules (bitboards, mandatory multi-jump captures, crowning); N = 8 is English draughts
* `Checkers/Game.lean`         `Win` / `Loss` / `Draw` semantics; target statement `CheckersIsDraw`
* `Checkers/Certificate.lean`  certificate checker (win d / loss d / draw labels) with soundness proofs
* `Checkers/Solve.lean`        bounded search solver with soundness proof
* `Checkers/Small4.lean`       4×4 checkers is a draw, from the generated `Small4Table.lean`
* `Checkers/Tests.lean`        8×8 perft 1–6 matches published values; small proved positions
* `solver/checkers_gen.py`     untrusted solver: separate rules implementation, BFS + retrograde analysis, certificate output
* `TicTacToe/Basic.lean`       tic-tac-toe rules, semantics, minimax with soundness proof, draw theorem (kernel `decide`)
* `Vendor/TacitvsGeometry.lean` MIT-licensed geometry lemmas from TACITVS (geometry only, no draw proof)

Trust: `small4_draw` and `perft4`–`perft6` use `native_decide`, so they also trust the Lean compiler.
