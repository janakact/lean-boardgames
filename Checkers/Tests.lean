import Checkers.Solve
/-
  Validation of the formal rules against published perft numbers for English draughts
  (start position, captures mandatory, multi-jump = one move):
    1:7  2:49  3:302  4:1469  5:7361  6:36768  7:179740  8:845931
  Depths 1–3 are checked by the kernel (`decide`). Depths 4–6 use `native_decide`, which also
  trusts the compiler. Depths 7–8 were checked with `#eval` (≈1 min) and are not theorems here.
-/
namespace Checkers

theorem perft1 : perft 8 1 (initial 8) = 7 := by decide
theorem perft2 : perft 8 2 (initial 8) = 49 := by decide
theorem perft3 : perft 8 3 (initial 8) = 302 := by decide
theorem perft4 : perft 8 4 (initial 8) = 1469 := by native_decide
theorem perft5 : perft 8 5 (initial 8) = 7361 := by native_decide
theorem perft6 : perft 8 6 (initial 8) = 36768 := by native_decide

/-- Black man on 9 can jump a lone white man on 14, landing on 18; White then has no pieces. -/
def lonePieceCapture : Pos := { black := bit 9, white := bit 14, kings := 0, turn := .black }

theorem lonePieceCapture_win : Win 8 lonePieceCapture := win_of_solve (n := 2) (by decide)

/-- Mandatory capture: in that position the jump is the only legal move. -/
theorem lonePieceCapture_forced :
    legalMoves 8 lonePieceCapture = [⟨9, 18, bit 14⟩] := by decide

/-- A side with no pieces has lost. -/
theorem no_pieces_loss : Loss 8 { black := 0, white := bit 20, kings := 0, turn := .black } :=
  loss_of_no_moves (by decide)

end Checkers

#print axioms Checkers.perft3
#print axioms Checkers.perft6
#print axioms Checkers.lonePieceCapture_win
#print axioms Checkers.not_win_and_loss
#print axioms Checkers.solve_sound
