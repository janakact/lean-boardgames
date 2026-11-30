import Checkers.Rules
/-
  Game-theoretic semantics (for board size N).

  `Win N p`  : the side to move in `p` can force a win in finitely many moves.
  `Loss N p` : whatever the side to move does, the opponent can force a win.
               (No legal move gives `Loss` vacuously, which is the rule "no move = loss".)
  `Draw N p` : neither. Infinite play counts as a draw, which is the sense in which
               Schaeffer et al. (2007) proved checkers is a draw.
-/
namespace Checkers

mutual
inductive Win (N : Nat) : Pos → Prop
  | move {p q : Pos} : q ∈ successors N p → Loss N q → Win N p
inductive Loss (N : Nat) : Pos → Prop
  | allMoves {p : Pos} : (∀ q ∈ successors N p, Win N q) → Loss N p
end

def Draw (N : Nat) (p : Pos) : Prop := ¬ Win N p ∧ ¬ Loss N p

/-- **The target theorem** (Schaeffer et al., Science 2007). Stated here, not yet proved. -/
def CheckersIsDraw : Prop := Draw 8 (initial 8)

theorem not_win_and_loss {N : Nat} {p : Pos} (hw : Win N p) : Loss N p → False := by
  induction hw using Win.rec (motive_2 := fun p _ => Win N p → False) with
  | move hq _ ih =>
    intro hL
    cases hL with
    | allMoves h => exact ih (h _ hq)
  | allMoves _ ih =>
    rename_i hW
    cases hW with
    | move hq hl => exact ih _ hq hl

theorem loss_of_no_moves {N : Nat} {p : Pos} (h : successors N p = []) : Loss N p :=
  Loss.allMoves (by simp [h])

end Checkers
