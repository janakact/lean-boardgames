/-
  Tic-tac-toe is a draw: a proof checked by the Lean kernel, with no generated table.

  The game always ends within 9 moves, so a plain minimax over the whole game tree is enough.
  `val` is an untrusted-style evaluator that returns `some 1` (win for the side to move),
  `some (-1)` (loss), `some 0` (draw) or `none` (not determined, e.g. out of fuel).
  `val_sound` proves every `some` answer correct, so `decide` on `val 10 initial = some 0`
  yields the theorem. The trusted base is the Lean kernel only.

  Board squares 0..8, row-major:  0 1 2 / 3 4 5 / 6 7 8.  X moves first.
-/
namespace TicTacToe

structure Pos where
  x : Nat          -- bitmask of X marks
  o : Nat          -- bitmask of O marks
  xToMove : Bool
  deriving DecidableEq, Repr

def bit (i : Nat) : Nat := 1 <<< i
def has (m i : Nat) : Bool := (m >>> i) % 2 == 1

/-- The 8 winning lines as bitmasks: 3 rows, 3 columns, 2 diagonals. -/
def lines : List Nat := [7, 56, 448, 73, 146, 292, 273, 84]

def hasLine (m : Nat) : Bool := lines.any fun l => m &&& l == l

/-- The player who just moved (the side *not* to move) has completed a line. -/
def oppWon (p : Pos) : Bool := hasLine (if p.xToMove then p.o else p.x)

def empties (p : Pos) : List Nat := (List.range 9).filter fun i => !has (p.x ||| p.o) i

def place (p : Pos) (i : Nat) : Pos :=
  if p.xToMove then { x := p.x ||| bit i, o := p.o, xToMove := false }
  else { x := p.x, o := p.o ||| bit i, xToMove := true }

/-- Legal successor positions; none once the game is over. -/
def succ (p : Pos) : List Pos := if oppWon p then [] else (empties p).map (place p)

def initial : Pos := { x := 0, o := 0, xToMove := true }

/-! ### Game-theoretic semantics -/

mutual
/-- The side to move can force a win. -/
inductive Win : Pos → Prop
  | move {p q : Pos} : q ∈ succ p → Loss q → Win p
/-- The side to move loses against best play: the opponent has already made a line,
    or every move leads to a position that is a win for the opponent. -/
inductive Loss : Pos → Prop
  | lost {p : Pos} : oppWon p = true → Loss p
  | allMoves {p : Pos} : succ p ≠ [] → (∀ q ∈ succ p, Win q) → Loss p
end

/-- Neither side can force a win. A full board with no line is a draw, since it is neither. -/
def Draw (p : Pos) : Prop := ¬ Win p ∧ ¬ Loss p

theorem succ_of_oppWon {p : Pos} (h : oppWon p = true) : succ p = [] := by
  simp [succ, h]

theorem not_win_and_loss {p : Pos} (hw : Win p) : Loss p → False := by
  induction hw using Win.rec (motive_2 := fun p _ => Win p → False) with
  | move hq _ ih =>
    intro hL
    cases hL with
    | lost h => simp [succ_of_oppWon h] at hq
    | allMoves _ h => exact ih (h _ hq)
  | lost h =>
    rename_i hW
    cases hW with
    | move hq _ => simp [succ_of_oppWon h] at hq
  | allMoves _ _ ih =>
    rename_i hW
    cases hW with
    | move hq hl => exact ih _ hq hl

/-! ### Minimax evaluator and its soundness -/

def val : Nat → Pos → Option Int
  | 0, _ => none
  | n + 1, p =>
    if oppWon p then some (-1)
    else if (succ p).isEmpty then some 0
    else
      let vs := (succ p).map (val n)
      if vs.any (· == some (-1)) then some 1
      else if vs.all (· == some 1) then some (-1)
      else if vs.all (fun v => v == some 1 || v == some 0) then some 0
      else none

theorem val_sound : ∀ (n : Nat) (p : Pos),
    (val n p = some 1 → Win p) ∧ (val n p = some (-1) → Loss p) ∧ (val n p = some 0 → Draw p)
  | 0, p => by simp [val]
  | n + 1, p => by
    have ih := fun q => val_sound n q
    simp only [val]
    split
    · next hw => exact ⟨by simp, fun _ => Loss.lost hw, by simp⟩
    · next hw =>
      split
      · next he =>
        have he' : succ p = [] := List.isEmpty_iff.mp he
        refine ⟨by simp, by simp, fun _ => ⟨?_, ?_⟩⟩
        · rintro ⟨hq, _⟩
          simp [he'] at hq
        · intro hl
          cases hl with
          | lost h => exact hw h
          | allMoves hne _ => exact hne he'
      · next hne =>
        have hne' : succ p ≠ [] := fun h => hne (List.isEmpty_iff.mpr h)
        split
        · next hany =>
          refine ⟨fun _ => ?_, by simp, by simp⟩
          simp only [List.any_eq_true, List.mem_map, beq_iff_eq] at hany
          obtain ⟨_, ⟨q, hq, rfl⟩, hv⟩ := hany
          exact Win.move hq ((ih q).2.1 hv)
        · next hany =>
          split
          · next hall =>
            refine ⟨by simp, fun _ => ?_, by simp⟩
            simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at hall
            exact Loss.allMoves hne' fun q hq => (ih q).1 (hall _ ⟨q, hq, rfl⟩)
          · next hall1 =>
            split
            · next hall10 =>
              refine ⟨by simp, by simp, fun _ => ⟨?_, ?_⟩⟩
              · intro hW
                cases hW with
                | move hq hl =>
                  rename_i q
                  simp only [List.all_eq_true, List.mem_map, Bool.or_eq_true, beq_iff_eq]
                    at hall10
                  rcases hall10 _ ⟨q, hq, rfl⟩ with h1 | h0
                  · exact not_win_and_loss ((ih q).1 h1) hl
                  · exact ((ih q).2.2 h0).2 hl
              · intro hL
                cases hL with
                | lost h => exact hw h
                | allMoves _ hW =>
                  simp only [Bool.not_eq_true, List.all_eq_false, List.mem_map] at hall1
                  obtain ⟨_, ⟨q, hq, rfl⟩, hq1⟩ := hall1
                  simp only [List.all_eq_true, List.mem_map, Bool.or_eq_true, beq_iff_eq]
                    at hall10
                  rcases hall10 _ ⟨q, hq, rfl⟩ with h1 | h0
                  · simp [h1] at hq1
                  · exact ((ih q).2.2 h0).1 (hW q hq)
            · exact ⟨by simp, by simp, by simp⟩

/-! ### The result -/

/-- The minimax value of the empty board, computed by the kernel (no `native_decide`). -/
theorem val_initial : val 10 initial = some 0 := by decide +kernel

/-- **Tic-tac-toe is a draw**: neither player can force a win from the empty board. -/
theorem tictactoe_draw : Draw initial := (val_sound 10 initial).2.2 val_initial

end TicTacToe

#print axioms TicTacToe.tictactoe_draw
