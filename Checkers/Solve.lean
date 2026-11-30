import Checkers.Game
/-
  A depth-bounded solver together with a soundness proof: an untrusted computation whose
  result is turned into a theorem by a lemma proved once.
-/
namespace Checkers

/-- `some true` = side to move wins, `some false` = side to move loses,
    `none` = not decided within `n` plies. -/
def solve (N : Nat) : Nat → Pos → Option Bool
  | 0, _ => none
  | n + 1, p =>
    let rs := (successors N p).map (solve N n)
    if rs.any (· == some false) then some true
    else if rs.all (· == some true) then some false
    else none

theorem solve_sound (N : Nat) : ∀ (n : Nat) (p : Pos),
    (solve N n p = some true → Win N p) ∧ (solve N n p = some false → Loss N p)
  | 0, p => by simp [solve]
  | n + 1, p => by
    have ih := fun q => solve_sound N n q
    simp only [solve]
    split
    · next hany =>
      refine ⟨fun _ => ?_, fun h => (by simp at h)⟩
      simp only [List.any_eq_true, List.mem_map] at hany
      obtain ⟨_, ⟨q, hq, rfl⟩, hfalse⟩ := hany
      exact Win.move hq ((ih q).2 (by simpa using hfalse))
    · split
      · next _ hall =>
        refine ⟨fun h => (by simp at h), fun _ => ?_⟩
        simp only [List.all_eq_true, List.mem_map] at hall
        exact Loss.allMoves fun q hq =>
          (ih q).1 (by simpa using hall _ ⟨q, hq, rfl⟩)
      · exact ⟨fun h => (by simp at h), fun h => (by simp at h)⟩

theorem win_of_solve {N n : Nat} {p : Pos} (h : solve N n p = some true) : Win N p :=
  (solve_sound N n p).1 h

theorem loss_of_solve {N n : Nat} {p : Pos} (h : solve N n p = some false) : Loss N p :=
  (solve_sound N n p).2 h

end Checkers
