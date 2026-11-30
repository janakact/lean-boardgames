import Checkers.Game
/-
  Certificate checking: the core of the plan.

  An untrusted solver (here: Python/JAX, possibly on GPU) produces a table of positions labelled
  `win d` / `loss d` / `draw`, where `d` is a distance bound (plies to the end under best play).
  The checker verifies one *local* condition per entry:

  * `win d`  : some successor is labelled `loss e` with e < d;
  * `loss d` : every successor is labelled `win e` with e < d (vacuous when there is no move);
  * `draw`   : every successor is labelled `win _` or `draw`, and at least one is `draw`.

  `table_sound` shows that these local checks imply the true game values. Wins and losses are
  proved by strong induction on `d`; draws by induction on `Win`/`Loss` derivations.
  Nothing about the solver is trusted.
-/
namespace Checkers

inductive Label
  | win (d : Nat)
  | loss (d : Nat)
  | draw
  deriving DecidableEq, Repr, Inhabited

section
variable (N : Nat) (lab : Pos → Option Label)

def isLossBelow (d : Nat) : Option Label → Bool
  | some (.loss e) => decide (e < d)
  | _ => false

def isWinBelow (d : Nat) : Option Label → Bool
  | some (.win e) => decide (e < d)
  | _ => false

def isWinOrDraw : Option Label → Bool
  | some (.win _) => true
  | some .draw => true
  | _ => false

def localOk (p : Pos) : Label → Bool
  | .win d => (successors N p).any fun q => isLossBelow d (lab q)
  | .loss d => (successors N p).all fun q => isWinBelow d (lab q)
  | .draw => (successors N p).all (fun q => isWinOrDraw (lab q)) &&
             (successors N p).any (fun q => decide (lab q = some .draw))
end

section Soundness
variable {N : Nat} {lab : Pos → Option Label}
  (H : ∀ p l, lab p = some l → localOk N lab p l = true)
include H

theorem sound_win_loss (d : Nat) : ∀ p,
    (lab p = some (.win d) → Win N p) ∧ (lab p = some (.loss d) → Loss N p) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro p
  constructor
  · intro hp
    have h := H p _ hp
    simp only [localOk, List.any_eq_true] at h
    obtain ⟨q, hq, hql⟩ := h
    unfold isLossBelow at hql
    split at hql
    · next e heq => exact Win.move hq ((ih e (by simpa using hql) q).2 heq)
    · simp at hql
  · intro hp
    have h := H p _ hp
    simp only [localOk, List.all_eq_true] at h
    refine Loss.allMoves fun q hq => ?_
    have hq' := h q hq
    unfold isWinBelow at hq'
    split at hq'
    · next e heq => exact (ih e (by simpa using hq') q).1 heq
    · simp at hq'

theorem sound_draw_aux {p : Pos} (hw : Win N p) : lab p = some .draw → False := by
  induction hw using Win.rec (motive_2 := fun p _ => lab p = some .draw → False) with
  | move hq hl ih =>
    rename_i p q
    intro hp
    have h := H p _ hp
    simp only [localOk, Bool.and_eq_true, List.all_eq_true] at h
    have hq' := h.1 q hq
    unfold isWinOrDraw at hq'
    split at hq'
    · next e heq => exact not_win_and_loss ((sound_win_loss H e q).1 heq) hl
    · next heq => exact ih heq
    · simp at hq'
  | allMoves _ ih =>
    rename_i hp
    have h := H _ _ hp
    simp only [localOk, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨q, hq, hqd⟩ := h.2
    exact ih q hq (of_decide_eq_true hqd)

theorem sound_draw {p : Pos} (hp : lab p = some .draw) : Draw N p := by
  refine ⟨fun hw => sound_draw_aux H hw hp, fun hl => ?_⟩
  have h := H p _ hp
  simp only [localOk, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨q, hq, hqd⟩ := h.2
  cases hl with
  | allMoves hall => exact sound_draw_aux H (hall q hq) (of_decide_eq_true hqd)

end Soundness

/-! ### Executable checker over an explicit table -/

def lookup (tbl : List (Pos × Label)) (p : Pos) : Option Label :=
  (tbl.find? (·.1 == p)).map (·.2)

def checkTable (N : Nat) (tbl : List (Pos × Label)) : Bool :=
  tbl.all fun e => localOk N (lookup tbl) e.1 e.2

theorem checkTable_local {N : Nat} {tbl : List (Pos × Label)} (hc : checkTable N tbl = true) :
    ∀ p l, lookup tbl p = some l → localOk N (lookup tbl) p l = true := by
  intro p l hl
  simp only [lookup, Option.map_eq_some_iff] at hl
  obtain ⟨e, he, rfl⟩ := hl
  have hmem := List.mem_of_find?_eq_some he
  have hkey : e.1 = p := by simpa using List.find?_some he
  simp only [checkTable, List.all_eq_true] at hc
  simpa [hkey] using hc e hmem

theorem table_win {N : Nat} {tbl : List (Pos × Label)} {p : Pos} {d : Nat}
    (hc : checkTable N tbl = true) (hp : lookup tbl p = some (.win d)) : Win N p :=
  (sound_win_loss (checkTable_local hc) d p).1 hp

theorem table_loss {N : Nat} {tbl : List (Pos × Label)} {p : Pos} {d : Nat}
    (hc : checkTable N tbl = true) (hp : lookup tbl p = some (.loss d)) : Loss N p :=
  (sound_win_loss (checkTable_local hc) d p).2 hp

theorem table_draw {N : Nat} {tbl : List (Pos × Label)} {p : Pos}
    (hc : checkTable N tbl = true) (hp : lookup tbl p = some .draw) : Draw N p :=
  sound_draw (checkTable_local hc) hp

end Checkers
