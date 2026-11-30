import Checkers.Small4Table
/-
  4×4 checkers (2 men each) is a draw, fully machine-checked.

  `table4` (Checkers/Small4Table.lean) was produced by the untrusted Python solver.
  Lean checks every one of its 2409 entries locally (`checkTable`), and `table_draw`
  (Checkers/Certificate.lean) turns that into the game-theoretic statement.
-/
namespace Checkers

theorem table4_ok : checkTable 4 table4 = true := by native_decide

theorem table4_start : lookup table4 (initial 4) = some .draw := by native_decide

/-- **4×4 checkers is a draw.** -/
theorem small4_draw : Draw 4 (initial 4) := table_draw table4_ok table4_start

end Checkers

#print axioms Checkers.small4_draw
