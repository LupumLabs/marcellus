import Mhd.Bridges.HallReversal.Registered
import Mhd.Hall.Reversal.Replay

/-! The profiled Rust entry point needs no external spatial error budgets. -/

namespace Mhd.HallReversal.Check

open Mhd.Generated.HallReversal
open Aeneas.Std.Result
open Profile CellLift Graded

/-- Every diagonal used by the captured check covers the corresponding
continuous periodic lift. The input profiles and constants are exact. -/
theorem graded_columns (g : GradedCell) :
    ((columns g).scale.val : ℝ) * columnMass (profile g) !₂[1, 0] ≤ (columns g).visible.val ∧
    ((columns g).scale.val : ℝ) * columnMass (profile g) !₂[0, 1] ≤ (columns g).companion.val := by
  have hs : (columns g).scale.val = 100000 := by cases g <;> rfl
  rw [hs, Nat.cast_ofNat]
  cases g
  · have ha := column_of_check sharp64Visible_ok
    have hd := column_of_check sharp64Companion_ok
    exact ⟨ha, hd⟩
  · have ha := column_of_check ramp64Visible_ok
    have hd := column_of_check ramp64Companion_ok
    exact ⟨ha, hd⟩
  · have ha := column_of_check sharp32Visible_ok
    have hd := column_of_check sharp32Companion_ok
    exact ⟨ha, hd⟩
  · have ha := column_of_check ramp32Visible_ok
    have hd := column_of_check ramp32Companion_ok
    exact ⟨ha, hd⟩

/-- For a contraction realizing the registered graph, the captured interval
contains the squared norm deficit at the prescribed scaled time. -/
theorem graded_loss (g : GradedCell) (F : ContractiveFlow CellSpace)
    (hF : Realizes F (θ (profile g)) (ε (profile g))
      (material (ν (profile g)) (K (profile g)))) :
    ∃ b, graded_quarter g = ok b ∧ target g b ∧
      (b.lower.val : ℝ) / 1000000000000000000 ≤
        1 - ‖F.S (1 / (4 * Real.sqrt 48)) (reconstruction !₂[1, 0])‖ ^ 2 ∧
      1 - ‖F.S (1 / (4 * Real.sqrt 48)) (reconstruction !₂[1, 0])‖ ^ 2 ≤
        (b.upper.val : ℝ) / 1000000000000000000 := by
  obtain ⟨b, eb, run, ht⟩ := graded_quarter_spec g
  obtain ⟨ha, hd⟩ := graded_columns g
  exact ⟨b, eb, ht, integral_loss run (θ_mem _) (ε_pos _).ne' (ν_pos _) (K_measurable _)
    triangle_mem F hF reconstruction reconstruction_ae ha hd (ω_pos _) (by positivity)
    (ω_quarter _)⟩

end Mhd.HallReversal.Check
