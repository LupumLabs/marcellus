import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common rational coordinate for the rotation test and modal storage. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Modal
noncomputable section

/-- The rescaled frequency keeps the polynomial coefficients rational. -/
def param (s : ℝ) := s / Real.sqrt 21

theorem param_sq (s : ℝ) : s^2 = 21*(param s)^2 := by
  rw [param,div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem param_bounds {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    0 < param s ∧ param s ≤ 2/9 := by
  have ht : 0 < param s := by unfold param; positivity
  refine ⟨ht,?_⟩
  nlinarith only [ht,param_sq s,pow_le_pow_left₀ hs.le hu 2]

theorem param_fifth (s : ℝ) : Real.sqrt 21*s^5 = 9261*(param s)^5 := by
  conv_lhs => rw [show s = Real.sqrt 21*param s by unfold param; field_simp]
  rw [mul_pow,
    ← mul_assoc,← pow_succ',show (5+1:ℕ) = 2*3 from rfl,pow_mul,Real.sq_sqrt (by norm_num)]
  norm_num

end
end Mhd.Kyp.Hall.Model.Cycle.Modal
