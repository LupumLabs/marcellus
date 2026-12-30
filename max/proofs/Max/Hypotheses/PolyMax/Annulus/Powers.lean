import Max.Hypotheses.PolyMax.Annulus.Supports
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Supporting fractional powers across analytic zeros -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace SupportedAt

variable {u : ℂ → ℝ} {w : ℂ}

/-- Apply the tangent line to the supporting harmonic function. -/
theorem exp (h : SupportedAt u w) : SupportedAt (fun z => Real.exp (u z)) w := by
  obtain ⟨f,hf,eq,le⟩ := h.touch
  refine ⟨Real.continuous_exp.continuousAt.comp h.continuous,fun z => (Real.exp (u w) : ℂ) * (f z - f w + 1),
    analyticAt_const.mul ((hf.sub analyticAt_const).add analyticAt_const),?_,?_⟩
  · simp only [sub_self,zero_add,mul_one,Complex.ofReal_re]
  filter_upwards [le] with z hz
  rw [Complex.re_ofReal_mul,Complex.add_re,Complex.one_re,Complex.sub_re,eq]
  calc
    _ ≤ Real.exp (u w) * Real.exp ((f z).re - u w) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,add_sub_cancel,Real.exp_le_exp]; exact hz

/-- A zero has the constant zero support even when the power is below one. -/
theorem pow_norm_sq {f : ℂ → ℂ} (h : AnalyticAt ℂ f w) {a : ℝ} (ha : 0 < a) :
    SupportedAt (fun z => (‖f z‖^2)^a) w := by
  by_cases nz : f w = 0
  · refine ⟨(h.continuousAt.norm.pow 2).rpow_const (Or.inr ha.le),fun _ => 0,
      analyticAt_const,?_,Eventually.of_forall fun _ => Real.rpow_nonneg (sq_nonneg _) _⟩
    simp [nz,Real.zero_rpow ha.ne']
  refine (((log_norm h nz).scale (show 0 ≤ 2*a by positivity)).exp).congr ?_
  filter_upwards [h.continuousAt.eventually_ne nz] with z hz
  rw [Real.rpow_def_of_pos (pow_pos (norm_pos_iff.mpr hz) 2),Real.log_pow]
  push_cast
  ring_nf

end SupportedAt

end
end Max.Hypotheses.PolyMax.Annulus
