import Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Line
import Mathlib.MeasureTheory.Measure.Prod

/-! # The two parameters of the Gaussian sweep

After integrating in the wall coordinates, replace the second positive parameter t by
s m. Tonelli allows us to integrate in s first. The remaining integral in m is
`root_integral` from the half-line calculation.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real
open scoped ENNReal

set_option autoImplicit false

private theorem scale_lintegral {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), f t = ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal s * f (s * m) := by
  have hd : ∀ m ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z => s * z) s (Ioi 0) m :=
    fun m _ => (((hasDerivAt_id' m).const_mul s).congr_deriv (mul_one s)).hasDerivWithinAt
  have hi : StrictMono (fun z : ℝ => s * z) := fun _ _ h => mul_lt_mul_of_pos_left h hs
  simpa only [Set.image_const_mul_Ioi_zero hs, abs_of_pos hs] using
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi.injective.injOn f

private theorem exponential_lintegral {E : ℝ} (hE : 0 < E) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-E * s)) = ENNReal.ofReal (1 / E) := by
  have hn := neg_lt_zero.mpr hE
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hn 0)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi hn]
  simp

private theorem scaled_integrand (A c h : ℝ) {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    s * (Real.sqrt s / Real.sqrt (s * m) / (s + s * m) *
      Real.exp (-(s * c ^ 2 + s * m * h ^ 2 + s * (s * m) / (s + s * m) * A))) =
    1 / (Real.sqrt m * (1 + m)) *
      Real.exp (-(c ^ 2 + m * h ^ 2 + m / (1 + m) * A) * s) := by
  rw [Real.sqrt_mul hs.le, ← mul_assoc]
  congr 1
  · field_simp
  · congr 1
    field_simp

private theorem scaled_lintegral {A c m : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hm : 0 < m) (h : ℝ) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (1 / (Real.sqrt m * (1 + m)) *
      Real.exp (-(c ^ 2 + m * h ^ 2 + m / (1 + m) * A) * s))) =
    ENNReal.ofReal (1 / (Real.sqrt m * ((1 + m) * (c ^ 2 + m * h ^ 2) + m * A))) := by
  have hcoef : 0 ≤ 1 / (Real.sqrt m * (1 + m)) := by positivity
  have hE : 0 < c ^ 2 + m * h ^ 2 + m / (1 + m) * A := by positivity
  simp_rw [ENNReal.ofReal_mul hcoef]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, exponential_lintegral hE,
    ← ENNReal.ofReal_mul hcoef]
  congr 1
  field_simp

/-- For A ≥ 0 and positive c, h the integral over s > 0 and t > 0 of
√s / √t / (s + t) exp(-(s c² + t h² + s t / (s + t) A)), as a lower integral of a nonnegative
function, is π / (c √(A + (h + c)²)). -/
theorem mix_lintegral {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.sqrt s / Real.sqrt t / (s + t) *
          Real.exp (-(s * c ^ 2 + t * h ^ 2 + s * t / (s + t) * A))) =
      ENNReal.ofReal (π / (c * Real.sqrt (A + (h + c) ^ 2))) := by
  let F (s m : ℝ) := ENNReal.ofReal (1 / (Real.sqrt m * (1 + m)) *
    Real.exp (-(c ^ 2 + m * h ^ 2 + m / (1 + m) * A) * s))
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ m in Ioi (0 : ℝ), F s m := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      change 0 < s at hs
      rw [scale_lintegral hs]
      refine setLIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
      rw [← ENNReal.ofReal_mul hs.le, scaled_integrand A c h hs hm]
    _ = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F s m := by
      have hf : Measurable (Function.uncurry F) := by
        unfold Function.uncurry F
        fun_prop
      exact lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      rw [← root_integral hA hc hh, ofReal_integral_eq_lintegral_ofReal
        (root_integrableOn hA hc hh) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
          change 0 < m at hm
          simp only [Pi.zero_apply]
          positivity)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun _ hm => scaled_lintegral hA hc hm h

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
