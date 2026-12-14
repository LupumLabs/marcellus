import Navier.Semantics.FreeSurfaceWeakTrace

/-! A genuine corner in scalar H1, and independently computed trace values.
This is an interval prerequisite regression, not slab-test admission.
-/
namespace Navier.Semantics.FreeSurfaceWeakIntervalRegressions
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

theorem constant_weakDerivative (c : ℝ) :
    HasWeakDerivative (fun _ => c) (fun _ => 0) :=
  of_hasDerivAt continuous_const continuous_const (fun r => hasDerivAt_const r c)

theorem constant_bottomFormula (c : ℝ) :
    bottomFormula (fun _ => c) (fun _ => 0) = c :=
  bottomFormula_of_hasDerivAt continuous_const continuous_const
    (fun r => hasDerivAt_const r c)

theorem constant_topFormula (c : ℝ) :
    topFormula (fun _ => c) (fun _ => 0) = c :=
  topFormula_of_hasDerivAt continuous_const continuous_const
    (fun r => hasDerivAt_const r c)

/-- Interior distributional differentiation does not silently impose a
homogeneous boundary: that is a separate condition on the derived trace. -/
theorem constant_bottom_zero_iff (c : ℝ) :
    bottomFormula (fun _ => c) (fun _ => 0) = 0 ↔ c = 0 := by
  rw [constant_bottomFormula]

def ramp (r : ℝ) : ℝ := max (r-1/2) 0
def rampSlope (r : ℝ) : ℝ := if r < 1/2 then 0 else 1

theorem ramp_continuous : Continuous ramp :=
  (continuous_id.sub continuous_const).max continuous_const

theorem ramp_monotone : Monotone ramp := by
  intro a b hab
  exact max_le_max (sub_le_sub_right hab _) le_rfl

theorem rampSlope_monotone : Monotone rampSlope := by
  intro a b hab
  by_cases ha : a < 1/2
  · by_cases hb : b < 1/2
    · simp only [rampSlope, if_pos ha, if_pos hb, le_refl]
    · simp only [rampSlope, if_pos ha, if_neg hb]
      norm_num
  · have hb : ¬b < 1/2 := by linarith
    simp only [rampSlope, if_neg ha, if_neg hb, le_refl]

theorem ramp_right_derivative (r : ℝ) :
    HasDerivWithinAt ramp (rampSlope r) (Ioi r) r := by
  by_cases hr : r < 1/2
  · have heq : ramp =ᶠ[𝓝 r] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      change s < (1/2:ℝ) at hs
      simp only [ramp, max_eq_right (by linarith : s-1/2 ≤ 0)]
    simpa only [rampSlope, if_pos hr] using
      ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq heq).hasDerivWithinAt
  · have hderiv : HasDerivWithinAt (fun s : ℝ => s-1/2) 1 (Ioi r) r :=
      ((hasDerivAt_id r).sub_const (1/2)).hasDerivWithinAt
    have hcongr : HasDerivWithinAt ramp 1 (Ioi r) r := hderiv.congr
      (fun s hs => by
        change r < s at hs
        simp only [ramp, max_eq_left (by linarith : 0 ≤ s-1/2)])
      (by simp only [ramp, max_eq_left (by linarith : 0 ≤ r-1/2)])
    simpa only [rampSlope, if_neg hr] using hcongr

theorem ramp_weakDerivative : HasWeakDerivative ramp rampSlope := by
  exact of_hasRightDeriv ramp_continuous
    (rampSlope_monotone.locallyIntegrable.locallyIntegrableOn depth)
    rampSlope_monotone.intervalIntegrable (fun r _ => ramp_right_derivative r)

theorem ramp_h1 : IsH1Pair ramp rampSlope := by
  exact ⟨(ramp_monotone.monotoneOn (Icc (0:ℝ) 1)).memLp_isCompact isCompact_Icc,
    (rampSlope_monotone.monotoneOn (Icc (0:ℝ) 1)).memLp_isCompact isCompact_Icc,
    ramp_weakDerivative⟩

theorem ramp_not_differentiable : ¬DifferentiableAt ℝ ramp (1/2) := by
  intro h
  have right : HasDerivWithinAt ramp 1 (Ici (1/2)) (1/2) :=
    (((hasDerivAt_id (1/2:ℝ)).sub_const (1/2)).hasDerivWithinAt).congr_of_mem
      (fun r hr => by
        change (1/2:ℝ) ≤ r at hr
        simp only [ramp, id_eq, max_eq_left (by linarith : 0 ≤ r-1/2)])
      self_mem_Ici
  have left : HasDerivWithinAt ramp 0 (Iic (1/2)) (1/2) :=
    ((hasDerivAt_const (1/2:ℝ) (0:ℝ)).hasDerivWithinAt).congr_of_mem
      (fun r hr => by
        change r ≤ (1/2:ℝ) at hr
        simp only [ramp, max_eq_right (by linarith : r-1/2 ≤ 0)])
      self_mem_Iic
  have first := (uniqueDiffOn_Ici (1/2:ℝ) (1/2) self_mem_Ici).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt right
  have second := (uniqueDiffOn_Iic (1/2:ℝ) (1/2) self_mem_Iic).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt left
  linarith

theorem ramp_bottom_trace : bottomFormula ramp rampSlope = 0 := by
  rw [bottomFormula_of_hasRightDeriv ramp_continuous rampSlope_monotone.intervalIntegrable
    (fun r _ => ramp_right_derivative r)]
  norm_num [ramp]

theorem ramp_top_trace : topFormula ramp rampSlope = 1/2 := by
  rw [topFormula_of_hasRightDeriv ramp_continuous rampSlope_monotone.intervalIntegrable
    (fun r _ => ramp_right_derivative r)]
  norm_num [ramp]

/-- A canonical representative is proved for this genuinely nonsmooth H1
example, rather than postulated as a weak-derivative boundary condition. -/
theorem ramp_canonical_representative (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ramp r = bottomFormula ramp rampSlope + primitive rampSlope r := by
  have ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    hr.1 ramp_continuous.continuousOn (fun s _ => ramp_right_derivative s)
    rampSlope_monotone.intervalIntegrable
  rw [ramp_bottom_trace, zero_add, primitive, ftc]
  norm_num [ramp]

theorem ramp_slope_integral : (∫ r in (0:ℝ)..1, rampSlope r) = 1/2 := by
  have value := ramp_top_trace
  rw [topFormula, ramp_bottom_trace, zero_add] at value
  exact value

end
end Navier.Semantics.FreeSurfaceWeakIntervalRegressions
