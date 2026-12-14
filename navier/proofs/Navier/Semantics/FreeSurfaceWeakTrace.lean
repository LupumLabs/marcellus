import Navier.Semantics.FreeSurfaceWeakInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integral trace candidates and canonical primitives, independently of any
smooth closure or Green identity. Endpoint agreement below is proved for actual
C1 functions. The converse weak FTC for an arbitrary distributional H1 pair
is deliberately not assumed by any definition in this prerequisite module.
-/
namespace Navier.Semantics.FreeSurfaceWeakTrace
open Set MeasureTheory FreeSurfaceWeakInterval
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

def primitive (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, g s

def bottomFormula (u g : ℝ → ℝ) : ℝ :=
  (∫ r in (0:ℝ)..1, u r) - ∫ r in (0:ℝ)..1, (1-r)*g r

def topFormula (u g : ℝ → ℝ) : ℝ :=
  bottomFormula u g + ∫ r in (0:ℝ)..1, g r

theorem bottomFormula_congr_ae {u g v h : ℝ → ℝ}
    (hu : u =ᵐ[volume] v) (hg : g =ᵐ[volume] h) :
    bottomFormula u g = bottomFormula v h := by
  have first : (∫ r in (0:ℝ)..1, u r) = ∫ r in (0:ℝ)..1, v r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hu] with r hr
    exact fun _ => hr
  have second : (∫ r in (0:ℝ)..1, (1-r)*g r) =
      ∫ r in (0:ℝ)..1, (1-r)*h r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg] with r hr
    exact fun _ => by rw [hr]
  simp only [bottomFormula, first, second]

theorem topFormula_congr_ae {u g v h : ℝ → ℝ}
    (hu : u =ᵐ[volume] v) (hg : g =ᵐ[volume] h) :
    topFormula u g = topFormula v h := by
  have second : (∫ r in (0:ℝ)..1, g r) = ∫ r in (0:ℝ)..1, h r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg] with r hr
    exact fun _ => hr
  rw [topFormula, topFormula, bottomFormula_congr_ae hu hg, second]

theorem primitive_zero (g : ℝ → ℝ) : primitive g 0 = 0 := by simp [primitive]

theorem primitive_one (g : ℝ → ℝ) :
    primitive g 1 = ∫ r in (0:ℝ)..1, g r := rfl

theorem primitive_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    HasDerivAt (primitive g) (g r) r := by
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem primitive_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (primitive g) :=
  (intervalIntegral.differentiable_integral_of_continuous hg).continuous

theorem primitive_continuousOn {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    ContinuousOn (primitive g) (Icc (0:ℝ) 1) := by
  change ContinuousOn (fun r => ∫ s in (0:ℝ)..r, g s) (Icc (0:ℝ) 1)
  simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using
    intervalIntegral.continuousOn_primitive_interval' hg
      (by simp : (0:ℝ) ∈ uIcc 0 1)

theorem primitive_weakDerivative {g : ℝ → ℝ} (hg : Continuous g) :
    HasWeakDerivative (primitive g) g :=
  of_hasDerivAt (primitive_continuous hg) hg (primitive_hasDerivAt hg)

/-- The integral bottom formula agrees with the actual endpoint, by weighted
integration by parts. No endpoint value is supplied as a premise. -/
theorem bottomFormula_of_hasDerivAt {u g : ℝ → ℝ}
    (hu : Continuous u) (hg : Continuous g) (hdu : ∀ r, HasDerivAt u (g r) r) :
    bottomFormula u g = u 0 := by
  have hw : Continuous (fun r : ℝ => 1-r) := continuous_const.sub continuous_id
  have hdw : ∀ r : ℝ, HasDerivAt (fun s : ℝ => 1-s) (-1) r :=
    fun r => (hasDerivAt_id r).const_sub 1
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu.continuousOn hw.continuousOn (fun r _ => hdu r) (fun r _ => hdw r)
    (hg.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
  have integral_comm : (∫ r in (0:ℝ)..1, g r*(1-r)) =
      ∫ r in (0:ℝ)..1, (1-r)*g r := by
    congr 1
    funext r
    ring
  simp only [mul_neg_one, intervalIntegral.integral_neg, sub_self, sub_zero,
    mul_zero, zero_sub, mul_one] at ibp
  rw [integral_comm] at ibp
  unfold bottomFormula
  linarith

theorem topFormula_of_hasDerivAt {u g : ℝ → ℝ}
    (hu : Continuous u) (hg : Continuous g) (hdu : ∀ r, HasDerivAt u (g r) r) :
    topFormula u g = u 1 := by
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdu r)
    (hg.intervalIntegrable 0 1)
  rw [topFormula, bottomFormula_of_hasDerivAt hu hg hdu, ftc]
  ring

theorem primitive_bottomFormula {g : ℝ → ℝ} (hg : Continuous g) :
    bottomFormula (primitive g) g = 0 := by
  rw [bottomFormula_of_hasDerivAt (primitive_continuous hg) hg (primitive_hasDerivAt hg),
    primitive_zero]

theorem primitive_topFormula {g : ℝ → ℝ} (hg : Continuous g) :
    topFormula (primitive g) g = ∫ r in (0:ℝ)..1, g r := by
  rw [topFormula, primitive_bottomFormula hg, zero_add]

/-- The same endpoint conclusion holds for continuous functions with an
integrable right derivative, including functions with an interior corner. -/
theorem bottomFormula_of_hasRightDeriv {u g : ℝ → ℝ}
    (hu : Continuous u) (hg : IntervalIntegrable g volume 0 1)
    (hdu : ∀ r ∈ depth, HasDerivWithinAt u (g r) (Ioi r) r) :
    bottomFormula u g = u 0 := by
  have hw : Continuous (fun r : ℝ => 1-r) := continuous_const.sub continuous_id
  have hdw : ∀ r : ℝ, HasDerivWithinAt (fun s : ℝ => 1-s) (-1) (Ioi r) r :=
    fun r => ((hasDerivAt_id r).const_sub 1).hasDerivWithinAt
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hu.continuousOn hw.continuousOn
    (fun r hr => hdu r (by simpa [depth] using hr)) (fun r _ => hdw r)
    hg (continuous_const.intervalIntegrable 0 1)
  have integral_comm : (∫ r in (0:ℝ)..1, g r*(1-r)) =
      ∫ r in (0:ℝ)..1, (1-r)*g r := by
    congr 1
    funext r
    ring
  simp only [mul_neg_one, intervalIntegral.integral_neg, sub_self, sub_zero,
    mul_zero, zero_sub, mul_one] at ibp
  rw [integral_comm] at ibp
  unfold bottomFormula
  linarith

theorem topFormula_of_hasRightDeriv {u g : ℝ → ℝ}
    (hu : Continuous u) (hg : IntervalIntegrable g volume 0 1)
    (hdu : ∀ r ∈ depth, HasDerivWithinAt u (g r) (Ioi r) r) :
    topFormula u g = u 1 := by
  have ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (by norm_num : (0:ℝ) ≤ 1) hu.continuousOn hdu hg
  rw [topFormula, bottomFormula_of_hasRightDeriv hu hg hdu, ftc]
  ring

end
end Navier.Semantics.FreeSurfaceWeakTrace
