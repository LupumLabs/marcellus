import Mhd.Hall.HallCurrentStress
import Mhd.Hall.HallFrozenStencil
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A quadratic comparison curve for the native Hall equation

Time is normalized to the unit interval. The curve starts at the supplied field
with the exact initial velocity. Its final displacement uses the rate at the
arithmetic midpoint, leaving the full Faraday residual as a separate endpoint
error. The three Bernstein controls suffice to bound signed work throughout
the interval.
-/

namespace Mhd.HallMidpoint

open HallCurrentStress NativeHallGuide
open HallTerminalObservation (nativeSize)

noncomputable section

variable {Site : Type*}

section Curve

variable (m : Grid Site) (k : Site → ℝ) (h : ℝ) (a x : Density Site)

/-- Normalized velocity at the initial field. -/
def temporalStart : Density Site := h • rate m k a

/-- Displacement predicted by the candidate midpoint. -/
def temporalStep : Density Site := h • rate m k (midpoint a x)

def temporalCurve (s : ℝ) : Density Site :=
  a + s • temporalStart m k h a + s ^ 2 • (temporalStep m k h a x - temporalStart m k h a)

def temporalVelocity (s : ℝ) : Density Site :=
  temporalStart m k h a + (2 * s) • (temporalStep m k h a x - temporalStart m k h a)

theorem temporalCurve_zero : temporalCurve m k h a x 0 = a := by
  simp [temporalCurve]

theorem temporalCurve_one : temporalCurve m k h a x 1 = a + temporalStep m k h a x := by
  simp only [temporalCurve, one_pow, one_smul]
  abel

theorem sub_temporalCurve_one :
    x - temporalCurve m k h a x 1 = faradayResidual m k h a x := by
  rw [temporalCurve_one, ← sub_sub]
  rfl

/-- No sector hypothesis on the candidate is needed. -/
theorem temporalCurve_sub_mem (s : ℝ) :
    temporalCurve m k h a x s - a ∈ LinearMap.range (curl m) := by
  let R := LinearMap.range (curl m)
  have hv : temporalStart m k h a ∈ R := R.smul_mem h (rate_in_range m k _)
  have hd : temporalStep m k h a x ∈ R := R.smul_mem h (rate_in_range m k _)
  rw [temporalCurve, add_assoc, add_sub_cancel_left]
  exact R.add_mem (R.smul_mem _ hv) (R.smul_mem _ (R.sub_mem hd hv))

theorem temporalCurve_hasDerivAt (s : ℝ) (q : Site) :
    HasDerivAt (fun t ↦ temporalCurve m k h a x t q) (temporalVelocity m k h a x s q) s := by
  have hs : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id' s).fun_pow 2
  simpa only [temporalCurve, temporalVelocity, Pi.add_apply, Pi.smul_apply, one_smul, zero_add]
    using! ((hasDerivAt_const s (a q)).fun_add
      ((hasDerivAt_id' s).smul_const (temporalStart m k h a q))).fun_add
        (hs.smul_const ((temporalStep m k h a x - temporalStart m k h a) q))

theorem temporalCurve_bernstein (s : ℝ) :
    temporalCurve m k h a x s =
      (1 - s) ^ 2 • a +
        (2 * s * (1 - s)) • (a + (1 / 2 : ℝ) • temporalStart m k h a) +
        s ^ 2 • (a + temporalStep m k h a x) := by
  unfold temporalCurve
  module

end Curve

/-- The largest of the three control stresses, with the time and polarization factors. -/
def temporalGrowth (m : Grid Site) (h : ℝ) (D₀ D₁ D₂ : Fin 3 → Fin 3 → ℝ) : ℝ :=
  h / 2 * max (currentStressCap m D₀) (max (currentStressCap m D₁) (currentStressCap m D₂))

variable {m : Grid Site} {k : Site → ℝ} {h : ℝ} {a x : Density Site}
  {D₀ D₁ D₂ : Fin 3 → Fin 3 → ℝ}

theorem temporalGrowth_nonneg (hh : 0 ≤ h) (hD₀ : CurrentDifferenceBound m k a D₀) :
    0 ≤ temporalGrowth m h D₀ D₁ D₂ :=
  mul_nonneg (by positivity) ((currentStressCap_nonneg hD₀).trans (le_max_left _ _))

private theorem bernstein_neg_le {s u v w C : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : -u ≤ C) (hv : -v ≤ C) (hw : -w ≤ C) :
    -((1 - s) ^ 2 * u + 2 * s * (1 - s) * v + s ^ 2 * w) ≤ C := by
  have hmid := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.1) (sub_nonneg.mpr hs.2)
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (1 - s)),
    mul_le_mul_of_nonneg_left hv hmid, mul_le_mul_of_nonneg_left hw (sq_nonneg s)]

variable [Fintype Site]

/-- Only the three controls require current difference estimates. The work
bound is valid even when the closed test field has a harmonic component. -/
theorem temporalCurve_work_le_of_closed (hh : 0 ≤ h)
    (hD₀ : CurrentDifferenceBound m k a D₀)
    (hD₁ : CurrentDifferenceBound m k (a + (1 / 2 : ℝ) • temporalStart m k h a) D₁)
    (hD₂ : CurrentDifferenceBound m k (a + temporalStep m k h a x) D₂)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (z : Density Site) (hz : divergence m z = 0) :
    h * metricPair m z (bilinearRate m k (temporalCurve m k h a x s) z) ≤
      temporalGrowth m h D₀ D₁ D₂ * nativeSize m z ^ 2 := by
  let M := max (currentStressCap m D₀) (max (currentStressCap m D₁) (currentStressCap m D₂))
  have control {c : Density Site} {D : Fin 3 → Fin 3 → ℝ}
      (hc : CurrentDifferenceBound m k c D) (hD : currentStressCap m D ≤ M) :
      -metricPair m c (rate m k z) ≤ M / 2 * nativeSize m z ^ 2 :=
    ((neg_le_abs _).trans (rate_work_le hc hz)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD (by norm_num)) (sq_nonneg _))
  rw [bilinearRate_skew, bilinearRate_self]
  calc
    _ ≤ h * (M / 2 * nativeSize m z ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hh
      rw [temporalCurve_bernstein, metricPair_add_left, metricPair_add_left,
        metricPair_smul_left, metricPair_smul_left, metricPair_smul_left]
      exact bernstein_neg_le hs (control hD₀ (le_max_left _ _))
        (control hD₁ (le_max_of_le_right (le_max_left _ _)))
        (control hD₂ (le_max_of_le_right (le_max_right _ _)))
    _ = _ := by unfold temporalGrowth M; ring

/-- Range-of-curl specialization for comparison with an exact orbit. -/
theorem temporalCurve_work_le (hh : 0 ≤ h)
    (hD₀ : CurrentDifferenceBound m k a D₀)
    (hD₁ : CurrentDifferenceBound m k (a + (1 / 2 : ℝ) • temporalStart m k h a) D₁)
    (hD₂ : CurrentDifferenceBound m k (a + temporalStep m k h a x) D₂)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (z : Density Site)
    (hz : z ∈ LinearMap.range (curl m)) :
    h * metricPair m z (bilinearRate m k (temporalCurve m k h a x s) z) ≤
      temporalGrowth m h D₀ D₁ D₂ * nativeSize m z ^ 2 := by
  obtain ⟨u, rfl⟩ := hz
  exact temporalCurve_work_le_of_closed hh hD₀ hD₁ hD₂ s hs _ (divergence_curl m u)

end

/-- info: 'Mhd.HallMidpoint.sub_temporalCurve_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sub_temporalCurve_one

/-- info: 'Mhd.HallMidpoint.temporalCurve_sub_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalCurve_sub_mem

/-- info: 'Mhd.HallMidpoint.temporalCurve_hasDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalCurve_hasDerivAt

/-- info: 'Mhd.HallMidpoint.temporalCurve_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalCurve_bernstein

/-- info: 'Mhd.HallMidpoint.temporalCurve_work_le_of_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalCurve_work_le_of_closed

/-- info: 'Mhd.HallMidpoint.temporalCurve_work_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalCurve_work_le

end Mhd.HallMidpoint
