import Mhd.Core.QuarticSamples
import Mhd.Hall.HallTemporalCurve

/-!
# Four samples control the temporal Hall defect

The native rate is quadratic, so the defect along the quadratic comparison
curve has degree at most four. Its initial value vanishes. The other four
values at quarter intervals control the defect on the entire step.
-/

namespace Mhd.HallMidpoint

open NativeHallGuide
open HallGuideCovariance (nativeSize_add_le)

noncomputable section

variable {Site : Type*} (m : Grid Site) (k : Site → ℝ)

theorem bilinearElectric_smul_right (r : ℝ) (u v : Density Site) :
    bilinearElectric m k u (r • v) = r • bilinearElectric m k u v := by
  unfold bilinearElectric
  rw [← map_smul (scatter m)]
  congr 1
  funext q
  simp only [map_smul, Pi.smul_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [HallAdjoint.hallCross, smul_eq_mul] <;> ring

variable (h : ℝ) (a x : Density Site)

/-- ODE defect in normalized time. The factor of step length is included. -/
def temporalDefect (s : ℝ) : Density Site :=
  temporalVelocity m k h a x s - h • rate m k (temporalCurve m k h a x s)

theorem temporalDefect_zero : temporalDefect m k h a x 0 = 0 := by
  simp [temporalDefect, temporalVelocity, temporalCurve_zero, temporalStart]

/-- The two arguments of the bilinear rate each contribute at most two powers of time. -/
theorem temporalDefect_quartic :
    ∃ b c d e : Density Site, ∀ s : ℝ,
      temporalDefect m k h a x s = s • b + s ^ 2 • c + s ^ 3 • d + s ^ 4 • e := by
  let v := temporalStart m k h a
  let z := temporalStep m k h a x - v
  let B := bilinearRate m k
  refine ⟨(2 : ℝ) • z - h • (B a v + B v a), -h • (B a z + B v v + B z a),
    -h • (B v z + B z v), -h • B z z, fun s ↦ ?_⟩
  rw [temporalDefect, temporalVelocity, temporalCurve, ← bilinearRate_self]
  conv_lhs =>
    lhs
    lhs
    rw [temporalStart, ← bilinearRate_self]
  change h • B a a + (2 * s) • z -
    h • B (a + s • v + s ^ 2 • z) (a + s • v + s ^ 2 • z) = _
  simp only [B, bilinearRate, bilinearElectric_add_left, bilinearElectric_add_right,
    bilinearElectric_smul_left, bilinearElectric_smul_right, map_add, map_smul]
  module

variable [Fintype Site]

def densitySeminorm (m : Grid Site) : Seminorm ℝ (Density Site) := by
  have hp := Real.sqrt_pos.mpr m.volume_pos
  refine Seminorm.of densityL2 (fun u v ↦ ?_) (fun r u ↦ ?_)
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_add, ← nativeSize_eq_densityL2, ← nativeSize_eq_densityL2, ← nativeSize_eq_densityL2]
    exact nativeSize_add_le m _ _
  · apply mul_left_cancel₀ hp.ne'
    rw [Real.norm_eq_abs, mul_left_comm _ |r|, ← nativeSize_eq_densityL2,
      ← nativeSize_eq_densityL2, nativeSize_smul]

/-- Four positive-time samples suffice, since the initial velocity is exact.
No sign constraint on the coefficient or step length is needed. -/
theorem temporalDefect_le {M : ℝ}
    (h₁ : densityL2 (temporalDefect m k h a x (1 / 4)) ≤ M)
    (h₂ : densityL2 (temporalDefect m k h a x (1 / 2)) ≤ M)
    (h₃ : densityL2 (temporalDefect m k h a x (3 / 4)) ≤ M)
    (h₄ : densityL2 (temporalDefect m k h a x 1) ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    densityL2 (temporalDefect m k h a x s) ≤ 9 / 4 * M := by
  refine QuarticSamples.quartic_samples_le (densitySeminorm m) (temporalDefect m k h a x) ?_ ?_ h₁ h₂ h₃ h₄ hs
  · obtain ⟨b, c, d, e, he⟩ := temporalDefect_quartic m k h a x
    exact ⟨0, b, c, d, e, fun t ↦ by rw [zero_add, he]⟩
  · rw [temporalDefect_zero, map_zero]
    exact (Real.sqrt_nonneg _).trans h₁

/-- info: 'Mhd.HallMidpoint.temporalDefect_quartic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalDefect_quartic

/-- info: 'Mhd.HallMidpoint.temporalDefect_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms temporalDefect_le

end

end Mhd.HallMidpoint
