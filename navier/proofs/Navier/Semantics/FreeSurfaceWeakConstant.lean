import Navier.Semantics.FreeSurfaceWeakTestPrimitive
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A zero distributional depth derivative forces a constant representative.
The constant is determined by a fixed smooth unit-integral test, not supplied
as boundary data. This is independent of the triad Green/work identity.
-/
namespace Navier.Semantics.FreeSurfaceWeakConstant
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace FreeSurfaceWeakTestPrimitive
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

def anchorBump : ContDiffBump (1/2:ℝ) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def anchor : ℝ → ℝ := anchorBump.normed volume

theorem anchor_test : IsTest anchor := by
  refine ⟨anchorBump.contDiff_normed, anchorBump.hasCompactSupport_normed, ?_⟩
  change tsupport (anchorBump.normed volume) ⊆ depth
  rw [anchorBump.tsupport_normed_eq]
  intro r hr
  have distance : |r-(1/2:ℝ)| ≤ 1/4 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, anchorBump] using hr
  have bounds := abs_le.mp distance
  constructor <;> linarith [bounds.1, bounds.2]

theorem anchor_integrable : Integrable anchor := anchorBump.integrable_normed

theorem anchor_mean : (∫ r, anchor r) = 1 := anchorBump.integral_normed

theorem test_sub_anchor {φ : ℝ → ℝ} (hφ : IsTest φ) (m : ℝ) :
    IsTest (fun r => φ r-m*anchor r) := by
  have scaledCompact : HasCompactSupport (fun r => m*anchor r) := by
    change HasCompactSupport ((fun _ : ℝ => m) • anchor)
    exact anchor_test.2.1.smul_left
  have scaledSupport : tsupport (fun r => m*anchor r) ⊆ tsupport anchor := by
    exact tsupport_smul_subset_right (fun _ : ℝ => m) anchor
  refine ⟨hφ.1.sub (contDiff_const.mul anchor_test.1),
    hφ.2.1.sub scaledCompact, ?_⟩
  have support := (tsupport_sub φ (fun r => m*anchor r))
  intro r hr
  rcases support hr with left | right
  · exact hφ.2.2 left
  · exact anchor_test.2.2 (scaledSupport right)

def weightedConstant (u : ℝ → ℝ) : ℝ := ∫ r, u r*anchor r

theorem zero_derivative_constant {u : ℝ → ℝ}
    (weak : HasWeakDerivative u (fun _ => 0)) :
    ∀ᵐ r, r ∈ depth → u r = weightedConstant u := by
  apply test_action_unique weak.1 (locallyIntegrableOn_const (weightedConstant u))
  intro φ hφ
  let m : ℝ := ∫ r, φ r
  let q : ℝ → ℝ := fun r => φ r-m*anchor r
  have hq : IsTest q := test_sub_anchor hφ m
  have mean : (∫ r, q r) = 0 := by
    change (∫ r, φ r-m*anchor r) = 0
    rw [integral_sub (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1)
      (anchor_integrable.const_mul m), integral_const_mul, anchor_mean]
    dsimp only [m]
    ring
  have action := weak.2.2 (primitive q) (test_primitive hq mean)
  simp_rw [test_primitive_derivative hq] at action
  simp only [zero_mul, integral_zero, neg_zero] at action
  have iuφ : Integrable (fun r => u r*φ r) := by
    simpa only [mul_comm] using integrable_test_mul weak.1 hφ
  have iuAnchor : Integrable (fun r => u r*anchor r) := by
    simpa only [mul_comm] using integrable_test_mul weak.1 anchor_test
  have integrand (r : ℝ) : u r*q r = u r*φ r-m*(u r*anchor r) := by
    dsimp only [q]
    ring
  simp_rw [integrand] at action
  rw [integral_sub iuφ (iuAnchor.const_mul m), integral_const_mul] at action
  rw [integral_mul_const]
  have value : (∫ r, u r*φ r) = m*weightedConstant u := by
    unfold weightedConstant
    linarith
  simpa only [mul_comm] using value

end
end Navier.Semantics.FreeSurfaceWeakConstant
