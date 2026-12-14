import Navier.FreeSurfaceGeometrySource.SpatialRegressions
import Mathlib.Analysis.Real.Pi.Bounds

/-! An exact graph contact can have an upward, initially clear ray that later
recontacts. Positive vertical direction and a clear finite prefix do not imply
infinite escape. This control makes no camera-family admission claim. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.EscapeRegressions

open free_surface.geometry Arithmetic RealAffine Clearance SpatialRegressions

noncomputable section

def upwardClearance (s : ℝ) : ℝ :=
  clearance graph Real.pi 0 (-(Real.sqrt 2/16)) 1 0 (1/64) s

theorem upward_formula (s : ℝ) : upwardClearance s = s/64+Real.sqrt 2/16*(Real.cos s-1) := by
  simp only [upwardClearance, clearance, height_formula, one_mul, Real.cos_add_pi,
    show Real.pi+s = s+Real.pi by ring]
  ring

theorem exact_contact : upwardClearance 0 = 0 := by
  rw [upward_formula]
  norm_num

theorem prefix_clear {s : ℝ} (positive : 0 < s) (short : s ≤ 1/16) : 0 < upwardClearance s := by
  have amplitudePositive := amplitude_bounds.1
  have amplitudeUpper := amplitude_bounds.2
  have cosine := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := s)) amplitudePositive.le
  have squareBound : s^2 ≤ s/16 := by nlinarith only [positive, short]
  have amplitudeSquare : Real.sqrt 2/16*s^2 ≤ 3/512*s := calc
    _ ≤ (3/32)*s^2 := mul_le_mul_of_nonneg_right amplitudeUpper (sq_nonneg s)
    _ ≤ (3/32)*(s/16) := mul_le_mul_of_nonneg_left squareBound (by norm_num)
    _ = _ := by ring
  rw [upward_formula]
  nlinarith only [cosine, amplitudeSquare, positive]

theorem later_below : upwardClearance Real.pi < 0 := by
  have rootSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have rootNonnegative := Real.sqrt_nonneg (2 : ℝ)
  have piUpper := Real.pi_lt_four
  rw [upward_formula, Real.cos_pi]
  nlinarith only [rootSquare, rootNonnegative, piUpper]

theorem upward_prefix_recontacts :
    upwardClearance 0 = 0 ∧
      (∀ s, 0 < s → s ≤ 1/16 → 0 < upwardClearance s) ∧
      ∃ t, 1/16 < t ∧ t ≤ Real.pi ∧ upwardClearance t = 0 := by
  refine ⟨exact_contact, fun s positive short => prefix_clear positive short, ?_⟩
  have first : 0 < upwardClearance (1/16) := prefix_clear (by norm_num) (le_refl _)
  have ordered : (1/16 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have continuous : Continuous upwardClearance :=
    clearance_continuous graph Real.pi 0 (-(Real.sqrt 2/16)) 1 0 (1/64)
  obtain ⟨t, within, root⟩ := intermediate_value_Icc' ordered continuous.continuousOn ⟨later_below.le, first.le⟩
  have strict : (1/16 : ℝ) < t := by
    by_contra failed
    have same : t = 1/16 := le_antisymm (le_of_not_gt failed) within.1
    rw [same] at root
    exact (ne_of_gt first) root
  exact ⟨t, strict, within.2, root⟩

#print axioms exact_contact
#print axioms prefix_clear
#print axioms later_below
#print axioms upward_prefix_recontacts

end
end Navier.FreeSurfaceGeometrySource.EscapeRegressions
