import Max.Hypotheses.Electrostatics.KernelJetsThreshold
import Max.Hypotheses.Electrostatics.KernelThreeLayer

/-! # Controlled partial sums for three harmonic layers -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic

/-- The full sum has a uniform positive margin on both meridians and the
strip. Only the poles and the strip require the two shorter sums to be
nonnegative. Physical degrees are one greater than the layer indices. -/
def StripTriple (i j k : ℕ) (s : ℝ) : Prop :=
  ∃ (g h f : Ambient → ℝ) (b : ℝ),
    Band.Layer i g ∧ Band.Layer j h ∧ Band.Layer k f ∧ 0 < b ∧
    (∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 ≤ s →
      b ≤ g u.val + h u.val + f u.val) ∧
    (∀ u : UnitNode Ambient, u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ s →
      0 ≤ g u.val ∧ 0 ≤ g u.val + h u.val)

/-- First zero of the zonal quartic in squared height. -/
def tripleThreshold : ℝ := (15 - 2 * Real.sqrt 30) / 35

theorem tripleThreshold_bounds : 1/9 < tripleThreshold ∧ tripleThreshold < 29/250 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 30)
  have hl := Real.sqrt_nonneg 30
  unfold tripleThreshold
  constructor <;> nlinarith

theorem tripleThreshold_root :
    35*tripleThreshold^2 - 30*tripleThreshold + 3 = 0 := by
  unfold tripleThreshold
  linear_combination 4/35 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 30)

/-- The second zero is beyond the comparison bracket. -/
theorem triple_sign {t : ℝ} (ht : t ≤ 1/8) :
    0 ≤ 35*t^2 - 30*t + 3 ↔ t ≤ tripleThreshold := by
  have pos : 0 < 30 - 35*(t + tripleThreshold) := by linarith [tripleThreshold_bounds.2]
  rw [show 35*t^2 - 30*t + 3 = (tripleThreshold-t)*(30-35*(t+tripleThreshold)) by
    linarith only [tripleThreshold_root], mul_nonneg_iff_of_pos_right pos, sub_nonneg]

theorem triple_negative {s : ℝ} (h : tripleThreshold < s) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ t ≤ s ∧ 35*t^2 - 30*t + 3 < 0 := by
  have lt : tripleThreshold < min s (1/8) := lt_min h (by linarith [tripleThreshold_bounds.2])
  have hi := min_le_right s (1/8)
  exact ⟨_, by linarith [tripleThreshold_bounds.1], by linarith, min_le_left s (1/8),
    lt_of_not_ge (mt (triple_sign hi).mp lt.not_ge)⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
