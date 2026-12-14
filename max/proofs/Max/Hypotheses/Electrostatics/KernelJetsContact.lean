import Max.Hypotheses.Electrostatics.KernelJetsTransition

/-! # A strict separator below the critical squared height

On the meridian use t(t-u)² + ε, where u is the second contact and
ε is 1/128 of the latitude gap. Diagonal evaluation loses at most
2ε to this perturbation. The unperturbed profile gains at least the gap.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

namespace Critical

/-- Inverse meridian restriction applied to the cubic t(t-u)² + ε. -/
def A (u ε : ℝ) := (19*u^2 - 34*u + 15 + 21*ε)/11
def B (u ε : ℝ) := (7*u^2 + 6*u - 5 + 105*ε)/88
def C (u ε : ℝ) := (-8*u^2 + 12*u - 4 - 10*ε)/11
def D (u ε : ℝ) := (84*u^2 - 126*u + 50 + 105*ε)/88

theorem axis_value (u ε t : ℝ) :
    axis (A u ε) (B u ε) (C u ε) (D u ε) t = t*(t-u)^2 + ε := by
  unfold axis symFour symSix A B C D
  ring

private def edge (u t : ℝ) := diagonal (A u 0) (B u 0) (C u 0) (D u 0) t

theorem edge_contact : edge contact threshold = 0 := by
  have eq (u t : ℝ) : 4 * edge u t = -u * (u*w₁ t - w₂ t) + (u*w₂ t - w₃ t) := by
    unfold edge diagonal symFour symSix A B C D w₁ w₂ w₃
    ring
  have h := eq contact threshold
  rw [mul_comm contact (w₁ _), first, mul_comm contact (w₂ _), second] at h
  linarith

private theorem edge_gain {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ threshold) :
    threshold - t ≤ edge contact t := by
  let u := contact
  let x := threshold
  let a := (47*u^2 - 75*u + 30)/2
  let b := (-175*u^2 + 272*u - 105)/4
  let c := (42*u^2 - 63*u + 23)/2
  have factor : edge u t - edge u x =
      (x-t) * (a + b*(t+x) + c*(t^2+t*x+x^2)) := by
    unfold edge diagonal symFour symSix A B C D a b c
    ring
  have hu : 0.4277 ≤ u ∧ u ≤ 0.4278 := contact_bounds
  have small : x ≤ 0.1048 := by unfold x; linarith [threshold_bounds.2]
  have ht : t ≤ x := hi
  have low : 0 ≤ u := by linarith [hu.1]
  have l := pow_le_pow_left₀ (by norm_num) hu.1 2
  have r := pow_le_pow_left₀ low hu.2 2
  have ha : 3 ≤ a := by unfold a; linarith [hu.2]
  have hb : -6 ≤ b := by unfold b; linarith [hu.1]
  have hc : 0 ≤ c := by unfold c; linarith [hu.2]
  have hx : 0 ≤ x := lo.trans ht
  have bound : 1 ≤ a + b*(t+x) + c*(t^2+t*x+x^2) := by
    have h := mul_le_mul_of_nonneg_right hb (add_nonneg lo hx)
    linarith only [ha, h, ht, small, mul_nonneg hc (show 0 ≤ t^2+t*x+x^2 by positivity)]
  have eq : edge u x = 0 := edge_contact
  rw [eq, sub_zero] at factor
  exact (le_mul_of_one_le_right (sub_nonneg.mpr ht) bound).trans_eq factor.symm

theorem diagonal_bound {s t : ℝ} (lo : 0 ≤ t) (hi : t ≤ s) (below : s < threshold)
    {ε : ℝ} (gap : ε = (threshold-s)/128) :
    ε ≤ diagonal (A contact ε) (B contact ε) (C contact ε) (D contact ε) t := by
  have eq : diagonal (A contact ε) (B contact ε) (C contact ε) (D contact ε) t =
      edge contact t - ε * w₀ t / 4 := by
    unfold edge diagonal symFour symSix A B C D w₀
    ring
  have cap : t ≤ 0.105 := by linarith [threshold_bounds.2]
  have h : w₀ t ≤ 8 := by
    unfold w₀
    linarith [pow_le_pow_left₀ lo cap 3, sq_nonneg t]
  rw [eq]
  linarith only [gap, hi, below, mul_le_mul_of_nonneg_left h (show 0 ≤ ε by linarith),
    edge_gain lo (hi.trans below.le)]

/-- The quartic stays positive even at a repeated root anywhere in the strip. -/
theorem leading_bound {t r ε : ℝ} (hi : t ≤ threshold)
    (right : r ≤ (1-t)^2) (pos : 0 ≤ ε) (small : ε ≤ 0.001) :
    0 ≤ symFour (A contact ε) (B contact ε) t r := by
  let p := (35*t^2-30*t+3)/8
  have cap : t ≤ 0.1048 := by linarith [threshold_bounds.2]
  have base : 0.0132*(1-t)^2 ≤ 0.357*p := by
    unfold p
    nlinarith only [cap, sq_nonneg (0.1048-t)]
  have hp : 0 ≤ p := by linarith [sq_nonneg (1-t)]
  obtain ⟨l,h⟩ := contact_bounds
  have l₂ := pow_le_pow_left₀ (by norm_num) l 2
  have h₂ := pow_le_pow_left₀ (by linarith) h 2
  have ha : 0.357 ≤ A contact ε := by unfold A; linarith
  have hb : -0.0132 ≤ B contact ε := by unfold B; linarith
  have neg : B contact ε ≤ 0 := by unfold B; linarith
  change 0 ≤ A contact ε * p + B contact ε * r
  linarith only [base, mul_le_mul_of_nonneg_right ha hp,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (1-t)), mul_le_mul_of_nonpos_left right neg]

end Critical

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
