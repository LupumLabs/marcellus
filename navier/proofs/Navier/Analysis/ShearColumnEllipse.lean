import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# An early-time lower test for the strong affine defect

Use only the first 1/256 time unit. D and E are the largest base
and tangent errors there. G is the space-time gradient norm of
the base error. The strong force is tested against the time average
on the output disk of radius 32. No support condition is imposed on
either error. The integrated energy and Fourier tests remain inputs.
-/

namespace Navier.Shear.Nonlinear.Column.Ellipse

set_option autoImplicit false
noncomputable section

structure Data where
  base : ℝ
  linear : ℝ
  strain : ℝ
  size : ℝ
  sup : ℝ
  meanSq : ℝ

structure Bounds (a : Data) : Prop where
  base : a.base ≤ 0.00000000002
  linear : a.linear ≤ 0.00000018
  strain : a.strain ≤ 6
  size : a.size ≤ 2.1
  sup : a.sup ≤ 52
  meanSq : 248.8 ≤ a.meanSq

/-- At the time of maximum tangent error, g is the gradient norm
up to that time. Move the derivative in both mixed stresses onto
the error. The last term uses the mean-free L⁴ inequality. -/
structure Energy (a : Data) (D G E g : ℝ) : Prop where
  pos : 0 ≤ D ∧ 0 ≤ G ∧ 0 ≤ E ∧ 0 ≤ g
  base : max (D^2) (2*G^2) ≤ 0.000000000002^2 +
    2*a.strain/256 * D^2 + 2*a.base*D
  tangent : E^2 + 2*g^2 ≤ 0.000000000002^2 + 2*a.strain/256 * E^2 +
    2*a.linear*E + 2*(2*a.sup/16 * D + 10*G*E)*g

variable {a : Data} {D G E g : ℝ}

theorem Energy.small (test : Energy a D G E g) (b : Bounds a) : E ≤ 0.0000005 := by
  obtain ⟨pd,pg,pe,ph⟩ := test.pos
  have row : max (D^2) (2*G^2) ≤ 0.000000000002^2 + 12/256*D^2 + 0.00000000004*D := by
    linarith only [test.base, mul_le_mul_of_nonneg_right b.strain (sq_nonneg D),
      mul_le_mul_of_nonneg_right b.base pd]
  have d : D ≤ 0.00000000005 := by
    by_contra! high
    nlinarith only [(le_max_left _ _).trans row, high, sq_nonneg (D - 0.00000000005)]
  have m : G ≤ 0.00000000005 := by
    by_contra! high
    nlinarith only [(le_max_right _ _).trans row, high,
      sq_le_sq' (by linarith : -0.00000000005 ≤ D) d, d, sq_nonneg (G-0.00000000005)]
  have mix : 2*a.sup/16 * D + 10*G*E ≤ 0.000000001 + 0.000000001*E := by
    linarith only [d, mul_le_mul_of_nonneg_right b.sup pd, pe,
      mul_le_mul_of_nonneg_right m pe]
  by_contra! high
  linarith only [test.tangent, mul_le_mul_of_nonneg_right b.strain (sq_nonneg E),
    mul_le_mul_of_nonneg_right b.linear pe, mul_le_mul_of_nonneg_right mix ph,
    sq_nonneg (g-(0.000000001+0.000000001*E)), sq_nonneg g,
    sq_nonneg (E-0.0000005), high]

/-- One coefficient costs at most 2|q| times the product of the
two energy norms. The disk fits in a 65 by 65 square. M and N are
the trial and actual projected time means. K is the full L² force. -/
structure Observation (a : Data) (E M N K : ℝ) : Prop where
  size : 0 ≤ M
  trial : a.meanSq ≤ M^2
  stress : M ≤ N + 65*64*E*(2*a.size+E)
  time : N ≤ 16*K

theorem force {M N K : ℝ} (test : Energy a D G E g) (b : Bounds a)
    (obs : Observation a E M N K) : 0.985 < K := by
  have m : 15.772 < M := by
    by_contra! low
    linarith only [sq_le_sq' (by linarith [obs.size] : -15.772 ≤ M) low, obs.trial,b.meanSq]
  have e := test.small b
  have p := test.pos.2.2.1
  have u := mul_le_mul_of_nonneg_left b.size p
  linarith only [obs.stress,obs.time,m,u,e,sq_le_sq' (by linarith : -0.0000005 ≤ E) e]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Averaging the two residual vectors removes even a large linear
tangent defect. Both signs must pass a uniform gate. -/
theorem either_sign (R L Q : X) (b : ℝ) :
    b^2 * ‖Q‖ ≤ ‖R‖ + max (‖R + L + b^2 • Q‖) (‖R - L + b^2 • Q‖) := by
  let P := R + L + b^2 • Q
  let N := R - L + b^2 • Q
  have id : (2:ℝ) • (b^2 • Q) = P+N - (2:ℝ) • R := by unfold P N; module
  have h := (norm_sub_le (P+N) ((2:ℝ) • R)).trans
    (add_le_add_left (norm_add_le P N) _)
  rw [← id,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg b)] at h
  norm_num at h
  change _ ≤ ‖R‖ + max ‖P‖ ‖N‖
  linarith only [h,le_max_left ‖P‖ ‖N‖,le_max_right ‖P‖ ‖N‖]

/-- The 2000-penalty test already fails at radius 0.016 without
tail and at radius 0.014 with tail 0.10. The 10-penalty comparison
on a four-dimensional span uses a different test. -/
theorem excluded (R L Q : X) (base : ‖R‖ ≤ 0.00000001) (large : 0.98 ≤ ‖Q‖)
    {b r : ℝ} (point : 0.016 ≤ b ∨ (0.014 ≤ b ∧ 0.10 ≤ r)) :
    0.01^2 < 2000 * (max (‖R+L+b^2 • Q‖) (‖R-L+b^2 • Q‖))^2 +
      (0.001 + 1/325)*r^2 := by
  let u := max (‖R+L+b^2 • Q‖) (‖R-L+b^2 • Q‖)
  have h : 0.98*b^2 ≤ 0.00000001+u := by
    linarith only [mul_le_mul_of_nonneg_left large (sq_nonneg b),
      either_sign R L Q b, base]
  change _ < 2000*u^2 + _
  rcases point with h₁|⟨h₁,h₂⟩
  · have l : 0.00025 ≤ u := by nlinarith only [h,h₁,sq_nonneg (b-0.016)]
    linarith only [sq_le_sq' (by linarith : -u ≤ 0.00025) l,sq_nonneg r]
  · have l : 0.00019 ≤ u := by nlinarith only [h,h₁,sq_nonneg (b-0.014)]
    linarith only [sq_le_sq' (by linarith : -u ≤ 0.00019) l,
      sq_le_sq' (by linarith : -r ≤ 0.10) h₂]

end
end Navier.Shear.Nonlinear.Column.Ellipse

/-- info: 'Navier.Shear.Nonlinear.Column.Ellipse.Energy.small' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ellipse.Energy.small

/-- info: 'Navier.Shear.Nonlinear.Column.Ellipse.force' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ellipse.force

/-- info: 'Navier.Shear.Nonlinear.Column.Ellipse.either_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ellipse.either_sign

/-- info: 'Navier.Shear.Nonlinear.Column.Ellipse.excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ellipse.excluded
