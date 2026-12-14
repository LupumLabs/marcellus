import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
#. Quartic optimization at a fixed first-plane gap

After fixing the first phase, the tangent splits into the second complex
plane and its orthogonal complement H. The projection of the isolated
tangent on the imaginary axis of that plane is -α.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def kappa (k₀ d w : ℝ) : ℝ := k₀ + w / (1 - w) * d ^ 2

/-- Clear the squared gains G and B with a strictly positive factor. -/
theorem scaled_kappa {G B N M w : ℝ} (hg : 0 < G) (hb : 0 < B) (hw : w < 1) :
    ((1 - w) * G ^ 2 * B) * kappa (N / G ^ 2) (M / (G * Real.sqrt B)) w =
      (1 - w) * N * B + w * M ^ 2 := by
  unfold kappa
  rw [div_pow, mul_pow, Real.sq_sqrt hb.le]
  have gap := sub_pos.mpr hw
  field_simp

def bestTangent (α β w : ℝ) : ℂ := ↑((w * β - α) / (1 - w)) * Complex.I

def planeScore (α β w : ℝ) (b : ℂ) : ℝ :=
  -‖b‖ ^ 2 - 2 * α * b.im + w * ‖b + ↑β * Complex.I‖ ^ 2

variable {k₀ d w : ℝ}

/-- The isolated maximum on the plane already includes α². -/
theorem plane_loss (hw : w < 1) (α β : ℝ) (b : ℂ) :
    kappa (α ^ 2) (β - α) w - planeScore α β w b =
      (1 - w) * ‖b - bestTangent α β w‖ ^ 2 := by
  have gap := sub_pos.mpr hw
  simp only [kappa, planeScore, bestTangent, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, mul_one, sub_zero, add_zero]
  field_simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- F is the frozen coefficient and q represents the perpendicular derivative. -/
def tangentScore (F α β w : ℝ) (q z : H) (b : ℂ) : ℝ :=
  F + 2 * ⟪q, z⟫_ℝ - ‖z‖ ^ 2 + planeScore α β w b

theorem tangent_loss (hw : w < 1) (F α β : ℝ) (q z : H) (b : ℂ) :
    kappa (F + ‖q‖ ^ 2 + α ^ 2) (β - α) w - tangentScore F α β w q z b =
      ‖z - q‖ ^ 2 + (1 - w) * ‖b - bestTangent α β w‖ ^ 2 := by
  rw [← plane_loss hw, norm_sub_sq_real, real_inner_comm q z]
  unfold tangentScore kappa
  ring

theorem tangent_eq_iff (hw : w < 1) (F α β : ℝ) (q z : H) (b : ℂ) :
    tangentScore F α β w q z b = kappa (F + ‖q‖ ^ 2 + α ^ 2) (β - α) w ↔
      z = q ∧ b = bestTangent α β w := by
  rw [eq_comm, ← sub_eq_zero, tangent_loss hw]
  have gap := sub_pos.mpr hw
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)]
  simp [gap.ne', sub_eq_zero]

theorem tangent_sharp (hw : w < 1) (F α β : ℝ) (q : H) :
    IsGreatest {v : ℝ | ∃ (z : H) (b : ℂ), tangentScore F α β w q z b = v}
      (kappa (F + ‖q‖ ^ 2 + α ^ 2) (β - α) w) := by
  refine ⟨⟨q, bestTangent α β w, (tangent_eq_iff hw ..).mpr ⟨rfl, rfl⟩⟩, ?_⟩
  rintro _ ⟨z, b, rfl⟩
  have gap := sub_pos.mpr hw
  rw [← sub_nonneg, tangent_loss hw]
  positivity

def threshold (k₀ d : ℝ) : ℝ := -k₀ / (d ^ 2 - k₀)

theorem threshold_mem (h₀ : k₀ < 0) (hd : d ≠ 0) :
    threshold k₀ d ∈ Ioo (0 : ℝ) 1 := by
  have sq := sq_pos_of_ne_zero hd
  have pos := sub_pos.mpr (h₀.trans sq)
  exact ⟨div_pos (neg_pos.mpr h₀) pos, (div_lt_iff₀ pos).mpr (by linarith only [sq])⟩

theorem fixed_sign (h₀ : k₀ < 0) (hw : w < 1) :
    (kappa k₀ d w < 0 ↔ w < threshold k₀ d) ∧
    (kappa k₀ d w = 0 ↔ w = threshold k₀ d) ∧
    (0 < kappa k₀ d w ↔ threshold k₀ d < w) := by
  have gap := sub_pos.mpr hw
  have num := sub_pos.mpr (h₀.trans_le (sq_nonneg d))
  have scale := div_pos num gap
  have factor : kappa k₀ d w = (d ^ 2 - k₀) / (1 - w) * (w - threshold k₀ d) := by
    unfold kappa threshold
    field_simp
    ring
  rw [factor, mul_sub, sub_neg, sub_eq_zero, sub_pos, mul_lt_mul_iff_right₀ scale,
    mul_right_inj' scale.ne', mul_lt_mul_iff_right₀ scale]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem kappa_strictMono (k₀ : ℝ) (hd : d ≠ 0) :
    StrictMonoOn (kappa k₀ d) (Iio 1) := by
  intro u hu v hv h
  unfold kappa
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_ne_zero hd)
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)]
  linarith only [h]

/-- The same isolated optimum gives opposite signs at one fifth when
the imaginary projection is reversed. Here F = -2, q = 0 and β = 2. -/
theorem phase_sign_control :
    let value := fun α w : ℝ => kappa (-2 + α ^ 2) (2 - α) w
    value 1 0 = value (-1) 0 ∧ value 1 (1 / 5) < 0 ∧ 0 < value (-1) (1 / 5) := by
  norm_num [kappa]

/-- The sixth-order allowance must be smaller than the quartic margin. -/
theorem fixed_sign_transfer {J ε C : ℝ} (hε : 0 < ε) (h₀ : k₀ < 0) (hw : w < 1)
    (err : |J - ε ^ 2 - ε ^ 4 * kappa k₀ d w| ≤ C * ε ^ 6)
    (margin : C * ε ^ 2 < |kappa k₀ d w|) :
    (J < ε ^ 2 ↔ w < threshold k₀ d) ∧ (ε ^ 2 < J ↔ threshold k₀ d < w) := by
  obtain ⟨lo, _, hi⟩ := fixed_sign (d := d) h₀ hw
  rw [← lo, ← hi]
  have hC := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans err) (pow_pos hε 6)
  have slack : 0 ≤ C * ε ^ 2 := by positivity
  obtain ⟨left, right⟩ := abs_le.mp err
  rcases lt_abs.mp margin with pos | neg
  · have good : ε ^ 2 < J := by
      linarith only [left, mul_lt_mul_of_pos_left pos (pow_pos hε 4)]
    have strict := slack.trans_lt pos
    simp [good, strict, not_lt.mpr good.le, not_lt.mpr strict.le]
  · have bad : J < ε ^ 2 := by
      linarith only [right, mul_lt_mul_of_pos_left neg (pow_pos hε 4)]
    have strict : kappa k₀ d w < 0 := by linarith only [slack, neg]
    simp [bad, strict, not_lt.mpr bad.le, not_lt.mpr strict.le]

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.scaled_kappa' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.scaled_kappa

/-- info: 'Navier.Shear.Nonlinear.Crossover.tangent_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.tangent_sharp

/-- info: 'Navier.Shear.Nonlinear.Crossover.tangent_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.tangent_eq_iff

/-- info: 'Navier.Shear.Nonlinear.Crossover.threshold_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.threshold_mem

/-- info: 'Navier.Shear.Nonlinear.Crossover.fixed_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.fixed_sign

/-- info: 'Navier.Shear.Nonlinear.Crossover.kappa_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.kappa_strictMono

/-- info: 'Navier.Shear.Nonlinear.Crossover.phase_sign_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.phase_sign_control

/-- info: 'Navier.Shear.Nonlinear.Crossover.fixed_sign_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.fixed_sign_transfer
