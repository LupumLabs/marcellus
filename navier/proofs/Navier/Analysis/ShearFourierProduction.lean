import Navier.Analysis.ShearFourierSpace
import Navier.Analysis.ShearFlow

/-!
# Production in the full three-dimensional Fourier space

The streamwise transport is skew after translation of the vertical
index. Its two sums converge absolutely for finite dissipation. For the
shear term, charge half of each product to each endpoint component.
The two neighbors then cost one copy of the energy sum. The spectral
gap on mean-zero fields reduces the rate from six to five.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

private abbrev dz : Wave := (0, 0, 1)

variable (x : Wave → Vec)

/-- Rate from the two neighboring vertical velocities before the factor
of minus six from the base gradient. -/
def shearTerm (l : Wave) : ℝ :=
  (conj (x l 0) * (x (l - dz) 2 + x (l + dz) 2)).re

/-- Half the total linear pairing. -/
def production : ℝ :=
  (-(∑' l, weight l * ‖x l‖^2) - 6 * ∑' l, shearTerm x l) / 2

/-- Transport by the maintained flow, before subtraction in the equation. -/
def advectionTerm (l : Wave) : ℝ :=
  6 * (l.1 : ℝ) * ⟪x l, x (l - dz) - x (l + dz)⟫_ℝ

private def flux (l : Wave) : ℝ :=
  6 * (l.1 : ℝ) * ⟪x l, x (l - dz)⟫_ℝ

private theorem adv_flux (l : Wave) : advectionTerm x l = flux x l - flux x (l + dz) := by
  simp only [advectionTerm, flux, add_sub_cancel_right, inner_sub_right, mul_sub]
  rw [real_inner_comm (x l) (x (l + dz))]
  simp [dz]

variable (hx : Summable fun l => ‖x l‖^2)
  (hd : Summable fun l => weight l * ‖x l‖^2)

include hx hd in
private theorem flux_sum : Summable (flux x) := by
  have hm : Summable fun l => ‖x (l - dz)‖^2 := (Equiv.subRight dz).summable_iff.mpr hx
  refine ((hd.add hm).mul_left 3).of_norm_bounded fun l => ?_
  rw [flux, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans ?_
  have h : (l.1 : ℝ)^2 ≤ weight l := by
    unfold weight
    linarith [sq_nonneg (l.2.1 : ℝ), sq_nonneg (l.2.2 : ℝ)]
  have e := sq_nonneg (|(l.1 : ℝ)| * ‖x l‖ - ‖x (l - dz)‖)
  rw [sub_sq, mul_pow, sq_abs] at e
  linarith only [e, mul_le_mul_of_nonneg_right h (sq_nonneg ‖x l‖)]

include hx hd in
theorem advectionTerm_summable : Summable (advectionTerm x) := by
  have h := flux_sum x hx hd
  simp only [show advectionTerm x = fun l => flux x l - flux x (l + dz) from funext (adv_flux x)]
  exact h.sub ((Equiv.addRight dz).summable_iff.mpr h)

include hx hd in
theorem advection_cancel : (∑' l, advectionTerm x l) = 0 := by
  have h := (flux_sum x hx hd).hasSum
  simp only [adv_flux]
  exact (h.sub ((Equiv.addRight dz).hasSum_iff.mpr h)).tsum_eq.trans (sub_self _)

private def charge (l : Wave) : ℝ :=
  ‖x l 0‖^2 + (‖x (l - dz) 2‖^2 + ‖x (l + dz) 2‖^2) / 2

private theorem shear_charge (l : Wave) : ‖shearTerm x l‖ ≤ charge x l := by
  rw [shearTerm, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  unfold charge
  linarith only [sq_nonneg (‖x l 0‖ - ‖x (l - dz) 2‖),
    sq_nonneg (‖x l 0‖ - ‖x (l + dz) 2‖)]

include hx in
private theorem component_sq_sum (i : Fin 3) : Summable fun l => ‖x l i‖^2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l =>
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x l) i) _) hx

include hx in
private theorem charge_sum : HasSum (charge x) (∑' l, (‖x l 0‖^2 + ‖x l 2‖^2)) := by
  have h := component_sq_sum x hx 0
  have h' := component_sq_sum x hx 2
  have hm := (Equiv.subRight dz).hasSum_iff.mpr h'.hasSum
  have hp := (Equiv.addRight dz).hasSum_iff.mpr h'.hasSum
  rw [h.tsum_add h', show (∑' l, ‖x l 2‖^2) =
    ((∑' l, ‖x l 2‖^2) + (∑' l, ‖x l 2‖^2)) / 2 by ring]
  exact h.hasSum.add ((hm.add hp).div_const 2)

include hx in
theorem shearTerm_summable : Summable (shearTerm x) :=
  (charge_sum x hx).summable.of_norm_bounded (shear_charge x)

include hx in
theorem shearTerm_bound : |∑' l, shearTerm x l| ≤ ∑' l, ‖x l‖^2 := by
  have hc := charge_sum x hx
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (shearTerm_summable x hx).norm).trans ?_
  refine (((shearTerm_summable x hx).norm.tsum_le_tsum (shear_charge x) hc.summable).trans_eq
    hc.tsum_eq).trans ?_
  refine ((component_sq_sum x hx 0).add (component_sq_sum x hx 2)).tsum_le_tsum ?_ hx
  intro l
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  linarith [sq_nonneg ‖x l 1‖]

private theorem weight_one {l : Wave} (hl : l ≠ 0) : 1 ≤ weight l := by
  obtain ⟨a, b, c⟩ := l
  have h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    simpa [Prod.ext_iff, or_iff_not_imp_left] using hl
  change 1 ≤ (a : ℝ)^2 + (b : ℝ)^2 + (c : ℝ)^2
  exact_mod_cast (show (1 : ℤ) ≤ a^2 + b^2 + c^2 by
    have := sq_nonneg a
    have := sq_nonneg b
    have := sq_nonneg c
    rcases h with ha | hb | hc
    · have := sq_pos_of_ne_zero ha; omega
    · have := sq_pos_of_ne_zero hb; omega
    · have := sq_pos_of_ne_zero hc; omega)

include hx hd in
theorem production_le (hm : x 0 = 0) :
    production x ≤ 5 * ((∑' l, ‖x l‖^2) / 2) := by
  have h : (∑' l, ‖x l‖^2) ≤ ∑' l, weight l * ‖x l‖^2 := by
    refine hx.tsum_le_tsum (fun l => ?_) hd
    by_cases hl : l = 0
    · simp [hl, hm]
    exact le_mul_of_one_le_left (sq_nonneg _) (weight_one hl)
  unfold production
  linarith only [h, (abs_le.mp (shearTerm_bound x hx)).1]

include hx in
theorem dissipation_le :
    (∑' l, weight l * ‖x l‖^2) / 2 ≤ 6 * ((∑' l, ‖x l‖^2) / 2) + |production x| := by
  have h := neg_le_abs (production x)
  unfold production at h ⊢
  linarith only [h, (abs_le.mp (shearTerm_bound x hx)).1]

/-- The full amplitude-twelve linear right-hand side before pressure. -/
def linearRate (l : Wave) : Vec :=
  (-weight l) • x l - (6 * (l.1 : ℝ)) • (x (l - dz) - x (l + dz)) -
    (6 : ℝ) • EuclideanSpace.single 0 (x (l - dz) 2 + x (l + dz) 2)

private theorem linearRate_inner (l : Wave) :
    ⟪x l, linearRate x l⟫_ℝ =
      -(weight l * ‖x l‖^2) - advectionTerm x l - 6 * shearTerm x l := by
  rw [linearRate, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, neg_mul, real_inner_smul_right, real_inner_smul_right,
    PiLp.inner_apply (𝕜 := ℝ) (x l) (EuclideanSpace.single 0 (x (l - dz) 2 + x (l + dz) 2))]
  simp only [Fin.sum_univ_three, PiLp.single_apply, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, inner_zero_right, add_zero]
  rw [real_inner_eq_re_inner ℂ (x l 0), RCLike.inner_apply,
    mul_comm (x (l - dz) 2 + x (l + dz) 2)]
  rfl

include hx hd in
theorem linearRate_sum :
    HasSum (fun l => ⟪x l, linearRate x l⟫_ℝ) (2 * production x) := by
  have ha := (advectionTerm_summable x hx hd).hasSum
  rw [advection_cancel x hx hd] at ha
  simp only [linearRate_inner]
  rw [show 2 * production x =
      -(∑' l, weight l * ‖x l‖^2) - 0 - 6 * ∑' l, shearTerm x l by unfold production; ring]
  exact (hd.hasSum.neg.sub ha).sub ((shearTerm_summable x hx).hasSum.mul_left 6)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.advectionTerm_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.advectionTerm_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.advection_cancel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.advection_cancel

/-- info: 'Navier.Shear.Nonlinear.Fourier.shearTerm_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shearTerm_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.shearTerm_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shearTerm_bound

/-- info: 'Navier.Shear.Nonlinear.Fourier.production_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.production_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.dissipation_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dissipation_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.linearRate_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.linearRate_sum
