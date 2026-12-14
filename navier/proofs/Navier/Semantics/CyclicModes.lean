import Navier.Semantics.CyclicMultiplier
import Navier.Semantics.CyclicStencil

/-! Real Fourier fields and their exact finite-grid evolution. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel FieldSampling
open scoped NNReal Fin.IntCast

noncomputable section

variable {cells : ℕ} [NeZero cells]

def mode (ψ : AddChar (Fin cells) ℂ) : ℂ →L[ℝ] Field cells :=
  LinearMap.toContinuousLinearMap {
    toFun a j := (a * ψ (-j)).re
    map_add' a b := by ext j; simp [add_mul]
    map_smul' a b := by ext j; simp [Complex.real_smul, mul_assoc] }

@[simp] theorem mode_apply (ψ : AddChar (Fin cells) ℂ) (a : ℂ) (j : Fin cells) :
    mode ψ a j = (a * ψ (-j)).re := rfl

theorem mode_norm (ψ : AddChar (Fin cells) ℂ) (a : ℂ) : ‖mode ψ a‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro j
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, ψ.norm_apply, mul_one])

theorem generator_mode (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) (a : ℂ) :
    generator cells c (mode ψ a) = mode ψ (symbol c ψ * a) := by
  ext j
  simp only [generator_apply, mode_apply, finRotate_symm_apply, finRotate_apply,
    neg_add_rev, sub_eq_add_neg, ψ.map_add_eq_mul, neg_neg]
  simp only [symbol, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, zero_mul,
    add_zero, sub_zero]
  ring

theorem evolve_mode (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) (t : ℝ) (a : ℂ) :
    evolve c t (mode ψ a) = mode ψ (Complex.exp ((t : ℂ) * symbol c ψ) * a) := by
  let operator := t • generator cells c
  let evaluate := ContinuousLinearMap.apply ℝ (Field cells) (mode ψ a)
  have powers (n : ℕ) : (operator ^ n) (mode ψ a) =
      mode ψ ((((t : ℂ) * symbol c ψ) ^ n) * a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change t • generator cells c (mode ψ _) = _
      rw [generator_mode, ← map_smul, pow_succ']
      congr 1
      simp [Complex.real_smul, mul_assoc]
  change evaluate (NormedSpace.exp operator) = _
  rw [NormedSpace.exp_eq_tsum ℝ, evaluate.map_tsum (NormedSpace.expSeries_summable' operator)]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ, ← tsum_mul_right,
    (mode ψ).map_tsum ((NormedSpace.expSeries_summable' ((t : ℂ) * symbol c ψ)).mul_right a)]
  apply tsum_congr
  intro n
  rw [map_smul]
  change (n.factorial : ℝ)⁻¹ • ((operator ^ n) (mode ψ a)) = _
  rw [powers, ← map_smul]
  congr 1
  simp [Complex.real_smul, smul_eq_mul, mul_assoc]

theorem frequency_intCast_apply (k j : ℤ) :
    frequency (k : Fin cells) (j : Fin cells) =
      Complex.exp ((((2 * Real.pi * k * j / cells : ℝ) : ℂ) * Complex.I)) := by
  change (AddChar.circleEquivComplex (AddChar.zmod cells (ZMod.finEquiv cells (k : Fin cells))))
    (ZMod.finEquiv cells (j : Fin cells)) = _
  have cast (n : ℤ) : ZMod.finEquiv cells (n : Fin cells) = (n : ZMod cells) := by
    cases cells with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [cast, cast]
  change (AddChar.zmod cells (k : ZMod cells) (j : ZMod cells) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem sample_mode (w : Field cells) (ψ : AddChar (Fin cells) ℂ) (a : ℂ) :
    sample w (mode ψ a) = (a * star (coefficient ψ w)).re := by
  have conjugate : star (coefficient ψ w) = ∑ j, (w j : ℂ) * ψ (-j) := by
    simp [coefficient_apply, ψ.map_neg_eq_conj]
  rw [conjugate, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [mode_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem normalized_coefficient_norm (w : Field cells) (nonnegative : ∀ j, 0 ≤ w j)
    (total : ∑ j, w j = 1) (ψ : AddChar (Fin cells) ℂ) : ‖coefficient ψ w‖ ≤ 1 := by
  have mass : AmountComparison.amount w = 1 := by
    simp only [AmountComparison.amount, abs_of_nonneg (nonnegative _), total]
  exact (coefficient_norm ψ w).trans_eq mass

end
end Navier.Semantics.CyclicSpectrum

/-- info: 'Navier.Semantics.CyclicSpectrum.mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.mode

/-- info: 'Navier.Semantics.CyclicSpectrum.mode_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.mode_apply

/-- info: 'Navier.Semantics.CyclicSpectrum.mode_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.mode_norm

/-- info: 'Navier.Semantics.CyclicSpectrum.generator_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.generator_mode

/-- info: 'Navier.Semantics.CyclicSpectrum.evolve_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.evolve_mode

/-- info: 'Navier.Semantics.CyclicSpectrum.frequency_intCast_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.frequency_intCast_apply

/-- info: 'Navier.Semantics.CyclicSpectrum.sample_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.sample_mode

/-- info: 'Navier.Semantics.CyclicSpectrum.normalized_coefficient_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.normalized_coefficient_norm
