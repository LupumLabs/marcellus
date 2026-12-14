import Navier.Semantics.FieldSampling
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Finite character observations of the real periodic transport generator. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel FieldSampling
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells]

def coefficient (ψ : AddChar (Fin cells) ℂ) : Field cells →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun q := ∑ j, (q j : ℂ) * ψ j
    map_add' q r := by simp [Complex.ofReal_add, add_mul, sum_add_distrib]
    map_smul' a q := by simp [Complex.real_smul, Finset.mul_sum, mul_assoc] }

@[simp] theorem coefficient_apply (ψ : AddChar (Fin cells) ℂ) (q : Field cells) :
    coefficient ψ q = ∑ j, (q j : ℂ) * ψ j := rfl

def symbol (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) : ℂ :=
  (c.right : ℝ) * ψ 1 + (c.left : ℝ) * ψ (-1) - ((c.right : ℝ) + c.left)

theorem coefficient_generator (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) (q : Field cells) :
    coefficient ψ (generator cells c q) = symbol c ψ * coefficient ψ q := by
  have right : (∑ j, (q ((finRotate cells).symm j) : ℂ) * ψ j) = ψ 1 * coefficient ψ q := by
    calc
      _ = ∑ j, (q j : ℂ) * ψ (finRotate cells j) := by
        simpa using (Equiv.sum_comp (finRotate cells)
          (fun j => (q ((finRotate cells).symm j) : ℂ) * ψ j)).symm
      _ = _ := by simp [finRotate_apply, ψ.map_add_eq_mul, coefficient,
        mul_sum, mul_left_comm, mul_comm]
  have left : (∑ j, (q (finRotate cells j) : ℂ) * ψ j) = ψ (-1) * coefficient ψ q := by
    calc
      _ = ∑ j, (q j : ℂ) * ψ ((finRotate cells).symm j) := by
        simpa using (Equiv.sum_comp (finRotate cells).symm
          (fun j => (q (finRotate cells j) : ℂ) * ψ j)).symm
      _ = _ := by simp [finRotate_symm_apply, sub_eq_add_neg, ψ.map_add_eq_mul, coefficient,
        mul_sum, mul_left_comm, mul_comm]
  simp only [coefficient_apply, generator_apply, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  rw [right, left]
  simp only [symbol, coefficient_apply]
  ring

theorem coefficient_evolve (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) (t : ℝ) (q : Field cells) :
    coefficient ψ (evolve c t q) = Complex.exp ((t : ℂ) * symbol c ψ) * coefficient ψ q := by
  let operator := t • generator cells c
  let evaluate := (coefficient ψ).comp (ContinuousLinearMap.apply ℝ (Field cells) q)
  have powers (n : ℕ) : coefficient ψ ((operator ^ n) q) =
      ((t : ℂ) * symbol c ψ) ^ n * coefficient ψ q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change coefficient ψ (t • generator cells c ((operator ^ n) q)) = _
      rw [map_smul, coefficient_generator, ih, pow_succ']
      simp [Complex.real_smul, mul_assoc]
  change evaluate (NormedSpace.exp operator) = _
  rw [NormedSpace.exp_eq_tsum ℝ,
    evaluate.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator),
    Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [map_smul]
  change ((n.factorial : ℝ)⁻¹) • coefficient ψ ((operator ^ n) q) = _
  rw [powers]
  simp [Complex.real_smul, smul_eq_mul, mul_assoc]

theorem reconstruct (q : Field cells) (i : Fin cells) :
    (q i : ℂ) = (cells : ℂ)⁻¹ * ∑ ψ : AddChar (Fin cells) ℂ, coefficient ψ q * ψ (-i) := by
  have inverse : (∑ ψ : AddChar (Fin cells) ℂ, coefficient ψ q * ψ (-i)) = (cells : ℂ) * q i := by
    calc
      _ = ∑ j, (q j : ℂ) * ∑ ψ : AddChar (Fin cells) ℂ, ψ (j - i) := by
        simp only [coefficient_apply, sum_mul, Finset.mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul]
        rw [sum_comm]
        simp only [mul_assoc]
      _ = _ := by simp [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_comm]
  rw [inverse, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne cells)), one_mul]

theorem evolve_formula (c : Coefficients) (t : ℝ) (q : Field cells) (i : Fin cells) :
    (evolve c t q i : ℂ) = (cells : ℂ)⁻¹ * ∑ ψ : AddChar (Fin cells) ℂ,
      Complex.exp ((t : ℂ) * symbol c ψ) * coefficient ψ q * ψ (-i) := by
  rw [reconstruct]
  simp_rw [coefficient_evolve]
theorem symbol_zero (c : Coefficients) : symbol c (0 : AddChar (Fin cells) ℂ) = 0 := by
  simp [symbol]

theorem symbol_re (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) :
    (symbol c ψ).re = ((c.right : ℝ) + c.left) * ((ψ 1).re - 1) := by
  simp [symbol, ψ.map_neg_eq_conj, Complex.mul_re]
  ring

theorem symbol_im (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) :
    (symbol c ψ).im = ((c.right : ℝ) - c.left) * (ψ 1).im := by
  simp [symbol, ψ.map_neg_eq_conj, Complex.mul_im]
  ring

theorem symbol_re_nonpositive (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) :
    (symbol c ψ).re ≤ 0 := by
  rw [symbol_re]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((Complex.re_le_norm _).trans_eq (ψ.norm_apply _)))

theorem multiplier_norm (c : Coefficients) (ψ : AddChar (Fin cells) ℂ) (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * symbol c ψ)‖ =
      Real.exp (t * ((c.right : ℝ) + c.left) * ((ψ 1).re - 1)) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, symbol_re, mul_assoc]

def spectralSum (c : Coefficients) (t : ℝ) : ℝ :=
  ∑ ψ : AddChar (Fin cells) ℂ, Real.exp (t * (symbol c ψ).re)

theorem spectralSum_positive (c : Coefficients) (t : ℝ) :
    0 < spectralSum (cells := cells) c t :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem spectralSum_zero (c : Coefficients) : spectralSum (cells := cells) c 0 = cells := by
  simp [spectralSum, AddChar.card_eq]

theorem spectralSum_constant_mode (c : Coefficients) (t : ℝ) :
    1 ≤ spectralSum (cells := cells) c t := by
  have bound := single_le_sum (f := fun ψ : AddChar (Fin cells) ℂ =>
    Real.exp (t * (symbol c ψ).re)) (fun _ _ => (Real.exp_pos _).le) (mem_univ 0)
  simpa [symbol_zero, spectralSum] using bound

theorem spectralSum_le_cells (c : Coefficients) {t : ℝ} (time : 0 ≤ t) :
    spectralSum (cells := cells) c t ≤ cells := by
  calc
    _ ≤ ∑ _ : AddChar (Fin cells) ℂ, (1 : ℝ) := by
      apply sum_le_sum
      intro ψ _
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos time (symbol_re_nonpositive c ψ))
    _ = _ := by simp [AddChar.card_eq]

theorem coefficient_norm (ψ : AddChar (Fin cells) ℂ) (q : Field cells) :
    ‖coefficient ψ q‖ ≤ AmountComparison.amount q := by
  calc
    _ ≤ ∑ j, ‖(q j : ℂ) * ψ j‖ := norm_sum_le _ _
    _ = _ := by simp [ψ.norm_apply, AmountComparison.amount]

theorem evolve_bound (c : Coefficients) (t : ℝ) (q : Field cells) (i : Fin cells) :
    |evolve c t q i| ≤ (cells : ℝ)⁻¹ * spectralSum (cells := cells) c t *
      AmountComparison.amount q := by
  have positive : 0 ≤ (cells : ℝ) := Nat.cast_nonneg _
  calc
    _ = ‖(evolve c t q i : ℂ)‖ := by simp
    _ = ‖(cells : ℂ)⁻¹ * ∑ ψ : AddChar (Fin cells) ℂ,
        Complex.exp ((t : ℂ) * symbol c ψ) * coefficient ψ q * ψ (-i)‖ := by rw [evolve_formula]
    _ ≤ (cells : ℝ)⁻¹ * ∑ ψ : AddChar (Fin cells) ℂ,
        Real.exp (t * (symbol c ψ).re) * AmountComparison.amount q := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr positive)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro ψ _
      rw [norm_mul, norm_mul, ψ.norm_apply, mul_one, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (coefficient_norm ψ q) (Real.exp_pos _).le
    _ = _ := by rw [← sum_mul, mul_assoc]; rfl

end
end Navier.Semantics.CyclicSpectrum

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_apply

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_generator

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_evolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_evolve

/-- info: 'Navier.Semantics.CyclicSpectrum.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.reconstruct

/-- info: 'Navier.Semantics.CyclicSpectrum.evolve_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.evolve_formula

/-- info: 'Navier.Semantics.CyclicSpectrum.symbol_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.symbol_zero

/-- info: 'Navier.Semantics.CyclicSpectrum.symbol_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.symbol_re

/-- info: 'Navier.Semantics.CyclicSpectrum.symbol_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.symbol_im

/-- info: 'Navier.Semantics.CyclicSpectrum.symbol_re_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.symbol_re_nonpositive

/-- info: 'Navier.Semantics.CyclicSpectrum.multiplier_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.multiplier_norm

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_positive

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_zero

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_constant_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_constant_mode

/-- info: 'Navier.Semantics.CyclicSpectrum.spectralSum_le_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.spectralSum_le_cells

/-- info: 'Navier.Semantics.CyclicSpectrum.coefficient_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.coefficient_norm

/-- info: 'Navier.Semantics.CyclicSpectrum.evolve_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.evolve_bound
