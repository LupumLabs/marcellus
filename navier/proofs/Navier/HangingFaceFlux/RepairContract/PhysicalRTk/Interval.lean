import Navier.FreeSurface.PiecewisePolynomial
import Navier.HangingFaceFlux.RepairContract.HangingTrace
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.Integral

/-! Exact rational calculus in cell-local monomials on `[0,1]` for the order-k five-cell patch.
`integral01` is computable on coefficient vectors and `integral a b` is the rational primitive
difference of a polynomial on `[a,b]`; both equal Mathlib interval integrals
(`integral01_eq_integral`, `integral_eq_intervalIntegral`). The halves identities restrict with
`lowerHalf` and `upperHalf` and weigh each half by `1/2`. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Polynomial MeasureTheory
open Navier.Semantics.FreeSurfacePolynomial (moment moment_add integral_eval)
open Navier.Semantics.FreeSurfacePolynomialDenotation (forwardRat forwardRat_add forwardRat_smul
  forwardRat_sub moment_smul moment_sub moment_monomial)
open Navier.FreeSurface.PiecewisePolynomial (dense dense_moment dense_product_moment forward_derivative
  forward_left forward_right moment_sum)
open FiniteComparison.SplitRT0 (polynomialProductMoment polynomialValue
  polynomialProductMoment_eq_integral)

/-- The moment formula `Σ aᵢ/(i+1)` of a low-to-high coefficient vector. -/
def integral01 {n : ℕ} (a : Fin n → ℚ) : ℚ := ∑ i, a i / (i.val + 1 : ℚ)

/-- Coefficients of the lower half trace `p(s/2)`. -/
def lowerCoeff {n : ℕ} (a : Fin n → ℚ) (i : Fin n) : ℚ := a i / 2 ^ i.val

/-- Translation by one: coefficients of `p(s+1)`. -/
def shiftCoeff {n : ℕ} (a : Fin n → ℚ) (j : Fin n) : ℚ := ∑ i : Fin n, (i.val.choose j.val : ℚ) * a i

/-- Coefficients of the upper half trace `p((1+s)/2)`. -/
def upperCoeff {n : ℕ} (a : Fin n → ℚ) : Fin n → ℚ := shiftCoeff (lowerCoeff a)

theorem integral01_eq_moment {n : ℕ} (a : Fin n → ℚ) : integral01 a = moment (dense a) :=
  (dense_moment a).symm

theorem polynomialProductMoment_eq_moment {m n : ℕ} (a : Fin m → ℚ) (b : Fin n → ℚ) :
    polynomialProductMoment a b = moment (dense a * dense b) :=
  (dense_product_moment a b).symm

/-- `integral01 a` equals the interval integral of `polynomialValue a` over `[0,1]`. -/
theorem integral01_eq_integral {n : ℕ} (a : Fin n → ℚ) :
    (integral01 a : ℝ) = ∫ x in (0 : ℝ)..1, polynomialValue a x := by
  have h := polynomialProductMoment_eq_integral a ![(1 : ℚ)]
  have hv (x : ℝ) : polynomialValue ![(1 : ℚ)] x = 1 := by simp [polynomialValue]
  simp only [hv, mul_one] at h
  rw [← h]
  simp [integral01, polynomialProductMoment]

theorem coeff_dense {n : ℕ} (a : Fin n → ℚ) (m : ℕ) :
    (dense a).coeff m = if h : m < n then a ⟨m, h⟩ else 0 := by
  simp only [dense, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hv
      exact hb (Fin.ext hv)
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hv
    exact h (hv ▸ b.isLt)

theorem natDegree_dense_le {n : ℕ} (a : Fin n → ℚ) : (dense a).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans i.isLt.le

theorem dense_lowerCoeff {n : ℕ} (a : Fin n → ℚ) : dense (lowerCoeff a) = lowerHalf (dense a) := by
  simp only [dense, lowerHalf, lowerCoeff, Polynomial.sum_comp, monomial_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
  congr 1
  rw [div_eq_mul_inv, one_div, inv_pow]

theorem dense_shiftCoeff {n : ℕ} (a : Fin n → ℚ) : dense (shiftCoeff a) = taylor 1 (dense a) := by
  ext m
  rw [coeff_dense, translated_coeff_of_degree (dense a) (natDegree_dense_le a),
    Finset.sum_range_succ, coeff_dense, dif_neg (lt_irrefl n), mul_zero, add_zero,
    ← Fin.sum_univ_eq_sum_range]
  simp only [coeff_dense, Fin.is_lt, dif_pos, Fin.eta]
  split_ifs with h
  · rfl
  · symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem dense_upperCoeff {n : ℕ} (a : Fin n → ℚ) : dense (upperCoeff a) = upperHalf (dense a) := by
  rw [upperCoeff, dense_shiftCoeff, dense_lowerCoeff, upperHalf_eq_translate]

noncomputable section

/-- The rational primitive `forwardRat p` evaluated at `b` minus its value at `a`. -/
def integral (a b : ℚ) (p : ℚ[X]) : ℚ := (forwardRat p).eval b - (forwardRat p).eval a

theorem integral_add (a b : ℚ) (p q : ℚ[X]) :
    integral a b (p + q) = integral a b p + integral a b q := by
  simp only [integral, forwardRat_add, eval_add]
  ring

theorem integral_sub (a b : ℚ) (p q : ℚ[X]) :
    integral a b (p - q) = integral a b p - integral a b q := by
  simp only [integral, forwardRat_sub, eval_sub]
  ring

theorem integral_smul (a b c : ℚ) (p : ℚ[X]) : integral a b (c • p) = c * integral a b p := by
  simp only [integral, forwardRat_smul, eval_smul, smul_eq_mul]
  ring

theorem integral_C_mul (a b c : ℚ) (p : ℚ[X]) : integral a b (C c * p) = c * integral a b p := by
  rw [← smul_eq_C_mul, integral_smul]

theorem integral_split (a b c : ℚ) (p : ℚ[X]) :
    integral a b p + integral b c p = integral a c p := by
  simp only [integral]
  ring

theorem integral_zero_one (p : ℚ[X]) : integral 0 1 p = moment p := by
  simp [integral, forward_right]

/-- Fundamental theorem of calculus for `integral`, over ℚ. -/
theorem integral_derivative (a b : ℚ) (p : ℚ[X]) :
    integral a b (derivative p) = p.eval b - p.eval a := by
  have h : derivative (forwardRat (derivative p) - p) = 0 := by
    rw [derivative_sub, forward_derivative, sub_self]
  obtain ⟨c, hc⟩ : ∃ c, forwardRat (derivative p) - p = C c :=
    ⟨_, eq_C_of_derivative_eq_zero h⟩
  have hf : forwardRat (derivative p) = p + C c := by
    rw [← hc]
    ring
  rw [integral, hf, eval_add, eval_add, eval_C, eval_C]
  ring

/-- Integration by parts for `integral` over `[a,b]`. -/
theorem integral_derivative_mul (a b : ℚ) (f g : ℚ[X]) :
    integral a b (derivative f * g) =
      f.eval b * g.eval b - f.eval a * g.eval a - integral a b (f * derivative g) := by
  have h := integral_derivative a b (f * g)
  rw [derivative_mul, integral_add, eval_mul, eval_mul] at h
  linarith

theorem moment_derivative_mul (f g : ℚ[X]) :
    moment (derivative f * g) = f.eval 1 * g.eval 1 - f.eval 0 * g.eval 0 - moment (f * derivative g) := by
  simpa only [integral_zero_one] using integral_derivative_mul 0 1 f g

private theorem eval_map_rat (p : ℚ[X]) (x : ℚ) :
    (p.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((p.eval x : ℚ) : ℝ) := by
  rw [eval_map, ← eq_ratCast (algebraMap ℚ ℝ), eval₂_at_apply]
  rfl

/-- `integral a b p` equals Mathlib's interval integral of the real image of `p` over `[a,b]`. -/
theorem integral_eq_intervalIntegral (a b : ℚ) (p : ℚ[X]) :
    (integral a b p : ℝ) = ∫ x in (a : ℝ)..(b : ℝ), (p.map (algebraMap ℚ ℝ)).eval x := by
  have hderiv : ∀ x ∈ Set.uIcc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x => ((forwardRat p).map (algebraMap ℚ ℝ)).eval x)
        ((p.map (algebraMap ℚ ℝ)).eval x) x := by
    intro x _
    have h := ((forwardRat p).map (algebraMap ℚ ℝ)).hasDerivAt x
    rwa [derivative_map, forward_derivative] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((p.map (algebraMap ℚ ℝ)).continuous.intervalIntegrable _ _), eval_map_rat, eval_map_rat,
    integral, Rat.cast_sub]

/-- Affine substitution `x = α + β s` with `β ≠ 0`. -/
theorem integral_comp_affine (α β : ℚ) (hβ : β ≠ 0) (p : ℚ[X]) :
    moment (p.comp (C β * X + C α)) = integral α (α + β) p / β := by
  set F := forwardRat p
  set G := C β⁻¹ * F.comp (C β * X + C α)
  have hL : derivative (C β * X + C α) = C β := by
    rw [derivative_add, derivative_C_mul_X, derivative_C, add_zero]
  have hG : derivative G = p.comp (C β * X + C α) := by
    rw [derivative_C_mul, derivative_comp, hL, forward_derivative, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hβ, C_1, one_mul]
  have h1 : G.eval 1 = β⁻¹ * F.eval (α + β) := by
    simp only [G, eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_one]
    rw [add_comm β α]
  have h0 : G.eval 0 = β⁻¹ * F.eval α := by
    simp only [G, eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_zero, zero_add]
  rw [← integral_zero_one, ← hG, integral_derivative, h1, h0, integral, div_eq_inv_mul]
  ring

theorem lowerHalf_eq_comp (p : ℚ[X]) : lowerHalf p = p.comp (C (1 / 2) * X + C 0) := by
  rw [lowerHalf, C_0, add_zero]

theorem upperHalf_eq_comp (p : ℚ[X]) : upperHalf p = p.comp (C (1 / 2) * X + C (1 / 2)) := by
  rw [upperHalf, mul_add, mul_one]

theorem moment_lowerHalf (p : ℚ[X]) : moment (lowerHalf p) = 2 * integral 0 (1 / 2) p := by
  rw [lowerHalf_eq_comp, integral_comp_affine 0 (1 / 2) (by norm_num), zero_add]
  ring

theorem moment_upperHalf (p : ℚ[X]) : moment (upperHalf p) = 2 * integral (1 / 2) 1 p := by
  rw [upperHalf_eq_comp, integral_comp_affine (1 / 2) (1 / 2) (by norm_num)]
  norm_num
  ring

/-- `∫₀¹ p` is half the sum of `∫₀¹ p(s/2) ds` and `∫₀¹ p((1+s)/2) ds`. -/
theorem moment_halves (p : ℚ[X]) :
    moment p = (moment (lowerHalf p) + moment (upperHalf p)) / 2 := by
  rw [moment_lowerHalf, moment_upperHalf, ← integral_zero_one, ← integral_split 0 (1 / 2) 1]
  ring

/-- Tied face work for polynomials `b, v` on `[0,1]`: `∫₀¹ b v` is half the sum of the integrals
of the restricted products on the two halves. -/
theorem tied_face_work (b v : ℚ[X]) :
    moment (b * v) =
      (moment (lowerHalf b * lowerHalf v) + moment (upperHalf b * upperHalf v)) / 2 := by
  rw [moment_halves (b * v), lowerHalf, upperHalf, lowerHalf, upperHalf, lowerHalf, upperHalf,
    mul_comp, mul_comp]

/-- Jump form of `tied_face_work`: `∫₀¹ b v` minus the half-weighted work of two densities
`f₀, f₁` against the restrictions of `v` equals the half-weighted work of the jumps. -/
theorem hanging_jump_work (b f₀ f₁ v : ℚ[X]) :
    moment (b * v) - (moment (f₀ * lowerHalf v) + moment (f₁ * upperHalf v)) / 2 =
      (moment ((lowerHalf b - f₀) * lowerHalf v) + moment ((upperHalf b - f₁) * upperHalf v)) / 2 := by
  rw [tied_face_work, sub_mul, sub_mul, moment_sub, moment_sub]
  ring

end

/-- Control: the restrictions of `1 - 2t` have half-weighted integrals `1/4` and `-1/4`. -/
theorem half_integrals_one_sub_two :
    integral01 (lowerCoeff ![(1 : ℚ), -2]) / 2 = 1 / 4 ∧
      integral01 (upperCoeff ![(1 : ℚ), -2]) / 2 = -1 / 4 := by
  constructor <;>
    norm_num [integral01, lowerCoeff, upperCoeff, shiftCoeff, Fin.sum_univ_succ]

/-- Control: the half-weighted squared restrictions of `1 - 2t` sum to its mass `1/3`; without
the weight they sum to `2/3`. -/
theorem half_mass_one_sub_two :
    polynomialProductMoment ![(1 : ℚ), -2] ![(1 : ℚ), -2] = 1 / 3 ∧
      (polynomialProductMoment (lowerCoeff ![(1 : ℚ), -2]) (lowerCoeff ![(1 : ℚ), -2]) +
        polynomialProductMoment (upperCoeff ![(1 : ℚ), -2]) (upperCoeff ![(1 : ℚ), -2])) / 2 = 1 / 3 ∧
      polynomialProductMoment (lowerCoeff ![(1 : ℚ), -2]) (lowerCoeff ![(1 : ℚ), -2]) +
        polynomialProductMoment (upperCoeff ![(1 : ℚ), -2]) (upperCoeff ![(1 : ℚ), -2]) = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [polynomialProductMoment, lowerCoeff, upperCoeff, shiftCoeff, Fin.sum_univ_succ]

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
