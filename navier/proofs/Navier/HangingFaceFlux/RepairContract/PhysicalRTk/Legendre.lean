import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Interval
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! Shifted Legendre orthogonality and norms on `[0,1]` for every degree, from Mathlib's Rodrigues
formula and integration by parts over ℚ, and the half-trace sign identity for all degrees.
`legendre_half_dense` is one instance (degree `3`). -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Polynomial
open Navier.Semantics.FreeSurfacePolynomial (moment moment_add integral_eval)
open Navier.Semantics.FreeSurfacePolynomialDenotation (moment_smul moment_monomial)
open Navier.FreeSurface.PiecewisePolynomial (dense)
open FiniteComparison.SplitRT0 (polynomialProductMoment)

/-- Mathlib's coefficients of `P_n(1 - 2x)`. -/
def legendreCoeff (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  (-1) ^ i.val * (n.choose i.val : ℚ) * ((n + i.val).choose n : ℚ)

noncomputable section

/-- Mathlib's shifted Legendre polynomial over ℚ, `P_n(1 - 2x)` on `[0,1]`. -/
def legendre (n : ℕ) : ℚ[X] := (shiftedLegendre n).map (Int.castRingHom ℚ)

/-- Rodrigues weight `xⁿ (1 - x)ⁿ`. -/
def weight (n : ℕ) : ℚ[X] := X ^ n * (1 - X) ^ n

theorem legendre_eq_dense (n : ℕ) : legendre n = dense (legendreCoeff n) := by
  ext m
  rw [coeff_dense, legendre, coeff_map, coeff_shiftedLegendre]
  split_ifs with h
  · simp [legendreCoeff]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

@[simp] theorem natDegree_legendre (n : ℕ) : (legendre n).natDegree = n := by
  rw [legendre, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
    natDegree_shiftedLegendre]

theorem coeff_legendre_self (n : ℕ) :
    (legendre n).coeff n = (-1) ^ n * ((n + n).choose n : ℚ) := by
  simp [legendre, coeff_map, coeff_shiftedLegendre]

/-- Rodrigues over ℚ. -/
theorem rodrigues (n : ℕ) :
    (n.factorial : ℚ[X]) * legendre n = derivative^[n] (weight n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, ← iterate_derivative_map] at h
  simpa [legendre, weight] using h

private theorem eval_iterate_derivative_eq_zero {p : ℚ[X]} {t : ℚ} {n j : ℕ}
    (h : (X - C t) ^ n ∣ p) (hj : j < n) : (derivative^[j] p).eval t = 0 := by
  have hd := pow_sub_dvd_iterate_derivative_of_pow_dvd j h
  have hr : X - C t ∣ derivative^[j] p :=
    (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hj)).trans hd
  exact (dvd_iff_isRoot.mp hr)

private theorem weight_dvd_zero (n : ℕ) : (X - C 0) ^ n ∣ weight n := by
  rw [C_0, sub_zero, weight]
  exact dvd_mul_right _ _

private theorem weight_dvd_one (n : ℕ) : (X - C 1) ^ n ∣ weight n := by
  refine Dvd.intro_left (X ^ n * (-1) ^ n) ?_
  rw [weight, C_1, mul_assoc, ← mul_pow, neg_one_mul, neg_sub]

/-- Integration by parts `j` times against the Rodrigues derivative. -/
theorem moment_rodrigues_byParts (n : ℕ) (q : ℚ[X]) :
    ∀ j ≤ n, moment (derivative^[n] (weight n) * q) =
      (-1) ^ j * moment (derivative^[n - j] (weight n) * derivative^[j] q) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [ih (by omega)]
    have hs : n - j = (n - (j + 1)) + 1 := by omega
    rw [hs, Function.iterate_succ_apply', moment_derivative_mul,
      eval_iterate_derivative_eq_zero (weight_dvd_one n) (by omega),
      eval_iterate_derivative_eq_zero (weight_dvd_zero n) (by omega),
      Function.iterate_succ_apply']
    ring

private theorem moment_natCast_mul (n : ℕ) (p : ℚ[X]) :
    moment ((n : ℚ[X]) * p) = (n : ℚ) * moment p := by
  rw [← C_eq_natCast, ← smul_eq_C_mul, moment_smul]

/-- Orthogonality of `P_n` to every polynomial of lower degree, for every `n`. -/
theorem shiftedLegendre_orthogonal (n : ℕ) (q : ℚ[X]) (hq : q.natDegree < n) :
    moment (legendre n * q) = 0 := by
  have h := moment_rodrigues_byParts n q n le_rfl
  rw [← rodrigues, mul_assoc, moment_natCast_mul, iterate_derivative_eq_zero hq, mul_zero] at h
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [moment, Polynomial.sum_zero_index, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hf

private theorem iterate_derivative_of_natDegree_le (p : ℚ[X]) (n : ℕ) (hp : p.natDegree ≤ n) :
    derivative^[n] p = C ((n.factorial : ℚ) * p.coeff n) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  split_ifs with hm
  · subst hm
    simp [Nat.descFactorial_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]

/-- Beta moments `∫₀¹ xᵃ (1 - x)ᵇ = a! b! / (a + b + 1)!`. -/
theorem moment_beta (a b : ℕ) :
    moment (X ^ a * (1 - X) ^ b) =
      (a.factorial : ℚ) * b.factorial / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero, mul_one, X_pow_eq_monomial, moment_monomial, Nat.add_zero, Nat.factorial_succ,
      Nat.factorial_zero]
    push_cast
    field_simp
  | succ b ih =>
    have hf : derivative (C (1 / (a + 1 : ℚ)) * X ^ (a + 1)) = X ^ a := by
      rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul, Nat.add_sub_cancel]
      rw [show (1 / (a + 1 : ℚ)) * ((a + 1 : ℕ) : ℚ) = 1 by push_cast; field_simp, C_1, one_mul]
    have hg : derivative ((1 - X : ℚ[X]) ^ (b + 1)) = -(C ((b + 1 : ℕ) : ℚ) * (1 - X) ^ b) := by
      rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X]
      ring
    have h := moment_derivative_mul (C (1 / (a + 1 : ℚ)) * X ^ (a + 1)) ((1 - X) ^ (b + 1))
    rw [hf, hg] at h
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self, zero_pow
      (Nat.succ_ne_zero _), mul_zero, sub_zero, zero_mul] at h
    rw [h]
    have hm : C (1 / (a + 1 : ℚ)) * X ^ (a + 1) * -(C ((b + 1 : ℕ) : ℚ) * (1 - X) ^ b) =
        C (-((b + 1 : ℕ) : ℚ) / (a + 1)) * (X ^ (a + 1) * (1 - X) ^ b) := by
      rw [show (-((b + 1 : ℕ) : ℚ) / (a + 1)) = -(1 / (a + 1 : ℚ) * ((b + 1 : ℕ) : ℚ)) by ring]
      simp only [C_neg, C_mul]
      ring
    rw [hm, ← smul_eq_C_mul, moment_smul, ih (a + 1),
      show a + 1 + b + 1 = a + (b + 1) + 1 by ring]
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp
    ring

theorem moment_weight (n : ℕ) :
    moment (weight n) = (n.factorial : ℚ) * n.factorial / (2 * n + 1).factorial := by
  rw [weight, moment_beta, two_mul]

/-- The squared norm of `P_n` on `[0,1]` is `1/(2n+1)`, for every `n`. -/
theorem shiftedLegendre_norm (n : ℕ) : moment (legendre n * legendre n) = 1 / (2 * n + 1) := by
  have h := moment_rodrigues_byParts n (legendre n) n le_rfl
  rw [← rodrigues, mul_assoc, moment_natCast_mul, Nat.sub_self, Function.iterate_zero,
    id_eq, iterate_derivative_of_natDegree_le _ n (natDegree_legendre n).le,
    coeff_legendre_self, mul_comm (weight n), ← smul_eq_C_mul, moment_smul, moment_weight] at h
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : ((n + n).choose n : ℚ) * n.factorial * n.factorial = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + n by omega)
    rw [Nat.add_sub_cancel] at this
    rw [two_mul]
    exact_mod_cast this
  have h2 : ((2 * n + 1).factorial : ℚ) = (2 * n + 1) * (2 * n).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow : ((-1 : ℚ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
  apply mul_left_cancel₀ hf
  rw [h, h2]
  field_simp
  rw [← hc]
  linear_combination (n.factorial : ℚ) ^ 2 * ((n + n).choose n : ℚ) * hpow

/-- Real orthogonality: `∫₀¹ Pₙ(1-2x) xᵐ dx = 0` for `m < n`. -/
theorem shiftedLegendre_orthogonal_real (n m : ℕ) (hm : m < n) :
    ∫ x in (0 : ℝ)..1, ((legendre n).map (algebraMap ℚ ℝ)).eval x * x ^ m = 0 := by
  have h := integral_eval (legendre n * X ^ m)
  rw [shiftedLegendre_orthogonal n (X ^ m) (by rw [natDegree_X_pow]; exact hm)] at h
  simpa using h

private theorem moment_reflect (p : ℚ[X]) : moment (p.comp (1 - X)) = moment p := by
  have h := integral_comp_affine 1 (-1) (by norm_num) p
  rw [show (C (-1 : ℚ) * X + C 1) = 1 - X by simp [C_neg]; ring] at h
  rw [h, ← integral_zero_one]
  simp only [integral]
  norm_num

private theorem legendre_reflect (n : ℕ) :
    (legendre n).comp (1 - X) = (-1) ^ n * legendre n := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ))
    (neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n)
  rw [Polynomial.map_mul, map_comp] at h
  simp only [Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_sub,
    Polynomial.map_X] at h
  have hs : ((-1 : ℚ[X]) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (legendre n).comp (1 - X) = ((-1) ^ n * (-1) ^ n) * (legendre n).comp (1 - X) := by
        rw [hs, one_mul]
    _ = (-1) ^ n * ((-1) ^ n * (legendre n).comp (1 - X)) := by ring
    _ = (-1) ^ n * legendre n := by simp only [legendre]; rw [h]

private theorem upperHalf_legendre (j : ℕ) :
    upperHalf (legendre j) = (-1) ^ j * (lowerHalf (legendre j)).comp (1 - X) := by
  have hl : legendre j = (-1) ^ j * (legendre j).comp (1 - X) := by
    rw [legendre_reflect, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [upperHalf, lowerHalf, comp_assoc]
  conv_lhs => rw [hl]
  rw [mul_comp, comp_assoc]
  congr 2
  · simp
  · apply Polynomial.funext
    intro x
    simp only [eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_add]
    ring

/-- Half restriction coefficients: upper `= (-1)^(i+j)` times lower, for all `i, j`. -/
theorem legendre_half_sign (j i : ℕ) :
    moment (upperHalf (legendre j) * legendre i) =
      (-1) ^ (i + j) * moment (lowerHalf (legendre j) * legendre i) := by
  have hi : legendre i = (-1) ^ i * (legendre i).comp (1 - X) := by
    rw [legendre_reflect, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [upperHalf_legendre]
  conv_lhs => rw [hi]
  have hrw : (-1) ^ j * (lowerHalf (legendre j)).comp (1 - X) * ((-1) ^ i * (legendre i).comp (1 - X)) =
      C ((-1 : ℚ) ^ (i + j)) * (lowerHalf (legendre j) * legendre i).comp (1 - X) := by
    rw [mul_comp, C_pow, C_neg, C_1, pow_add]
    ring
  rw [hrw, ← smul_eq_C_mul, moment_smul, moment_reflect]

end

/-- Instance against "the half restriction of a Legendre mode is sparse": `∫₀¹ P₃(s/2) Pᵢ(s) ds`
is nonzero for `i = 0, …, 3`. The scout run `h4_misc.py` (external) finds the same through
degree 24, except `i = 0` for even degree. -/
theorem legendre_half_dense :
    ∀ i : Fin 4, polynomialProductMoment (lowerCoeff (legendreCoeff 3)) (legendreCoeff i.val) ≠ 0 := by
  intro i
  fin_cases i <;>
    norm_num [polynomialProductMoment, lowerCoeff, legendreCoeff, Fin.sum_univ_succ, Nat.choose]

theorem legendre_half_dense_meaning (j i : ℕ) :
    polynomialProductMoment (lowerCoeff (legendreCoeff j)) (legendreCoeff i) =
      moment (lowerHalf (legendre j) * legendre i) := by
  rw [polynomialProductMoment_eq_moment, dense_lowerCoeff, ← legendre_eq_dense, ← legendre_eq_dense]

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
