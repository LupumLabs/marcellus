import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Support
import Navier.Semantics.PlaneElimination.Modular

/-! # Coefficient bounds for a sparse elimination identity

A left monomial contributes at most one product to a chosen coefficient.
The discrepancy bound uses the support counts of the inputs and separate
bounds on the magnitudes of all five polynomials. -/

open Polynomial Finset
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

private theorem coeff_mul_support_left {A : Type*} [CommSemiring A] (p q : A[X]) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ p.support, p.coeff i * (if i ≤ k then q.coeff (k - i) else 0) := by
  calc
    _ = ((∑ i ∈ p.support, C (p.coeff i) * X ^ i) * q).coeff k := by
      rw [← p.as_sum_support_C_mul_X_pow]
    _ = _ := by
      simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

private theorem abs_coeff_mul_support_le (p q : ℤ[X]) {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ i, |p.coeff i| ≤ A) (hq : ∀ i, |q.coeff i| ≤ B) (k : ℕ) :
    |(p * q).coeff k| ≤ (p.support.card : ℤ) * (A * B) := by
  rw [coeff_mul_support_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ p.support, A * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ≤ k
      · rw [if_pos hi, abs_mul]
        exact mul_le_mul (hp i) (hq (k - i)) (abs_nonneg _) hA
      · simpa [hi] using mul_nonneg hA hB
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Number of nonzero bivariate monomials, with one count per nested coefficient. -/
noncomputable def monomialCount (p : ℤ[X][Y]) : ℕ := ∑ j ∈ p.support, (p.coeff j).support.card

/-- A coefficient of a product uses at most one term per left monomial. -/
theorem abs_coeff₂_mul_le (p q : ℤ[X][Y]) {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ j i, |(p.coeff j).coeff i| ≤ A) (hq : ∀ j i, |(q.coeff j).coeff i| ≤ B)
    (j i : ℕ) : |((p * q).coeff j).coeff i| ≤ (monomialCount p : ℤ) * (A * B) := by
  rw [coeff_mul_support_left, finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ p.support, ((p.coeff k).support.card : ℤ) * (A * B) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k ≤ j
      · simpa only [if_pos hk] using
          abs_coeff_mul_support_le (p.coeff k) (q.coeff (j - k)) hA hB (hp k) (hq (j - k)) i
      · simpa [hk] using mul_nonneg (Int.natCast_nonneg _) (mul_nonneg hA hB)
    _ = _ := by simp only [monomialCount, Nat.cast_sum, Finset.sum_mul]

/-- The same magnitude budget bounds the discrepancy of arbitrary submitted
cofactors, including candidates that fail the exact identity. -/
theorem abs_eliminant_discrepancy_le (p q a b : ℤ[X][Y]) (r : ℤ[X])
    {P Q A B R : ℤ} (hp : ∀ j i, |(p.coeff j).coeff i| ≤ P)
    (hq : ∀ j i, |(q.coeff j).coeff i| ≤ Q) (ha : ∀ j i, |(a.coeff j).coeff i| ≤ A)
    (hb : ∀ j i, |(b.coeff j).coeff i| ≤ B) (hr : ∀ i, |r.coeff i| ≤ R) (j i : ℕ) :
    |((p * a + q * b - C r).coeff j).coeff i| ≤
      (monomialCount p : ℤ) * (P * A) + (monomialCount q : ℤ) * (Q * B) + R := by
  have hp₀ := (abs_nonneg _).trans (hp 0 0)
  have hq₀ := (abs_nonneg _).trans (hq 0 0)
  have ha₀ := (abs_nonneg _).trans (ha 0 0)
  have hb₀ := (abs_nonneg _).trans (hb 0 0)
  have hr₀ := (abs_nonneg _).trans (hr 0)
  have htarget : |((C r : ℤ[X][Y]).coeff j).coeff i| ≤ R := by
    by_cases hj : j = 0
    · simpa [hj] using hr i
    · simpa [coeff_C, hj] using hr₀
  simp only [coeff_sub, coeff_add]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) htarget)
  exact add_le_add (abs_coeff₂_mul_le p a hp₀ ha₀ hp ha j i) (abs_coeff₂_mul_le q b hq₀ hb₀ hq hb j i)

/-- Measured coefficient bounds and support counts supply the strict discrepancy
bound for exact modular replay. -/
theorem eliminant_of_modular_budget {k bits H : ℕ} {modulus : Fin k → ℤ}
    {u v : Fin k → Fin k → ℤ} {p q a b : ℤ[X][Y]} {r : ℤ[X]} {P Q A B R : ℤ}
    (hp : ∀ j i, |(p.coeff j).coeff i| ≤ P) (hq : ∀ j i, |(q.coeff j).coeff i| ≤ Q)
    (ha : ∀ j i, |(a.coeff j).coeff i| ≤ A) (hb : ∀ j i, |(b.coeff j).coeff i| ≤ B)
    (hr : ∀ i, |r.coeff i| ≤ R)
    (budget : (monomialCount p : ℤ) * (P * A) + (monomialCount q : ℤ) * (Q * B) + R <
      (2 : ℤ) ^ H)
    (coprime : ∀ i j, i < j → u i j * modulus i + v i j * modulus j = 1)
    (minModulus : ∀ i, (2 : ℤ) ^ bits ≤ modulus i) (count : H ≤ bits * k)
    (replays : ∀ i y x,
      ((p * a + q * b).coeff y).coeff x ≡ ((C r).coeff y).coeff x [ZMOD modulus i])
    (nonzero : r ≠ 0) : Eliminant p q r := by
  refine eliminant_of_modular coprime minModulus count (fun j i => ?_) replays nonzero
  simpa only [coeff_sub] using
    (abs_eliminant_discrepancy_le p q a b r hp hq ha hb hr j i).trans_lt budget

/-- The zero sum of two products can hide a product too large for a 128-bit word. -/
theorem cancellation_hides_product :
    let p : ℤ[X][Y] := C (C ((2 : ℤ) ^ 64))
    p * p + p * (-p) = 0 ∧ ((p * p).coeff 0).coeff 0 = (2 : ℤ) ^ 128 := by
  simp only [mul_neg, add_neg_cancel, true_and, ← C_mul, coeff_C_zero]
  norm_num

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.eliminant_of_modular_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.eliminant_of_modular_budget
