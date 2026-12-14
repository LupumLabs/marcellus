import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.DyadicJetConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!. Integral interpolation at the last node. Translating by 80 and
rescaling by -720 gives two geometric denominators with constant term one.
Only coefficients through degree `m` enter the divisibility test. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open Polynomial

set_option autoImplicit false

noncomputable section

private def localMap : ℤ[X] →+* PowerSeries ℤ :=
  (PowerSeries.rescale (-720 : ℤ)).comp
    (coeToPowerSeries.ringHom.comp (taylorAlgHom 80).toRingHom)

private theorem localMap_coeff (P : ℤ[X]) (j : ℕ) :
    PowerSeries.coeff j (localMap P) = (-720) ^ j * (taylor 80 P).coeff j := by
  change PowerSeries.coeff j (PowerSeries.rescale (-720 : ℤ) (taylor 80 P)) = _
  rw [PowerSeries.coeff_rescale, coeff_coe]

/-- Scaling by a nonzero integer preserves and reflects coefficient vanishing. -/
private theorem localMap_dvd (n : ℕ) (P : ℤ[X]) :
    (X - C 80) ^ n ∣ P ↔ PowerSeries.X ^ n ∣ localMap P := by
  rw [← map_dvd_iff (taylorEquiv 80)]
  change taylor 80 ((X - C 80) ^ n) ∣ taylor 80 P ↔ _
  rw [taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    Polynomial.X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff]
  simp only [localMap_coeff, mul_eq_zero, pow_ne_zero _ (by decide : (-720 : ℤ) ≠ 0),
    false_or]

private theorem localMap_C (z : ℤ) : localMap (C z) = PowerSeries.C z := by
  simp

private theorem localMap_X :
    localMap X = PowerSeries.C 80 * (1 - PowerSeries.C 9 * PowerSeries.X) := by
  change PowerSeries.rescale (-720 : ℤ) (taylor (80 : ℤ) X) = _
  rw [taylor_X, coe_add, coe_X, coe_C, map_add, PowerSeries.rescale_X]
  norm_num [map_ofNat]
  ring

private theorem localMap_X_sub :
    localMap (X - C 8) = PowerSeries.C 72 * (1 - PowerSeries.C 10 * PowerSeries.X) := by
  rw [map_sub, localMap_X, localMap_C]
  norm_num
  ring

private def geom (m : ℕ) (b : ℤ) : PowerSeries ℤ :=
  PowerSeries.rescale b (PowerSeries.mk fun i => ((m + i).choose m : ℤ))

private theorem geom_mul (m : ℕ) (b : ℤ) :
    geom m b * (1 - PowerSeries.C b * PowerSeries.X) ^ (m + 1) = 1 := by
  simpa only [geom, map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] using
    congrArg (PowerSeries.rescale b)
      (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ m)

private def reciprocal (m : ℕ) : PowerSeries ℤ := geom m 10 * geom m 9

private theorem reciprocal_coeff (m j : ℕ) :
    PowerSeries.coeff j (reciprocal m) = numerator m j := by
  rw [reciprocal, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    numerator, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [geom, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, summand, mixedTerm,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.choose_symm_add (a := m) (b := r), Nat.choose_symm_add (a := m) (b := j - r)]
  ring

private theorem reciprocal_isUnit (m : ℕ) : IsUnit (reciprocal m) :=
  (IsUnit.of_mul_eq_one _ (geom_mul m 10)).mul (IsUnit.of_mul_eq_one _ (geom_mul m 9))

private theorem reciprocal_mul (m : ℕ) :
    reciprocal m * localMap (X ^ (m + 1) * (X - C 8) ^ (m + 1)) =
      PowerSeries.C (5760 ^ (m + 1)) := by
  rw [map_mul, map_pow, map_pow, localMap_X, localMap_X_sub, mul_pow, mul_pow,
    show (5760 : ℤ) = 80 * 72 by decide, mul_pow, map_mul, map_pow, map_pow]
  rw [reciprocal, mul_comm (geom m 10), mul_mul_mul_comm (geom m 9),
    mul_left_comm (geom m 9), mul_left_comm (geom m 10), geom_mul, geom_mul, mul_one, mul_one]

private theorem interpolation_iff (m : ℕ) (b : ℤ) (P : ℤ[X]) :
    (X - C 80) ^ (m + 1) ∣ X ^ (m + 1) * (X - C 8) ^ (m + 1) * P - C b ↔
      ∀ j ≤ m, 5760 ^ (m + 1) * (-720) ^ j * (taylor 80 P).coeff j =
        b * (numerator m j : ℤ) := by
  rw [localMap_dvd, ← (reciprocal_isUnit m).dvd_mul_left, map_sub, map_mul, localMap_C,
    mul_sub, ← mul_assoc, reciprocal_mul, mul_comm (reciprocal m), PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, PowerSeries.coeff_C_mul, reciprocal_coeff, localMap_coeff,
    sub_eq_zero, Nat.lt_succ_iff, mul_assoc]

private theorem denominator (n j : ℕ) :
    (5760 : ℤ) ^ n * (-720) ^ j = 2 ^ (7 * n + 4 * j) * (45 ^ n * (-45) ^ j) := by
  rw [show (5760 : ℤ) = 2 ^ 7 * 45 by decide, show (-720 : ℤ) = 2 ^ 4 * (-45) by decide,
    mul_pow, mul_pow, pow_add, pow_mul, pow_mul, mul_mul_mul_comm]

private theorem interpolation_exists_iff (m : ℕ) (b : ℤ) :
    (∃ P : ℤ[X], (X - C 80) ^ (m + 1) ∣ X ^ (m + 1) * (X - C 8) ^ (m + 1) * P - C b) ↔
      ∀ j ≤ m, 2 ^ (7 * (m + 1) + 4 * j) * (45 ^ (m + 1) * (-45) ^ j) ∣
        b * (numerator m j : ℤ) := by
  simp_rw [interpolation_iff, ← denominator]
  constructor
  · rintro ⟨P, h⟩ j hj
    exact ⟨_, (h j hj).symm⟩
  · intro h
    -- The quotients are exact through degree m. Truncate before translating back.
    let f : PowerSeries ℤ := PowerSeries.mk fun j =>
      b * (numerator m j : ℤ) / (5760 ^ (m + 1) * (-720) ^ j)
    refine ⟨taylor (-80) (PowerSeries.trunc (m + 1) f), ?_⟩
    intro j hj
    rw [taylor_taylor, add_neg_cancel, taylor_zero, PowerSeries.coeff_trunc,
      if_pos (Nat.lt_succ_of_le hj), PowerSeries.coeff_mk]
    exact Int.mul_ediv_cancel' (h j hj)

open DyadicExchange in
private theorem pow_dvd_iff (k q m j : ℕ) {a : ℤ} (ha : Odd a) :
    (2 : ℤ) ^ k ∣ 2 ^ q * a * (numerator m j : ℤ) ↔
      k ≤ q + padicValNat 2 (numerator m j) := by
  have hq : depth (2 ^ q * a) = q := (depth_iff _ _).mpr ⟨a, ha, rfl⟩
  have hn : (numerator m j : ℤ) ≠ 0 := by exact_mod_cast (numerator_pos m j).ne'
  rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, depth_mul, hq, depth, if_neg hn,
    Int.natAbs_natCast, ← ENat.coe_add, ENat.coe_le_coe]

/-- The last branch can be separated by a power of two times an odd
integer exactly when that exponent clears all reciprocal coefficients. -/
theorem reciprocal_iff (m q : ℕ) :
    (∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X], (X - C 80) ^ (m + 1) ∣
      X ^ (m + 1) * (X - C 8) ^ (m + 1) * P - C (2 ^ q * a)) ↔
    ∀ j ≤ m, 7 * (m + 1) + 4 * j ≤ q + padicValNat 2 (numerator m j) := by
  simp_rw [interpolation_exists_iff]
  constructor
  · rintro ⟨a, ha, h⟩ j hj
    exact (pow_dvd_iff _ _ _ _ ha).mp ((dvd_mul_right _ _).trans (h j hj))
  · intro h
    have ho : Odd (45 : ℤ) := by decide
    -- This single odd multiplier contains all signed odd parts for j ≤ m.
    refine ⟨45 ^ (m + 1) * (-45) ^ m, ho.pow.mul ho.neg.pow, ?_⟩
    intro j hj
    have hd := (pow_dvd_iff _ _ _ _ (odd_one : Odd (1 : ℤ))).mpr (h j hj)
    rw [mul_one] at hd
    rw [mul_right_comm (2 ^ q : ℤ)]
    exact mul_dvd_mul hd (mul_dvd_mul_left _ (pow_dvd_pow _ hj))

end
end Max.Arithmetic.DyadicJetEndpoint
