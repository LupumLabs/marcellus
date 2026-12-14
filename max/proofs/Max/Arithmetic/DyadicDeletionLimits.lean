import Max.Arithmetic.DyadicDeletionDifferenceBounds
import Max.Arithmetic.DyadicDeletionCutoff

/-! The penultimate linear iterate can vanish at odd order while the
quadratic orbit is still nonzero. The two costs can nevertheless agree. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {V : ℕ}

/-- A common value polynomial couples the two congruences below order n. -/
theorem joint_coefficients {n j : ℕ} {h : ℤ} {D E G R : ℤ[X]} (hj : j < n)
    (he : C h ^ 2 * G = (X - 80)^n * E - 2 * ((X - 8)^n * D) - X^n * R) :
    h^2 ∣ ((X - C 80)^n * E).coeff j - 2 * ((X - C 8)^n * D).coeff j := by
  rw [← map_pow] at he
  have eq := congrArg (fun P : ℤ[X] => P.coeff j) he
  rw [coeff_C_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero, coeff_sub,
    two_mul, coeff_add, ← two_mul] at eq
  exact ⟨G.coeff j, by simpa using eq.symm⟩

/-- At depth fifteen the separate congruences permit early vanishing.
The pair still fails the common relation at the constant coefficient. -/
theorem separate_congruences :
    ∃ D E : ℤ[X], BranchTest 3 1 15 D E ∧
      ¬(2 : ℤ)^30 ∣ (((X - C 80)^3 * E).coeff 0 - 2 * ((X - C 8)^3 * D).coeff 0) := by
  let D : ℤ[X] := C 32 * (X + C 8)
  let E : ℤ[X] := C 8 * (X + C 80)
  have expand (a b : ℤ) :
      (X - C a)^3 * (C b * (X + C a)) =
        C b * X^4 - C (2*a*b) * X^3 + C (2*a^3*b) * X - C (a^4*b) := by
    simp only [map_mul, map_pow, C_ofNat]
    ring
  refine ⟨D, E, ⟨?_, ?_, ?_⟩, ?_⟩
  · norm_num [D, E, coeff_C_mul, coeff_add]
  · intro j hj
    unfold D
    rw [expand]
    interval_cases j <;> norm_num [coeff_sub, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  · intro j hj
    unfold E
    rw [expand]
    refine ⟨if j = 0 then -2500 else if j = 1 then 62 else 0, ?_⟩
    interval_cases j <;> norm_num [coeff_sub, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  · unfold D E
    rw [expand, expand]
    norm_num [coeff_sub, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]

/-- Fourteen is sharp for this exclusion argument. -/
theorem exclusion_limit (N : ℕ) :
    (∀ n k V, 4 ≤ V → V ≤ N → k + 2 ≤ n → (Even n → k + 3 ≤ n) →
      ¬∃ D E, BranchTest n k V D E) ↔ N ≤ 14 := by
  constructor
  · intro exclude
    by_contra! large
    obtain ⟨D, E, h, _⟩ := separate_congruences
    exact exclude 3 1 15 (by decide) large le_rfl (by decide) ⟨D, E, h⟩
  exact fun h _ _ _ hv hV hk he => exclude_branches hv (hV.trans h) hk he

/-- At order three, the filter 61509375(X + 2) reduces to X modulo two.
Clear the odd denominator in the three simultaneous jet congruences. -/
private theorem linear_three (hv : 23 ≤ V) :
    p 3 (2 ^ V) ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hv
  have rel : pair 3 (2 ^ (23 + m)) X 0 = 0 := by
    rw [pair_zero_iff]
    let R : ℤ[X] := -1239433 * X^5 + 323651017 * X^4 - 30236838136 * X^3 +
      1174618421696 * X^2 - 16397241920000 * X + 80276252672000
    let D : ℤ[X] := 1239433 * X^5 - 293904625 * X^4 + 22945156000 * X^3 -
      566870400000 * X^2 - 1763596800000 * X - 2015539200000
    let E : ℤ[X] := 1239433 * X^5 - 26187097 * X^4 + 154821256 * X^3 -
      79361856 * X^2 - 2166704640 * X - 4031078400
    refine ⟨-30754687 * X - 61509375, 0, 2^m * R, 2^m * D, 2^m * E, ?_, ?_⟩
    · rw [map_pow, C_ofNat, pow_add]
      unfold R D
      ring
    · unfold R D E
      ring
  apply (length_le_iff _ _ ⟨_, kill_alpha 3 (2 ^ (23 + m))⟩ _).mpr
  have shift := pair_shift 3 (2 ^ (23 + m)) (C 1) (C 0) 1
  rw [pair_constants] at shift
  simpa only [pow_one, one_smul, zero_smul, add_zero, map_one,
    map_zero, mul_one, mul_zero, rel] using shift.symm

/-- The loss persists after removing the small-order degeneracy q = 0.
For j positive the quadratic length is positive as well. -/
theorem early_death (hv : 23 ≤ V) (j : ℕ) :
    let n := period V * j + 3
    Odd n ∧ p n (2 ^ V) + 2 ≤ n ∧ q n (2 ^ V) + 3 = n ∧
      simplified n (2 ^ V) = coupled n (2 ^ V) := by
  have hh : (2 : ℤ) ^ V ≠ 0 := by positivity
  have ret := period_returns (show 3 ≤ V by omega)
  have he : 2 ∣ period V := dvd_pow_self _ (by omega)
  induction j with
  | zero =>
    have hq := cutoff_q (n := 3) (by decide) (V := V) (by omega)
    simp only [mul_zero, zero_add]
    refine ⟨by decide, by have := linear_three hv; omega, by omega, ?_⟩
    rw [deletion_iff, hq]
    exact ⟨Nat.zero_le _, by omega⟩
  | succ j ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ, Nat.add_comm (period V * j), Nat.add_assoc, p_return hh ret,
      q_return hh ret, deletion_return hh ret]
    exact ⟨(even_iff_two_dvd.mpr he).add_odd ih.1, by omega, by omega, ih.2.2.2⟩

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
