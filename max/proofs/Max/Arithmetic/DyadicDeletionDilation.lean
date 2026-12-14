import Max.Arithmetic.DyadicDeletionPeriodic
import Max.Arithmetic.DyadicDeletionShear
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Dilation takes the outer pair of nodes to the inner pair. At degree
k it costs k bits and the order supplies n. Two spare bits suffice to
turn an early shear relation into a quadratic annihilator. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {n k V : ℕ} {h : ℤ}

/-- Remove the common power of two after dilation. A lower coefficient
can become odd first, so the reduced degree is only bounded above. -/
private theorem primitive_dilation {T : ℤ[X]} (ht : Odd (T.coeff k)) :
    ∃ m ≤ k, ∃ H : ℤ[X], T.comp (C 10 * X) = C (2 ^ m) * H ∧
      ∃ i ≤ m, Odd (H.coeff i) := by
  classical
  let P := T.comp (C 10 * X)
  have top : ¬ C ((2 : ℤ) ^ (k + 1)) ∣ P := by
    intro hd
    have hc := (C_dvd_iff_dvd_coeff _ _).mp hd k
    rw [comp_C_mul_X_coeff, mul_comm, show (10 : ℤ) = 2 * 5 by decide, mul_pow, mul_assoc, pow_succ,
      mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ k ≠ 0), ← even_iff_two_dvd] at hc
    exact (Int.not_even_iff_odd.mpr (((show Odd (5 : ℤ) by decide).pow).mul ht)) hc
  have ex : ∃ m : ℕ, ¬ C ((2 : ℤ) ^ (m + 1)) ∣ P := ⟨k, top⟩
  let m := Nat.find ex
  have hd : C ((2 : ℤ) ^ m) ∣ P := by
    cases hm : m with
    | zero => simp
    | succ j => exact not_not.mp (Nat.find_min ex (show j < m by omega))
  obtain ⟨H, hh⟩ := hd
  refine ⟨m, Nat.find_min' ex top, H, hh, ?_⟩
  by_contra! he
  apply Nat.find_spec ex
  rw [C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i ≤ m
  · change (2 : ℤ) ^ (m + 1) ∣ P.coeff i
    rw [hh, coeff_C_mul, pow_succ]
    exact mul_dvd_mul_left _ (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp (he i hi)))
  rw [comp_C_mul_X_coeff, mul_comm]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow 2 (by omega : m + 1 ≤ i)).trans
    (pow_dvd_pow_of_dvd (by decide : (2 : ℤ) ∣ 10) i)) _

/-- Dilation by ten converts scale 4h at the outer nodes to scale h
at the inner nodes without inverting any integer. -/
private theorem inner_relation {T R E : ℤ[X]} (ht : Odd (T.coeff k)) (hk : k + 2 ≤ n)
    (he : C (4 * h) * T = (X - C 80) ^ n * E + X ^ n * R) :
    ∃ H D S : ℤ[X], (∃ i ≤ k, Odd (H.coeff i)) ∧
      C h * H = (X - 8) ^ n * D + X ^ n * S := by
  obtain ⟨m, hm, H, hh, i, hi, ho⟩ := primitive_dilation ht
  have hc := congrArg (fun P : ℤ[X] => P.comp (C 10 * X)) he
  rw [mul_comp, C_comp, hh, add_comp, mul_comp, mul_comp, pow_comp, pow_comp, sub_comp,
    C_comp, X_comp, show (C 10 * X - C 80 : ℤ[X]) = C 10 * (X - 8) by
      norm_num; ring, mul_pow, mul_pow, ← map_pow] at hc
  obtain ⟨d, hd⟩ : (4 : ℤ) * 2 ^ m ∣ 10 ^ n := by
    rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add]
    exact (pow_dvd_pow 2 (by omega : 2 + m ≤ n)).trans (pow_dvd_pow_of_dvd (by decide) n)
  refine ⟨H, C d * E.comp (C 10 * X), C d * R.comp (C 10 * X), ⟨i, hi.trans hm, ho⟩, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : (4 : ℤ) * 2 ^ m ≠ 0))
  rw [hd] at hc
  simp only [map_mul] at hc ⊢
  linear_combination hc

private theorem multiply_relation {F G : ℤ[X]} (hz : pair n h F G = 0) (P : ℤ[X]) :
    pair n h (P * F) (P * G) = 0 := by
  induction P using Polynomial.induction_on' with
  | add A B ha hb => rw [add_mul, add_mul, pair_add, ha, hb, add_zero]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comm (C a), mul_assoc, mul_assoc,
      pair_shift, pair, act_scale, act_scale, ← smul_add, map_zsmul]
    change (delta n h ^ j) (a • pair n h F G) = 0
    rw [hz, show a • (0 : Q n h) = 0 from smul_zero a, map_zero]

/-- An odd coefficient in a quadratic annihilator bounds the length.
The constant term, when odd, acts as a unit on a nilpotent orbit. -/
theorem quadratic_of_odd {H : ℤ[X]} (hz : pair n h 0 H = 0)
    (ho : Odd (H.coeff k)) : q n h ≤ k := by
  have step (P : ℤ[X]) (j : ℕ) :
      pair n h 0 (X ^ j * P) = 0 → Odd (P.coeff 0) → q n h ≤ j := by
    intro hp hc
    by_contra! hq
    let r := q n h - 1
    have hd : pair n h 0 (X ^ (r + 1)) = 0 := by
      rw [show r + 1 = q n h by omega]
      simpa [pair, act, step_pow_reduce, beta, residue, q] using
        (dies_at _ _ (show Dies (delta n h) (beta n h) from ⟨_, kill_beta n h⟩))
    have ht := multiply_relation hd P.divX
    rw [mul_zero, mul_comm P.divX] at ht
    have hu := multiply_relation hp (X ^ (r - j))
    rw [mul_zero, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j ≤ r)] at hu
    obtain ⟨a, ha⟩ := hc
    conv_lhs at hu => arg 4; rhs; rw [← X_mul_divX_add P]
    rw [mul_add, ← mul_assoc, ← pow_succ, ← zero_add (0 : ℤ[X]), pair_add, ht, zero_add,
      ha, map_add, map_mul, C_ofNat, map_one, mul_add, mul_one, mul_left_comm, add_comm,
      ← zero_add (0 : ℤ[X]), ← mul_zero (2 : ℤ[X]), pair_even, mul_zero] at hu
    have hl : q n h ≤ r := by
      apply (length_le_iff _ _ ⟨_, kill_beta n h⟩ _).mpr
      simpa [pair, act, step_pow_reduce, beta, residue] using hu
    omega
  suffices ∀ i j : ℕ, ∀ P : ℤ[X], pair n h 0 (X ^ j * P) = 0 →
      Odd (P.coeff i) → q n h ≤ j + i by
    simpa using this k 0 H (by simpa using hz) ho
  intro i
  induction i with
  | zero => exact fun j P hp hc => step P j hp hc
  | succ i ih =>
    intro j P hp hc
    rcases Int.even_or_odd (P.coeff 0) with ⟨a, ha⟩ | ha
    · conv_lhs at hp => arg 4; rhs; rw [← X_mul_divX_add P]
      rw [mul_add, ← mul_assoc, ← pow_succ, ha, ← two_mul, map_mul, C_ofNat, mul_left_comm,
        ← zero_add (0 : ℤ[X]), ← mul_zero (2 : ℤ[X]), pair_even, mul_zero] at hp
      have := ih (j + 1) P.divX hp (by rwa [coeff_divX])
      omega
    exact (step P j hp ha).trans (Nat.le_add_right _ _)

/-- The extra linear term of the lifted relation is XⁿD modulo two. -/
private theorem lift_inner {H D S : ℤ[X]}
    (he : C h * H = (X - 8) ^ n * D + X ^ n * S) :
    pair n (2 * h) (X ^ n * D) H = 0 := by
  obtain ⟨B, hb⟩ : (2 : ℤ[X]) ∣ (X - 8) ^ n - X ^ n :=
    dvd_trans (show (2 : ℤ[X]) ∣ X - 8 - X from ⟨-4, by ring⟩) (sub_dvd_pow_sub_pow _ _ n)
  have hz : ExactPair n (2 * h) ((X - 8) ^ n * D - C (2 * h) * H) H := by
    refine ⟨-2 * C (2 * h) * S, -C (2 * h) * D, 0, ?_, ?_⟩ <;>
      rw [map_mul, C_ofNat]
    · linear_combination -4 * C h * he
    · linear_combination 4 * C h * he
  rw [show (X - 8) ^ n * D - C (2 * h) * H = X ^ n * D + 2 * (B * D - C h * H) by
    rw [map_mul, C_ofNat]; linear_combination D * hb] at hz
  rw [← pair_even n (2 * h) (X ^ n * D) H (B * D - C h * H) 0, mul_zero, add_zero]
  exact hz.zero

/-- If a shear dies at least two steps early, the outer branch alone
supplies a quadratic annihilator. -/
theorem early_shear (hv : 2 ≤ V) (hk : k + 2 ≤ n) (b : ℤ)
    (hz : (delta n (2 ^ V) ^ k) (alpha n (2 ^ V) + b • beta n (2 ^ V)) = 0) :
    q n (2 ^ V) ≤ k := by
  have ha := zero_of_le hz (show k ≤ n by omega)
  rw [map_add, map_zsmul, kill_beta, show b • (0 : Q n (2 ^ V)) = 0 from smul_zero b,
    add_zero] at ha
  have hx : pair n (2 ^ V) (X ^ n) 0 = 0 := by
    simpa [pair, act, step_pow_reduce, alpha, residue] using ha
  obtain ⟨A, B, _, _, E, ⟨R, rfl⟩, _, he⟩ :=
    equations (h := 2 ^ V) (n := n) (k := k) 1 b (by simpa using hz)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hv
  let T := X ^ k - C 2 * A + C ((2 : ℤ) ^ (v + 1)) * (C b * X ^ k - C 2 * B)
  have ht : Odd (T.coeff k) := by
    rw [show T = X ^ k + C 2 * (C ((2 : ℤ) ^ v) * (C b * X ^ k - C 2 * B) - A) by
      unfold T; rw [pow_succ', map_mul]; ring, coeff_add, coeff_X_pow_self, coeff_C_mul]
    exact ⟨_, add_comm _ _⟩
  have ho : C (4 * (2 : ℤ) ^ (v + 1)) * T = (X - C 80) ^ n * E + X ^ n * R := by
    unfold T
    simp only [map_one, map_mul, map_pow, C_ofNat, pow_add] at he ⊢
    linear_combination he
  obtain ⟨H, D, S, ⟨i, hi, hi'⟩, hs⟩ := inner_relation ht hk ho
  have hl := lift_inner hs
  rw [← pow_succ', show v + 1 + 1 = 2 + v by omega] at hl
  have hd := multiply_relation hx D
  rw [mul_zero, mul_comm] at hd
  rw [← add_zero (X ^ n * D), ← zero_add H, pair_add, hd, zero_add] at hl
  exact (quadratic_of_odd hl hi').trans hi

/-- At depth four and above every integral shear dominates the quadratic
orbit. Only the last step needs the second difference test. -/
theorem dominates (hn : 1 ≤ n) (hv : 4 ≤ V) : Dominates n (2 ^ V) := by
  intro k b hz
  by_cases hm : period V ∣ n
  · have hd : 2 ^ (V - 2) ∣ n :=
      (pow_dvd_pow 2 (show V - 2 ≤ 2 * V - 5 by omega)).trans hm
    have hl := periodic_length hn (by omega : 3 ≤ V) hd b
    exact zero_of_le (kill_beta n (2 ^ V)) (hl ▸ (length_le_iff _ _ ⟨_, hz⟩ k).mpr hz)
  apply (length_le_iff _ _ ⟨_, kill_beta n (2 ^ V)⟩ _).mp
  change q n (2 ^ V) ≤ k
  by_cases he : k + 2 ≤ n
  · exact early_shear (by omega) he b hz
  have := (q_drop hv hm).1
  omega

theorem deletion_cost (hn : 1 ≤ n) (hv : 4 ≤ V) :
    simplified n (2 ^ V) = coupled n (2 ^ V) :=
  shear_cost (dominates hn hv)

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
