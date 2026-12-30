import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A simultaneous sign test for bounded coefficients

For the central case the determinant has several thousand terms. This is a
kernel-checkable scalar shortcut for its power basis. At base 2^(b+1), the
mask selects the high bit of each digit. A negative residue of absolute value
at most half a place forces such a bit. No native evaluation is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedDigits

set_option autoImplicit false

/-- A power of two, using a shift to handle large exponents efficiently. -/
def bit (n : ℕ) : ℕ := 1 <<< n

theorem bit_eq (n : ℕ) : bit n = 2 ^ n := by rw [bit, Nat.shiftLeft_eq, one_mul]

/-- Mask selecting the top bits of n successive digits of width b+1. -/
def mask (b n : ℕ) : ℕ := ((bit ((b + 1) * n) - 1) / (bit (b + 1) - 1)) * bit b

/-- The integer fits into the specified digits and every high bit is zero. -/
def Safe (b n : ℕ) (k : ℤ) : Prop :=
  0 ≤ k ∧ k.toNat < bit ((b + 1) * n) ∧ k.toNat &&& mask b n = 0

instance (b n : ℕ) (k : ℤ) : Decidable (Safe b n k) := by unfold Safe; infer_instance

private def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ (b + 1) * rep b n + 1

private theorem geometric (b n : ℕ) :
    (2 ^ (b + 1) - 1) * rep b n + 1 = 2 ^ ((b + 1) * n) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    have h : (1 : ℕ) ≤ 2 ^ (b + 1) := Nat.two_pow_pos _
    rw [rep, Nat.mul_succ (b + 1), pow_add 2 ((b + 1) * n), ← ih]
    conv_rhs => rw [add_mul, one_mul]
    rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel h]
    ring

private theorem mask_eq (b n : ℕ) : mask b n = rep b n * 2 ^ b := by
  have h : 0 < (2 : ℕ) ^ (b + 1) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide)
    (Nat.succ_ne_zero _))
  rw [mask, bit_eq, bit_eq, bit_eq, ← geometric, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ h]

private theorem high (b n i : ℕ) (h : i < n) :
    (mask b n).testBit ((b + 1) * i + b) = true := by
  rw [mask_eq]
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have lt : (2 : ℕ) ^ b < 2 ^ (b + 1) := by
      rw [pow_succ]; have := Nat.two_pow_pos b; omega
    rw [rep, add_mul, one_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ, if_neg (by omega), show (b + 1) * i + (b + 1) + b - (b + 1) =
        (b + 1) * i + b by omega]
      exact ih i (by omega)

/-- A successful mask comparison rules out a set high bit at every place,
including indices beyond the allocated width. -/
theorem clear {b n : ℕ} {k : ℤ} (h : Safe b n k) (i : ℕ) :
    k.toNat.testBit ((b + 1) * i + b) = false := by
  rcases lt_or_ge i n with hi | hi
  · have e := congrArg (fun m : ℕ => m.testBit ((b + 1) * i + b)) h.2.2
    simpa [Nat.testBit_and, high b n i hi] using e
  apply Nat.testBit_eq_false_of_lt
  unfold Safe at h
  rw [bit_eq] at h
  exact h.2.1.trans_le (Nat.pow_le_pow_right (by decide)
    (le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_add_right _ _)))

/-- A signed remainder between minus half a period and zero is impossible. -/
theorem no_negative {b n : ℕ} {k q r : ℤ} (h : Safe b n k) (i : ℕ)
    (e : k = (2 ^ (b + 1) : ℤ) ^ (i + 1) * q + r)
    (lo : -(2 ^ (b + 1) : ℤ) ^ i * 2 ^ b ≤ r) (hi : r < 0) : False := by
  let j := (b + 1) * i + b
  have e₁ : (2 ^ (b + 1) : ℤ) ^ i * 2 ^ b = 2 ^ j := by rw [← pow_mul, ← pow_add]
  have e₂ : (2 ^ (b + 1) : ℤ) ^ (i + 1) = 2 * 2 ^ j := by
    rw [pow_succ, pow_succ (2 : ℤ) b, ← e₁]
    ring
  rw [e₂] at e
  rw [neg_mul, e₁] at lo
  have hq : 0 < q := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℤ) ≤ 2 * 2 ^ j) hn
    linarith only [h.1, e, hi, this]
  let a := (2 * q - 1).toNat
  let c := ((2 : ℤ) ^ j + r).toNat
  have ha : (a : ℤ) = 2 * q - 1 := Int.toNat_of_nonneg (by omega)
  have hc : (c : ℤ) = (2 : ℤ) ^ j + r := Int.toNat_of_nonneg (by omega)
  have odd : a % 2 = 1 := by omega
  have small : c < 2 ^ j := by
    have h' : (c : ℤ) < 2 ^ j := by omega
    exact_mod_cast h'
  have split : k.toNat = 2 ^ j * a + c := by
    have e' : (k.toNat : ℤ) = 2 ^ j * (a : ℤ) + c := by
      rw [Int.toNat_of_nonneg h.1, ha, hc, e]
      ring
    exact_mod_cast e'
  have bad : k.toNat.testBit j = false := clear h i
  rw [split, Nat.testBit_mul_two_pow_add_eq, odd, Nat.testBit_eq_false_of_lt small] at bad
  contradiction

section

open Finset

private theorem subtotal {b : ℕ} {s : Finset ℕ} {c : ℕ → ℤ}
    (bound : ∑ i ∈ s, |c i| ≤ 2 ^ b) (t : Finset ℕ) (sub : t ⊆ s)
    (k : ℕ) (hk : ∀ i ∈ t, i ≤ k) :
    |∑ i ∈ t, c i * (2 ^ (b + 1) : ℤ) ^ i| ≤ (2 ^ (b + 1) : ℤ) ^ k * 2 ^ b := by
  have m : (1 : ℤ) ≤ 2 ^ (b + 1) := one_le_pow₀ (by norm_num)
  refine (abs_sum_le_sum_abs _ t).trans ?_
  have e : (∑ i ∈ t, |c i|) ≤ 2 ^ b :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 ^ (b + 1) : ℤ) ^ i), mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m (hk i hi)) (abs_nonneg _)

/-- An integer polynomial of bounded absolute coefficient sum has no negative
coefficient when its packed integer passes the bit test. Equal powers are grouped
before this lemma is applied. -/
theorem coefficients {b n : ℕ} {s : Finset ℕ} {c : ℕ → ℤ}
    (bound : ∑ i ∈ s, |c i| ≤ 2 ^ b)
    (test : Safe b n (∑ i ∈ s, c i * (2 ^ (b + 1) : ℤ) ^ i)) :
    ∀ i ∈ s, 0 ≤ c i := by
  intro i hi
  by_contra! neg
  let B : ℤ := 2 ^ (b + 1)
  let lo := s.filter (· ≤ i)
  let rest := lo.erase i
  let top := s.filter (fun j => ¬ j ≤ i)
  have mem : i ∈ lo := mem_filter.mpr ⟨hi, le_rfl⟩
  have sub : lo ⊆ s := filter_subset ..
  have sv : ∀ j ∈ lo, j ≤ i := fun _ h => (mem_filter.mp h).2
  let R := ∑ j ∈ lo, c j * B ^ j
  let Q := ∑ j ∈ top, c j * B ^ (j - (i + 1))
  have eq : (∑ j ∈ s, c j * B ^ j) = B ^ (i + 1) * Q + R := by
    rw [← sum_filter_add_sum_filter_not s (· ≤ i), add_comm]
    congr 1
    unfold Q
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have ht : i + 1 ≤ j := (not_le.mp (mem_filter.mp hj).2)
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le ht]
  have low : -(B ^ i) * 2 ^ b ≤ R := by
    rw [neg_mul]
    exact (abs_le.mp (subtotal bound lo sub i sv)).1
  refine no_negative test i eq low ?_
  have lt : (∑ j ∈ rest, c j * B ^ j) < B ^ i := by
    cases i with
    | zero =>
      have h : rest = ∅ := eq_empty_of_forall_notMem fun j hj =>
        (mem_erase.mp hj).1 (Nat.eq_zero_of_le_zero (sv _ (mem_erase.mp hj).2))
      rw [h, sum_empty, pow_zero]
      norm_num
    | succ k =>
      have bd := subtotal bound rest ((erase_subset ..).trans sub) k (by
        intro j hj
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (sv j (mem_erase.mp hj).2)
          (mem_erase.mp hj).1))
      refine ((le_abs_self _).trans bd).trans_lt ?_
      rw [pow_succ B]
      unfold B
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self b)
  have d : c i * B ^ i ≤ -B ^ i := by
    have h : c i ≤ -1 := by omega
    exact (mul_le_mul_of_nonneg_right h (by unfold B; positivity : 0 ≤ B ^ i)).trans_eq
      (neg_one_mul _)
  unfold R
  rw [← add_sum_erase lo _ mem]
  change c i * B ^ i + (∑ j ∈ rest, c j * B ^ j) < 0
  linarith only [lt, d]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedDigits
