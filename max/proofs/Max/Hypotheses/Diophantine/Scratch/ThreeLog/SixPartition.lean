import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAggregate

/-! # Three arbitrary disjoint blocks with at most seven prime labels

The second pass gives a valuation budget below 2^9526 T^156 n^910,
with T = P (1 + floor(log₂ P)). Converting the bit inequality gives
a polynomial exponent bound independent of the partition. The argument
does not cover eight arbitrary labels. For example, with block sizes
3, 3, 2 the direct pass can see five other labels at every local prime.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPartition

open SixBlocks SixSupport SixUniform SixAggregate

set_option autoImplicit false
noncomputable section

variable {P n T m : ℕ} {A B C : Support} {e : Exponents}

theorem bits (ht : T ≤ 2 ^ m) {r : ℕ} (h : n ≤ 2 ^ r) :
    bound (expanded T n) n ≤ 2 ^ (9526 + 156 * m + 910 * r) := by
  have b : expanded T n ≤ 2 ^ (733 + 13 * m + 70 * r) := by
    rw [show 733 + 13 * m + 70 * r = 3 + m + (730 + 12 * m + 70 * r) by omega]
    exact SixBits.mul (SixBits.mul (by decide : 7 ≤ 2 ^ 3) ht) (SixCeiling.bits ht h)
  rw [show 9526 + 156 * m + 910 * r =
    730 + 12 * (733 + 13 * m + 70 * r) + 70 * r by omega]
  exact SixCeiling.bits b h

theorem blocks (m : ℕ) : 16384 * (m + 1) ≤ 2 ^ (m + 14) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 14 = m + 14 + 1 by omega, pow_succ]
    omega

set_option maxRecDepth 8192 in
theorem threshold (ht : T ≤ 2 ^ m) (hn : 24576 + 166 * m ≤ n) :
    bound (expanded T n) n ≤ 2 ^ (n - 1) := by
  have h : n ≤ 2 ^ (n / 16384 + 14) := le_trans (by omega) (blocks _)
  exact (bits ht h).trans (Nat.pow_le_pow_right (by decide) (by omega))

set_option exponentiation.threshold 25000 in
theorem support (h : Problem P A B C e) (total : A.card + B.card + C.card ≤ 7) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24741 * height P ^ 166 := by
  intro p mem
  have ht := height_pos (SixCeiling.positive h mem)
  refine lt_of_lt_of_le ?_ (SixCeiling.polynomial (b := 24575) (k := 166) ht)
  apply SixCeiling.close (A := A) (B := B) (C := C) (e := e) _ p mem
  intro n hn sz i hi
  refine (SixAggregate.all h (by omega) sz total i hi).trans_le ?_
  exact threshold (Nat.lt_log2_self (n := height P)).le (by omega)

theorem polynomial (h : Problem P A B C e) (total : A.card + B.card + C.card ≤ 7) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24741 * P ^ 332 := by
  intro p mem
  have pos := SixCeiling.positive h mem
  have sq : height P ≤ P ^ 2 := by
    rw [height, sq]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le pos.ne'))
  refine (support h total p mem).trans_le (Nat.mul_le_mul_left _ ?_)
  rw [show 332 = 2 * 166 by decide, pow_mul]
  exact Nat.pow_le_pow_left sq _

/-- The largest prime label, or zero for the empty union. -/
def top (A B C : Support) := (A ∪ B ∪ C).sup id

/-- All three sign equations, with empty supports and vanishing exponents allowed. -/
theorem all_signs (A B C : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ i ∈ A ∪ B ∪ C, Nat.Prime i)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (total : A.card + B.card + C.card ≤ 7)
    (h : (∏ i ∈ A, i ^ e i) + (∏ i ∈ B, i ^ e i) = (∏ i ∈ C, i ^ e i) ∨
      (∏ i ∈ A, i ^ e i) + (∏ i ∈ C, i ^ e i) = (∏ i ∈ B, i ^ e i) ∨
      (∏ i ∈ B, i ^ e i) + (∏ i ∈ C, i ^ e i) = (∏ i ∈ A, i ^ e i)) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24741 * top A B C ^ 332 := by
  have valid (i) (hi : i ∈ A ∪ B ∪ C) : i.Prime ∧ i ≤ top A B C :=
    ⟨prime i hi, Finset.le_sup (f := id) hi⟩
  exact polynomial ⟨fun i hi => valid i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)),
    fun i hi => valid i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)),
    fun i hi => valid i (Finset.mem_union_right _ hi), ab, ac, bc, h⟩ total

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPartition
