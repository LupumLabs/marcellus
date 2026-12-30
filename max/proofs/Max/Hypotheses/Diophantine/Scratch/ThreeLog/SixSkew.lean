import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPartition

/-! # An unrestricted block of primes in a three-term equation

The two smaller supports together may have up to four labels. The third
support can have any finite size. All its exponents are first bounded by
the four-base estimate. For the second pass its cardinal is bounded by P,
so the combined bit cost is at most T² times the first valuation budget,
where T = P (1 + floor(log₂ P)). This gives a polynomial bound independent
of the total number of labels.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSkew

open SixBlocks SixProducts SixSupport SixUniform

set_option autoImplicit false
noncomputable section

def ready (a b c : ℕ) : Prop := b + c ≤ 4 ∨ a + c ≤ 4 ∨ a + b ≤ 4

def budget (T n : ℕ) := T * T * bound T n

variable {P p T n m : ℕ} {A B C : Support} {e : Exponents}

theorem increase (ht : 0 < T) (hn : 16 ≤ n) : T ≤ budget T n :=
  (Nat.le_mul_of_pos_left _ ht).trans
    (Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one (large ht hn)))

theorem count (h : Valid P A) : A.card ≤ height P := by
  have s : A ⊆ Finset.Ioc 0 P := fun i hi =>
    Finset.mem_Ioc.mpr ⟨(h i hi).1.pos, (h i hi).2⟩
  have c := Finset.card_le_card s
  rw [Nat.card_Ioc, Nat.sub_zero] at c
  exact c.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem size (hp : p.Prime) (le : p ≤ P) (h : Valid P A)
    (key : ∀ i ∈ A, e i < bound (height P) n) :
    value A e ^ scale p ≤ 2 ^ budget (height P) n := by
  have single (i) (hi : i ∈ A) : (i ^ e i) ^ scale p ≤ 2 ^ (height P * bound (height P) n) := by
    rw [← pow_mul, mul_comm (e i), pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left (SixBlocks.size hp le (h i hi).2) _).trans
      (Nat.pow_le_pow_right (by positivity) (key i hi).le)
  rw [value, ← Finset.prod_pow]
  refine (Finset.prod_le_pow_card A _ _ single).trans ?_
  rw [← pow_mul, mul_comm _ A.card, budget, mul_assoc (height P)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (count h))

theorem grouped (h : Problem P A B C e) (hn : 16 ≤ n) (bits : Sized A B C e n)
    (small : A.card + C.card ≤ 4) (p : ℕ) (mem : p ∈ A) :
    e p < bound (budget (height P) n) n := by
  obtain ⟨prime, le⟩ := h.first p mem
  letI : Fact p.Prime := ⟨prime⟩
  have ne : 0 < A.card := Finset.card_pos.mpr ⟨p, mem⟩
  have ht := height_pos (prime.pos.trans_le le)
  have inc := increase ht hn
  have key := direct (swap h) hn (swap_size bits) small
  have other := factors le h.third (foreign_right h mem)
    (fun i hi => bits i (Finset.mem_union_right _ hi))
  have left := atom (Nat.cast_pos.mpr (Nat.pow_pos (pos h.second e)))
    (principal (foreign prime h.second (foreign_left h mem) e))
    (height_cast (size prime le h.second key)) n
  exact local_bound h mem hn (ht.trans_le inc) left (SixProducts.increase other inc) (by omega)

theorem first_block (h : Problem P A B C e) (hn : 16 ≤ n) (bits : Sized A B C e n)
    (small : ready A.card B.card C.card) (p : ℕ) (mem : p ∈ A) :
    e p < bound (budget (height P) n) n := by
  rcases small with pair | pair | pair
  · obtain ⟨prime, le⟩ := h.first p mem
    have ht := height_pos (prime.pos.trans_le le)
    exact (direct h hn bits pair p mem).trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (increase ht hn) _)))
  · exact grouped h hn bits pair p mem
  exact grouped (flip h) hn (flip_size bits) pair p mem

theorem all (h : Problem P A B C e) (hn : 16 ≤ n) (bits : Sized A B C e n)
    (small : ready A.card B.card C.card) :
    ∀ p ∈ A ∪ B ∪ C, e p < bound (budget (height P) n) n := by
  intro p mem
  simp only [Finset.mem_union] at mem
  rcases mem with (x | x) | x
  · exact first_block h hn bits small p x
  · exact first_block (swap h) hn (swap_size bits) (by unfold ready at *; omega) p x
  exact first_block (rotate h) hn (rotate_size bits) (by unfold ready at *; omega) p x

theorem bits (ht : T ≤ 2 ^ m) {r : ℕ} (h : n ≤ 2 ^ r) :
    bound (budget T n) n ≤ 2 ^ (9490 + 168 * m + 910 * r) := by
  have b : budget T n ≤ 2 ^ (730 + 14 * m + 70 * r) := by
    rw [show 730 + 14 * m + 70 * r = m + m + (730 + 12 * m + 70 * r) by omega]
    exact SixBits.mul (SixBits.mul ht ht) (SixCeiling.bits ht h)
  rw [show 9490 + 168 * m + 910 * r =
    730 + 12 * (730 + 14 * m + 70 * r) + 70 * r by omega]
  exact SixCeiling.bits b h

set_option maxRecDepth 8192 in
theorem threshold (ht : T ≤ 2 ^ m) (hn : 24576 + 178 * m ≤ n) :
    bound (budget T n) n ≤ 2 ^ (n - 1) := by
  have h : n ≤ 2 ^ (n / 16384 + 14) := le_trans (by omega) (SixPartition.blocks _)
  exact (bits ht h).trans (Nat.pow_le_pow_right (by decide) (by omega))

set_option exponentiation.threshold 25000 in
theorem support (h : Problem P A B C e) (small : ready A.card B.card C.card) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24753 * height P ^ 178 := by
  intro p mem
  have ht := height_pos (SixCeiling.positive h mem)
  refine lt_of_lt_of_le ?_ (SixCeiling.polynomial (b := 24575) (k := 178) ht)
  apply SixCeiling.close (A := A) (B := B) (C := C) (e := e) _ p mem
  intro n hn sz i hi
  refine (all h (by omega) sz small i hi).trans_le ?_
  exact threshold (Nat.lt_log2_self (n := height P)).le (by omega)

theorem polynomial (h : Problem P A B C e) (small : ready A.card B.card C.card) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24753 * P ^ 356 := by
  intro p mem
  have pos := SixCeiling.positive h mem
  have sq : height P ≤ P ^ 2 := by
    rw [height, sq]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le pos.ne'))
  refine (support h small p mem).trans_le (Nat.mul_le_mul_left _ ?_)
  rw [show 356 = 2 * 178 by decide, pow_mul]
  exact Nat.pow_le_pow_left sq _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSkew
