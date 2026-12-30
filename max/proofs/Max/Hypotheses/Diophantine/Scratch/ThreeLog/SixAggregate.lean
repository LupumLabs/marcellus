import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCeiling

/-! # A second local estimate after grouping a whole prime block

If one block already has small exponents, use its monomial as a single
base, with exponent one. A block of at least three primes has at most
four other labels when the total is at most seven. Its exponents therefore
satisfy the direct estimate, which supplies the required bit budget for
grouping. No ordering of the blocks or their values is assumed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAggregate

open SixBlocks SixProducts SixSupport SixUniform

set_option autoImplicit false
noncomputable section

def expanded (T n : ℕ) := 7 * T * bound T n

variable {P p T n : ℕ} {A B C : Support} {e : Exponents}

theorem increase (ht : 0 < T) (hn : 16 ≤ n) : T ≤ expanded T n :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans
    (Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one (large ht hn)))

theorem monotone (ht : 0 < T) (hn : 16 ≤ n) :
    bound T n ≤ bound (expanded T n) n :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (increase ht hn) _))

theorem size (hp : p.Prime) (le : p ≤ P) (h : Valid P A) (card : A.card ≤ 7)
    (key : ∀ i ∈ A, e i < bound (height P) n) :
    value A e ^ scale p ≤ 2 ^ expanded (height P) n := by
  have single (i) (hi : i ∈ A) : (i ^ e i) ^ scale p ≤ 2 ^ (height P * bound (height P) n) := by
    rw [← pow_mul, mul_comm (e i), pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left (SixBlocks.size hp le (h i hi).2) _).trans
      (Nat.pow_le_pow_right (by positivity) (key i hi).le)
  rw [value, ← Finset.prod_pow]
  refine (Finset.prod_le_pow_card A _ _ single).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.mul_le_mul_left _ card) (by unfold expanded; ring_nf; exact le_rfl)

theorem group [hp : Fact p.Prime] (le : p ≤ P) (h : Valid P A) (off : p ∉ A)
    (card : A.card ≤ 7) (key : ∀ i ∈ A, e i < bound (height P) n) :
    Factors p (depth p) n (expanded (height P) n) 1 ((value A e ^ scale p : ℕ) : ℚ) :=
  atom (Nat.cast_pos.mpr (Nat.pow_pos (pos h e))) (principal (foreign hp.out h off e))
    (height_cast (size hp.out le h card key)) n

theorem grouped (h : Problem P A B C e) (hn : 16 ≤ n) (bits : Sized A B C e n)
    (total : A.card + B.card + C.card ≤ 7) (big : 3 ≤ B.card) (p : ℕ) (mem : p ∈ A) :
    e p < bound (expanded (height P) n) n := by
  obtain ⟨prime, le⟩ := h.first p mem
  letI : Fact p.Prime := ⟨prime⟩
  have ne : 0 < A.card := Finset.card_pos.mpr ⟨p, mem⟩
  have ht := height_pos (prime.pos.trans_le le)
  have inc := increase ht hn
  have key := direct (swap h) hn (swap_size bits) (by omega)
  have other := factors le h.third (foreign_right h mem)
    (fun i hi => bits i (Finset.mem_union_right _ hi))
  have left := group le h.second (foreign_left h mem) (by omega) key
  exact local_bound h mem hn (ht.trans_le inc) left (SixProducts.increase other inc) (by omega)

theorem first_block (h : Problem P A B C e) (hn : 16 ≤ n) (bits : Sized A B C e n)
    (total : A.card + B.card + C.card ≤ 7) (p : ℕ) (mem : p ∈ A) :
    e p < bound (expanded (height P) n) n := by
  by_cases small : B.card + C.card ≤ 4
  · obtain ⟨prime, le⟩ := h.first p mem
    have ht := height_pos (prime.pos.trans_le le)
    exact (direct h hn bits small p mem).trans_le (monotone ht hn)
  by_cases big : 3 ≤ B.card
  · exact grouped h hn bits total big p mem
  exact grouped (flip h) hn (flip_size bits) (by omega) (by omega) p mem

theorem all (h : Problem P A B C e) (hn : 16 ≤ n) (bits : Sized A B C e n)
    (total : A.card + B.card + C.card ≤ 7) :
    ∀ p ∈ A ∪ B ∪ C, e p < bound (expanded (height P) n) n := by
  intro p mem
  simp only [Finset.mem_union] at mem
  rcases mem with (x | x) | x
  · exact first_block h hn bits total p x
  · exact first_block (swap h) hn (swap_size bits) (by omega) p x
  exact first_block (rotate h) hn (rotate_size bits) (by omega) p x

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAggregate
