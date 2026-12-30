import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSkew

/-! # Polynomial bounds from the two smaller active supports

Only labels carrying positive exponents count. Among partitions of eight
active labels, exactly the shape (3, 3, 2) up to permutation escapes this
four-base grouping argument. This is an obstruction to the first local
pass. No assertion about existence of an exceptional solution is needed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixActive

open SixBlocks SixSupport SixSkew SixPartition

set_option autoImplicit false
noncomputable section

def active (A : Support) (e : Exponents) := A.filter fun i => e i ≠ 0

variable {P : ℕ} {A B C : Support} {e : Exponents}

theorem seven {a b c : ℕ} (small : a + b + c ≤ 7) : ready a b c := by
  unfold ready
  omega

theorem eight {a b c : ℕ} (total : a + b + c = 8) :
    ¬ ready a b c ↔ (a = 2 ∧ b = 3 ∧ c = 3) ∨
      (a = 3 ∧ b = 2 ∧ c = 3) ∨ (a = 3 ∧ b = 3 ∧ c = 2) := by
  unfold ready
  omega

theorem value_active (A : Support) (e : Exponents) : value (active A e) e = value A e :=
  Finset.prod_filter_of_ne fun i _ ne zero => ne (by rw [zero, pow_zero])

theorem restrict (h : Problem P A B C e) :
    Problem P (active A e) (active B e) (active C e) e := by
  have sub (X : Support) : active X e ⊆ X := Finset.filter_subset _ _
  refine ⟨fun i hi => h.first i (sub A hi), fun i hi => h.second i (sub B hi),
    fun i hi => h.third i (sub C hi), h.ab.mono (sub A) (sub B),
    h.ac.mono (sub A) (sub C), h.bc.mono (sub B) (sub C), ?_⟩
  simpa only [value_active] using h.equation

set_option exponentiation.threshold 25000 in
theorem polynomial (h : Problem P A B C e)
    (small : ready (active A e).card (active B e).card (active C e).card) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24753 * P ^ 356 := by
  intro p mem
  by_cases zero : e p = 0
  · rw [zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (SixCeiling.positive h mem))
  apply SixSkew.polynomial (restrict h) small p
  simp only [active, Finset.mem_union, Finset.mem_filter] at *
  tauto

/-- The largest block can contain arbitrarily many distinct prime powers. -/
theorem all_signs (A B C : Finset ℕ) (e : ℕ → ℕ)
    (prime : ∀ i ∈ A ∪ B ∪ C, Nat.Prime i)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (small : ready (active A e).card (active B e).card (active C e).card)
    (h : (∏ i ∈ A, i ^ e i) + (∏ i ∈ B, i ^ e i) = (∏ i ∈ C, i ^ e i) ∨
      (∏ i ∈ A, i ^ e i) + (∏ i ∈ C, i ^ e i) = (∏ i ∈ B, i ^ e i) ∨
      (∏ i ∈ B, i ^ e i) + (∏ i ∈ C, i ^ e i) = (∏ i ∈ A, i ^ e i)) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 24753 * top A B C ^ 356 := by
  have valid (i) (hi : i ∈ A ∪ B ∪ C) : i.Prime ∧ i ≤ top A B C :=
    ⟨prime i hi, Finset.le_sup (f := id) hi⟩
  exact polynomial ⟨fun i hi => valid i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)),
    fun i hi => valid i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)),
    fun i hi => valid i (Finset.mem_union_right _ hi), ab, ac, bc, h⟩ small

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixActive
