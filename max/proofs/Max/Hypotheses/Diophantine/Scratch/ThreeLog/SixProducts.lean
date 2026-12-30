import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixUniform

/-! # Small products of positive rational principal units

The index set is arbitrary and may be empty. Products concatenate,
inversion changes only the signs of exponents, and padding by trivial
factors preserves the product. The valuation estimate applies to at
most four factors, including multiplicatively dependent inputs.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProducts

open SixMatrix OneUnit

set_option autoImplicit false
noncomputable section

variable {p s n T U m k : ℕ} [Fact p.Prime] {x y : ℚ}

/-- A representation of x by at most m signed powers with the specified bit bounds. -/
def Factors (p : ℕ) [Fact p.Prime] (s n T m : ℕ) (x : ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ m ∧
    ∃ (γ : I → ℚ) (c : I → ℤ), (∀ i, 0 < γ i) ∧
      (∀ i, Principal p s (γ i)) ∧ (∀ i, OneClear.height (γ i) ≤ 2 ^ T) ∧
      (∀ i, (c i).natAbs ≤ 2 ^ n) ∧ (∏ i, γ i ^ c i) = x

theorem atom (pos : 0 < x) (unit : Principal p s x) (size : OneClear.height x ≤ 2 ^ T)
    (n : ℕ) : Factors p s n T 1 x := by
  refine ⟨Unit, inferInstance, by simp, fun _ => x, fun _ => 1, fun _ => pos, fun _ => unit,
    fun _ => size, fun _ => ?_, ?_⟩
  · exact Nat.pow_pos (by decide)
  simp

theorem mul (h : Factors p s n T m x) (g : Factors p s n T k y) :
    Factors p s n T (m + k) (x * y) := by
  obtain ⟨I, _, le, γ, c, pos, unit, height, key, eq⟩ := h
  obtain ⟨J, _, le', δ, b, pos', unit', height', key', eq'⟩ := g
  refine ⟨I ⊕ J, inferInstance, by rw [Fintype.card_sum]; exact Nat.add_le_add le le',
    Sum.elim γ δ, Sum.elim c b, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    exacts [pos i, pos' j]
  · rintro (i | j)
    exacts [unit i, unit' j]
  · rintro (i | j)
    exacts [height i, height' j]
  · rintro (i | j)
    exacts [key i, key' j]
  rw [Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) eq eq'

theorem inv (h : Factors p s n T m x) : Factors p s n T m x⁻¹ := by
  obtain ⟨I, fi, le, γ, c, pos, unit, height, key, eq⟩ := h
  refine ⟨I, fi, le, γ, -c, pos, unit, height, ?_, ?_⟩
  · intro i
    rw [Pi.neg_apply, Int.natAbs_neg]
    exact key i
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, eq]

theorem divide (h : Factors p s n T m x) (g : Factors p s n T k y) :
    Factors p s n T (m + k) (x / y) := by
  rw [div_eq_mul_inv]
  exact mul h (inv g)

theorem increase (h : Factors p s n T m x) (le : T ≤ U) : Factors p s n U m x := by
  obtain ⟨I, fi, card, γ, c, pos, unit, height, key, eq⟩ := h
  exact ⟨I, fi, card, γ, c, pos, unit, fun i =>
    (height i).trans (Nat.pow_le_pow_right (by decide) le), key, eq⟩

theorem pad (h : Factors p s n T m x) (small : m ≤ 4) (nz : x ≠ 1) :
    ∃ (γ : Roots 3) (c : Keys 3), SixPrimitive.Data p s n T γ c ∧ form γ c = x := by
  classical
  obtain ⟨I, _, card, γ, c, pos, unit, height, key, eq⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((card.trans small).trans_eq (Fintype.card_fin 4).symm)
  let β : Roots 3 := Function.extend e γ (fun _ => 1)
  let b : Keys 3 := Function.extend e c (fun _ => 0)
  have seen (i : I) : β (e i) = γ i ∧ b (e i) = c i :=
    ⟨e.injective.extend_apply _ _ _, e.injective.extend_apply _ _ _⟩
  have outside (j : Fin 4) (hj : j ∉ Set.range e) : β j = 1 ∧ b j = 0 :=
    ⟨Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj⟩
  have same : form β b = x := by
    rw [← eq]
    refine (Fintype.prod_of_injective e e.injective _ _
      (fun j hj => ?_) (fun i => ?_)).symm
    · rw [(outside j hj).2, zpow_zero]
    rw [(seen i).1, (seen i).2]
  refine ⟨β, b, ⟨?_, ?_, ?_, ?_, same.trans_ne nz⟩, same⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [(seen i).1]
      exact pos i
    rw [(outside j hj).1]
    exact one_pos
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [(seen i).1]
      exact unit i
    exact iff_valuation.mpr (Or.inl (outside j hj).1)
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [(seen i).1]
      exact height i
    rw [(outside j hj).1, show OneClear.height 1 = 1 by decide]
    exact Nat.pow_pos (by decide)
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [(seen i).2]
    exact key i
  simp [(outside j hj).2]

theorem valuation (hs : 0 < s) (even : p = 2 → 2 ≤ s) (small : s ≤ 3)
    (hn : 16 ≤ n) (ht : 0 < T) (h : Factors p s n T m x) (count : m ≤ 4) (nz : x ≠ 1) :
    padicValRat p (x - 1) < (SixUniform.bound T n : ℤ) := by
  obtain ⟨γ, c, data, rfl⟩ := pad h count nz
  exact SixUniform.valuation hs even small hn ht data

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProducts
