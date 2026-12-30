import Max.Hypotheses.PolyMax.Triple
import Mathlib.Combinatorics.Pigeonhole

/-! # Polynomial counts from a repeated radius

Only one triple per root is required. The set of sites supplying the
triple can be smaller than the set producing the field.
-/

namespace Max.Hypotheses.PolyMax

open Max.Hypotheses.Electrostatics
open Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {ι α : Type*} [Fintype ι] [Fintype α] {p : ι → Space} {q : ι → ℝ}

/-- The three equidistant points may be chosen from a fixed auxiliary set. -/
theorem triple_few_count {K : ℕ} (a : α → Space) (distinct : Function.Injective a) (S : Finset Space)
    (root : ∀ x ∈ S, Equilibrium p q x)
    (iso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (few : ∀ x ∈ S, (univ.image (fun i => dist x (p i))).card ≤ K)
    (triple : ∀ x ∈ S, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      dist x (a i) = dist x (a j) ∧ dist x (a i) = dist x (a k)) :
    S.card ≤ Fintype.card α ^ 3 *
      (2*((K+1) * (6*(K+1)^2*2 + 1))) := by
  classical
  let part (u : α × α × α) := S.filter fun x =>
    u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 ∧
    dist x (a u.1) = dist x (a u.2.1) ∧ dist x (a u.1) = dist x (a u.2.2)
  have cover : S ⊆ univ.biUnion part := by
    intro x hx
    obtain ⟨i,j,k,h⟩ := triple x hx
    exact mem_biUnion.mpr ⟨(i,j,k), mem_univ _, mem_filter.mpr ⟨hx,h⟩⟩
  have each (u) : (part u).card ≤
      2*((K+1) * (6*(K+1)^2*2 + 1)) := by
    rcases (part u).eq_empty_or_nonempty with empty | ne
    · simp [empty]
    obtain ⟨ab, ac, bc, _⟩ := (mem_filter.mp ne.choose_spec).2
    exact triple_few_bound (distinct.ne ab) (distinct.ne ac) (distinct.ne bc) _
      (fun x hx => root x (mem_filter.mp hx).1)
      (fun x hx => iso x (mem_filter.mp hx).1)
      (fun x hx => few x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2.2.2.2)
  refine ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun u _ => each u)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Without a distance budget, use the number of sites. -/
theorem triple_count (a : α → Space) (distinct : Function.Injective a) (S : Finset Space)
    (root : ∀ x ∈ S, Equilibrium p q x)
    (iso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (triple : ∀ x ∈ S, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      dist x (a i) = dist x (a j) ∧ dist x (a i) = dist x (a k)) :
    S.card ≤ Fintype.card α ^ 3 *
      (2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*2 + 1))) := by
  exact triple_few_count a distinct S root iso
    (fun _ _ => card_image_le.trans (le_of_eq card_univ)) triple

/-- Once there are more than twice as many distinct sites as distances,
the polynomial count is independent of the number of sites. -/
theorem few_radii_bound {K : ℕ} (distinct : Function.Injective p)
    (many : 2*K < Fintype.card ι) (S : Finset Space)
    (root : ∀ x ∈ S, Equilibrium p q x)
    (iso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (few : ∀ x ∈ S, (univ.image (fun i => dist x (p i))).card ≤ K) :
    S.card ≤ (2*K+1)^3 * (2*((K+1) * (6*(K+1)^2*2 + 1))) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2*K+1)) ≤ Fintype.card ι by rw [Fintype.card_fin]; omega)
  rw [← Fintype.card_fin (2*K+1)]
  refine triple_few_count (p ∘ e) (distinct.comp e.injective) S root iso few ?_
  intro x hx
  let f (i : ι) := dist x (p i)
  have size : (univ.image f).card * 2 < (univ : Finset (Fin (2*K+1))).card := by
    rw [card_univ, Fintype.card_fin]
    have h : (univ.image f).card ≤ K := few x hx
    omega
  obtain ⟨v,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ.image f) (f := f ∘ e) (fun i _ => mem_image_of_mem f (mem_univ (e i))) size
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp large
  exact ⟨i,j,k,ij,ik,jk, (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm,
    (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm⟩

end
end Max.Hypotheses.PolyMax
