import Max.Hypotheses.PolyMax.Bidegree.Arrangement.Exact

/-! # A totally real witness for every two-block Bézout coefficient

Rows are products of affine Vandermonde factors, one distinct parameter
per occurrence. The coefficient counts the balanced choices exactly,
including zero degrees and empty blocks.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

set_option autoImplicit false
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

/-- The selected simple real solutions exhaust the zero set. -/
theorem arrangement_exact (D : α ⊕ β → Degree) :
    ∃ (L : Point α β → α ⊕ β → ℝ) (x : Fin (budget D (Fintype.card α)) → Point α β),
      (∀ i, (fun z => L z i) ∈ level α β (D i)) ∧ Function.Injective x ∧
      Set.range x = {z | L z = 0} ∧
      ∀ i, L (x i) = 0 ∧ Function.Bijective (fderiv ℝ L (x i)) := by
  classical
  let u := Fintype.equivFin (Arrangement.Label D)
  let t : Arrangement.Label D → ℝ := fun i => (u i).val
  have inj : Function.Injective t :=
    Nat.cast_injective.comp (Fin.val_injective.comp u.injective)
  obtain ⟨x,hx,complete,regular⟩ := Arrangement.exact_system inj
    (Fintype.card_sum (α := α) (β := β))
  let e := (Fintype.equivFinOfCardEq (Arrangement.count D (Fintype.card α))).symm
  refine ⟨Arrangement.system t,x ∘ e,Arrangement.mem t,hx.comp e.injective,?_,fun i => regular (e i)⟩
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,complete]

/-- A single product system realizing the full coefficient as distinct
simple real solutions. -/
theorem arrangement (D : α ⊕ β → Degree) :
    ∃ (L : Point α β → α ⊕ β → ℝ) (x : Fin (budget D (Fintype.card α)) → Point α β),
      (∀ i, (fun z => L z i) ∈ level α β (D i)) ∧ Function.Injective x ∧
      ∀ i, L (x i) = 0 ∧ Function.Bijective (fderiv ℝ L (x i)) := by
  obtain ⟨L,x,degree,inj,_,reg⟩ := arrangement_exact D
  exact ⟨L,x,degree,inj,reg⟩

end
end Max.Hypotheses.PolyMax.Bidegree
