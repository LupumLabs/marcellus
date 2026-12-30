import Max.Hypotheses.PolyMax.Bidegree.Truncated.Ternary

/-! # A truncated bidegree count for the relative distance equations

The first block has dimension four. The rows are one spatial quadratic,
three force rows of bidegree (1,3), then one binary row of bidegree
(1,2) per variable in the second block. At degree (m+7,h), the quotient
uses the lower tail of a binomial expansion plus a boundary allowance.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Truncated

set_option autoImplicit false
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

private theorem spatial_model (a : ℝ) :
    model (α := α) (β := β) a (2,0) = (xrow a).power 2 := by
  simp [model,Row.power_zero,Row.times,Row.unit]
  rfl

/-- The spatial degree needs no upper bound once every binary branch
has enough second degree, including the three force-row losses. -/
theorem truncated_reduces_slack (ha : Fintype.card α = 4)
    {t : Option (Fin 3) ⊕ β → ℝ} (inj : Function.Injective t)
    (d : Option (Fin 3) ⊕ β → Degree)
    (d0 : d (.inl none) = (2,0)) (d1 : ∀ i, d (.inl (some i)) = (1,3))
    (d2 : ∀ i, d (.inr i) = (1,2)) {x h w : ℕ}
    (low : Fintype.card β + 4 ≤ x)
    (top : x ≤ Fintype.card β + w ∨ Fintype.card β + 6 < h) (hy : 6 ≤ h) :
    ReducesAt (range (fun i => model (α := α) (β := β) (t i) (d i)))
      (x,h) (cutWith w (Fintype.card β) h) := by
  classical
  let S := range (fun i => model (α := α) (β := β) (t i) (d i))
  let z : Option (Fin 3) ⊕ β := .inl none
  let f := Finset.univ.image (fun i : Fin 3 => (Sum.inl (some i) : Option (Fin 3) ⊕ β))
  let v := Finset.univ.image (Sum.inr : β → Option (Fin 3) ⊕ β)
  have fc : f.card = 3 := by
    unfold f
    rw [Finset.card_image_of_injective _ (by intro i j eq; simpa using eq)]
    simp
  have vc : v.card = Fintype.card β :=
    (Finset.card_image_of_injective _ Sum.inr_injective).trans Finset.card_univ
  have norm : (xrow (t z)).power 2 ∈ S := by
    rw [← spatial_model,← d0]
    exact mem_range_self z
  have enough : Fintype.card α ≤ Fintype.card (Option (Fin 3) ⊕ β) := by simp [ha]
  rw [cutWith_eq]
  apply ReducesAt.copies (a := xrow (t z)) (n := 1) (e := (x-1,h)) norm
  · simp [xrow,Prod.mk_add_mk]
    omega
  rintro ⟨y,b⟩ ⟨lx,lh⟩ ⟨ux,uh⟩
  change x-1 ≤ y at lx
  change y ≤ x at ux
  change h ≤ b at lh
  change b ≤ h at uh
  obtain rfl := le_antisymm lh uh
  rw [show ternaryWith w (Fintype.card β) h 3 0 =
      ternaryWith w v.card h f.card (∅ : Finset (Option (Fin 3) ⊕ β)).card by simp [vc,fc]]
  refine force_rows_slack (w := w) inj enough {z} ∅ f v (by simp [ha,fc]) vc.symm
    (by omega) (by simp; omega) (by omega) le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simp [z]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    simp [z,f]
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact mem_insert _ _
  · simp
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact mem_insert_of_mem _ ⟨.inl (some j),by simp only [d1]⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact mem_insert_of_mem _ ⟨.inr j,by simp only [d2]⟩

/-- A fixed-degree reduction of the product model for the relative
distance system. The second degree may be any integer at least six. -/
theorem truncated_reduces (ha : Fintype.card α = 4)
    {t : Option (Fin 3) ⊕ β → ℝ} (inj : Function.Injective t)
    (d : Option (Fin 3) ⊕ β → Degree)
    (d0 : d (.inl none) = (2,0)) (d1 : ∀ i, d (.inl (some i)) = (1,3))
    (d2 : ∀ i, d (.inr i) = (1,2)) {h : ℕ} (hy : 6 ≤ h) :
    ReducesAt (range (fun i => model (α := α) (β := β) (t i) (d i)))
      (Fintype.card β + 7,h) (cut (Fintype.card β) h) :=
  truncated_reduces_slack (w := 7) ha inj d d0 d1 d2 (by omega) (.inl le_rfl) hy

end
end Max.Hypotheses.PolyMax.Bidegree
