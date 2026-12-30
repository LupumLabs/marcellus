import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPosition
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOccupied

/-! # At most one paired radial profile in general position

Removing at most one label makes the normalized profiles injective
on any sample above the chart price. This applies to ordinary events
at a fixed moving label, even with different demanded strengths.
General position is supplied separately from the prepared-array data.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGeneric

open Challenge SignSpread HeightApolloniusProfiles HeightApolloniusStretch
open HeightApolloniusPosition HeightApolloniusOccupied HeightApolloniusTransfer Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space} {x : Space}
  {i j k : Fin n}

theorem shared (price : Limited S K) (many : K < S.encard)
    (inj : Function.Injective p) (hx : x ∈ S) (off : ∀ i, x ≠ p i)
    (ij : i ≠ j) (kj : k ≠ j)
    (left : profile S x (p i) = profile S x (p j))
    (right : profile S x (p k) = profile S x (p j)) : i = k := by
  obtain ⟨_,l⟩ := repeated hx (off i) (off j) left
  obtain ⟨_,r⟩ := repeated hx (off k) (off j) right
  exact inj (matching price many (inj.ne ij) (inj.ne kj) l r)

theorem remove (price : Limited S K) (many : K < S.encard)
    (gp : GeneralPosition p) (inj : Function.Injective p) (hx : x ∈ S)
    (off : ∀ i, x ≠ p i) (ij : i ≠ j) (pair : profile S x (p i) = profile S x (p j)) :
    Set.InjOn (fun k => profile S x (p k)) {k | k ≠ i} := by
  intro k hk l hl h
  change k ≠ i at hk
  change l ≠ i at hl
  by_contra kl
  have jk : j ≠ k := by
    rintro rfl
    exact hl (shared price many inj hx off (Ne.symm kl) ij h.symm pair)
  have jl : j ≠ l := by
    rintro rfl
    exact hk (shared price many inj hx off kl ij h pair)
  exact many.not_ge (limit price gp inj hx off ij kl hk.symm hl.symm jk jl pair h)

theorem count (price : Limited S K) (many : K < S.encard)
    (gp : GeneralPosition p) (inj : Function.Injective p) (hx : x ∈ S)
    (off : ∀ i, x ≠ p i) : n ≤ (univ.image fun i => profile S x (p i)).card + 1 := by
  let f (i) := profile S x (p i)
  change n ≤ (univ.image f).card + 1
  by_cases h : Function.Injective f
  · simp [card_image_of_injective _ h]
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,eq,ij⟩ := h
  have sub : (univ.erase i).image f ⊆ univ.image f := image_subset_image (erase_subset _ _)
  have h := card_le_card sub
  rw [card_image_of_injOn (f := f) (fun _ hx' _ hy =>
    remove price many gp inj hx off ij eq (mem_erase.mp hx').1 (mem_erase.mp hy).1),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  omega

theorem column_labels (data : Prepared.Data p q) (gp : GeneralPosition p)
    (folds : ∀ y ∈ S, ArcWitness.Ordinary p q i y) (many : ArcCount.price n 2 < S.encard)
    (hx : x ∈ S) : n ≤ (univ.image fun j => profile S x (p j)).card + 1 := by
  obtain ⟨u,_,h,_⟩ := folds x hx
  have off := h.root.1
  rw [Prepared.line,SignSpread.Generic.sites] at off
  exact count (column folds) many gp data.inj hx off

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGeneric
