import Max.Hypotheses.PolyMax.Projective.Allocation.Basic
import Mathlib.Data.Finset.Powerset

/-! # Choosing label sets and a reference ordering -/

namespace Max.Hypotheses.PolyMax.Projective.Allocation

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {b : ℕ} {z : Fin b → ℂ} {L : ℂ → ℕ}

def slots (z : Fin b → ℂ) (u : ℂ) := univ.filter fun i => z i = u

/-- A label subset at every occupied value, of size equal to its slot count. -/
abbrev Choice (z : Fin b → ℂ) (L : ℂ → ℕ) :=
  (u : ↥(univ.image z)) → ↥((range (L u)).powersetCard (slots z u).card)

theorem card_choice (z : Fin b → ℂ) (L : ℂ → ℕ) :
    Fintype.card (Choice z L) = multiplicity z L := by
  simp only [Choice,Fintype.card_pi,Fintype.card_coe,card_powersetCard,card_range]
  exact prod_coe_sort _ (fun u => (L u).choose (slots z u).card)

private def order (A : Choice z L) (u : ↥(univ.image z)) :
    ↥(slots z u) ≃ ↥(A u).val :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,(mem_powersetCard.mp (A u).property).2])

/-- Assign the chosen labels to their original slots in any fixed order. -/
def assign (A : Choice z L) (i : Fin b) : ℂ × ℕ :=
  (z i, order A ⟨z i,mem_image_of_mem _ (mem_univ _)⟩ ⟨i,by simp [slots]⟩)

private lemma assign_at (A : Choice z L) (i : Fin b) (u : ↥(univ.image z)) (eq : z i = u) :
    (assign A i).2 = (order A u ⟨i,by simp [slots,eq]⟩).val := by
  rcases u with ⟨u,hu⟩
  change z i = u at eq
  subst u
  rfl

theorem assign_injective (A : Choice z L) : Function.Injective (assign A) := by
  intro i j eq
  have h : z i = z j := congrArg Prod.fst eq
  let u : ↥(univ.image z) := ⟨z j,mem_image_of_mem z (mem_univ _)⟩
  have lab := congrArg Prod.snd eq
  rw [assign_at A i u h,assign_at A j u rfl] at lab
  exact congrArg Subtype.val ((order A u).injective (Subtype.ext lab))

/-- The set of letters completely determines the underlying choice,
independently of the reference ordering. -/
theorem selected (A : Choice z L) (u : ↥(univ.image z)) (j : ℕ) :
    j ∈ (A u).val ↔ ∃ i, assign A i = (u.val,j) := by
  constructor
  · intro hj
    obtain ⟨⟨i,hi⟩,eq⟩ := (order A u).surjective ⟨j,hj⟩
    have h : z i = u := (mem_filter.mp hi).2
    refine ⟨i,Prod.ext h ?_⟩
    rw [assign_at A i u h]
    exact congrArg Subtype.val eq
  rintro ⟨i,hi⟩
  have h : z i = u := congrArg Prod.fst hi
  have eq : (assign A i).2 = j := congrArg Prod.snd hi
  rw [← eq,assign_at A i u h]
  exact Subtype.property _

theorem valid (A : Choice z L) (i : Fin b) : (assign A i).2 < L (z i) := by
  let u : ↥(univ.image z) := ⟨z i,mem_image_of_mem z (mem_univ _)⟩
  exact mem_range.mp ((mem_powersetCard.mp (A u).property).1
    ((selected A u _).mpr ⟨i,rfl⟩))

/-- Read the chosen sets back from any injectively labelled ordering. -/
theorem recover (e : Equiv.Perm (Fin b)) {y : Fin b → ℂ × ℕ}
    (hy : y ∈ words (z ∘ e) L) (inj : Function.Injective y) :
    ∃ A : Choice z L, ∀ i, ∃ j, assign A j = y i := by
  have fst (i) : (y (e.symm i)).1 = z i := by
    simpa using (mem_words.mp hy (e.symm i)).1
  let lab (i) := (y (e.symm i)).2
  have labels (u : ↥(univ.image z)) :
      (slots z u).image lab ∈ (range (L u)).powersetCard (slots z u).card := by
    refine mem_powersetCard.mpr ⟨?_,card_image_of_injOn ?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      apply mem_range.mpr
      simpa [lab,(mem_filter.mp hi).2] using (mem_words.mp hy (e.symm i)).2
    intro i hi j hj eq
    apply e.symm.injective
    apply inj
    exact Prod.ext (by rw [fst,fst,(mem_filter.mp hi).2,(mem_filter.mp hj).2]) eq
  let A : Choice z L := fun u => ⟨_,labels u⟩
  refine ⟨A,fun i => ?_⟩
  let u : ↥(univ.image z) := ⟨(y i).1,mem_image.mpr
    ⟨e i,mem_univ _,(mem_words.mp hy i).1.symm⟩⟩
  apply (selected A u (y i).2).mp
  exact mem_image.mpr ⟨e i,mem_filter.mpr ⟨mem_univ _,(mem_words.mp hy i).1.symm⟩,by simp [lab]⟩

end
end Max.Hypotheses.PolyMax.Projective.Allocation
