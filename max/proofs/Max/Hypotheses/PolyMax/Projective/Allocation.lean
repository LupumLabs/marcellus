import Max.Hypotheses.PolyMax.Projective.Allocation.Choice
import Mathlib.Data.Fintype.Sigma

/-! # Exact allocation count for a multiset of slots

Choose distinct labels independently in each fiber. The resulting letters
are all different, so their permutations are free even when slots coincide.
-/

namespace Max.Hypotheses.PolyMax.Projective

open Finset Allocation
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {b : ℕ} {z : Fin b → ℂ} {L : ℂ → ℕ}

private theorem unique_choice {A B : Choice z L} {e f : Equiv.Perm (Fin b)}
    (eq : assign A ∘ e = assign B ∘ f) : A = B := by
  funext u
  apply Subtype.ext
  ext j
  rw [selected,selected]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨f (e.symm i),?_⟩
    simpa using (congrFun eq (e.symm i)).symm.trans (by simpa using hi)
  rintro ⟨i,hi⟩
  refine ⟨e (f.symm i),?_⟩
  simpa using (congrFun eq (f.symm i)).trans (by simpa using hi)

/-- Count the injective words above all distinct orderings, with a separate
choice of allowed labels at each occupied value. -/
theorem allocation_eq (z : Fin b → ℂ) (L : ℂ → ℕ) :
    b.factorial * multiplicity z L =
      ∑ v ∈ arrangements z, ((words v L).filter Function.Injective).card := by
  let U := Equiv.Perm (Fin b) × Choice z L
  let emit (u : U) : (v : Fin b → ℂ) × (Fin b → ℂ × ℕ) := ⟨z ∘ u.1,assign u.2 ∘ u.1⟩
  have size : (univ : Finset U).card = b.factorial * multiplicity z L := by
    rw [card_univ,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,card_choice]
  rw [← size,← card_sigma]
  refine card_bij (fun u _ => emit u) ?_ ?_ ?_
  · rintro ⟨e,A⟩ _
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨e,mem_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_words.mpr (fun i => ⟨rfl,valid A (e i)⟩),
        (assign_injective A).comp e.injective⟩⟩
  · rintro ⟨e,A⟩ _ ⟨f,B⟩ _ eq
    have same : assign A ∘ e = assign B ∘ f :=
      congrArg (fun a : (_ : Fin b → ℂ) × (Fin b → ℂ × ℕ) => a.2) eq
    obtain rfl := unique_choice same
    have h : e = f := Equiv.ext fun i => assign_injective A (congrFun same i)
    rw [h]
  · rintro ⟨v,y⟩ h
    obtain ⟨hv,hy⟩ := mem_sigma.mp h
    change v ∈ arrangements z at hv
    change y ∈ (words v L).filter Function.Injective at hy
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    obtain ⟨mem,inj⟩ := mem_filter.mp hy
    obtain ⟨A,hA⟩ := recover e mem inj
    choose f hf using hA
    have fi : Function.Injective f := by
      intro i j eq
      exact inj (by rw [← hf i,eq,hf j])
    let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
    have slots : z ∘ g = z ∘ e := by
      funext i
      exact (congrArg Prod.fst (hf i)).trans (mem_words.mp mem i).1
    refine ⟨(g,A),mem_univ _,?_⟩
    simp only [emit,slots,show assign A ∘ g = y from funext hf]

theorem allocation (z : Fin b → ℂ) (L : ℂ → ℕ) :
    b.factorial * multiplicity z L ≤
      ∑ v ∈ arrangements z, ((words v L).filter Function.Injective).card :=
  (allocation_eq z L).le

end
end Max.Hypotheses.PolyMax.Projective
