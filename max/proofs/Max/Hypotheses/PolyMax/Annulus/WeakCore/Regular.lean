import Max.Hypotheses.PolyMax.Annulus.WeakCore.Closest
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Selected

/-! # A common budget for varying the signs on the core -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics Lift ComplexDegree Sheet Finset
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {o : Fin n} {M : ℝ} {T : Finset (Fin n)}
  {q : Fin n → ℝ} {c : Fin n → ℂ}

/-- One ordinary class, and at most one more per discarded site. -/
def budget (n m : ℕ) := (n - m + 1) * order (m+1)

/-- Only the allowed exceptions cost a degree. No claim about nearest
sites is required for the simple complex lifts. -/
theorem localized {J : Type} [Fintype J] (scale : Scale p o M) (core : Core T o c)
    {a : Fin n → ℂ} (near : Inside c (radius T.card M) a) (E : Finset (Fin n))
    (sample : Carries J (system p a)
      (fun z => ∃ e ∈ E, Selected (insert e T) o (fun _ => 1/M^4) z)) :
    Fintype.card J ≤ E.card * order (T.card+1) := by
  letI : Nonempty (Fin n) := ⟨o⟩
  obtain ⟨K,small,span⟩ := common_sites p
  obtain ⟨z,inj,roots⟩ := sample
  let S (e) := insert e (T ∪ K)
  have keep (e) : T ⊆ S e := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have pivots (e) : K ⊆ S e := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  let part (e) := univ.filter fun j => Selected (S e) o (fun _ => 1/M^4) (z j)
  have one (e) : (part e).card ≤ order (T.card+1) := by
    have size : (S e).card ≤ T.card+1+13 := by
      have le := card_insert_le e (T ∪ K)
      have add := card_union_le T K
      unfold S
      omega
    have selected : Carries (part e) (system p a)
        (Selected (S e) o (fun _ => 1/M^4)) :=
      ⟨fun j => z j.val,inj.comp Subtype.val_injective,fun j =>
        ⟨(roots j.val).1,(mem_filter.mp j.property).2⟩⟩
    rw [← Fintype.card_coe]
    exact (selected_bound scale core near span (pivots e) (keep e) selected).trans
      (degree_le_order size)
  have cover : univ ⊆ E.biUnion part := by
    intro j _
    obtain ⟨e,he,ok⟩ := (roots j).2
    have sub : insert e T ⊆ S e := insert_subset_insert e subset_union_left
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr
      ⟨mem_univ _,fun i hi => ok i (mt (@sub i) hi)⟩⟩
  rw [← card_univ]
  exact (card_le_card cover).trans
    (card_biUnion_le_card_mul E part _ (fun e _ => one e))

/-- Count a finite list of distinct pairs of signs and regular equilibria.
The same real point can occur for several signings. -/
theorem regular {J : Type} [Fintype J] (scale : Scale p o M) (core : Core T o c)
    (near : Inside c (radius T.card M) (fun i => (q i : ℂ)))
    {s : J → Signs n} {x : J → Space} (aligned : ∀ j, Aligned T o (s j))
    (distinct : ∀ i j, s i = s j → x i = x j → i = j)
    (roots : ∀ j, Nondegenerate p (charges q (s j)) (x j)) :
    Fintype.card J ≤ budget n T.card := by
  letI : Nonempty (Fin n) := ⟨o⟩
  let z j := signed p (s j) (x j)
  have inj : Function.Injective z := by
    intro i j e
    obtain ⟨a,b⟩ := recover (roots i).1.1 e
    exact distinct i j a b
  let E := insert o Tᶜ
  have card : E.card = n-T.card+1 := by
    simp [E,card_insert_of_notMem,core.anchor,Finset.card_compl]
  rw [budget,← card]
  refine localized scale core near E ⟨z,inj,fun j => ⟨signed_iff.mpr (roots j),?_⟩⟩
  obtain ⟨e,_,closest⟩ := univ.exists_min_image (fun i => dist (x j) (p i)) univ_nonempty
  have hit (l) (hl : e ∈ insert l T) :=
    selected_real scale (subset_insert l T) (aligned j) (roots j).1 hl
      (fun i => closest i (mem_univ i))
  by_cases he : e ∈ T
  · exact ⟨o,mem_insert_self ..,hit o (mem_insert_of_mem he)⟩
  exact ⟨e,mem_insert_of_mem (mem_compl.mpr he),hit e (mem_insert_self ..)⟩

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
