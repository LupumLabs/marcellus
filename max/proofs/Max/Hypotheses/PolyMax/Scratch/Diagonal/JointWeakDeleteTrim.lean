import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteChange

/-! # Restricting the matching to the same named starts

Delete a matched row if either of its endpoints is absent. Each
deleted row consumes one different absent endpoint. The net loss
in a lower bound by degree is at most twice the number of absent
starts. This includes absences within already protected components.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTrim

open Electrostatics Challenge Finset
open JointWeakDeleteIndex JointWeakDeletePairs JointWeakDeleteCluster JointWeakDeleteCell
open JointWeakDeleteChange JointWeakDeletePair
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι α : Type*} [Fintype ι] {C W : Finset α} {f g : ι → α}

theorem prune (hf : Function.Injective f) (hg : Function.Injective g)
    (ne : ∀ i j, f i ≠ g j) (sub : W ⊆ C) (loc : ∀ i, f i ∈ C ∧ g i ∈ C) :
    ∃ I : Finset ι, Fintype.card ι + W.card ≤ I.card + C.card ∧
      ∀ i ∈ I, f i ∈ W ∧ g i ∈ W := by
  let P (i : ι) := f i ∈ W ∧ g i ∈ W
  let d (i : ι) := if f i ∈ W then g i else f i
  have inj : Function.Injective d := by
    intro i j h
    unfold d at h
    split at h <;> split at h
    · exact hg h
    · exact (ne j i h.symm).elim
    · exact (ne i j h).elim
    · exact hf h
  have bad : (univ.filter (fun i => ¬ P i)).card ≤ (C \ W).card := by
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have out := (mem_filter.mp hi).2
    unfold d
    split
    · exact mem_sdiff.mpr ⟨(loc i).2,fun h => out ⟨by assumption,h⟩⟩
    · exact mem_sdiff.mpr ⟨(loc i).1,by assumption⟩
  refine ⟨univ.filter P,?_,fun i hi => (mem_filter.mp hi).2⟩
  have := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at this
  have := card_sdiff_add_card_eq_card sub
  omega

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {δ τ : ℝ} {T : Finset Space} {i j : Fin n}

def captured (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (T : Finset Space) :=
  univ.biUnion fun C : family p q δ T => part p q C.val

theorem subset (r : Regular p q) (active : ∃ i, q i ≠ 0) (dp : 0 < δ)
    (roots : ∀ x ∈ T, Equilibrium p q x) : T ⊆ captured p q δ T := by
  intro x hx
  let U : family p q δ T := ⟨_,mem_image_of_mem _ hx⟩
  exact mem_biUnion.mpr ⟨U,mem_univ U,(mem r).mpr
    ⟨self active dp (roots x hx),roots x hx⟩⟩

theorem counts (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ i, q i ≠ 0)
    (r : Regular p q) (best : Best p q i j) (dp : 0 < δ) (one : δ ≤ 1)
    (tn : 0 ≤ τ) (tol : τ ≤ JointWeakDeleteGuard.cost n δ)
    (starts : ∀ x ∈ T, Equilibrium p q x ∧ x ∈ JointWeak.weak p q τ d ∧ Short p q δ x) :
    (captured p q δ T).card ≤ maxCount n ∧
    (captured p q δ T).card ≤ maxCount (n-1) + 2 * budget p q δ T := by
  unfold captured
  rw [← cardinal p q (separate p q δ T)]
  refine ⟨JointWeakDeleteIndex.price hp active (separate p q δ T),?_⟩
  have live : ∃ i, q i ≠ 0 := ⟨0,active 0⟩
  apply JointWeakDeleteFamily.weak (d := d) hn hp live r best dp one tn tol
    (separate p q δ T)
  intro U
  obtain ⟨z,hz,e⟩ := locate U
  obtain ⟨root,dim,short⟩ := starts z hz
  exact ⟨z,root,dim,e ▸ protected_cell live dp root short⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTrim
