import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedExcursion
import Mathlib.Combinatorics.Hall.Finite

/-! # Distinct spatial representatives at one original force level

Each counted component offers two distinct positions. A position can
occur for only two donors, and for at most one actual component per
donor. Hall's theorem assigns a distinct position to each component
simultaneously across the entire star.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepresentatives

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointWeakDeleteSpine JointMixedNetwork JointMixedLocus JointMixedMinority JointMixedStar
open JointMixedMeeting JointMixedExcursion
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {τ : ℝ} {x : Space} {e f : Edge n}

theorem same (r : Ready p q) (big : Hub q j) (he : e ∈ pool p q j T) (hf : f ∈ pool p q j T)
    (oe : observation p q j τ e x) (of' : observation p q j τ f x) (eq : e.1 = f.1) : e = f := by
  rcases e with ⟨i,C⟩
  rcases f with ⟨l,D⟩
  change i = l at eq
  subst l
  obtain ⟨hi,mix⟩ := JointMixedNetwork.member.mp he
  have d : Directed q i j := ⟨(Finset.mem_erase.mp hi).1,big i⟩
  obtain ⟨_,t,ht,ct,rt⟩ := oe
  obtain ⟨_,u,hu,du,ru⟩ := of'
  have a : (t,x) ∈ surface p q (merge q i j) := ⟨Set.Ioo_subset_Icc_self ht,Or.inl rt⟩
  have b : (u,x) ∈ surface p q (merge q i j) := ⟨Set.Ioo_subset_Icc_self hu,Or.inl ru⟩
  have id := position r d a b rfl
  have eq : C = D := shared (Finset.mem_filter.mp mix).1
    (Finset.mem_filter.mp (JointMixedNetwork.member.mp hf).2).1 ct (id.symm ▸ du)
  rw [eq]

private theorem hall (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (P : F → Finset Space) (two : ∀ e, (P e).card = 2)
    (seen : ∀ e, ∀ z ∈ P e, observation p q j τ e.val z) (S : Finset F) :
    S.card ≤ (S.biUnion P).card := by
  let a (k : Σ _ : F, Space) : Σ _ : Space, Fin n := ⟨k.2,k.1.val.1⟩
  have h : (S.sigma P).card ≤ ((S.biUnion P).sigma (through p q j)).card := by
    refine Finset.card_le_card_of_injOn a ?_ ?_
    · rintro ⟨e,z⟩ h
      obtain ⟨inS,hz⟩ := Finset.mem_sigma.mp h
      obtain ⟨_,t,ht,_,root⟩ := seen e z hz
      exact Finset.mem_sigma.mpr ⟨Finset.mem_biUnion.mpr ⟨e,inS,hz⟩,
        Finset.mem_filter.mpr ⟨(JointMixedNetwork.member.mp (sub e.property)).1,t,ht.1,root⟩⟩
    rintro ⟨e,z⟩ he ⟨f,w⟩ hf eq
    have id : z = w := congrArg Sigma.fst eq
    subst w
    have name : e.val.1 = f.val.1 := congrArg (fun k : Σ _ : Space, Fin n => k.2) eq
    have ef : e = f := Subtype.ext (same r big (sub e.property) (sub f.property)
      (seen e z (Finset.mem_sigma.mp he).2) (seen f z (Finset.mem_sigma.mp hf).2) name)
    rw [ef]
  rw [Finset.card_sigma,Finset.card_sigma] at h
  have b := h.trans (Finset.sum_le_sum fun z _ => JointMixedMeeting.bound r j z)
  simp only [two,Finset.sum_const,smul_eq_mul] at b
  omega

theorem assign (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (tp : 0 < τ) (high : ∀ e ∈ F, above p q τ e.2) :
    ∃ g : F → Space, Function.Injective g ∧ ∀ e, observation p q j τ e.val (g e) := by
  have two (e : F) : ∃ z w, observation p q j τ e.val z ∧ observation p q j τ e.val w ∧ z ≠ w := by
    obtain ⟨mem,mix⟩ := JointMixedNetwork.member.mp (sub e.property)
    exact levels r ⟨(Finset.mem_erase.mp mem).1,big _⟩ mix tp (high _ e.property)
  choose z w l h ne using two
  let P (e : F) : Finset Space := {z e,w e}
  have card (e) : (P e).card = 2 := by simp [P,ne e]
  have seen (e) : ∀ u ∈ P e, observation p q j τ e.val u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|mem
    · exact l e
    exact (Finset.mem_singleton.mp mem).symm ▸ h e
  obtain ⟨g,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' P).mp
    (hall r big sub P card seen)
  exact ⟨g,inj,fun e => seen e _ (mem e)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepresentatives
