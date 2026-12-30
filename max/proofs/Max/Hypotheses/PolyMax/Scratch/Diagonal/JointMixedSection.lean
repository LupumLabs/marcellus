import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepresentatives

/-! # A common original force section for the full mixed count

Near zero every sufficiently small positive level works for the
whole finite star. This result gives no uniform threshold in n.
For any prescribed level, it applies without a loss of multiplicity
to the components with an excursion strictly above that level.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSection

open Electrostatics Set Filter Topology JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedNetwork JointMixedMinority
open JointMixedStar JointMixedExcursion JointMixedRepresentatives
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {τ : ℝ}

def Represented (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (τ : ℝ)
    (F : Finset (Edge n)) (S : Finset Space) :=
  ∃ g : F → Space, Function.Injective g ∧ (∀ e, observation p q j τ e.val (g e)) ∧
    S = Finset.univ.image g

theorem size {S : Finset Space} (h : Represented p q j τ F S) : S.card = F.card := by
  obtain ⟨g,inj,_,rfl⟩ := h
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]

theorem on_level {S : Finset Space} (h : Represented p q j τ F S) :
    ∀ z ∈ S, ‖field p q z‖ = τ * scale p q z ∧ ∃ e ∈ F, observation p q j τ e z := by
  obtain ⟨g,_,seen,rfl⟩ := h
  intro z hz
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(seen e).1,_,e.property,seen e⟩

theorem exists_set (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (tp : 0 < τ) (high : ∀ e ∈ F, above p q τ e.2) :
    ∃ S, Represented p q j τ F S ∧ S.card = F.card := by
  obtain ⟨g,inj,seen⟩ := assign r big sub tp high
  have rep : Represented p q j τ F (Finset.univ.image g) := ⟨g,inj,seen,rfl⟩
  exact ⟨_,rep,size rep⟩

theorem eventually_above (r : Ready p q) (big : Hub q j) (T : Finset Space) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ e ∈ pool p q j T, above p q τ e.2 := by
  apply (Finset.eventually_all _).mpr
  intro e he
  obtain ⟨mem,mix⟩ := JointMixedNetwork.member.mp he
  have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp mem).1,big _⟩
  obtain ⟨w,hw,⟨ht,root,_⟩,_⟩ := fold r d mix
  have nz := live r.prepared.inj d.ne (r.prepared.active e.1) root.1
  have eq := (JointWeakDeleteTrace.lengths (Ioo_subset_Icc_self ht)
    ((field_load ..).symm.trans root.2)).1
  have positive : 0 < ‖field p q w.2‖ := eq.symm ▸ mul_pos ht.1 (norm_pos_iff.mpr nz)
  have ct : ContinuousAt (fun τ : ℝ => τ * scale p q w.2) 0 := by fun_prop
  exact ((ct.eventually_lt continuousAt_const (by simpa using positive)).filter_mono
    nhdsWithin_le_nhds).mono fun _ small => ⟨w,hw,small⟩

theorem all (r : Ready p q) (big : Hub q j) (T : Finset Space) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ S, Represented p q j τ (pool p q j T) S ∧
      S.card = ∑ i ∈ senders j, JointMixedPacking.count p q i j T := by
  filter_upwards [eventually_above r big T,self_mem_nhdsWithin] with τ high tp
  obtain ⟨S,h,eq⟩ := exists_set r big (Finset.Subset.refl _) tp high
  refine ⟨S,h,eq.trans ?_⟩
  rw [pool,Finset.card_sigma]
  exact Finset.sum_congr rfl fun i hi =>
    (cardinality r ⟨(Finset.mem_erase.mp hi).1,big i⟩ T).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSection
