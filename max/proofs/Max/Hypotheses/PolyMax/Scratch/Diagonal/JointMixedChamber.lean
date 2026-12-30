import Max.Hypotheses.PolyMax.Diagonal.JointMixedCage
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMinority

/-! # Local degree around a component that misses the end of a transfer

The compact space-time locus projects injectively to space. Clopen
separation from time one and from the other initial labels therefore
gives a single spatial neighbourhood with a zero-free side and top.
It may contain other components with no initial or terminal label.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChamber

open Electrostatics Set
open JointWeakDeleteMerge JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine
open JointMixedLocus
open Max.Hypotheses.PolyMax.Diagonal.JointMixedCageTrack
open Max.Hypotheses.PolyMax.Diagonal.JointMixedCageInitial
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space}

def Trapped (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  ∀ y, ((1:ℝ),y) ∉ component p q i j x

private theorem separate {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {x : X} {B : Set X} (cl : IsClosed B) (d : Disjoint B (connectedComponent x)) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Disjoint B U := by
  rw [connectedComponent_eq_iInter_isClopen,disjoint_iff_inter_eq_empty] at d
  obtain ⟨F,h⟩ := cl.isCompact.elim_finite_subfamily_closed _
    (fun i : {s : Set X // IsClopen s ∧ x ∈ s} => i.property.1.1) d
  exact ⟨⋂ i ∈ F, i.val,isClopen_biInter_finset fun i _ => i.property.1,
    mem_iInter₂.mpr fun i _ => i.property.2,disjoint_iff_inter_eq_empty.mpr h⟩

theorem project (r : Ready p q) (d : Directed q i j) :
    InjOn Prod.snd (surface p q (merge q i j)) := by
  rw [graph r d]
  rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩ (e : u = v)
  rw [e]

theorem chamber (r : Ready p q) (d : Directed q i j) (hx : Equilibrium p q x)
    (miss : Trapped p q i j x) :
    ∃ K : Set Space, IsCompact K ∧ Guard p q (merge q i j) K 1 ∧
      ∀ y, y ∈ roots p q K ↔ ((0:ℝ),y) ∈ component p q i j x := by
  let S := surface p q (merge q i j)
  let C := component p q i j x
  let a : S := ⟨(0,x),JointMixedLocus.initial hx _⟩
  let B := (JointWeakDeleteIndex.all p q).filter fun y => ((0:ℝ),y) ∉ C
  let bad := Prod.mk (0:ℝ) '' (↑B : Set Space)
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (JointMixedLocus.compact r d)
  let E := {w : S | w.val.1 = 1} ∪ Subtype.val ⁻¹' bad
  have cl : IsClosed E := (isClosed_eq continuous_subtype_val.fst continuous_const).union
    (((B.finite_toSet.image _).isClosed).preimage continuous_subtype_val)
  have eq : C = Subtype.val '' connectedComponent a :=
    connectedComponentIn_eq_image a.property
  have ds : Disjoint E (connectedComponent a) := by
    refine disjoint_left.mpr fun w he hw => ?_
    have inside : w.val ∈ C := eq.symm ▸ mem_image_of_mem _ hw
    rcases he with (one : w.val.1 = 1) | ⟨y,hy,e⟩
    · apply miss w.val.2
      rwa [← one,Prod.mk.eta]
    exact (Finset.mem_filter.mp hy).2 (e.symm ▸ inside)
  obtain ⟨U,op,live,avoid⟩ := separate cl ds
  have short (w : S) (hw : w ∈ U) : w.val.1 < 1 :=
    lt_of_le_of_ne w.property.1.2 fun he => disjoint_left.mp avoid (Or.inl he) hw
  let f := fun w : S => w.val.2
  have ct : Continuous f := continuous_subtype_val.snd
  have closed : IsClosed (f '' Uᶜ ∪ range p) :=
    (op.compl.isClosed.isCompact.image ct).isClosed.union (finite_range p).isClosed
  have sub : f '' U ⊆ (f '' Uᶜ ∪ range p)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩ (⟨v,hv,e⟩|⟨k,hk⟩)
    · exact hv ((show v = w from Subtype.ext (project r d v.property w.property e)).symm ▸ hw)
    exact (w.property.2.resolve_right fun gone => (short w hw).ne gone.1).1 k hk.symm
  obtain ⟨K,cp,within,away⟩ :=
    exists_compact_between (op.isClosed.isCompact.image ct) closed.isOpen_compl sub
  have back (w : S) (hk : w.val.2 ∈ K) : w ∈ U :=
    by_contra fun h => away hk (Or.inl ⟨w,h,rfl⟩)
  refine ⟨K,cp,?_,?_⟩
  · intro t ht y hy
    have off : ∀ k, y ≠ p k := fun k h => away hy (Or.inr ⟨k,h.symm⟩)
    refine ⟨off,fun h => ?_⟩
    let w : S := ⟨(t,y),ht,Or.inl ⟨off,h⟩⟩
    exact ⟨short w (back w hy),within ⟨w,back w hy,rfl⟩⟩
  intro y
  constructor
  · rintro ⟨hk,root⟩
    by_contra h
    let w : S := ⟨(0,y),JointMixedLocus.initial root _⟩
    have bady : y ∈ B :=
      Finset.mem_filter.mpr ⟨(JointWeakDeletePartition.member r.prepared.initial).mpr root,h⟩
    exact disjoint_left.mp avoid (Or.inr ⟨y,bady,rfl⟩) (back w hk)
  intro h
  refine ⟨?_,JointMixedComponent.zero h⟩
  obtain ⟨w,hw,e⟩ := eq ▸ (show ((0:ℝ),y) ∈ C from h)
  exact interior_subset (within ⟨w,op.connectedComponent_subset live hw,congrArg Prod.snd e⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChamber
