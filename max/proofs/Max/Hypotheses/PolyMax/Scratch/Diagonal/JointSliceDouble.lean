import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePanel

/-! # Projected overlaps with one shared time variable

Lift both chart parameters independently, keeping time common.
Equality of the projected positions costs one quartic inequality
for quadratic maps. The test uses no choice of inverse on the axis.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDouble

open MvPolynomial Set JointSliceClosed JointSliceFreeze JointSlicePanel
  JointSliceSweep JointSliceSlab
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {σ X : Type*} [TopologicalSpace X] {D : ℕ}

abbrev Double (σ : Type*) := Lift (σ ⊕ σ)

def left (z : Double σ) : Lift σ := z ∘ Option.map Sum.inl
def right (z : Double σ) : Lift σ := z ∘ Option.map Sum.inr

def join (w : Lift σ × Lift σ) : Double σ := fun k =>
  k.elim (w.1 none) (Sum.elim (w.1 ∘ some) (w.2 ∘ some))

theorem continuous_left : Continuous (left (σ := σ)) :=
  continuous_pi fun i => continuous_apply (Option.map Sum.inl i)

theorem continuous_right : Continuous (right (σ := σ)) :=
  continuous_pi fun i => continuous_apply (Option.map Sum.inr i)

theorem continuous_join : Continuous (join (σ := σ)) := by
  apply continuous_pi
  rintro (_|i|i)
  · exact (continuous_apply none).comp continuous_fst
  · exact (continuous_apply (some i)).comp continuous_fst
  exact (continuous_apply (some i)).comp continuous_snd

theorem fst (x y : Lift σ) : left (join (x,y)) = x := by
  funext i
  cases i <;> rfl

theorem snd {x y : Lift σ} (e : x none = y none) : right (join (x,y)) = y := by
  funext i
  cases i
  · exact e
  rfl

variable [Fintype σ] (P Q : Panel σ X D)

def Compatible : Prop :=
  ∃ R : MvPolynomial (Option (σ ⊕ σ)) ℝ, R.totalDegree ≤ 4 ∧
    ∀ z, 0 ≤ eval z R ↔ P.f (left z) = Q.f (right z)

def envelope := left ⁻¹' P.K ∩ right ⁻¹' Q.K

def overlap : Set (Double σ) := {z | left z ∈ P.body ∧ right z ∈ Q.body ∧
  P.f (left z) = Q.f (right z)}

theorem compact : IsCompact (envelope P Q) := by
  refine ((P.cp.prod Q.cp).image continuous_join).of_isClosed_subset
    ((P.cp.isClosed.preimage continuous_left).inter (Q.cp.isClosed.preimage continuous_right)) ?_
  intro z hz
  refine ⟨(left z,right z),hz,?_⟩
  funext k
  rcases k with (_|i|i) <;> rfl

theorem inside : overlap P Q ⊆ interior (envelope P Q) := by
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.inter_mem
    (continuous_left.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (P.inside hz.1)))
    (continuous_right.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (Q.inside hz.2.1)))

theorem events (fit : Compatible P Q) :
    ∃ B : Finset ℝ, B.card ≤ (4*D+10) ^ (2*Fintype.card σ+1) ∧
      ∀ J ⊆ UnitTime, IsClosed J → Convex ℝ J → Disjoint J (B : Set ℝ) →
        Sweeps none (overlap P Q) J := by
  obtain ⟨R,dR,eq⟩ := fit
  let p : Option (Option Unit) → MvPolynomial (Option (σ ⊕ σ)) ℝ := fun i =>
    i.elim R fun j => j.elim (rename (Option.map Sum.inl) P.p)
      (fun _ => rename (Option.map Sum.inr) Q.p)
  have deg : ∑ i, (p i).totalDegree ≤ 2*D+4 := by
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [Fintype.sum_unique,p,Option.elim]
    have a := (totalDegree_rename_le (Option.map (Sum.inl : σ → σ ⊕ σ)) P.p).trans P.deg
    have b := (totalDegree_rename_le (Option.map (Sum.inr : σ → σ ⊕ σ)) Q.p).trans Q.deg
    omega
  have h : overlap P Q = feasible (envelope P Q) p := by
    ext z
    simp only [feasible,overlap,mem_inter_iff,mem_setOf_eq,envelope,mem_preimage,
      Option.forall,p,Option.elim,eval_rename,eq,Panel.body,JointSliceRefuge.localSet,left,right]
    tauto
  obtain ⟨B,bd,good⟩ := JointSliceSweep.events (compact P Q) (h ▸ inside P Q) deg none
  rw [← h] at good
  refine ⟨B,?_,good⟩
  rwa [Fintype.card_option,Fintype.card_sum,← two_mul,show 2*(2*D+4)+2 = 4*D+10 by omega] at bd

/-- An intersection of two projected pieces persists throughout the
interval, including its endpoints. -/
theorem meet {J : Set ℝ} (hd : 0 < D) (a : Stable P.body J) (b : Stable Q.body J)
    (reach : Sweeps none (overlap P Q) J)
    {C E : Set (Lift σ)} (hc : C ∈ parts (P.domain J)) (he : E ∈ parts (Q.domain J))
    (hit : (P.proj '' C ∩ Q.proj '' E).Nonempty) {t : ℝ} (ht : t ∈ J) :
    ∃ x, (t,x) ∈ P.proj '' C ∩ Q.proj '' E := by
  have csub : C ⊆ P.domain J := by
    obtain ⟨_,_,rfl⟩ := hc
    exact connectedComponentIn_subset _ _
  have esub : E ⊆ Q.domain J := by
    obtain ⟨_,_,rfl⟩ := he
    exact connectedComponentIn_subset _ _
  obtain ⟨cc,dc⟩ := P.part_closed hd a ⟨t,ht⟩ hc
  obtain ⟨ce,de⟩ := Q.part_closed hd b ⟨t,ht⟩ he
  let U := left ⁻¹' C ∩ right ⁻¹' E
  let V := left ⁻¹' (P.domain J \ C) ∪ right ⁻¹' (Q.domain J \ E)
  have cu : IsClosed U := (cc.preimage continuous_left).inter (ce.preimage continuous_right)
  have cv : IsClosed V := (dc.preimage continuous_left).union (de.preimage continuous_right)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    rintro z ⟨h₁,h₂⟩ (h|h)
    · exact h.2 h₁
    exact h.2 h₂
  have cover : slab none (overlap P Q) J ⊆ U ∪ V := by
    intro z hz
    by_cases l : left z ∈ C
    · by_cases r : right z ∈ E
      · exact .inl ⟨l,r⟩
      exact .inr (.inr ⟨⟨hz.1.2.1,hz.2⟩,r⟩)
    exact .inr (.inl ⟨⟨hz.1.1,hz.2⟩,l⟩)
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,eq⟩ := hit
  have time : x none = y none := congrArg Prod.fst eq.symm
  have pos : P.f x = Q.f y := congrArg Prod.snd eq.symm
  have start : join (x,y) ∈ slab none (overlap P Q) J := by
    refine ⟨?_,(csub hx).2⟩
    simp only [overlap,mem_setOf_eq,fst,snd time]
    exact ⟨(csub hx).1,(esub hy).1,pos⟩
  have startU : join (x,y) ∈ U := by
    simp only [U,mem_inter_iff,mem_preimage,fst,snd time]
    exact ⟨hx,hy⟩
  obtain ⟨z,hz,uz,et⟩ := reach U V cu cv dis cover _ start startU t ht
  exact ⟨P.f (left z),⟨left z,uz.1,Prod.ext et rfl⟩,
    right z,uz.2,Prod.ext et hz.1.2.2.symm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDouble
