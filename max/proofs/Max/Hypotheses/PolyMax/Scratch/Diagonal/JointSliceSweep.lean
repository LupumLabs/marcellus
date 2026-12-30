import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceThicken

/-! # A single set of exceptional times for closed systems

A separated piece missing a time stays separated from that time
in every sufficiently small thickening. For a finite list of failed
intervals take a common regularization. Compactness of finite tuples
of times then gives one list meeting every failed closed interval.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSweep

open Set Filter Topology MvPolynomial JointSliceClosed JointSliceThicken JointSliceSlab
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev UnitTime := Icc (0:ℝ) 1

theorem simultaneous {α : Type*} {b : ℕ} (I : α → Set ℝ)
    (cl : ∀ a, IsClosed (I a)) (sub : ∀ a, I a ⊆ UnitTime)
    (finite : ∀ F : Finset α, ∃ B : Finset ℝ, B.card ≤ b ∧ ∀ a ∈ F, ∃ t ∈ B, t ∈ I a) :
    ∃ B : Finset ℝ, B.card ≤ b ∧ ∀ a, ∃ t ∈ B, t ∈ I a := by
  let W (a : α) := ⋃ k : Fin b, {x : Fin b → UnitTime | (x k).val ∈ I a}
  have closed (a) : IsClosed (W a) :=
    isClosed_iUnion_of_finite fun k =>
      (cl a).preimage (continuous_subtype_val.comp (continuous_apply k))
  have all (F : Finset α) : (⋂ a ∈ F, W a).Nonempty := by
    obtain ⟨B,bd,h⟩ := finite F
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card B ≤ Fintype.card (Fin b) by simpa)
    let f (t : B) := projIcc (0:ℝ) 1 zero_le_one t.val
    let g := Function.extend e f (fun _ => (⟨0,left_mem_Icc.mpr zero_le_one⟩ : UnitTime))
    refine ⟨g,mem_iInter₂.mpr fun a ha => ?_⟩
    obtain ⟨t,ht,hit⟩ := h a ha
    refine mem_iUnion.mpr ⟨e ⟨t,ht⟩,?_⟩
    change (g _).val ∈ I a
    unfold g
    rw [e.injective.extend_apply]
    simp only [f,projIcc_of_mem zero_le_one (sub a hit)]
    exact hit
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty closed all
  refine ⟨Finset.univ.image fun k => (x k).val,Finset.card_image_le.trans (by simp),fun a => ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hx a)
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ k),hk⟩

variable {σ ι : Type*} {K : Set (σ → ℝ)} {p : ι → MvPolynomial σ ℝ}
  {i : σ} {J : Set ℝ} {D : ℕ}

def Sweeps (i : σ) (K : Set (σ → ℝ)) (J : Set ℝ) : Prop :=
  ∀ U V, IsClosed U → IsClosed V → Disjoint U V → slab i K J ⊆ U ∪ V →
    ∀ x ∈ slab i K J, x ∈ U → ∀ t ∈ J, ∃ y ∈ slab i K J, y ∈ U ∧ y i = t

private theorem persists [Fintype σ] (cp : IsCompact K) (cl : IsClosed J) (iv : Convex ℝ J)
    (miss : ¬ Sweeps i (feasible K p) J) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ A, IsCompact A → feasible K p ⊆ A → A ⊆ feasible K (shift p ε) →
      ¬ ∀ x ∈ slab i A J, JointSliceRefuge.Rise i A x := by
  unfold Sweeps at miss
  push Not at miss
  obtain ⟨U,V,cu,cv,dis,cover,x,hx,hit,t,ht,avoid⟩ := miss
  have c := JointSliceSlab.compact (JointSliceClosed.compact cp p) i cl
  obtain ⟨P,Q,op,oq,up,vq,pq⟩ := normal_separation (c.isClosed.inter cu) (c.isClosed.inter cv)
    (dis.mono inter_subset_right inter_subset_right)
  let R := P ∩ {y : σ → ℝ | y i ≠ t}
  have ro : IsOpen R := op.inter (isOpen_ne_fun (continuous_apply i) continuous_const)
  have sub : feasible (slab i K J) p ⊆ R ∪ Q := by
    intro y hy
    have hy' : y ∈ slab i (feasible K p) J := ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩
    rcases cover hy' with h|h
    · exact .inl ⟨up ⟨hy',h⟩,avoid y hy' h⟩
    exact .inr (vq ⟨hy',h⟩)
  filter_upwards [limit (JointSliceSlab.compact cp i cl) (ro.union oq) sub]
    with ε h A ca inA outA reg
  have hx' : x ∈ slab i A J := ⟨inA hx.1,hx.2⟩
  have all : connectedComponentIn (slab i A J) x ⊆ R ∪ Q := by
    intro y hy
    have hy' := connectedComponentIn_subset _ _ hy
    exact h ⟨⟨(outA hy'.1).1,hy'.2⟩,(outA hy'.1).2⟩
  have one := IsPreconnected.subset_or_subset ro oq (pq.mono_left inter_subset_left)
    all isPreconnected_connectedComponentIn
  have left := one.resolve_right fun right =>
    disjoint_left.mp pq (up ⟨hx,hit⟩) (right (mem_connectedComponentIn hx'))
  obtain ⟨y,hy,eq⟩ := (regular ca cl iv reg hx' ht).nonempty
  exact (left hy).2 eq

/-- An interval avoiding the exceptional times cannot contain a separated
piece of the system that dies or is born inside the interval. -/
theorem events [Fintype σ] [Fintype ι] (cp : IsCompact K) (inside : feasible K p ⊆ interior K)
    (deg : ∑ j, (p j).totalDegree ≤ D) (i : σ) :
    ∃ B : Finset ℝ, B.card ≤ (2*D+2)^Fintype.card σ ∧
      ∀ J ⊆ UnitTime, IsClosed J → Convex ℝ J → Disjoint J (B : Set ℝ) →
      Sweeps i (feasible K p) J := by
  let Bad := {J : Set ℝ // J ⊆ UnitTime ∧ IsClosed J ∧ Convex ℝ J ∧ ¬ Sweeps i (feasible K p) J}
  have finite (F : Finset Bad) : ∃ B : Finset ℝ, B.card ≤ (2*D+2)^Fintype.card σ ∧
      ∀ J ∈ F, ∃ t ∈ B, t ∈ J.val := by
    have all := (F.eventually_all (l := 𝓝 (0:ℝ))).mpr (fun J _ =>
      persists cp J.property.2.1 J.property.2.2.1 J.property.2.2.2)
    obtain ⟨ε,he,sub,fail⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
      (((limit cp isOpen_interior inside).and all).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨A,B,bd,ca,sa,sb,reg⟩ := surround cp sub he deg i
    refine ⟨B,bd,fun J hj => ?_⟩
    by_contra! no
    exact fail J hj A ca sa sb fun x hx => reg x hx.1 (fun h => no (x i) h hx.2)
  obtain ⟨B,bd,all⟩ := simultaneous (fun J : Bad => J.val)
    (fun J => J.property.2.1) (fun J => J.property.1) finite
  refine ⟨B,bd,fun J sub cl iv dis => ?_⟩
  by_contra bad
  obtain ⟨t,ht,hit⟩ := all ⟨J,sub,cl,iv,bad⟩
  exact disjoint_left.mp dis hit ht

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSweep
