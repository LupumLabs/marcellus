import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageBalance

/-! # Separate finitely many components in an ambient compact set

An arbitrary finite sample in different components admits disjoint
compact neighborhoods. No point of the original closed set touches
their boundaries. Components outside the sample can be infinite in number.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSeparate

open Set Topology Filter
open scoped Classical
set_option autoImplicit false

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
  [Fintype ι] {S K : Set X} {f : ι → X}

private theorem sides (cp : IsCompact S) (mem : ∀ i, f i ∈ S)
    (sep : Function.Injective (fun i => connectedComponentIn S (f i))) (i : ι) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      f i ∈ A ∧ (∀ j, j ≠ i → f j ∈ B) ∧
      ∀ x ∈ S, A ∈ 𝓝 x ∨ B ∈ 𝓝 x := by
  letI := isCompact_iff_compactSpace.mp cp
  let g : ι → S := fun j => ⟨f j,mem j⟩
  obtain ⟨U,cl,sample⟩ := JointMixedCageBalance.select g (connectedComponent (g i))
  have tag (j) : g j ∈ U ↔ j = i := by
    rw [sample]
    refine ⟨fun h => sep ?_, fun e => by rw [e]⟩
    dsimp
    rw [connectedComponentIn_eq_image (mem j), connectedComponentIn_eq_image (mem i)]
    exact congrArg (Set.image Subtype.val) h
  have ac := (cl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have bc := (cl.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have sub : Subtype.val '' U ⊆ (Subtype.val '' Uᶜ)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,ey⟩
    exact hy ((Subtype.ext ey : y = x).symm ▸ hx)
  obtain ⟨O,op,ao,co⟩ := normal_exists_closure_subset ac bc.isOpen_compl sub
  obtain ⟨V,vo,av,cv⟩ := normal_exists_closure_subset ac op ao
  refine ⟨closure V,Oᶜ,isClosed_closure,op.isClosed_compl,
    disjoint_left.mpr (fun x hx no => no (cv hx)),subset_closure (av ⟨g i,(tag i).mpr rfl,rfl⟩),
    fun j ne h => co (subset_closure h) ⟨g j,mt (tag j).mp ne,rfl⟩,fun x hx => ?_⟩
  by_cases yes : (⟨x,hx⟩ : S) ∈ U
  · exact Or.inl (mem_of_superset (vo.mem_nhds (av ⟨⟨x,hx⟩,yes,rfl⟩)) subset_closure)
  right
  apply mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
    (show x ∈ (closure O)ᶜ from fun h => co h ⟨⟨x,hx⟩,yes,rfl⟩))
  exact compl_subset_compl.mpr subset_closure

theorem cages (cp : IsCompact K) (compact : IsCompact S) (inside : S ⊆ interior K)
    (mem : ∀ i, f i ∈ S) (sep : Function.Injective (fun i => connectedComponentIn S (f i))) :
    ∃ V : ι → Set X, (∀ i, IsCompact (V i)) ∧ (∀ i, V i ⊆ K) ∧ (∀ i, f i ∈ V i) ∧
      (∀ i x, x ∈ V i → x ∈ S → x ∈ interior (V i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → i = j := by
  choose A B ca cb dis a b full using sides compact mem sep
  let W (i k : ι) := if i = k then A k else B k
  refine ⟨fun i => K ∩ ⋂ k, W i k,fun i => cp.inter_right (isClosed_iInter fun k => ?_),
    fun _ => inter_subset_left,fun i => ⟨interior_subset (inside (mem i)), mem_iInter.mpr ?_⟩,
    fun i x hx hs => mem_interior_iff_mem_nhds.mpr
      (inter_mem (mem_interior_iff_mem_nhds.mp (inside hs)) (iInter_mem.mpr ?_)),
    fun i j x hi hj => ?_⟩
  · unfold W
    split
    · exact ca k
    exact cb k
  · intro k
    unfold W
    split
    · subst k
      exact a i
    exact b k i (by assumption)
  · intro k
    have atx : x ∈ W i k := mem_iInter.mp hx.2 k
    have avoid : x ∈ A k → x ∉ B k := fun h => disjoint_left.mp (dis k) h
    by_cases eq : i = k
    · simp only [W,if_pos eq] at atx ⊢
      exact (full k x hs).resolve_right fun h => avoid atx (mem_of_mem_nhds h)
    simp only [W,if_neg eq] at atx ⊢
    exact (full k x hs).resolve_left fun h => avoid (mem_of_mem_nhds h) atx
  · by_contra ne
    have left : x ∈ W i j := mem_iInter.mp hi.2 j
    have right : x ∈ W j j := mem_iInter.mp hj.2 j
    simp only [W,if_neg ne,if_true] at left right
    exact disjoint_left.mp (dis j) right left

end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSeparate
