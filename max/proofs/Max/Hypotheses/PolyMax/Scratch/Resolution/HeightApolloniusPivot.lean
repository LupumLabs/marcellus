import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinary

/-! # Independent reference labels modulo a space of binary laws

The reference labels already occur among the original sources.
For every label i, the difference from a subset of these references
is an original binary combination. No nonempty subset of the retained
labels belongs to that space, even via a combination of many laws.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPivot

open HeightApolloniusBinary Finset Module Submodule
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {W : Submodule (ZMod 2) (Bits n)}

def width (W : Submodule (ZMod 2) (Bits n)) := finrank (ZMod 2) (Bits n ⧸ W)

def column (W : Submodule (ZMod 2) (Bits n)) (i : Fin n) := W.mkQ (mark {i})

def Free (W : Submodule (ZMod 2) (Bits n)) (U : Finset (Fin n)) :=
  ∀ T ⊆ U, mark T ∈ W → T = ∅

structure References (W : Submodule (ZMod 2) (Bits n)) (u : Fin b → Fin n) : Prop where
  inj : Function.Injective u
  lift : ∀ i : Fin n, ∃ T : Finset (Fin b), mark {i} + mark (T.image u) ∈ W
  free : Free W (univ.image u)

theorem balance (W : Submodule (ZMod 2) (Bits n)) :
    width W + finrank (ZMod 2) W = n := by
  simpa only [width,Bits,finrank_pi,Fintype.card_fin] using W.finrank_quotient_add_finrank

theorem fill (W : Submodule (ZMod 2) (Bits n)) :
    span (ZMod 2) (Set.range (column W)) = ⊤ := by
  have eq : column W = W.mkQ ∘ Pi.basisFun (ZMod 2) (Fin n) := by
    ext1 i
    rw [column,axis,Function.comp_apply]
  rw [eq,Set.range_comp,← map_span,Module.Basis.span_eq,Submodule.map_top,
    LinearMap.range_eq_top.mpr W.mkQ_surjective]

theorem extract (W : Submodule (ZMod 2) (Bits n)) :
    ∃ u : Fin (width W) → Fin n, Function.Injective u ∧
      span (ZMod 2) (Set.range (column W ∘ u)) = ⊤ ∧ LinearIndependent (ZMod 2) (column W ∘ u) := by
  obtain ⟨ι,v,inj,cover,ind⟩ := exists_linearIndependent' (ZMod 2) (column W)
  rw [fill] at cover
  letI := Fintype.ofInjective v inj
  have card : Fintype.card ι = width W := by
    rw [← finrank_span_eq_card ind,cover,finrank_top]
    rfl
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨v ∘ e,inj.comp e.injective,?_,ind.comp e e.injective⟩
  rw [← Function.comp_assoc,Set.range_comp,e.surjective.range_eq,Set.image_univ,cover]

theorem combine (W : Submodule (ZMod 2) (Bits n)) {u : Fin b → Fin n}
    (inj : Function.Injective u) (T : Finset (Fin b)) :
    W.mkQ (mark (T.image u)) = ∑ j ∈ T, (column W ∘ u) j := by
  rw [← total,sum_image inj.injOn,map_sum]
  rfl

theorem exists_refs (W : Submodule (ZMod 2) (Bits n)) :
    ∃ u : Fin (width W) → Fin n, References W u := by
  obtain ⟨u,inj,cover,ind⟩ := extract W
  refine ⟨u,inj,?_,?_⟩
  · intro i
    obtain ⟨T,eq⟩ := represent (v := column W ∘ u) (x := column W i)
      (by rw [cover]; exact mem_top)
    refine ⟨T,(Submodule.Quotient.mk_eq_zero W).mp ?_⟩
    rw [← mkQ_apply,map_add,combine W inj,eq]
    rw [column,← map_add,cancel,map_zero]
  intro T sub law
  let I := univ.filter fun j => u j ∈ T
  have same : I.image u = T := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hi)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hi⟩,rfl⟩
  have h : ∑ j ∈ I, (column W ∘ u) j = 0 := by
    rw [← combine W inj,same,mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero W).mpr law
  let a := fun j => if j ∈ I then (1 : ZMod 2) else 0
  have all := Fintype.linearIndependent_iff.mp ind a
    (by simpa only [a,ite_smul,one_smul,zero_smul,Fintype.sum_ite_mem] using h)
  have empty : I = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
    simpa [a,hj] using all j
  rw [← same,empty,image_empty]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPivot
