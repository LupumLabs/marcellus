import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Real harmonic decomposition for a symmetric linear relation

The state rows need not be independent. Compress the paired velocity
rows to the span of the states, then diagonalize there. The orthogonal
complement accounts for the infinite frequency.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Dual
noncomputable section

open scoped RealInnerProductSpace
open Submodule

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (v z : ι → E)

private theorem compress
    (h : ∀ i j, ⟪v i,z j⟫ = ⟪z i,v j⟫) :
    let U := span ℝ (Set.range v)
    ∃ T : U →ₗ[ℝ] U, T.IsSymmetric ∧
      ∀ (x : U) i, ⟪v i,(T x : E)⟫ = ⟪z i,(x : E)⟫ := by
  let U := span ℝ (Set.range v)
  have hv (i) : v i ∈ U := subset_span (Set.mem_range_self i)
  have lift (x : U) : ∃ y : U, ∀ i, ⟪v i,(y : E)⟫ = ⟪z i,(x : E)⟫ := by
    refine span_induction (p := fun a _ => ∃ y : U, ∀ i, ⟪v i,(y : E)⟫ = ⟪z i,a⟫)
      ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨j,rfl⟩
      refine ⟨U.orthogonalProjectionOnto (z j),fun i => ?_⟩
      exact (U.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v i,hv i⟩ (z j)).trans (h i j)
    · exact ⟨0,by simp⟩
    · rintro a b _ _ ⟨y,hy⟩ ⟨w,hw⟩
      exact ⟨y+w,by simp [inner_add_right,hy,hw]⟩
    · rintro r a _ ⟨y,hy⟩
      exact ⟨r • y,by simp [inner_smul_right,hy]⟩
  choose f hf using lift
  have uniq {x y : U} (he : ∀ i, ⟪v i,(x : E)⟫ = ⟪v i,(y : E)⟫) : x = y := by
    apply ext_inner_left ℝ
    intro a
    refine span_induction (p := fun w _ => ⟪w,(x : E)⟫ = ⟪w,(y : E)⟫)
      ?_ (by simp) ?_ ?_ a.property
    · rintro _ ⟨i,rfl⟩
      exact he i
    · intro _ _ _ _ ha hb
      rw [inner_add_left,inner_add_left,ha,hb]
    intro _ _ _ ha
    rw [real_inner_smul_left,real_inner_smul_left,ha]
  let T : U →ₗ[ℝ] U := {
    toFun := f
    map_add' := fun x y => uniq (by simp [hf,inner_add_right])
    map_smul' := fun r x => uniq (by simp [hf,inner_smul_right]) }
  have Tv (i) : T ⟨v i,hv i⟩ = U.orthogonalProjectionOnto (z i) := by
    apply uniq
    intro j
    exact (hf ⟨v i,hv i⟩ j).trans ((h j i).symm.trans
      (U.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v j,hv j⟩ (z i)).symm)
  refine ⟨T,?_,hf⟩
  intro x y
  refine span_induction (p := fun a ha => ⟪T ⟨a,ha⟩,y⟫ = ⟪(⟨a,ha⟩ : U),T y⟫)
    ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨i,rfl⟩
    rw [Tv,U.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (hf y i).symm
  · change ⟪T 0,y⟫ = ⟪(0 : U),T y⟫
    simp
  · intro a b ha hb ha' hb'
    change ⟪T (⟨a,ha⟩ + ⟨b,hb⟩),y⟫ = ⟪(⟨a,ha⟩ : U) + ⟨b,hb⟩,T y⟫
    rw [map_add,inner_add_left,inner_add_left,ha',hb']
  intro r a ha ha'
  change ⟪T (r • ⟨a,ha⟩),y⟫ = ⟪r • (⟨a,ha⟩ : U),T y⟫
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,ha']

/-- A Parseval family of directions. On each one either all states vanish
or all velocities are obtained by the same real scalar multiplication. -/
theorem spectrum
    (h : ∀ i j, ⟪v i,z j⟫ = ⟪z i,v j⟫) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → E),
      (∀ x, ∑ k, ⟪e k,x⟫ ^ 2 = ‖x‖ ^ 2) ∧
      ∀ k, (∀ i, ⟪e k,v i⟫ = 0) ∨ ∃ w : ℝ, ∀ i, ⟪e k,z i⟫ = w * ⟪e k,v i⟫ := by
  let U := span ℝ (Set.range v)
  obtain ⟨T,hs,hT⟩ := compress v z h
  let b := hs.eigenvectorBasis rfl
  let c := stdOrthonormalBasis ℝ Uᗮ
  refine ⟨_,inferInstance,Sum.elim (fun k => (b k : E)) (fun k => (c k : E)),?_,?_⟩
  · intro x
    rw [Fintype.sum_sum_type,norm_sq_eq_add_norm_sq_projection x U,
      ← b.sum_sq_inner_right,← c.sum_sq_inner_right]
    dsimp only [U]
    simp only [Sum.elim_inl,Sum.elim_inr,inner_orthogonalProjectionOnto_eq_of_mem_left]
  rintro (k|k)
  · right
    refine ⟨hs.eigenvalues rfl k,fun i => ?_⟩
    change ⟪(b k : E),z i⟫ = _ * ⟪(b k : E),v i⟫
    rw [real_inner_comm,← hT,show T (b k) = hs.eigenvalues rfl k • b k from
      hs.apply_eigenvectorBasis rfl k,coe_smul_of_tower,inner_smul_right,real_inner_comm (v i)]
  left
  intro i
  rw [real_inner_comm]
  exact (U.mem_orthogonal _).mp (c k).property _ (subset_span (Set.mem_range_self i))

end
end Mhd.Kyp.Hall.Model.Cycle.Dual
