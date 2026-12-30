import Max.Hypotheses.PolyMax.SphereGeneric.Rank
import Max.Hypotheses.PolyMax.Realization.Rational

/-! # Dense conditions on the moving directions

A single radial parameter can avoid any proper linear subspace.
This removes repeated heights and a vanishing dipole. Rational
approximation on the active coordinates supplies affine spanning.
-/

namespace Max.Hypotheses.PolyMax.SphereGeneric

open Filter Topology Finset NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {N : ℕ} {s : Finset (Fin N)} {p t : Fin N → Space} {q : Fin N → ℝ}

/-- Rational noncoplanar approximations with an arbitrary fixed complement. -/
theorem rational_near (size : 4 ≤ s.card) (unit : ∀ i ∈ s, ‖p i‖ = 1) :
    ∃ᶠ u : Fin N → Space in 𝓝 p, (∀ i ∉ s, u i = p i) ∧ (∀ i ∈ s, ‖u i‖ = 1) ∧
      (¬Coplanar ℝ (u '' (s : Set (Fin N)))) ∧
      ∃ v : Fin N → Fin 3 → ℚ, ∀ i ∈ s, ∀ j, (v i j : ℝ) = u i j := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let r (l : Fin s.card) := p (e l)
  let extend (f : Fin s.card → Space) (i : Fin N) :=
    if h : i ∈ s then f (e.symm ⟨i,h⟩) else p i
  have ct : Continuous extend := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [extend, dif_pos hi]
      exact continuous_apply _
    simp only [extend, dif_neg hi]
    exact continuous_const
  have eq : extend r = p := by
    funext i
    by_cases hi : i ∈ s <;> simp [extend, hi, r]
  have limit : Tendsto extend (𝓝 r) (𝓝 p) := eq ▸ ct.tendsto r
  apply limit.frequently
  refine (Realization.rational_near_of_four r (fun l => unit _ (e l).property) size).mono ?_
  rintro u ⟨hu,span,v,rat⟩
  refine ⟨fun i hi => dif_neg hi, fun i hi => ?_, fun plane => span (plane.subset ?_),
    fun i => if h : i ∈ s then v (e.symm ⟨i,h⟩) else 0, fun i hi j => ?_⟩
  · simp [extend, hi, hu]
  · rintro _ ⟨l,rfl⟩
    refine ⟨e l,(e l).property,?_⟩
    simp [extend]
  · simp only [extend, dif_pos hi, rat]

theorem span_near (hs : s.Nonempty) (span : ¬Coplanar ℝ (p '' (s : Set (Fin N)))) :
    ∀ᶠ u in 𝓝 p, ¬Coplanar ℝ (u '' (s : Set (Fin N))) := by
  obtain ⟨i,hi⟩ := hs
  have near : ∀ᶠ u in 𝓝 p, ∀ a ∈ Metric.sphere (0 : Space) 1,
      ∃ j ∈ s, ⟪a,u j⟫ ≠ ⟪a,u i⟫ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro a ha
    have ex : ∃ j ∈ s, ⟪a,p j⟫ ≠ ⟪a,p i⟫ := by
      by_contra! level
      apply span
      apply Planar.coplanar_of_level (v := a) (by simpa using ha) (b := ⟪a,p i⟫)
      rintro _ ⟨j,hj,rfl⟩
      exact level j hj
    obtain ⟨j,hj,ne⟩ := ex
    have ct : Continuous (fun z : (Fin N → Space) × Space => ⟪z.2,z.1 j⟫ - ⟪z.2,z.1 i⟫) :=
      by fun_prop
    filter_upwards [ct.continuousAt.eventually_ne (x := (p,a)) (sub_ne_zero.mpr ne)]
      with z hz using ⟨j,hj,sub_ne_zero.mp hz⟩
  filter_upwards [near] with u hu plane
  obtain ⟨a,ha,_,level⟩ := Planar.normal plane
  obtain ⟨j,hj,ne⟩ := hu a (by simpa using ha)
  exact ne ((level _ ⟨j,hj,rfl⟩).trans (level _ ⟨i,hi,rfl⟩).symm)

private theorem avoid (p t : Fin N → Space) {i : Fin N} (hi : i ∈ s)
    {U : Submodule ℝ Space} (proper : U ≠ ⊤) :
    ∃ᶠ u in 𝓝 t, moved s p u i ∉ U ∧ ∀ j, j ≠ i → moved s p u j = moved s p t j := by
  have freq : ∃ᶠ v in 𝓝 (t i), v ∉ U := by
    by_contra! h
    exact proper (U.eq_top_of_nonempty_interior' ⟨t i,mem_interior_iff_mem_nhds.mpr h⟩)
  have ct : Continuous (Function.update t i) :=
    (continuous_update (A := fun _ : Fin N => Space) i).comp
      ((show Continuous (fun _ : Space => t) from continuous_const).prodMk continuous_id)
  have lim : Tendsto (Function.update t i) (𝓝 (t i)) (𝓝 t) := by
    simpa only [Function.update_eq_self] using ct.tendsto (t i)
  apply lim.frequently
  refine freq.mono fun v hv => ⟨fun bad => hv ?_,fun j hj => ?_⟩
  · simpa [moved,hi] using U.smul_mem ‖v‖ bad
  · simp [moved,Function.update_of_ne hj]

theorem dipole_near (p : Fin N → Space) (hs : s.Nonempty)
    (hq : ∀ i ∈ s, q i ≠ 0) (nz : ∀ i ∈ s, t i ≠ 0) :
    ∃ᶠ u in 𝓝 t, (∑ i, q i • moved s p u i) ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  have proper : ℝ ∙ moved s p t i ≠ ⊤ := by
    intro eq
    have ne : moved s p t i ≠ 0 := norm_ne_zero_iff.mp (by simp [moved_unit p nz i hi])
    have d := finrank_span_singleton (K := ℝ) ne
    rw [eq] at d
    simp [Space] at d
  by_contra! zero
  obtain ⟨u,⟨miss,fix⟩,hu⟩ := ((avoid p t hi proper).and_eventually zero).exists
  have diff : ∑ j, (q j • moved s p u j - q j • moved s p t j) = 0 := by
    rw [sum_sub_distrib, hu, zero.self_of_nhds, sub_self]
  rw [sum_eq_single_of_mem i (mem_univ i)] at diff
  · rw [smul_right_injective Space (hq i hi) (sub_eq_zero.mp diff)] at miss
    exact miss (Submodule.mem_span_singleton_self _)
  intro j _ hj
  rw [fix j hj, sub_self]

private abbrev Triple (s : Finset (Fin N)) :=
  {a : Fin N × Fin N × Fin N //
    a.1 ∈ s ∧ a.2.1 ∈ s ∧ a.2.2 ∈ s ∧ a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2}

private def distinct (a : Triple s) (u : Fin N → Space) : Prop :=
  ⟪u a.val.1,u a.val.2.1 - u a.val.2.2⟫ ≠ 0

private theorem distinct_near (a : Triple s) (good : distinct a p) :
    ∀ᶠ u in 𝓝 p, distinct a u := by
  have ct : Continuous (fun u : Fin N → Space =>
      ⟪u a.val.1,u a.val.2.1 - u a.val.2.2⟫) := by fun_prop
  exact ct.continuousAt.eventually_ne good

private theorem distinct_frequent (a : Triple s) (inj : Function.Injective (moved s p t)) :
    ∃ᶠ u in 𝓝 t, distinct a (moved s p u) := by
  obtain ⟨⟨i,j,k⟩,hi,_,_,ij,ik,jk⟩ := a
  have proper : (ℝ ∙ (moved s p t j - moved s p t k))ᗮ ≠ ⊤ := by
    rw [Ne, Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot]
    exact sub_ne_zero.mpr (inj.ne jk)
  refine (avoid p t hi proper).mono fun u hu => ?_
  change ⟪moved s p u i,moved s p u j - moved s p u k⟫ ≠ 0
  rw [hu.2 _ ij.symm,hu.2 _ ik.symm]
  exact fun e => hu.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr e)

theorem nonzero_near (nz : ∀ i ∈ s, t i ≠ 0) :
    ∀ᶠ u in 𝓝 t, ∀ i ∈ s, u i ≠ 0 :=
  (s.eventually_all).mpr fun i hi => (continuous_apply i).continuousAt.eventually_ne (nz i hi)

theorem injective_near (inj : Function.Injective p) : ∀ᶠ u in 𝓝 p, Function.Injective u :=
  Electrostatics.ExteriorStability.separate (g := fun i (u : Fin N → Space) => u i)
    (fun i => (continuous_apply i).continuousAt) inj

theorem heights_near (nz : ∀ i ∈ s, t i ≠ 0) (inj : Function.Injective (moved s p t)) :
    ∃ᶠ u in 𝓝 t, DistinctHeights s (moved s p u) := by
  have each (T : Finset (Triple s)) : ∃ᶠ u in 𝓝 t, ∀ a ∈ T, distinct a (moved s p u) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T _ ih =>
      rw [← frequently_frequently_nhds]
      refine (ih.and_eventually ((nonzero_near nz).and
        ((moved_smooth p nz).continuousAt.eventually (injective_near inj)))).mono ?_
      rintro r ⟨good,nr,ir⟩
      have near : ∀ᶠ u in 𝓝 r, ∀ b ∈ T, distinct b (moved s p u) :=
        (moved_smooth p nr).continuousAt.eventually (T.eventually_all.mpr
          fun b hb => distinct_near _ (good b hb))
      refine ((distinct_frequent a ir).and_eventually near).mono ?_
      rintro u ⟨new,old⟩ b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact new
      exact old b hb
  refine (each univ).mono fun u good i hi j hj k hk ij ik jk => ?_
  have ne := good ⟨(i,j,k),hi,hj,hk,ij,ik,jk⟩ (mem_univ _)
  simpa only [distinct, inner_sub_right, ne_eq, sub_eq_zero] using ne

theorem heights_open (height : DistinctHeights s p) : ∀ᶠ u in 𝓝 p, DistinctHeights s u := by
  have near : ∀ᶠ u in 𝓝 p, ∀ a : Triple s, distinct a u := by
    apply Filter.eventually_all.mpr
    intro a
    apply distinct_near
    obtain ⟨⟨i,j,k⟩,hi,hj,hk,ij,ik,jk⟩ := a
    exact (inner_sub_right _ _ _).trans_ne (sub_ne_zero.mpr (height i hi j hj k hk ij ik jk))
  filter_upwards [near] with u good i hi j hj k hk ij ik jk
  simpa only [distinct, inner_sub_right, ne_eq, sub_eq_zero] using good ⟨(i,j,k),hi,hj,hk,ij,ik,jk⟩

end
end Max.Hypotheses.PolyMax.SphereGeneric
