import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Exceptional arrangements for freely moving sites on a sphere

A common annihilator of the site variations places each site in the
plane spanned by it and the observation point, unless those two vectors
are parallel. In the parallel case all sites except possibly the two
poles lie at the same latitude.
-/

namespace Max.Hypotheses.PolyMax.SphereGeneric

open Finset NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {N : ℕ} {s : Finset (Fin N)} {p : Fin N → Space} {x h : Space}

/-- Every active site sees all other active sites at distinct heights. -/
def DistinctHeights (s : Finset (Fin N)) (p : Fin N → Space) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → ⟪p i,p j⟫ ≠ ⟪p i,p k⟫

def rate (x h u : Space) : ℝ := 3 * ⟪h,x-u⟫ / dist x u ^ 2

/-- The tangential derivative of the field pairing with h vanishes
at every active site. -/
def Stationary (s : Finset (Fin N)) (p : Fin N → Space) (x h : Space) : Prop :=
  ∀ i ∈ s, h - rate x h (p i) • x ∈ ℝ ∙ p i

private theorem reverse_span {a u : Space} (ha : a ≠ 0) (mem : a ∈ ℝ ∙ u)
    {U : Submodule ℝ Space} (hU : a ∈ U) : u ∈ U := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
  exact (U.smul_mem_iff (left_ne_zero_of_smul ha)).mp hU

private theorem parallel (span : ¬Coplanar ℝ (p '' (s : Set (Fin N))))
    (stat : Stationary s p x h) : ∃ i ∈ s, h = rate x h (p i) • x := by
  classical
  by_contra! ne
  let U := Submodule.span ℝ ({x,h} : Set Space)
  have all : ∀ u ∈ p '' (s : Set (Fin N)), u ∈ U := by
    rintro _ ⟨i,hi,rfl⟩
    exact reverse_span (sub_ne_zero.mpr (ne i hi)) (stat i hi)
      (U.sub_mem (Submodule.subset_span (by simp)) (U.smul_mem _ (Submodule.subset_span (by simp))))
  apply span
  rcases Set.eq_empty_or_nonempty (p '' (s : Set (Fin N))) with e | ⟨u,hu⟩
  · rw [e]
    exact coplanar_empty _ _
  have le : vectorSpan ℝ (p '' (s : Set (Fin N))) ≤ U := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hu, Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    exact U.sub_mem (all v hv) (all u hu)
  apply coplanar_iff_finrank_le_two.mpr
  refine (Submodule.finrank_mono le).trans ((finrank_span_le_card _).trans ?_)
  simpa using card_insert_le x ({h} : Finset Space)

private theorem latitude {u : Space} (off : x ≠ u) (unit : ‖u‖ = 1)
    (ne : h ≠ 0) (eq : h = rate x h u • x) :
    ⟪x,u⟫ = 2 * ‖x‖ ^ 2 - 1 := by
  have nz := left_ne_zero_of_smul (eq ▸ ne : rate x h u • x ≠ 0)
  have e : rate x h u * dist x u ^ 2 = 3 * ⟪h,x-u⟫ :=
    div_mul_cancel₀ _ (pow_ne_zero _ (dist_ne_zero.mpr off))
  nth_rw 2 [eq] at e
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    dist_eq_norm, norm_sub_sq_real, unit] at e
  apply mul_left_cancel₀ nz
  linarith

private theorem poles {t : Finset (Fin N)} (inj : Function.Injective p)
    (unit : ∀ i ∈ t, ‖p i‖ = 1) {i : Fin N} (hi : i ∈ t)
    (axis : ∀ j ∈ t, p j ∈ ℝ ∙ x) : t.card ≤ 2 := by
  classical
  have ui := unit i hi
  have mem := reverse_span (norm_ne_zero_iff.mp (by simp [ui])) (axis i hi)
    (Submodule.mem_span_singleton_self (p i) (R := ℝ))
  have sub : t.image p ⊆ {p i, -p i} := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (axis j hj)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp mem
    have e : (a*b) • p i = p j := by rw [mul_smul, hb, ha]
    have eq := unit j hj
    rw [← e, norm_smul, ui, mul_one, Real.norm_eq_abs] at eq
    rw [← e]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp eq with he | he <;> simp [he]
  rw [← card_image_of_injective t inj]
  exact (card_le_card sub).trans (by simpa using card_insert_le (p i) ({-p i} : Finset Space))

/-- For noncoplanar sites, a nonzero common annihilator requires at
least one active pole. All but at most two sites lie at one height
relative to that pole. -/
theorem Stationary.obstruction (stat : Stationary s p x h) (ne : h ≠ 0)
    (inj : Function.Injective p) (unit : ∀ i ∈ s, ‖p i‖ = 1) (off : ∀ i, x ≠ p i)
    (span : ¬Coplanar ℝ (p '' (s : Set (Fin N)))) :
    ∃ i ∈ s, ∃ t ⊆ s, i ∉ t ∧ s.card ≤ t.card + 2 ∧ ∃ b : ℝ, ∀ j ∈ t, ⟪p i,p j⟫ = b := by
  classical
  obtain ⟨l,_,hl⟩ := parallel span stat
  have nx := right_ne_zero_of_smul (hl ▸ ne : rate x h (p l) • x ≠ 0)
  let t := s.filter fun j => h = rate x h (p j) • x
  have sub : t ⊆ s := filter_subset _ _
  have level (j) (hj : j ∈ t) : ⟪x,p j⟫ = 2 * ‖x‖ ^ 2 - 1 :=
    latitude (off j) (unit j (sub hj)) ne (mem_filter.mp hj).2
  have axis (j) (hj : j ∈ s \ t) : p j ∈ ℝ ∙ x := by
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hj
    have nz : h ≠ rate x h (p j) • x := fun e => ht (mem_filter.mpr ⟨hs,e⟩)
    refine reverse_span (sub_ne_zero.mpr nz) (stat j hs) ?_
    exact Submodule.sub_mem _ (Submodule.mem_span_singleton.mpr ⟨_,hl.symm⟩)
      (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  have ex : (s \ t).Nonempty := by
    by_contra empty
    apply span
    apply Planar.coplanar_of_level (norm_normalize nx)
      (b := ‖x‖⁻¹ * (2 * ‖x‖ ^ 2 - 1))
    rintro _ ⟨j,hj,rfl⟩
    have ht : j ∈ t := by_contra fun e => empty ⟨j,mem_sdiff.mpr ⟨hj,e⟩⟩
    rw [NormedSpace.normalize, real_inner_smul_left, level _ ht]
  obtain ⟨i,hi⟩ := ex
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (axis i hi)
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hi
  have bound := poles inj (fun j hj => unit j (mem_sdiff.mp hj).1) hi axis
  have count := card_sdiff_add_card_eq_card sub
  refine ⟨i,hs,t,sub,ht,by omega,c * (2 * ‖x‖ ^ 2 - 1),fun j hj => ?_⟩
  rw [← hc, real_inner_smul_left, level j hj]

/-- A noncoplanar quartet with no equal heights rules out the obstruction. -/
theorem Stationary.eq_zero_four (stat : Stationary s p x h)
    (inj : Function.Injective p) (unit : ∀ i ∈ s, ‖p i‖ = 1) (off : ∀ i, x ≠ p i)
    (size : 4 ≤ s.card) (span : ¬Coplanar ℝ (p '' (s : Set (Fin N))))
    (height : DistinctHeights s p) : h = 0 := by
  by_contra ne
  obtain ⟨i,hi,t,sub,ht,bound,_,level⟩ := stat.obstruction ne inj unit off span
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < t.card by omega)
  exact height i hi j (sub hj) k (sub hk) (fun e => ht (e ▸ hj)) (fun e => ht (e ▸ hk))
    jk ((level _ hj).trans (level _ hk).symm)

/-- With six sites it suffices to exclude coplanar quadruples. -/
theorem Stationary.eq_zero_six (stat : Stationary s p x h)
    (inj : Function.Injective p) (unit : ∀ i ∈ s, ‖p i‖ = 1) (off : ∀ i, x ≠ p i)
    (size : 6 ≤ s.card)
    (general : ∀ t ⊆ s, 4 ≤ t.card → ¬Coplanar ℝ (p '' (t : Set (Fin N)))) : h = 0 := by
  by_contra ne
  obtain ⟨i,hi,t,sub,_,bound,b,level⟩ :=
    stat.obstruction ne inj unit off (general s (Subset.refl _) (by omega))
  apply general t sub (by omega)
  apply Planar.coplanar_of_level (unit i hi) (b := b)
  rintro _ ⟨j,hj,rfl⟩
  exact level j hj

end
end Max.Hypotheses.PolyMax.SphereGeneric
