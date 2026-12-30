import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Points and sites of a plane

Sites of a plane that also lie on a crossing plane are on one line. A
point off a plane through sites that are not on one line is not
coplanar with them.
Sites whose squared norms are one affine function of position are on
one sphere. Unless the sites are on one line or one sphere, a point on
one side of the plane is fixed by its squared distances to them up to
scale.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {ι : Type*} {p : ι → Space} {v : Space} {b : ℝ}

/-- Sites of a plane that also lie on a level of a direction not normal to it
are on one line. -/
theorem collinear_of_level {d : Space} {e : ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (skew : d ≠ ⟪v, d⟫ • v) (cut : ∀ i, ⟪d, p i⟫ = e) : Collinear ℝ (Set.range p) := by
  have ind : LinearIndependent ℝ ![v, d] :=
    (LinearIndependent.pair_iff' (by simp [← norm_ne_zero_iff,hv])).mpr fun a ha => skew <| by
      rw [← ha,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  let W := Submodule.span ℝ (Set.range ![v, d])
  have le : vectorSpan ℝ (Set.range p) ≤ Wᗮ := by
    rw [vectorSpan_def]
    refine (Submodule.isOrtho_span.mpr ?_).le
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ _ ⟨k,rfl⟩
    fin_cases k <;> simp [inner_sub_left,real_inner_comm _ (p _),level,cut]
  have eq := W.finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card ind,Fintype.card_fin,
    show Module.finrank ℝ Space = 3 by simp [Space]] at eq
  have mono := Submodule.finrank_mono le
  exact collinear_iff_finrank_le_one.mpr (by omega)

/-- A point off a plane through all the sites is not coplanar with the sites, unless the
sites are on one line. -/
theorem off_plane {x : Space} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (off : ⟪v, x⟫ ≠ b) :
    ¬Coplanar ℝ (insert x (Set.range p)) := by
  intro h
  obtain ⟨d,hd,e,he⟩ := Planar.normal h
  have cut (i : ι) : ⟪d, p i⟫ = e := he _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have par : d = ⟪v, d⟫ • v :=
    of_not_not fun skew => line (collinear_of_level hv level skew cut)
  obtain ⟨_,i,-⟩ : (Set.range p).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun e => line (e ▸ collinear_empty _ _)
  have vd : ⟪v, d⟫ ≠ 0 := fun z => by
    rw [z,zero_smul] at par
    rw [par,norm_zero] at hd
    exact zero_ne_one hd
  have dx : ⟪d, x⟫ = e := he _ (Set.mem_insert _ _)
  have ci := cut i
  rw [par,real_inner_smul_left] at dx ci
  rw [level] at ci
  exact off (mul_left_cancel₀ vd (dx.trans ci.symm))

/-- Sites whose squared norms are one affine function of position are on one
sphere. -/
theorem cospherical_of_norm {o : Space} {e : ℝ} (h : ∀ i, ‖p i‖ ^ 2 = 2 * ⟪o, p i⟫ + e) :
    Cospherical (Set.range p) := by
  refine ⟨o,√(e + ‖o‖ ^ 2),?_⟩
  rintro _ ⟨i,rfl⟩
  rw [← Real.sqrt_sq dist_nonneg,dist_eq_norm,norm_sub_sq_real,h,real_inner_comm o,
    add_sub_cancel_left]

/-- Two points on one side of the plane with proportional squared distances to
the sites are equal, unless the sites are on one line or one sphere. -/
theorem eq_of_ratio (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (sphere : ¬Cospherical (Set.range p)) {x x' : Space}
    (side : 0 < (⟪v, x⟫ - b) * (⟪v, x'⟫ - b)) {κ : ℝ}
    (h : ∀ i, dist x (p i) ^ 2 = κ * dist x' (p i) ^ 2) : x = x' := by
  have hd (i) : ‖x‖ ^ 2 - 2 * ⟪x, p i⟫ + ‖p i‖ ^ 2 =
      κ * (‖x'‖ ^ 2 - 2 * ⟪x', p i⟫ + ‖p i‖ ^ 2) := by
    rw [← norm_sub_sq_real,← norm_sub_sq_real,← dist_eq_norm,← dist_eq_norm]
    exact h i
  obtain ne | rfl := ne_or_eq κ 1
  · have hk : 1 - κ ≠ 0 := sub_ne_zero.mpr ne.symm
    refine (sphere (cospherical_of_norm (o := (1 - κ)⁻¹ • (x - κ • x'))
      (e := (1 - κ)⁻¹ * (κ * ‖x'‖ ^ 2 - ‖x‖ ^ 2)) fun i => ?_)).elim
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left]
    field_simp
    linear_combination hd i
  have cut (i) : ⟪x - x', p i⟫ = (‖x‖ ^ 2 - ‖x'‖ ^ 2) / 2 := by
    rw [inner_sub_left]
    linarith [hd i]
  have skew : x - x' = ⟪v, x - x'⟫ • v :=
    of_not_not fun skew => line (collinear_of_level hv level skew cut)
  obtain ⟨_,i,-⟩ : (Set.range p).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun e => line (e ▸ collinear_empty _ _)
  set t := ⟪v, x - x'⟫
  have hx : x = x' + t • v := by rw [← skew]; abel
  have hvx : ⟪v, x⟫ = ⟪v, x'⟫ + t := by
    rw [hx,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    ring
  have hn : ‖x‖ ^ 2 = ‖x'‖ ^ 2 + 2 * t * ⟪v, x'⟫ + t ^ 2 := by
    rw [hx,norm_add_sq_real,norm_smul,hv,real_inner_smul_right,real_inner_comm,
      Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have hc := cut i
  rw [skew,real_inner_smul_left,level,hn] at hc
  have key : t * (2 * (⟪v, x'⟫ - b) + t) = 0 := by linear_combination -2 * hc
  rcases mul_eq_zero.mp key with h0 | h0
  · rw [← sub_eq_zero,skew,h0,zero_smul]
  · rw [hvx] at side
    nlinarith [sq_nonneg (⟪v, x'⟫ - b)]

end Max.Hypotheses.PolyMax.Offplane
