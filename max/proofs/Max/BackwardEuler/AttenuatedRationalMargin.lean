import Max.BackwardEuler.AttenuatedQuadraticTangentCaps

/-! # Rounding a strictly invariant vertex cloud

The inradius absorbs both the motion of a transformed vertex and the motion of the
supporting cloud. All distances use the physical Euclidean norm on `ℂ`.
-/

namespace Max.AttenuatedRationalMargin

noncomputable section
set_option autoImplicit false

open Set
open scoped ComplexConjugate
open NeutralQuadraticEnvelope (generator)
open AttenuatedRotationReset (rowAdvance)
open AttenuatedQuadraticTangent (dot dot_self exists_support_of_mem_hull mem_hull_of_directional)

private def projection (u : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := dot z u
  map_add' z w := by simp only [dot, Complex.add_re, Complex.add_im]; ring
  map_smul' c z := by
    simp only [dot, Complex.smul_re, Complex.smul_im, RingHom.id_apply, smul_eq_mul]
    ring

private theorem projection_le_norm (u z : ℂ) : projection u z ≤ ‖z‖ * ‖u‖ := by
  calc
    projection u z = (z * conj u).re := by simp [projection, dot, Complex.mul_re]
    _ ≤ ‖z * conj u‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]

private def advanceLinear (ρ : ℝ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mul ℂ ℂ ((ρ : ℂ) * star (generator : ℂ))).restrictScalars ℝ

private theorem advance_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) :
    ‖advanceLinear ρ z‖ = ρ * ‖z‖ := by
  change ‖rowAdvance ρ z‖ = _
  simp [rowAdvance, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

private theorem advance_scale {r : ℝ} (hr : 0 < r) (ρ : ℝ) (z : ℂ) :
    (ρ / r) • advanceLinear r z = advanceLinear ρ z := by
  change (ρ / r) • rowAdvance r z = rowAdvance ρ z
  rw [Complex.real_smul, rowAdvance, rowAdvance, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']

/-- Pointwise perturbations keep the whole finite hull invariant at the smaller radius.
The support witness can be chosen anew in each direction. -/
theorem mapsTo_of_vertex_displacement {ι : Type*} [Finite ι] {x y : ι → ℂ}
    {r ρ r₀ e : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) (hr₀ : 0 ≤ r₀)
    (inside : Metric.closedBall (0 : ℂ) r₀ ⊆ convexHull ℝ (range x))
    (stable : MapsTo (rowAdvance r) (convexHull ℝ (range x)) (convexHull ℝ (range x)))
    (near : ∀ i, ‖y i - x i‖ ≤ e) (margin : (1 + ρ) * e ≤ (1 - ρ / r) * r₀) :
    MapsTo (rowAdvance ρ) (convexHull ℝ (range y)) (convexHull ℝ (range y)) := by
  have vertices (i : ι) : rowAdvance ρ (y i) ∈ convexHull ℝ (range y) := by
    apply mem_hull_of_directional
    intro u
    by_cases hu : u = 0
    · subst u
      exact ⟨i, by simp [dot]⟩
    have hn : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu).ne'
    let q := (r₀ / ‖u‖) • u
    have hq : q ∈ convexHull ℝ (range x) := by
      apply inside
      apply mem_closedBall_zero_iff.mpr
      change ‖(r₀ / ‖u‖) • u‖ ≤ r₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr₀ (norm_nonneg u)),
        div_mul_cancel₀ _ hn]
    have hqu : projection u q = r₀ * ‖u‖ := by
      change projection u ((r₀ / ‖u‖) • u) = _
      rw [map_smul, smul_eq_mul]
      change _ * dot u u = _
      rw [dot_self, pow_two, ← mul_assoc, div_mul_cancel₀ _ hn]
    have hbase : advanceLinear r (x i) ∈ convexHull ℝ (range x) :=
      stable (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have hρr' : ρ / r ≤ 1 := (div_le_one₀ hr).mpr hρr
    have hpoint := (convex_convexHull ℝ (range x)) hbase hq (div_nonneg hρ hr.le)
      (sub_nonneg.mpr hρr') (by ring)
    obtain ⟨j, hj⟩ := exists_support_of_mem_hull x hpoint u
    change projection u ((ρ / r) • advanceLinear r (x i) + (1 - ρ / r) • q) ≤
      projection u (x j) at hj
    rw [map_add, advance_scale hr, map_smul, smul_eq_mul, hqu] at hj
    have moveImage : projection u (advanceLinear ρ (y i)) -
        projection u (advanceLinear ρ (x i)) ≤ ρ * e * ‖u‖ := by
      rw [← map_sub, ← map_sub]
      refine (projection_le_norm _ _).trans ?_
      rw [advance_norm hρ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (near i) hρ) (norm_nonneg u)
    have moveSupport : projection u (x j) - projection u (y j) ≤ e * ‖u‖ := by
      rw [← map_sub]
      refine (projection_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
      rw [norm_sub_rev]
      exact near j
    refine ⟨j, ?_⟩
    change projection u (advanceLinear ρ (y i)) ≤ projection u (y j)
    nlinarith only [hj, moveImage, moveSupport,
      mul_le_mul_of_nonneg_right margin (norm_nonneg u)]
  change convexHull ℝ (range y) ⊆ (advanceLinear ρ) ⁻¹' convexHull ℝ (range y)
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage (advanceLinear ρ))
  rintro _ ⟨i, rfl⟩
  exact vertices i

end
end Max.AttenuatedRationalMargin

/-- info: 'Max.AttenuatedRationalMargin.mapsTo_of_vertex_displacement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalMargin.mapsTo_of_vertex_displacement
