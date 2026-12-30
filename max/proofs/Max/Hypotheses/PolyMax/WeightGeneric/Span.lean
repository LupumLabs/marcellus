import Max.Hypotheses.PolyMax.WeightGeneric.Span.Velocity
import Max.Hypotheses.PolyMax.Axial.Orbit

/-! # Generic signed strengths at arbitrary fixed sites in three dimensions

For noncollinear sites every equilibrium is generically regular, even
when the sites are coplanar. With at least two distinct collinear
positions only the off-axis equilibrium circles can be singular. Every
isolated equilibrium is generically regular for arbitrary fixed sites.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics AffineSubspace MeasureTheory

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {x : Space}

/-- If the sites coincide, isolation places the point on every line
through their common position, which is impossible off the sites. -/
private theorem axes (hx : x ∈ isolatedLocus p q) (y : Space) (same : ∀ i, p i = y) :
    x = y := by
  have h (j : Fin 3) := Axial.isolated_on_axis (u := EuclideanSpace.single j (1 : ℝ))
    (by simp) (o := y) (a := fun _ => 0) (by simpa [Axial.point] using same) hx
  ext k
  obtain ⟨j, hj⟩ := exists_ne k
  simpa [Axial.point, PiLp.single_apply, hj, Ne.symm hj] using
    congrArg (fun v : Space => v k) (h j)

/-- The affine span formulation also handles a single site and the
empty family. -/
theorem Axial.isolated_on_span (line : Collinear ℝ (Set.range p))
    (hx : x ∈ isolatedLocus p q) : x ∈ affineSpan ℝ (Set.range p) := by
  obtain ⟨o,u,hu,a,ha⟩ := Axial.parametrize line
  have sep : ∃ i j, a i ≠ a j := by
    by_contra! eq
    cases isEmpty_or_nonempty ι with
    | inl h =>
      obtain ⟨y, hy⟩ := exists_ne x
      exact hy (axes hx y isEmptyElim).symm
    | inr h =>
      obtain ⟨k⟩ := h
      exact hx.1.1 k (axes hx (p k) fun i => by rw [ha,ha,eq i k])
  obtain ⟨i,j,ne⟩ := sep
  let A := affineSpan ℝ (Set.range p)
  have mem (k) : p k ∈ A := mem_affineSpan ℝ (Set.mem_range_self k)
  have h : u ∈ A.direction := by
    apply (A.direction.smul_mem_iff (sub_ne_zero.mpr ne)).mp
    have v := vsub_mem_direction (mem i) (mem j)
    rwa [vsub_eq_sub,ha,ha,Axial.point,Axial.point,add_sub_add_left_eq_sub,← sub_smul] at v
  rw [← vsub_right_mem_direction_iff_mem (mem i) x, vsub_eq_sub,
    Axial.isolated_on_axis hu ha hx, ha, Axial.point, Axial.point,
    add_sub_add_left_eq_sub, ← sub_smul]
  exact A.direction.smul_mem _ h

/-- Exactly the off-span equilibria of a collinear family can be
singular for a generic choice of strengths. -/
theorem ae_regular_weights_iff (p : ι → Space) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x →
      (Nondegenerate p q x ↔ ¬ Collinear ℝ (Set.range p) ∨ x ∈ affineSpan ℝ (Set.range p)) := by
  by_cases line : Collinear ℝ (Set.range p)
  · filter_upwards [ae_regular_weights_on_span p] with q good x hx
    refine ⟨fun h => Or.inr (Axial.isolated_on_span line ⟨hx,?_⟩),
      fun h => (good x hx (h.resolve_left (not_not.mpr line))).2⟩
    filter_upwards [h.isolated] with y hy root using hy root.2
  · filter_upwards [ae_regular_weights_of_noncollinear line] with q good x hx
    exact iff_of_true (good x hx) (Or.inl line)

/-- For generic signed strengths every isolated spatial equilibrium is regular. -/
theorem ae_regular_isolated_weights (p : ι → Space) :
    ∀ᵐ q : ι → ℝ, ∀ x ∈ isolatedLocus p q, Nondegenerate p q x := by
  filter_upwards [ae_regular_weights_iff p] with q good x hx
  exact (good x hx.1).mpr (or_iff_not_imp_left.mpr fun h =>
    Axial.isolated_on_span (not_not.mp h) hx)

/-- For sites on a line with at least two distinct positions, almost
surely every off-axis equilibrium lies on a circle of equilibria.
Locally the circle is the whole critical locus and the spatial Jacobian
has one-dimensional kernel tangent to the circle. -/
theorem ae_circle_weights (line : Collinear ℝ (Set.range p))
    (distinct : ∃ i j, p i ≠ p j) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → x ∉ affineSpan ℝ (Set.range p) →
      (∃ o, NormalSphere p q x o) ∧
        Module.finrank ℝ (LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap) = 1 := by
  obtain ⟨i,j,ne⟩ := distinct
  letI : Nonempty ι := ⟨i⟩
  have dim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = 1 := by
    refine le_antisymm (collinear_iff_finrank_le_one.mp line) ?_
    rw [← finrank_span_singleton (K := ℝ) (sub_ne_zero.mpr ne)]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j))))
  filter_upwards [ae_normal_sphere_weights p] with q good x hx off
  obtain ⟨o, sphere⟩ := good x hx off
  refine ⟨⟨o, sphere⟩,?_⟩
  have eq := sphere.corank
  rw [dim, show Module.finrank ℝ Space = 3 by simp [Space]] at eq
  omega

end
end Max.Hypotheses.PolyMax
