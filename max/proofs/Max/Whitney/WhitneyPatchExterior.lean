import Max.Remeshing.TetrahedronGreen
import Max.Whitney.WhitneyTetrahedralMoments

/-! Rational certificates for exterior facets of a globally supported tetrahedral mesh. -/

namespace Max.WhitneyPatchExterior

open AffineTetrahedralOverlap TetrahedronMoments TetrahedronGreen WhitneyTetrahedralMoments

set_option autoImplicit false

variable {C : Type*}

/-- Every mesh vertex is on the closed inner side of this normalized facet. -/
def SupportsMesh (cells : C → Tet) (f : C × Fin 4) : Prop :=
  ∀ c i, 0 ≤ (facet (cells f.1) f.2).atQ ((cells c).vertex i)

instance [Fintype C] (cells : C → Tet) (f : C × Fin 4) :
    Decidable (SupportsMesh cells f) := by
  unfold SupportsMesh
  infer_instance

noncomputable section

private theorem omitted_coordinate (i : Fin 4) (q : FacePoint) :
    barycentric (referenceFacet i q) i = 0 := by
  fin_cases i <;> simp [barycentric, referenceFacet, Matrix.cons_val]; ring

private theorem plane_ray (l : Plane) (p v : Point) (r : ℝ) :
    l.atPoint (p + r • (p - v)) = l.atPoint p + r * (l.atPoint p - l.atPoint v) := by
  simp [Plane.atPoint, coord, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- An exact supporting facet lies outside the interior of the dilated mesh.
The statement is also valid for parameters outside the reference triangle. -/
theorem face_not_mem_interior (cells : C → Tet) (h : ℝ) (hh : 0 < h)
    (f : C × Fin 4) (sameSide : SupportsMesh cells f) (q : FacePoint) :
    h • physicalPoint (cells f.1) (referenceFacet f.2 q) ∉
      interior (⋃ c, (fun p : Point => h • p) '' carrier (cells c)) := by
  let cell := cells f.1
  let plane := facet cell f.2
  let p := physicalPoint cell (referenceFacet f.2 q)
  let v := cartesian (cell.vertex f.2)
  let domain : Set Point := ⋃ c, (fun p : Point => h • p) '' carrier (cells c)
  change h • p ∉ interior domain
  intro inside
  have onPlane : plane.atPoint p = 0 := by
    change weight cell f.2 (physicalPoint cell (referenceFacet f.2 q)) = 0
    rw [weight_physicalPoint, omitted_coordinate]
  have opposite : plane.atPoint v = 1 := by
    change weight cell f.2 (cartesian (cell.vertex f.2)) = 1
    rw [weight_eq_det_ratio, ← facet_atQ_eq_det_ratio, facet_normalized cell f.2 f.2]
    simp
  have supported {y : Point} (hy : y ∈ domain) : 0 ≤ plane.atPoint (h⁻¹ • y) := by
    rcases Set.mem_iUnion.mp hy with ⟨c, ⟨x, hx, rfl⟩⟩
    rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    exact plane.nonneg_on_carrier (cells c) (sameSide c) hx

  -- A short step away from the opposite vertex leaves the supporting halfspace.
  let ray : ℝ → Point := fun r => h • (p + r • (p - v))
  have rayContinuous : Continuous ray := by
    exact continuous_const.smul (continuous_const.add (continuous_id.smul continuous_const))
  have zeroInside : (0 : ℝ) ∈ ray ⁻¹' interior domain := by
    change ray 0 ∈ interior domain
    simpa [ray] using inside
  have nearZero := (isOpen_interior.preimage rayContinuous).mem_nhds zeroInside
  obtain ⟨lo, hi, interval, subset⟩ := mem_nhds_iff_exists_Ioo_subset.mp nearZero
  have step : hi / 2 ∈ Set.Ioo lo hi :=
    ⟨by linarith [interval.1, interval.2], by linarith [interval.2]⟩
  have nonnegative := supported (interior_subset (subset step : ray (hi / 2) ∈ interior domain))
  change 0 ≤ plane.atPoint (h⁻¹ • (h • (p + (hi / 2) • (p - v)))) at nonnegative
  rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul, plane_ray, onPlane, opposite] at nonnegative
  linarith [interval.2]

end

end Max.WhitneyPatchExterior
