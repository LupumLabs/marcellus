import Max.Remeshing.TetrahedronGreen
import Max.Whitney.WhitneyTetrahedralMoments

/-! Rational certificates for exterior facets of a tetrahedral mesh that need not be convex.
Each cell is cut off from the closed facet by a plane that decreases along the outward facet
normal, so a short step outward leaves every cell. -/

namespace Max.WhitneyPatchLocalExterior

open AffineTetrahedralOverlap TetrahedronMoments TetrahedronGreen WhitneyTetrahedralMoments

set_option autoImplicit false

variable {C : Type*}

/-- The plane keeps cell `c` on its closed inner side, is nonpositive at the corners of the
facet `f`, and decreases along the outward normal of `f`. -/
def Separates (cells : C → Tet) (f : C × Fin 4) (c : C) (l : Plane) : Prop :=
  (∀ i, 0 ≤ l.atQ ((cells c).vertex i)) ∧
    (∀ j : Fin 3, l.atQ ((cells f.1).vertex (f.2.succAbove j)) ≤ 0) ∧
    0 < ∑ k, l.normal k * (facet (cells f.1) f.2).normal k

instance [Fintype C] (cells : C → Tet) (f : C × Fin 4) (c : C) (l : Plane) :
    Decidable (Separates cells f c l) := by
  unfold Separates
  infer_instance

/-- Every cell is separated from the facet by the facet's own plane or by one of its own
facets. A supporting facet of a convex mesh uses its own plane for every cell. -/
def LocallySupports (cells : C → Tet) (f : C × Fin 4) : Prop :=
  ∀ c, Separates cells f c (facet (cells f.1) f.2) ∨ ∃ j, Separates cells f c (facet (cells c) j)

instance [Fintype C] (cells : C → Tet) (f : C × Fin 4) : Decidable (LocallySupports cells f) := by
  unfold LocallySupports
  infer_instance

noncomputable section

private theorem atQ_eq (l : Plane) (v : VecQ) : l.atQ v = l.offset + ∑ k, l.normal k * v k := rfl

private theorem interpolate (l : Plane) (t : Tet) (p : Point) :
    l.atPoint (physicalPoint t p) = ∑ j, barycentric p j * (l.atQ (t.vertex j) : ℝ) := by
  simp [Plane.atPoint, coord_physicalPoint, atQ_eq, Fin.sum_univ_three, Fin.sum_univ_four,
    barycentric, Matrix.cons_val]
  ring

private theorem plane_step (l : Plane) (p : Point) (n : VecQ) (r : ℝ) :
    l.atPoint (p + r • -cartesian n) = l.atPoint p - r * ((∑ k, l.normal k * n k : ℚ) : ℝ) := by
  simp [Plane.atPoint, coord, cartesian, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- On the closed facet, a plane nonpositive at its three corners is nonpositive. -/
private theorem facet_nonpos (l : Plane) (t : Tet) (i : Fin 4)
    (corners : ∀ j : Fin 3, l.atQ (t.vertex (i.succAbove j)) ≤ 0) {q : FacePoint}
    (hq : q ∈ faceReference) : l.atPoint (physicalPoint t (referenceFacet i q)) ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := hq
  rw [interpolate]
  have weights := facet_interpolation (V := ℝ) i q fun j => (l.atQ (t.vertex j) : ℝ)
  simp only [smul_eq_mul] at weights
  rw [weights]
  apply Finset.sum_nonpos
  intro k _
  have weight : 0 ≤ (![1 - q.1 - q.2, q.1, q.2] : Fin 3 → ℝ) k := by
    fin_cases k <;> simp [Matrix.cons_val] <;> linarith
  exact mul_nonpos_of_nonneg_of_nonpos weight (by exact_mod_cast corners k)

/-- A locally supported facet lies outside the interior of the dilated mesh. -/
theorem face_not_mem_interior (cells : C → Tet) (h : ℝ) (hh : 0 < h)
    (f : C × Fin 4) (supports : LocallySupports cells f) {q : FacePoint} (hq : q ∈ faceReference) :
    h • physicalPoint (cells f.1) (referenceFacet f.2 q) ∉
      interior (⋃ c, (fun p : Point => h • p) '' carrier (cells c)) := by
  let cell := cells f.1
  let p := physicalPoint cell (referenceFacet f.2 q)
  let n := (facet cell f.2).normal
  let domain : Set Point := ⋃ c, (fun p : Point => h • p) '' carrier (cells c)
  change h • p ∉ interior domain
  intro inside
  -- Any separating plane is negative a positive step outward from the facet point.
  have outside (r : ℝ) (hr : 0 < r) (c : C) (l : Plane) (sep : Separates cells f c l) :
      p + r • -cartesian n ∉ carrier (cells c) := by
    intro member
    have nonneg := l.nonneg_on_carrier (cells c) sep.1 member
    have face := facet_nonpos l cell f.2 sep.2.1 hq
    have slope : (0 : ℝ) < ((∑ k, l.normal k * n k : ℚ) : ℝ) := by exact_mod_cast sep.2.2
    rw [plane_step] at nonneg
    nlinarith
  let ray : ℝ → Point := fun r => h • (p + r • -cartesian n)
  have rayContinuous : Continuous ray :=
    continuous_const.smul (continuous_const.add (continuous_id.smul continuous_const))
  have zeroInside : (0 : ℝ) ∈ ray ⁻¹' interior domain := by
    change ray 0 ∈ interior domain
    simpa [ray] using inside
  have nearZero := (isOpen_interior.preimage rayContinuous).mem_nhds zeroInside
  obtain ⟨lo, hi, interval, subset⟩ := mem_nhds_iff_exists_Ioo_subset.mp nearZero
  have step : hi / 2 ∈ Set.Ioo lo hi :=
    ⟨by linarith [interval.1, interval.2], by linarith [interval.2]⟩
  have member : ray (hi / 2) ∈ domain := interior_subset (subset step)
  rcases Set.mem_iUnion.mp member with ⟨c, ⟨x, hx, eq⟩⟩
  have same : x = p + (hi / 2) • -cartesian n := smul_right_injective Point hh.ne' eq
  have positive : 0 < hi / 2 := by linarith [interval.2]
  rcases supports c with own | ⟨j, sep⟩
  · exact outside _ positive c _ own (same ▸ hx)
  · exact outside _ positive c _ sep (same ▸ hx)

end

end Max.WhitneyPatchLocalExterior

/-- info: 'Max.WhitneyPatchLocalExterior.face_not_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchLocalExterior.face_not_mem_interior
