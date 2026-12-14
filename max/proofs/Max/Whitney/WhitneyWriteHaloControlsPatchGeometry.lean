import Max.Whitney.WhitneyWriteHaloControls

/-! Geometry and the exterior interface of the proper positive control. -/

namespace Max.WhitneyWriteHaloControls

open Matrix Set
open RemeshingWhitneyNoDwellGeometry (Point PointQ point facePoint coarseFace firstChild secondChild)
open WhitneyWriteHaloControlsGeometry

set_option autoImplicit false

private theorem split_chart_vertices :
    facePoints coarse 0 = facePoint coarseFace ∧
      facePoints fine 0 = facePoint firstChild ∧
      facePoints fine 1 = facePoint secondChild := by decide +kernel

/-- The two refined carriers tile the old source and share the median. -/
theorem source_bisection :
    carrier (facePoints fine 0) ∪ carrier (facePoints fine 1) = carrier (facePoints coarse 0) ∧
    carrier (facePoints fine 0) ∩ carrier (facePoints fine 1) =
      {p | p.1 = p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 / 2} := by
  rw [split_chart_vertices.1, split_chart_vertices.2.1, split_chart_vertices.2.2]
  exact ⟨RemeshingWhitneyNoDwellGeometry.bisected_carrier,
    RemeshingWhitneyNoDwellGeometry.bisected_intersection⟩

theorem split_base_is_boundary : ∀ i, coarseCurl i 4 ≠ 0 ↔ i = 0 := by decide +kernel

private noncomputable def cartesianChart (i : Fin 5) (p : Point) : Point :=
  ![p, (-p.2, p.1), (-p.1, -p.2), (p.2, -p.1), (-1 + p.2, -p.1 - p.2)] i

private noncomputable def chartCoordinates (i : Fin 5) (p : Point) : Point :=
  ![p, (p.2, -p.1), (-p.1, -p.2), (-p.2, p.1), (-1 - p.1 - p.2, 1 + p.1)] i

private def coarseCorners : Fin 5 → Fin 3 → PointQ :=
  ![![(0, 0), (1, 0), (0, 1)], ![(0, 0), (0, 1), (-1, 0)], ![(0, 0), (-1, 0), (0, -1)],
    ![(0, 0), (0, -1), (1, 0)], ![(-1, 0), (-1, -1), (0, -1)]]

private theorem coarse_chart_vertices : facePoints coarse = coarseCorners := by decide +kernel

private theorem cartesian_chart (i : Fin 5) (p : Point) :
    chart (facePoints coarse i) p = cartesianChart i p := by
  rw [chart_apply, coarse_chart_vertices]
  fin_cases i <;> ext <;>
    norm_num [coarseCorners, cartesianChart, point, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  all_goals ring

private theorem chart_coordinates_left (i : Fin 5) (p : Point) :
    chartCoordinates i (cartesianChart i p) = p := by
  fin_cases i <;> ext <;>
    norm_num [cartesianChart, chartCoordinates, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

private theorem chart_coordinates_right (i : Fin 5) (p : Point) :
    cartesianChart i (chartCoordinates i p) = p := by
  fin_cases i <;> ext <;>
    norm_num [cartesianChart, chartCoordinates, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

private theorem mem_coarse_carrier (i : Fin 5) (p : Point) :
    p ∈ carrier (facePoints coarse i) ↔ chartCoordinates i p ∈ TetrahedronMoments.triangle 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [cartesian_chart, chart_coordinates_left]
  · intro h
    exact ⟨chartCoordinates i p, h, by rw [cartesian_chart, chart_coordinates_right]⟩

/-- The attached triangle meets the fan across the full geometric edge between vertices 3 and 4. -/
theorem attached_seam :
    carrier (facePoints coarse 2) ∩ carrier (facePoints coarse 4) =
      {p : Point | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.1 + p.2 = -1} := by
  ext p
  rw [Set.mem_inter_iff, mem_coarse_carrier, mem_coarse_carrier, Set.mem_setOf_eq]
  change ((0 ≤ -p.1 ∧ 0 ≤ -p.2 ∧ -p.1 + -p.2 ≤ 1) ∧
    (0 ≤ -1 - p.1 - p.2 ∧ 0 ≤ 1 + p.1 ∧ (-1 - p.1 - p.2) + (1 + p.1) ≤ 1)) ↔ _
  constructor
  · rintro ⟨⟨hx, hy, hs⟩, ⟨ht, _, _⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hs⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- Equality of both geometric domain carriers after the boundary bisection. -/
theorem same_domain :
    (⋃ i, carrier (facePoints fine i)) = (⋃ i, carrier (facePoints coarse i)) := by
  ext p
  simp only [Set.mem_iUnion]
  have old (i : Fin 6) (h : 2 ≤ i) :
      carrier (facePoints fine i) = carrier (facePoints coarse (parent i)) := by
    rw [facePoints, facePoints, midpoint_and_areas.2.2.2 i h]
    rfl
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : 2 ≤ i
    · exact ⟨parent i, old i h ▸ hi⟩
    · have h' : i = 0 ∨ i = 1 := by
        fin_cases i <;> simp_all
      refine ⟨0, ?_⟩
      rw [← source_bisection.1, Set.mem_union]
      rcases h' with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
  · rintro ⟨i, hi⟩
    by_cases h : i = 0
    · subst i
      rw [← source_bisection.1, Set.mem_union] at hi
      exact hi.elim (fun hp => ⟨0, hp⟩) (fun hp => ⟨1, hp⟩)
    · have existsUnchanged : ∀ k : Fin 5, k ≠ 0 → ∃ j, 2 ≤ j ∧ parent j = k := by decide +kernel
      obtain ⟨j, hj, heq⟩ := existsUnchanged i h
      exact ⟨j, (old j hj).symm ▸ (heq.symm ▸ hi : p ∈ carrier (facePoints coarse (parent j)))⟩

theorem exterior_gradient_zero (p : Point) :
    (∑ j : Fin 10, (gradientCoefficients j 0 : ℝ) •
      whitney vertex (coarse.face 4) (coarse.edge j) p) = 0 := by
  have exterior (j : Fin 10) : gradientCoefficients j 0 = 0 ∨
      ∀ k, edgeSign (coarse.edge j) (coarse.face 4 (localBoundary k).1)
        (coarse.face 4 (localBoundary k).2) = 0 := by
    revert j
    decide +kernel
  apply Finset.sum_eq_zero
  intro j _
  rcases exterior j with hj | hj
  · simp [hj]
  · simp [whitney, hj]

/-- The fan-side moment of the projected gradient at the attached seam also vanishes. -/
theorem seam_moment_zero :
    (∑ j : Fin 10, cellMass vertex (coarse.face 2) (materials 2) (coarse.edge 7) (coarse.edge j) *
      gradientCoefficients j 0) = 0 := by decide +kernel

end Max.WhitneyWriteHaloControls

/-- info: 'Max.WhitneyWriteHaloControls.same_domain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControls.same_domain
