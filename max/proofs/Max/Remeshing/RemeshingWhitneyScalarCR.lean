import Max.Whitney.WhitneyWriteHaloControlsGeometry

/-!
# Scalar Whitney admission in midpoint coordinates

Rotating an affine scalar gradient produces the cell residual used by the
Crouzeix–Raviart formulation. Its cyclic Whitney moments are the midpoint
values minus the cell mean.
-/

namespace Max.RemeshingWhitneyScalarCR

open Matrix
open RemeshingWhitneyNoDwellGeometry (PointQ dot)
open WhitneyWriteHaloControlsGeometry (area applyTensor barycentric constantMoment edgeSign gradient
  localBoundary Tensor triangleDet whitneyQ)

set_option autoImplicit false

def quarterTurn (x : PointQ) : PointQ := (-x.2, x.1)

def affineGradient (p : Fin 3 → PointQ) (value : Fin 3 → ℚ) : PointQ :=
  ∑ i, value i • gradient p i

def cellMean (value : Fin 3 → ℚ) : ℚ := (value 0 + value 1 + value 2) / 3

def midpointValue (value : Fin 3 → ℚ) (edge : Fin 3) : ℚ :=
  (value (localBoundary edge).1 + value (localBoundary edge).2) / 2

/-- The material-weighted residual is the rotated affine gradient. -/
theorem rotated_gradient_moment (p : Fin 3 → PointQ) (orient : 0 < triangleDet p)
    (value : Fin 3 → ℚ) (edge : Fin 3) :
    area p / 3 * dot (quarterTurn (affineGradient p value))
      (gradient p (localBoundary edge).2 - gradient p (localBoundary edge).1) =
      midpointValue value edge - cellMean value := by
  have nonzero : triangleDet p ≠ 0 := ne_of_gt orient
  fin_cases edge <;>
    simp [area, abs_of_pos orient, dot, quarterTurn, affineGradient, gradient, localBoundary,
      midpointValue, cellMean, Fin.sum_univ_three] <;>
    field_simp [nonzero] <;> unfold triangleDet WhitneyWriteHaloControlsGeometry.det <;>
    simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

def edgeVector (p : Fin 3 → PointQ) (edge : Fin 3) : PointQ :=
  p (localBoundary edge).2 - p (localBoundary edge).1

private def oppositeVertex : Fin 3 → Fin 3 := ![2, 0, 1]

/-- The local midpoint stiffness row is the cyclic electric tangential integral. -/
theorem midpoint_stiffness_residual (p : Fin 3 → PointQ) (orient : 0 < triangleDet p)
    (a : ℚ) (positive : 0 < a) (midpointGradient source : PointQ) (edge : Fin 3) :
    area p * dot (a⁻¹ • midpointGradient - quarterTurn source)
      ((-2 : ℚ) • gradient p (oppositeVertex edge)) =
    dot (source + a⁻¹ • quarterTurn midpointGradient) (edgeVector p edge) := by
  have nonzero : triangleDet p ≠ 0 := ne_of_gt orient
  fin_cases edge <;> simp [edgeVector, area, abs_of_pos orient, dot, quarterTurn,
    gradient, localBoundary, oppositeVertex] <;> field_simp [nonzero, ne_of_gt positive] <;> ring

private theorem barycentric_vertex (p : Fin 3 → PointQ) (orient : 0 < triangleDet p)
    (i j : Fin 3) :
    barycentric (p 0) (gradient p i) (p j) i = if i = j then 1 else 0 := by
  have nonzero : triangleDet p ≠ 0 := ne_of_gt orient
  fin_cases i <;> fin_cases j <;> simp [barycentric, gradient, dot] <;>
    field_simp [nonzero] <;> unfold triangleDet WhitneyWriteHaloControlsGeometry.det <;>
    simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem affine_mass_against_constant (p u : Fin 3 → PointQ) (y : PointQ) :
    WhitneyWriteHaloControlsGeometry.affineMass p u (fun _ => y) =
      area p / 3 * ∑ i, dot (u i) y := by
  have reference : |RemeshingWhitneyNoDwellGeometry.triangleDet
      RemeshingWhitneyNoDwellGeometry.coarseFace| = 1 := by decide +kernel
  simp [WhitneyWriteHaloControlsGeometry.affineMass, RemeshingWhitneyNoDwellGeometry.affineMass,
    RemeshingWhitneyNoDwellGeometry.referenceMoment, reference, area, Fin.sum_univ_three]
  ring

private theorem sum_whitney_vertex_moments (p : Fin 3 → PointQ) (orient : 0 < triangleDet p)
    (edge : Fin 3) (y : PointQ) :
    (∑ i, dot (whitneyQ p id (localBoundary edge) (p i)) y) =
      dot y (gradient p (localBoundary edge).2 - gradient p (localBoundary edge).1) := by
  fin_cases edge <;>
    simp [whitneyQ, localBoundary, edgeSign, barycentric_vertex p orient,
      dot, Fin.sum_univ_three] <;> ring

/-- Exact midpoint-minus-mean identity for the original scalar Whitney mass moment. -/
theorem constant_moment_eq_midpoint_sub_mean (p : Fin 3 → PointQ)
    (orient : 0 < triangleDet p) (a : ℚ) (positive : 0 < a) (value : Fin 3 → ℚ) (edge : Fin 3) :
    constantMoment p id (a • (1 : Tensor)) (localBoundary edge)
      (a⁻¹ • quarterTurn (affineGradient p value)) =
      midpointValue value edge - cellMean value := by
  have scalar (x : PointQ) : applyTensor (a • (1 : Tensor)) (a⁻¹ • x) = x := by
    apply Prod.ext <;>
      simp [applyTensor, smul_eq_mul, ← mul_assoc, ne_of_gt positive]
  simp only [constantMoment, scalar, affine_mass_against_constant, id_eq]
  rw [sum_whitney_vertex_moments p orient]
  exact rotated_gradient_moment p orient value edge

section Assembly

variable {Face Edge : Type*} [Fintype Face]

/-- A single stored midpoint value per shared edge already expresses midpoint continuity. -/
def assembledResidual (incidence : Matrix Face Edge ℚ)
    (midpoint : Edge → ℚ) (mean : Face → ℚ) : Edge → ℚ :=
  fun edge => ∑ face, incidence face edge * (midpoint edge - mean face)

/-- Interior incidence signs cancel. Boundary midpoint values are zero. -/
theorem assembled_mean_defect (incidence : Matrix Face Edge ℚ)
    (midpoint : Edge → ℚ) (mean : Face → ℚ)
    (boundary : ∀ edge, (∑ face, incidence face edge) * midpoint edge = 0) :
    assembledResidual incidence midpoint mean = -(incidenceᵀ *ᵥ mean) := by
  funext edge
  simp only [assembledResidual, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, boundary edge, zero_sub]

/-- Injective transposed circulation makes the mean test necessary and sufficient. -/
theorem assembled_zero_iff_mean_zero (incidence : Matrix Face Edge ℚ)
    (injective : Function.Injective incidenceᵀ.mulVec)
    (midpoint : Edge → ℚ) (mean : Face → ℚ)
    (boundary : ∀ edge, (∑ face, incidence face edge) * midpoint edge = 0) :
    assembledResidual incidence midpoint mean = 0 ↔ mean = 0 := by
  rw [assembled_mean_defect incidence midpoint mean boundary, neg_eq_zero]
  exact ⟨fun zero => injective (zero.trans (mulVec_zero _).symm), fun zero => zero ▸ mulVec_zero _⟩

end Assembly

section ScaleneControl

open WhitneyWriteHaloControlsGeometry (Mesh electricInjection electricMass facePoints)

private def scaleneVertices : Fin 4 → PointQ := ![(0, 0), (1, 0), (0, 2), (1 / 2, 1)]

private def scaleneCoarse : Mesh 4 3 1 :=
  ⟨scaleneVertices, ![(0, 1), (0, 2), (1, 2)], ![![0, 1, 2]], fun _ => 1⟩

private def scaleneFine : Mesh 4 5 2 :=
  ⟨scaleneVertices, ![(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)],
    ![![0, 1, 3], ![0, 3, 2]], fun _ => 1⟩

private def medianMean : PointQ :=
  ∑ cell : Fin 2, (area (facePoints scaleneFine cell) / area (facePoints scaleneCoarse 0)) •
    ((1 / 3 : ℚ) • ∑ i : Fin 3, whitneyQ scaleneVertices (scaleneFine.face cell) (0, 3)
      (facePoints scaleneFine cell i))

/-- On a scalene source, the true inward median load includes a moment beyond its mean. -/
theorem scalene_median_mean_defect :
    medianMean = (2 / 3, 1 / 3) ∧
    (((electricInjection scaleneCoarse scaleneFine (fun _ => 0))ᵀ * electricMass scaleneFine) *ᵥ
      ![0, 0, 1, 0, 0]) 2 = -3 / 16 ∧
    constantMoment scaleneVertices (scaleneCoarse.face 0) 1 (1, 2) medianMean = -1 / 6 := by
  decide +kernel

end ScaleneControl

end Max.RemeshingWhitneyScalarCR

/-- info: 'Max.RemeshingWhitneyScalarCR.midpoint_stiffness_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarCR.midpoint_stiffness_residual

/-- info: 'Max.RemeshingWhitneyScalarCR.constant_moment_eq_midpoint_sub_mean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarCR.constant_moment_eq_midpoint_sub_mean

/-- info: 'Max.RemeshingWhitneyScalarCR.assembled_zero_iff_mean_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarCR.assembled_zero_iff_mean_zero

/-- info: 'Max.RemeshingWhitneyScalarCR.scalene_median_mean_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarCR.scalene_median_mean_defect
