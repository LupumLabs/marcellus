import Navier.FreeSurfaceResponse.Enrichment
import Navier.FreeSurfaceResponseCurl.Stretching.Kinematics
import Navier.FreeSurfaceResponseCurl.Stretching.Triad

/-! Opposite signed stretching at a depth where the full Cartesian curl agrees. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching.BlindPlane

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def hiddenPolynomial : Polynomial ℚ :=
  C (-2) * (poloidal 0).polynomial + C (-12) * (poloidal 1).polynomial +
    C (-32) * (poloidal 2).polynomial

/-- Only the cosine phase of (1,2) is active, with leading poloidal amplitudes
`(-2s,-12s,-32s)` for the signed scale `s`. -/
def poloidalModes (s : ℝ) : DepthPolynomials := ![0, 0, ![s • realPolynomial hiddenPolynomial, 0]]

/-- The leading transverse profile in the cosine phases of (1,0) and (0,2). -/
def transverseModes : DepthPolynomials :=
  let b := realPolynomial (transversePotential 0).polynomial.derivative
  ![![b, 0], ![b, 0], 0]

private theorem hiddenPolynomial_eq :
    hiddenPolynomial = C (-6) * X ^ 2 + C 20 * X ^ 3 - C 16 * X ^ 4 := by
  have third : (poloidal 2).polynomial = C (1 / 2) * X ^ 2 - X ^ 3 + C (1 / 2) * X ^ 4 := by
    change doublePrimitive (legendreCoefficients 2) = _
    rw [show legendreCoefficients 2 = ![(1 : ℚ), -6, 6, 0, 0, 0, 0, 0] from rfl]
    norm_num [doublePrimitive, Fin.sum_univ_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  rw [hiddenPolynomial, first_shapes.1, first_shapes.2.1, third]
  have half : C (1 / 2 : ℚ) * 32 = (16 : Polynomial ℚ) := by
    simp only [← map_ofNat C 32, ← C_mul]
    norm_num
    exact map_ofNat C 16
  simp only [map_ofNat, map_neg]
  linear_combination -(X ^ 2 + X ^ 4) * half

private theorem hiddenPolynomial_jets :
    (realPolynomial hiddenPolynomial).eval (1 / 2) = 0 ∧
    (realPolynomial hiddenPolynomial).derivative.eval (1 / 2) = 1 ∧
    (realPolynomial hiddenPolynomial).derivative.derivative.eval (1 / 2) = 0 := by
  norm_num [hiddenPolynomial_eq, realPolynomial, Polynomial.derivative_mul, Polynomial.derivative_pow]

private def phases (c s : ℝ) : PhaseVector := WithLp.toLp 2 ![c, s]

private theorem poloidal_jets (s : ℝ) (mode : Fin 3) :
    evaluateDepth (poloidalModes s) mode (1 / 2) = 0 ∧
    evaluateDepth (differentiateDepth (poloidalModes s)) mode (1 / 2) = (![0, 0, phases s 0] :
      Fin 3 → PhaseVector) mode ∧
    evaluateDepth (differentiateDepth (differentiateDepth (poloidalModes s))) mode (1 / 2) = 0 := by
  obtain ⟨value, slope, curvature⟩ := hiddenPolynomial_jets
  simp only [one_div] at value slope curvature
  repeat' constructor
  all_goals
    apply PiLp.ext
    intro phase
    fin_cases mode <;> fin_cases phase <;>
      simp_all [poloidalModes, evaluateDepth, differentiateDepth, phases, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]

private theorem transverse_jets (mode : Fin 3) :
    evaluateDepth transverseModes mode (1 / 2) =
      (![phases (1 / 2) 0, phases (1 / 2) 0, 0] : Fin 3 → PhaseVector) mode ∧
    evaluateDepth (differentiateDepth transverseModes) mode (1 / 2) =
      (![phases 1 0, phases 1 0, 0] : Fin 3 → PhaseVector) mode := by
  constructor
  all_goals
    apply PiLp.ext
    intro phase
    fin_cases mode <;> fin_cases phase <;>
      norm_num [transverseModes, first_shapes.2.2, evaluateDepth, differentiateDepth, phases,
        realPolynomial, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private def planeCurl : Fin 3 → Fin 3 → PhaseVector :=
  ![![phases (-1) 0, 0, phases 0 (-(1 / 2))], ![0, phases (-2) 0, phases 0 (-2)], 0]

private theorem curl_coefficients (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℝ) (mode axis : Fin 3) :
    depthCoefficient p (poloidalModes s) transverseModes (1 / 2) mode axis = planeCurl mode axis := by
  obtain ⟨value, _, curvature⟩ := poloidal_jets s mode
  obtain ⟨transverse, transverseSlope⟩ := transverse_jets mode
  simp only [depthCoefficient, value, curvature, transverse, transverseSlope]
  apply PiLp.ext
  intro phase
  fin_cases mode <;> fin_cases axis <;> fin_cases phase <;>
    norm_num [modalCoefficient, poloidalDifference, planeCurl, phases, phaseTurn_apply, perpendicular,
      wave, Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words, depth,
      fundamental, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private def thirdGradient (s : ℝ) : Fin 3 → Fin 3 → PhaseVector :=
  ![![phases (-(s / 5)) 0, phases (-(2 * s / 5)) 0, 0],
    ![phases (-(2 * s / 5)) 0, phases (-(4 * s / 5)) 0, 0], ![0, 0, phases s 0]]

set_option maxHeartbeats 1000000 in
private theorem third_gradient (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℝ) (i j : Fin 3) :
    depthGradient p (poloidalModes s) transverseModes (1 / 2) 2 i j = thirdGradient s i j := by
  obtain ⟨value, slope, curvature⟩ := poloidal_jets s 2
  obtain ⟨transverse, transverseSlope⟩ := transverse_jets 2
  simp only [depthGradient, value, slope, curvature, transverse, transverseSlope,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have axes : ∀ i : Fin 3, i = Fin.last 2 ∨ i = (0 : Fin 2).castSucc ∨ i = (1 : Fin 2).castSucc := by decide
  rcases axes i with rfl | rfl | rfl <;> rcases axes j with rfl | rfl | rfl <;>
    simp only [modalGradient, modalVelocity, Fin.lastCases_last, Fin.lastCases_castSucc]
  all_goals
    apply PiLp.ext
    intro phase
    fin_cases phase <;>
      norm_num [thirdGradient, phases, horizontalCoefficient, phaseTurn_apply, wave, perpendicular,
      Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words, depth, fundamental,
      show (Fin.last 2 : Fin 3) = 2 from rfl, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

private theorem coordinate_midpoint (p : Parameters) (depth : p.physical.1.depth = 1) :
    depthCoordinate p (-(1 / 2)) = 1 / 2 := by
  norm_num [depthCoordinate, depth]

private theorem curl_at_plane (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℝ) (x : Horizontal) (axis : Fin 3) :
    cartesianCurl (physicalVelocity p (poloidalModes s) transverseModes) (-(1 / 2)) x axis =
      physicalHeight p (fun mode => planeCurl mode axis) x := by
  simp only [cartesianCurl_eq, coordinate_midpoint p depth, curl_coefficients p depth fundamental]

private theorem mean_vorticity_square (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℝ) :
    normalizedMean p (fun x => ∑ i,
      cartesianCurl (physicalVelocity p (poloidalModes s) transverseModes) (-(1 / 2)) x i ^ 2) =
      37 / 4 := by
  simp only [curl_at_plane p depth fundamental]
  rw [normalizedMean_sum _ _ (fun i => (physicalHeight_continuous p (fun m => planeCurl m i)).pow 2)]
  simp only [physicalHeight_mean_square, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  norm_num [planeCurl, phases, Real.norm_eq_abs, sq_abs, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

private theorem plane_fold (g : Fin 3 → PhaseVector) (i j : Fin 3) :
    triadFold (fun m phase => planeCurl m i phase) (fun m phase => g m phase)
      (fun m phase => planeCurl m j phase) =
    triadPhaseProduct (planeCurl 0 i) (planeCurl 1 j) (g 2) +
      triadPhaseProduct (planeCurl 0 j) (planeCurl 1 i) (g 2) := by
  simp [triadFold, triadPhaseProduct, planeCurl, Matrix.cons_val_two, Matrix.tail_cons]

private theorem mean_stretching (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℝ) :
    normalizedMean p (stretchingDensity (physicalVelocity p (poloidalModes s) transverseModes)
      (-(1 / 2))) = -(9 * Real.sqrt 2 / 5) * s := by
  change normalizedMean p (fun x => stretchingDensity
    (physicalVelocity p (poloidalModes s) transverseModes) (-(1 / 2)) x) = _
  simp only [stretchingDensity, curl_at_plane p depth fundamental, cartesianGradient_eq,
    coordinate_midpoint p depth]
  rw [normalizedMean_modal_stretching]
  simp only [plane_fold, third_gradient p depth fundamental, Fin.sum_univ_three]
  norm_num [triadPhaseProduct, planeCurl, thirdGradient, phases, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Two admissible instantaneous profiles have the same entire curl field on
the midpoint plane, with mean squared magnitude `37/4` in inverse seconds
squared and opposite area-mean stretching in inverse seconds cubed. -/
theorem equal_curl_opposite_stretching (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    let u := fun s => physicalVelocity p (poloidalModes s) transverseModes
    let z : ℝ := -(1 / 2)
    (∀ x i, cartesianCurl (u 1) z x i = cartesianCurl (u (-1)) z x i) ∧
      (∀ s, normalizedMean p (fun x => ∑ i, cartesianCurl (u s) z x i ^ 2) = 37 / 4) ∧
      normalizedMean p (stretchingDensity (u 1) z) = -(9 * Real.sqrt 2 / 5) ∧
      normalizedMean p (stretchingDensity (u (-1)) z) = 9 * Real.sqrt 2 / 5 := by
  dsimp only
  refine ⟨fun x i => ?_, mean_vorticity_square p depth fundamental, ?_, ?_⟩
  · simp only [curl_at_plane p depth fundamental]
  · simp only [mean_stretching p depth fundamental, mul_one]
  · simp only [mean_stretching p depth fundamental, mul_neg_one, neg_neg]

end
end Navier.FreeSurfaceResponseCurl.Stretching.BlindPlane
