import Navier.FreeSurfaceResponse.Enrichment
import Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial
import Navier.FreeSurfaceResponseCurl.Transport.Flux

/-! A two-parameter snapshot family in the response basis. Only the third
wave has vertical velocity. These fields are specified directly. -/

namespace Navier.FreeSurfaceResponseCurl.Transport.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics Stretching
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeFamily FreeSurfaceModeTraction
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The first two poloidal amplitudes on the third wave's cosine phase. -/
def profile (a b : ℝ) : Polynomial ℝ :=
  a • realPolynomial (poloidal 0).polynomial + b • realPolynomial (poloidal 1).polynomial

theorem profile_eq (a b : ℝ) : profile a b = C (a - b) * X ^ 2 + C b * X ^ 3 := by
  simp [profile, first_shapes.1, first_shapes.2.1, realPolynomial, smul_eq_C_mul]
  ring

def poloidalModes (a b : ℝ) : DepthPolynomials := ![0, 0, ![profile a b, 0] ]

/-- The first transverse shape in the cosine phase of each of the first two waves. -/
def transverseModes : DepthPolynomials :=
  let linear := realPolynomial (transversePotential 0).polynomial.derivative
  ![![linear, 0], ![linear, 0], 0]

def velocity (p : Parameters) (a b : ℝ) := physicalVelocity p (poloidalModes a b) transverseModes

theorem poloidal_bed (a b : ℝ) (mode : Fin 3) (phase : Fin 2) :
    (poloidalModes a b mode phase).eval 0 = 0 := by
  fin_cases mode <;> fin_cases phase <;>
    simp [poloidalModes, profile_eq, Matrix.cons_val_two, Matrix.tail_cons]

private def phases (c s : ℝ) : PhaseVector := WithLp.toLp 2 ![c, s]

private def poloidalValues (w : ℝ) : Fin 3 → PhaseVector := ![0, 0, phases w 0]

private def transverseValues (v : ℝ) : Fin 3 → PhaseVector := ![phases v 0, phases v 0, 0]

private theorem modal_jets (a b r : ℝ) (mode : Fin 3) :
    evaluateDepth (poloidalModes a b) mode r = poloidalValues ((profile a b).eval r) mode ∧
    evaluateDepth (differentiateDepth (poloidalModes a b)) mode r =
      poloidalValues ((profile a b).derivative.eval r) mode ∧
    evaluateDepth (differentiateDepth (differentiateDepth (poloidalModes a b))) mode r =
      poloidalValues ((profile a b).derivative.derivative.eval r) mode ∧
    evaluateDepth transverseModes mode r = transverseValues r mode ∧
    evaluateDepth (differentiateDepth transverseModes) mode r = transverseValues 1 mode := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply PiLp.ext <;> intro phase <;>
    fin_cases mode <;> fin_cases phase <;>
    simp [poloidalModes, transverseModes, poloidalValues, transverseValues, phases, first_shapes.2.2,
      realPolynomial, evaluateDepth, differentiateDepth, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private def gradientPhases (r w dw ddw : ℝ) : Fin 3 → Fin 3 → Fin 3 → PhaseVector :=
  ![![0, ![phases 0 (-r), 0, phases 1 0], 0],
    ![![0, phases 0 (4 * r), phases (-2) 0], 0, 0],
    ![![phases (-dw / 5) 0, phases (-2 * dw / 5) 0, phases 0 (-ddw / 5)],
      ![phases (-2 * dw / 5) 0, phases (-4 * dw / 5) 0, phases 0 (-2 * ddw / 5)],
      ![phases 0 (-w), phases 0 (-2 * w), phases dw 0] ] ]

private def curlPhases (r w ddw : ℝ) : Fin 3 → Fin 3 → PhaseVector :=
  ![![phases (-1) 0, 0, phases 0 (-r)],
    ![0, phases (-2) 0, phases 0 (-4 * r)],
    ![phases 0 (2 * (ddw / 5 - w)), phases 0 (w - ddw / 5), 0] ]

private abbrev valueAt (a b r : ℝ) := (profile a b).eval r

private abbrev slopeAt (a b r : ℝ) := (profile a b).derivative.eval r

private abbrev curvatureAt (a b r : ℝ) := (profile a b).derivative.derivative.eval r

set_option maxHeartbeats 1500000 in
private theorem gradient_coefficients (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (a b r : ℝ) (mode i j : Fin 3) :
    depthGradient p (poloidalModes a b) transverseModes r mode i j =
      gradientPhases r (valueAt a b r) (slopeAt a b r) (curvatureAt a b r) mode i j := by
  obtain ⟨value, slope, curvature, transverse, transverseSlope⟩ := modal_jets a b r mode
  simp only [depthGradient, value, slope, curvature, transverse, transverseSlope]
  have axisCases : ∀ axis : Fin 3, axis = Fin.last 2 ∨ axis = (0 : Fin 2).castSucc ∨
      axis = (1 : Fin 2).castSucc := by decide
  rcases axisCases i with rfl | rfl | rfl <;> rcases axisCases j with rfl | rfl | rfl <;>
    simp only [modalGradient, Stretching.modalVelocity, Fin.lastCases_last, Fin.lastCases_castSucc]
  all_goals
    apply PiLp.ext
    intro ph
    fin_cases mode <;> fin_cases ph <;>
      norm_num [gradientPhases, poloidalValues, transverseValues, phases, horizontalCoefficient, perpendicular,
        phaseTurn_apply, wave, Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words,
        depth, fundamental, show (Fin.last 2 : Fin 3) = 2 from rfl,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxHeartbeats 1100000 in
private theorem curl_coefficients (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (a b r : ℝ) (mode axis : Fin 3) :
    depthCoefficient p (poloidalModes a b) transverseModes r mode axis =
      curlPhases r (valueAt a b r) (curvatureAt a b r) mode axis := by
  obtain ⟨value, _, curvature, transverse, transverseSlope⟩ := modal_jets a b r mode
  simp only [depthCoefficient, value, curvature, transverse, transverseSlope]
  apply PiLp.ext
  intro ph
  fin_cases mode <;> fin_cases axis <;> fin_cases ph <;>
    norm_num [modalCoefficient, poloidalDifference, perpendicular, phaseTurn_apply, wave,
      Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words, depth, fundamental,
      curlPhases, poloidalValues, transverseValues, phases, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> ring

set_option maxHeartbeats 1100000 in
private theorem stretch_fold (r w dw ddw : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, triadFold (fun m ph => curlPhases r w ddw m i ph)
      (fun m ph => gradientPhases r w dw ddw m i j ph) (fun m ph => curlPhases r w ddw m j ph)) =
      (8 / 5) * (r * ddw - dw) - 24 * r * w - 8 * r ^ 2 * dw := by
  simp [Fin.sum_univ_three, triadFold, triadPhaseProduct, curlPhases, gradientPhases, phases,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem flux_fold (r w ddw : ℝ) :
    fluxFold (fun m ph => poloidalValues w m ph) (fun m i ph => curlPhases r w ddw m i ph) / 2 =
      -4 * r ^ 2 * w := by
  simp [fluxFold, Fin.sum_univ_three, triadFold, triadPhaseProduct, curlPhases, poloidalValues, phases,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  simp

private def stretchPolynomial (a b r : ℝ) : ℝ :=
  (24 / 5) * b * r ^ 2 - 40 * (a - b) * r ^ 3 - 48 * b * r ^ 4

private theorem area_stretching (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (a b r : ℝ) :
    normalizedMean p (stretchingDensity (velocity p a b) (p.physical.1.depth * r - p.physical.1.depth)) =
      (Real.sqrt 2 / 2) * stretchPolynomial a b r := by
  change normalizedMean p (fun x => stretchingDensity (physicalVelocity p (poloidalModes a b) transverseModes)
    (p.physical.1.depth * r - p.physical.1.depth) x) = _
  simp only [stretchingDensity, cartesianGradient_eq, cartesianCurl_eq, depthCoordinate_at,
    gradient_coefficients p depth fundamental, curl_coefficients p depth fundamental]
  rw [normalizedMean_modal_stretching, stretch_fold]
  simp [stretchPolynomial, valueAt, slopeAt, curvatureAt, profile_eq, derivative_mul]
  ring

private theorem stretch_moment (a b : ℝ) : (∫ r in (0 : ℝ)..1, stretchPolynomial a b r) = -10 * a + 2 * b := by
  unfold stretchPolynomial
  have continuous (c : ℝ) (n : ℕ) : Continuous (fun r : ℝ => c * r ^ n) := by fun_prop
  rw [intervalIntegral.integral_sub (((continuous _ _).sub (continuous _ _)).intervalIntegrable 0 1)
    ((continuous _ _).intervalIntegrable 0 1),
    intervalIntegral.integral_sub ((continuous _ _).intervalIntegrable 0 1) ((continuous _ _).intervalIntegrable 0 1)]
  simp [intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem fixed_column_stretching (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (a b : ℝ) :
    p.physical.1.depth⁻¹ * ∫ z in -p.physical.1.depth..(0 : ℝ),
      normalizedMean p (stretchingDensity (velocity p a b) z) = (-5 * a + b) * Real.sqrt 2 := by
  rw [← CellPolynomial.normalizedDepthIntegral_eq_physical _ p.physical.2.depth]
  simp_rw [area_stretching p depth fundamental, intervalIntegral.integral_const_mul, stretch_moment]
  ring

theorem fixed_top_flux (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (a b : ℝ) :
    normalizedMean p (fun x => velocity p a b 0 x 2 *
      ((∑ i, (cartesianCurl (velocity p a b) 0 x i) ^ 2) / 2)) = -2 * a * Real.sqrt 2 := by
  have main := physicalAreaFlux_eq p (poloidalModes a b) transverseModes 1
  simp only [mul_one, sub_self] at main
  unfold velocity
  rw [main]
  simp_rw [(modal_jets a b 1 _).1, curl_coefficients p depth fundamental, flux_fold]
  simp [profile_eq]
  ring

end
end Navier.FreeSurfaceResponseCurl.Transport.Controls
