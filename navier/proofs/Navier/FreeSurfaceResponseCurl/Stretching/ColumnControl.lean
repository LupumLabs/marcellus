import Navier.FreeSurfaceResponseCurl.Controls
import Navier.FreeSurfaceResponseCurl.Stretching.Kinematics
import Navier.FreeSurfaceResponseCurl.Stretching.Triad
import Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial

/-! An instantaneous transverse control whose full gradient agrees on the
midpoint plane while the two signed column means have opposite signs. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching.ColumnControl

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeFamily FreeSurfaceModeTraction
open Controls (shape shape_zero shape_one blindPolynomial blindPolynomial_values)
open CellPolynomial (normalizedDepthIntegral_eq_physical timeMean timeMean_eq_coefficients timeMean_eq_integral
  timeValue timeValueRingHom)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The first three transverse amplitudes of the third wave's sine phase.
The choices `1` and `-1` give `(1, 3, 2)` and `(-1, -1, -2)`. -/
def sinePolynomial (s : ℚ) : Polynomial ℚ :=
  C s * shape 0 + C (1 + 2 * s) * shape 1 + C (2 * s) * shape 2

private theorem sinePolynomial_eq (s : ℚ) : sinePolynomial s = shape 1 + C s * blindPolynomial := by
  unfold sinePolynomial blindPolynomial
  rw [Fin.sum_univ_three]
  change C s * shape 0 + C (1 + 2 * s) * shape 1 + C (2 * s) * shape 2 =
    shape 1 + C s * (C 1 * shape 0 + C 2 * shape 1 + C 2 * shape 2)
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

/-- The two controls differ by a double zero at mid-depth. -/
theorem sinePolynomial_values (s : ℚ) (r : ℝ) :
    (realPolynomial (sinePolynomial s)).eval r = r ^ 2 - r + (s : ℝ) * (4 * r * (r - 1 / 2) ^ 2) ∧
    (realPolynomial (sinePolynomial s).derivative).eval r =
      2 * r - 1 + (s : ℝ) * (12 * r ^ 2 - 8 * r + 1) := by
  obtain ⟨value, slope⟩ := blindPolynomial_values r
  simp only [sinePolynomial_eq, shape_one, realPolynomial] at value slope ⊢
  constructor <;> simp [Polynomial.derivative_mul, Polynomial.derivative_pow, value, slope]

/-- Modes `(1,0)` and `(0,2)` use the first transverse cosine shape.
Mode `(1,2)` uses only the sine phase with the selected three amplitudes. -/
def transverseModes (s : ℚ) : DepthPolynomials :=
  let linear := realPolynomial (shape 0)
  ![![linear, 0], ![linear, 0], ![0, realPolynomial (sinePolynomial s)] ]

def velocity (p : Parameters) (s : ℚ) := physicalVelocity p 0 (transverseModes s)

private def phases (c s : ℝ) : PhaseVector := WithLp.toLp 2 ![c, s]

private abbrev valueAt (s : ℚ) (r : ℝ) := (realPolynomial (sinePolynomial s)).eval r
private abbrev slopeAt (s : ℚ) (r : ℝ) := (realPolynomial (sinePolynomial s).derivative).eval r

private def transverseValues (linear sine : ℝ) : Fin 3 → PhaseVector :=
  ![phases linear 0, phases linear 0, phases 0 sine]

private theorem transverse_jets (s : ℚ) (r : ℝ) (mode : Fin 3) :
    evaluateDepth (transverseModes s) mode r = transverseValues r (valueAt s r) mode ∧
    evaluateDepth (differentiateDepth (transverseModes s)) mode r = transverseValues 1 (slopeAt s r) mode := by
  constructor <;> apply PiLp.ext <;> intro phase <;> fin_cases mode <;> fin_cases phase <;>
    simp [transverseModes, transverseValues, phases, shape_zero, realPolynomial, Polynomial.derivative_map,
      evaluateDepth, differentiateDepth, valueAt, slopeAt, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The modal gradient in catalogue order, with component rows and direction columns. -/
private def gradientPhases (r k dk : ℝ) : Fin 3 → Fin 3 → Fin 3 → PhaseVector :=
  ![![0, ![phases 0 (-r), 0, phases 1 0], 0],
    ![![0, phases 0 (4 * r), phases (-2) 0], 0, 0],
    ![![phases (-2 * k) 0, phases (-4 * k) 0, phases 0 (-2 * dk)],
      ![phases k 0, phases (2 * k) 0, phases 0 dk], 0] ]

private def curlPhases (r k dk : ℝ) : Fin 3 → Fin 3 → PhaseVector :=
  ![![phases (-1) 0, 0, phases 0 (-r)],
    ![0, phases (-2) 0, phases 0 (-4 * r)],
    ![phases 0 (-dk), phases 0 (-2 * dk), phases (5 * k) 0] ]

set_option maxHeartbeats 1200000 in
private theorem gradient_coefficients (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℚ) (r : ℝ) (mode i j : Fin 3) :
    depthGradient p 0 (transverseModes s) r mode i j = gradientPhases r (valueAt s r) (slopeAt s r) mode i j := by
  obtain ⟨value, slope⟩ := transverse_jets s r mode
  simp only [depthGradient, value, slope]
  have axes : ∀ axis : Fin 3, axis = Fin.last 2 ∨ axis = (0 : Fin 2).castSucc ∨ axis = (1 : Fin 2).castSucc := by decide
  rcases axes i with rfl | rfl | rfl <;> rcases axes j with rfl | rfl | rfl <;>
    simp only [modalGradient, modalVelocity, Fin.lastCases_last, Fin.lastCases_castSucc]
  all_goals
    apply PiLp.ext
    intro phase
    fin_cases mode <;> fin_cases phase <;>
      norm_num [gradientPhases, transverseValues, phases, horizontalCoefficient, perpendicular,
        phaseTurn_apply, wave, catalogue_words, depth, fundamental, evaluateDepth, differentiateDepth,
        show (Fin.last 2 : Fin 3) = 2 from rfl, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

set_option maxHeartbeats 1000000 in
private theorem curl_coefficients (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (s : ℚ) (r : ℝ) (mode axis : Fin 3) :
    depthCoefficient p 0 (transverseModes s) r mode axis = curlPhases r (valueAt s r) (slopeAt s r) mode axis := by
  obtain ⟨value, slope⟩ := transverse_jets s r mode
  simp only [depthCoefficient, value, slope]
  apply PiLp.ext
  intro phase
  fin_cases mode <;> fin_cases axis <;> fin_cases phase <;>
    norm_num [modalCoefficient, poloidalDifference, perpendicular, phaseTurn_apply, wave,
      Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words, depth, fundamental,
      evaluateDepth, differentiateDepth, curlPhases, transverseValues, phases,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

set_option maxHeartbeats 1200000 in
private theorem triad_contraction (r k dk : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, triadFold (fun m ph => curlPhases r k dk m i ph)
      (fun m ph => gradientPhases r k dk m i j ph) (fun m ph => curlPhases r k dk m j ph)) =
      6 * (r * dk - k) := by
  simp [Fin.sum_univ_three, triadFold, triadPhaseProduct, curlPhases, gradientPhases, phases,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem area_mean (p : Parameters) (depth : p.physical.1.depth = 1) (fundamental : p.fundamental = 1)
    (s : ℚ) (r : ℝ) :
    normalizedMean p (stretchingDensity (velocity p s) (p.physical.1.depth * r - p.physical.1.depth)) =
      3 * Real.sqrt 2 * (r * slopeAt s r - valueAt s r) := by
  change normalizedMean p (fun x => stretchingDensity (physicalVelocity p 0 (transverseModes s))
    (p.physical.1.depth * r - p.physical.1.depth) x) = _
  simp only [stretchingDensity, cartesianGradient_eq, cartesianCurl_eq, depthCoordinate_at,
    gradient_coefficients p depth fundamental, curl_coefficients p depth fundamental]
  rw [normalizedMean_modal_stretching, triad_contraction]
  ring

private theorem midpoint_jets (s : ℚ) : valueAt s (1 / 2) = -(1 / 4) ∧ slopeAt s (1 / 2) = 0 := by
  obtain ⟨value, slope⟩ := sinePolynomial_values s (1 / 2)
  constructor <;> norm_num [value, slope]

private theorem midpoint_gradient (p : Parameters) (depth : p.physical.1.depth = 1) (fundamental : p.fundamental = 1)
    (s : ℚ) (x : Horizontal) (i j : Fin 3) :
    cartesianGradient (velocity p s) (-(1 / 2)) x i j =
      physicalHeight p (fun mode => gradientPhases (1 / 2) (-(1 / 4)) 0 mode i j) x := by
  have midpoint : p.physical.1.depth * (1 / 2) - p.physical.1.depth = -(1 / 2) := by norm_num [depth]
  rw [← midpoint, velocity, cartesianGradient_eq, depthCoordinate_at]
  simp only [gradient_coefficients p depth fundamental, (midpoint_jets s).1, (midpoint_jets s).2]

private theorem midpoint_mean (p : Parameters) (depth : p.physical.1.depth = 1) (fundamental : p.fundamental = 1)
    (s : ℚ) : normalizedMean p (stretchingDensity (velocity p s) (-(1 / 2))) = 3 * Real.sqrt 2 / 4 := by
  have midpoint : p.physical.1.depth * (1 / 2) - p.physical.1.depth = -(1 / 2) := by norm_num [depth]
  rw [← midpoint, area_mean p depth fundamental, (midpoint_jets s).1, (midpoint_jets s).2]
  ring

private def momentPolynomial (s : ℚ) : Polynomial ℚ := monomial 2 (1 - 4 * s) + monomial 3 (8 * s)

private theorem momentPolynomial_eval (s : ℚ) (r : ℝ) :
    r * slopeAt s r - valueAt s r = timeValue (momentPolynomial s) r := by
  obtain ⟨value, slope⟩ := sinePolynomial_values s r
  have cast (q : ℚ) : (algebraMap ℚ ℝ) q = (q : ℝ) := map_ratCast _ q
  simp only [value, slope, timeValue, timeValueRingHom, coe_eval₂RingHom, momentPolynomial,
    eval₂_add, eval₂_monomial, cast, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
  ring

private theorem momentPolynomial_mean (s : ℚ) : timeMean (momentPolynomial s) = (1 + 2 * s) / 3 := by
  have degree : (momentPolynomial s).natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (by decide)) (natDegree_monomial_le _)
  rw [timeMean_eq_coefficients _ degree]
  norm_num [momentPolynomial, Fin.sum_univ_succ, Polynomial.coeff_monomial]
  ring

def columnMean (p : Parameters) (s : ℚ) : ℝ :=
  let h := p.physical.1.depth
  h⁻¹ * ∫ z in -h..(0 : ℝ), normalizedMean p (stretchingDensity (velocity p s) z)

private theorem column_mean (p : Parameters) (depth : p.physical.1.depth = 1) (fundamental : p.fundamental = 1)
    (s : ℚ) : columnMean p s = (1 + 2 * (s : ℝ)) * Real.sqrt 2 := by
  unfold columnMean
  rw [← normalizedDepthIntegral_eq_physical _ p.physical.2.depth]
  simp_rw [area_mean p depth fundamental, momentPolynomial_eval, intervalIntegral.integral_const_mul,
    ← timeMean_eq_integral, momentPolynomial_mean]
  push_cast
  ring

/-- Both signed controls have the same pointwise velocity gradient and curl
on the complete midpoint plane. Their equal area means are positive, while
the respective full-column averages are `3√2` and `-√2` in `s⁻³`. -/
theorem same_midplane_opposite_column (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    let mid : ℝ := -(1 / 2)
    (∀ x i j, cartesianGradient (velocity p 1) mid x i j = cartesianGradient (velocity p (-1)) mid x i j) ∧
    (∀ x, cartesianCurl (velocity p 1) mid x = cartesianCurl (velocity p (-1)) mid x) ∧
    normalizedMean p (stretchingDensity (velocity p 1) mid) = 3 * Real.sqrt 2 / 4 ∧
    normalizedMean p (stretchingDensity (velocity p (-1)) mid) = 3 * Real.sqrt 2 / 4 ∧
    columnMean p 1 = 3 * Real.sqrt 2 ∧ columnMean p (-1) = -Real.sqrt 2 := by
  dsimp only
  have gradient (x : Horizontal) (i j : Fin 3) :=
    (midpoint_gradient p depth fundamental 1 x i j).trans (midpoint_gradient p depth fundamental (-1) x i j).symm
  refine ⟨gradient, ?_, midpoint_mean p depth fundamental _, midpoint_mean p depth fundamental _, ?_, ?_⟩
  · intro x
    simp only [cartesianCurl_eq_gradient, gradient]
  · norm_num [column_mean p depth fundamental]
  · norm_num [column_mean p depth fundamental]

end
end Navier.FreeSurfaceResponseCurl.Stretching.ColumnControl
