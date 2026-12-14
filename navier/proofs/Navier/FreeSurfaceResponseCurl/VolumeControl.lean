import Navier.FreeSurfaceResponseCurl.Controls
import Navier.FreeSurfaceResponseCurl.VolumeMean

/-! An instantaneous finite-slab control with curl invisible on the whole mid-depth plane. -/

namespace Navier.FreeSurfaceResponseCurl.VolumeControl

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Controls (blindPolynomial blindPolynomial_values blindPolynomial_square_integrals cosineMode)
open VolumeMean (volumeMeanSquare)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The curl of the isolated transverse cosine profile minus the curl at rest. -/
def curlFromRest (p : Parameters) (z : ℝ) (x : Horizontal) (axis : Fin 3) : ℝ :=
  cartesianCurl (physicalVelocity p 0 (cosineMode blindPolynomial)) z x axis -
    cartesianCurl (physicalVelocity p 0 0) z x axis

private def curlPhases (r : ℝ) : Fin 3 → PhaseVector :=
  ![WithLp.toLp 2 ![-(realPolynomial blindPolynomial.derivative).eval r, 0], 0,
    WithLp.toLp 2 ![0, -(realPolynomial blindPolynomial).eval r]]

private theorem rest_coefficient (p : Parameters) (r : ℝ) (mode axis : Fin 3) :
    depthCoefficient p 0 0 r mode axis = 0 := by
  apply PiLp.ext
  intro phase
  fin_cases axis <;> fin_cases phase <;>
    simp [depthCoefficient, modalCoefficient, poloidalDifference, evaluateDepth, differentiateDepth,
      phaseTurn_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem blind_coefficient (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (r : ℝ) (mode axis : Fin 3) :
    depthCoefficient p 0 (cosineMode blindPolynomial) r mode axis =
      if mode = 0 then curlPhases r axis else 0 := by
  apply PiLp.ext
  intro phase
  fin_cases mode <;> fin_cases axis <;> fin_cases phase <;>
    norm_num [depthCoefficient, modalCoefficient, poloidalDifference, evaluateDepth, differentiateDepth,
      cosineMode, curlPhases, phaseTurn_apply, perpendicular, wave, Parameters.waveSquare,
      FreeSurfaceModeFamily.waveSquare, catalogue_words, depth, fundamental, realPolynomial,
      Polynomial.derivative_map, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem physicalHeight_zero (p : Parameters) (x : Horizontal) :
    physicalHeight p (fun _ => 0) x = 0 := by
  simp [physicalHeight, bandHeight, height_apply]

private theorem curl_at_depth (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (r : ℝ) (x : Horizontal) (axis : Fin 3) :
    curlFromRest p (p.physical.1.depth * r - p.physical.1.depth) x axis =
      physicalHeight p (fun mode => if mode = 0 then curlPhases r axis else 0) x := by
  simp only [curlFromRest, cartesianCurl_eq, depthCoordinate_at,
    blind_coefficient p depth fundamental, rest_coefficient, physicalHeight_zero, sub_zero]

private theorem midDepth_zero (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (x : Horizontal) (axis : Fin 3) :
    curlFromRest p (-(1 / 2)) x axis = 0 := by
  have chart : p.physical.1.depth * (1 / 2) - p.physical.1.depth = -(1 / 2) := by
    norm_num [depth]
  have values := blindPolynomial_values (1 / 2)
  norm_num at values
  simp only [one_div] at values
  have vanish : curlPhases (1 / 2) axis = 0 := by
    apply PiLp.ext
    intro phase
    fin_cases axis <;> fin_cases phase <;>
      simp [curlPhases, values.1, values.2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← chart, curl_at_depth p depth fundamental, vanish]
  simp [physicalHeight_zero]

private theorem mean_at_depth (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (r : ℝ) (axis : Fin 3) :
    normalizedMean p (fun x => curlFromRest p (p.physical.1.depth * r - p.physical.1.depth) x axis ^ 2) =
      (![(realPolynomial blindPolynomial.derivative).eval r ^ 2, 0,
        (realPolynomial blindPolynomial).eval r ^ 2] : Fin 3 → ℝ) axis := by
  simp_rw [curl_at_depth p depth fundamental, physicalHeight_mean_square]
  fin_cases axis <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, curlPhases,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The instantaneous curl agrees with rest at every point on the mid-depth
plane, while its Cartesian volume mean squares are \((47/15,0,3/35)\). -/
theorem mid_depth_curl_blind_plane (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    let squares : Fin 3 → ℝ := fun axis => volumeMeanSquare p (fun z x => curlFromRest p z x axis)
    (∀ x axis, curlFromRest p (-(1 / 2)) x axis = 0) ∧
      squares = ![47 / 15, 0, 3 / 35] ∧ (∑ axis, squares axis) = 338 / 105 := by
  let squares : Fin 3 → ℝ := fun axis => volumeMeanSquare p (fun z x => curlFromRest p z x axis)
  have means : squares = ![47 / 15, 0, 3 / 35] := by
    funext axis
    simp only [squares, volumeMeanSquare, mean_at_depth p depth fundamental]
    obtain ⟨vertical, horizontal⟩ := blindPolynomial_square_integrals
    fin_cases axis <;>
      simp [vertical, horizontal, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨midDepth_zero p depth fundamental, means, ?_⟩
  change (∑ axis, squares axis) = _
  rw [means, Fin.sum_univ_three]
  norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end

end Navier.FreeSurfaceResponseCurl.VolumeControl
