import Navier.FreeSurfaceResponseCurl.Semantics
import Navier.FreeSurfaceResponse.Enrichment
import Navier.FreeSurfaceResponse.PressureTransfer

/-! Surface shear and vorticity for the leading poloidal cosine mode. -/

namespace Navier.FreeSurfaceResponseCurl.Controls.Stress

open Polynomial
open Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseCurl
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeTraction FreeSurfaceCellCertificate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def poloidalProfile (a : ℝ) : Polynomial ℝ :=
  (4 : ℝ) • realPolynomial (poloidal 0).polynomial + a • realPolynomial (poloidal 1).polynomial

def poloidalMode (a : ℝ) : DepthPolynomials :=
  fun mode phase => if mode = 0 ∧ phase = 0 then poloidalProfile a else 0

theorem profile_polynomials :
    poloidalProfile (-1) = 5 * X ^ 2 - X ^ 3 ∧
      poloidalProfile (-3) = 7 * X ^ 2 - 3 * X ^ 3 := by
  constructor
  all_goals simp [poloidalProfile, first_shapes.1, first_shapes.2.1, realPolynomial, Polynomial.smul_eq_C_mul]
  all_goals simp only [map_ofNat]
  all_goals ring

private theorem profile_top (a : ℝ) :
    (poloidalProfile a).eval 1 = 4 ∧
      (poloidalProfile a).derivative.derivative.eval 1 = 8 + 4 * a := by
  norm_num [poloidalProfile, first_shapes.1, first_shapes.2.1, realPolynomial,
    Polynomial.derivative_X_pow]
  ring

private theorem mode_top (a : ℝ) :
    evaluateDepth (poloidalMode a) 0 1 = WithLp.toLp 2 ![4, 0] ∧
      evaluateDepth (differentiateDepth (differentiateDepth (poloidalMode a))) 0 1 =
        WithLp.toLp 2 ![8 + 4 * a, 0] := by
  constructor <;> apply PiLp.ext <;> intro phase <;> fin_cases phase <;>
    simp [evaluateDepth, differentiateDepth, poloidalMode, (profile_top a).1, (profile_top a).2]

private theorem mode_scales (p : Parameters) (fundamental : p.fundamental = 1) :
    let k := responseBand.frequency 0
    p.waveSquare k = 1 ∧ p.waveNumber k = 1 ∧ wave p k 0 = 1 ∧ wave p k 1 = 0 := by
  norm_num [Parameters.waveSquare, Parameters.waveNumber, FreeSurfaceModeFamily.waveSquare,
    FreeSurfaceModeFamily.waveNumber, wave, catalogue_words, fundamental]

/-- Cartesian tangential traction on the upward reference plane. -/
def topShear (p : Parameters) (a : ℝ) (mode : Fin 3) (j : Fin 2) : PhaseVector :=
  let k := responseBand.frequency mode
  let w := evaluateDepth (poloidalMode a) mode 1
  let wrr := evaluateDepth (differentiateDepth (differentiateDepth (poloidalMode a))) mode 1
  p.physical.1.viscosity •
    (p.physical.1.depth⁻¹ • horizontalCoefficient p k wrr 0 j + wave p k j • phaseTurn w)

private theorem curl_modes (p : Parameters) (a : ℝ) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    depthCoefficient p (poloidalMode a) 0 1 0 =
      ![0, WithLp.toLp 2 ![0, -(4 + 4 * a)], 0] := by
  obtain ⟨square, _waveNumber, x, y⟩ := mode_scales p fundamental
  obtain ⟨value, second⟩ := mode_top a
  unfold depthCoefficient
  rw [value, second]
  funext j
  apply PiLp.ext
  intro phase
  fin_cases j <;> fin_cases phase <;>
    simp [modalCoefficient, poloidalDifference, perpendicular, phaseTurn_apply, evaluateDepth,
      differentiateDepth, square, x, y, depth, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

private theorem shear_modes (p : Parameters) (a : ℝ) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    topShear p a 0 = ![WithLp.toLp 2 ![0, -(p.physical.1.viscosity * (12 + 4 * a))], 0] := by
  obtain ⟨square, waveNumber, x, y⟩ := mode_scales p fundamental
  obtain ⟨value, second⟩ := mode_top a
  funext j
  unfold topShear
  rw [PressureTransfer.cartesian_shear]
  apply PiLp.ext
  intro phase
  fin_cases j <;> fin_cases phase <;>
    simp [PressureTransfer.phaseShear, phaseTurn_apply, value, second, square, waveNumber, x, y, depth]
  all_goals ring

/-- The two profiles have equal top vertical velocity. One has zero curl and
the other has zero tangential traction. -/
theorem surface_shear_and_curl_can_vanish_independently (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    evaluateDepth (poloidalMode (-1)) 0 1 = WithLp.toLp 2 ![4, 0] ∧
    evaluateDepth (poloidalMode (-3)) 0 1 = WithLp.toLp 2 ![4, 0] ∧
    depthCoefficient p (poloidalMode (-1)) 0 1 0 = 0 ∧
    topShear p (-1) 0 = ![WithLp.toLp 2 ![0, -(8 * p.physical.1.viscosity)], 0] ∧
    depthCoefficient p (poloidalMode (-3)) 0 1 0 = ![0, WithLp.toLp 2 ![0, 8], 0] ∧
    topShear p (-3) 0 = 0 := by
  refine ⟨(mode_top _).1, (mode_top _).1, ?_, ?_, ?_, ?_⟩
  · rw [curl_modes p (-1) depth fundamental]
    funext j
    apply PiLp.ext
    intro phase
    fin_cases j <;> fin_cases phase <;> norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · rw [shear_modes p (-1) depth fundamental]
    funext j
    apply PiLp.ext
    intro phase
    fin_cases j <;> fin_cases phase <;> norm_num
    ring
  · rw [curl_modes p (-3) depth fundamental]
    norm_num
  · rw [shear_modes p (-3) depth fundamental]
    funext j
    apply PiLp.ext
    intro phase
    fin_cases j <;> fin_cases phase <;> norm_num

end
end Navier.FreeSurfaceResponseCurl.Controls.Stress
