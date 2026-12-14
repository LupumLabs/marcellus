import Navier.FreeSurfaceResponseCurl.GraphMechanical.Bounds

/-! Same-RMS signed work and a two-direction counterexample to a separate curvature fit. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization FreeSurfaceCellCertificate FreeSurfaceModeTraction Transport GraphStress
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The independent graph-stress Taylor fit uses the quadratic approximation
to the inverse cube of the area factor. -/
def independentCurvature (s : Fin 2 → ℝ) (H : HeightHessian) : ℝ :=
  curvatureNumerator s H * taylorInvDSqrt (slopeSquare s)

theorem independentCurvature_sub_polynomial (s : Fin 2 → ℝ) (H : HeightHessian) :
    independentCurvature s H - curvaturePolynomial s H =
      (15 / 8) * (slopeSquare s) ^ 2 * (slopeSquare s * laplacian H - hessianContraction s H) := by
  unfold independentCurvature curvaturePolynomial curvatureNumerator hessianContraction
    taylorInvDSqrt normalizationTaylor slopePolynomial hessianPolynomial
  ring

theorem independentCurvature_eq_oneDirection (s : Fin 2 → ℝ) (H : HeightHessian)
    (h : hessianContraction s H = slopeSquare s * laplacian H) :
    independentCurvature s H = curvaturePolynomial s H := by
  apply sub_eq_zero.mp
  rw [independentCurvature_sub_polynomial, h, sub_self, mul_zero]

/-- A wave in a single direction has its gradient and Hessian along that
direction, so it does not distinguish the two curvature formulas. -/
theorem independentCurvature_eq_rankOne (d : Fin 2 → ℝ) (first second : ℝ) :
    independentCurvature (fun j => first * d j) (fun i j => second * d i * d j) =
      curvaturePolynomial (fun j => first * d j) (fun i j => second * d i * d j) := by
  apply independentCurvature_eq_oneDirection
  simp only [hessianContraction, slopeSquare, laplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem independentCurvature_twoDirection_point :
    independentCurvature ![1, 0] (Matrix.diagonal ![0, 1]) -
      curvaturePolynomial ![1, 0] (Matrix.diagonal ![0, 1]) = 15 / 8 := by
  rw [independentCurvature_sub_polynomial]
  norm_num [slopeSquare, laplacian, hessianContraction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply]

private def cosinePhase (a : ℝ) : PhaseVector :=
  WithLp.toLp 2 ![a / Real.sqrt 2, 0]

def twoWaveHeight (p : Parameters) (a : ℝ) : Horizontal → ℝ :=
  physicalHeight p ![cosinePhase a, cosinePhase a, 0]

def sameModeRate (p : Parameters) (b : ℝ) : Horizontal → ℝ :=
  physicalHeight p ![cosinePhase b, 0, 0]

theorem twoWave_fixture_phases (p : Parameters) :
    let phase : PhaseVector := WithLp.toLp 2 ![1 / 8, 0]
    twoWaveHeight p (Real.sqrt 2 / 8) = physicalHeight p ![phase, phase, 0] ∧
      sameModeRate p (Real.sqrt 2 / 8) = physicalHeight p ![phase, 0, 0] := by
  have phase : (Real.sqrt 2 / 8) / Real.sqrt 2 = (1 : ℝ) / 8 := by
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))]
  simp only [twoWaveHeight, sameModeRate, cosinePhase, phase, and_self]

theorem twoWaveHeight_eq (p : Parameters) (fundamental : p.fundamental = 1) (a : ℝ)
    (x : Horizontal) :
    twoWaveHeight p a x = a * (Real.cos (x 0) + Real.cos (2 * x 1)) := by
  simp [twoWaveHeight, cosinePhase, physicalHeight, bandHeight, height_apply, catalogue_words,
    fundamental, angle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  field_simp [Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))]

theorem sameModeRate_eq (p : Parameters) (fundamental : p.fundamental = 1) (b : ℝ)
    (x : Horizontal) :
    sameModeRate p b x = b * Real.cos (x 0) := by
  simp [sameModeRate, cosinePhase, physicalHeight, bandHeight, height_apply, catalogue_words,
    fundamental, angle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  field_simp [Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))]

theorem twoWaveHeight_gradient (p : Parameters) (fundamental : p.fundamental = 1) (a : ℝ)
    (x : Horizontal) (j : Fin 2) :
    heightGradient (twoWaveHeight p a) x j =
      ![-a * Real.sin (x 0), -2 * a * Real.sin (2 * x 1)] j := by
  rw [heightGradient, twoWaveHeight, physicalHeight_horizontalPartial]
  fin_cases j
  all_goals
    simp [cosinePhase, physicalHeight, bandHeight, height_apply, wave, phaseTurn_apply,
      fundamental, catalogue_words, angle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))]

theorem twoWaveHeight_hessian (p : Parameters) (fundamental : p.fundamental = 1) (a : ℝ)
    (x : Horizontal) (i j : Fin 2) :
    heightHessian (twoWaveHeight p a) x i j =
      Matrix.diagonal ![-a * Real.cos (x 0), -4 * a * Real.cos (2 * x 1)] i j := by
  simp only [twoWaveHeight, heightHessian, heightGradient, physicalHeight_horizontalPartial]
  fin_cases i <;> fin_cases j
  all_goals
    simp [cosinePhase, physicalHeight, bandHeight, height_apply, wave, phaseTurn_apply,
      fundamental, catalogue_words, angle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))]
  all_goals ring

theorem twoWave_mismatch_density (p : Parameters) (fundamental : p.fundamental = 1) (a b : ℝ)
    (x : Horizontal) :
    let s := heightGradient (twoWaveHeight p a) x
    let H := heightHessian (twoWaveHeight p a) x
    (independentCurvature s H - curvaturePolynomial s H) * sameModeRate p b x =
      -(15 / 2) * a ^ 7 * b * (
        (Real.sin (x 0) ^ 2 + 4 * Real.sin (2 * x 1) ^ 2) ^ 2 *
          (Real.sin (2 * x 1) ^ 2 * Real.cos (x 0) ^ 2 +
            Real.sin (x 0) ^ 2 * Real.cos (x 0) * Real.cos (2 * x 1))) := by
  dsimp only
  rw [independentCurvature_sub_polynomial, sameModeRate_eq p fundamental]
  simp only [slopeSquare, laplacian, hessianContraction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    twoWaveHeight_gradient p fundamental, twoWaveHeight_hessian p fundamental,
    Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Reversing the stored rate on a held finite-band graph preserves its
mean square and reverses the signed gravitational transfer. -/
theorem heldHeight_gravity_powers (p : Parameters) (a : Fin 3 → PhaseVector) :
    let eta := physicalHeight p a
    let eNeg := fun x => -eta x
    gravitationalPower p eta eta = gravityScale p * (∑ m, ‖a m‖ ^ 2) ∧
    gravitationalPower p eta eNeg = -gravitationalPower p eta eta ∧
    normalizedMean p (fun x => eNeg x ^ 2) = normalizedMean p (fun x => eta x ^ 2) := by
  dsimp only
  let eta := physicalHeight p a
  have posDensity : (fun x => gravityScale p * eta x * eta x) =
      fun x => gravityScale p * eta x ^ 2 := by funext x; ring
  have negDensity : (fun x => gravityScale p * eta x * -eta x) =
      fun x => -1 * (gravityScale p * eta x * eta x) := by funext x; ring
  constructor
  · unfold gravitationalPower
    rw [posDensity, GraphKinetic.normalizedMean_const_mul, physicalHeight_mean_square]
  · constructor
    · unfold gravitationalPower
      rw [negDensity, GraphKinetic.normalizedMean_const_mul, neg_one_mul]
    · simp only [neg_sq]

def windControlVelocity (s : ℝ) : SlabVelocity := fun _ _ => ![s, 0, 0]

def windControlLoad : Horizontal → GraphStress.Vector := fun _ => ![1, 0, 0]

/-- The same Cartesian load on the same periodic graph does positive and
negative work on opposite velocity traces of the same square. -/
theorem tilted_wind_signed_work (p : Parameters) (a : ℝ) :
    let eta := twoWaveHeight p a
    let wPlus := airWork .exact p (windControlVelocity 1) eta windControlLoad
    let wMinus := airWork .exact p (windControlVelocity (-1)) eta windControlLoad
    1 ≤ wPlus ∧ wMinus = -wPlus ∧
      ∀ x i, (graphVelocity (windControlVelocity 1) eta x i) ^ 2 =
        (graphVelocity (windControlVelocity (-1)) eta x i) ^ 2 := by
  dsimp only
  let eta := twoWaveHeight p a
  let J (x : Horizontal) := graphArea (heightSlopeSquare eta x)
  have work (r : ℝ) : airWork .exact p (windControlVelocity r) eta windControlLoad =
      r * normalizedMean p J := by
    unfold airWork
    have density : airWorkDensity .exact (windControlVelocity r) eta windControlLoad =
        fun x => r * J x := by
      funext x
      simp [airWorkDensity, loadVelocityProduct, graphVelocity, windControlVelocity, windControlLoad,
        SurfaceModel.area, J, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, mul_comm]
    rw [density, GraphKinetic.normalizedMean_const_mul]
  have smooth := GraphFlux.physicalHeight_smooth p ![cosinePhase a, cosinePhase a, 0]
  have cJ : Continuous J := (SurfaceModel.area_smooth .exact (heightSlopeSquare_smooth smooth)
    (heightSlopeSquare_nonneg eta)).continuous
  rw [work, work, one_mul, neg_one_mul]
  refine ⟨?_, rfl, ?_⟩
  · simpa only [normalizedMean_const] using normalizedMean_mono p continuous_const cJ
      (fun x => one_le_graphArea (heightSlopeSquare_nonneg eta x))
  · intro x i
    fin_cases i <;> norm_num [graphVelocity, windControlVelocity, Matrix.cons_val_two]

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
