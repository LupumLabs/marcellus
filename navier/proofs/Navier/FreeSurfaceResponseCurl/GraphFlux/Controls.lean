import Navier.FreeSurfaceResponseCurl.GraphFlux.Geometry
import Navier.FreeSurfaceResponseCurl.Projection.Basis

/-! A wet unit-depth control whose kinematics generates harmonics beyond the
original three waves. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceCellCertificate
  FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Navier.FreeSurfaceResponseDetail (Sector)
open Stretching Transport Projection
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

private def phases (c s : ℝ) : PhaseVector := WithLp.toLp 2 ![c, s]

def controlHeightCoefficients : Fin 3 → PhaseVector := ![phases (1 / 8) 0, 0, 0]

def controlHeight (p : Parameters) : Horizontal → ℝ :=
  physicalHeight p controlHeightCoefficients

def controlPoloidal : RatModes := ![![X ^ 2, 0], 0, 0]

def controlVelocity (p : Parameters) : SlabVelocity :=
  physicalVelocity p (realProfiles controlPoloidal) (realProfiles 0)

def controlOrder : Order
  | .poloidal => 2
  | .transverse => 1

def controlRate : Rate
  | .poloidal => ![![![1, 0, 0, 0, 0, 0, 0, 0], 0], 0, 0]
  | .transverse => 0

private theorem control_profile (s : Sector) :
    activeProfile controlOrder controlRate s = match s with
      | .poloidal => controlPoloidal
      | .transverse => 0 := by
  have betaZero : shapeQ .poloidal 0 = X ^ 2 := first_shapes.1
  cases s <;> funext m ph <;> fin_cases m <;> fin_cases ph <;>
    norm_num [activeProfile, controlOrder, controlRate, controlPoloidal, betaZero,
      Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem controlVelocity_active (p : Parameters) :
    controlVelocity p = activeVelocity p controlOrder (fun s m ph i => (controlRate s m ph i : ℝ)) := by
  rw [controlVelocity, activeVelocity, ← realProfiles_activeProfile, ← realProfiles_activeProfile,
    control_profile, control_profile]

theorem control_bed (m : Fin 3) (ph : Fin 2) : (realProfiles controlPoloidal m ph).eval 0 = 0 := by
  fin_cases m <;> fin_cases ph <;>
    simp [controlPoloidal, realProfiles, Matrix.cons_val_two, Matrix.tail_cons]

theorem control_wet (p : Parameters) (depth : p.physical.1.depth = 1) (x : Horizontal) :
    -p.physical.1.depth < controlHeight p x := by
  apply physicalHeight_wet_of_squaredBound
  norm_num [controlHeightCoefficients, depth, phases, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem controlHeight_eq (p : Parameters) (fundamental : p.fundamental = 1)
    (x : Horizontal) : controlHeight p x = Real.sqrt 2 / 8 * Real.cos (x 0) := by
  simp [controlHeight, controlHeightCoefficients, phases, physicalHeight, bandHeight, height_apply,
    fundamental, catalogue_words, angle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  ring

private theorem controlHeight_gradient (p : Parameters) (fundamental : p.fundamental = 1)
    (x : Horizontal) (j : Fin 2) :
    horizontalPartial (controlHeight p) x j = ![-Real.sqrt 2 / 8 * Real.sin (x 0), 0] j := by
  rw [controlHeight, physicalHeight_horizontalPartial]
  fin_cases j <;>
    simp [controlHeightCoefficients, phases, physicalHeight, bandHeight, height_apply, wave,
      fundamental, catalogue_words, angle, phaseTurn_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  ring

private def velocityPhases (r : ℝ) (m i : Fin 3) : PhaseVector :=
  if m = 0 then ![phases 0 (-2 * r), 0, phases (r ^ 2) 0] i else 0

private theorem controlVelocity_phases (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (z : ℝ) (m i : Fin 3) :
    let r := depthCoordinate p z
    Stretching.modalVelocity p (responseBand.frequency m)
      (evaluateDepth (realProfiles controlPoloidal) m r)
      (evaluateDepth (differentiateDepth (realProfiles controlPoloidal)) m r)
      (evaluateDepth (realProfiles 0) m r) i = velocityPhases (z + 1) m i := by
  have axes : ∀ i : Fin 3, i = Fin.last 2 ∨ i = (0 : Fin 2).castSucc ∨ i = (1 : Fin 2).castSucc := by decide
  rcases axes i with rfl | rfl | rfl <;>
    simp only [Stretching.modalVelocity, Fin.lastCases_last, Fin.lastCases_castSucc]
  all_goals
    apply PiLp.ext
    intro ph
    fin_cases m <;> fin_cases ph <;>
      norm_num [controlPoloidal, evaluateDepth, differentiateDepth, realProfiles, derivative_X_pow,
        velocityPhases, phases, horizontalCoefficient, perpendicular, phaseTurn_apply, wave,
        Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, catalogue_words, depth, fundamental,
        depthCoordinate, show (Fin.last 2 : Fin 3) = 2 from rfl,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem controlVelocity_eq (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    controlVelocity p z x i = ![-2 * Real.sqrt 2 * (z + 1) * Real.sin (x 0), 0,
      Real.sqrt 2 * (z + 1) ^ 2 * Real.cos (x 0)] i := by
  simp only [controlVelocity, physicalVelocity_eq_height, controlVelocity_phases p depth fundamental]
  fin_cases i <;>
    simp [physicalHeight, bandHeight, height_apply, catalogue_words, angle, fundamental,
      velocityPhases, phases, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

private theorem control_top_vertical_derivative (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (x : Horizontal) :
    cartesianGradient (controlVelocity p) 0 x 2 2 = 2 * Real.sqrt 2 * Real.cos (x 0) := by
  have trace := velocity_vertical_hasDerivAt p (realProfiles controlPoloidal) (realProfiles 0) 0 x 2
  change HasDerivAt (fun z => controlVelocity p z x 2) (cartesianGradient (controlVelocity p) 0 x 2 2) 0 at trace
  simp only [controlVelocity_eq p depth fundamental, Matrix.cons_val_two] at trace
  have exactDerivative : HasDerivAt (fun z : ℝ => Real.sqrt 2 * (z + 1) ^ 2 * Real.cos (x 0))
      (2 * Real.sqrt 2 * Real.cos (x 0)) 0 := by
    simpa [mul_comm] using!
      ((((hasDerivAt_id' (0 : ℝ)).add_const 1).pow 2).const_mul (Real.sqrt 2)).mul_const (Real.cos (x 0))
  exact trace.unique exactDerivative

private theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt_two_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, sqrt_two_sq]

/-- Both finite-amplitude terms have nonzero constant parts. The coefficients
of the two constants have opposite signs, as required by volume conservation. -/
theorem control_flux_terms (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (x : Horizontal) :
    (controlVelocity p (controlHeight p x) x 2 - controlVelocity p 0 x 2 =
      (1 + Real.cos (2 * x 0)) / 4 +
        Real.sqrt 2 * (3 * Real.cos (x 0) + Real.cos (3 * x 0)) / 128) ∧
    (-(∑ j : Fin 2, controlVelocity p (controlHeight p x) x j.castSucc *
        horizontalPartial (controlHeight p) x j) =
      (-1 + Real.cos (2 * x 0)) / 4 +
        Real.sqrt 2 * (Real.cos (3 * x 0) - Real.cos (x 0)) / 64) := by
  have sqSin : Real.sin (x 0) ^ 2 = 1 - Real.cos (x 0) ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq (x 0)]
  constructor
  · simp [controlHeight_eq p fundamental, controlVelocity_eq p depth fundamental,
      Matrix.cons_val_two, Real.cos_two_mul, Real.cos_three_mul]
    ring_nf
    simp [sqrt_two_cube]
    ring
  · simp [Fin.sum_univ_two, controlHeight_eq p fundamental, controlVelocity_eq p depth fundamental,
      controlHeight_gradient p fundamental, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.cos_two_mul, Real.cos_three_mul]
    ring_nf
    simp [sqrt_two_cube, sqSin]
    ring

private theorem patchMean_cosine (n : ℤ) (nonzero : n ≠ 0) :
    patchMean (fun x => Real.cos ((n : ℝ) * x 0)) = 0 := by
  simpa [angle, nonzero] using patchMean_cos ![n, 0]

private theorem patchMean_cosine_sum (a b c d : ℝ) :
    patchMean (fun x => a + b * Real.cos (1 * x 0) + c * Real.cos (2 * x 0) +
      d * Real.cos (3 * x 0)) = a := by
  let cosine (k : ℝ) (x : Horizontal) := Real.cos (k * x 0)
  have continuous (k : ℝ) : Continuous (cosine k) := by
    unfold cosine
    fun_prop
  have term (scale k : ℝ) : Continuous (scale • cosine k) := (continuous k).const_smul scale
  have constTerm : Continuous (fun _ : Horizontal => a) := continuous_const
  change patchMean (((fun _ => a) + b • cosine 1) + c • cosine 2 + d • cosine 3) = a
  have meanOne : patchMean (cosine 1) = 0 := by simpa [cosine] using patchMean_cosine 1 (by decide)
  have meanTwo : patchMean (cosine 2) = 0 := by simpa [cosine] using patchMean_cosine 2 (by decide)
  have meanThree : patchMean (cosine 3) = 0 := by simpa [cosine] using patchMean_cosine 3 (by decide)
  rw [patchMean_add ((constTerm.add (term b 1)).add (term c 2)) (term d 3),
    patchMean_add (constTerm.add (term b 1)) (term c 2), patchMean_add constTerm (term b 1)]
  simp only [patchMean_smul, patchMean_const, meanOne, meanTwo, meanThree, mul_zero, add_zero]

theorem control_flux_terms_means (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    (normalizedMean p (fun x => controlVelocity p (controlHeight p x) x 2 -
        controlVelocity p 0 x 2) = 1 / 4) ∧
    (normalizedMean p (fun x => -∑ j : Fin 2, controlVelocity p (controlHeight p x) x j.castSucc *
        horizontalPartial (controlHeight p) x j) = -(1 / 4)) := by
  have vertical (x : Horizontal) :
      controlVelocity p (controlHeight p x) x 2 - controlVelocity p 0 x 2 =
        1 / 4 + (3 * Real.sqrt 2 / 128) * Real.cos (1 * x 0) +
        (1 / 4) * Real.cos (2 * x 0) + (Real.sqrt 2 / 128) * Real.cos (3 * x 0) := by
    rw [(control_flux_terms p depth fundamental x).1, one_mul]
    ring
  have tangential (x : Horizontal) :
      (-(∑ j : Fin 2, controlVelocity p (controlHeight p x) x j.castSucc *
        horizontalPartial (controlHeight p) x j)) =
        -(1 / 4) + (-Real.sqrt 2 / 64) * Real.cos (1 * x 0) +
        (1 / 4) * Real.cos (2 * x 0) + (Real.sqrt 2 / 64) * Real.cos (3 * x 0) := by
    rw [(control_flux_terms p depth fundamental x).2, one_mul]
    ring
  simp_rw [vertical, tangential]
  simp only [normalizedMean, fundamental, inv_one, one_smul]
  exact ⟨patchMean_cosine_sum _ _ _ _, patchMean_cosine_sum _ _ _ _⟩

theorem control_firstVariation (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (x : Horizontal) :
    firstVariation (controlVelocity p) (controlHeight p) x = Real.cos (2 * x 0) / 2 := by
  have sqSin : Real.sin (x 0) ^ 2 = 1 - Real.cos (x 0) ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq (x 0)]
  simp [firstVariation, controlHeight_eq p fundamental, control_top_vertical_derivative p depth fundamental,
    Fin.sum_univ_two, controlVelocity_eq p depth fundamental, controlHeight_gradient p fundamental,
    Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_two_mul]
  ring_nf
  simp [sqSin]
  ring

/-- The generated second harmonic survives at first order in graph amplitude.
The finite flux also produces a third harmonic and changes the fundamental. -/
theorem control_flux_sub_flat (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (x : Horizontal) :
    graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x =
      Real.cos (2 * x 0) / 2 + Real.sqrt 2 * (Real.cos (x 0) + 3 * Real.cos (3 * x 0)) / 128 := by
  have terms := control_flux_terms p depth fundamental x
  rw [graphFlux_flat, graphFlux]
  linear_combination terms.1 + terms.2

end
end Navier.FreeSurfaceResponseCurl.GraphFlux.Controls
