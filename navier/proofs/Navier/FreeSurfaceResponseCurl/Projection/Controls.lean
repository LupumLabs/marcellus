import Navier.FreeSurfaceResponseCurl.Projection.ControlsProfiles
import Navier.FreeSurfaceResponseCurl.Projection.StepProjection

/-! The same starting field has opposite finite convection changes at orders `2/1` and `2/2`. -/

namespace Navier.FreeSurfaceResponseCurl.Projection.Controls

open Navier.FreeSurfaceResponse Transport Stretching

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem control_fits (enriched : Bool) :
    Fits 1 1 (controlOrder enriched) poloidalInput transverseInput (controlRate enriched) :=
  control_matrix_residual enriched

theorem controlVelocity_eq_rational (p : Parameters) (enriched : Bool) :
    rationalVelocity p (controlOrder enriched) controlInput = controlVelocity p := by
  rw [rationalVelocity, activeVelocity_rational, activeProfile_poloidalInput, activeProfile_transverseInput]
  rfl

theorem control_same_start (p : Parameters) :
    rationalVelocity p (controlOrder false) controlInput = rationalVelocity p (controlOrder true) controlInput := by
  rw [controlVelocity_eq_rational, controlVelocity_eq_rational]

/-- With either order the unprojected curl tendency is the same. -/
theorem control_unprojected_tendency (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    curlPairing p (controlVelocity p) (convectiveAcceleration (controlVelocity p)) = -2 / Real.sqrt 2 := by
  calc
    _ = columnMean p (transportDensity (controlVelocity p)) := by
      unfold curlPairing controlVelocity transportDensity
      simp only [physical_curl_convectiveAcceleration]
    _ = -Real.sqrt 2 := by
      rw [controlVelocity_eq]
      have h := (Transport.Controls.family_measurements p depth fundamental 1 2).2.2
      norm_num at h
      simpa only [Transport.Controls.columnTendency] using h
    _ = _ := by
      have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      apply (eq_div_iff h.ne').2
      rw [neg_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem control_kinetic_projection (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (enriched : Bool) (test : RealRate) :
    kineticPair p (activeVelocity p (controlOrder enriched) test)
        (projectedAcceleration p (controlOrder enriched) (controlRate enriched)) =
      kineticPair p (activeVelocity p (controlOrder enriched) test) (convectiveAcceleration (controlVelocity p)) :=
  kineticProjection p 1 1 (by simpa using depth.symm) (by simpa using fundamental.symm) _ _ _ _
    (control_fits enriched) test

def controlSuccessor (p : Parameters) (enriched : Bool) : SlabVelocity :=
  fun z x i => controlVelocity p z x i + (1 / 64) *
    projectedAcceleration p (controlOrder enriched) (controlRate enriched) z x i

private def controlQuadratic (enriched : Bool) : ℚ := (1 / 64) ^ 2 / 4 * controlSquaredCurl enriched

private def controlMixed (enriched : Bool) : ℚ := (1 / 64) * controlMixedCurl enriched

private theorem control_change_eq (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (enriched : Bool) :
    meanEnstrophy p (controlSuccessor p enriched) - meanEnstrophy p (controlVelocity p) =
      (controlQuadratic enriched : ℝ) + (controlMixed enriched : ℝ) / Real.sqrt 2 := by
  have successor : controlSuccessor p enriched = splitVelocity (1 / 64) (controlVelocity p)
      (rationalVelocity p (controlOrder enriched) (controlRate enriched)) := by
    funext z x i
    rw [controlSuccessor, splitVelocity, projectedAcceleration_eq_scaled]
    ring
  rw [successor]
  change enstrophyChange p (1 / 64) (controlVelocity p)
    (rationalVelocity p (controlOrder enriched) (controlRate enriched)) = _
  rw [controlVelocity, rationalVelocity, activeVelocity_rational, activeProfile_poloidalKick,
    activeProfile_transverseKick, enstrophyChange_eq_curlMoment p 1 1 (by simpa using depth.symm)
      (by simpa using fundamental.symm), (control_curl_moments enriched).1, (control_curl_moments enriched).2]
  push_cast [controlQuadratic, controlMixed]
  ring

/-- Adding the active transverse quadratic changes the sign of the actual finite step. -/
theorem control_opposite_finite_enstrophy (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    0 < meanEnstrophy p (controlSuccessor p false) - meanEnstrophy p (controlVelocity p) ∧
    meanEnstrophy p (controlSuccessor p true) - meanEnstrophy p (controlVelocity p) < 0 := by
  have first : enstrophySign (controlQuadratic false) (controlMixed false) = .gt := by
    norm_num [controlQuadratic, controlMixed, controlSquaredCurl, controlMixedCurl, enstrophySign,
      LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, reduceCtorEq]
  have second : enstrophySign (controlQuadratic true) (controlMixed true) = .lt := by
    norm_num [controlQuadratic, controlMixed, controlSquaredCurl, controlMixedCurl, enstrophySign,
      LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, reduceCtorEq]
    decide
  have nonnegative (enriched : Bool) : 0 ≤ controlQuadratic enriched := by
    cases enriched <;> norm_num [controlQuadratic, controlSquaredCurl]
  rw [enstrophySign_eq_compare _ _ (nonnegative false), ← control_change_eq p depth fundamental] at first
  rw [enstrophySign_eq_compare _ _ (nonnegative true), ← control_change_eq p depth fundamental] at second
  exact ⟨compare_gt_iff_gt.mp first, compare_lt_iff_lt.mp second⟩

/-- A unit slab witnesses the sign reversal for a common source velocity. -/
theorem unit_slab_projection_sign_counterexample :
    ∃ p : Parameters, p.physical.1.depth = 1 ∧ p.fundamental = 1 ∧
      rationalVelocity p (controlOrder false) controlInput = rationalVelocity p (controlOrder true) controlInput ∧
      curlPairing p (controlVelocity p) (convectiveAcceleration (controlVelocity p)) = -2 / Real.sqrt 2 ∧
      (∀ enriched test, kineticPair p (activeVelocity p (controlOrder enriched) test)
          (projectedAcceleration p (controlOrder enriched) (controlRate enriched)) =
        kineticPair p (activeVelocity p (controlOrder enriched) test) (convectiveAcceleration (controlVelocity p))) ∧
      0 < meanEnstrophy p (controlSuccessor p false) - meanEnstrophy p (controlVelocity p) ∧
      meanEnstrophy p (controlSuccessor p true) - meanEnstrophy p (controlVelocity p) < 0 := by
  let p : Parameters := {
    physical := ⟨⟨1, 1, 1, 1, 1⟩, by constructor <;> norm_num⟩
    fundamental := 1
    fundamental_pos := by norm_num }
  exact ⟨p, rfl, rfl, control_same_start p, control_unprojected_tendency p rfl rfl,
    control_kinetic_projection p rfl rfl, control_opposite_finite_enstrophy p rfl rfl⟩

end
end Navier.FreeSurfaceResponseCurl.Projection.Controls
