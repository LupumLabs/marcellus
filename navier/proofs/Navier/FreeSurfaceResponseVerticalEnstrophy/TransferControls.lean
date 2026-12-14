import Navier.FreeSurfaceResponseVerticalEnstrophy.Controls

/-! Signed vertical enstrophy changes for a coefficient-prefix transfer. -/

namespace Navier.FreeSurfaceResponseVerticalEnstrophy

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.Semantics FreeSurfaceCellCertificate
open scoped BigOperators Interval RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Retained–tail inner product in the area-mean vertical enstrophy measure. -/
def modeEnstrophyInner (p : Parameters) (mode : Fin 3) (retained tail : ℝ → PhaseVector) : ℝ :=
  p.physical.1.depth / 2 * p.waveSquare (responseBand.frequency mode) ^ 2 *
    ∫ r in (0 : ℝ)..1, inner ℝ (retained r) (tail r)

/-- The signed difference is the retained value minus its value before the transfer. -/
theorem mode_prefix_change (p : Parameters) (mode : Fin 3) (retained tail : ℝ → PhaseVector)
    (retainedContinuous : Continuous retained) (tailContinuous : Continuous tail) :
    modeVerticalEnstrophy p mode retained - modeVerticalEnstrophy p mode (retained + tail) =
      -2 * modeEnstrophyInner p mode retained tail - modeVerticalEnstrophy p mode tail := by
  have square (r : ℝ) : ‖(retained + tail) r‖ ^ 2 =
      ‖retained r‖ ^ 2 + 2 * inner ℝ (retained r) (tail r) + ‖tail r‖ ^ 2 := by
    simp only [Pi.add_apply, norm_add_sq_real]
  have retainedSquare := retainedContinuous.norm.pow 2
  have tailSquare := tailContinuous.norm.pow 2
  have twiceInner : Continuous (fun r => (2 : ℝ) * inner ℝ (retained r) (tail r)) :=
    (retainedContinuous.inner tailContinuous).const_mul _
  have sum : Continuous (fun r => ‖retained r‖ ^ 2 + 2 * inner ℝ (retained r) (tail r)) :=
    retainedSquare.add twiceInner
  unfold modeVerticalEnstrophy phaseSquareIntegral modeEnstrophyInner
  simp_rw [square]
  rw [intervalIntegral.integral_add (sum.intervalIntegrable _ _)
    (tailSquare.intervalIntegrable _ _),
    intervalIntegral.integral_add (retainedSquare.intervalIntegrable _ _) (twiceInner.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

/-- The captured retained and discarded words reconstruct the current endpoint polynomial. -/
theorem captured_transverse_prefix (transfer : Transfer) (mode : Fin 3) (phase : Fin 2) :
    let packet := Navier.FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase
    spatial .transverse (mask (current packet .transverse)
      (fun i => cellValue packet.previous .transverse i 1)) =
      spatial .transverse (decoded packet.retained_transverse) +
        spatial .transverse (decoded packet.discarded_transverse) := by
  let packet := Navier.FreeSurfaceResponseDetailSource.Capture.packet transfer mode phase
  let value := fun i => cellValue packet.previous .transverse i 1
  have retained : decoded packet.retained_transverse = mask (kept packet .transverse) value :=
    funext (captured_retained transfer mode phase .transverse)
  have tail : decoded packet.discarded_transverse = mask (lost packet .transverse) value :=
    funext (captured_discarded transfer mode phase .transverse)
  change spatial .transverse (mask (current packet .transverse) value) =
    spatial .transverse (decoded packet.retained_transverse) + spatial .transverse (decoded packet.discarded_transverse)
  rw [retained, tail]
  exact spatial_partition packet .transverse value

def cosineShape (i : Fin 8) (r : ℝ) : PhaseVector :=
  WithLp.toLp 2 ![(transversePotential i).profile.slope r, 0]

private theorem cosineShape_continuous (i : Fin 8) : Continuous (cosineShape i) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro phase
  fin_cases phase
  · exact Polynomial.continuous _
  · exact continuous_const

private theorem shape₀ (r : ℝ) : (transversePotential 0).profile.slope r = r := by
  change (realPolynomial (transversePotential 0).polynomial).derivative.eval r = r
  rw [realPolynomial, Polynomial.derivative_map, first_shapes.2.2]
  simp

private theorem shape₁ (r : ℝ) : (transversePotential 1).profile.slope r = r ^ 2 - r := by
  have derivative : (transversePotential 1).polynomial.derivative = Polynomial.X ^ 2 - Polynomial.X := by
    norm_num [transversePotential, doublePrimitiveProfile, doublePrimitive, legendreCoefficients,
      Fin.sum_univ_succ, Polynomial.derivative_sum, Polynomial.derivative_monomial,
      Polynomial.monomial_one_right_eq_X_pow, sub_eq_add_neg, add_comm]
  change (realPolynomial (transversePotential 1).polynomial).derivative.eval r = _
  rw [realPolynomial, Polynomial.derivative_map, derivative]
  simp

private theorem cross_moment : (∫ r in (0 : ℝ)..1, inner ℝ (cosineShape 0 r) (cosineShape 1 r)) = -1 / 12 := by
  have cross (r : ℝ) : inner ℝ (cosineShape 0 r) (cosineShape 1 r) = r ^ 3 - r ^ 2 := by
    simp [cosineShape, PiLp.inner_apply, Fin.sum_univ_two, shape₀, shape₁]
    ring
  simp_rw [cross]
  have cubic : Continuous (fun r : ℝ => r ^ 3) := continuous_id.pow 3
  have square : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  rw [intervalIntegral.integral_sub (cubic.intervalIntegrable _ _) (square.intervalIntegrable _ _)]
  norm_num [integral_pow]

private theorem tail_moment : phaseSquareIntegral (cosineShape 1) = 1 / 30 := by
  have square (r : ℝ) : ‖cosineShape 1 r‖ ^ 2 = r ^ 4 - 2 * r ^ 3 + r ^ 2 := by
    simp [cosineShape, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, shape₁, Real.norm_eq_abs, sq_abs]
    ring
  unfold phaseSquareIntegral
  simp_rw [square]
  have quartic : Continuous (fun r : ℝ => r ^ 4) := continuous_id.pow 4
  have cubic : Continuous (fun r : ℝ => 2 * r ^ 3) := (continuous_id.pow 3).const_mul _
  have quadratic : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  rw [intervalIntegral.integral_add ((quartic.sub cubic).intervalIntegrable _ _) (quadratic.intervalIntegrable _ _),
    intervalIntegral.integral_sub (quartic.intervalIntegrable _ _) (cubic.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  norm_num [integral_pow]

/-- Dropping the second basis coordinate in the `(1,0)` cosine mode admits both signs. -/
theorem prefix_change_opposite_signs (p : Parameters) :
    let retained := cosineShape 0
    let tail := cosineShape 1
    modeVerticalEnstrophy p 0 retained - modeVerticalEnstrophy p 0 (retained + tail) =
      p.physical.1.depth * p.fundamental ^ 4 / 15 ∧
    modeVerticalEnstrophy p 0 retained - modeVerticalEnstrophy p 0 (retained - tail) =
      -(p.physical.1.depth * p.fundamental ^ 4 / 10) ∧
    0 < p.physical.1.depth * p.fundamental ^ 4 := by
  dsimp only
  have plus := mode_prefix_change p 0 _ _ (cosineShape_continuous 0) (cosineShape_continuous 1)
  have minus := mode_prefix_change p 0 (cosineShape 0) (-cosineShape 1)
    (cosineShape_continuous 0) (cosineShape_continuous 1).neg
  have negInner : modeEnstrophyInner p 0 (cosineShape 0) (-cosineShape 1) =
      -modeEnstrophyInner p 0 (cosineShape 0) (cosineShape 1) := by
    unfold modeEnstrophyInner
    simp only [Pi.neg_apply, inner_neg_right, intervalIntegral.integral_neg, mul_neg]
  have negSquare : modeVerticalEnstrophy p 0 (-cosineShape 1) = modeVerticalEnstrophy p 0 (cosineShape 1) := by
    simp [modeVerticalEnstrophy, phaseSquareIntegral]
  simp only [negInner, negSquare, ← sub_eq_add_neg] at minus
  rw [plus, minus]
  refine ⟨?_, ?_, mul_pos p.physical.2.depth (pow_pos p.fundamental_pos _)⟩
  all_goals simp only [modeEnstrophyInner, modeVerticalEnstrophy, cross_moment, tail_moment, waveSquare_catalogue]
  all_goals norm_num
  all_goals ring

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.mode_prefix_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mode_prefix_change

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.captured_transverse_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_transverse_prefix

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.prefix_change_opposite_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_change_opposite_signs

end
end Navier.FreeSurfaceResponseVerticalEnstrophy
