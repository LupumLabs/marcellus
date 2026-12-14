import Navier.FreeSurfaceResponse.Readout

/-! Vertical curl and its depth integral for the finite response catalogue. -/

namespace Navier.FreeSurfaceResponseVerticalEnstrophy

open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open FreeSurfaceHorizontalRealization
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Profiles := Fin 3 → ℝ → PhaseVector

/-- A Cartesian velocity component in metre coordinates, at normalized depth `r`. -/
def horizontalVelocity (p : Parameters) (w b : Profiles) (r : ℝ) (axis : Fin 2)
    (x : Horizontal) : ℝ :=
  physicalHeight p (fun mode => horizontalCoefficient p (responseBand.frequency mode)
    (w mode r) (b mode r) axis) x

/-- The vertical component of the spatial curl, with derivatives taken in metres. -/
def verticalCurl (p : Parameters) (w b : Profiles) (r : ℝ) (x : Horizontal) : ℝ :=
  deriv (fun t : ℝ => horizontalVelocity p w b r 1 (x + t • ![1, 0])) 0 -
    deriv (fun t : ℝ => horizontalVelocity p w b r 0 (x + t • ![0, 1])) 0

def curlCoefficient (p : Parameters) (k : Frequency) (w b : PhaseVector) : PhaseVector :=
  wave p k 0 • phaseTurn (horizontalCoefficient p k w b 1) -
    wave p k 1 • phaseTurn (horizontalCoefficient p k w b 0)

theorem curlCoefficient_eq (p : Parameters) (k : Frequency) (w b : PhaseVector) :
    curlCoefficient p k w b = p.waveSquare k • phaseTurn b := by
  apply PiLp.ext
  intro phase
  fin_cases phase <;>
    simp [curlCoefficient, horizontalCoefficient, perpendicular, phaseTurn_apply,
      Parameters.waveSquare, wave, FreeSurfaceModeFamily.waveSquare] <;> ring

theorem transverse_cartesian_square (p : Parameters) (k : Frequency) (b : PhaseVector) :
    (∑ axis, ‖horizontalCoefficient p k 0 b axis‖ ^ 2) = p.waveSquare k * ‖b‖ ^ 2 := by
  simp [horizontalCoefficient, perpendicular, Fin.sum_univ_two, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, wave]
  ring

private theorem physicalHeight_derivative (p : Parameters) (a : Fin 3 → PhaseVector)
    (x : Horizontal) (axis : Fin 2) :
    HasDerivAt (fun t : ℝ => physicalHeight p a (x + t • Pi.single axis 1))
      (physicalHeight p (fun mode => wave p (responseBand.frequency mode) axis • phaseTurn (a mode)) x) 0 := by
  have derivative := bandHeight_hasDerivAt responseBand a (p.fundamental • Pi.single axis 1)
    (p.fundamental • x)
  rw [bandSlope_eq_height] at derivative
  convert derivative using 1
  · funext t
    simp only [physicalHeight, smul_add, smul_smul, mul_comm]
  · apply congrArg (fun a => bandHeight responseBand a (p.fundamental • x))
    funext mode
    rw [slopeCoefficients, phaseTurn_eq_rotate]
    congr 1
    fin_cases axis <;> simp [directionFactor, angle, wave, mul_comm]

theorem verticalCurl_eq (p : Parameters) (w b : Profiles) (r : ℝ) (x : Horizontal) :
    verticalCurl p w b r x = physicalHeight p
      (fun mode => p.waveSquare (responseBand.frequency mode) • phaseTurn (b mode r)) x := by
  have dx : Pi.single (0 : Fin 2) (1 : ℝ) = ![1, 0] := by
    funext i; fin_cases i <;> simp
  have dy : Pi.single (1 : Fin 2) (1 : ℝ) = ![0, 1] := by
    funext i; fin_cases i <;> simp
  unfold verticalCurl horizontalVelocity
  rw [← dx, ← dy, (physicalHeight_derivative _ _ _ _).deriv,
    (physicalHeight_derivative _ _ _ _).deriv]
  have difference (a c : Fin 3 → PhaseVector) :
      physicalHeight p a x - physicalHeight p c x = physicalHeight p (a - c) x := by
    simp [physicalHeight, bandHeight, height, inner_sub_right, Finset.sum_sub_distrib]
  rw [difference]
  apply congrArg (fun a => physicalHeight p a x)
  funext mode
  exact curlCoefficient_eq p (responseBand.frequency mode) (w mode r) (b mode r)

/-- Each horizontal mode contributes its own square after averaging over the patch. -/
theorem verticalCurl_mean_square (p : Parameters) (w b : Profiles) (r : ℝ) :
    normalizedMean p (fun x => verticalCurl p w b r x ^ 2) =
      ∑ mode, p.waveSquare (responseBand.frequency mode) ^ 2 * ‖b mode r‖ ^ 2 := by
  simp_rw [verticalCurl_eq, physicalHeight_mean_square, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, phaseTurn_norm]

theorem transverseVelocity_mean_square (p : Parameters) (b : Profiles) (r : ℝ) :
    (∑ axis, normalizedMean p (fun x => horizontalVelocity p 0 b r axis x ^ 2)) =
      ∑ mode, p.waveSquare (responseBand.frequency mode) * ‖b mode r‖ ^ 2 := by
  simp only [horizontalVelocity, Pi.zero_apply, physicalHeight_mean_square]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => transverse_cartesian_square _ _ _)

theorem depth_integral_metres (p : Parameters) (f : ℝ → ℝ) :
    (∫ z in -p.physical.1.depth..(0 : ℝ),
      f ((z + p.physical.1.depth) / p.physical.1.depth)) =
      p.physical.1.depth * ∫ r in (0 : ℝ)..1, f r := by
  rw [intervalIntegral.integral_comp_add_right (f := fun z => f (z / p.physical.1.depth))]
  simp only [neg_add_cancel, zero_add]
  rw [intervalIntegral.integral_comp_div _ p.physical.2.depth.ne']
  simp [p.physical.2.depth.ne']

/-- Area-mean vertical enstrophy integrated from the bed to the reference surface. -/
def verticalEnstrophy (p : Parameters) (w b : Profiles) : ℝ :=
  (1 / 2) * ∫ z in -p.physical.1.depth..(0 : ℝ),
    normalizedMean p (fun x => verticalCurl p w b ((z + p.physical.1.depth) / p.physical.1.depth) x ^ 2)

/-- Area-mean depth-integrated kinetic energy in the transverse sector. -/
def transverseKinetic (p : Parameters) (b : Profiles) : ℝ :=
  (p.physical.1.density / 2) * ∫ z in -p.physical.1.depth..(0 : ℝ), ∑ axis,
    normalizedMean p (fun x =>
      horizontalVelocity p 0 b ((z + p.physical.1.depth) / p.physical.1.depth) axis x ^ 2)

def phaseSquareIntegral (b : ℝ → PhaseVector) : ℝ := ∫ r in (0 : ℝ)..1, ‖b r‖ ^ 2

def modeTransverseKinetic (p : Parameters) (mode : Fin 3) (b : ℝ → PhaseVector) : ℝ :=
  p.physical.1.density * p.physical.1.depth / 2 *
    p.waveSquare (responseBand.frequency mode) * phaseSquareIntegral b

def modeVerticalEnstrophy (p : Parameters) (mode : Fin 3) (b : ℝ → PhaseVector) : ℝ :=
  p.physical.1.depth / 2 * p.waveSquare (responseBand.frequency mode) ^ 2 * phaseSquareIntegral b

theorem modeVerticalEnstrophy_eq (p : Parameters) (mode : Fin 3) (b : ℝ → PhaseVector) :
    modeVerticalEnstrophy p mode b =
      p.waveSquare (responseBand.frequency mode) * modeTransverseKinetic p mode b / p.physical.1.density := by
  unfold modeVerticalEnstrophy modeTransverseKinetic
  field_simp [p.physical.2.density.ne']

theorem verticalEnstrophy_sum (p : Parameters) (w b : Profiles) (continuous : ∀ mode, Continuous (b mode)) :
    verticalEnstrophy p w b = ∑ mode, modeVerticalEnstrophy p mode (b mode) := by
  unfold verticalEnstrophy
  simp_rw [verticalCurl_mean_square]
  rw [depth_integral_metres p (fun r => ∑ mode,
    p.waveSquare (responseBand.frequency mode) ^ 2 * ‖b mode r‖ ^ 2),
    intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mode _
    rw [intervalIntegral.integral_const_mul]
    unfold modeVerticalEnstrophy phaseSquareIntegral
    ring
  · intro mode _
    exact (((continuous mode).norm.pow 2).const_mul _).intervalIntegrable _ _

theorem transverseKinetic_sum (p : Parameters) (b : Profiles) (continuous : ∀ mode, Continuous (b mode)) :
    transverseKinetic p b = ∑ mode, modeTransverseKinetic p mode (b mode) := by
  unfold transverseKinetic
  simp_rw [transverseVelocity_mean_square]
  rw [depth_integral_metres p (fun r => ∑ mode,
    p.waveSquare (responseBand.frequency mode) * ‖b mode r‖ ^ 2),
    intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mode _
    rw [intervalIntegral.integral_const_mul]
    unfold modeTransverseKinetic phaseSquareIntegral
    ring
  · intro mode _
    exact (((continuous mode).norm.pow 2).const_mul _).intervalIntegrable _ _

/-- The modal accounts are the same integrals after retaining one horizontal mode. -/
theorem isolated_mode_energies (p : Parameters) (w : Profiles) (mode : Fin 3) (b : ℝ → PhaseVector)
    (continuous : Continuous b) :
    let isolated : Profiles := fun j => if j = mode then b else 0
    verticalEnstrophy p w isolated = modeVerticalEnstrophy p mode b ∧
      transverseKinetic p isolated = modeTransverseKinetic p mode b := by
  let isolated : Profiles := fun j => if j = mode then b else 0
  change verticalEnstrophy p w isolated = _ ∧ transverseKinetic p isolated = _
  have regular (j : Fin 3) : Continuous (isolated j) := by
    by_cases selected : j = mode
    · simpa [isolated, selected] using continuous
    · simp only [isolated, if_neg selected]
      exact (continuous_const : Continuous (fun _ : ℝ => (0 : PhaseVector)))
  rw [verticalEnstrophy_sum p w isolated regular, transverseKinetic_sum p isolated regular]
  have enstrophy (j : Fin 3) : modeVerticalEnstrophy p j (isolated j) =
      if j = mode then modeVerticalEnstrophy p mode b else 0 := by
    by_cases selected : j = mode
    · simp [isolated, selected]
    · simp [isolated, selected, modeVerticalEnstrophy, phaseSquareIntegral]
  have kinetic (j : Fin 3) : modeTransverseKinetic p j (isolated j) =
      if j = mode then modeTransverseKinetic p mode b else 0 := by
    by_cases selected : j = mode
    · simp [isolated, selected]
    · simp [isolated, selected, modeTransverseKinetic, phaseSquareIntegral]
  simp [enstrophy, kinetic]

theorem verticalEnstrophy_eq_weighted_sum (p : Parameters) (w b : Profiles)
    (continuous : ∀ mode, Continuous (b mode)) :
    verticalEnstrophy p w b = ∑ mode,
      p.waveSquare (responseBand.frequency mode) * modeTransverseKinetic p mode (b mode) / p.physical.1.density := by
  rw [verticalEnstrophy_sum p w b continuous]
  exact Finset.sum_congr rfl (fun _ _ => modeVerticalEnstrophy_eq _ _ _)

end
end Navier.FreeSurfaceResponseVerticalEnstrophy
