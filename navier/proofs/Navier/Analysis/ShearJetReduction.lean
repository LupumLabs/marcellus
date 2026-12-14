import Navier.Analysis.ShearValueJet
import Navier.Analysis.ShearJetReductionAlgebra
import Navier.Analysis.ShearJetReductionDuality

/-!
# Reduction of the optimal correction to two unnormalized responses

Only the first forward and adjoint interactions enter the formula.
The half-turn fixes the free field and negates the quadratic response.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

theorem detector_quadratic_zero (hT : T ∈ Icc (0.598 : ℝ) 0.7) :
    let P := seed hT
    let f := P.free P.p
    detectorCLM hT (interaction hT false f f) = 0 := by
  intro P f
  have hf : halfTurn f = f := by
    have hn : 0 < ‖P.trace P.p‖ := by linarith [P.energy]
    apply smul_right_injective _ (inv_ne_zero hn.ne')
    dsimp only
    rw [← map_smul]
    change halfTurn ((seed hT).launch (seed hT).p) = (seed hT).launch (seed hT).p
    rw [← turn_launch, turn_seed]
  have eq := congrArg (detectorCLM hT) (turn_interaction hT false f f)
  rw [hf, map_neg, detectorCLM_apply, detectorCLM_apply, halfTurn_reading] at eq
  rw [detectorCLM_apply]
  linarith only [eq]

theorem correction_reduction (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7) :
    let hT := Ioo_subset_Icc_self ht
    let P := seed hT
    let f := P.free P.p
    let g := interaction hT false f f
    let v := interaction hT true f P.p
    correction T = (2 * (∫ s in (0 : ℝ)..T, jetPair hT f g P.p s + jetPair hT g f P.p s) +
      ‖P.trace v‖^2) / G T := by
  intro hT
  dsimp only
  let P := seed hT
  have free (z) : detectorCLM hT (P.free z) = ⟪P.trace z, P.trace P.p⟫_ℝ := by
    rw [detectorCLM_apply]
    exact free_detector hT z
  have energy : ‖P.trace P.p‖^2 = G T := by
    change ‖readout _ (detectorPath hT)‖^2 = _
    rw [readout_sq, detectorPath_energy, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have odd := detector_quadratic_zero hT
  dsimp only at odd
  have red := amplitudeCoeff_reduction (seed hT) (interaction hT false) (interaction hT true)
    (detectorCLM hT) free (detector_adjoint hT) odd
  dsimp only at red
  rw [energy, detector_pair] at red
  exact (correction_formula checks ht).trans red

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.detector_quadratic_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.detector_quadratic_zero

/-- info: 'Navier.Shear.Nonlinear.Fourier.correction_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.correction_reduction
