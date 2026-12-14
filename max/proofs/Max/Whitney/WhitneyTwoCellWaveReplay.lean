import Max.BackwardEuler.VariableStepDefect
import Max.BackwardEuler.VariableStepStability
import Max.Whitney.WhitneyTwoCellWave

/-! # Two variable steps on the registered Whitney mesh

The first interval is exact. In the second, the two magnetic kick residuals
cancel and the raw Ampère residual is zero. The electric defect still
changes the synchronized magnetic endpoint.
-/

namespace Max.WhitneyTwoCellWaveReplay

set_option autoImplicit false

open LinearMap (BilinForm)
open StaggeredLeapfrog (stiffness)
open VariableStepLeapfrog (Step magneticHalf energy physicalEnergy)
open VariableStepDefect (Residuals residuals defectWork)
open WhitneyTwoCellWave

private def mode : EdgeField := ![1, -1, -1]
private def curlMode : MagneticField := curlMap mode

private def modal (electric magnetic : ℚ) : EdgeField × MagneticField :=
  (electric • mode, magnetic • curlMode)

private theorem mode_weak (w : EdgeField) :
    magneticMass curlMode (curlMap w) = 48 * edgeMass mode w := by
  change stiffness magneticMass curlMap mode w = _
  rw [stiffness_apply, edgeMass_apply]
  norm_num [show mode 0 = 1 by rfl, show mode 1 = -1 by rfl, show mode 2 = -1 by rfl]
  ring

private theorem mode_mass : edgeMass mode mode = 1 / 6 := by
  rw [edgeMass_apply]
  norm_num [show mode 0 = 1 by rfl, show mode 1 = -1 by rfl, show mode 2 = -1 by rfl]

private theorem curl_mode_mass : magneticMass curlMode curlMode = 8 := by
  change magneticMass curlMode (curlMap mode) = _
  rw [mode_weak, mode_mass]
  norm_num

private theorem stiffness_modal (a : ℚ) : stiffness magneticMass curlMap (a • mode) (a • mode) = 8 * a ^ 2 := by
  change magneticMass (curlMap (a • mode)) (curlMap (a • mode)) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show curlMap mode = curlMode from rfl, curl_mode_mass]
  ring

private theorem half_modal (τ a b : ℚ) : magneticHalf curlMap τ (modal a b) =
    (b - (τ / 2) * a) • curlMode := by
  simp only [magneticHalf, modal, map_smul, smul_smul, sub_smul, curlMode]

private theorem modal_step (τ a b : ℚ) :
    let half := b - (τ / 2) * a
    let next := a + τ * 48 * half
    Step edgeMass magneticMass curlMap τ (modal a b) (modal next (half - (τ / 2) * next)) 0 := by
  constructor
  · intro w
    rw [half_modal]
    simp only [modal, ← sub_smul, BilinForm.smul_left, mode_weak, LinearMap.zero_apply, add_zero]
    ring
  · rw [half_modal]
    simp only [modal, map_smul, smul_smul, sub_smul, curlMode]

private theorem modal_residuals (τ a b a' b' h : ℚ) :
    residuals edgeMass magneticMass curlMap τ (modal a b) (modal a' b') (h • curlMode) 0 =
      ⟨(h - b + (τ / 2) * a) • curlMode, (a' - a - τ * 48 * h) • edgeMass mode,
        (b' - h + (τ / 2) * a') • curlMode⟩ := by
  unfold residuals
  congr 1
  · rw [half_modal, ← sub_smul]
    congr 1
    ring
  · ext w
    simp only [modal, ← sub_smul, BilinForm.smul_left, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, mode_weak]
    ring
  · simp only [modal, map_smul, smul_smul, ← sub_smul, curlMode]
    congr 1
    ring

private def steps : ℕ → ℚ
  | 1 => 1 / 4
  | _ => 1 / 8

/-- Step size of the second submitted interval. -/
def secondStepSize : ℚ := steps 1

private def states : ℕ → EdgeField × MagneticField
  | 0 => modal 1 0
  | 1 => modal (5 / 8) (-13 / 128)
  | _ + 2 => modal (-23 / 16) 0

private def halves : ℕ → MagneticField
  | 0 => (-1 / 16 : ℚ) • curlMode
  | 1 => (-11 / 64 : ℚ) • curlMode
  | _ + 2 => 0

private def stepResiduals (n : ℕ) : Residuals ℚ EdgeField MagneticField :=
  residuals edgeMass magneticMass curlMap (steps n) (states n) (states (n + 1)) (halves n) 0

theorem step_cfl (n : ℕ) : VariableStepStability.CFL edgeMass magneticMass curlMap (steps n) (1 / 4) := by
  apply VariableStepStability.cfl_of_stiffness_bound edgeMass_isPosSemidef stiffness_le_mass
  cases n with
  | zero => norm_num [steps]
  | succ n => cases n <;> norm_num [steps]

theorem first_interval_exact : Step edgeMass magneticMass curlMap (steps 0) (states 0) (states 1) 0 := by
  have step := modal_step (1 / 8) 1 0
  norm_num at step
  simpa [steps, states, neg_div] using step

private theorem first_residuals : stepResiduals 0 = ⟨0, 0, 0⟩ := by
  dsimp only [stepResiduals, steps, states, halves]
  rw [modal_residuals]
  norm_num

theorem second_residuals : stepResiduals 1 = ⟨(1 / 128 : ℚ) • curlMode, 0, (-1 / 128 : ℚ) • curlMode⟩ := by
  dsimp only [stepResiduals, steps, states, halves]
  rw [modal_residuals]
  norm_num

private theorem second_coupled_ampere : (stepResiduals 1).coupledAmpere magneticMass curlMap (steps 1) =
    (3 / 32 : ℚ) • edgeMass mode := by
  rw [second_residuals]
  ext w
  simp only [steps, Residuals.coupledAmpere, LinearMap.comp_apply, LinearMap.smul_apply,
    BilinForm.smul_left, zero_add, smul_eq_mul, mode_weak]
  ring

private theorem second_net_kick : (stepResiduals 1).netKick = 0 := by
  rw [second_residuals]
  simp only [Residuals.netKick, ← add_smul]
  norm_num

private def exactSecond := modal (-49 / 32) (3 / 256)

theorem second_comparator_exact : Step edgeMass magneticMass curlMap (steps 1) (states 1) exactSecond 0 := by
  have step := modal_step (1 / 4) (5 / 8) (-13 / 128)
  norm_num at step
  simpa [steps, states, exactSecond, neg_div] using step

/-- The coupled defect is nonzero with zero raw Ampère and zero net kick. -/
theorem certified_state_defect :
    ((states 2).1 - exactSecond.1, (states 2).2 - exactSecond.2) = modal (3 / 32) (-3 / 256) := by
  have defect := VariableStepDefect.state_defect_eq second_comparator_exact solveMass solveMass_leftInverse
    (states 2) (halves 1)
  change _ = (solveMass ((stepResiduals 1).coupledAmpere magneticMass curlMap (steps 1)),
    (stepResiduals 1).netKick - (steps 1 / 2) •
      curlMap (solveMass ((stepResiduals 1).coupledAmpere magneticMass curlMap (steps 1)))) at defect
  have solved : solveMass ((3 / 32 : ℚ) • edgeMass mode) = (3 / 32 : ℚ) • mode := by
    rw [← map_smul]
    exact solveMass_leftInverse _
  rw [second_coupled_ampere, second_net_kick, solved] at defect
  norm_num [modal, steps, map_smul, smul_smul, ← neg_smul, curlMode] at defect ⊢
  exact defect

theorem certified_defect_energy : physicalEnergy edgeMass magneticMass
    ((states 2).1 - exactSecond.1, (states 2).2 - exactSecond.2) = 21 / 8192 := by
  rw [certified_state_defect]
  simp only [physicalEnergy, modal, BilinForm.smul_left, BilinForm.smul_right, mode_mass, curl_mode_mass]
  norm_num

/-- A final kick residual alone contributes signed magnetic work. -/
theorem uncanceled_magnetic_work :
    let next := modal (-49 / 32) 0
    let r := residuals edgeMass magneticMass curlMap (steps 1) (states 1) next ((-23 / 128 : ℚ) • curlMode) 0
    defectWork magneticMass curlMap (steps 1) (states 1) next r = -9 / 8192 := by
  have raw : residuals edgeMass magneticMass curlMap (steps 1) (states 1) (modal (-49 / 32) 0)
      ((-23 / 128 : ℚ) • curlMode) 0 = ⟨0, 0, (-3 / 256 : ℚ) • curlMode⟩ := by
    dsimp only [steps, states]
    rw [modal_residuals]
    norm_num
  dsimp only
  rw [raw]
  norm_num [defectWork, Residuals.coupledAmpere, Residuals.netKick, modal, ← neg_smul,
    BilinForm.smul_left, BilinForm.smul_right, curl_mode_mass]

private def residualWork (n : ℕ) : ℚ :=
  defectWork magneticMass curlMap (steps n) (states n) (states (n + 1)) (stepResiduals n)

private def switchWork (n : ℕ) : ℚ :=
  ((steps n / 2) ^ 2 - (steps (n + 1) / 2) ^ 2) *
    stiffness magneticMass curlMap (states (n + 1)).1 (states (n + 1)).1

theorem ledger_terms :
    residualWork 0 = 0 ∧ switchWork 0 = -75 / 2048 ∧
      residualWork 1 = -13 / 1024 ∧ switchWork 1 = 1587 / 8192 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [residualWork, first_residuals, defectWork, Residuals.coupledAmpere, Residuals.netKick]
  · dsimp only [switchWork, steps, states, modal]
    rw [stiffness_modal]
    norm_num
  · rw [residualWork, defectWork, second_coupled_ampere, second_net_kick]
    simp only [states, modal, ← add_smul, LinearMap.smul_apply, BilinForm.smul_right, mode_mass,
      map_zero, LinearMap.zero_apply, add_zero]
    norm_num
  · dsimp only [switchWork, steps, states, modal]
    rw [stiffness_modal]
    norm_num

theorem replay_ledger :
    energy edgeMass magneticMass curlMap (steps 2) (states 2) -
      energy edgeMass magneticMass curlMap (steps 0) (states 0) = 1183 / 8192 := by
  have ledger := VariableStepDefect.energy_ledger (curl := curlMap) edgeMass_isPosSemidef.isSymm
    magneticMass_isPosSemidef.isSymm steps states halves 0 2
  simp only [Pi.zero_apply, LinearMap.zero_apply, zero_add] at ledger
  change _ = (∑ n ∈ Finset.range 2, (residualWork n + switchWork n)) at ledger
  obtain ⟨defect₀, switch₀, defect₁, switch₁⟩ := ledger_terms
  rw [Finset.sum_range_succ, Finset.sum_range_one, defect₀, switch₀, defect₁, switch₁] at ledger
  norm_num at ledger
  exact ledger

end Max.WhitneyTwoCellWaveReplay

/-- info: 'Max.WhitneyTwoCellWaveReplay.certified_defect_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTwoCellWaveReplay.certified_defect_energy

/-- info: 'Max.WhitneyTwoCellWaveReplay.replay_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTwoCellWaveReplay.replay_ledger
