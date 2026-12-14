import Max.BackwardEuler.LeapfrogNeutralContact
import Max.BackwardEuler.VariableStepDefect
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Synchronized electric and magnetic amplitudes for one mass-orthonormal curl mode. -/

namespace Max.LeapfrogModalStep

set_option autoImplicit false

open scoped Matrix

noncomputable section

abbrev ModalState := EuclideanSpace ℝ (Fin 2)

/-- Chronological half kick, drift, half kick at normalized step size `τ = h * s`. -/
def modalStep (τ : ℝ) : ModalState →ₗ[ℝ] ModalState :=
  Matrix.toLpLin 2 2 (LeapfrogNeutralContact.step τ 1)

theorem modalStep_eq_word_step (s h : ℝ) :
    modalStep (h * s) = Matrix.toLpLin 2 2 (LeapfrogNeutralContact.step h s) := by
  have hk : h * s / 2 = (h / 2) * s := by ring
  simp only [modalStep, LeapfrogNeutralContact.step, LeapfrogNeutralContact.kick,
    LeapfrogNeutralContact.drift, hk, mul_one]

private theorem apply_matrix (a : LeapfrogNeutralContact.Mat) (z : ModalState) (i : Fin 2) :
    (Matrix.toLpLin 2 2 a z) i = (a *ᵥ WithLp.ofLp z) i :=
  rfl

theorem modalStep_coords (τ : ℝ) (z : ModalState) :
    (modalStep τ z) 0 = (1 - τ ^ 2 / 2) * z 0 + τ * z 1 ∧
      (modalStep τ z) 1 = -τ * (1 - τ ^ 2 / 4) * z 0 + (1 - τ ^ 2 / 2) * z 1 := by
  constructor <;>
    simp [modalStep, LeapfrogNeutralContact.step, LeapfrogNeutralContact.kick,
      LeapfrogNeutralContact.drift, apply_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp

/-- The modal operator implements the existing same-node leapfrog equations. -/
theorem modalStep_is_step (s h : ℝ) (z : ModalState) :
    VariableStepLeapfrog.Step (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)
      (s • LinearMap.id) h (z 0, z 1) ((modalStep (h * s) z) 0, (modalStep (h * s) z) 1) 0 := by
  obtain ⟨he, hb⟩ := modalStep_coords (h * s) z
  constructor
  · intro w
    simp [he, VariableStepLeapfrog.magneticHalf]
    ring
  · simp [he, hb, VariableStepLeapfrog.magneticHalf]
    ring

/-- The residual conversion supplies the state injected at a modal arrival vertex. -/
theorem modal_state_defect (s h : ℝ) (z next : ModalState) (half : ℝ) :
    let r := VariableStepDefect.residuals (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)
      (s • LinearMap.id) h (z 0, z 1) (next 0, next 1) half 0
    let d := next - modalStep (h * s) z
    d 0 = r.coupledAmpere (LinearMap.mul ℝ ℝ) (s • LinearMap.id) h 1 ∧
      d 1 = r.netKick - (h / 2) * (s * d 0) := by
  obtain ⟨he, hb⟩ := VariableStepDefect.state_defect (modalStep_is_step s h z) (next 0, next 1) half
  constructor
  · simpa using congrArg (fun f : Module.Dual ℝ ℝ => f 1) he
  · simpa using hb

end

end Max.LeapfrogModalStep

/-- info: 'Max.LeapfrogModalStep.modal_state_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogModalStep.modal_state_defect
