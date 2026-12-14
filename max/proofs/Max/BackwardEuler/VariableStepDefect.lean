import Max.BackwardEuler.VariableStepLeapfrog

/-! # Coupled defects of a synchronized step

Ampère uses the submitted magnetic half-step. The second kick uses the
submitted electric endpoint. The coupled defect keeps both dependencies.
-/

namespace Max.VariableStepDefect

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open StaggeredLeapfrog (stiffness)
open VariableStepLeapfrog (Step magneticHalf energy cross_step_energy)

structure Residuals (K E B : Type*) [Field K] [AddCommGroup E] [Module K E] where
  firstKick : B
  ampere : Dual K E
  secondKick : B

variable {K E B : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup B] [Module K B]

/-- Residuals evaluate each equation at the submitted values it uses. -/
def residuals (mass : BilinForm K E) (magnetic : BilinForm K B) (curl : E →ₗ[K] B) (τ : K)
    (state next : E × B) (half : B) (load : Dual K E) : Residuals K E B where
  firstKick := half - magneticHalf curl τ state
  ampere := mass (next.1 - state.1) - τ • (magnetic half).comp curl - load
  secondKick := next.2 - (half - (τ / 2) • curl next.1)

/-- The electric residual after replacing the submitted half-step with its exact value. -/
def Residuals.coupledAmpere (r : Residuals K E B) (magnetic : BilinForm K B)
    (curl : E →ₗ[K] B) (τ : K) : Dual K E :=
  r.ampere + τ • (magnetic r.firstKick).comp curl

def Residuals.netKick (r : Residuals K E B) : B := r.firstKick + r.secondKick

variable {mass : BilinForm K E} {magnetic : BilinForm K B} {curl : E →ₗ[K] B} {τ : K}
  {state exactNext : E × B} {load : Dual K E}

private theorem step_with_residuals (next : E × B) (half : B) :
    let r := residuals mass magnetic curl τ state next half load
    Step mass magnetic curl τ state (next.1, next.2 - r.netKick)
      (load + r.coupledAmpere magnetic curl τ) := by
  constructor
  · intro w
    simp only [residuals, Residuals.coupledAmpere, map_sub, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  · simp only [residuals, Residuals.netKick]
    abel

/-- Both defects compare to the exact step from the submitted starting state. -/
theorem state_defect (step : Step mass magnetic curl τ state exactNext load)
    (next : E × B) (half : B) :
    let r := residuals mass magnetic curl τ state next half load
    mass (next.1 - exactNext.1) = r.coupledAmpere magnetic curl τ ∧
      next.2 - exactNext.2 = r.netKick - (τ / 2) • curl (next.1 - exactNext.1) := by
  let r := residuals mass magnetic curl τ state next half load
  have corrected : Step mass magnetic curl τ state (next.1, next.2 - r.netKick)
      (load + r.coupledAmpere magnetic curl τ) := step_with_residuals next half
  refine ⟨?_, ?_⟩
  · ext w
    have actual := step.ampere w
    have trial := corrected.ampere w
    simp only [map_sub, LinearMap.sub_apply, LinearMap.add_apply] at actual trial ⊢
    linear_combination trial - actual
  · have trial := corrected.faraday
    change next.2 - r.netKick = magneticHalf curl τ state - (τ / 2) • curl next.1 at trial
    calc
      next.2 - exactNext.2 = r.netKick + (next.2 - r.netKick) - exactNext.2 := by abel
      _ = _ := by rw [trial, step.faraday, map_sub, smul_sub]; abel

/-- A certified mass solve recovers the electric defect, which also enters the final kick. -/
theorem state_defect_eq (step : Step mass magnetic curl τ state exactNext load)
    (solve : Dual K E → E) (solves : Function.LeftInverse solve mass) (next : E × B) (half : B) :
    let r := residuals mass magnetic curl τ state next half load
    let electric := solve (r.coupledAmpere magnetic curl τ)
    (next.1 - exactNext.1, next.2 - exactNext.2) =
      (electric, r.netKick - (τ / 2) • curl electric) := by
  obtain ⟨electric, magneticDefect⟩ := state_defect step next half
  have solved := (solves _).symm.trans (congrArg solve electric)
  exact Prod.ext solved (magneticDefect.trans (by rw [solved]))

/-- Signed work of the coupled Ampère residual and the net magnetic residual. -/
def defectWork (magnetic : BilinForm K B) (curl : E →ₗ[K] B) (τ : K) (state next : E × B)
    (r : Residuals K E B) : K :=
  r.coupledAmpere magnetic curl τ (next.1 + state.1) +
    magnetic r.netKick (next.2 + (next.2 - r.netKick))

variable [NeZero (2 : K)]

/-- The candidate ledger adds exact residual work at the submitted endpoint. -/
theorem cross_step_energy_with_defect (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm)
    (τ τ' : K) (state next : E × B) (half : B) (load : Dual K E) :
    energy mass magnetic curl τ' next - energy mass magnetic curl τ state =
      load (next.1 + state.1) + defectWork magnetic curl τ state next
        (residuals mass magnetic curl τ state next half load) +
        ((τ / 2) ^ 2 - (τ' / 2) ^ 2) * stiffness magnetic curl next.1 next.1 := by
  let r := residuals mass magnetic curl τ state next half load
  let corrected := (next.1, next.2 - r.netKick)
  have step : Step mass magnetic curl τ state corrected (load + r.coupledAmpere magnetic curl τ) :=
    step_with_residuals next half
  have balance := cross_step_energy massSymm magneticSymm step τ'
  have correction : energy mass magnetic curl τ' next - energy mass magnetic curl τ' corrected =
      magnetic r.netKick (next.2 + (next.2 - r.netKick)) := by
    simp only [energy, VariableStepLeapfrog.physicalEnergy, corrected, BilinForm.sub_left,
      BilinForm.sub_right, BilinForm.add_right, magneticSymm.eq next.2 r.netKick]
    ring
  change _ = load (next.1 + state.1) + defectWork magnetic curl τ state next r + _
  simp only [corrected, LinearMap.add_apply] at balance
  unfold defectWork
  linear_combination balance + correction

theorem energy_ledger (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm)
    (steps : ℕ → K) (states : ℕ → E × B) (halves : ℕ → B) (loads : ℕ → Dual K E) (N : ℕ) :
    energy mass magnetic curl (steps N) (states N) - energy mass magnetic curl (steps 0) (states 0) =
      ∑ n ∈ Finset.range N, (loads n ((states (n + 1)).1 + (states n).1) +
        defectWork magnetic curl (steps n) (states n) (states (n + 1))
          (residuals mass magnetic curl (steps n) (states n) (states (n + 1)) (halves n) (loads n)) +
        ((steps n / 2) ^ 2 - (steps (n + 1) / 2) ^ 2) *
          stiffness magnetic curl (states (n + 1)).1 (states (n + 1)).1) := by
  rw [← Finset.sum_range_sub (fun n => energy mass magnetic curl (steps n) (states n)) N]
  exact Finset.sum_congr rfl fun n _ =>
    cross_step_energy_with_defect massSymm magneticSymm _ _ _ _ _ _

end Max.VariableStepDefect

/-- info: 'Max.VariableStepDefect.state_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VariableStepDefect.state_defect_eq

/-- info: 'Max.VariableStepDefect.energy_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VariableStepDefect.energy_ledger
