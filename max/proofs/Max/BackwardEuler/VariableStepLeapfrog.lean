import Max.BackwardEuler.StaggeredLeapfrog

/-! # Synchronized leapfrog with changing timesteps

Both fields are stored at the time node. Each interval uses a magnetic half
kick, the full electric impulse, and a second magnetic half kick. A step is
paired with its own modified energy. Changing the next interval's step size
changes the modified energy assigned to the same final state.
-/

namespace Max.VariableStepLeapfrog

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open StaggeredLeapfrog (stiffness stiffness_apply)

variable {K E B : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup B] [Module K B]

def magneticHalf (curl : E →ₗ[K] B) (τ : K) (state : E × B) : B :=
  state.2 - (τ / 2) • curl state.1

/-- One synchronized interval with a signed electric impulse. -/
structure Step (mass : BilinForm K E) (magnetic : BilinForm K B) (curl : E →ₗ[K] B)
    (τ : K) (state next : E × B) (load : Dual K E) : Prop where
  ampere : ∀ w, mass (next.1 - state.1) w = τ * magnetic (magneticHalf curl τ state) (curl w) + load w
  faraday : next.2 = magneticHalf curl τ state - (τ / 2) • curl next.1

def Steps (mass : BilinForm K E) (magnetic : BilinForm K B) (curl : E →ₗ[K] B)
    (steps : ℕ → K) (state : ℕ → E × B) (load : ℕ → Dual K E) : Prop :=
  ∀ n, Step mass magnetic curl (steps n) (state n) (state (n + 1)) (load n)

/-- Twice the physical field energy. -/
def physicalEnergy (mass : BilinForm K E) (magnetic : BilinForm K B) (state : E × B) : K :=
  mass state.1 state.1 + magnetic state.2 state.2

/-- The step's modified quadratic energy in synchronized coordinates. -/
def energy (mass : BilinForm K E) (magnetic : BilinForm K B) (curl : E →ₗ[K] B)
    (τ : K) (state : E × B) : K :=
  physicalEnergy mass magnetic state - (τ / 2) ^ 2 * stiffness magnetic curl state.1 state.1

variable {mass : BilinForm K E} {magnetic : BilinForm K B} {curl : E →ₗ[K] B}
  {τ : K} {state next : E × B} {load : Dual K E}

private theorem energy_eq_staggered (magneticSymm : magnetic.IsSymm) (τ : K) (state : E × B) :
    energy mass magnetic curl τ state =
      mass state.1 state.1 + magnetic (magneticHalf curl τ state) (state.2 + (τ / 2) • curl state.1) := by
  simp only [energy, physicalEnergy, magneticHalf, stiffness_apply, BilinForm.sub_left,
    BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
    magneticSymm.eq (curl state.1) state.2]
  ring

variable [NeZero (2 : K)]

/-- At a fixed step size, the synchronized update has the staggered energy balance. -/
theorem energy_step (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm)
    (step : Step mass magnetic curl τ state next load) :
    energy mass magnetic curl τ next - energy mass magnetic curl τ state =
      load (next.1 + state.1) := by
  let previous := state.2 + (τ / 2) • curl state.1
  have advance : previous - τ • curl state.1 = magneticHalf curl τ state := by
    calc
      _ = previous - (τ / 2 + τ / 2) • curl state.1 := by rw [add_halves]
      _ = _ := by rw [add_smul]; dsimp [previous, magneticHalf]; abel
  have nextPrevious : next.2 + (τ / 2) • curl next.1 = magneticHalf curl τ state := by
    rw [step.faraday, sub_add_cancel]
  have nextHalf : magneticHalf curl τ next = (previous - τ • curl state.1) - τ • curl next.1 := by
    rw [advance, magneticHalf, step.faraday, sub_sub, ← add_smul, add_halves]
  have balance := StaggeredLeapfrog.energy_identity massSymm magneticSymm curl τ state.1 next.1
    previous (load (next.1 + state.1)) (by rw [advance]; exact step.ampere _)
  rw [energy_eq_staggered magneticSymm τ next, energy_eq_staggered magneticSymm τ state,
    nextPrevious, nextHalf, ← advance]
  exact balance

/-- The switch term uses the electric field at the shared final node. -/
theorem cross_step_energy (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm)
    (step : Step mass magnetic curl τ state next load) (τ' : K) :
    energy mass magnetic curl τ' next - energy mass magnetic curl τ state =
      load (next.1 + state.1) +
        ((τ / 2) ^ 2 - (τ' / 2) ^ 2) * stiffness magnetic curl next.1 next.1 := by
  have balance := energy_step massSymm magneticSymm step
  unfold energy at balance ⊢
  linear_combination balance

/-- The energy at a node is measured with the next interval's step size. -/
theorem energy_ledger (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm)
    {steps : ℕ → K} {states : ℕ → E × B} {loads : ℕ → Dual K E}
    (trajectory : Steps mass magnetic curl steps states loads) (N : ℕ) :
    energy mass magnetic curl (steps N) (states N) - energy mass magnetic curl (steps 0) (states 0) =
      ∑ n ∈ Finset.range N, (loads n ((states (n + 1)).1 + (states n).1) +
        ((steps n / 2) ^ 2 - (steps (n + 1) / 2) ^ 2) *
          stiffness magnetic curl (states (n + 1)).1 (states (n + 1)).1) := by
  rw [← Finset.sum_range_sub (fun n => energy mass magnetic curl (steps n) (states n)) N]
  exact Finset.sum_congr rfl fun n _ => cross_step_energy massSymm magneticSymm (trajectory n) _

end Max.VariableStepLeapfrog

/-- info: 'Max.VariableStepLeapfrog.energy_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VariableStepLeapfrog.energy_ledger
