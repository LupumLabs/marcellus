import Max.BackwardEuler.VariableStepStability

/-! Exact rational controls for the switch debit and frozen-step CFL. -/

namespace Max.VariableStepLeapfrog

set_option autoImplicit false

open LeapfrogEnergy.Marginal (unit unit_apply)
open StaggeredLeapfrog (stiffness stiffness_apply)
open VariableStepStability (CFL energy_bounds stepDecrease)

private abbrev curl : ℚ →ₗ[ℚ] ℚ := LinearMap.id

private theorem unit_psd : unit.IsPosSemidef :=
  ⟨⟨mul_comm⟩, ⟨mul_self_nonneg⟩⟩

/-- The negative impulse and the switch to a larger step both debit the modified energy. -/
theorem loaded_switch_debit :
    Step unit unit curl 1 (1, 0) (-1 / 2, -1 / 4) (-LinearMap.id) ∧
      energy unit unit curl (7 / 4) (-1 / 2, -1 / 4) - energy unit unit curl 1 (1, 0) =
        -1 / 2 - 33 / 256 := by
  have step : Step unit unit curl 1 (1, 0) (-1 / 2, -1 / 4) (-LinearMap.id) := by
    constructor
    · intro w
      norm_num [unit_apply, magneticHalf, smul_eq_mul]
      ring
    · norm_num [magneticHalf, smul_eq_mul]
  refine ⟨step, ?_⟩
  rw [cross_step_energy unit_psd.isSymm unit_psd.isSymm step]
  norm_num [stiffness_apply, unit_apply]

namespace Alternating

private def update (τ : ℚ) (state : ℚ × ℚ) : ℚ × ℚ :=
  let half := magneticHalf curl τ state
  let electric := state.1 + τ * half
  (electric, half - (τ / 2) * electric)

private theorem update_valid (τ : ℚ) (state : ℚ × ℚ) :
    Step unit unit curl τ state (update τ state) 0 := by
  constructor
  · intro w
    simp [update, unit_apply, mul_assoc]
  · rfl

private theorem update_eq (τ : ℚ) (state : ℚ × ℚ) :
    update τ state =
      ((1 - τ ^ 2 / 2) * state.1 + τ * state.2,
        τ * (τ ^ 2 / 4 - 1) * state.1 + (1 - τ ^ 2 / 2) * state.2) := by
  apply Prod.ext <;> simp [update, magneticHalf, smul_eq_mul] <;> ring

private theorem two_updates (state : ℚ × ℚ) :
    update (7 / 4) (update 1 state) =
      (-(101 / 64) * state.1 + (11 / 32) * state.2,
        (99 / 512) * state.1 - (173 / 256) * state.2) := by
  rw [update_eq 1 state, update_eq]
  apply Prod.ext <;> dsimp <;> ring

def schedule (n : ℕ) : ℚ := if n % 2 = 0 then 1 else 7 / 4

private theorem schedule_even (n : ℕ) : schedule (2 * n) = 1 := by
  unfold schedule
  rw [if_pos (by omega)]

private theorem schedule_odd (n : ℕ) : schedule (2 * n + 1) = 7 / 4 := by
  unfold schedule
  rw [if_neg (by omega)]

def orbit : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => update (schedule n) (orbit n)

theorem trajectory : Steps unit unit curl schedule orbit 0 :=
  fun n => update_valid (schedule n) (orbit n)

theorem interval_energy_conserved (n : ℕ) :
    energy unit unit curl (schedule n) (orbit (n + 1)) = energy unit unit curl (schedule n) (orbit n) := by
  apply sub_eq_zero.mp
  simpa only [Pi.zero_apply, LinearMap.zero_apply] using
    energy_step unit_psd.isSymm unit_psd.isSymm (trajectory n)

/-- A single positive margin serves both step sizes. -/
theorem frozen_step_slack (n : ℕ) : CFL unit unit curl (schedule n) (15 / 64) := by
  intro e
  change (schedule n / 2) ^ 2 * stiffness unit curl e e ≤ (1 - 15 / 64) * unit e e
  rw [stiffness_apply, LinearMap.id_apply, unit_apply]
  unfold schedule
  by_cases even : n % 2 = 0
  · rw [if_pos even]
    nlinarith only [sq_nonneg e]
  · rw [if_neg even]
    norm_num

/-- Each frozen modified energy is positive away from the zero state. -/
theorem frozen_energy_positive (n : ℕ) {state : ℚ × ℚ} (nonzero : state ≠ 0) :
    0 < energy unit unit curl (schedule n) state := by
  have positive : 0 < physicalEnergy unit unit state := by
    simp only [physicalEnergy, unit_apply]
    by_cases electric : state.1 = 0
    · have magnetic : state.2 ≠ 0 := fun zero => nonzero (Prod.ext electric zero)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr magnetic)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr electric) (mul_self_nonneg _)
  exact (mul_pos (by norm_num) positive).trans_le
    (energy_bounds unit_psd (by norm_num) (frozen_step_slack n) state).1

private theorem pair_step_decrease (n : ℕ) :
    stepDecrease (schedule (2 * n)) (schedule (2 * n + 1)) +
      stepDecrease (schedule (2 * n + 1)) (schedule (2 * n + 2)) = 33 / 64 := by
  rw [schedule_even n, schedule_odd n, show 2 * n + 2 = 2 * (n + 1) by omega, schedule_even (n + 1)]
  norm_num [stepDecrease, max_def]

theorem cumulative_step_decrease (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), stepDecrease (schedule j) (schedule (j + 1))) = (n : ℚ) * (33 / 64) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, add_assoc, pair_step_decrease, Nat.cast_succ]
    ring

private theorem orbit_pair (n : ℕ) : orbit (2 * (n + 1)) = update (7 / 4) (update 1 (orbit (2 * n))) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, orbit, orbit, schedule_even n, schedule_odd n]

/-- The sign change on every pair and a magnetic reflection give a nonnegative update matrix. -/
private def signedOrbit (n : ℕ) : ℚ × ℚ :=
  ((-1 : ℚ) ^ n * (orbit (2 * n)).1, -((-1 : ℚ) ^ n) * (orbit (2 * n)).2)

private theorem signed_orbit_step (n : ℕ) :
    signedOrbit (n + 1) =
      ((101 / 64) * (signedOrbit n).1 + (11 / 32) * (signedOrbit n).2,
        (99 / 512) * (signedOrbit n).1 + (173 / 256) * (signedOrbit n).2) := by
  apply Prod.ext <;> simp only [signedOrbit, orbit_pair, two_updates, pow_succ] <;> ring

private theorem signed_orbit_growth (n : ℕ) :
    (101 / 64 : ℚ) ^ n ≤ (signedOrbit n).1 ∧ 0 ≤ (signedOrbit n).2 := by
  induction n with
  | zero => norm_num [signedOrbit, orbit]
  | succ n ih =>
    rw [signed_orbit_step, pow_succ]
    have nonnegative : 0 ≤ (signedOrbit n).1 := (pow_nonneg (by norm_num) _).trans ih.1
    constructor
    · change (101 / 64 : ℚ) ^ n * (101 / 64) ≤
        (101 / 64) * (signedOrbit n).1 + (11 / 32) * (signedOrbit n).2
      rw [mul_comm ((101 / 64 : ℚ) ^ n)]
      exact (mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) ih.2))
    · exact add_nonneg (mul_nonneg (by norm_num) nonnegative) (mul_nonneg (by norm_num) ih.2)

theorem electric_growth (n : ℕ) : (101 / 64 : ℚ) ^ n ≤ |(orbit (2 * n)).1| := by
  have sameAbs : |(signedOrbit n).1| = |(orbit (2 * n)).1| := by
    simp [signedOrbit, abs_mul, abs_pow]
  rw [← sameAbs]
  exact (signed_orbit_growth n).1.trans (le_abs_self _)

/-- The synchronized orbit is unbounded even with the uniform frozen-step margin. -/
theorem physical_energy_unbounded (bound : ℚ) : ∃ n, bound < physicalEnergy unit unit (orbit n) := by
  obtain ⟨n, beyond⟩ := pow_unbounded_of_one_lt (max 1 bound) (by norm_num : (1 : ℚ) < 101 / 64)
  have electric := beyond.trans_le (electric_growth n)
  refine ⟨2 * n, ?_⟩
  simp only [physicalEnergy, unit_apply]
  let e := (orbit (2 * n)).1
  have aboveOne : 1 ≤ |e| := (le_max_left 1 bound).trans electric.le
  calc
    bound ≤ max 1 bound := le_max_right _ _
    _ < |e| := electric
    _ ≤ |e| ^ 2 := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left aboveOne (abs_nonneg e)
    _ = e * e := by rw [sq_abs, pow_two]
    _ ≤ _ := le_add_of_nonneg_right (mul_self_nonneg _)

end Alternating

end Max.VariableStepLeapfrog

/-- info: 'Max.VariableStepLeapfrog.Alternating.physical_energy_unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.VariableStepLeapfrog.Alternating.physical_energy_unbounded
