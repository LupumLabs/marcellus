import Max.Contact.ContactHeatSchedule

/-! # Charge-conserving passive resets between RC episodes

A reset on a fixed capacitance register preserves total charge and can
remove electrical energy. A reset model that accounts for this removal
entirely as heat can use the electrical loss as total dissipation. The
marked contact heat here integrates the source-free RC episodes.
-/

namespace Max.ContactHeatReset

open Max.ContactHeatSchedule Matrix

set_option autoImplicit false

variable {N : Type*} [Fintype N]

noncomputable def totalCharge (c v : N → ℝ) : ℝ := ∑ i, c i * v i

noncomputable def storedEnergy (c v : N → ℝ) : ℝ := (∑ i, c i * (v i) ^ 2) / 2

/-- Electrical energy removed from the capacitors at one switch. -/
noncomputable def energyDrop (c before after : N → ℝ) : ℝ :=
  storedEnergy c before - storedEnergy c after

/-- Endpoint conditions on one capacitance register. Admitted schedules
take capacitance positivity from their checked mode family. -/
structure PassiveReset (c before after : N → ℝ) : Prop where
  charge_conserved : totalCharge c after = totalCharge c before
  energy_nonincreasing : storedEnergy c after ≤ storedEnergy c before

theorem PassiveReset.drop_nonnegative {c before after : N → ℝ} (reset : PassiveReset c before after) :
    0 ≤ energyDrop c before after := sub_nonneg.mpr reset.energy_nonincreasing

variable {E M : Type*} [DecidableEq N] [Fintype E] [Fintype M]

/-- Before minus after for the uncentered marked-contact witness. The
schedule's signed switch jump uses the opposite order. -/
noncomputable def witnessDrop (family : CheckedModes N E M) (before after : N → ℝ) : ℝ :=
  family.uncenteredPotential before - family.uncenteredPotential after

/-- Signed difference of stored electrical energy and witness potential. -/
noncomputable def residualEnergy (family : CheckedModes N E M) (v : N → ℝ) : ℝ :=
  storedEnergy family.capacity v - family.uncenteredPotential v

theorem reset_exact_iff (family : CheckedModes N E M) (before after : N → ℝ) :
    energyDrop family.capacity before after = witnessDrop family before after ↔
      residualEnergy family before = residualEnergy family after := by
  unfold energyDrop witnessDrop residualEnergy
  constructor <;> intro h <;> linarith

variable {family : CheckedModes N E M}

/-- Each passive reset uses the terminal and initial states of the actual
two adjacent episodes. A one-episode schedule has no reset. -/
def AdmitsResets : Schedule family → Prop
  | .single _ => True
  | .snoc earlier e => AdmitsResets earlier ∧ PassiveReset family.capacity earlier.terminal e.initial

noncomputable def resetLoss : Schedule family → ℝ
  | .single _ => 0
  | .snoc earlier e => resetLoss earlier + energyDrop family.capacity earlier.terminal e.initial

/-- Sum of the signed differences between electrical energy removed and
the witness drop at each reset. -/
noncomputable def resetRemainder : Schedule family → ℝ
  | .single _ => 0
  | .snoc earlier e => resetRemainder earlier +
      (energyDrop family.capacity earlier.terminal e.initial - witnessDrop family earlier.terminal e.initial)

/-- The witness accounts for the electrical energy removed at every switch. -/
def ResetsExact : Schedule family → Prop
  | .single _ => True
  | .snoc earlier e => ResetsExact earlier ∧
      energyDrop family.capacity earlier.terminal e.initial = witnessDrop family earlier.terminal e.initial

theorem episode_charge (e : Episode family) (t : ℝ) :
    totalCharge family.capacity (e.voltage t) = totalCharge family.capacity e.initial :=
  family.graph.charge_conserved family.capacity_pos e.evolves t

/-- Charge conservation propagates through the source-free trajectories
and every admitted instantaneous switch. -/
theorem AdmitsResets.charge_conserved {s : Schedule family} (admitted : AdmitsResets s) :
    totalCharge family.capacity s.terminal = totalCharge family.capacity s.initial := by
  induction s with
  | single e => exact episode_charge e e.duration
  | snoc earlier e ih =>
    exact (episode_charge e e.duration).trans (admitted.2.charge_conserved.trans (ih admitted.1))

theorem AdmitsResets.loss_nonnegative {s : Schedule family} (admitted : AdmitsResets s) :
    0 ≤ resetLoss s := by
  induction s with
  | single _ => exact le_rfl
  | snoc earlier e ih => exact add_nonneg (ih admitted.1) admitted.2.drop_nonnegative

private theorem resetRemainder_eq (s : Schedule family) :
    resetRemainder s = resetLoss s + s.jumpSum := by
  induction s with
  | single _ => simp [resetRemainder, resetLoss, Schedule.jumpSum]
  | snoc earlier e ih =>
    simp only [resetRemainder, resetLoss, Schedule.jumpSum, witnessDrop, ih]
    ring

/-- Marked episode heat plus all electrical reset losses equals the drop
of the witness between schedule endpoints plus the signed reset remainder.
The identity also applies to endpoint data before admission. -/
theorem heat_reset_balance (s : Schedule family) :
    s.heat + resetLoss s = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal +
      resetRemainder s := by
  rw [s.heat_balance, resetRemainder_eq]
  ring

/-- A zero aggregate remainder is necessary and sufficient for the endpoint
formula, even if individual resets have nonzero remainders. -/
theorem endpoint_iff (s : Schedule family) :
    s.heat + resetLoss s = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal ↔
      resetRemainder s = 0 := by
  rw [heat_reset_balance]
  exact add_eq_left

theorem ResetsExact.remainder_zero {s : Schedule family} (exactAtSwitches : ResetsExact s) :
    resetRemainder s = 0 := by
  induction s with
  | single _ => rfl
  | snoc earlier e ih => rw [resetRemainder, ih exactAtSwitches.1, exactAtSwitches.2, sub_self, add_zero]

theorem ResetsExact.endpoint {s : Schedule family} (exactAtSwitches : ResetsExact s) :
    s.heat + resetLoss s = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal :=
  (endpoint_iff s).mpr exactAtSwitches.remainder_zero

/-- Any two voltages of equal charge admit a passive comparison in the
direction of nonincreasing energy. Thus exactness for every passive reset
determines the residual on the whole charge fiber. -/
theorem universal_iff_charge_fibers (family : CheckedModes N E M) :
    (∀ before after, PassiveReset family.capacity before after →
      energyDrop family.capacity before after = witnessDrop family before after) ↔
    ∀ u v, totalCharge family.capacity u = totalCharge family.capacity v →
      residualEnergy family u = residualEnergy family v := by
  constructor
  · intro accounts u v sameCharge
    rcases le_total (storedEnergy family.capacity u) (storedEnergy family.capacity v) with lower | higher
    · exact ((reset_exact_iff family v u).mp (accounts v u ⟨sameCharge, lower⟩)).symm
    · exact (reset_exact_iff family u v).mp (accounts u v ⟨sameCharge.symm, higher⟩)
  · intro onFiber before after admitted
    exact (reset_exact_iff family before after).mpr (onFiber before after admitted.charge_conserved.symm)

omit [DecidableEq N] in
private theorem charge_smul (c v : N → ℝ) (a : ℝ) : totalCharge c (a • v) = a * totalCharge c v := by
  unfold totalCharge
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem residual_smul (family : CheckedModes N E M) (a : ℝ) (v : N → ℝ) :
    residualEnergy family (a • v) = a^2 * residualEnergy family v := by
  have energy : storedEnergy family.capacity (a • v) = a^2 * storedEnergy family.capacity v := by
    have sum : (∑ i, family.capacity i * (a * v i)^2) = a^2 * (∑ i, family.capacity i * (v i)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold storedEnergy
    simp only [Pi.smul_apply, smul_eq_mul, sum]
    ring
  have witness : family.uncenteredPotential (a • v) = a^2 * family.uncenteredPotential v := by
    simp only [CheckedModes.uncenteredPotential, ContactHeatRC.potential, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [residualEnergy, energy, witness, residualEnergy, mul_sub]

/-- The common residual of a charge fiber is quadratic in its charge.
The uniform voltage of unit charge fixes the coefficient for every fiber. -/
theorem universal_iff_charge_squared (family : CheckedModes N E M) :
    (∀ before after, PassiveReset family.capacity before after →
      energyDrop family.capacity before after = witnessDrop family before after) ↔
    ∃ k : ℝ, ∀ v, residualEnergy family v = k * (totalCharge family.capacity v)^2 := by
  rw [universal_iff_charge_fibers]
  constructor
  · intro onFiber
    letI : Nonempty N := ⟨family.graph.tail family.marked⟩
    have positive : 0 < ∑ i, family.capacity i :=
      Finset.sum_pos (fun i _ => family.capacity_pos i) Finset.univ_nonempty
    let unit : N → ℝ := fun _ => (∑ i, family.capacity i)⁻¹
    have unitCharge : totalCharge family.capacity unit = 1 := by
      unfold totalCharge unit
      rw [← Finset.sum_mul, mul_inv_cancel₀ positive.ne']
    refine ⟨residualEnergy family unit, fun v => ?_⟩
    have same : totalCharge family.capacity v =
        totalCharge family.capacity ((totalCharge family.capacity v) • unit) := by
      rw [charge_smul, unitCharge, mul_one]
    exact (onFiber _ _ same).trans ((residual_smul ..).trans (mul_comm ..))
  · rintro ⟨k, value⟩ u v same
    rw [value, value, same]

private theorem storedEnergy_deriv (family : CheckedModes N E M) (mode : M) {v : ℝ → N → ℝ}
    (ode : ContactHeatRC.Follows family.capacity (family.graph.laplacian (family.rates mode)) v)
    (t : ℝ) :
    HasDerivAt (fun s => storedEnergy family.capacity (v s))
      (-(family.graph.loss (family.rates mode) (v t))) t := by
  have halve : (-2 * family.graph.loss (family.rates mode) (v t)) / 2 =
      -(family.graph.loss (family.rates mode) (v t)) := by ring
  simpa only [storedEnergy, halve] using (family.graph.energy_deriv family.capacity_pos ode t).div_const (2 : ℝ)

private theorem total_power_eq_marked_of_charge_fibers (family : CheckedModes N E M) (mode : M)
    (onFiber : ∀ u v, totalCharge family.capacity u = totalCharge family.capacity v →
      residualEnergy family u = residualEnergy family v) (initialVoltage : N → ℝ) :
    family.graph.loss (family.rates mode) initialVoltage = family.rates mode family.marked *
      (initialVoltage (family.graph.tail family.marked) -
        initialVoltage (family.graph.head family.marked)) ^ 2 := by
  obtain ⟨v, initial, ode⟩ :=
    ContactHeatRC.follows_exists family.capacity initialVoltage (family.graph.laplacian (family.rates mode))
  have derivative := (storedEnergy_deriv family mode ode 0).sub
    (ContactHeatRC.potential_deriv family.capacity_pos (family.graph.laplacian_transpose _)
      (family.form mode) ode (0 : ℝ))
  have residualConstant : (fun t => residualEnergy family (v t)) = fun _ => residualEnergy family (v 0) := by
    funext t
    exact onFiber (v t) (v 0) (family.graph.charge_conserved family.capacity_pos ode t)
  change HasDerivAt (fun t => residualEnergy family (v t)) _ 0 at derivative
  rw [residualConstant] at derivative
  have derivativeZero := derivative.unique (hasDerivAt_const (0 : ℝ) (residualEnergy family (v 0)))
  have incidence := family.graph.incidence_mulVec (v 0) family.marked
  change family.graph.incidence family.marked ⬝ᵥ v 0 =
    v 0 (family.graph.tail family.marked) - v 0 (family.graph.head family.marked) at incidence
  rw [incidence, initial] at derivativeZero
  linarith

/-- A positive-rate unmarked contact with distinct endpoints obstructs
accounting for all passive resets with the marked witness. -/
theorem exists_inexact_reset_of_other_contact (family : CheckedModes N E M) (mode : M)
    {edge : E} (other : edge ≠ family.marked) (distinct : family.graph.tail edge ≠ family.graph.head edge) :
    ∃ before after, PassiveReset family.capacity before after ∧
      energyDrop family.capacity before after ≠ witnessDrop family before after := by
  classical
  by_contra noReset
  have exactEverywhere (u v : N → ℝ) (reset : PassiveReset family.capacity u v) :
      energyDrop family.capacity u v = witnessDrop family u v :=
    Classical.byContradiction fun mismatch => noReset ⟨u, v, reset, mismatch⟩
  have onFiber := (universal_iff_charge_fibers family).mp exactEverywhere
  let start (i : N) : ℝ := if i = family.graph.tail edge then 1 else 0
  let power (e : E) : ℝ := family.rates mode e *
    (start (family.graph.tail e) - start (family.graph.head e)) ^ 2
  have allPower : (∑ e, power e) = power family.marked :=
    total_power_eq_marked_of_charge_fibers family mode onFiber start
  rw [← Finset.sum_erase_add Finset.univ power (Finset.mem_univ family.marked)] at allPower
  have eraseZero : (∑ e ∈ Finset.univ.erase family.marked, power e) = 0 := add_eq_right.mp allPower
  have nonnegative (e : E) : 0 ≤ power e := mul_nonneg (family.rates_pos mode e).le (sq_nonneg _)
  have edgeZero := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => nonnegative e)).mp eraseZero
    edge (Finset.mem_erase.mpr ⟨other, Finset.mem_univ edge⟩)
  have edgePositive : 0 < power edge := by
    have headDiff := Ne.symm distinct
    simpa [power, start, headDiff] using family.rates_pos mode edge
  exact edgePositive.ne' edgeZero

end Max.ContactHeatReset

/-- info: 'Max.ContactHeatReset.PassiveReset.drop_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.PassiveReset.drop_nonnegative

/-- info: 'Max.ContactHeatReset.reset_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.reset_exact_iff

/-- info: 'Max.ContactHeatReset.AdmitsResets.charge_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.AdmitsResets.charge_conserved

/-- info: 'Max.ContactHeatReset.AdmitsResets.loss_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.AdmitsResets.loss_nonnegative

/-- info: 'Max.ContactHeatReset.heat_reset_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.heat_reset_balance

/-- info: 'Max.ContactHeatReset.endpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.endpoint_iff

/-- info: 'Max.ContactHeatReset.ResetsExact.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.ResetsExact.endpoint

/-- info: 'Max.ContactHeatReset.universal_iff_charge_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.universal_iff_charge_fibers

/-- info: 'Max.ContactHeatReset.universal_iff_charge_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.universal_iff_charge_squared

/-- info: 'Max.ContactHeatReset.exists_inexact_reset_of_other_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.exists_inexact_reset_of_other_contact
