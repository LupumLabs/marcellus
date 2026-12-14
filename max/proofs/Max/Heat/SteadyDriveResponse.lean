import Max.Heat.PortResponse
import Mathlib.Data.Real.Basic

/-!
# Steady response to a change of motional voltage

The two replays share the same ordered circuit, conductance, electrode potential
and ideal-port inflow. Their steady current difference has zero outflow at every
free cell. Its squared resistance norm is the sharp squared dual bound of the
voltage change on currents with zero outflow. The exact identities are rational.
-/

namespace Max.SteadyDriveResponse

open Max.CurrentCertificate (Circuit finiteSum)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat}

/-- Replace the motional voltage on the same ordered circuit. -/
def withDrive (c : Circuit cells electrodes faces) (drive : Fin faces → Rat) :
    Circuit cells electrodes faces := { c with motionalVoltage := drive }

/-- Currents with zero outflow along every original free cell row. -/
def Balanced (c : Circuit cells electrodes faces) (j : Fin faces → Rat) : Prop :=
  ∀ v, c.outflow j v = 0

/-- New motional voltage minus the base motional voltage. -/
def driveChange (c : Circuit cells electrodes faces) (drive : Fin faces → Rat) :
    Fin faces → Rat := drive - c.motionalVoltage

/-- New constitutive replay minus the base replay, in amperes. -/
def currentChange (c : Circuit cells electrodes faces) (p0 : Fin cells → Rat)
    (drive : Fin faces → Rat) (p1 : Fin cells → Rat) : Fin faces → Rat :=
  (withDrive c drive).replay p1 - c.replay p0

/-- Signed voltage-current pairing in watts. Its negative is Lorentz work
when the voltage is the motional voltage. -/
def driveWork {faces : Nat} (voltage current : Fin faces → Rat) : Rat :=
  finiteSum (fun e => voltage e * current e)

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

variable (c : Circuit cells electrodes faces)

/-- The prescribed port currents cancel when both replays are steady. -/
theorem currentChange_balanced {p0 : Fin cells → Rat} {drive : Fin faces → Rat}
    {p1 : Fin cells → Rat} (steady0 : c.Steady p0) (steady1 : (withDrive c drive).Steady p1) :
    Balanced c (currentChange c p0 drive p1) := by
  intro v
  have baseRow : c.outflow (c.replay p0) v = c.portInflow v := steady0 v
  have newRow : c.outflow ((withDrive c drive).replay p1) v = c.portInflow v := steady1 v
  rw [currentChange, c.outflow_sub_current, Pi.sub_apply, newRow, baseRow, sub_self]

private theorem gradient_sub (p1 p0 : Fin cells → Rat) (e : Fin faces) :
    c.gradient (p1 - p0) e = c.gradient p1 e - c.gradient p0 e := by
  simp only [c.gradient_eq_incidence_sum, finiteSum_eq_sum, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

private theorem offset_change (drive : Fin faces → Rat) (e : Fin faces) :
    (withDrive c drive).offset e - c.offset e = driveChange c drive e := by
  simp only [Circuit.offset, withDrive, driveChange, Pi.sub_apply]
  ring

private theorem currentChange_eq (p0 : Fin cells → Rat) (drive : Fin faces → Rat)
    (p1 : Fin cells → Rat) (e : Fin faces) :
    currentChange c p0 drive p1 e =
      c.conductance e * (driveChange c drive e + c.gradient (p1 - p0) e) := by
  rw [gradient_sub, ← offset_change c drive e]
  change c.conductance e * (c.gradient p1 e + (withDrive c drive).offset e) -
    c.conductance e * (c.gradient p0 e + c.offset e) = _
  ring

/-- The Green identity transfers the potential change to the test current's outflow. -/
theorem currentChange_work (p0 : Fin cells → Rat) (drive : Fin faces → Rat)
    (p1 : Fin cells → Rat) (j : Fin faces → Rat) :
    c.weightedInner (currentChange c p0 drive p1) j = driveWork (driveChange c drive) j +
      finiteSum (fun v => (p1 v - p0 v) * c.outflow j v) := by
  rw [← c.green (fun v => p1 v - p0 v) j]
  simp only [Circuit.weightedInner, driveWork, finiteSum_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [currentChange_eq, mul_comm (c.conductance e), mul_assoc,
    mul_comm (c.conductance e), ← mul_assoc,
    mul_div_cancel_right₀ _ (ne_of_gt (c.conductance_pos e)), add_mul]
  rfl

/-- On balanced directions the response pairs exactly with the drive change. -/
theorem currentChange_work_of_balanced (p0 : Fin cells → Rat) (drive : Fin faces → Rat)
    (p1 : Fin cells → Rat) {j : Fin faces → Rat} (balanced : Balanced c j) :
    c.weightedInner (currentChange c p0 drive p1) j = driveWork (driveChange c drive) j := by
  have zeroOutflow (v : Fin cells) : c.outflow j v = 0 := balanced v
  simp only [currentChange_work, zeroOutflow, mul_zero, finiteSum_eq_sum, Finset.sum_const_zero,
    add_zero]

/-- The response energy equals the work of the voltage change against the change in current. -/
theorem response_heat_eq_work {p0 : Fin cells → Rat} {drive : Fin faces → Rat}
    {p1 : Fin cells → Rat} (steady0 : c.Steady p0) (steady1 : (withDrive c drive).Steady p1) :
    c.heat (currentChange c p0 drive p1) = driveWork (driveChange c drive)
      (currentChange c p0 drive p1) := by
  rw [← currentChange_work_of_balanced c p0 drive p1 (currentChange_balanced c steady0 steady1)]
  apply congrArg finiteSum
  funext e
  simp only [Circuit.faceHeat, pow_two]

/-- A squared dual bound on balanced currents controls the squared resistance response. -/
theorem response_heat_le {p0 : Fin cells → Rat} {drive : Fin faces → Rat}
    {p1 : Fin cells → Rat} (steady0 : c.Steady p0) (steady1 : (withDrive c drive).Steady p1)
    {r : ℝ} (hr : 0 ≤ r)
    (dual : ∀ j : Fin faces → Rat, Balanced c j →
      (driveWork (driveChange c drive) j : ℝ) ^ 2 ≤ r * (c.heat j : ℝ)) :
    (c.heat (currentChange c p0 drive p1) : ℝ) ≤ r := by
  have bound := dual (currentChange c p0 drive p1) (currentChange_balanced c steady0 steady1)
  rw [← response_heat_eq_work c steady0 steady1, pow_two] at bound
  have nonnegative : 0 ≤ (c.heat (currentChange c p0 drive p1) : ℝ) := by
    exact_mod_cast c.heat_nonneg (currentChange c p0 drive p1)
  rcases nonnegative.eq_or_lt with zero | positive
  · rw [← zero]
    exact hr
  · exact (mul_le_mul_iff_left₀ positive).mp bound

/-- The squared resistance response is the least nonnegative squared dual bound. -/
theorem response_heat_le_iff {p0 : Fin cells → Rat} {drive : Fin faces → Rat}
    {p1 : Fin cells → Rat} (steady0 : c.Steady p0) (steady1 : (withDrive c drive).Steady p1)
    {r : ℝ} (hr : 0 ≤ r) :
    (c.heat (currentChange c p0 drive p1) : ℝ) ≤ r ↔
      ∀ j : Fin faces → Rat, Balanced c j →
        (driveWork (driveChange c drive) j : ℝ) ^ 2 ≤ r * (c.heat j : ℝ) := by
  refine ⟨?_, response_heat_le c steady0 steady1 hr⟩
  intro response j balanced
  rw [← currentChange_work_of_balanced c p0 drive p1 balanced]
  have cauchy : (c.weightedInner (currentChange c p0 drive p1) j : ℝ) ^ 2 ≤
      (c.heat (currentChange c p0 drive p1) : ℝ) * (c.heat j : ℝ) := by
    exact_mod_cast c.weightedInner_sq_le_heat_mul (currentChange c p0 drive p1) j
  exact cauchy.trans (mul_le_mul_of_nonneg_right response (by exact_mod_cast c.heat_nonneg j))

/-- The signed heat change contains the response energy and the drive and port cross terms.
The base steady replay supplies the prescribed port inflow. -/
theorem heat_change {p0 : Fin cells → Rat} (steady0 : c.Steady p0) (drive : Fin faces → Rat)
    (p1 : Fin cells → Rat) :
    (withDrive c drive).heat ((withDrive c drive).replay p1) - c.heat (c.replay p0) =
      c.heat (currentChange c p0 drive p1) + 2 * driveWork (driveChange c drive) (c.replay p0) +
        2 * c.portWork (p1 - p0) := by
  have replay_eq : (withDrive c drive).replay p1 = currentChange c p0 drive p1 + c.replay p0 := by
    rw [currentChange, sub_add_cancel]
  have expansion := c.heat_add_current (currentChange c p0 drive p1) (c.replay p0)
  rw [← replay_eq, currentChange_work] at expansion
  have baseRow (v : Fin cells) : c.outflow (c.replay p0) v = c.portInflow v := steady0 v
  simp only [baseRow] at expansion
  change c.heat ((withDrive c drive).replay p1) - c.heat (c.replay p0) = _
  rw [expansion]
  simp only [Circuit.portWork, Pi.sub_apply]
  ring

/-- The signed mechanical work change includes the drive change at base current
and the current change at new drive. -/
theorem mechanicalWork_difference (p0 : Fin cells → Rat) (drive : Fin faces → Rat)
    (p1 : Fin cells → Rat) :
    (-driveWork drive ((withDrive c drive).replay p1)) -
      (-driveWork c.motionalVoltage (c.replay p0)) =
        -(driveWork (driveChange c drive) (c.replay p0) +
          driveWork drive (currentChange c p0 drive p1)) := by
  simp only [driveWork, driveChange, currentChange, Pi.sub_apply, finiteSum_eq_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- A free gradient added to the drive cancels the same shift subtracted from the potential. -/
theorem replay_add_gradient (p freeShift : Fin cells → Rat) :
    (withDrive c (c.motionalVoltage + c.gradient freeShift)).replay (p - freeShift) =
      c.replay p := by
  funext e
  apply sub_eq_zero.mp
  change currentChange c p (c.motionalVoltage + c.gradient freeShift) (p - freeShift) e = 0
  simp only [currentChange_eq, driveChange, add_sub_cancel_left, gradient_sub]
  ring

/-- The compensated replay obeys the same steady equations. -/
theorem steady_add_gradient_iff (p freeShift : Fin cells → Rat) :
    (withDrive c (c.motionalVoltage + c.gradient freeShift)).Steady (p - freeShift) ↔
      c.Steady p := by
  unfold Circuit.Steady
  rw [replay_add_gradient]
  rfl

/-- The compensated replay has exactly the same total Ohmic heat. -/
theorem heat_add_gradient (p freeShift : Fin cells → Rat) :
    (withDrive c (c.motionalVoltage + c.gradient freeShift)).heat
      ((withDrive c (c.motionalVoltage + c.gradient freeShift)).replay (p - freeShift)) =
        c.heat (c.replay p) := by
  rw [replay_add_gradient]
  rfl

/-- Subtracting the free potential shift transfers its signed work to the ideal ports. -/
theorem mechanicalWork_add_gradient {p : Fin cells → Rat} (steady : c.Steady p)
    (freeShift : Fin cells → Rat) :
    (-driveWork (c.motionalVoltage + c.gradient freeShift)
        ((withDrive c (c.motionalVoltage + c.gradient freeShift)).replay (p - freeShift))) -
      (-driveWork c.motionalVoltage (c.replay p)) = -c.portWork freeShift := by
  have currentUnchanged :
      currentChange c p (c.motionalVoltage + c.gradient freeShift) (p - freeShift) = 0 := by
    rw [currentChange, replay_add_gradient, sub_self]
  have gradientChange : driveChange c (c.motionalVoltage + c.gradient freeShift) =
      c.gradient freeShift := add_sub_cancel_left _ _
  have baseRow (v : Fin cells) : c.outflow (c.replay p) v = c.portInflow v := steady v
  have portPair : driveWork (c.gradient freeShift) (c.replay p) = c.portWork freeShift := by
    simpa only [driveWork, Circuit.portWork, baseRow] using c.green freeShift (c.replay p)
  rw [mechanicalWork_difference, currentUnchanged, gradientChange, portPair]
  simp only [driveWork, Pi.zero_apply, mul_zero, finiteSum_eq_sum, Finset.sum_const_zero, add_zero]

/-- With zero ideal-port inflow, the compensated replay preserves global Lorentz work. -/
theorem zeroPort_mechanicalWork_add_gradient {p : Fin cells → Rat} (steady : c.Steady p)
    (zeroPorts : ∀ v, c.portInflow v = 0) (freeShift : Fin cells → Rat) :
    -driveWork (c.motionalVoltage + c.gradient freeShift)
        ((withDrive c (c.motionalVoltage + c.gradient freeShift)).replay (p - freeShift)) =
      -driveWork c.motionalVoltage (c.replay p) := by
  apply sub_eq_zero.mp
  rw [mechanicalWork_add_gradient c steady freeShift]
  simp only [Circuit.portWork, zeroPorts, mul_zero, finiteSum_eq_sum, Finset.sum_const_zero, neg_zero]

end Max.SteadyDriveResponse

/-- info: 'Max.SteadyDriveResponse.currentChange_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.currentChange_balanced

/-- info: 'Max.SteadyDriveResponse.currentChange_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.currentChange_work

/-- info: 'Max.SteadyDriveResponse.currentChange_work_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.currentChange_work_of_balanced

/-- info: 'Max.SteadyDriveResponse.response_heat_eq_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.response_heat_eq_work

/-- info: 'Max.SteadyDriveResponse.response_heat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.response_heat_le

/-- info: 'Max.SteadyDriveResponse.response_heat_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.response_heat_le_iff

/-- info: 'Max.SteadyDriveResponse.heat_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.heat_change

/-- info: 'Max.SteadyDriveResponse.mechanicalWork_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.mechanicalWork_difference

/-- info: 'Max.SteadyDriveResponse.replay_add_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.replay_add_gradient

/-- info: 'Max.SteadyDriveResponse.steady_add_gradient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.steady_add_gradient_iff

/-- info: 'Max.SteadyDriveResponse.heat_add_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.heat_add_gradient

/-- info: 'Max.SteadyDriveResponse.mechanicalWork_add_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.mechanicalWork_add_gradient

/--
info: 'Max.SteadyDriveResponse.zeroPort_mechanicalWork_add_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.SteadyDriveResponse.zeroPort_mechanicalWork_add_gradient
