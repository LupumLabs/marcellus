import Max.Heat.SteadyDriveBudget

/-! The fluid's signed Lorentz work is the negative motional voltage-current
pairing. Changing the drive incurs a direct debit at the old steady current
and a response debit at the new voltage. Both debits are in watts. -/

namespace Max.SteadyDriveWork

open Aeneas.Std Max.SteadyDriveResponse
open Max.CurrentCertificate (Circuit finiteSum)
open Max.HeatCertificate (CertificateClaim Physical Potential)
open Max.HeatReplay (ReplayWords)
open Max.RootOrder (wordValue)
open Max.SteadyDriveBudget (DriveWorkBound)
open Max.TransferSolveBudget (faceWork faceWork_sq_le motionEnergy replayWork solve_work_debit)
open MaxHeatDispatchSource.heat (HeatCertificate)

set_option autoImplicit false

variable {cells electrodes faces : Nat}

private theorem cast_driveWork_eq_faceWork (voltage current : Fin faces → Rat) :
    (driveWork voltage current : ℝ) =
      faceWork (fun f => (voltage f : ℝ)) (fun f => (current f : ℝ)) := by
  simp [driveWork, faceWork, finiteSum, List.sum_ofFn]

/-- Bound the change in signed mechanical work using a direct watt debit and a
bound on the squared resistance norm of the current change. For steady replays,
`DriveWorkBound.response_heat_le` supplies the current bound. -/
theorem mechanical_work_change_le {c : Circuit cells electrodes faces} {p0 p1 : Fin cells → Rat}
    {drive : Fin faces → Rat} {directDebit responseSq : ℝ}
    (direct : |(driveWork (driveChange c drive) (c.replay p0) : ℝ)| ≤ directDebit)
    (currentBound : (c.heat (currentChange c p0 drive p1) : ℝ) ≤ responseSq) :
    |-replayWork (withDrive c drive) p1 - (-replayWork c p0)| ≤
      directDebit + Real.sqrt (responseSq * motionEnergy (withDrive c drive)) := by
  let delta := currentChange c p0 drive p1
  have positive (f : Fin faces) : 0 < (c.conductance f : ℝ) := by
    exact_mod_cast c.conductance_pos f
  have motionNonneg : 0 ≤ motionEnergy (withDrive c drive) :=
    Finset.sum_nonneg fun f _ => mul_nonneg (positive f).le (sq_nonneg _)
  have pairSq : (driveWork drive delta : ℝ) ^ 2 ≤
      motionEnergy (withDrive c drive) * (c.heat delta : ℝ) := by
    simpa [cast_driveWork_eq_faceWork, motionEnergy, withDrive, Circuit.heat, Circuit.faceHeat,
      finiteSum, List.sum_ofFn] using
      faceWork_sq_le (fun f => (c.conductance f : ℝ)) (fun f => (drive f : ℝ))
        (fun f => (delta f : ℝ)) positive
  have response : |(driveWork drive delta : ℝ)| ≤
      Real.sqrt (responseSq * motionEnergy (withDrive c drive)) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ motionEnergy (withDrive c drive) * (c.heat delta : ℝ) := pairSq
      _ ≤ motionEnergy (withDrive c drive) * responseSq :=
        mul_le_mul_of_nonneg_left currentBound motionNonneg
      _ = _ := mul_comm _ _
  have split : -replayWork (withDrive c drive) p1 - (-replayWork c p0) =
      -((driveWork (driveChange c drive) (c.replay p0) : ℝ) + (driveWork drive delta : ℝ)) := by
    have newMotion : (withDrive c drive).motionalVoltage = drive := rfl
    simpa only [Rat.cast_sub, Rat.cast_neg, Rat.cast_add, replayWork, newMotion, delta,
      cast_driveWork_eq_faceWork drive ((withDrive c drive).replay p1),
      cast_driveWork_eq_faceWork c.motionalVoltage (c.replay p0)] using
      congrArg (fun w : Rat => (w : ℝ)) (mechanicalWork_difference c p0 drive p1)
  rw [split, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add direct response)

/-- With zero port inflow, the old steady current is itself an admissible
direction for the uniform drive work bound. -/
theorem zero_port_direct_work_debit {c : Circuit cells electrodes faces} {p0 : Fin cells → Rat}
    {drive : Fin faces → Rat} {responseSq : ℝ} (bound : DriveWorkBound c drive responseSq)
    (steady0 : c.Steady p0) (zeroPorts : ∀ v, c.portInflow v = 0) :
    |(driveWork (driveChange c drive) (c.replay p0) : ℝ)| ≤
      Real.sqrt (responseSq * (c.heat (c.replay p0) : ℝ)) := by
  have balanced : Balanced c (c.replay p0) := fun v => (steady0 v).trans (zeroPorts v)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (bound.work_sq_le _ balanced)

/-- Compare the reported mechanical power with the signed work of the new
steady solution. Roundoff links the reported power to the original replay.
The heat certificate pays for the original solve error, and the direct debit
accounts for the drive change at the original steady current, including with
prescribed nonzero port inflows. -/
theorem reported_mechanical_work_debit {data : ReplayWords} {c : Physical data}
    {p p0 p1 : Potential data} {reportedHeat : U64} {certificate : HeatCertificate}
    {drive : Fin data.faces.length → Rat} {reportedMechanical roundingDebit directDebit responseSq : ℝ}
    (claim : CertificateClaim c p reportedHeat certificate) (steady0 : c.Steady p0)
    (steady1 : (withDrive c drive).Steady p1) (bound : DriveWorkBound c drive responseSq)
    (rounding : |reportedMechanical + replayWork c p| ≤ roundingDebit)
    (direct : |(driveWork (driveChange c drive) (c.replay p0) : ℝ)| ≤ directDebit) :
    |reportedMechanical + replayWork (withDrive c drive) p1| ≤
      roundingDebit + Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) +
        directDebit + Real.sqrt (responseSq * motionEnergy (withDrive c drive)) := by
  have solve : |-replayWork c p - (-replayWork c p0)| ≤
      Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) := by
    rw [show -replayWork c p - (-replayWork c p0) = -(replayWork c p - replayWork c p0) by ring,
      abs_neg]
    exact solve_work_debit claim steady0
  have changed : |-replayWork c p0 - (-replayWork (withDrive c drive) p1)| ≤
      directDebit + Real.sqrt (responseSq * motionEnergy (withDrive c drive)) := by
    rw [abs_sub_comm]
    exact mechanical_work_change_le direct (bound.response_heat_le steady0 steady1)
  have measured : |reportedMechanical - (-replayWork c p)| ≤ roundingDebit := by
    simpa only [sub_neg_eq_add] using rounding
  rw [← sub_neg_eq_add]
  calc
    _ ≤ |reportedMechanical - (-replayWork c p)| +
        |-replayWork c p - (-replayWork (withDrive c drive) p1)| := abs_sub_le _ _ _
    _ ≤ roundingDebit +
        (|-replayWork c p - (-replayWork c p0)| +
          |-replayWork c p0 - (-replayWork (withDrive c drive) p1)|) :=
      add_le_add measured (abs_sub_le _ _ _)
    _ ≤ _ := by linarith only [solve, changed]

end Max.SteadyDriveWork

/-- info: 'Max.SteadyDriveWork.mechanical_work_change_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveWork.mechanical_work_change_le

/-- info: 'Max.SteadyDriveWork.zero_port_direct_work_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveWork.zero_port_direct_work_debit

/-- info: 'Max.SteadyDriveWork.reported_mechanical_work_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveWork.reported_mechanical_work_debit
