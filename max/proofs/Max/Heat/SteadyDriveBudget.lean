import Max.Heat.SteadyDriveResponse
import Max.Whitney.TransferSolveBudget
import Max.Heat.PortHeat

/-! The signed drive discrepancy is tested against every balanced direction of
the represented circuit. The response bound then transports an outward heat
interval to the steady state for the replacement drive. -/

namespace Max.SteadyDriveBudget

open Aeneas.Std Matrix Max.MixedPairing Max.SteadyDriveResponse
open Max.CurrentCertificate (Circuit finiteSum)
open Max.EnclosureArithmetic (Contains)
open Max.HeatCertificate (CertificateClaim Physical Potential)
open Max.HeatReplay (ReplayWords)
open Max.HeatReturn (watts)
open Max.RootOrder (wordValue)
open Max.TransferSolveBudget (faceWork faceWork_sq_le)
open MaxHeatDispatchSource.heat (HeatCertificate)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat}

/-- Squared norm bound for the decoded voltage discrepancy as a functional on
all currents with zero free-cell outflow. -/
structure DriveWorkBound (c : Circuit cells electrodes faces) (drive : Fin faces → Rat)
    (boundSq : ℝ) : Prop where
  nonneg : 0 ≤ boundSq
  work_sq_le : ∀ j : Fin faces → Rat, Balanced c j →
    (driveWork (driveChange c drive) j : ℝ) ^ 2 ≤ boundSq * (c.heat j : ℝ)

theorem DriveWorkBound.response_heat_le {c : Circuit cells electrodes faces}
    {drive : Fin faces → Rat} {boundSq : ℝ} (bound : DriveWorkBound c drive boundSq)
    {p0 p1 : Fin cells → Rat} (steady0 : c.Steady p0) (steady1 : (withDrive c drive).Steady p1) :
    (c.heat (currentChange c p0 drive p1) : ℝ) ≤ boundSq :=
  Max.SteadyDriveResponse.response_heat_le c steady0 steady1 bound.nonneg bound.work_sq_le

/-- Compare the transfer current energy with the circuit resistance energy on
balanced directions. The pairing identity uses the decoded voltage difference
in the orientation of the ordered circuit. -/
theorem driveWorkBound_of_transfer {I X : Type*} [Fintype I] [Fintype X]
    {c : Circuit cells electrodes faces} {drive : Fin faces → Rat}
    {difference : Matrix I X ℝ} {currentMetric : Matrix I I ℝ} {fieldMetric : Matrix X X ℝ}
    {boundSq currentMetricScale : ℝ} (field : X → ℝ)
    (currentCoordinates : Matrix I (Fin faces) ℝ)
    (transfer : UniformBound difference currentMetric fieldMetric boundSq)
    (boundNonneg : 0 ≤ boundSq) (scaleNonneg : 0 ≤ currentMetricScale)
    (fieldNonneg : 0 ≤ energy fieldMetric field)
    (currentComparison : ∀ j : Fin faces → Rat, Balanced c j →
      energy currentMetric (currentCoordinates *ᵥ (fun f => (j f : ℝ))) ≤
        currentMetricScale * (c.heat j : ℝ))
    (voltageMatch : ∀ j : Fin faces → Rat, Balanced c j →
      (driveWork (driveChange c drive) j : ℝ) =
        mixed difference (currentCoordinates *ᵥ (fun f => (j f : ℝ))) field) :
    DriveWorkBound c drive (boundSq * currentMetricScale * energy fieldMetric field) := by
  refine ⟨mul_nonneg (mul_nonneg boundNonneg scaleNonneg) fieldNonneg, ?_⟩
  intro j balanced
  rw [voltageMatch j balanced]
  calc
    _ ≤ boundSq * energy currentMetric (currentCoordinates *ᵥ (fun f => (j f : ℝ))) *
        energy fieldMetric field := transfer _ _
    _ ≤ boundSq * (currentMetricScale * (c.heat j : ℝ)) * energy fieldMetric field :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (currentComparison j balanced) boundNonneg) fieldNonneg
    _ = _ := by ring

/-- The conductance-weighted squared voltage discrepancy, in watts. -/
noncomputable def voltageChangeEnergy (c : Circuit cells electrodes faces)
    (drive : Fin faces → Rat) : ℝ :=
  ∑ f, (c.conductance f : ℝ) * (driveChange c drive f : ℝ) ^ 2

/-- Face voltage evidence alone gives a response bound using the dual weights
of voltage and current. -/
theorem driveWorkBound_of_voltage (c : Circuit cells electrodes faces) (drive : Fin faces → Rat) :
    DriveWorkBound c drive (voltageChangeEnergy c drive) := by
  have positive (f : Fin faces) : 0 < (c.conductance f : ℝ) := by
    exact_mod_cast c.conductance_pos f
  refine ⟨Finset.sum_nonneg fun f _ => mul_nonneg (positive f).le (sq_nonneg _), ?_⟩
  intro j _
  have work := faceWork_sq_le (fun f => (c.conductance f : ℝ))
    (fun f => (driveChange c drive f : ℝ)) (fun f => (j f : ℝ)) positive
  simpa [faceWork, driveWork, voltageChangeEnergy, Circuit.heat, Circuit.faceHeat, finiteSum,
    List.sum_ofFn] using work

private theorem reverse_response_heat_eq {c : Circuit cells electrodes faces}
    {drive : Fin faces → Rat} (p0 p1 : Fin cells → Rat) :
    c.heat (c.replay p0 - (withDrive c drive).replay p1) =
      c.heat (currentChange c p0 drive p1) := by
  have reverse : c.replay p0 - (withDrive c drive).replay p1 =
      fun f => -(currentChange c p0 drive p1 f) := by
    funext f
    exact (neg_sub _ _).symm
  rw [reverse, c.heat_neg_current]

/-- The replay current error on the original drive is orthogonal to the
balanced drive response. The reference steady current is feasible under the
original drive. -/
theorem replay_reference_gap_eq (c : Circuit cells electrodes faces) (p : Fin cells → Rat)
    {drive : Fin faces → Rat} {p0 p1 : Fin cells → Rat}
    (steady0 : c.Steady p0) (steady1 : (withDrive c drive).Steady p1) :
    c.gap p ((withDrive c drive).replay p1) =
      c.currentErrorSq p p0 + c.heat (currentChange c p0 drive p1) := by
  have feasible : c.Feasible ((withDrive c drive).replay p1) := steady1
  rw [c.hypercircle steady0 feasible]
  change c.heat (c.replay p0 - (withDrive c drive).replay p1) + c.currentErrorSq p p0 = _
  rw [reverse_response_heat_eq, add_comm]

section Heat

variable {data : ReplayWords} {c : Physical data} {p : Potential data}
variable {reported : U64} {certificate : HeatCertificate}
variable {drive : Fin data.faces.length → Rat} {boundSq : ℝ}

private theorem steadyPair_of_claim (claim : CertificateClaim c p reported certificate)
    (drive : Fin data.faces.length → Rat) :
    ∃ p0 p1, c.Steady p0 ∧ (withDrive c drive).Steady p1 ∧
      Contains (watts certificate.steady_heat) (c.heat (c.replay p0) : ℝ) := by
  obtain ⟨_, ⟨⟨p0, steady0, rfl⟩, inside, _⟩, _⟩ := claim.steady
  have feasible : (withDrive c drive).Feasible (c.replay p0) := steady0
  obtain ⟨p1, steady1⟩ := (withDrive c drive).steady_exists_of_feasible feasible
  exact ⟨p0, p1, steady0, steady1, inside⟩

/-- Transport the accepted actual-drive steady heat interval. The accepted
steady current remains feasible under the replacement drive and ensures
existence of the reference solve. -/
theorem DriveWorkBound.reference_steady_heat_bounds (bound : DriveWorkBound c drive boundSq)
    (claim : CertificateClaim c p reported certificate) :
    ∃! H : Rat, (withDrive c drive).IsSteadyHeat H ∧
      (max 0 (Real.sqrt (wordValue certificate.steady_heat.lower) - Real.sqrt boundSq)) ^ 2 ≤ (H : ℝ) ∧
      (H : ℝ) ≤ (Real.sqrt (wordValue certificate.steady_heat.upper) + Real.sqrt boundSq) ^ 2 := by
  obtain ⟨p0, p1, steady0, steady1, inside⟩ := steadyPair_of_claim claim drive
  let reference := withDrive c drive
  let H := reference.heat (reference.replay p1)
  have physical : reference.IsSteadyHeat H := ⟨p1, steady1, rfl⟩
  have error := bound.response_heat_le steady0 steady1
  rw [← reverse_response_heat_eq] at error
  refine ⟨H, ⟨physical, ?_⟩, fun _ h => reference.isSteadyHeat_unique h.1 physical⟩
  exact c.normHeatBoundsRadius (Real.sqrt_le_sqrt error)
    inside.lower_le inside.le_upper

/-- The measured replay interval encloses exact replay heat. Orthogonality of
the solve error and drive response makes the squared radius additive. -/
theorem DriveWorkBound.reference_replay_heat_bounds (bound : DriveWorkBound c drive boundSq)
    (claim : CertificateClaim c p reported certificate) :
    let radius := Real.sqrt (wordValue certificate.gap_upper + boundSq)
    ∃! H : Rat, (withDrive c drive).IsSteadyHeat H ∧
      (max 0 (Real.sqrt (wordValue certificate.replay_heat.lower) - radius)) ^ 2 ≤ (H : ℝ) ∧
      (H : ℝ) ≤ (Real.sqrt (wordValue certificate.replay_heat.upper) + radius) ^ 2 := by
  obtain ⟨p0, p1, steady0, steady1, _⟩ := steadyPair_of_claim claim drive
  let reference := withDrive c drive
  let H := reference.heat (reference.replay p1)
  have physical : reference.IsSteadyHeat H := ⟨p1, steady1, rfl⟩
  have errorBound : (c.gap p (reference.replay p1) : ℝ) ≤
      wordValue certificate.gap_upper + boundSq := by
    rw [replay_reference_gap_eq c p steady0 steady1, Rat.cast_add]
    exact add_le_add (claim.solveGap p0 steady0) (bound.response_heat_le steady0 steady1)
  refine ⟨H, ⟨physical, ?_⟩, fun _ h => reference.isSteadyHeat_unique h.1 physical⟩
  exact c.normHeatBoundsRadius (Real.sqrt_le_sqrt errorBound)
    claim.replay.lower_le claim.replay.le_upper

end Heat

end Max.SteadyDriveBudget

/-- info: 'Max.SteadyDriveBudget.driveWorkBound_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveBudget.driveWorkBound_of_transfer

/-- info: 'Max.SteadyDriveBudget.driveWorkBound_of_voltage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveBudget.driveWorkBound_of_voltage

/-- info: 'Max.SteadyDriveBudget.replay_reference_gap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveBudget.replay_reference_gap_eq

/-- info: 'Max.SteadyDriveBudget.DriveWorkBound.reference_steady_heat_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveBudget.DriveWorkBound.reference_steady_heat_bounds

/-- info: 'Max.SteadyDriveBudget.DriveWorkBound.reference_replay_heat_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyDriveBudget.DriveWorkBound.reference_replay_heat_bounds
