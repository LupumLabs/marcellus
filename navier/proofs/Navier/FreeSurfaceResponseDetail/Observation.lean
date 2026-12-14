import Navier.FreeSurfaceResponseDetail.Polynomial
import Navier.FreeSurfaceResponseResidualSource.PointwisePressureBudget

/-! Captured detail changes in the existing finite pressure observation.

The common eight-shape family compares polynomials. It does not assert that a
masked historical cell solved the target equation. The successor's own vertices
and original duration supply its right rate. Native transfer and floating
readout correspondence remain outside this consumer.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetail

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetailSource ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩

abbrev CommonState := FiniteErrorTransport.State 8

def state (velocity : Fin 8 → ℝ) (height : ℝ) : CommonState :=
  Sum.elim velocity (fun _ => height)

def currentState (packet : TransferWords) (theta : ℝ) : CommonState :=
  state (mask (current packet .poloidal) (fun i => cellValue packet.previous .poloidal i theta))
    (heightValue packet.previous theta)

def retainedState (packet : TransferWords) (theta : ℝ) : CommonState :=
  state (mask (kept packet .poloidal) (fun i => cellValue packet.previous .poloidal i theta))
    (heightValue packet.previous theta)

def discardedState (packet : TransferWords) (theta : ℝ) : CommonState :=
  state (mask (lost packet .poloidal) (fun i => cellValue packet.previous .poloidal i theta)) 0

def currentRate (packet : TransferWords) (theta : ℝ) : CommonState :=
  state (mask (current packet .poloidal) (fun i => cellRate packet.previous .poloidal i theta))
    (heightRate packet.previous theta)

def retainedRate (packet : TransferWords) (theta : ℝ) : CommonState :=
  state (mask (kept packet .poloidal) (fun i => cellRate packet.previous .poloidal i theta))
    (heightRate packet.previous theta)

def discardedRate (packet : TransferWords) (theta : ℝ) : CommonState :=
  state (mask (lost packet .poloidal) (fun i => cellRate packet.previous .poloidal i theta)) 0

theorem state_partition (packet : TransferWords) (theta : ℝ) :
    currentState packet theta = retainedState packet theta + discardedState packet theta := by
  funext coordinate
  cases coordinate with
  | inl i => exact congrFun (mask_partition packet .poloidal
      (fun j => cellValue packet.previous .poloidal j theta)) i
  | inr i => simp [currentState, retainedState, discardedState, state]

theorem rate_partition (packet : TransferWords) (theta : ℝ) :
    currentRate packet theta = retainedRate packet theta + discardedRate packet theta := by
  funext coordinate
  cases coordinate with
  | inl i => exact congrFun (mask_partition packet .poloidal
      (fun j => cellRate packet.previous .poloidal j theta)) i
  | inr i => simp [currentRate, retainedRate, discardedRate, state]

theorem poloidal_contact (values : Fin 8 → ℝ) :
    spatial .poloidal values = FiniteObservation.polynomial values := by
  unfold spatial FiniteObservation.polynomial
  apply Finset.sum_congr rfl
  intro i _
  rw [IntegratedLegendre.poloidal_first_eight]
  rfl

theorem slope_contact (values : Fin 8 → ℝ) (height r : ℝ) :
    FiniteObservation.slopeRow 8 r (state values height) =
      (spatial .poloidal values).derivative.eval r := by
  rw [FiniteObservation.slopeRow_eq, poloidal_contact]
  rfl

theorem third_contact (values : Fin 8 → ℝ) (height r : ℝ) :
    FiniteObservation.thirdRow 8 r (state values height) =
      (spatial .poloidal values).derivative.derivative.derivative.eval r := by
  rw [FiniteObservation.thirdRow_eq, poloidal_contact]
  rfl

theorem retained_height (transfer : Transfer) (mode : Fin 3) (phase : Fin 2) :
    heightValue (Capture.packet transfer mode phase).previous 1 =
      wordValue (Capture.packet transfer mode phase).retained_height.val := by
  rw [height_endpoint]
  cases method : transfer.previous.method <;>
    simp [Capture.packet, Capture.endpointMode, Capture.Original.captured,
      Capture.Original.descriptor, method, FreeSurfaceResponseDetailSource.Commit.endpoint,
      FreeSurfaceResponseDetailSource.Commit.endpointIndex, ArrayFacts.entry,
      FreeSurfaceResponseSource.Capture.arrayAt]
  all_goals rfl

theorem retained_state_capture (transfer : Transfer) (mode : Fin 3) (phase : Fin 2) :
    retainedState (Capture.packet transfer mode phase) 1 =
      state (decoded (Capture.packet transfer mode phase).retained_poloidal)
        (wordValue (Capture.packet transfer mode phase).retained_height.val) := by
  funext coordinate
  cases coordinate with
  | inl i => exact (captured_retained transfer mode phase .poloidal i).symm
  | inr i => exact retained_height transfer mode phase

def receiptPacket (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) : RowWords :=
  FreeSurfaceResponseSource.Capture.captured receipt mode phase 0#usize .Kinematic

theorem successor_capture (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
      ok (some (receiptPacket receipt mode phase)) := by
  apply FreeSurfaceResponseSource.Capture.receipt_call
  · cases receipt.method <;> decide
  · trivial

def receiptState (row : RowWords) (theta : ℝ) : CommonState :=
  state (fun i => if i.val < (entry row.order 0).val then cellValue row .poloidal i theta else 0)
    (heightValue row theta)

def receiptRate (row : RowWords) (theta : ℝ) : CommonState :=
  state (fun i => if i.val < (entry row.order 0).val then cellRate row .poloidal i theta else 0)
    (heightRate row theta)

theorem cell_start (row : RowWords) (sector : Sector) (i : Fin 8) :
    cellValue row sector i 0 = decoded (sectorSource row sector) i := by
  by_cases method : row.temporal.stages.val = 1 <;>
    simp [cellValue, sectorCoefficients, temporalCoefficients, method,
      ResidualMoments.path, ResidualMoments.eulerCoefficients, ResidualMoments.radauCoefficients,
      Fin.sum_univ_three]

theorem height_start (row : RowWords) : heightValue row 0 = wordValue row.source_height.val := by
  by_cases method : row.temporal.stages.val = 1 <;>
    simp [heightValue, heightCoefficients, temporalCoefficients, method,
      ResidualMoments.path, ResidualMoments.eulerCoefficients, ResidualMoments.radauCoefficients,
      Fin.sum_univ_three]

/-- These are handoff premises about the actual captured source. Capture alone
does not prove the complete native State::transfer invariant. Loads may change.
-/
structure SuccessorMatches (transfer : Transfer) (successor : Receipt) : Prop where
  parameters : successor.operator.«parameters».bits = transfer.previous.operator.«parameters».bits
  order : successor.operator.order = transfer.target.order
  time : successor.start.bits = transfer.time.bits
  poloidal : ∀ mode phase, (receiptPacket successor mode phase).source_poloidal =
    (Capture.packet transfer mode phase).retained_poloidal
  transverse : ∀ mode phase, (receiptPacket successor mode phase).source_transverse =
    (Capture.packet transfer mode phase).retained_transverse
  height : ∀ mode phase, (receiptPacket successor mode phase).source_height =
    (Capture.packet transfer mode phase).retained_height

theorem successor_same_state (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor) (mode : Fin 3) (phase : Fin 2) :
    receiptState (receiptPacket successor mode phase) 0 =
      retainedState (Capture.packet transfer mode phase) 1 := by
  rw [retained_state_capture]
  funext coordinate
  cases coordinate with
  | inl i =>
    simp only [receiptState, state, Sum.elim_inl, cell_start, sectorSource, handoff.poloidal]
    have target : (entry (receiptPacket successor mode phase).order 0).val =
        (entry (Capture.packet transfer mode phase).target_order 0).val := by
      change successor.operator.order.poloidal.val = transfer.target.order.poloidal.val
      rw [handoff.order]
    rw [target]
    by_cases active : i.val < (entry (Capture.packet transfer mode phase).target_order 0).val
    · rw [if_pos active]
    · rw [if_neg active]
      change 0 = decoded (sectorRetained (Capture.packet transfer mode phase) .poloidal) i
      rw [captured_retained]
      have absent : ¬kept (Capture.packet transfer mode phase) .poloidal i :=
        fun chosen => active chosen.2
      simp only [mask, if_neg absent]
  | inr i => simp [receiptState, state, height_start, handoff.height]

theorem copied_pressure_partition (packet : Fin 2 → TransferWords) (p : Parameters)
    (k : Frequency) (r theta : ℝ) :
    StoredPressureObservation.rawPressure p k r (fun phase => currentState (packet phase) theta)
        (fun phase => currentRate (packet phase) theta) =
      StoredPressureObservation.rawPressure p k r (fun phase => retainedState (packet phase) theta)
          (fun phase => retainedRate (packet phase) theta) +
        StoredPressureObservation.rawPressure p k r (fun phase => discardedState (packet phase) theta)
          (fun phase => discardedRate (packet phase) theta) ∧
    StoredPressureObservation.rawNormalStress p k r (fun phase => currentState (packet phase) theta)
        (fun phase => currentRate (packet phase) theta) =
      StoredPressureObservation.rawNormalStress p k r (fun phase => retainedState (packet phase) theta)
          (fun phase => retainedRate (packet phase) theta) +
        StoredPressureObservation.rawNormalStress p k r (fun phase => discardedState (packet phase) theta)
          (fun phase => discardedRate (packet phase) theta) := by
  constructor <;> apply PiLp.ext <;> intro phase
  all_goals simp only [StoredPressureObservation.rawPressure, StoredPressureObservation.rawNormalStress,
    PressureTransfer.phasePressure, PressureTransfer.phaseNormalStress,
    FiniteObservation.phaseSlope, FiniteObservation.phaseThird,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    state_partition, rate_partition, map_add]
  all_goals ring

def parameters (transfer : Transfer)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) : Parameters :=
  (FreeSurfaceResponseSource.Admission.originalWords
    transfer.previous.operator.«parameters».bits admitted).parameters

/-- The right rate is reconstructed from the successor's own captured stages.
Even zero state discrepancy leaves this signed pressure correction.
-/
theorem successor_rate_correction (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (mode : Fin 3) (r : ℝ) :
    let p := parameters transfer admitted
    let k := responseBand.frequency mode
    let old := fun phase => retainedState (Capture.packet transfer mode phase) 1
    let oldRate := fun phase => retainedRate (Capture.packet transfer mode phase) 1
    let next := fun phase => receiptState (receiptPacket successor mode phase) 0
    let nextRate := fun phase => receiptRate (receiptPacket successor mode phase) 0
    StoredPressureObservation.rawPressure p k r next nextRate -
        StoredPressureObservation.rawPressure p k r old oldRate = WithLp.toLp 2 (fun phase =>
      -(p.physical.1.density / (p.waveSquare k * p.physical.1.depth)) *
        (FiniteObservation.slopeRow 8 r (nextRate phase) - FiniteObservation.slopeRow 8 r (oldRate phase))) ∧
      StoredPressureObservation.rawNormalStress p k r next nextRate -
        StoredPressureObservation.rawNormalStress p k r old oldRate =
          -(StoredPressureObservation.rawPressure p k r next nextRate -
            StoredPressureObservation.rawPressure p k r old oldRate) := by
  dsimp only
  have same : (fun phase => receiptState (receiptPacket successor mode phase) 0) =
      fun phase => retainedState (Capture.packet transfer mode phase) 1 :=
    funext (successor_same_state transfer successor handoff mode)
  rw [same]
  exact StoredPressureObservation.same_state_unequal_rates _ _ _ _ _ _

theorem actual_transfer_observation (transfer : Transfer) (successor : Receipt)
    (counts : Capture.admitted transfer) (handoff : SuccessorMatches transfer successor)
    (mode : Fin 3) (phase : Fin 2) :
    free_surface.response.detail.DetailTransfer.capture transfer
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) =
      ok (some (Capture.packet transfer mode phase)) ∧
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture successor
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
      ok (some (receiptPacket successor mode phase)) ∧
    receiptState (receiptPacket successor mode phase) 0 =
      retainedState (Capture.packet transfer mode phase) 1 ∧
    successor.operator.«parameters».bits = transfer.previous.operator.«parameters».bits :=
  ⟨Capture.capture_call transfer mode phase counts, successor_capture successor mode phase,
    successor_same_state transfer successor handoff mode phase, handoff.parameters⟩

def pressureJump (transfer : Transfer) (successor : Receipt) (p : Parameters)
    (mode : Fin 3) (r : ℝ) : PhaseVector :=
  StoredPressureObservation.rawPressure p (responseBand.frequency mode) r
      (fun phase => receiptState (receiptPacket successor mode phase) 0)
      (fun phase => receiptRate (receiptPacket successor mode phase) 0) -
    StoredPressureObservation.rawPressure p (responseBand.frequency mode) r
      (fun phase => currentState (Capture.packet transfer mode phase) 1)
      (fun phase => currentRate (Capture.packet transfer mode phase) 1)

def stressJump (transfer : Transfer) (successor : Receipt) (p : Parameters)
    (mode : Fin 3) (r : ℝ) : PhaseVector :=
  StoredPressureObservation.rawNormalStress p (responseBand.frequency mode) r
      (fun phase => receiptState (receiptPacket successor mode phase) 0)
      (fun phase => receiptRate (receiptPacket successor mode phase) 0) -
    StoredPressureObservation.rawNormalStress p (responseBand.frequency mode) r
      (fun phase => currentState (Capture.packet transfer mode phase) 1)
      (fun phase => currentRate (Capture.packet transfer mode phase) 1)

def discardedPressure (transfer : Transfer) (p : Parameters) (mode : Fin 3) (r : ℝ) : PhaseVector :=
  StoredPressureObservation.rawPressure p (responseBand.frequency mode) r
    (fun phase => discardedState (Capture.packet transfer mode phase) 1)
    (fun phase => discardedRate (Capture.packet transfer mode phase) 1)

def discardedStress (transfer : Transfer) (p : Parameters) (mode : Fin 3) (r : ℝ) : PhaseVector :=
  StoredPressureObservation.rawNormalStress p (responseBand.frequency mode) r
    (fun phase => discardedState (Capture.packet transfer mode phase) 1)
    (fun phase => discardedRate (Capture.packet transfer mode phase) 1)

def signedRateJump (transfer : Transfer) (successor : Receipt) (p : Parameters)
    (mode : Fin 3) (r : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun phase =>
    (p.physical.1.density / (p.waveSquare (responseBand.frequency mode) * p.physical.1.depth)) *
      (FiniteObservation.slopeRow 8 r (receiptRate (receiptPacket successor mode phase) 0) -
        FiniteObservation.slopeRow 8 r (retainedRate (Capture.packet transfer mode phase) 1)))

theorem switch_identity (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (mode : Fin 3) (r : ℝ) :
    let p := parameters transfer admitted
    pressureJump transfer successor p mode r =
        -discardedPressure transfer p mode r - signedRateJump transfer successor p mode r ∧
      stressJump transfer successor p mode r =
        -discardedStress transfer p mode r + signedRateJump transfer successor p mode r := by
  dsimp only
  obtain ⟨partitionP, partitionT⟩ := copied_pressure_partition
    (fun phase => Capture.packet transfer mode phase) (parameters transfer admitted)
    (responseBand.frequency mode) r 1
  obtain ⟨rateP, rateT⟩ := successor_rate_correction transfer successor handoff admitted mode r
  constructor <;> apply PiLp.ext <;> intro phase
  all_goals have oldP := congrArg (fun v : PhaseVector => v phase) partitionP
  all_goals have oldT := congrArg (fun v : PhaseVector => v phase) partitionT
  all_goals have rightP := congrArg (fun v : PhaseVector => v phase) rateP
  all_goals have rightT := congrArg (fun v : PhaseVector => v phase) rateT
  all_goals simp only [pressureJump, stressJump, discardedPressure, discardedStress, signedRateJump,
    PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at oldP oldT rightP rightT ⊢
  all_goals linarith

/-- Separate observable radii, rather than an orthogonal energy-loss premise. -/
theorem switch_radius (transfer : Transfer) (successor : Receipt)
    (handoff : SuccessorMatches transfer successor)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (mode : Fin 3) (phase : Fin 2) (r P T S : ℝ)
    (pressure : |discardedPressure transfer (parameters transfer admitted) mode r phase| ≤ P)
    (stress : |discardedStress transfer (parameters transfer admitted) mode r phase| ≤ T)
    (rate : |signedRateJump transfer successor (parameters transfer admitted) mode r phase| ≤ S) :
    |pressureJump transfer successor (parameters transfer admitted) mode r phase| ≤ P + S ∧
      |stressJump transfer successor (parameters transfer admitted) mode r phase| ≤ T + S := by
  obtain ⟨pressureEq, stressEq⟩ := switch_identity transfer successor handoff admitted mode r
  constructor
  · rw [pressureEq, PiLp.sub_apply, PiLp.neg_apply]
    exact (abs_sub _ _).trans (add_le_add (by simpa using pressure) rate)
  · rw [stressEq, PiLp.add_apply, PiLp.neg_apply]
    exact (abs_add_le _ _).trans (add_le_add (by simpa using stress) rate)

theorem captured_switch (transfer : Transfer) (successor : Receipt)
    (counts : Capture.admitted transfer) (handoff : SuccessorMatches transfer successor)
    (admitted : FreeSurfaceResponseSource.Admission.AdmittedPrefix
      transfer.previous.operator.«parameters».bits 6) (mode : Fin 3) (phase : Fin 2) (r : ℝ) :
    free_surface.response.detail.DetailTransfer.capture transfer
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) =
      ok (some (Capture.packet transfer mode phase)) ∧
    NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture successor
        (FreeSurfaceResponseSource.Capture.finiteWord mode (by decide))
        (FreeSurfaceResponseSource.Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
      ok (some (receiptPacket successor mode phase)) ∧
    pressureJump transfer successor (parameters transfer admitted) mode r =
        -discardedPressure transfer (parameters transfer admitted) mode r -
          signedRateJump transfer successor (parameters transfer admitted) mode r ∧
    stressJump transfer successor (parameters transfer admitted) mode r =
        -discardedStress transfer (parameters transfer admitted) mode r +
          signedRateJump transfer successor (parameters transfer admitted) mode r := by
  obtain ⟨pressure, stress⟩ := switch_identity transfer successor handoff admitted mode r
  exact ⟨Capture.capture_call transfer mode phase counts, successor_capture successor mode phase,
    pressure, stress⟩

end
end Navier.FreeSurfaceResponseDetail
