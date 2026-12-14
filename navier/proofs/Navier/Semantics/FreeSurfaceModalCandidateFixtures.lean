import Navier.FreeSurface.ObservationRegressions

/-! An actual nonzero stationary primary cell with an exactly rounded endpoint. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateFixtures

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open ObservationRegressions

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def stationaryHeight : free_surface.Q44Phase := ⟨Array.make 2#usize [1#u64, 0#u64]⟩
def stationaryForce : free_surface.Q44Phase := ⟨Array.make 2#usize [2#u64, 0#u64]⟩
def stationaryInitial : free_surface.InitialCore := ⟨.Cubic, stationaryHeight, stationaryForce⟩
def stationaryOwner : free_surface.Producer :=
  { zeroOwner with origin := stationaryInitial, current := stationaryInitial }
def stationaryPayload (index : ℕ) : Std.U8 := if index = 12 ∨ index = 28 then 2#u8 else 0#u8
def stationaryPacket : Slice Std.U8 := AdmissionRegressions.packet stationaryPayload

theorem stationary_byte (index : ℕ) (inside : index < 128) :
    Admission.byteWord stationaryPacket index = AdmissionRegressions.frame stationaryPayload 0#u8 index := by
  unfold Admission.byteWord stationaryPacket AdmissionRegressions.packet AdmissionRegressions.packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

theorem stationary_start : Admission.startPhase stationaryPacket = stationaryForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, stationaryForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      stationary_byte, AdmissionRegressions.frame, stationaryPayload]

theorem stationary_end : Admission.endPhase stationaryPacket = stationaryForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, stationaryForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      stationary_byte, AdmissionRegressions.frame, stationaryPayload]

theorem stationary_amplitude : Admission.AmplitudeAdmitted stationaryForce := by
  norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
    stationaryForce, Array.make, Word.wordValue]

theorem stationary_admitted : Admission.PacketAdmitted stationaryPacket 0#u16 stationaryForce := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [stationaryPacket, AdmissionRegressions.packet, AdmissionRegressions.packetBytes]
  · constructor
    · intro index inside
      rw [stationary_byte _ (by omega)]
      simp only [AdmissionRegressions.frame, if_pos inside]
    · norm_num [stationary_byte, AdmissionRegressions.frame]
  · norm_num [Admission.littleEndian, Finset.sum_range_succ, stationary_byte, AdmissionRegressions.frame]
  · norm_num [stationary_byte, AdmissionRegressions.frame]
  · intro index lower upper
    rw [stationary_byte _ upper]
    simp [AdmissionRegressions.frame, stationaryPayload, show ¬index < 8 by omega,
      show index ≠ 10 by omega, show index ≠ 11 by omega, show ¬index < 12 by omega,
      show index ≠ 12 by omega, show index ≠ 28 by omega]
  · rw [Admission.Continuous, stationary_start]
    exact ⟨rfl, rfl⟩
  · rw [stationary_start]
    exact stationary_amplitude
  · rw [stationary_end]
    exact stationary_amplitude
  · rw [stationary_start, stationary_end]
    norm_num [Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
      stationaryForce, Array.make]

theorem stationary_invariant : Success.OwnerInvariant stationaryOwner := by
  refine ⟨unit_parameters_admitted, stationary_amplitude, ?_, zero_owner_invariant.2.2.2⟩
  simp [stationaryOwner, stationaryInitial, zeroOwner, unitParameters,
    Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord, stationaryHeight,
    stationaryForce, Array.make, Word.wordValue]

def stationaryReconstruction : free_surface.CellReconstruction :=
  ⟨unitParameters, stationaryInitial, stationaryHeight, stationaryHeight,
    stationaryForce, stationaryForce, .Cubic, .Cubic, 0#u16⟩

theorem stationary_actual :
    ∃ receipt after remaining,
      free_surface.commit.Producer.advance stationaryOwner stationaryPacket ⟨1#u32⟩ = ok (.Ok receipt, after, remaining) ∧
      Success.ReceiptMeaning stationaryOwner stationaryPacket receipt ∧
      receipt.reconstruction = stationaryReconstruction := by
  have noSwap : Success.swap stationaryPacket = false := by
    norm_num [Success.swap, stationary_byte, AdmissionRegressions.frame]
  have events : SuccessWindow.events stationaryOwner.ledger = List.replicate 513 0 :=
    SuccessWindow.new_events _ (by rfl)
  have window : (SuccessWindow.events stationaryOwner.ledger).tail.sum + (Success.swap stationaryPacket).toNat ≤ 4 := by
    simp [events, noSwap]
  obtain ⟨receipt, after, remaining, actual, _, _, _, _, _, _, _, meaning⟩ :=
    Success.step_total stationaryOwner stationaryPacket ⟨1#u32⟩ stationary_invariant stationary_admitted (by decide) window
  have saved := meaning
  obtain ⟨piece, _, _, pieceMeaning, parameters, origin, etaStart, forceStart, forceEnd,
    oldChart, sequence, chartCall, _, _, _, _, _⟩ := meaning
  have chart : receipt.reconstruction.chart = .Cubic := by
    have swap : piece.swap = false := pieceMeaning.2.2.trans noSwap
    rw [swap] at chartCall
    exact Result.ok.inj chartCall.symm
  have etaEnd : receipt.reconstruction.eta_end = stationaryHeight := by
    obtain ⟨halfPiece, halfBeta, halfMeaning, _, rounded⟩ := Success.receipt_half_unit _ _ receipt saved
    have force : halfPiece.force_start = stationaryForce := halfMeaning.1.trans stationary_start
    apply Success.phase_eq
    intro index
    apply Word.wordValue_injective
    have bound := (rounded index).1
    have qZero : Evolution.qNumerator stationaryOwner.parameters halfPiece.force_start stationaryOwner.current.eta index = 0 := by
      rw [force]
      fin_cases index <;> norm_num [Evolution.qNumerator, stationaryOwner, zeroOwner, unitParameters,
        stationaryInitial, stationaryHeight, stationaryForce, Evolution.phaseWord, Array.make, Word.wordValue]
    have denominator : stationaryOwner.parameters.kappa_denominator.val = 1 := rfl
    simp only [qZero, denominator, zero_mul, Nat.one_mul] at bound
    norm_num at bound
    have zeroDiff : (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end index) -
        Word.wordValue (Evolution.phaseWord stationaryHeight index)).natAbs = 0 := by
      change (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end index) -
        Word.wordValue (Evolution.phaseWord stationaryOwner.current.eta index)).natAbs = 0
      omega
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp zeroDiff)
  have startForce : receipt.reconstruction.force_start = stationaryForce := forceStart.trans (pieceMeaning.1.trans stationary_start)
  have endForce : receipt.reconstruction.force_end = stationaryForce := forceEnd.trans (pieceMeaning.2.1.trans stationary_end)
  have shape : receipt.reconstruction = stationaryReconstruction := by
    cases h : receipt.reconstruction
    simp_all [stationaryReconstruction, stationaryOwner, stationaryInitial, zeroOwner]
  exact ⟨receipt, after, remaining, actual, saved, shape⟩

def tinyForce : free_surface.Q44Phase := ⟨Array.make 2#usize [1#u64, 18446744073709551615#u64]⟩

def rampPayload (later : Bool) (index : ℕ) : Std.U8 :=
  if later then
    if index = 12 then 1#u8 else if 20 ≤ index ∧ index < 28 then 255#u8 else 0#u8
  else if index = 28 then 1#u8 else if 36 ≤ index ∧ index < 44 then 255#u8 else 0#u8

def rampPacket (later event : Bool) : Slice Std.U8 :=
  AdmissionRegressions.packetBytes (fun index => if index = 8 then (if later then 1#u8 else 0#u8)
    else AdmissionRegressions.frame (rampPayload later) (if event then 1#u8 else 0#u8) index)

theorem ramp_byte (later event : Bool) (index : ℕ) (inside : index < 128) :
    Admission.byteWord (rampPacket later event) index =
      (if index = 8 then (if later then 1#u8 else 0#u8)
        else AdmissionRegressions.frame (rampPayload later) (if event then 1#u8 else 0#u8) index) := by
  unfold Admission.byteWord rampPacket AdmissionRegressions.packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

theorem ramp_start (later event : Bool) :
    Admission.startPhase (rampPacket later event) = if later then tinyForce else AdmissionRegressions.zeroPhase := by
  cases later <;> apply Success.phase_eq <;> intro i <;> fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, tinyForce, AdmissionRegressions.zeroPhase, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      ramp_byte, AdmissionRegressions.frame, rampPayload]

theorem ramp_end (later event : Bool) :
    Admission.endPhase (rampPacket later event) = if later then AdmissionRegressions.zeroPhase else tinyForce := by
  cases later <;> apply Success.phase_eq <;> intro i <;> fin_cases i <;> apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, tinyForce, AdmissionRegressions.zeroPhase, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      ramp_byte, AdmissionRegressions.frame, rampPayload]

theorem ramp_admitted (later event : Bool) :
    Admission.PacketAdmitted (rampPacket later event) (if later then 1#u16 else 0#u16)
      (if later then tinyForce else AdmissionRegressions.zeroPhase) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [rampPacket, AdmissionRegressions.packetBytes]
  · constructor
    · intro index inside
      rw [ramp_byte _ _ _ (by omega)]
      simp [show index ≠ 8 by omega, AdmissionRegressions.frame, inside]
    · norm_num [ramp_byte, AdmissionRegressions.frame]
  · cases later <;> norm_num [Admission.littleEndian, Finset.sum_range_succ, ramp_byte, AdmissionRegressions.frame]
  · cases event <;> norm_num [ramp_byte, AdmissionRegressions.frame]
  · intro index lower upper
    rw [ramp_byte _ _ _ upper]
    simp [show index ≠ 8 by omega, AdmissionRegressions.frame, show ¬index < 8 by omega,
      show index ≠ 10 by omega, show index ≠ 11 by omega, show ¬index < 12 by omega,
      rampPayload, show index ≠ 12 by omega, show index ≠ 28 by omega,
      show ¬index < 28 by omega, show ¬index < 44 by omega]
  · rw [Admission.Continuous, ramp_start]
    cases later <;> exact ⟨rfl, rfl⟩
  · rw [ramp_start]
    cases later <;> norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · rw [ramp_end]
    cases later <;> norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · rw [ramp_start, ramp_end]
    cases later <;> norm_num [Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
      tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]

theorem ramp_swap (later event : Bool) : Success.swap (rampPacket later event) = event := by
  cases event <;> norm_num [Success.swap, ramp_byte, AdmissionRegressions.frame]

def rampInitial (chart : free_surface.Chart) : free_surface.InitialCore :=
  ⟨chart, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩

def rampOwner (chart : free_surface.Chart) : free_surface.Producer :=
  { zeroOwner with origin := rampInitial chart, current := rampInitial chart }

theorem ramp_invariant (chart : free_surface.Chart) : Success.OwnerInvariant (rampOwner chart) := by
  exact ⟨zero_owner_invariant.1, zero_owner_invariant.2.1, zero_owner_invariant.2.2.1, zero_owner_invariant.2.2.2⟩

theorem ramp_legal (chart : free_surface.Chart) (firstEvent secondEvent : Bool) :
    Success.LegalPrefix (rampOwner chart).sequence (rampOwner chart).current.force
      (SuccessWindow.events (rampOwner chart).ledger) [rampPacket false firstEvent, rampPacket true secondEvent] := by
  have history : SuccessWindow.events (rampOwner chart).ledger = List.replicate 513 0 :=
    SuccessWindow.new_events _ (by rfl)
  refine ⟨ramp_admitted false firstEvent, ?_, ?_⟩
  · simp only [Success.nextEvents, history, ramp_swap, List.tail_replicate]
    cases firstEvent <;> norm_num
  · refine ⟨?_, ?_, True.intro⟩
    · have next : Success.nextSequence (rampOwner chart).sequence = 1#u16 := rfl
      simpa only [ramp_end, Bool.false_eq_true, ↓reduceIte, next] using ramp_admitted true secondEvent
    · simp only [Success.nextEvents, history, ramp_swap, List.tail_replicate]
      cases firstEvent <;> cases secondEvent <;> norm_num

theorem zero_initial_rounding (chart : free_surface.Chart) (event : Bool) (receipt : free_surface.CellReceipt)
    (meaning : Success.ReceiptMeaning (rampOwner chart) (rampPacket false event) receipt) :
    receipt.reconstruction.eta_end = AdmissionRegressions.zeroPhase := by
  obtain ⟨piece, beta, pieceMeaning, _, rounded⟩ := Success.receipt_half_unit _ _ receipt meaning
  have force : piece.force_start = AdmissionRegressions.zeroPhase := by
    simpa only [ramp_start, Bool.false_eq_true, ↓reduceIte] using pieceMeaning.1
  apply Success.phase_eq
  intro index
  apply Word.wordValue_injective
  have bound := (rounded index).1
  have current : Evolution.phaseWord (rampOwner chart).current.eta index = 0#u64 := by fin_cases index <;> rfl
  have qZero : Evolution.qNumerator (rampOwner chart).parameters piece.force_start (rampOwner chart).current.eta index = 0 := by
    rw [force]
    fin_cases index <;> norm_num [Evolution.qNumerator, rampOwner, rampInitial, zeroOwner, unitParameters,
      Evolution.phaseWord, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  have denominator : (rampOwner chart).parameters.kappa_denominator.val = 1 := rfl
  simp only [current, qZero, denominator, zero_mul, Nat.one_mul, show Word.wordValue 0#u64 = 0 from rfl,
    sub_zero, Int.natAbs_mul] at bound
  norm_num at bound
  have zeroValue : (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end index)).natAbs = 0 := by omega
  have target : Word.wordValue (Evolution.phaseWord AdmissionRegressions.zeroPhase index) = 0 := by fin_cases index <;> rfl
  rw [target]
  exact Int.natAbs_eq_zero.mp zeroValue

/-- Two actual source cells exercise affine forcing and a later chart event.
The returned view is constructed from the admitted prefix, not supplied meanings. -/
theorem ramp_actual (chart : free_surface.Chart) (firstEvent secondEvent : Bool) :
    ∃ first second final remaining,
      ∃ execution : Success.Executed (rampOwner chart) ⟨2#u32⟩
        [rampPacket false firstEvent, rampPacket true secondEvent] [first, second] final remaining,
        Nonempty (Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView execution) ∧
        first.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
        first.reconstruction.eta_end = AdmissionRegressions.zeroPhase ∧
        second.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
        first.reconstruction.force_start = AdmissionRegressions.zeroPhase ∧
        first.reconstruction.force_end = tinyForce ∧ second.reconstruction.force_start = tinyForce ∧
        second.reconstruction.force_end = AdmissionRegressions.zeroPhase ∧
        first.reconstruction.parameters = unitParameters ∧ second.reconstruction.parameters = unitParameters ∧
        second.reconstruction.old_chart = first.reconstruction.chart ∧
        second.reconstruction.chart = (if secondEvent then Navier.Semantics.FreeSurfaceSourceCharges.oppositeChart
          first.reconstruction.chart else first.reconstruction.chart) := by
  obtain ⟨receipts, final, remaining, execution, _⟩ := Success.prefix_total
    [rampPacket false firstEvent, rampPacket true secondEvent] (rampOwner chart) ⟨2#u32⟩
      (ramp_invariant chart) (ramp_legal chart firstEvent secondEvent) (by change 2 ≤ 2; omega)
  cases execution with
  | @cons _ _ _ _ _ _ _ _ first _ firstCall firstMeaning tail =>
    cases tail with
    | @cons _ _ _ _ _ _ _ _ second _ secondCall secondMeaning tail =>
      cases tail
      let execution := Success.Executed.cons firstCall firstMeaning (.cons secondCall secondMeaning (.nil _ _))
      have views := Navier.Semantics.FreeSurfaceSourcePrefix.execution_view execution (ramp_invariant chart)
        (ramp_legal chart firstEvent secondEvent) (by change 2 ≤ 2; omega)
      obtain ⟨view⟩ := views
      have rounded := zero_initial_rounding chart firstEvent _ firstMeaning
      have secondSaved := secondMeaning
      obtain ⟨piece1, _, _, pm1, parameters1, _, eta1, force10, force11, _, _, _, _, _, _, _, _⟩ := firstMeaning
      obtain ⟨piece2, _, _, pm2, _, _, _, force20, force21, _, _, _, _, _, _, _, _⟩ := secondMeaning
      have raw := Navier.Semantics.FreeSurfaceSourceJoin.consecutive_raw_fields _ _ _ _ _ _ _ _ _ _ _
        (view.invariant 0).2.2.2.1 (view.actual 0) (view.actual 1)
        (view.admitted 1) (view.meaning 0) (view.meaning 1)
      have sameParameters : second.reconstruction.parameters = first.reconstruction.parameters := raw.1
      have sameHeight : second.reconstruction.eta_start = first.reconstruction.eta_end := raw.2.1
      have sameChart : second.reconstruction.old_chart = first.reconstruction.chart := raw.2.2.2.1
      have chart2 := Navier.Semantics.FreeSurfaceSourceCharges.receipt_chart_transition _ _ _ secondSaved
      rw [ramp_swap, sameChart] at chart2
      refine ⟨_, _, _, _, execution, ⟨view⟩, eta1, rounded, sameHeight.trans rounded,
        ?_, ?_, ?_, ?_, parameters1, sameParameters.trans parameters1, sameChart, chart2⟩
      · simpa only [ramp_start, Bool.false_eq_true, ↓reduceIte] using force10.trans pm1.1
      · simpa only [ramp_end, Bool.false_eq_true, ↓reduceIte] using force11.trans pm1.2.1
      · simpa only [ramp_start, ↓reduceIte] using force20.trans pm2.1
      · simpa only [ramp_end, ↓reduceIte] using force21.trans pm2.2.1

end Navier.Semantics.FreeSurfaceModalCandidateFixtures
