import Navier.FreeSurface.ObservationExecution
import Navier.FreeSurface.ObservationAccuracy
import Navier.FreeSurface.SuccessRegressions
import Navier.FreeSurface.BoundaryRegressions

/-! Kernel-checked concrete constructor, source-step and observation controls. -/

open Aeneas Aeneas.Std Result ControlFlow NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationRegressions

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

def unitParameters : free_surface.Parameters24 :=
  ⟨AdmissionRegressions.uniformRatios 1#u32 1#u32, 2#u128, 1#u128⟩

def zeroInitial : free_surface.InitialCore :=
  ⟨.Cubic, AdmissionRegressions.zeroPhase, AdmissionRegressions.zeroPhase⟩

def zeroOwner : free_surface.Producer :=
  ⟨unitParameters, zeroInitial, zeroInitial,
    ⟨Array.repeat 513#usize free_surface.ledger.ZERO_CHARGE, 0#usize, free_surface.ledger.ZERO_TOTALS⟩,
    0#u16⟩

theorem unit_parameters_admitted : Success.ParametersAdmitted unitParameters := by
  refine ⟨?_, ?_, ?_⟩
  · intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [unitParameters, Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
        Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]
  · norm_num [unitParameters, Admission.kappaNumerator, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]
  · norm_num [unitParameters, Admission.kappaDenominator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

theorem unit_parameters_actual :
    free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) =
      ok (.Ok unitParameters) := by
  obtain ⟨returned, actual, stored, numerator, denominator⟩ := Admission.parameters_total
    (AdmissionRegressions.uniformRatios 1#u32 1#u32) unit_parameters_admitted.1
  have num : returned.kappa_numerator = 2#u128 := by
    apply UScalar.eq_of_val_eq
    simpa only [unitParameters] using numerator.trans unit_parameters_admitted.2.1.symm
  have den : returned.kappa_denominator = 1#u128 := by
    apply UScalar.eq_of_val_eq
    simpa only [unitParameters] using denominator.trans unit_parameters_admitted.2.2.symm
  have same : returned = unitParameters := by cases returned; simp_all [unitParameters]
  simpa only [same] using actual

theorem zero_owner_invariant : Success.OwnerInvariant zeroOwner := by
  refine ⟨unit_parameters_admitted, ?_, ?_, ?_⟩
  · norm_num [zeroOwner, zeroInitial, Admission.AmplitudeAdmitted, Admission.phaseNormSquared,
      Admission.phaseWord, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · simp [zeroOwner, zeroInitial, Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · obtain ⟨ledger, called, bounded⟩ := Ledger.new_bounded
    have same : ledger = zeroOwner.ledger := Result.ok.inj (called.symm.trans (by rfl))
    simpa only [same] using bounded

theorem zero_owner_actual :
    free_surface.evolution.Producer.new unitParameters zeroInitial = ok (.Ok zeroOwner) := by
  obtain ⟨ledger, called, _, ledgerCall⟩ := Success.constructor_total unitParameters zeroInitial
    zero_owner_invariant.1 zero_owner_invariant.2.1 zero_owner_invariant.2.2.1
  have same : ledger = zeroOwner.ledger := Result.ok.inj (ledgerCall.symm.trans (by rfl))
  simpa only [same, zeroOwner] using called

def singleMass : Slice free_surface.observation.CellMass := ⟨[⟨7#u32, 3#u32⟩], by simp; scalar_tac⟩
def singleShutter : free_surface.observation.Shutter :=
  ⟨(Array.repeat 513#usize (⟨0#u32, 0#u32⟩ : free_surface.observation.CellMass)).set 0#usize ⟨7#u32, 3#u32⟩,
    1#usize, 7#u64, 3#u64⟩

theorem single_shutter_actual :
    free_surface.observation.Shutter.new singleMass = ok (.Ok singleShutter) := by
  let stored := Array.repeat 513#usize (⟨0#u32, 0#u32⟩ : free_surface.observation.CellMass)
  have length : Slice.len singleMass = 1#usize := UScalar.eq_of_val_eq (by rfl)
  have updated : Array.update stored 0#usize ⟨7#u32, 3#u32⟩ =
      ok (stored.set 0#usize ⟨7#u32, 3#u32⟩) := by
    obtain ⟨next, called, same⟩ := Aeneas.Std.WP.spec_imp_exists
      (Array.update_spec stored 0#usize ⟨7#u32, 3#u32⟩ (by simp [stored]))
    simpa only [same] using called
  have advanced : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
    obtain ⟨next, called, value⟩ := Aeneas.Std.WP.spec_imp_exists
      (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : next = 1#usize := by scalar_tac
    simpa only [same] using called
  have first : free_surface.observation.Shutter.new_loop.body singleMass stored 0#u64 0#u64 0#usize =
      ok (cont (stored.set 0#usize ⟨7#u32, 3#u32⟩, 7#u64, 3#u64, 1#usize)) := by
    simp only [free_surface.observation.Shutter.new_loop.body, length, if_pos (by scalar_tac : 0#usize < 1#usize)]
    have read : Slice.index_usize singleMass 0#usize = ok (⟨7#u32, 3#u32⟩ : free_surface.observation.CellMass) := by rfl
    simp only [read, bind_tc_ok, if_neg (by decide : ¬3#u32 > 7#u32), lift, updated, advanced]
    rfl
  have finished : free_surface.observation.Shutter.new_loop.body singleMass
      (stored.set 0#usize ⟨7#u32, 3#u32⟩) 7#u64 3#u64 1#usize = ok (done (.Ok singleShutter)) := by
    simp only [free_surface.observation.Shutter.new_loop.body, length, if_neg (by scalar_tac : ¬1#usize < 1#usize),
      if_neg (by decide : (7#u64) ≠ 0#u64)]
    rfl
  have notEmpty : core.slice.Slice.is_empty singleMass = ok false := by rfl
  have room : ¬1#usize > free_surface.observation.CELLS := by
    unfold free_surface.observation.CELLS free_surface.WINDOW_CELLS NavierFreeSurfaceSource.free_surface.WINDOW_CELLS
    scalar_tac
  simp only [free_surface.observation.Shutter.new, notEmpty, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, length]
  rw [if_neg room]
  unfold free_surface.observation.Shutter.new_loop
  change loop (fun (a, o, c, i) => free_surface.observation.Shutter.new_loop.body singleMass a o c i)
    (stored, 0#u64, 0#u64, 0#usize) = _
  rw [loop]
  dsimp only
  rw [first]
  dsimp only
  rw [loop]
  dsimp only
  rw [finished]

def zeroCoverageMass : Slice free_surface.observation.CellMass := ⟨[⟨7#u32, 0#u32⟩], by simp; scalar_tac⟩
def zeroCoverageShutter : free_surface.observation.Shutter :=
  ⟨(Array.repeat 513#usize (⟨0#u32, 0#u32⟩ : free_surface.observation.CellMass)).set 0#usize ⟨7#u32, 0#u32⟩,
    1#usize, 7#u64, 0#u64⟩

theorem zero_coverage_shutter_actual :
    free_surface.observation.Shutter.new zeroCoverageMass = ok (.Ok zeroCoverageShutter) := by
  let stored := Array.repeat 513#usize (⟨0#u32, 0#u32⟩ : free_surface.observation.CellMass)
  have length : Slice.len zeroCoverageMass = 1#usize := UScalar.eq_of_val_eq (by rfl)
  have updated : Array.update stored 0#usize ⟨7#u32, 0#u32⟩ =
      ok (stored.set 0#usize ⟨7#u32, 0#u32⟩) := by
    obtain ⟨next, called, same⟩ := Aeneas.Std.WP.spec_imp_exists
      (Array.update_spec stored 0#usize ⟨7#u32, 0#u32⟩ (by simp [stored]))
    simpa only [same] using called
  have advanced : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
    obtain ⟨next, called, value⟩ := Aeneas.Std.WP.spec_imp_exists
      (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : next = 1#usize := by scalar_tac
    simpa only [same] using called
  have first : free_surface.observation.Shutter.new_loop.body zeroCoverageMass stored 0#u64 0#u64 0#usize =
      ok (cont (stored.set 0#usize ⟨7#u32, 0#u32⟩, 7#u64, 0#u64, 1#usize)) := by
    simp only [free_surface.observation.Shutter.new_loop.body, length, if_pos (by scalar_tac : 0#usize < 1#usize)]
    have read : Slice.index_usize zeroCoverageMass 0#usize = ok (⟨7#u32, 0#u32⟩ : free_surface.observation.CellMass) := by rfl
    simp only [read, bind_tc_ok, if_neg (by decide : ¬0#u32 > 7#u32), lift, updated, advanced]
    rfl
  have finished : free_surface.observation.Shutter.new_loop.body zeroCoverageMass
      (stored.set 0#usize ⟨7#u32, 0#u32⟩) 7#u64 0#u64 1#usize = ok (done (.Ok zeroCoverageShutter)) := by
    simp only [free_surface.observation.Shutter.new_loop.body, length, if_neg (by scalar_tac : ¬1#usize < 1#usize),
      if_neg (by decide : (7#u64) ≠ 0#u64)]
    rfl
  have notEmpty : core.slice.Slice.is_empty zeroCoverageMass = ok false := by rfl
  have room : ¬1#usize > free_surface.observation.CELLS := by
    unfold free_surface.observation.CELLS free_surface.WINDOW_CELLS NavierFreeSurfaceSource.free_surface.WINDOW_CELLS
    scalar_tac
  simp only [free_surface.observation.Shutter.new, notEmpty, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, length]
  rw [if_neg room]
  unfold free_surface.observation.Shutter.new_loop
  change loop (fun (a, o, c, i) => free_surface.observation.Shutter.new_loop.body zeroCoverageMass a o c i)
    (stored, 0#u64, 0#u64, 0#usize) = _
  rw [loop]
  dsimp only
  rw [first]
  dsimp only
  rw [loop]
  dsimp only
  rw [finished]

def zeroPacket : Slice Std.U8 := AdmissionRegressions.packet AdmissionRegressions.zeroPayload

theorem zero_packet_legal : Success.LegalPrefix zeroOwner.sequence zeroOwner.current.force
    (SuccessWindow.events zeroOwner.ledger) [zeroPacket] := by
  obtain ⟨piece, parsed, meaning, noSwap⟩ := AdmissionRegressions.zero_packet
  have admitted := (Admission.admit_of_success _ _ _ piece parsed).1
  have noEvent : Success.swap zeroPacket = false := meaning.2.2.symm.trans noSwap
  have events : SuccessWindow.events zeroOwner.ledger = List.replicate 513 0 :=
    SuccessWindow.new_events zeroOwner.ledger (by rfl)
  refine ⟨admitted, ?_, True.intro⟩
  simp [Success.nextEvents, noEvent, events]

def cubicCharge : free_surface.CellCharge :=
  ⟨36877368136023967#u128, 199424442726489#u128, 829518518227#u64, 0#u64, 0#u8⟩

theorem zero_receipt_shape (receipt : free_surface.CellReceipt)
    (meaning : Success.ReceiptMeaning zeroOwner zeroPacket receipt) :
    receipt.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
    receipt.reconstruction.eta_end = AdmissionRegressions.zeroPhase ∧ receipt.charge = cubicCharge := by
  obtain ⟨parsed, parseCall, parsedMeaning, noSwap⟩ := AdmissionRegressions.zero_packet
  have checks := (Admission.admit_of_success _ _ _ parsed parseCall).1
  obtain ⟨_, _, _, _, _, continuous, _, _, _, _⟩ := checks
  have startZero := Success.continuous_eq zeroPacket AdmissionRegressions.zeroPhase continuous
  have pieceSwap (piece : free_surface.packet.Piece) (hm : Admission.PieceMeaning zeroPacket piece) :
      piece.swap = false := hm.2.2.trans (parsedMeaning.2.2.symm.trans noSwap)
  have saved := meaning
  obtain ⟨piece, beta, _, pieceMeaning, _, _, etaStart, _, _, _, _, chartCall, _, _, _, chargeCall, _⟩ := meaning
  have chart : receipt.reconstruction.chart = .Cubic := by
    rw [pieceSwap piece pieceMeaning] at chartCall
    exact Result.ok.inj chartCall.symm
  have charge : receipt.charge = cubicCharge := by
    rw [chart, pieceSwap piece pieceMeaning] at chargeCall
    exact Result.ok.inj (chargeCall.symm.trans (by rfl))
  refine ⟨etaStart, ?_, charge⟩
  obtain ⟨halfPiece, halfBeta, halfMeaning, _, rounded⟩ := Success.receipt_half_unit _ _ receipt saved
  have forceStart : halfPiece.force_start = AdmissionRegressions.zeroPhase := halfMeaning.1.trans startZero
  apply Success.phase_eq
  intro index
  apply Word.wordValue_injective
  have bound := (rounded index).1
  have currentZero : Evolution.phaseWord zeroOwner.current.eta index = 0#u64 := by fin_cases index <;> rfl
  have qZero : Evolution.qNumerator zeroOwner.parameters halfPiece.force_start zeroOwner.current.eta index = 0 := by
    rw [forceStart]
    fin_cases index <;> norm_num [Evolution.qNumerator, zeroOwner, unitParameters, zeroInitial,
      Evolution.phaseWord, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  have denominator : zeroOwner.parameters.kappa_denominator.val = 1 := rfl
  have zeroValue : Word.wordValue 0#u64 = 0 := rfl
  simp only [currentZero, qZero, denominator, zeroValue, sub_zero, zero_mul, Nat.one_mul, Int.natAbs_mul] at bound
  norm_num at bound
  have absZero : (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end index)).natAbs = 0 := by
    omega
  have targetZero : Word.wordValue (Evolution.phaseWord AdmissionRegressions.zeroPhase index) = 0 := by
    fin_cases index <;> rfl
  rw [targetZero]
  exact Int.natAbs_eq_zero.mp absZero

def zeroAccumulation : free_surface.observation.Accumulation :=
  ⟨⟨false, 0#u128⟩, ⟨false, 0#u128⟩, cubicCharge.forcing_squared, cubicCharge.residual_squared,
    core.convert.num.FromU128U64.from cubicCharge.kinematic, 0#u128, 0#u64, 0#u64⟩

theorem zero_record_actual (r : free_surface.CellReconstruction)
    (startZero : r.eta_start = AdmissionRegressions.zeroPhase)
    (endZero : r.eta_end = AdmissionRegressions.zeroPhase) :
    free_surface.observation.Accumulation.record free_surface.observation.Accumulation.ZERO
      r cubicCharge 3#u32 true = ok (.Ok zeroAccumulation) := by
  unfold free_surface.observation.Accumulation.record free_surface.observation.Accumulation.ZERO
  rw [startZero, endZero]
  rfl

def initialHistory : Observation.History :=
  ⟨zeroOwner, zeroOwner.current, singleShutter, 0#usize, free_surface.observation.Accumulation.ZERO⟩

theorem initial_history_actual : free_surface.observation.History.new zeroOwner singleShutter = ok initialHistory := rfl

private theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

theorem zero_wrapper_actual :
    ∃ receipt after,
      free_surface.observation.History.advance initialHistory zeroPacket ⟨1#u32⟩ =
        ok (.Ok receipt, after, ⟨0#u32⟩) ∧
      after.accumulation = zeroAccumulation ∧ after.completed = 1#usize ∧
      after.start = zeroOwner.current ∧ after.shutter = singleShutter ∧
      Success.ReceiptMeaning zeroOwner zeroPacket receipt := by
  have window := zero_packet_legal.2.1
  simp only [Success.nextEvents, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at window
  obtain ⟨receipt, sourceAfter, remaining, actual, _, _, _, _, _, _, spent, meaning⟩ :=
    Success.step_total zeroOwner zeroPacket ⟨1#u32⟩ zero_owner_invariant zero_packet_legal.1 (by decide) window
  have empty : remaining = ⟨0#u32⟩ := by
    have zero : remaining.remaining = 0#u32 := by scalar_tac
    cases remaining
    simp_all
  subst remaining
  change NavierFreeSurfaceSource.free_surface.commit.Producer.advance _ _ _ = _ at actual
  unfold NavierFreeSurfaceSource.free_surface.commit.Producer.advance at actual
  obtain ⟨⟨reply, back, debit⟩, prepare, rest⟩ := bind_success _ _ actual
  cases reply with
  | Err error => cases rest
  | Ok prepared =>
    obtain ⟨⟨returned, changed⟩, commit, rest⟩ := bind_success _ _ rest
    cases rest
    obtain ⟨ownerSame, _, _⟩ := (Boundary.prepare_returned _ _ _ _ (.Ok prepared) back prepare).1
    obtain ⟨expected, committed, called, shape⟩ := Boundary.commit_total prepared (by rw [ownerSame]; decide)
    have same := Result.ok.inj (commit.symm.trans called)
    have expectedSame : receipt = expected := congrArg Prod.fst same
    have changedSame : changed = committed := congrArg Prod.snd same
    subst expected committed
    obtain ⟨startZero, endZero, charge⟩ := zero_receipt_shape receipt meaning
    have reconstructionSame : receipt.reconstruction = prepared.reconstruction := shape.1
    have chargeSame : receipt.charge = prepared.charge := shape.2.1
    have record : free_surface.observation.Accumulation.record free_surface.observation.Accumulation.ZERO
        prepared.reconstruction prepared.charge 3#u32 true = ok (.Ok zeroAccumulation) := by
      rw [← reconstructionSame, ← chargeSame, charge]
      exact zero_record_actual _ startZero endZero
    have read : Array.index_usize singleShutter.cells 0#usize =
        ok (⟨7#u32, 3#u32⟩ : free_surface.observation.CellMass) := by
      obtain ⟨value, read, same⟩ := Aeneas.Std.WP.spec_imp_exists
        (Array.index_usize_spec singleShutter.cells 0#usize (by decide))
      simpa [singleShutter, Array.set, same] using read
    have increment : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
      obtain ⟨next, called, value⟩ := Aeneas.Std.WP.spec_imp_exists
        (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      have same : next = 1#usize := by scalar_tac
      simpa only [same] using called
    have room : ¬0#usize ≥ singleShutter.length := by change ¬0#usize ≥ 1#usize; scalar_tac
    refine ⟨receipt, { initialHistory with
      producer := back (.Ok { prepared with state := changed.state }),
      completed := 1#usize, accumulation := zeroAccumulation }, ?_, rfl, rfl, rfl, rfl, meaning⟩
    simp! only [free_surface.observation.History.advance, initialHistory,
      if_neg room, prepare, read, record, commit,
      increment, bind_tc_ok, decide_true]

def lower : Array Std.I32 2#usize := Array.make 2#usize [(-32768)#i32, 0#i32]
def upper : Array Std.I32 2#usize := Array.make 2#usize [32768#i32, 65536#i32]
def rectangle : free_surface.observation.Rectangle := ⟨lower, upper⟩

theorem rectangle_actual : free_surface.observation.Rectangle.new lower upper = ok (.Ok rectangle) := rfl

def request : Observation.Request :=
  ⟨.Rectangle rectangle, .Height,
    ⟨some (.BeforeFirstEvent 1#u32), some 2#u32, some 5#u32, 65536#u32⟩, 131472#u64⟩

def accuracyData : free_surface.observation.AccuracyData :=
  ⟨some 65732#u64, 56342#u64, 75124#u64, 5#u64, 131471#u64⟩

theorem partial_accuracy_actual (history : Observation.History)
    (accumulation : history.accumulation = zeroAccumulation)
    (shutter : history.shutter = singleShutter) (completed : history.completed = 1#usize) :
    free_surface.observation.History.accuracy history request =
      ok (.Pass ⟨history, request, accuracyData⟩) := by
  have computed : free_surface.observation.History.accuracy_data history request = ok (.Ok accuracyData) := by
    unfold free_surface.observation.History.accuracy_data
      free_surface.observation.History.selected_initial free_surface.observation.History.state_radius
    rw [accumulation, shutter, completed]
    unfold free_surface.observation.Q32
    rfl
  exact Observation.accuracy_pass history request accuracyData computed (by decide)

theorem malformed_wrapper_spends_one :
    free_surface.observation.History.advance initialHistory BoundaryRegressions.emptyPacket ⟨2#u32⟩ =
      ok (.Err (.Producer .PacketSize), initialHistory, ⟨1#u32⟩) := by
  obtain ⟨after, called, spent⟩ := Boundary.charge_positive ⟨2#u32⟩ (by decide)
  have same : after = ⟨1#u32⟩ := by
    have one : after.remaining = 1#u32 := by scalar_tac
    cases after
    simp_all
  rw [same] at called
  have parse : free_surface.packet.admit BoundaryRegressions.emptyPacket zeroOwner.sequence
      zeroOwner.current.force = ok (.Err .PacketSize) := by
    apply Admission.admit_refuses
    exact Or.inl ⟨by decide, rfl⟩
  have prepare : free_surface.commit.Producer.prepare zeroOwner BoundaryRegressions.emptyPacket ⟨2#u32⟩ =
      ok (.Err .PacketSize, (fun _ => zeroOwner), ⟨1#u32⟩) := by
    simp only [free_surface.commit.Producer.prepare, NavierFreeSurfaceSource.free_surface.commit.Producer.prepare,
      called, parse, bind_tc_ok]
    rfl
  exact Observation.producer_refusal initialHistory _ _ _ _ _ (by change ¬0#usize ≥ 1#usize; scalar_tac) prepare

/-- A spent malformed attempt, a committed source cell, and a full-shutter
refusal all inhabit the actual transcript; only the committed cell is folded. -/
theorem mixed_attempts_pass :
    ∃ receipt final,
      ObservationExecution.Transcript initialHistory ⟨2#u32⟩
        [BoundaryRegressions.emptyPacket, zeroPacket, BoundaryRegressions.emptyPacket]
        [zeroPacket] [receipt] final ⟨0#u32⟩ ∧
      free_surface.observation.History.accuracy final request = ok (.Pass ⟨final, request, accuracyData⟩) ∧
      final.accumulation = zeroAccumulation ∧ final.completed = 1#usize ∧
      final.start = zeroOwner.current ∧ final.shutter = singleShutter := by
  obtain ⟨receipt, final, actual, accumulation, completed, start, shutter, _⟩ := zero_wrapper_actual
  have full : free_surface.observation.History.advance final BoundaryRegressions.emptyPacket ⟨0#u32⟩ =
      ok (.Err (.OutsideContract .WorkLimit), final, ⟨0#u32⟩) :=
    Observation.full_refusal final _ _ (by rw [shutter, completed]; change 1#usize ≤ 1#usize; scalar_tac)
  exact ⟨receipt, final, .refused malformed_wrapper_spends_one (.committed actual (.refused full (.nil final _))),
    partial_accuracy_actual final accumulation shutter completed, accumulation, completed, start, shutter⟩

theorem equality_is_inconclusive (history : Observation.History)
    (accumulation : history.accumulation = zeroAccumulation)
    (shutter : history.shutter = singleShutter) (completed : history.completed = 1#usize) :
    free_surface.observation.History.accuracy history { request with tolerance_q32 := 131471#u64 } =
      ok (.Inconclusive ⟨history, { request with tolerance_q32 := 131471#u64 }, accuracyData⟩) := by
  have computed : free_surface.observation.History.accuracy_data history
      { request with tolerance_q32 := 131471#u64 } = ok (.Ok accuracyData) := by
    unfold free_surface.observation.History.accuracy_data
      free_surface.observation.History.selected_initial free_surface.observation.History.state_radius
    rw [accumulation, shutter, completed]
    unfold free_surface.observation.Q32
    rfl
  exact Observation.accuracy_inconclusive history _ accuracyData computed (by decide)

theorem component_identity_and_nonzero :
    accuracyData.total_q32.val = accuracyData.covered_q32.val + accuracyData.missing_q32.val + accuracyData.physical_q32.val ∧
    0 < accuracyData.covered_q32.val ∧ 0 < accuracyData.missing_q32.val ∧ 0 < accuracyData.physical_q32.val := by decide

def nullRequest : Observation.Request :=
  ⟨.WholePeriod, .Height, ⟨none, none, some 5#u32, 0#u32⟩, 6#u64⟩

def nullData : free_surface.observation.AccuracyData := ⟨none, 0#u64, 0#u64, 5#u64, 5#u64⟩

theorem null_accuracy_actual (history : Observation.History)
    (shutter : history.shutter = singleShutter) (completed : history.completed = 1#usize) :
    free_surface.observation.History.accuracy history nullRequest = ok (.Pass ⟨history, nullRequest, nullData⟩) := by
  have computed : free_surface.observation.History.accuracy_data history nullRequest = ok (.Ok nullData) := by
    unfold free_surface.observation.History.accuracy_data
    rw [shutter, completed]
    rfl
  exact Observation.accuracy_pass history nullRequest nullData computed (by decide)

theorem zero_coverage_retains_original :
    free_surface.observation.Shutter.original_mass zeroCoverageShutter = ok 7#u64 ∧
    free_surface.observation.Shutter.covered_mass zeroCoverageShutter = ok 0#u64 ∧
    free_surface.observation.Shutter.missing_mass zeroCoverageShutter = ok 7#u64 := by
  exact ⟨rfl, rfl, rfl⟩

end Navier.FreeSurface.ObservationRegressions
