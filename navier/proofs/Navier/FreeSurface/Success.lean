import Navier.FreeSurface.Admission
import Navier.FreeSurface.Evolution
import Navier.FreeSurface.Boundary
import Navier.FreeSurface.SuccessWindow

/-! Legal byte prefixes and normal execution of the emitted producer. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceSource

namespace Navier.FreeSurface.Success

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def ParametersAdmitted (parameters : free_surface.Parameters24) : Prop :=
  Admission.RatiosAdmitted parameters.ratios ∧
    parameters.kappa_numerator.val = Admission.kappaNumerator parameters.ratios ∧
    parameters.kappa_denominator.val = Admission.kappaDenominator parameters.ratios

theorem parameters_of_constructor (ratios : Admission.Ratios) (parameters : free_surface.Parameters24)
    (actual : free_surface.profile.Parameters24.new ratios = ok (.Ok parameters)) :
    ParametersAdmitted parameters := by
  obtain ⟨admitted, stored, kn, kd⟩ := Admission.parameters_of_success ratios parameters actual
  exact ⟨by simpa only [stored] using admitted, by simpa only [stored] using kn,
    by simpa only [stored] using kd⟩

theorem parameter_bounds (parameters : free_surface.Parameters24) (admitted : ParametersAdmitted parameters) :
    parameters.kappa_numerator.val < 2 ^ 73 ∧ 0 < parameters.kappa_denominator.val ∧
      parameters.kappa_denominator.val < 2 ^ 72 ∧
      ((199 : ℝ) / 200) ^ 2 + 199 / 200 ≤ Evolution.kappa parameters ∧
      Evolution.kappa parameters ≤ ((201 : ℝ) / 200) ^ 2 + 201 / 200 := by
  obtain ⟨_, kn, positive, kd⟩ := Admission.kappa_bounds parameters.ratios admitted.1
  have comparison := Admission.kappa_comparison_bounds parameters.ratios admitted.1
  simp only [← admitted.2.1, ← admitted.2.2] at kn positive kd comparison
  refine ⟨kn, positive, kd, ?_, ?_⟩
  · unfold Evolution.kappa
    have bound := (Rat.cast_le (K := ℝ)).mpr comparison.1
    simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using bound
  · unfold Evolution.kappa
    have bound := (Rat.cast_le (K := ℝ)).mpr comparison.2
    simpa only [Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using bound

theorem phaseWord_eq (phase : free_surface.Q44Phase) (index : Fin 2) :
    Admission.phaseWord phase index.val = Evolution.phaseWord phase index := by
  have inside : index.val < phase.words.val.length := by simpa using index.isLt
  simp only [Admission.phaseWord, getElem!_pos phase.words.val index.val inside, Evolution.phaseWord]

theorem amplitude_norm (phase : free_surface.Q44Phase) :
    Admission.AmplitudeAdmitted phase ↔ ‖Evolution.phaseVector phase‖ ≤ 23 * 2 ^ 31 := by
  have norm : (Admission.phaseNormSquared phase : ℤ) =
      Word.wordValue (Evolution.phaseWord phase 0) ^ 2 + Word.wordValue (Evolution.phaseWord phase 1) ^ 2 := by
    simp only [Admission.phaseNormSquared, ← phaseWord_eq phase 0, ← phaseWord_eq phase 1,
      Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs, Fin.val_zero, Fin.val_one]
  have ball := EvolutionBounds.integer_ball (fun index => Word.wordValue (Evolution.phaseWord phase index))
    (23 * 2 ^ 31)
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ball
  change _ ↔ ‖EvolutionBounds.scaled (fun index => Word.wordValue (Evolution.phaseWord phase index)) 1‖ ≤ _
  norm_num only [] at ⊢
  rw [← ball, ← norm]
  unfold Admission.AmplitudeAdmitted
  exact_mod_cast Iff.rfl (a := Admission.phaseNormSquared phase ≤ (23 * 2 ^ 31) ^ 2)

theorem slew_norm (start finish : free_surface.Q44Phase) :
    Admission.SlewAdmitted start finish ↔
      ‖Evolution.phaseVector finish - Evolution.phaseVector start‖ ≤ 2 ^ 27 := by
  let difference := fun index => Word.wordValue (Evolution.phaseWord finish index) -
    Word.wordValue (Evolution.phaseWord start index)
  have norm : (Admission.differenceNormSquared start finish : ℤ) = difference 0 ^ 2 + difference 1 ^ 2 := by
    simp only [Admission.differenceNormSquared, ← phaseWord_eq finish 0, ← phaseWord_eq finish 1,
      ← phaseWord_eq start 0, ← phaseWord_eq start 1, difference,
      Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs, Fin.val_zero, Fin.val_one]
  have vectors : Evolution.phaseVector finish - Evolution.phaseVector start = EvolutionBounds.scaled difference 1 := by
    ext index
    simp only [PiLp.sub_apply, Evolution.phaseVector_apply, EvolutionBounds.scaled,
      WithLp.ofLp_toLp, Nat.cast_one, div_one, difference, Int.cast_sub]
  have ball := EvolutionBounds.integer_ball difference (2 ^ 27)
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at ball
  rw [vectors]
  norm_num only [] at ⊢
  rw [← ball, ← norm]
  unfold Admission.SlewAdmitted
  exact_mod_cast Iff.rfl (a := Admission.differenceNormSquared start finish ≤ (2 ^ 27) ^ 2)

theorem phase_eq (left right : free_surface.Q44Phase)
    (same : ∀ index, Evolution.phaseWord left index = Evolution.phaseWord right index) : left = right := by
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      congr 1
      apply Subtype.ext
      apply List.ext_getElem
      · simp only [left.property, right.property]
      · intro index leftInside rightInside
        exact same ⟨index, by simpa using leftInside⟩

theorem continuous_eq (bytes : Slice Std.U8) (previous : free_surface.Q44Phase)
    (continuous : Admission.Continuous bytes previous) : Admission.startPhase bytes = previous := by
  apply phase_eq
  intro index
  rw [← phaseWord_eq, ← phaseWord_eq]
  fin_cases index
  · exact continuous.1
  · exact continuous.2

def OwnerInvariant (owner : free_surface.Producer) : Prop :=
  ParametersAdmitted owner.parameters ∧ Admission.AmplitudeAdmitted owner.current.force ∧
    Evolution.QBall owner.parameters owner.current.force owner.current.eta ∧ Ledger.Bounded owner.ledger

theorem prepare_returns (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (position : owner.ledger.position.val < 513) :
    ∃ reply back after, free_surface.commit.Producer.prepare owner bytes budget = ok (reply, back, after) := by
  obtain ⟨charged, after, chargeCall, _⟩ := Boundary.charge_total budget
  unfold free_surface.commit.Producer.prepare
  simp only [chargeCall, bind_tc_ok]
  cases charged with
  | Err error => exact ⟨.Err error, _, after, rfl⟩
  | Ok chargedUnit =>
    obtain ⟨parsed, parseCall, _⟩ := Admission.admit_exact bytes owner.sequence owner.current.force
    simp only [parseCall, bind_tc_ok]
    cases parsed with
    | Err error => exact ⟨.Err error, _, after, rfl⟩
    | Ok piece =>
      obtain ⟨candidate, candidateCall⟩ := Evolution.candidate_returns owner piece
      simp only [candidateCall, bind_tc_ok]
      cases candidate with
      | Err error => exact ⟨.Err error, _, after, rfl⟩
      | Ok reconstruction =>
        obtain ⟨charge, chargedCall, _⟩ := Ledger.chart_charge_bound reconstruction.chart piece.swap
        obtain ⟨totals, totalsCall⟩ := Ledger.prospective_returns owner.ledger charge position
        simp only [chargedCall, totalsCall, bind_tc_ok]
        cases totals with
        | Err error => exact ⟨.Err error, _, after, rfl⟩
        | Ok totals => exact ⟨.Ok ⟨owner, reconstruction, charge, totals⟩, _, after, rfl⟩

theorem advance_returns (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (position : owner.ledger.position.val < 513) :
    ∃ reply after debited, free_surface.commit.Producer.advance owner bytes budget = ok (reply, after, debited) := by
  obtain ⟨reply, back, after, prepare⟩ := prepare_returns owner bytes budget position
  cases reply with
  | Err error => exact ⟨.Err error, owner, after, Boundary.refusal_restores owner bytes budget after error back prepare⟩
  | Ok prepared =>
    obtain ⟨receipt, committed, actual, _⟩ :=
      Boundary.advance_prepared owner bytes budget after prepared back prepare position
    exact ⟨.Ok receipt, committed.state, after, actual⟩

theorem constructor_returns (parameters : free_surface.Parameters24) (initial : free_surface.InitialCore) :
    ∃ reply, free_surface.evolution.Producer.new parameters initial = ok reply := by
  obtain ⟨height, heightCall, _⟩ := Evolution.height_range_exact initial.eta
  unfold free_surface.evolution.Producer.new
  simp! only [heightCall, bind_tc_ok]
  cases height with
  | Err error => exact ⟨.Err error, rfl⟩
  | Ok _ =>
    obtain ⟨amplitude, amplitudeCall, _⟩ := Admission.amplitude_exact initial.force
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, amplitudeCall, bind_tc_ok]
    cases amplitude with
    | Err error => exact ⟨.Err error, rfl⟩
    | Ok _ =>
      obtain ⟨q, qCall⟩ := Evolution.q_numerators_returns parameters initial.force initial.eta
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, qCall, bind_tc_ok]
      cases q with
      | Err error => exact ⟨.Err error, rfl⟩
      | Ok _ =>
        obtain ⟨ledger, ledgerCall, _⟩ := Ledger.new_bounded
        refine ⟨.Ok ⟨parameters, initial, initial, ledger, 0#u16⟩, ?_⟩
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, ledgerCall, bind_tc_ok]

theorem constructor_total (parameters : free_surface.Parameters24) (initial : free_surface.InitialCore)
    (admitted : ParametersAdmitted parameters) (amplitude : Admission.AmplitudeAdmitted initial.force)
    (ball : Evolution.QBall parameters initial.force initial.eta) :
    ∃ ledger, free_surface.evolution.Producer.new parameters initial =
        ok (.Ok ⟨parameters, initial, initial, ledger, 0#u16⟩) ∧
      OwnerInvariant ⟨parameters, initial, initial, ledger, 0#u16⟩ ∧
      free_surface.ledger.Ledger.new = ok ledger := by
  obtain ⟨kn, positive, kd, lower, _⟩ := parameter_bounds parameters admitted
  have height := Evolution.height_bound_of_ball parameters initial.force initial.eta positive
    (by nlinarith only [lower]) ((amplitude_norm _).mp amplitude) ball
  have heightCall := Evolution.height_range_admitted initial.eta height
  obtain ⟨reply, amplitudeCall, meaning⟩ := Admission.amplitude_exact initial.force
  have amplitudeCall : free_surface.packet.amplitude initial.force = ok (.Ok ()) := by
    cases reply with
    | Ok returnedUnit => cases returnedUnit; exact amplitudeCall
    | Err error => exact False.elim (meaning.2 amplitude)
  obtain ⟨q, qCall, _, _⟩ := Evolution.q_numerators_admitted parameters initial.force initial.eta
    kn kd (Evolution.height_bound_of_amplitude _ ((amplitude_norm _).mp amplitude)) height ball
  obtain ⟨ledger, ledgerCall, bounded⟩ := Ledger.new_bounded
  refine ⟨ledger, ?_, ⟨admitted, amplitude, ball, bounded⟩, ledgerCall⟩
  simp! only [free_surface.evolution.Producer.new, heightCall, amplitudeCall, qCall, ledgerCall,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]

def swap (bytes : Slice Std.U8) : Bool := decide (Admission.byteWord bytes 11 = 1#u8)

theorem charge_events (chart : free_surface.Chart) (event : Bool) (charge : free_surface.CellCharge)
    (actual : free_surface.profile.Chart.charge chart event = ok charge) : charge.events.val = event.toNat := by
  cases chart <;> cases event <;>
    simp [free_surface.profile.Chart.charge, free_surface.profile.EVENT_JUMP_Q64] at actual <;>
    cases actual <;> rfl

def ReceiptMeaning (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) : Prop :=
  ∃ piece beta q,
    Admission.PieceMeaning bytes piece ∧
    receipt.reconstruction.parameters = owner.parameters ∧ receipt.reconstruction.origin = owner.origin ∧
    receipt.reconstruction.eta_start = owner.current.eta ∧
    receipt.reconstruction.force_start = piece.force_start ∧ receipt.reconstruction.force_end = piece.force_end ∧
    receipt.reconstruction.old_chart = owner.current.chart ∧ receipt.reconstruction.sequence = owner.sequence ∧
    free_surface.evolution.chart_after owner.current.chart piece.swap = ok receipt.reconstruction.chart ∧
    free_surface.profile.Chart.beta_q48 receipt.reconstruction.chart = ok beta ∧
    Evolution.QMeaning owner.parameters piece.force_start owner.current.eta q ∧
    (∀ index, reference.free_surface.advance (Evolution.phaseWord owner.current.eta index)
      (Word.component q index) beta owner.parameters.kappa_denominator =
        ok (.Ok (Evolution.phaseWord receipt.reconstruction.eta_end index))) ∧
    free_surface.profile.Chart.charge receipt.reconstruction.chart piece.swap = ok receipt.charge ∧
    (∀ field, Ledger.totalValue field receipt.totals =
      Ledger.sum field (Ledger.nextRing owner.ledger receipt.charge).val)

theorem receipt_nearest_even (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (meaning : ReceiptMeaning owner bytes receipt) :
    ∃ piece beta q, Admission.PieceMeaning bytes piece ∧
      Evolution.QMeaning owner.parameters piece.force_start owner.current.eta q ∧
      free_surface.profile.Chart.beta_q48 receipt.reconstruction.chart = ok beta ∧
      ∀ index, ∃ delta,
        reference.free_surface.increment (Word.component q index) beta owner.parameters.kappa_denominator = ok (.Ok delta) ∧
        Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end index) =
          Word.wordValue (Evolution.phaseWord owner.current.eta index) + Word.signedValue delta ∧
        Navier.Semantics.NearestRounding.NearestEven ((Word.component q index).magnitude.val * beta.val)
          (owner.parameters.kappa_denominator.val * 2 ^ 53) delta.magnitude.val ∧
        Word.signedValue delta =
          (if (Word.component q index).negative then -(delta.magnitude.val : ℤ) else delta.magnitude.val) ∧
        Word.Canonical delta := by
  obtain ⟨piece, beta, q, pieceMeaning, _, _, _, _, _, _, _, _, betaCall, qMeaning, advances, _, _⟩ := meaning
  refine ⟨piece, beta, q, pieceMeaning, qMeaning, betaCall, ?_⟩
  intro index
  obtain ⟨delta, deltaCall, value, nearest, sign, canonical, _⟩ :=
    Word.advance_of_success (Evolution.phaseWord owner.current.eta index)
      (Evolution.phaseWord receipt.reconstruction.eta_end index) (Word.component q index)
      beta owner.parameters.kappa_denominator (advances index)
  exact ⟨delta, deltaCall, value, nearest, sign, canonical⟩

theorem receipt_half_unit (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (meaning : ReceiptMeaning owner bytes receipt) :
    ∃ piece beta, Admission.PieceMeaning bytes piece ∧
      free_surface.profile.Chart.beta_q48 receipt.reconstruction.chart = ok beta ∧
      ∀ index, let difference := Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end index) -
          Word.wordValue (Evolution.phaseWord owner.current.eta index)
        let distance := (difference * (owner.parameters.kappa_denominator.val * 2 ^ 53 : ℕ) -
          Evolution.qNumerator owner.parameters piece.force_start owner.current.eta index * beta.val).natAbs
        2 * distance ≤ owner.parameters.kappa_denominator.val * 2 ^ 53 ∧
          (2 * distance = owner.parameters.kappa_denominator.val * 2 ^ 53 → difference.natAbs % 2 = 0) := by
  obtain ⟨piece, beta, q, pieceMeaning, _, _, _, _, _, _, _, _, betaCall, qMeaning, advances, _, _⟩ := meaning
  refine ⟨piece, beta, pieceMeaning, betaCall, ?_⟩
  intro index
  have exactRounding := Word.advance_half_unit (Evolution.phaseWord owner.current.eta index)
    (Evolution.phaseWord receipt.reconstruction.eta_end index) (Word.component q index)
    beta owner.parameters.kappa_denominator (advances index)
  rw [(qMeaning index).1] at exactRounding
  exact exactRounding

theorem step_total (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (invariant : OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (available : 0 < budget.remaining.val)
    (window : (SuccessWindow.events owner.ledger).tail.sum + (swap bytes).toNat ≤ 4) :
    ∃ receipt after debited, free_surface.commit.Producer.advance owner bytes budget =
        ok (.Ok receipt, after, debited) ∧ OwnerInvariant after ∧
      after.parameters = owner.parameters ∧ after.origin = owner.origin ∧
      after.current.force = Admission.endPhase bytes ∧
      after.sequence.val = (owner.sequence.val + 1) % 65536 ∧
      SuccessWindow.events after.ledger = (SuccessWindow.events owner.ledger).tail ++ [(swap bytes).toNat] ∧
      debited.remaining.val + 1 = budget.remaining.val ∧ ReceiptMeaning owner bytes receipt := by
  obtain ⟨kn, positive, kd, lower, upper⟩ := parameter_bounds owner.parameters invariant.1
  obtain ⟨piece, parsed, pieceMeaning⟩ := Admission.admit_total bytes owner.sequence owner.current.force admitted
  have checks := admitted
  simp only [Admission.PacketAdmitted, Admission.PacketChecks, Admission.ChecksPass] at checks
  obtain ⟨_, _, _, _, _, continuous, amplitude0, amplitude1, slew, _⟩ := checks
  have start : piece.force_start = owner.current.force := pieceMeaning.1.trans (continuous_eq bytes _ continuous)
  have force0 : Admission.AmplitudeAdmitted piece.force_start := by simpa only [pieceMeaning.1] using amplitude0
  have force1 : Admission.AmplitudeAdmitted piece.force_end := by simpa only [pieceMeaning.2.1] using amplitude1
  have slewBound : ‖Evolution.phaseVector piece.force_end - Evolution.phaseVector piece.force_start‖ ≤ 2 ^ 27 := by
    apply (slew_norm _ _).mp
    simpa only [pieceMeaning.1, pieceMeaning.2.1] using slew
  have initialBall : Evolution.QBall owner.parameters piece.force_start owner.current.eta := by
    simpa only [start] using invariant.2.2.1
  obtain ⟨chart, beta, q, etaEnd, chartCall, betaCall, _, qMeaning, advances, finalBall, _, candidate⟩ :=
    Evolution.candidate_total owner piece kn kd positive lower upper
      ((amplitude_norm _).mp force0) ((amplitude_norm _).mp force1) initialBall slewBound
  let reconstruction : free_surface.CellReconstruction :=
    ⟨owner.parameters, owner.origin, owner.current.eta, etaEnd, piece.force_start,
      piece.force_end, owner.current.chart, chart, owner.sequence⟩
  obtain ⟨charge, chargeCall, chargeBound⟩ := Ledger.chart_charge_bound chart piece.swap
  have event : charge.events.val = (swap bytes).toNat :=
    (charge_events chart piece.swap charge chargeCall).trans (congrArg Bool.toNat pieceMeaning.2.2)
  have eventLimit : Ledger.sum .events (Ledger.nextRing owner.ledger charge).val ≤ 4 := by
    rw [SuccessWindow.next_events_sum owner.ledger charge invariant.2.2.2.1, event]
    exact window
  obtain ⟨totals, proposed, fields⟩ := Ledger.prospective_total owner.ledger charge invariant.2.2.2 chargeBound eventLimit
  obtain ⟨debited, back, prepare, spent⟩ := Boundary.prepare_of_calls owner bytes budget piece
    reconstruction charge totals available parsed candidate chargeCall proposed
  let prepared : free_surface.PreparedCell := ⟨owner, reconstruction, charge, totals⟩
  obtain ⟨receipt, committed, advanced, committedMeaning, _⟩ :=
    Boundary.advance_prepared owner bytes budget debited prepared back prepare invariant.2.2.2.1
  obtain ⟨receiptRecon, receiptCharge, receiptTotals, _, _, _, parametersAfter, originAfter,
    currentAfter, sequenceAfter, ringAfter, totalsAfter, positionAfter, positionBound⟩ := committedMeaning
  have boundedAfter : Ledger.Bounded committed.state.ledger := by
    refine ⟨positionBound, ?_, ?_, ?_⟩
    · intro field
      rw [totalsAfter, fields field, ringAfter]
      rfl
    · rw [ringAfter]
      exact (Ledger.next_ring_caps owner.ledger charge invariant.2.2.2 chargeBound eventLimit).1
    · rw [ringAfter]
      exact eventLimit
  refine ⟨receipt, committed.state, debited, advanced, ?_, parametersAfter, originAfter, ?_,
    sequenceAfter, ?_, spent, ?_⟩
  · refine ⟨?_, ?_, ?_, boundedAfter⟩
    · simpa only [parametersAfter] using invariant.1
    · rw [currentAfter]
      exact force1
    · rw [parametersAfter, currentAfter]
      exact finalBall
  · rw [currentAfter]
    exact pieceMeaning.2.1
  · have history := SuccessWindow.updated_events owner.ledger committed.state.ledger charge
      invariant.2.2.2.1 ringAfter positionAfter
    simpa only [event] using history
  · refine ⟨piece, beta, q, pieceMeaning, ?_⟩
    rw [receiptRecon, receiptCharge, receiptTotals]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, chartCall, betaCall, qMeaning, advances, chargeCall, fields⟩

def nextSequence (sequence : Std.U16) : Std.U16 := ⟨BitVec.ofNat 16 (sequence.val + 1)⟩

theorem nextSequence_value (sequence : Std.U16) : (nextSequence sequence).val = (sequence.val + 1) % 65536 := rfl

def nextEvents (history : List ℕ) (event : Bool) : List ℕ := history.tail ++ [event.toNat]

/-- The history is the chronological 513-cell FIFO, initially filled with zero events. -/
def LegalPrefix (sequence : Std.U16) (previous : free_surface.Q44Phase) (history : List ℕ) :
    List (Slice Std.U8) → Prop
  | [] => True
  | bytes :: rest => Admission.PacketAdmitted bytes sequence previous ∧
      (nextEvents history (swap bytes)).sum ≤ 4 ∧
      LegalPrefix (nextSequence sequence) (Admission.endPhase bytes) (nextEvents history (swap bytes)) rest

inductive Executed : free_surface.Producer → free_surface.UpdateBudget → List (Slice Std.U8) →
    List free_surface.CellReceipt → free_surface.Producer → free_surface.UpdateBudget → Prop where
  | nil (owner : free_surface.Producer) (budget : free_surface.UpdateBudget) : Executed owner budget [] [] owner budget
  | cons {owner after final : free_surface.Producer} {budget debited remaining : free_surface.UpdateBudget}
      {bytes : Slice Std.U8} {rest : List (Slice Std.U8)} {receipt : free_surface.CellReceipt}
      {receipts : List free_surface.CellReceipt}
      (actual : free_surface.commit.Producer.advance owner bytes budget = ok (.Ok receipt, after, debited))
      (meaning : ReceiptMeaning owner bytes receipt)
      (tail : Executed after debited rest receipts final remaining) :
      Executed owner budget (bytes :: rest) (receipt :: receipts) final remaining

theorem prefix_total (packets : List (Slice Std.U8)) (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : OwnerInvariant owner)
    (legal : LegalPrefix owner.sequence owner.current.force (SuccessWindow.events owner.ledger) packets)
    (available : packets.length ≤ budget.remaining.val) :
    ∃ receipts after remaining, Executed owner budget packets receipts after remaining ∧
      OwnerInvariant after ∧ receipts.length = packets.length ∧
      remaining.remaining.val + packets.length = budget.remaining.val ∧
      after.parameters = owner.parameters ∧ after.origin = owner.origin := by
  induction packets generalizing owner budget with
  | nil => exact ⟨[], owner, budget, .nil owner budget, invariant, rfl, by simp, rfl, rfl⟩
  | cons bytes rest induction =>
    obtain ⟨admitted, window, tailLegal⟩ := legal
    have positive : 0 < budget.remaining.val := by simp only [List.length_cons] at available; omega
    have nextWindow : (SuccessWindow.events owner.ledger).tail.sum + (swap bytes).toNat ≤ 4 := by
      simpa only [nextEvents, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] using window
    obtain ⟨receipt, after, debited, actual, afterInvariant, parametersAfter, originAfter, forceAfter,
      sequenceAfter, historyAfter, spent, meaning⟩ := step_total owner bytes budget invariant admitted positive nextWindow
    have sequence : after.sequence = nextSequence owner.sequence := UScalar.eq_of_val_eq sequenceAfter
    have legalAfter : LegalPrefix after.sequence after.current.force (SuccessWindow.events after.ledger) rest := by
      rw [sequence, forceAfter, historyAfter]
      exact tailLegal
    obtain ⟨receipts, final, remaining, executed, finalInvariant, length, debit, parametersFinal, originFinal⟩ :=
      induction after debited afterInvariant legalAfter (by simp only [List.length_cons] at available; omega)
    refine ⟨receipt :: receipts, final, remaining, .cons actual meaning executed, finalInvariant, ?_, ?_,
      parametersFinal.trans parametersAfter, originFinal.trans originAfter⟩
    · simp only [List.length_cons, length]
    · simp only [List.length_cons]
      omega

theorem constructor_prefix_total (ratios : Admission.Ratios) (initial : free_surface.InitialCore)
    (packets : List (Slice Std.U8)) (budget : free_surface.UpdateBudget)
    (ratiosAdmitted : Admission.RatiosAdmitted ratios)
    (amplitude : Admission.AmplitudeAdmitted initial.force)
    (initialBall : ∀ parameters, Admission.ParametersMeaning ratios parameters →
      Evolution.QBall parameters initial.force initial.eta)
    (legal : LegalPrefix 0#u16 initial.force (List.replicate 513 0) packets)
    (available : packets.length ≤ budget.remaining.val) :
    ∃ parameters owner receipts after remaining,
      free_surface.profile.Parameters24.new ratios = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters initial = ok (.Ok owner) ∧
      Executed owner budget packets receipts after remaining ∧ OwnerInvariant after ∧
      receipts.length = packets.length ∧ remaining.remaining.val + packets.length = budget.remaining.val ∧
      after.parameters = parameters ∧ after.origin = initial := by
  obtain ⟨parameters, parameterCall, parameterMeaning⟩ := Admission.parameters_total ratios ratiosAdmitted
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := constructor_total parameters initial
    (parameters_of_constructor ratios parameters parameterCall) amplitude (initialBall parameters parameterMeaning)
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have history := SuccessWindow.new_events ledger ledgerCall
  obtain ⟨receipts, after, remaining, executed, finalInvariant, length, debit, parametersAfter, originAfter⟩ :=
    prefix_total packets owner budget invariant (by simpa only [owner, history] using legal) available
  exact ⟨parameters, owner, receipts, after, remaining, parameterCall, constructor, executed, finalInvariant,
    length, debit, parametersAfter, originAfter⟩

theorem packet_refusal_spends (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (error : free_surface.Error)
    (available : 0 < budget.remaining.val)
    (refused : Admission.FirstFailure (Admission.PacketChecks bytes owner.sequence owner.current.force) error) :
    ∃ after, free_surface.commit.Producer.advance owner bytes budget = ok (.Err error, owner, after) ∧
      after.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨after, charged, spent⟩ := Boundary.charge_positive budget available
  have parsed := Admission.admit_refuses bytes owner.sequence owner.current.force error refused
  have prepare : free_surface.commit.Producer.prepare owner bytes budget = ok (.Err error, (fun _ => owner), after) := by
    simp only [free_surface.commit.Producer.prepare, charged, parsed, bind_tc_ok]
    rfl
  exact ⟨after, Boundary.refusal_restores owner bytes budget after error (fun _ => owner) prepare, spent⟩

end Navier.FreeSurface.Success
