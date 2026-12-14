import Navier.Semantics.FreeSurfaceSourcePrefix
import Navier.Semantics.FreeSurfaceSourceJoinRegressions
import Navier.Semantics.FreeSurfaceSourceStateCertificateRegressions

/-! Finite sums, coherent calls and compatible reference controls. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourcePrefixRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourceStateCertificate FreeSurfaceSourcePrefix
  FreeSurfaceSourceChargesRegressions FreeSurfaceSourceJoinRegressions FreeSurfaceSourceStateCertificateRegressions
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

noncomputable section

theorem empty_prefix_has_no_first_cell (owner : free_surface.Producer) (budget : free_surface.UpdateBudget) :
    Nonempty (ExecutionView (Success.Executed.nil owner budget)) ↔ Success.OwnerInvariant owner := by
  constructor
  · rintro ⟨view⟩
    simpa only [view.owner_first] using view.invariant 0
  · intro invariant
    exact execution_view (.nil owner budget) invariant True.intro (by simp)

theorem singleton_post_pre_conventions (receipt : free_surface.CellReceipt) :
    residualSum [receipt] 1 = receipt.charge.residual_squared.val ∧
      kinematicSum [receipt] 1 = receipt.charge.kinematic.val ∧
      internalJumpSum [receipt] 0 = 0 ∧ allJumpSum [receipt] 1 = receipt.charge.jump.val := by
  simp [residualSum, kinematicSum, internalJumpSum, allJumpSum]

theorem two_cell_charge_specialization (first second : free_surface.CellReceipt) :
    residualSum [first, second] 2 = first.charge.residual_squared.val + second.charge.residual_squared.val ∧
      kinematicSum [first, second] 2 = first.charge.kinematic.val + second.charge.kinematic.val ∧
      internalJumpSum [first, second] 1 = second.charge.jump.val ∧
      allJumpSum [first, second] 2 = first.charge.jump.val + second.charge.jump.val := by
  simp [residualSum, kinematicSum, internalJumpSum, allJumpSum]

theorem chronology_does_not_wrap (start : ℝ) :
    Success.nextSequence 65535#u16 = 0#u16 ∧ cellStart start (65535 + 1) = cellStart start 65535 + step ∧
      cellStart start 65535 < cellStart start (65535 + 1) := by
  refine ⟨(by rfl), cellStart_succ _ _, ?_⟩
  rw [cellStart_succ start 65535]
  exact lt_add_of_pos_right _ (show (0 : ℝ) < step by norm_num [step])

theorem cumulative_sum_retains_evicted_receipt (receipt : free_surface.CellReceipt) :
    residualSum (receipt :: List.replicate 513 receipt) 514 = 514 * receipt.charge.residual_squared.val ∧
      residualSum ((receipt :: List.replicate 513 receipt).drop 1) 513 = 513 * receipt.charge.residual_squared.val := by
  constructor
  · simp only [residualSum, List.take_succ_cons, List.take_replicate, Nat.min_self,
      List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, smul_eq_mul]
    omega
  · simp only [List.drop_succ_cons, List.drop_zero, residualSum, List.take_replicate, Nat.min_self,
      List.map_replicate, List.sum_replicate, smul_eq_mul]

private def packetPayload (index : Fin 3) (constant : Bool) : ℕ → Std.U8 :=
  if constant then signedPayload else rampPayload (index.val == 1)

private def sequenceByte (index : Fin 3) : Std.U8 :=
  if index.val = 0 then 0#u8 else if index.val = 1 then 1#u8 else 2#u8

private def sequenceWord (index : Fin 3) : Std.U16 :=
  if index.val = 0 then 0#u16 else if index.val = 1 then 1#u16 else 2#u16

def prefixPacket (index : Fin 3) (constant event : Bool) : Slice Std.U8 :=
  AdmissionRegressions.packetBytes (fun byte => if byte = 8 then sequenceByte index
    else AdmissionRegressions.frame (packetPayload index constant) (if event then 1#u8 else 0#u8) byte)

def prefixPackets (constant : Bool) : List (Slice Std.U8) :=
  [prefixPacket ⟨0, by decide⟩ constant true, prefixPacket ⟨1, by decide⟩ constant false,
    prefixPacket ⟨2, by decide⟩ constant true]

private def startForce (index : Fin 3) (constant : Bool) : free_surface.Q44Phase :=
  if constant then signedForce else if index.val == 1 then tinyForce else AdmissionRegressions.zeroPhase

private def endForce (index : Fin 3) (constant : Bool) : free_surface.Q44Phase :=
  if constant then signedForce else if index.val == 1 then AdmissionRegressions.zeroPhase else tinyForce

private theorem prefix_byte (index : Fin 3) (constant event : Bool) (byte : ℕ) (inside : byte < 128) :
    Admission.byteWord (prefixPacket index constant event) byte =
      (if byte = 8 then sequenceByte index
        else AdmissionRegressions.frame (packetPayload index constant) (if event then 1#u8 else 0#u8) byte) := by
  unfold Admission.byteWord prefixPacket AdmissionRegressions.packetBytes
  rw [getElem!_pos _ byte (by simpa using inside)]
  simp only [List.getElem_ofFn]

private theorem prefix_start (index : Fin 3) (constant event : Bool) :
    Admission.startPhase (prefixPacket index constant event) = startForce index constant := by
  cases constant <;> fin_cases index <;> apply Success.phase_eq <;> intro phase <;> fin_cases phase <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, startForce, signedForce, tinyForce,
      AdmissionRegressions.zeroPhase, Array.make, Admission.wordLE_value, Admission.littleEndian,
      Finset.sum_range_succ, prefix_byte, AdmissionRegressions.frame, packetPayload, signedPayload, rampPayload]

private theorem prefix_end (index : Fin 3) (constant event : Bool) :
    Admission.endPhase (prefixPacket index constant event) = endForce index constant := by
  cases constant <;> fin_cases index <;> apply Success.phase_eq <;> intro phase <;> fin_cases phase <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, endForce, signedForce, tinyForce,
      AdmissionRegressions.zeroPhase, Array.make, Admission.wordLE_value, Admission.littleEndian,
      Finset.sum_range_succ, prefix_byte, AdmissionRegressions.frame, packetPayload, signedPayload, rampPayload]

private theorem prefix_swap (index : Fin 3) (constant event : Bool) :
    Success.swap (prefixPacket index constant event) = event := by
  cases event <;> norm_num [Success.swap, prefix_byte, AdmissionRegressions.frame]

private theorem prefix_admitted (index : Fin 3) (constant event : Bool) :
    Admission.PacketAdmitted (prefixPacket index constant event) (sequenceWord index)
      (startForce index constant) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [prefixPacket, AdmissionRegressions.packetBytes]
  · constructor
    · intro byte inside
      rw [prefix_byte _ _ _ _ (by omega)]
      simp [show byte ≠ 8 by omega, AdmissionRegressions.frame, inside]
    · norm_num [prefix_byte, AdmissionRegressions.frame]
  · fin_cases index <;> norm_num [Admission.littleEndian, Finset.sum_range_succ, prefix_byte, sequenceByte, sequenceWord, AdmissionRegressions.frame]
  · cases event <;> norm_num [prefix_byte, AdmissionRegressions.frame]
  · intro byte lower upper
    rw [prefix_byte _ _ _ _ upper]
    cases constant <;> cases later : (index.val == 1) <;>
      norm_num [show byte ≠ 8 by omega, AdmissionRegressions.frame, show ¬byte < 8 by omega,
      show byte ≠ 10 by omega, show byte ≠ 11 by omega, show ¬byte < 12 by omega,
      packetPayload, later, signedPayload, rampPayload, show byte ≠ 12 by omega, show byte ≠ 28 by omega,
      show byte ≠ 15 by omega, show byte ≠ 31 by omega, show byte ≠ 23 by omega, show byte ≠ 39 by omega,
      show ¬byte < 28 by omega, show ¬byte < 44 by omega]
  · rw [Admission.Continuous, prefix_start]
    exact ⟨rfl, rfl⟩
  · rw [prefix_start]
    cases constant <;> fin_cases index <;>
      norm_num [startForce, Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
        signedForce, tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · rw [prefix_end]
    cases constant <;> fin_cases index <;>
      norm_num [endForce, Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
        signedForce, tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  · rw [prefix_start, prefix_end]
    cases constant <;> fin_cases index <;>
      norm_num [startForce, endForce, Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
        signedForce, tinyForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]

private theorem prefix_legal (constant : Bool) :
    Success.LegalPrefix 0#u16 (if constant then signedForce else AdmissionRegressions.zeroPhase)
      (List.replicate 513 0) (prefixPackets constant) := by
  have next0 : Success.nextSequence 0#u16 = 1#u16 := by rfl
  have next1 : Success.nextSequence 1#u16 = 2#u16 := by rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simpa [startForce, sequenceWord] using prefix_admitted ⟨0, by decide⟩ constant true
  · simp [Success.nextEvents, prefix_swap]
  · simpa [next0, next1, prefix_end, endForce, startForce, sequenceWord] using
      prefix_admitted ⟨1, by decide⟩ constant false
  · simp [Success.nextEvents, prefix_swap]
  · simpa [next0, next1, prefix_end, endForce, startForce, sequenceWord] using
      prefix_admitted ⟨2, by decide⟩ constant true
  · simp [Success.nextEvents, prefix_swap]


private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

private theorem constructed_view (chart : free_surface.Chart) (constant : Bool) :
    ∃ parameters owner receipts final remaining,
      free_surface.profile.Parameters24.new (AdmissionRegressions.uniformRatios 1#u32 1#u32) = ok (.Ok parameters) ∧
      free_surface.evolution.Producer.new parameters
        ⟨chart, AdmissionRegressions.zeroPhase, if constant then signedForce else AdmissionRegressions.zeroPhase⟩ =
          ok (.Ok owner) ∧
      owner.current.eta = AdmissionRegressions.zeroPhase ∧
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets constant) receipts final remaining,
        ∃ _view : ExecutionView execution, receipts.length = 3 := by
  obtain ⟨parameters, parameterCall, _⟩ := Admission.parameters_total _ unit_ratios
  let initial : free_surface.InitialCore :=
    ⟨chart, AdmissionRegressions.zeroPhase, if constant then signedForce else AdmissionRegressions.zeroPhase⟩
  have amplitude : Admission.AmplitudeAdmitted initial.force := by
    cases constant <;> norm_num [initial, Admission.AmplitudeAdmitted, Admission.phaseNormSquared,
      Admission.phaseWord, signedForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
  have ball : Evolution.QBall parameters initial.force initial.eta := by
    cases constant
    · simp [initial, Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord,
        AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
    · norm_num [initial, Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord,
        signedForce, AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
      nlinarith [sq_nonneg (parameters.kappa_denominator.val : ℤ)]
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := Success.constructor_total parameters initial
    (Success.parameters_of_constructor _ _ parameterCall) amplitude ball
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have legal : Success.LegalPrefix owner.sequence owner.current.force
      (SuccessWindow.events owner.ledger) (prefixPackets constant) := by
    simpa only [owner, SuccessWindow.new_events ledger ledgerCall, initial] using prefix_legal constant
  have available : (prefixPackets constant).length ≤ (⟨3#u32⟩ : free_surface.UpdateBudget).remaining.val := by
    norm_num [prefixPackets]
  obtain ⟨receipts, final, remaining, execution, _, length, _⟩ :=
    Success.prefix_total (prefixPackets constant) owner ⟨3#u32⟩ invariant legal available
  obtain ⟨view⟩ := execution_view execution invariant legal available
  exact ⟨parameters, owner, receipts, final, remaining, parameterCall, constructor, rfl,
    execution, view, by simpa [prefixPackets] using length⟩

private theorem packet_at {owner final : free_surface.Producer} {remaining : free_surface.UpdateBudget}
    {receipts : List free_surface.CellReceipt} {constant : Bool}
    {execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets constant) receipts final remaining}
    (view : ExecutionView execution) (length : receipts.length = 3) (i : Fin receipts.length) :
    view.packet i = prefixPacket ⟨i.val, by omega⟩ constant (i.val != 1) := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with value | value | value <;>
    simp only [ExecutionView.packet, prefixPackets, value, List.getElem_cons_zero,
      List.getElem_cons_succ] <;> rfl

private theorem constant_fields {owner final : free_surface.Producer} {remaining : free_surface.UpdateBudget}
    {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining}
    (view : ExecutionView execution) (length : receipts.length = 3) (i : Fin receipts.length) :
    (view.receipt i).reconstruction.force_start = signedForce ∧
      (view.receipt i).reconstruction.force_end = signedForce := by
  obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, forceEnd, _⟩ := view.meaning i
  have start := pieceMeaning.1
  have finish := pieceMeaning.2.1
  change piece.force_start = Admission.startPhase (view.packet i) at start
  change piece.force_end = Admission.endPhase (view.packet i) at finish
  rw [packet_at view length i, prefix_start] at start
  rw [packet_at view length i, prefix_end] at finish
  exact ⟨by simpa [startForce] using forceStart.trans start,
    by simpa [endForce] using forceEnd.trans finish⟩

theorem three_signed_ramp_source_links (chart : free_surface.Chart) (start : ℝ) :
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets false) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
        prefixSource view (by omega) start ⟨0, by omega⟩ (cellStart start 1) =
          prefixOldBoundary view (by omega) ⟨1, by omega⟩ ∧
        prefixSource view (by omega) start ⟨1, by omega⟩ (cellStart start 2) =
          prefixOldBoundary view (by omega) ⟨2, by omega⟩ ∧
        Success.swap (view.packet ⟨0, by omega⟩) = true ∧
        Success.swap (view.packet ⟨1, by omega⟩) = false ∧
        Success.swap (view.packet ⟨2, by omega⟩) = true ∧
        (view.receipt ⟨0, by omega⟩).reconstruction.force_end = tinyForce ∧
        (view.receipt ⟨1, by omega⟩).reconstruction.force_end = AdmissionRegressions.zeroPhase ∧
        (view.receipt ⟨2, by omega⟩).reconstruction.force_end = tinyForce ∧
        (decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨0, by omega⟩).reconstruction.force_start) 0 ≠
        (decode (view.receipt ⟨1, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨1, by omega⟩).reconstruction.force_start) 0 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 0 = 1 / 2 ^ 44 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 1 = -(1 / 2 ^ 44) := by
  obtain ⟨_, owner, receipts, final, remaining, _, _, _, execution, view, length⟩ := constructed_view chart false
  have finish (i : Fin receipts.length) : (view.receipt i).reconstruction.force_end =
      endForce ⟨i.val, by omega⟩ false := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, _, _, forceEnd, _⟩ := view.meaning i
    have last := pieceMeaning.2.1
    change piece.force_end = Admission.endPhase (view.packet i) at last
    rw [packet_at view length i, prefix_end] at last
    exact forceEnd.trans last
  have beginning (i : Fin receipts.length) : (view.receipt i).reconstruction.force_start =
      startForce ⟨i.val, by omega⟩ false := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, _, _⟩ := view.meaning i
    have first := pieceMeaning.1
    change piece.force_start = Admission.startPhase (view.packet i) at first
    rw [packet_at view length i, prefix_start] at first
    exact forceStart.trans first
  refine ⟨owner, receipts, final, remaining, execution, view, length,
    adjacent_source_join view (by omega) start 0 (by omega),
    adjacent_source_join view (by omega) start 1 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [packet_at view length, prefix_swap]
    rfl
  · rw [packet_at view length, prefix_swap]
    rfl
  · rw [packet_at view length, prefix_swap]
    rfl
  · simpa [endForce] using finish ⟨0, by omega⟩
  · simpa [endForce] using finish ⟨1, by omega⟩
  · simpa [endForce] using finish ⟨2, by omega⟩
  · rw [finish, finish, beginning, beginning]
    norm_num [startForce, endForce, decode_apply, tinyForce, AdmissionRegressions.zeroPhase,
      Evolution.phaseWord, Array.make, Word.wordValue, PiLp.sub_apply]
  · rw [finish]
    simpa [endForce] using signed_ramp_changes_force.2.1
  · rw [finish]
    simpa [endForce] using signed_ramp_changes_force.2.2


theorem cumulative_sum_is_not_fifo_total (receipt : free_surface.CellReceipt)
    (positive : 0 < receipt.charge.residual_squared.val) :
    residualSum ((receipt :: List.replicate 513 receipt).drop 1) 513 <
      residualSum (receipt :: List.replicate 513 receipt) 514 := by
  obtain ⟨whole, rolling⟩ := cumulative_sum_retains_evicted_receipt receipt
  rw [whole, rolling]
  omega

theorem three_cell_equilibrium_prefix_bound (chart : free_surface.Chart) (start : ℝ) :
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
      ∃ nonempty : 0 < receipts.length,
      ∃ reference : (i : Fin receipts.length) → ℝ → W (view.point i),
      ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
        ReferenceEvidence view nonempty start reference U ∧ 0 < ‖U start‖ ∧
        0 < ‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ∧
        (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
        ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 := by
  obtain ⟨_, owner, receipts, final, remaining, _, _, initialHeight, execution, view, length⟩ :=
    constructed_view chart true
  have nonempty : 0 < receipts.length := by omega
  let first : Fin receipts.length := ⟨0, nonempty⟩
  let reference : (i : Fin receipts.length) → ℝ → W (view.point i) :=
    fun i _ => equilibriumForm (view.receipt i).reconstruction (view.parameters i)
  let family : (p : Point) → X p := fun p =>
    encodeState p 0 ((FreeSurfacePhysical.kappa p.1)⁻¹ • decode signedForce)
  let U : ℝ → X (view.point first) := fun _ => family (view.point first)
  have encoded (i : Fin receipts.length) (t : ℝ) :
      stateInclusion (view.point i) (reference i t) = family (view.point i) := by
    change stateInclusion (view.point i)
      (encodeForm (view.point i) 0 ((FreeSurfacePhysical.kappa (view.point i).1)⁻¹ •
        decode (view.receipt i).reconstruction.force_start)) = _
    rw [stateInclusion_encodeForm, (constant_fields view length i).1, map_zero]
  have evidence : ReferenceEvidence view nonempty start reference U := by
    refine ⟨continuousOn_const, fun i => memLp_const _, ?_, ?_⟩
    · intro i
      exact equilibrium_has_original_reference_equation (view.receipt i).reconstruction (view.parameters i)
        (cellStart start i.val) ((constant_fields view length i).2.trans (constant_fields view length i).1.symm)
    · intro i
      apply Filter.Eventually.of_forall
      intro t
      change U t = view.transport nonempty i (stateInclusion (view.point i) (reference i t))
      erw [encoded i t]
      exact (stateTransport_apply (view.point_eq i first) family).symm
  have firstHeight : (view.receipt first).reconstruction.eta_start = AdmissionRegressions.zeroPhase := by
    obtain ⟨_, _, _, _, _, _, heightStart, _⟩ := view.meaning first
    have ownerEq : view.owners first.castSucc = owner := view.owner_first
    exact heightStart.trans ((congrArg (fun p : free_surface.Producer => p.current.eta) ownerEq).trans initialHeight)
  have transportIdentity (state : X (view.point first)) : view.transport nonempty first state = state := by
    change stateTransport (view.point_eq first first) state = state
    have equality : view.point_eq first first = rfl := Subsingleton.elim _ _
    rw [equality]
    rfl
  have nonzeroInitial := signed_equilibrium_initial_error_is_nonzero (view.receipt first).reconstruction
    (view.parameters first) start firstHeight (constant_fields view length first).1
  have sameInitial : U start - prefixSource view nonempty start first start =
      stateInclusion (view.point first) (reference first start) -
        sourceState (view.receipt first).reconstruction (view.parameters first) start start := by
    unfold prefixSource
    rw [cellStart_zero, transportIdentity, encoded first start]
  have positiveU : 0 < ‖U start‖ := by
    apply norm_pos_iff.mpr
    intro zero
    have heightZero := congrArg (fun x => physicalHeight (view.point first) x 0) zero
    simp only [U, family, encodeState_physicalHeight, map_zero, PiLp.zero_apply] at heightZero
    have component : 0 < ((FreeSurfacePhysical.kappa (view.point first).1)⁻¹ • decode signedForce) 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, signed_force_both_phases.1]
      exact mul_pos (inv_pos.mpr (FreeSurfaceStateSpace.kappa_pos _)) (by norm_num)
    exact (ne_of_gt component) heightZero
  refine ⟨owner, receipts, final, remaining, execution, view, length, nonempty, reference, U, evidence, positiveU, ?_,
    prefix_post_bound view nonempty start reference U evidence, prefix_pre_bound view nonempty start reference U evidence⟩
  rw [sameInitial]
  exact nonzeroInitial

section Specializations
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem singleton_actual_prefix_bound (view : ExecutionView execution) (_length : receipts.length = 1)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (t : ℝ) (inside : t ∈ Icc start (start + step)) :
    ‖U t - prefixSource view nonempty start ⟨0, nonempty⟩ t‖ ≤
      Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
        ((view.receipt ⟨0, nonempty⟩).charge.residual_squared.val : ℝ) / 2 ^ 81) +
          ((view.receipt ⟨0, nonempty⟩).charge.kinematic.val : ℝ) / 2 ^ 64 := by
  have firstResidual := residualSum_succ receipts 0 nonempty
  have firstKinematic := kinematicSum_succ receipts 0 nonempty
  have bound := prefix_post_bound view nonempty start reference U evidence ⟨0, nonempty⟩ t
    (by simpa only [cellStart_zero] using inside)
  rw [firstResidual, firstKinematic] at bound
  simpa only [residualSum, kinematicSum, internalJumpSum, List.take_zero, List.map_nil,
    List.sum_nil, Nat.zero_add, Nat.cast_zero, add_zero, ExecutionView.receipt] using bound

theorem two_cell_actual_prefix_bound (view : ExecutionView execution) (length : receipts.length = 2)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (t : ℝ) (inside : t ∈ Icc (cellStart start 1) (cellStart start 1 + step)) :
    ‖U t - prefixSource view nonempty start ⟨1, by omega⟩ t‖ ≤
      Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
        (((view.receipt ⟨0, nonempty⟩).charge.residual_squared.val : ℝ) +
          (view.receipt ⟨1, by omega⟩).charge.residual_squared.val) / 2 ^ 81) +
        (((view.receipt ⟨0, nonempty⟩).charge.kinematic.val : ℝ) +
          (view.receipt ⟨1, by omega⟩).charge.kinematic.val +
          (view.receipt ⟨1, by omega⟩).charge.jump.val) / 2 ^ 64 := by
  have firstResidual := residualSum_succ receipts 0 nonempty
  have firstKinematic := kinematicSum_succ receipts 0 nonempty
  have bound := prefix_post_bound view nonempty start reference U evidence ⟨1, by omega⟩ t inside
  rw [residualSum_succ receipts 1 (by omega), kinematicSum_succ receipts 1 (by omega),
    internalJumpSum_succ receipts 0 (by omega), firstResidual, firstKinematic] at bound
  simpa only [residualSum, kinematicSum, internalJumpSum, List.take_zero, List.map_nil,
    List.sum_nil, Nat.zero_add, Nat.cast_add, Nat.cast_zero, zero_add, ExecutionView.receipt] using bound

theorem no_swap_prefix_removes_internal_jump (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (noSwap : ∀ i : Fin receipts.length, Success.swap (view.packet i) = false)
    (i : Fin receipts.length) (t : ℝ)
    (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixSource view nonempty start i t‖ ≤
      Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
        (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
          (kinematicSum receipts (i.val + 1) : ℝ) / 2 ^ 64 := by
  simpa only [internalJumpSum_no_swap view noSwap i.val i.isLt, Nat.cast_zero, add_zero] using
    prefix_post_bound view nonempty start reference U evidence i t inside

end Specializations

theorem endpoint_null_edits_are_not_raw_trace_evidence (p : Point) (a b : ℝ)
    (value : W p) :
    FreeSurfaceWeakEnergyRegressions.endpointEdit p a value =ᵐ[timeMeasure a b] (fun _ => 0) :=
  FreeSurfaceWeakEnergyRegressions.endpointEdit_ae_zero p a b value


theorem null_endpoint_data_retain_the_unique_zero_reference (p : Point) {a b : ℝ}
    (ordered : a < b) (value : W p) :
    FreeSurfaceWeakEnergyRegressions.endpointEdit p a value a = value ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t =>
          stateInclusion p (FreeSurfaceWeakEnergyRegressions.endpointEdit p a value t)) ∧
        EqOn U 0 (Icc a b) :=
  FreeSurfaceWeakEnergyRegressions.null_endpoint_edit_preserves_actual_weak_trace p ordered value

section PublicStatementGuards
set_option linter.unusedVariables false
open FreeSurfaceSourcePrefix.ExecutionView

example : ∀ {owner final : free_surface.Producer}
    {budget remaining : free_surface.UpdateBudget} {packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining),
    Type :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    packets.length = receipts.length :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.length_eq

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    Fin (receipts.length + 1) → free_surface.Producer :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owners

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    Fin (receipts.length + 1) → free_surface.UpdateBudget :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credits

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    self.owners 0 = owner :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_first

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    self.owners (Fin.last receipts.length) = final :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_last

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    self.credits 0 = budget :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credit_first

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    self.credits (Fin.last receipts.length) = remaining :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credit_last

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    ∀ i, Success.OwnerInvariant (self.owners i) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.invariant

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    ∀ i : Fin receipts.length,
    free_surface.commit.Producer.advance (self.owners i.castSucc)
      (packets[i.val]'(by have := self.length_eq; omega)) (self.credits i.castSucc) =
        ok (.Ok receipts[i.val], self.owners i.succ, self.credits i.succ) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.actual

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    ∀ i : Fin receipts.length,
    Admission.PacketAdmitted (packets[i.val]'(by have := self.length_eq; omega)) (self.owners i.castSucc).sequence
      (self.owners i.castSucc).current.force :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.admitted

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (self : ExecutionView execution),
    ∀ i : Fin receipts.length,
    Success.ReceiptMeaning (self.owners i.castSucc) (packets[i.val]'(by have := self.length_eq; omega)) receipts[i.val] :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.meaning

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining)
    (length_eq : packets.length = receipts.length)
    (owners : Fin (receipts.length + 1) → free_surface.Producer)
    (credits : Fin (receipts.length + 1) → free_surface.UpdateBudget)
    (owner_first : owners 0 = owner)
    (owner_last : owners (Fin.last receipts.length) = final)
    (credit_first : credits 0 = budget)
    (credit_last : credits (Fin.last receipts.length) = remaining)
    (invariant : ∀ i, Success.OwnerInvariant (owners i))
    (actual : ∀ i : Fin receipts.length,
    free_surface.commit.Producer.advance (owners i.castSucc)
      (packets[i.val]'(by omega)) (credits i.castSucc) =
        ok (.Ok receipts[i.val], owners i.succ, credits i.succ))
    (admitted : ∀ i : Fin receipts.length,
    Admission.PacketAdmitted (packets[i.val]'(by omega)) (owners i.castSucc).sequence
      (owners i.castSucc).current.force)
    (meaning : ∀ i : Fin receipts.length,
    Success.ReceiptMeaning (owners i.castSucc) (packets[i.val]'(by omega)) receipts[i.val]),
    ExecutionView execution :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.mk

example : ∀ {owner final : free_surface.Producer}
    {budget remaining : free_surface.UpdateBudget} {packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining),
    Success.OwnerInvariant owner →
      Success.LegalPrefix owner.sequence owner.current.force (SuccessWindow.events owner.ledger) packets →
      packets.length ≤ budget.remaining.val → Nonempty (ExecutionView execution) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.execution_view

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (_view : ExecutionView execution) (i : Fin receipts.length),
    free_surface.CellReceipt :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.receipt

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (i : Fin receipts.length),
    Slice Std.U8 :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.packet

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (i : Fin receipts.length),
    Success.ParametersAdmitted (view.receipt i).reconstruction.parameters :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.parameters

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (i : Fin receipts.length),
    Point :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.point

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (i : Fin (receipts.length + 1)),
    (view.owners i).parameters = owner.parameters :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_parameters

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (i : Fin receipts.length),
    (view.receipt i).reconstruction.parameters = owner.parameters :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.receipt_parameters

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (i j : Fin receipts.length),
    view.point i = view.point j :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.point_eq

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (i : Fin receipts.length),
    X (view.point i) ≃ₗᵢ[ℝ] X (view.point ⟨0, nonempty⟩) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.transport

example : ∀ (start : ℝ) (index : ℕ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.cellStart

example : ∀ (start : ℝ),
    cellStart start 0 = start :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_zero

example : ∀ (start : ℝ) (index : ℕ),
    cellStart start (index + 1) = cellStart start index + step :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_succ

example : ∀ (start : ℝ) {first second : ℕ} (ordered : first ≤ second),
    cellStart start first ≤ cellStart start second :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_mono

example : ∀ {first second third : Point} (firstEq : first = second)
    (secondEq : second = third) (state : X first),
    stateTransport secondEq (stateTransport firstEq state) = stateTransport (firstEq.trans secondEq) state :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.stateTransport_trans

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (i : Fin receipts.length) (t : ℝ),
    X (view.point ⟨0, nonempty⟩) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.prefixSource

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (i : Fin receipts.length),
    X (view.point ⟨0, nonempty⟩) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.prefixOldBoundary

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)),
    Prop :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (self : ReferenceEvidence view nonempty start reference U),
    ContinuousOn U (Icc start (cellStart start receipts.length)) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.continuous

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (self : ReferenceEvidence view nonempty start reference U),
    ∀ i, MemLp (reference i) 2 (cellMeasure (cellStart start i.val)) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.memLp

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (self : ReferenceEvidence view nonempty start reference U),
    ∀ i, HasWeakTimeDerivative (view.point i) (cellStart start i.val)
    (cellStart start i.val + step) (reference i)
      (fun t => -coupledForm (view.point i) (reference i t) + momentumInsert (view.point i)
        (announcedForceDual (view.receipt i).reconstruction (view.parameters i) (cellStart start i.val) t)) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.weak

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (self : ReferenceEvidence view nonempty start reference U),
    ∀ i, U =ᵐ[cellMeasure (cellStart start i.val)]
    fun t => view.transport nonempty i (stateInclusion (view.point i) (reference i t)) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.represents

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length)))
    (memLp : ∀ i, MemLp (reference i) 2 (cellMeasure (cellStart start i.val)))
    (weak : ∀ i, HasWeakTimeDerivative (view.point i) (cellStart start i.val)
    (cellStart start i.val + step) (reference i)
      (fun t => -coupledForm (view.point i) (reference i t) + momentumInsert (view.point i)
        (announcedForceDual (view.receipt i).reconstruction (view.parameters i) (cellStart start i.val) t)))
    (represents : ∀ i, U =ᵐ[cellMeasure (cellStart start i.val)]
    fun t => view.transport nonempty i (stateInclusion (view.point i) (reference i t))),
    ReferenceEvidence view nonempty start reference U :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.mk

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (index : ℕ) (inside : index + 1 < receipts.length),
    prefixSource view nonempty start ⟨index, by omega⟩ (cellStart start (index + 1)) =
      prefixOldBoundary view nonempty ⟨index + 1, inside⟩ :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.adjacent_source_join

example : ∀ (receipts : List free_surface.CellReceipt) (count : ℕ),
    ℕ :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.residualSum

example : ∀ (receipts : List free_surface.CellReceipt) (count : ℕ),
    ℕ :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.kinematicSum

example : ∀ (receipts : List free_surface.CellReceipt) (lastIndex : ℕ),
    ℕ :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum

example : ∀ (receipts : List free_surface.CellReceipt) (count : ℕ),
    ℕ :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.allJumpSum

example : ∀ (receipts : List free_surface.CellReceipt) (index : ℕ) (inside : index < receipts.length),
    residualSum receipts (index + 1) = residualSum receipts index + receipts[index].charge.residual_squared.val :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.residualSum_succ

example : ∀ (receipts : List free_surface.CellReceipt) (index : ℕ) (inside : index < receipts.length),
    kinematicSum receipts (index + 1) = kinematicSum receipts index + receipts[index].charge.kinematic.val :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.kinematicSum_succ

example : ∀ (receipts : List free_surface.CellReceipt) (index : ℕ)
    (inside : index + 1 < receipts.length),
    internalJumpSum receipts (index + 1) = internalJumpSum receipts index + receipts[index + 1].charge.jump.val :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum_succ

example : ∀ (receipts : List free_surface.CellReceipt) (index : ℕ)
    (inside : index < receipts.length),
    allJumpSum receipts (index + 1) = receipts[0].charge.jump.val + internalJumpSum receipts index :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.allJumpSum_first

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U),
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixSource view nonempty start i t‖ ≤
        Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
          (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.prefix_post_bound

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U),
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixSource view nonempty start i t‖ ≤
        Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
          (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.prefix_pre_bound

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (noSwap : ∀ i : Fin receipts.length, Success.swap (view.packet i) = false)
    (index : ℕ) (inside : index < receipts.length),
    internalJumpSum receipts index = 0 :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum_no_swap

example : ∀ {owner final : free_surface.Producer}
    {budget remaining : free_surface.UpdateBudget} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget [] receipts final remaining),
    receipts = [] ∧ final = owner ∧ remaining = budget :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.empty_execution

example : ∀ (count : ℕ),
    residualSum [] count = 0 ∧ kinematicSum [] count = 0 ∧
    internalJumpSum [] count = 0 ∧ allJumpSum [] count = 0 :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.empty_sums

example : ∀ (packets : List (Slice Std.U8)) (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner)
    (legal : Success.LegalPrefix owner.sequence owner.current.force (SuccessWindow.events owner.ledger) packets)
    (available : packets.length ≤ budget.remaining.val),
    ∃ receipts final remaining, ∃ execution : Success.Executed owner budget packets receipts final remaining,
      Nonempty (ExecutionView execution) :=
  @Navier.Semantics.FreeSurfaceSourcePrefix.legal_prefix_view

example : ∀ (owner : free_surface.Producer) (budget : free_surface.UpdateBudget),
    Nonempty (ExecutionView (Success.Executed.nil owner budget)) ↔ Success.OwnerInvariant owner :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.empty_prefix_has_no_first_cell

example : ∀ (receipt : free_surface.CellReceipt),
    residualSum [receipt] 1 = receipt.charge.residual_squared.val ∧
      kinematicSum [receipt] 1 = receipt.charge.kinematic.val ∧
      internalJumpSum [receipt] 0 = 0 ∧ allJumpSum [receipt] 1 = receipt.charge.jump.val :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.singleton_post_pre_conventions

example : ∀ (first second : free_surface.CellReceipt),
    residualSum [first, second] 2 = first.charge.residual_squared.val + second.charge.residual_squared.val ∧
      kinematicSum [first, second] 2 = first.charge.kinematic.val + second.charge.kinematic.val ∧
      internalJumpSum [first, second] 1 = second.charge.jump.val ∧
      allJumpSum [first, second] 2 = first.charge.jump.val + second.charge.jump.val :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.two_cell_charge_specialization

example : ∀ (start : ℝ),
    Success.nextSequence 65535#u16 = 0#u16 ∧ cellStart start (65535 + 1) = cellStart start 65535 + step ∧
      cellStart start 65535 < cellStart start (65535 + 1) :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.chronology_does_not_wrap

example : ∀ (receipt : free_surface.CellReceipt),
    residualSum (receipt :: List.replicate 513 receipt) 514 = 514 * receipt.charge.residual_squared.val ∧
      residualSum ((receipt :: List.replicate 513 receipt).drop 1) 513 = 513 * receipt.charge.residual_squared.val :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.cumulative_sum_retains_evicted_receipt

example : ∀ (index : Fin 3) (constant event : Bool),
    Slice Std.U8 :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.prefixPacket

example : ∀ (constant : Bool),
    List (Slice Std.U8) :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.prefixPackets

example : ∀ (chart : free_surface.Chart) (start : ℝ),
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets false) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
        prefixSource view (by omega) start ⟨0, by omega⟩ (cellStart start 1) =
          prefixOldBoundary view (by omega) ⟨1, by omega⟩ ∧
        prefixSource view (by omega) start ⟨1, by omega⟩ (cellStart start 2) =
          prefixOldBoundary view (by omega) ⟨2, by omega⟩ ∧
        Success.swap (view.packet ⟨0, by omega⟩) = true ∧
        Success.swap (view.packet ⟨1, by omega⟩) = false ∧
        Success.swap (view.packet ⟨2, by omega⟩) = true ∧
        (view.receipt ⟨0, by omega⟩).reconstruction.force_end = tinyForce ∧
        (view.receipt ⟨1, by omega⟩).reconstruction.force_end = AdmissionRegressions.zeroPhase ∧
        (view.receipt ⟨2, by omega⟩).reconstruction.force_end = tinyForce ∧
        (decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨0, by omega⟩).reconstruction.force_start) 0 ≠
        (decode (view.receipt ⟨1, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨1, by omega⟩).reconstruction.force_start) 0 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 0 = 1 / 2 ^ 44 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 1 = -(1 / 2 ^ 44) :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.three_signed_ramp_source_links

example : ∀ (receipt : free_surface.CellReceipt)
    (positive : 0 < receipt.charge.residual_squared.val),
    residualSum ((receipt :: List.replicate 513 receipt).drop 1) 513 <
      residualSum (receipt :: List.replicate 513 receipt) 514 :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.cumulative_sum_is_not_fifo_total

example : ∀ (chart : free_surface.Chart) (start : ℝ),
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
      ∃ nonempty : 0 < receipts.length,
      ∃ reference : (i : Fin receipts.length) → ℝ → W (view.point i),
      ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
        ReferenceEvidence view nonempty start reference U ∧ 0 < ‖U start‖ ∧
        0 < ‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ∧
        (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
        ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.three_cell_equilibrium_prefix_bound

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (_length : receipts.length = 1)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (t : ℝ) (inside : t ∈ Icc start (start + step)),
    ‖U t - prefixSource view nonempty start ⟨0, nonempty⟩ t‖ ≤
      Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
        ((view.receipt ⟨0, nonempty⟩).charge.residual_squared.val : ℝ) / 2 ^ 81) +
          ((view.receipt ⟨0, nonempty⟩).charge.kinematic.val : ℝ) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.singleton_actual_prefix_bound

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (length : receipts.length = 2)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (t : ℝ) (inside : t ∈ Icc (cellStart start 1) (cellStart start 1 + step)),
    ‖U t - prefixSource view nonempty start ⟨1, by omega⟩ t‖ ≤
      Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
        (((view.receipt ⟨0, nonempty⟩).charge.residual_squared.val : ℝ) +
          (view.receipt ⟨1, by omega⟩).charge.residual_squared.val) / 2 ^ 81) +
        (((view.receipt ⟨0, nonempty⟩).charge.kinematic.val : ℝ) +
          (view.receipt ⟨1, by omega⟩).charge.kinematic.val +
          (view.receipt ⟨1, by omega⟩).charge.jump.val) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.two_cell_actual_prefix_bound

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (noSwap : ∀ i : Fin receipts.length, Success.swap (view.packet i) = false)
    (i : Fin receipts.length) (t : ℝ)
    (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)),
    ‖U t - prefixSource view nonempty start i t‖ ≤
      Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
        (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
          (kinematicSum receipts (i.val + 1) : ℝ) / 2 ^ 64 :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.no_swap_prefix_removes_internal_jump

example : ∀ (p : Point) (a b : ℝ)
    (value : W p),
    FreeSurfaceWeakEnergyRegressions.endpointEdit p a value =ᵐ[timeMeasure a b] (fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.endpoint_null_edits_are_not_raw_trace_evidence

example : ∀ (p : Point) {a b : ℝ}
    (ordered : a < b) (value : W p),
    FreeSurfaceWeakEnergyRegressions.endpointEdit p a value a = value ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t =>
          stateInclusion p (FreeSurfaceWeakEnergyRegressions.endpointEdit p a value t)) ∧
        EqOn U 0 (Icc a b) :=
  @Navier.Semantics.FreeSurfaceSourcePrefixRegressions.null_endpoint_data_retain_the_unique_zero_reference

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceSourcePrefixRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.length_eq

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owners

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credits

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_first

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_last

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credit_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credit_first

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credit_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.credit_last

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.invariant

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.actual

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.admitted

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.meaning

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.mk

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.execution_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.execution_view

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.receipt

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.packet

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.parameters

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.point

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.owner_parameters

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.receipt_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.receipt_parameters

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.point_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.point_eq

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView.transport

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.cellStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.cellStart

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_zero

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_succ

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.cellStart_mono

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.stateTransport_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.stateTransport_trans

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.prefixSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.prefixSource

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.prefixOldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.prefixOldBoundary

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.continuous

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.weak

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.represents

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.ReferenceEvidence.mk

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.adjacent_source_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.adjacent_source_join

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.residualSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.residualSum

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.kinematicSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.kinematicSum

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.allJumpSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.allJumpSum

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.residualSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.residualSum_succ

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.kinematicSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.kinematicSum_succ

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum_succ

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.allJumpSum_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.allJumpSum_first

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.prefix_post_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.prefix_post_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.prefix_pre_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.prefix_pre_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum_no_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.internalJumpSum_no_swap

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.empty_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.empty_execution

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.empty_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.empty_sums

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefix.legal_prefix_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefix.legal_prefix_view

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.empty_prefix_has_no_first_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.empty_prefix_has_no_first_cell

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.singleton_post_pre_conventions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.singleton_post_pre_conventions

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.two_cell_charge_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.two_cell_charge_specialization

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.chronology_does_not_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.chronology_does_not_wrap

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.cumulative_sum_retains_evicted_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.cumulative_sum_retains_evicted_receipt

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.prefixPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.prefixPacket

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.prefixPackets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.prefixPackets

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.three_signed_ramp_source_links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.three_signed_ramp_source_links

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.cumulative_sum_is_not_fifo_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.cumulative_sum_is_not_fifo_total

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.three_cell_equilibrium_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.three_cell_equilibrium_prefix_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.singleton_actual_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.singleton_actual_prefix_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.two_cell_actual_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.two_cell_actual_prefix_bound

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.no_swap_prefix_removes_internal_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.no_swap_prefix_removes_internal_jump

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.endpoint_null_edits_are_not_raw_trace_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.endpoint_null_edits_are_not_raw_trace_evidence

/-- info: 'Navier.Semantics.FreeSurfaceSourcePrefixRegressions.null_endpoint_data_retain_the_unique_zero_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourcePrefixRegressions.null_endpoint_data_retain_the_unique_zero_reference
