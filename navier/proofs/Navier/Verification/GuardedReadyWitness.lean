import Navier.Verification.GuardedReadyAbsence
import Navier.Arithmetic.PolygonRepresentation
import Mathlib.Tactic.IntervalCases

/-! A concrete erased private-lane fixture, with actual decoder and continuation calls.
Its stored staging fields do not prove public preparation or a physical candidate.
-/

namespace Navier.Verification.GuardedReadyWitness

open Aeneas Aeneas.Std Result WP NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.PolygonCharge Navier.SourceProofs.Arithmetic.PolygonTraversal
open Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission
open Navier.SourceProofs.Arithmetic.PolygonConstruction
open Navier.SourceProofs.Arithmetic.PolygonRepresentation
open Navier.Verification.GuardedContinuation Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.OwnedAnalysis Navier.Verification.OwnedManifest
open Navier.Verification.GuardedReadyAbsence
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local instance : Inhabited FiniteBinary64 := ⟨NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO⟩

private def decodedOne : FiniteBinary64 :=
  match NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits oneWord with
  | ok (some value) => value
  | _ => NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO

private theorem one_decoded :
    NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits oneWord = ok (some decodedOne) ∧
      decodedOne.bits = oneWord ∧ FiniteOperand.Valid decodedOne := by
  obtain ⟨value, called, retained, coherent⟩ := FiniteOperand.admitted oneWord (by decide)
  simpa only [decodedOne, called] using And.intro called (And.intro retained coherent)

private def decodedDuration : reference.duration.Duration :=
  match NavierArithmeticSource.reference.duration.Duration.from_bits 1#u64 with
  | ok (.Ok duration) => duration
  | _ => ⟨0#u64, ⟨0#u64, 0#usize⟩⟩

private theorem duration_decoded :
    NavierArithmeticSource.reference.duration.Duration.from_bits 1#u64 = ok (.Ok decodedDuration) ∧
      decodedDuration.bits = 1#u64 ∧ Duration.Valid decodedDuration := by
  obtain ⟨duration, called, retained, coherent⟩ := Duration.admitted 1#u64
    (by norm_num [Word.Admitted, Word.exponent, Word.fraction])
  simpa only [decodedDuration, called] using And.intro called (And.intro retained coherent)

private theorem duration_nonzero : decodedDuration.decoded.significand ≠ 0#u64 := by
  intro zero
  have magnitude := duration_decoded.2.2.2.1
  rw [duration_decoded.2.1, zero] at magnitude
  norm_num [Word.magnitude, Word.exponent, Word.fraction] at magnitude

private def zeros : Slice FiniteBinary64 :=
  ⟨[NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO,
    NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO,
    NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO], by scalar_tac⟩

private def ones : Slice FiniteBinary64 := ⟨[decodedOne, decodedOne, decodedOne], by scalar_tac⟩

private def slab : PolygonSlab :=
  match NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new decodedDuration ones with
  | ok value => value
  | _ => ⟨decodedDuration, ones⟩

private theorem slab_constructed :
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new decodedDuration ones = ok slab ∧
      slab = ⟨decodedDuration, ones⟩ := by
  exact ⟨rfl, rfl⟩

private def slabs : Slice PolygonSlab := ⟨[slab], by scalar_tac⟩
private def model : reference.transport.periodic.Periodic :=
  ⟨zeros, NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO,
    NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO⟩
private def incoming : reference.history.AmountRadius :=
  ⟨⟨7#u64 :: List.replicate 131 0#u64, by simp⟩⟩
private def input : PolygonInput := originalInput model slabs incoming

private theorem origins (index : Nat) (inside : index < input.slabs.val.length) :
    SlabOrigin (slabAt input index) := by
  change index < 1 at inside
  have index_zero : index = 0 := by omega
  subst index
  refine ⟨1#u64, decodedDuration, ones, duration_decoded.1, ?_, slab_constructed.1⟩
  intro cell active
  change cell < 3 at active
  interval_cases cell <;> exact ⟨oneWord, one_decoded.1⟩

private theorem coherent : CoherentSlabs input := coherent_slabs_of_origins input origins

private theorem zeros_valid : PeriodicReference.ValidValues zeros.val := by
  intro cell inside
  change cell < 3 at inside
  interval_cases cell <;> exact PeriodicReference.zero_valid.1

private theorem model_valid : PeriodicAdmission.ValidInput model := by
  refine ⟨by decide, by decide, zeros_valid, PeriodicReference.zero_valid.1,
    PeriodicReference.zero_valid.1, ?_, ?_⟩ <;>
    norm_num [model, NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO,
      Word.Admitted, Word.exponent, Word.fraction]

private theorem incoming_value : denote incoming = 7 := by
  have zero : ∀ index, 0 < index →
      (7#u64 :: List.replicate 131 0#u64)[index]!.val = 0 := by
    intro index positive
    cases index with
    | zero => omega
    | succ index =>
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
  have head_value : ∀ count, value (7#u64 :: List.replicate 131 0#u64) (count + 1) = 7 := by
    intro count
    induction count with
    | zero => simp [value_succ, value_zero]
    | succ count ih => rw [value_succ, zero (count + 1) (by omega), zero_mul, Nat.add_zero, ih]
  exact head_value 131

private theorem shape : PolygonConstructionAdmission.Admitted input := by
  refine ⟨by decide, by decide, ?_⟩
  intro index _ inside
  change index < 1 at inside
  have index_zero : index = 0 := by omega
  subst index
  exact ⟨rfl, duration_nonzero⟩

private theorem rational_zero : rationalWord 0#u64 = 0 := by
  norm_num [rationalWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem source_norms (endpoint : PolygonEndpoint) :
    partialNorm (firstAt input 0) (slabAt input 0).endpoint input.rates
      (slabAt input 0).duration.bits endpoint 3 = 3 := by
  cases endpoint <;>
    norm_num [partialNorm, Finset.sum_range_succ, cellWords, endpointNodes, previousCell, nextCell,
      input, originalInput, model, slabs, slab_constructed.2, zeros, ones, firstAt, slabAt,
      rationalResidual, rateWord, atWord, arrayWord, Array.make, one_decoded.2.1,
      NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO, rational_zero, one_rational]

private theorem source_numerator : slabNumerator input 0 = 3 * 2 ^ 4297 := by
  have admitted := original_slab_admissions model slabs incoming model_valid shape coherent 0 (by decide)
  obtain ⟨charge, _, numerator, lattice⟩ := slab_charge_success (firstAt input 0)
    (slabAt input 0).endpoint input.rates (slabAt input 0).duration 0#usize admitted
  have first_length : (firstAt input 0).val.length = 3 := rfl
  change denote charge = slabNumerator input 0 at numerator
  rw [first_length, source_norms .Start, source_norms .Finish] at lattice
  have exact_value : (denote charge : ℚ) = 3 * 2 ^ 4297 := by
    unfold PolygonCharge.radiusValue at lattice
    have reduced : (denote charge : ℚ) / 2 ^ 4297 = 3 := by linarith
    exact (div_eq_iff (by positivity : (2 : ℚ) ^ 4297 ≠ 0)).mp reduced
  rw [← numerator]
  exact_mod_cast exact_value

private theorem source_time : Word.magnitude (slabAt input 0).duration.bits = 1 := by
  norm_num [input, originalInput, slabs, slabAt, slab_constructed.2, duration_decoded.2.1,
    Word.magnitude, Word.exponent, Word.fraction]

private theorem prefixes : chargePrefix input 0 = 0 ∧ chargePrefix input 1 = 3 * 2 ^ 4297 ∧
    timePrefix input 0 = 0 ∧ timePrefix input 1 = 1 := by
  norm_num [chargePrefix, timePrefix, Finset.sum_range_succ, source_numerator, source_time]

private theorem amount_capacity : 7 + 3 * 2 ^ 4297 < radix ^ 132 := by
  calc
    _ < 2 ^ 4297 + 3 * 2 ^ 4297 := Nat.add_lt_add_right (by norm_num) _
    _ = 2 ^ 4299 := by
      have factor : 2 ^ 4297 + 3 * 2 ^ 4297 = 2 ^ 2 * 2 ^ 4297 := by ring
      rw [factor, ← pow_add]
    _ < radix ^ 132 := by
      change 2 ^ 4299 < (2 ^ 64) ^ 132
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

private theorem polygon_constructed : ∃ bound updated,
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon model slabs incoming ⟨1#usize⟩ =
      ok (.Ok bound, updated) ∧ Constructed input bound ∧ Paid ⟨1#usize⟩ updated := by
  have admissions := original_slab_admissions model slabs incoming model_valid shape coherent
  obtain ⟨returned, history, frames, called, chain, bounded⟩ :=
    construct_from_spec input 0#usize (initialHistory incoming) shape.bounded admissions
  have meaning := chain_meaning input 0#usize input.source (initialHistory incoming)
    returned history frames admissions chain rfl (by decide) (initial_stored_prefix input)
  cases returned with
  | Ok value =>
    cases value
    obtain ⟨updated, called, paid⟩ := evaluate_chain model slabs incoming ⟨1#usize⟩ (.Ok ()) history frames
      (by decide) shape chain
    exact ⟨boundOf input history, updated, called,
      ⟨history, frames, rfl, chain, meaning.1, by simpa using meaning.2⟩, paid⟩
  | Err error =>
    obtain ⟨failed, _, inside, stored, refused, _⟩ := meaning
    have failed_zero : failed.val = 0 := by change failed.val < 1 at inside; omega
    unfold NumericalRefusalAt PolygonSlabUpdate.Outcome at refused
    rcases refused with ⟨_, overflow⟩ | ⟨_, _, overflow⟩
    · rw [stored.radius, failed_zero] at overflow
      change radix ^ 132 ≤ denote incoming + chargePrefix input 0 + slabNumerator input 0 at overflow
      rw [incoming_value, prefixes.1, Nat.add_zero, source_numerator] at overflow
      exact False.elim (Nat.not_le_of_lt amount_capacity overflow)
    · rw [stored.elapsed, failed_zero, prefixes.2.2.1, source_time] at overflow
      norm_num [radix] at overflow

private def zeroF64 : F64 := ⟨0#u64⟩
private def targetF64 : F64 := ⟨1#u64⟩
private def state : hybrid.State := ⟨zeroF64, ⟨[zeroF64, zeroF64, zeroF64], by scalar_tac⟩, none⟩
private def candidate : hybrid.State := { state with time := targetF64 }
private def nextElapsed : reference.history.ElapsedTime :=
  ⟨⟨1#u64 :: List.replicate 33 0#u64, by simp⟩⟩
private def assessment : reference.transport.periodic.audit.endpoint.EndpointReport :=
  ⟨⟨Array.repeat 64#usize 0#u64, Array.repeat 64#usize 0#u64, 3#usize,
      0#u64, 0#u64, reference.Register.ZERO 66#usize⟩,
    decodedDuration, Array.repeat 64#usize 0#u64, 3#usize, reference.Register.ZERO 66#usize,
    reference.Register.ZERO 132#usize, ⟨0#u64, ⟨0#u64, 0#usize⟩⟩, .WithinLimit⟩
private def snapshot : EpisodeSnapshot :=
  ⟨⟨Array.repeat 64#usize 0#u64, 3#usize, 0#u64, oneWord, 0#u64,
      Array.repeat 2#usize 0#u64, none⟩,
    Array.repeat 64#usize 0#u64, 0#u64, none, incoming, reference.history.ElapsedTime.ZERO,
    0#u64, .InitiallyAbsent, ⟨2#u64, 1#u64⟩, 0#u64, 0#u64⟩
private def nextSnapshot : EpisodeSnapshot :=
  { snapshot with time := 1#u64, elapsed := nextElapsed, ordinal := 1#u64, delays := ⟨1#u64, 0#u64⟩ }
private def staged : StagedEpisodeDelay :=
  ⟨⟨⟨state, 1#u64, candidate, ⟨.Delay zeroF64 targetF64, zeroF64, zeroF64, zeroF64⟩⟩, assessment⟩,
    incoming, reference.history.ElapsedTime.ZERO, 0#u64, .InitiallyAbsent,
    ⟨incoming, nextElapsed, 1#u64, .InitiallyAbsent⟩, snapshot, nextSnapshot⟩
private def eightWord : Std.U64 := 4620693217682128896#u64
private def decodedEight : binary64.Finite :=
  match NavierArithmeticSource.binary64.Finite.from_bits eightWord with
  | ok (some value) => value
  | _ => binary64.Finite.ZERO
private theorem eight_decoded : NavierArithmeticSource.binary64.Finite.from_bits eightWord = ok (some decodedEight) ∧
    FiniteDecoding.FiniteDecoded eightWord decodedEight := by
  obtain ⟨returned, called, classified⟩ := spec_imp_exists (FiniteDecoding.finite_from_bits_spec eightWord)
  cases returned with
  | none => norm_num [eightWord, Word.exponent] at classified
  | some value => simpa only [decodedEight, called] using And.intro called classified
private def threshold : reference.observation.Threshold := ⟨eightWord, decodedEight⟩
private def boundary : CellDelayBoundary := ⟨1#usize, threshold⟩
private def manifest : Manifest := ⟨Array.repeat 64#usize boundary, 1#usize⟩
private def request : DelayRequest := ⟨targetF64, assessment.limit⟩

private theorem view_admitted :
    Navier.SourceProofs.Arithmetic.GuardedInterval.Admitted
      (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView staged manifest) slabs := by
  refine ⟨by decide, ?_, by decide, by decide, duration_decoded.2.2, ?_, ⟨by decide, by decide⟩⟩
  · intro cell inside
    change cell < 3 at inside
    interval_cases cell <;>
      norm_num [Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView, staged, assessment,
        GuardedIntervalCapture.arrayAt, Array.repeat, Word.exponent]
  · intro index inside
    exact coherent index inside

private theorem zero_decoded :
    NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits 0#u64 =
      ok (some NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO) := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

private theorem capture_model (captured : Navier.SourceProofs.Arithmetic.GuardedInterval.InputCapture
    (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView staged manifest)) :
    captured.source = model.source ∧ captured.right = model.right_rate ∧ captured.left = model.left_rate := by
  have right_call := captured.right_called
  have left_call := captured.left_called
  rw [captured.right_bits] at right_call
  rw [captured.left_bits] at left_call
  change NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits 0#u64 = _ at right_call left_call
  rw [zero_decoded] at right_call left_call
  have right : captured.right = model.right_rate := by
    simpa only [Result.ok.injEq, Option.some.injEq, model] using right_call.symm
  have left : captured.left = model.left_rate := by
    simpa only [Result.ok.injEq, Option.some.injEq, model] using left_call.symm
  refine ⟨?_, right, left⟩
  apply Subtype.ext
  apply List.ext_getElem
  · exact captured.source_length.trans captured.words_length
  · intro cell in_source in_model
    have inside : cell < 3 := by simpa only [model, zeros, List.length_cons, List.length_nil] using in_model
    have words_inside : cell < captured.words.source.val.length := by
      rw [captured.words_length]
      exact inside
    have decoded := (captured.copied.decoded cell (by norm_num) words_inside).1
    have original : GuardedIntervalCapture.wordAt captured.words.source cell = 0#u64 := by
      rw [GuardedIntervalCapture.wordAt, captured.words_source]
      interval_cases cell <;>
        simp [Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView, staged, assessment, Array.repeat]
    rw [original, zero_decoded] at decoded
    have at_buffer : GuardedIntervalCapture.sourceAt captured.buffer cell =
        NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO := by
      simpa only [Result.ok.injEq, Option.some.injEq] using decoded.symm
    have at_source : captured.source.val[cell] = GuardedIntervalCapture.sourceAt captured.buffer cell := by
      have in_buffer : cell < captured.buffer.val.length := by rw [captured.buffer.property]; change cell < 64; omega
      simp only [captured.source_values, GuardedIntervalCapture.sourceAt, GuardedIntervalCapture.arrayAt,
        List.getElem?_eq_getElem in_buffer, Option.getD_some, List.getElem_take]
    rw [at_source, at_buffer]
    interval_cases cell <;> rfl

private theorem operator_called :
    NavierArithmeticSource.reference.transport.periodic.Periodic.new model.source model.right_rate model.left_rate =
      ok (.Ok model) := by
  unfold NavierArithmeticSource.reference.transport.periodic.Periodic.new
  rw [if_neg (show ¬Slice.len model.source < 3#usize by change ¬3#usize < 3#usize; scalar_tac),
    if_neg (show ¬Slice.len model.source > 64#usize by change ¬3#usize > 64#usize; scalar_tac)]
  simp only [model, NavierArithmeticSource.reference.operations.FiniteBinary64.is_negative,
    NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO,
    NavierArithmeticSource.binary64.Finite.is_negative, NavierArithmeticSource.binary64.Finite.ZERO,
    bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

private theorem zero_elapsed : denote reference.history.ElapsedTime.ZERO = 0 := by
  unfold reference.history.ElapsedTime.ZERO reference.Register.ZERO denote
  exact Navier.SourceProofs.Tolerance.value_repeat_zero (N := 34#usize) 34 (le_refl _)

private theorem elapsed_called (bound : PolygonBound) (constructed : Constructed input bound) :
    ∃ elapsed, NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed bound = ok elapsed ∧
      denote elapsed = 1 := by
  obtain ⟨history, frames, same, chain, stored, counted⟩ := constructed
  rw [same]
  obtain ⟨last, subtracted, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len slabs) (y := 1#usize) (by decide))
  have last_zero : last = 0#usize := by
    have length : (Slice.len slabs).val = 1 := rfl
    scalar_tac
  subst last
  obtain ⟨elapsed, read, retained⟩ := spec_imp_exists
    (Array.index_usize_spec history.cuts 0#usize (by scalar_tac))
  refine ⟨elapsed, ?_, ?_⟩
  · simp only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed,
      boundOf, show input.slabs = slabs by rfl, subtracted, read, bind_tc_ok]
  · have slot_eq : elapsed = slot history.cuts 0 := by
      simpa only [show (0#usize).val = 0 by rfl, slot,
        List.getElem?_eq_getElem (show 0 < history.cuts.val.length by rw [history.cuts.property]; decide),
        Option.getD_some] using retained
    rw [slot_eq]
    exact (stored.cuts 0 (by decide)).trans prefixes.2.2.2

private theorem analysis_called : ∃ owned afterPolygon afterCapture bound,
    IntervalSource.check_owned_analysis
      (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView staged manifest) slabs ⟨1#usize⟩ ⟨1#usize⟩ =
        ok (.Ok owned, afterPolygon, afterCapture) ∧
      Constructed input bound ∧ PolygonCellGuard.Admitted bound ∧ OwnedPolygon.Correspondence bound owned := by
  obtain ⟨captured⟩ := Navier.SourceProofs.Arithmetic.GuardedInterval.input_capture_spec _ slabs view_admitted
  obtain ⟨source, right, left⟩ := capture_model captured
  obtain ⟨bound, afterPolygon, polygon, constructed, paid⟩ := polygon_constructed
  have admitted := PolygonConstruction.public_successful_guard_admission model slabs incoming ⟨1#usize⟩
    afterPolygon bound model_valid.maximum polygon
  obtain ⟨expected, history, history_value⟩ := HistoryDelay.elapsed_after_delay_success
    reference.history.ElapsedTime.ZERO decodedDuration duration_decoded.2.2 (by
      rw [zero_elapsed, duration_decoded.2.1]
      norm_num [Word.magnitude, Word.exponent, Word.fraction, radix])
  obtain ⟨elapsed, elapsed_call, elapsed_value⟩ := elapsed_called bound constructed
  obtain ⟨compared, frames, comparison, bounded, equivalent⟩ :=
    Navier.SourceProofs.Arithmetic.GuardedInterval.same_elapsed_numerical_spec elapsed expected
  have compared_true : compared = true := by
    apply equivalent.mpr
    rw [elapsed_value, history_value, zero_elapsed, duration_decoded.2.1]
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  subst compared
  obtain ⟨owned, afterCapture, capture, same, capture_paid⟩ :=
    OwnedPolygon.capture_positive bound admitted ⟨1#usize⟩ (by decide)
  refine ⟨owned, afterPolygon, afterCapture, bound, ?_, constructed, admitted, same⟩
  have operator : reference.transport.periodic.Periodic.new captured.source captured.right captured.left = ok (.Ok model) := by
    rw [operator_agrees, source, right, left]
    exact operator_called
  have words := captured.words_called
  rw [← words_agrees] at words
  simp only [Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView] at words
  have source_copy := captured.source_called
  rw [← source_copy_agrees, ← zero_operand_agrees] at source_copy
  have right_decode := captured.right_called
  rw [← decode_agrees] at right_decode
  have left_decode := captured.left_called
  rw [← decode_agrees] at left_decode
  rw [← OwnedPolygonBridge.polygon_agrees] at polygon
  rw [← OwnedPolygonBridge.capture_agrees] at capture
  rw [← comparison_agrees] at comparison
  have history_bridge : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO decodedDuration =
      NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO decodedDuration := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      Lean.Meta.withTransparency .all do
        goal.applyRfl
        pure []
  have elapsed_bridge : PolygonBound.elapsed bound =
      NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed bound := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      Lean.Meta.withTransparency .all do
        goal.applyRfl
        pure []
  rw [← history_bridge] at history
  rw [← elapsed_bridge] at elapsed_call
  unfold IntervalSource.check_owned_analysis
  simp! only [reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
    reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
    Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView, words, source_copy, right_decode,
    left_decode, core.option.Option.unwrap, ofOption, captured.sliced, operator,
    show staged.radius = incoming by rfl, show staged.prepared.assessment.duration = decodedDuration by rfl,
    polygon, history, elapsed_call, comparison, capture, bind_tc_ok, ↓reduceIte]

private theorem bound_guard_called (bound : PolygonBound) (constructed : Constructed input bound) :
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.cell_guard_decision
      bound boundary.cell boundary.threshold = ok (.Ok none) := by
  obtain ⟨history, frames, same, chain, stored, counted⟩ := constructed
  have source_same : bound.source = zeros := by rw [same]; rfl
  have slabs_same : bound.slabs = slabs := by rw [same]; rfl
  have first : PolygonCellGuard.cellAt bound.source boundary.cell.val =
      NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO := by
    rw [source_same]
    rfl
  have last : (PolygonCellGuard.slabAt bound 0).endpoint = ones := by
    rw [PolygonCellGuard.slabAt, slabs_same]
    rfl
  have radius : denote (PolygonCellGuard.radiusAt bound.radii 0) = 7 + 3 * 2 ^ 4297 := by
    rw [same]
    change denote (slot history.radii 0) = _
    exact (stored.radii 0 (by decide)).trans (by
      change denote incoming + chargePrefix input 1 = _
      rw [incoming_value, prefixes.2.1])
  have finite_threshold : AffineGuard.finiteValue decodedEight = 8 := by
    rw [AffineGuard.finiteValue, Signed.decoded_signed eightWord decodedEight eight_decoded.2]
    norm_num [eightWord, signedWord, Word.magnitude, Word.exponent, Word.fraction]
  have upper : PolygonCellGuard.Upper (PolygonCellGuard.cellAt bound.source boundary.cell.val)
      (PolygonCellGuard.cellAt (PolygonCellGuard.slabAt bound 0).endpoint boundary.cell.val)
      (PolygonCellGuard.radiusAt bound.radii 0) < AffineGuard.finiteValue decodedEight := by
    rw [first, last, finite_threshold]
    have last_cell : PolygonCellGuard.cellAt ones boundary.cell.val = decodedOne := rfl
    rw [last_cell]
    simp only [PolygonCellGuard.Upper, NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO]
    change max (PolygonCellGuard.wordValue 0#u64) (PolygonCellGuard.wordValue decodedOne.bits) +
      (denote (PolygonCellGuard.radiusAt bound.radii 0) : ℝ) / 2 ^ 4297 < 8
    rw [one_decoded.2.1, radius]
    norm_num [PolygonCellGuard.wordValue, signedWord, Word.magnitude, Word.exponent, Word.fraction, oneWord]
  obtain ⟨returned, called, checked⟩ := PolygonCellGuard.slab_spec
    (PolygonCellGuard.cellAt bound.source boundary.cell.val) (PolygonCellGuard.slabAt bound 0).endpoint
    bound.radii 0#usize boundary.cell decodedEight (by rw [last]; decide) (by decide) eight_decoded.2.1.2.2
  have accepted : PolygonCellGuard.SlabEvidence (PolygonCellGuard.cellAt bound.source boundary.cell.val)
      (PolygonCellGuard.slabAt bound 0).endpoint bound.radii 0#usize boundary.cell decodedEight true := by
    cases returned with
    | Ok decision =>
      have is_true : decision = true := checked.strict.mpr upper
      subst decision
      exact checked
    | Err error =>
      cases checked with
      | first nonfinite =>
        rw [first] at nonfinite
        norm_num [NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO, Word.exponent] at nonfinite
      | last decoded last_word first_call last_read nonfinite =>
        have read := PolygonCellGuard.read_cell (PolygonCellGuard.slabAt bound 0).endpoint boundary.cell
          (by rw [last]; decide)
        have retained : last_word = PolygonCellGuard.cellAt (PolygonCellGuard.slabAt bound 0).endpoint boundary.cell.val := by
          simpa only [Result.ok.injEq] using last_read.symm.trans read
        rw [retained, last] at nonfinite
        change Word.exponent decodedOne.bits = 2047 at nonfinite
        rw [one_decoded.2.1] at nonfinite
        norm_num [Word.exponent, oneWord] at nonfinite
  have increment : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, called, advanced⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have next_one : next = 1#usize := by scalar_tac
    simpa only [next_one] using called
  have trace : PolygonCellGuard.Trace bound boundary.cell decodedEight 0#usize
      (PolygonCellGuard.cellAt bound.source boundary.cell.val) (.Ok none) 2 :=
    .next 0#usize 1#usize _ (.Ok none) 1 (by rw [slabs_same]; decide) accepted increment rfl
      (.terminal 1#usize _ (by rw [slabs_same]; decide))
  have threshold_called : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.guard.finite
      boundary.threshold.bits .Threshold boundary.cell = ok (.Ok decodedEight) :=
    AffineFiniteGuard.decoded_some_eq eightWord .Threshold boundary.cell decodedEight eight_decoded.1
  exact (PolygonCellGuard.decision_suffix bound boundary.cell boundary.threshold decodedEight
    (by rw [source_same]; decide) threshold_called
    (PolygonCellGuard.read_cell bound.source boundary.cell (by rw [source_same]; decide))).trans
      (PolygonCellGuard.trace_called _ _ _ _ _ _ _ trace)

private theorem manifest_called (bound : PolygonBound) (owned : OwnedPolygonBound)
    (constructed : Constructed input bound) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned) :
    ∃ updated, Manifest.check_owned_from manifest 0#usize owned ⟨1#usize⟩ = ok (.Ok (), updated) ∧
      updated.remaining.val + 1 = 1 := by
  obtain ⟨remaining, charged, debit⟩ := GuardBudgets.cell_charge_positive ⟨1#usize⟩ (by decide)
  have checked : NavierArithmeticSource.reference.transport.periodic.audit.polygon.OwnedPolygonBound.check_cell_guard
      owned boundary.cell boundary.threshold ⟨1#usize⟩ = ok (.Ok none, ⟨remaining⟩) := by
    rw [OwnedPolygon.check_paid bound owned admitted same boundary.cell boundary.threshold _ _ charged,
      bound_guard_called bound constructed, bind_tc_ok]
  rw [← OwnedPolygonBridge.check_agrees] at checked
  have original : boundaryAt manifest 0 = boundary := by simp [boundaryAt, ManifestGuard.boundaryAt, manifest, Array.repeat]
  have trace : Trace manifest owned 0#usize ⟨1#usize⟩ (.Ok ()) ⟨remaining⟩ 2 := by
    apply Trace.next 0#usize 1#usize _ _ (.Ok ()) _ 1 (by decide) (by decide)
    · simpa only [show (0#usize).val = 0 by rfl, original] using checked
    · obtain ⟨next, called, advanced⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      have next_one : next = 1#usize := by scalar_tac
      simpa only [next_one] using called
    · rfl
    · exact .terminal 1#usize _ (by decide)
  exact ⟨⟨remaining⟩, trace_called _ _ _ _ _ _ _ trace, debit⟩

private def initial : PendingGuardedDelay := ⟨staged, manifest, request, .NeedsAnalysis⟩

private theorem factory_called : ∃ back,
    PendingGuardedDelay.from_staged staged manifest request = ok (initial, back) := by
  unfold PendingGuardedDelay.from_staged
  exact ⟨_, rfl⟩

private theorem initial_invariant : Invariant staged manifest request initial :=
  ⟨rfl, rfl, rfl, by decide, rfl, trivial⟩

private theorem replacement_called (owned : OwnedPolygonBound) (afterPolygon : PolygonBudget)
    (afterCapture : PolygonCaptureBudget)
    (analysis : IntervalSource.check_owned_analysis
      (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView staged manifest) slabs ⟨1#usize⟩ ⟨1#usize⟩ =
        ok (.Ok owned, afterPolygon, afterCapture)) :
    ∃ back, PendingGuardedDelay.replace_analysis initial slabs ⟨1#usize⟩ ⟨1#usize⟩ =
      ok (.Ok { initial with phase := .Checked owned (.Unpaid 0#usize) }, back, afterPolygon, afterCapture) := by
  have captured : IntervalSource.capture staged manifest =
      ok (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView staged manifest) := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      Lean.Meta.withTransparency .all do
        goal.applyRfl
        pure []
  simp only [PendingGuardedDelay.replace_analysis, show initial.staged = staged by rfl,
    show initial.manifest = manifest by rfl, captured, analysis, bind_tc_ok]
  exact ⟨_, rfl⟩

private theorem resume_called (owned : OwnedPolygonBound) (interval : GuardedInterval)
    (updated : CellGuardBudget)
    (checked : Manifest.check_owned_from manifest 0#usize owned ⟨1#usize⟩ = ok (.Ok (), updated))
    (captured : GuardedInterval.capture_owned staged manifest owned = ok interval) :
    ∃ back, PendingGuardedDelay.resume { initial with phase := .Checked owned (.Unpaid 0#usize) }
      ⟨1#usize⟩ = ok (.Ready ⟨staged, interval⟩, back, updated) := by
  simp only [PendingGuardedDelay.resume, show initial.staged = staged by rfl,
    show initial.manifest = manifest by rfl, checked, captured, bind_tc_ok]
  exact ⟨_, rfl⟩

/-- Successful emitted calls and interval evidence for this synthetic stored stage. -/
structure FixtureReadyRun where
  factoryBack : PendingGuardedDelay → StagedEpisodeDelay
  factory : PendingGuardedDelay.from_staged staged manifest request = ok (initial, factoryBack)
  owned : OwnedPolygonBound
  afterPolygon : PolygonBudget
  afterCapture : PolygonCaptureBudget
  analysis : IntervalSource.check_owned_analysis
    (Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView staged manifest) slabs ⟨1#usize⟩ ⟨1#usize⟩ =
      ok (.Ok owned, afterPolygon, afterCapture)
  replacementBack : AnalysisReturned → PendingGuardedDelay
  replacement : PendingGuardedDelay.replace_analysis initial slabs ⟨1#usize⟩ ⟨1#usize⟩ =
    ok (.Ok { initial with phase := .Checked owned (.Unpaid 0#usize) }, replacementBack, afterPolygon, afterCapture)
  history : History staged manifest request { initial with phase := .Checked owned (.Unpaid 0#usize) }
  invariant : Invariant staged manifest request { initial with phase := .Checked owned (.Unpaid 0#usize) }
  interval : GuardedInterval
  afterGuard : CellGuardBudget
  resumeBack : GuardedDelayProgress → PendingGuardedDelay
  resume : PendingGuardedDelay.resume { initial with phase := .Checked owned (.Unpaid 0#usize) } ⟨1#usize⟩ =
    ok (.Ready ⟨staged, interval⟩, resumeBack, afterGuard)
  guard_paid : afterGuard.remaining.val + 1 = 1
  ready : ReadyEvidence staged manifest ⟨staged, interval⟩
  original_slabs : ready.saved.slabs = slabs
  slab_origins : ∀ index, index < ready.saved.slabs.val.length →
    SlabOrigin (slabAt (analysisInput staged manifest ⟨staged, interval⟩ ready) index)
  duration_valid : Duration.Valid staged.prepared.assessment.duration
  declared : DeclaredBelow staged manifest ⟨staged, interval⟩ ready
  manifest_nonempty : 0 < manifest.count.val
  incoming_positive : 0 < (PolygonMeaning.amountRadius staged.source.radius : ℝ)
  duration_positive : 0 < preparedDuration ⟨staged, interval⟩
  charge_nonzero : 0 < slabNumerator input 0
  endpoint_nonzero : PolygonCellGuard.wordValue (PolygonCellGuard.cellAt (slabAt input 0).endpoint 1).bits = 1

/-- The fixture supplies all decoder and slab constructor origins without caller premises. -/
theorem fixture_constructor_origins :
    NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits oneWord = ok (some decodedOne) ∧
    NavierArithmeticSource.reference.duration.Duration.from_bits 1#u64 = ok (.Ok decodedDuration) ∧
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new decodedDuration ones = ok slab ∧
    NavierArithmeticSource.reference.observation.Threshold.from_bits eightWord = ok (.Ok threshold) ∧
    (∀ index, index < input.slabs.val.length → SlabOrigin (slabAt input index)) := by
  refine ⟨one_decoded.1, duration_decoded.1, slab_constructed.1, ?_, origins⟩
  simp only [NavierArithmeticSource.reference.observation.Threshold.from_bits, eight_decoded.1, bind_tc_ok]
  rfl

/-- This private-lane run reaches Ready and proves whole-interval absence on its paid original entry. -/
theorem fixture_ready_exists : Nonempty FixtureReadyRun := by
  obtain ⟨factoryBack, factory⟩ := factory_called
  obtain ⟨owned, afterPolygon, afterCapture, bound, analysis, constructed, admitted, same⟩ := analysis_called
  obtain ⟨replacementBack, replacement⟩ := replacement_called owned afterPolygon afterCapture analysis
  have invariant := replacement_success_invariant staged manifest request initial
    { initial with phase := .Checked owned (.Unpaid 0#usize) } slabs ⟨1#usize⟩ afterPolygon
    ⟨1#usize⟩ afterCapture replacementBack initial_invariant replacement
  have history : History staged manifest request { initial with phase := .Checked owned (.Unpaid 0#usize) } :=
    .replacement initial _ slabs ⟨1#usize⟩ afterPolygon ⟨1#usize⟩ afterCapture replacementBack
      (.initial initial factoryBack factory) replacement
  obtain ⟨afterGuard, checked, guard_paid⟩ := manifest_called bound owned constructed admitted same
  obtain ⟨interval, captured⟩ := capture_owned_total staged manifest owned bound admitted same
  obtain ⟨resumeBack, resume⟩ := resume_called owned interval afterGuard checked captured
  obtain ⟨execution⟩ := check_owned_success_returned _ _ _ _ _ _ _ analysis
  let saved : SavedAnalysis staged manifest owned :=
    ⟨slabs, ⟨1#usize⟩, afterPolygon, ⟨1#usize⟩, afterCapture, analysis, execution⟩
  have checkpoint : CheckpointValid manifest owned (.Unpaid 0#usize) := invariant.phase.2
  have covered := returned_prefix manifest saved.execution.bound owned 0#usize ⟨1#usize⟩ afterGuard (.Ok ())
    invariant.bounded checkpoint.1 saved.execution.bound_admitted saved.execution.correspondence checkpoint.2 checked
  have custody := capture_owned_same_bound staged manifest owned saved.execution.bound interval
    saved.execution.bound_admitted saved.execution.correspondence captured
  have source_retained : interval.source = staged.source := by
    rw [custody.source, saved_analysis_inherited staged manifest owned saved, invariant.source_radius]
  let ready : ReadyEvidence staged manifest ⟨staged, interval⟩ :=
    ⟨owned, saved, rfl, covered.2.2, custody, source_retained⟩
  have retained_origins : ∀ index, index < ready.saved.slabs.val.length →
      SlabOrigin (slabAt (analysisInput staged manifest ⟨staged, interval⟩ ready) index) := origins
  have coherent_ready := coherent_slabs_of_origins (analysisInput staged manifest ⟨staged, interval⟩ ready)
    retained_origins
  have duration : Duration.Valid staged.prepared.assessment.duration := duration_decoded.2.2
  refine ⟨⟨factoryBack, factory, owned, afterPolygon, afterCapture, analysis, replacementBack, replacement,
    history, invariant, interval, afterGuard, resumeBack, resume, guard_paid, ready, rfl,
    retained_origins, duration, ready_declared_manifest_below staged manifest _ ready coherent_ready duration,
    by decide, ?_, ?_, ?_, ?_⟩⟩
  · change (0 : ℝ) < (denote incoming : ℝ) / 2 ^ 4297
    rw [incoming_value]
    positivity
  · unfold preparedDuration
    rw [custody.duration]
    change (0 : ℝ) < (Word.magnitude decodedDuration.bits : ℝ) / 2 ^ 1074
    rw [duration_decoded.2.1]
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  · rw [source_numerator]
    positivity
  · change PolygonCellGuard.wordValue decodedOne.bits = 1
    rw [one_decoded.2.1]
    norm_num [PolygonCellGuard.wordValue, signedWord, Word.magnitude, Word.exponent, Word.fraction, oneWord]

end Navier.Verification.GuardedReadyWitness

/-- info: 'Navier.Verification.GuardedReadyWitness.fixture_constructor_origins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyWitness.fixture_constructor_origins
/-- info: 'Navier.Verification.GuardedReadyWitness.fixture_ready_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyWitness.fixture_ready_exists
