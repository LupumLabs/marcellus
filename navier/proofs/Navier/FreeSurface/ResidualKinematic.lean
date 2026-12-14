import Navier.FreeSurface.ResidualRational
import Navier.FreeSurface.ResidualMoment
import Navier.FreeSurface.ResidualContext

/-! Ordered checked arithmetic for the source kinematic square. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial

namespace Navier.FreeSurface.ResidualKinematic

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev SignedArray := Array Signed 2#usize
abbrev WordArray := Array Std.U64 2#usize
abbrev Check (α : Type) := Result (core.result.Result α Refusal)

def TraceReply (wanted : Int) (operations : List Int)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = wanted
  | .Err error => error = .ArithmeticCapacity .Kinematic ∧
      ∃ attempted ∈ operations, capacity ≤ attempted.natAbs

private def checkedSigned (calculation : Result (core.result.Result Signed Unit)) : Check Signed := do
  let reply ← calculation
  free_surface.residual.checked reply .Kinematic

private theorem checkedSigned_spec (calculation : Result (core.result.Result Signed Unit)) (wanted : Int)
    (total : calculation ⦃ reply => SignedReply reply wanted ⦄) :
    checkedSigned calculation ⦃ reply => TraceReply wanted [wanted] reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out =>
    simp only [checkedSigned, called, bind_tc_ok, free_surface.residual.checked, spec_ok, TraceReply]
    exact meaning
  | Err error =>
    cases error
    simp only [checkedSigned, called, bind_tc_ok, free_surface.residual.checked, spec_ok, TraceReply]
    exact ⟨True.intro, wanted, List.mem_singleton_self _, meaning⟩

private def checkBind (calculation : Check Signed) (next : Signed → Check Signed) : Check Signed := do
  let reply ← calculation
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue value => next value
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Signed (core.convert.FromSame Refusal) residual

private theorem checkBind_spec (calculation : Check Signed) (next : Signed → Check Signed)
    (middle wanted : Int) (before after : List Int)
    (total : calculation ⦃ reply => TraceReply middle before reply ⦄)
    (continuation : ∀ value, Canonical value → signedValue value = middle →
      next value ⦃ reply => TraceReply wanted after reply ⦄) :
    checkBind calculation next ⦃ reply => TraceReply wanted (before ++ after) reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok value =>
    simp only [checkBind, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_mono (continuation value meaning.1 meaning.2)
    intro reply correct
    cases reply with
    | Ok out => exact correct
    | Err error =>
      obtain ⟨stage, attempted, member, overflow⟩ := correct
      exact ⟨stage, attempted, List.mem_append_right _ member, overflow⟩
  | Err error =>
    simp only [checkBind, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, TraceReply]
    obtain ⟨stage, attempted, member, overflow⟩ := meaning
    exact ⟨stage, attempted, List.mem_append_left _ member, overflow⟩

def heightNumerator (eta0 eta1 : Std.U64) (rate : Natural) : Int :=
  (wordValue eta1 - wordValue eta0) * 32 * (natValue rate : Int)

def z0 (beta native0 : Signed) (eta0 eta1 : Std.U64) (rate : Natural) : Int :=
  heightNumerator eta0 eta1 rate - signedValue beta * signedValue native0

def z1 (beta native0 native1 : Signed) : Int :=
  signedValue beta * signedValue native0 - signedValue beta * signedValue native1

def quadratic (first second : Int) : Int := first * first * 6 + first * second * 6 + second * second * 2

theorem quadratic_nonnegative (first second : Int) : 0 ≤ quadratic first second := by
  have identity : 2 * quadratic first second = (3 * first + 2 * second) ^ 2 + 3 * first ^ 2 := by
    unfold quadratic
    ring
  nlinarith only [identity, sq_nonneg (3 * first + 2 * second), sq_nonneg first]

def phaseOperations (beta native0 native1 : Signed) (eta0 eta1 : Std.U64) (rate : Natural)
    (initial : Signed) : List Int :=
  let delta := wordValue eta1 - wordValue eta0
  let first := z0 beta native0 eta0 eta1 rate
  let second := z1 beta native0 native1
  [delta, delta * 32, heightNumerator eta0 eta1 rate,
    signedValue beta * signedValue native0, signedValue beta * signedValue native1,
    first, second, first * first, first * second, second * second,
    first * first * 6, signedValue initial + first * first * 6,
    first * second * 6, signedValue initial + first * first * 6 + first * second * 6,
    second * second * 2, signedValue initial + quadratic first second]

private def phaseCalculation (beta native0 native1 : Signed) (eta0 eta1 : Std.U64)
    (rate : Natural) (initial : Signed) : Check Signed := do
  let endValue ← free_surface.residual.arithmetic.Signed.from_word eta1
  let startValue ← free_surface.residual.arithmetic.Signed.from_word eta0
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.subtract endValue startValue)) fun delta =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word delta 32#u64)) fun scaled =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale scaled rate)) fun height =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.multiply beta native0)) fun beta0 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.multiply beta native1)) fun beta1 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.subtract height beta0)) fun first =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.subtract beta0 beta1)) fun second =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.multiply first first)) fun square0 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.multiply first second)) fun middle =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.multiply second second)) fun square1 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word square0 6#u64)) fun term0 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.add initial term0)) fun partial0 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word middle 6#u64)) fun term1 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.add partial0 term1)) fun partial1 =>
  checkBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word square1 2#u64)) fun term2 =>
  checkedSigned (free_surface.residual.arithmetic.Signed.add partial1 term2)

private theorem phaseCalculation_spec (beta native0 native1 : Signed) (eta0 eta1 : Std.U64)
    (rate : Natural) (initial : Signed) :
    phaseCalculation beta native0 native1 eta0 eta1 rate initial ⦃ reply =>
      TraceReply (signedValue initial + quadratic (z0 beta native0 eta0 eta1 rate) (z1 beta native0 native1))
        (phaseOperations beta native0 native1 eta0 eta1 rate initial) reply ⦄ := by
  let d := wordValue eta1 - wordValue eta0
  let h := d * 32 * (natValue rate : Int)
  let b0 := signedValue beta * signedValue native0
  let b1 := signedValue beta * signedValue native1
  let f := h - b0
  let s := b0 - b1
  change phaseCalculation beta native0 native1 eta0 eta1 rate initial ⦃ reply =>
    TraceReply (signedValue initial + quadratic f s)
      [d, d * 32, h, b0, b1, f, s, f * f, f * s, s * s, f * f * 6,
        signedValue initial + f * f * 6, f * s * 6,
        signedValue initial + f * f * 6 + f * s * 6, s * s * 2,
        signedValue initial + quadratic f s] reply ⦄
  unfold phaseCalculation
  obtain ⟨lastWord, last_call, _, last_value⟩ := spec_imp_exists (from_word_spec eta1)
  rw [last_call, bind_tc_ok]
  obtain ⟨firstWord, first_call, _, first_value⟩ := spec_imp_exists (from_word_spec eta0)
  rw [first_call, bind_tc_ok]
  apply checkBind_spec (middle := d) (before := [d])
  · apply checkedSigned_spec
    simpa only [last_value, first_value] using signed_subtract_spec lastWord firstWord
  intro delta _ delta_value
  apply checkBind_spec (middle := d * 32) (before := [d * 32])
  · apply checkedSigned_spec
    simpa only [delta_value, show (32#u64 : Std.U64).val = 32 from rfl, Nat.cast_ofNat] using
      signed_scale_word_spec delta 32#u64
  intro scaled _ scaled_value
  apply checkBind_spec (middle := h) (before := [h])
  · apply checkedSigned_spec
    simpa only [scaled_value] using signed_scale_spec scaled rate
  intro height _ height_value
  apply checkBind_spec (middle := b0) (before := [b0])
  · exact checkedSigned_spec _ _ (signed_multiply_spec beta native0)
  intro beta0 _ beta0_value
  apply checkBind_spec (middle := b1) (before := [b1])
  · exact checkedSigned_spec _ _ (signed_multiply_spec beta native1)
  intro beta1 _ beta1_value
  apply checkBind_spec (middle := f) (before := [f])
  · apply checkedSigned_spec
    simpa only [height_value, beta0_value] using signed_subtract_spec height beta0
  intro first _ first_value
  apply checkBind_spec (middle := s) (before := [s])
  · apply checkedSigned_spec
    simpa only [beta0_value, beta1_value] using signed_subtract_spec beta0 beta1
  intro second _ second_value
  apply checkBind_spec (middle := f * f) (before := [f * f])
  · apply checkedSigned_spec
    simpa only [first_value] using signed_multiply_spec first first
  intro square0 _ square0_value
  apply checkBind_spec (middle := f * s) (before := [f * s])
  · apply checkedSigned_spec
    simpa only [first_value, second_value] using signed_multiply_spec first second
  intro middle _ middle_value
  apply checkBind_spec (middle := s * s) (before := [s * s])
  · apply checkedSigned_spec
    simpa only [second_value] using signed_multiply_spec second second
  intro square1 _ square1_value
  apply checkBind_spec (middle := f * f * 6) (before := [f * f * 6])
  · apply checkedSigned_spec
    simpa only [square0_value, show (6#u64 : Std.U64).val = 6 from rfl, Nat.cast_ofNat] using
      signed_scale_word_spec square0 6#u64
  intro term0 _ term0_value
  apply checkBind_spec (middle := signedValue initial + f * f * 6)
    (before := [signedValue initial + f * f * 6])
  · apply checkedSigned_spec
    simpa only [term0_value] using signed_add_spec initial term0
  intro partial0 _ partial0_value
  apply checkBind_spec (middle := f * s * 6) (before := [f * s * 6])
  · apply checkedSigned_spec
    simpa only [middle_value, show (6#u64 : Std.U64).val = 6 from rfl, Nat.cast_ofNat] using
      signed_scale_word_spec middle 6#u64
  intro term1 _ term1_value
  apply checkBind_spec (middle := signedValue initial + f * f * 6 + f * s * 6)
    (before := [signedValue initial + f * f * 6 + f * s * 6])
  · apply checkedSigned_spec
    simpa only [partial0_value, term1_value] using signed_add_spec partial0 term1
  intro partial1 _ partial1_value
  apply checkBind_spec (middle := s * s * 2) (before := [s * s * 2])
  · apply checkedSigned_spec
    simpa only [square1_value, show (2#u64 : Std.U64).val = 2 from rfl, Nat.cast_ofNat] using
      signed_scale_word_spec square1 2#u64
  intro term2 _ term2_value
  apply checkedSigned_spec
  simpa only [partial1_value, term2_value, quadratic, add_assoc] using signed_add_spec partial1 term2

private def phaseFinish (calculation : Check Signed) (phase : Std.Usize) :
    Result (ControlFlow (Signed × Std.Usize) (core.result.Result Signed Refusal)) := do
  let reply ← calculation
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue value =>
    let next ← phase + 1#usize
    ok (.cont (value, next))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Signed (core.convert.FromSame Refusal) residual
    ok (.done result)

private theorem phaseFinish_outer {α : Type} (calculation : Result α) (next : α → Check Signed)
    (phase : Std.Usize) :
    phaseFinish (do let value ← calculation; next value) phase = (do
      let value ← calculation
      phaseFinish (next value) phase) := by
  simp only [phaseFinish, bind_assoc_eq]

private theorem phaseFinish_bind (calculation : Check Signed) (next : Signed → Check Signed)
    (phase : Std.Usize) :
    phaseFinish (checkBind calculation next) phase = (do
      let reply ← calculation
      let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
      match flow with
      | core.ops.control_flow.ControlFlow.Continue value => phaseFinish (next value) phase
      | core.ops.control_flow.ControlFlow.Break residual =>
        let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Signed (core.convert.FromSame Refusal) residual
        ok (.done result)) := by
  simp only [phaseFinish, checkBind, bind_assoc_eq]
  congr 1
  funext reply
  cases reply <;> rfl

private theorem kinematic_body_equation (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural)
    (current : Signed) (phase : Std.Usize) (inside : phase.val < 2) :
    free_surface.residual.kinematic_numerator_loop.body context native0 native1 eta0 eta1 rate current phase =
      phaseFinish (phaseCalculation context.beta
        (arrayEntry native0 ⟨phase.val, inside⟩) (arrayEntry native1 ⟨phase.val, inside⟩)
        (arrayEntry eta0 ⟨phase.val, inside⟩) (arrayEntry eta1 ⟨phase.val, inside⟩) rate current) phase := by
  have active : phase < 2#usize := by
    simpa only [UScalar.lt_equiv, show (2#usize : Std.Usize).val = 2 from rfl] using inside
  have read0 := array_read native0 phase (by simpa using inside)
  have read1 := array_read native1 phase (by simpa using inside)
  have readE0 := array_read eta0 phase (by simpa using inside)
  have readE1 := array_read eta1 phase (by simpa using inside)
  simp only [free_surface.residual.kinematic_numerator_loop.body, if_pos active,
    read0, read1, readE0, readE1, bind_tc_ok, phaseCalculation,
    phaseFinish_outer, phaseFinish_bind]
  simp only [phaseFinish, checkedSigned, bind_assoc_eq]
  rfl

open Navier.FreeSurface.ResidualMoment

def phaseTerm (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) (index : Nat) : Int :=
  if inside : index < 2 then
    quadratic (z0 context.beta (arrayEntry native0 ⟨index, inside⟩)
      (arrayEntry eta0 ⟨index, inside⟩) (arrayEntry eta1 ⟨index, inside⟩) rate)
      (z1 context.beta (arrayEntry native0 ⟨index, inside⟩) (arrayEntry native1 ⟨index, inside⟩))
  else 0

def numeratorValue (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) : Int :=
  ∑ index ∈ Finset.range 2, phaseTerm context native0 native1 eta0 eta1 rate index

def PhaseFailure (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) (initial : Signed) (start : Nat) : Prop :=
  ∃ (phase : Fin 2) (current : Signed), start ≤ phase.val ∧
    Accumulator initial (phaseTerm context native0 native1 eta0 eta1 rate) start phase.val current ∧
    ∃ attempted ∈ phaseOperations context.beta (arrayEntry native0 phase) (arrayEntry native1 phase)
      (arrayEntry eta0 phase) (arrayEntry eta1 phase) rate current, capacity ≤ attempted.natAbs

def NumeratorReply (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) (initial : Signed) (start : Nat)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Accumulator initial (phaseTerm context native0 native1 eta0 eta1 rate) start 2 out
  | .Err error => error = .ArithmeticCapacity .Kinematic ∧
      PhaseFailure context native0 native1 eta0 eta1 rate initial start

theorem kinematic_numerator_body_spec (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural)
    (initial current : Signed) (start : Nat) (phase : Std.Usize)
    (lower : start ≤ phase.val) (upper : phase.val ≤ 2)
    (prior : Accumulator initial (phaseTerm context native0 native1 eta0 eta1 rate) start phase.val current) :
    free_surface.residual.kinematic_numerator_loop.body context native0 native1 eta0 eta1 rate current phase
      ⦃ reply => match reply with
      | .done result => NumeratorReply context native0 native1 eta0 eta1 rate initial start result
      | .cont (out, next) => start ≤ next.val ∧ next.val ≤ 2 ∧
          Accumulator initial (phaseTerm context native0 native1 eta0 eta1 rate) start next.val out ∧
          2 - next.val < 2 - phase.val ⦄ := by
  by_cases inside : phase.val < 2
  · rw [kinematic_body_equation context native0 native1 eta0 eta1 rate current phase inside]
    obtain ⟨reply, called, meaning⟩ := spec_imp_exists
      (phaseCalculation_spec context.beta (arrayEntry native0 ⟨phase.val, inside⟩)
        (arrayEntry native1 ⟨phase.val, inside⟩) (arrayEntry eta0 ⟨phase.val, inside⟩)
        (arrayEntry eta1 ⟨phase.val, inside⟩) rate current)
    simp only [phaseFinish, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases reply with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, NumeratorReply]
      exact ⟨meaning.1, ⟨phase.val, inside⟩, current, lower, prior, meaning.2⟩
    | Ok out =>
      obtain ⟨next, advance, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := phase) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = phase.val + 1 := by scalar_tac
      simp only [bind_tc_ok, advance, spec_ok]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [next_count]
      apply accumulator_step initial current out _ start phase.val prior meaning.1
      simpa only [phaseTerm, dif_pos inside] using meaning.2
  · have inactive : ¬phase < 2#usize := by
      simpa only [UScalar.lt_equiv, show (2#usize : Std.Usize).val = 2 from rfl] using inside
    have finished : phase.val = 2 := by omega
    simp only [free_surface.residual.kinematic_numerator_loop.body, if_neg inactive, spec_ok, NumeratorReply]
    simpa only [finished] using prior

theorem kinematic_numerator_loop_spec (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural)
    (initial current : Signed) (start : Nat) (phase : Std.Usize)
    (lower : start ≤ phase.val) (upper : phase.val ≤ 2)
    (prior : Accumulator initial (phaseTerm context native0 native1 eta0 eta1 rate) start phase.val current) :
    free_surface.residual.kinematic_numerator_loop context native0 native1 eta0 eta1 rate current phase
      ⦃ reply => NumeratorReply context native0 native1 eta0 eta1 rate initial start reply ⦄ := by
  unfold free_surface.residual.kinematic_numerator_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Signed × Std.Usize) => 2 - state.2.val)
    (inv := fun (value, index) => start ≤ index.val ∧ index.val ≤ 2 ∧
      Accumulator initial (phaseTerm context native0 native1 eta0 eta1 rate) start index.val value)
    (post := fun reply => NumeratorReply context native0 native1 eta0 eta1 rate initial start reply)
    (body := fun (value, index) =>
      free_surface.residual.kinematic_numerator_loop.body context native0 native1 eta0 eta1 rate value index)
    (x := (current, phase))
  · rintro ⟨value, index⟩ ⟨low, high, correct⟩
    apply spec_mono (kinematic_numerator_body_spec context native0 native1 eta0 eta1 rate
      initial value start index low high correct)
    intro reply meaning
    cases reply with
    | done result => exact meaning
    | cont state =>
      rcases state with ⟨out, next⟩
      exact ⟨⟨meaning.1, meaning.2.1, meaning.2.2.1⟩, meaning.2.2.2⟩
  · exact ⟨lower, upper, prior⟩

theorem kinematic_numerator_spec (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural) :
    free_surface.residual.kinematic_numerator context native0 native1 eta0 eta1 rate
      ⦃ reply => NumeratorReply context native0 native1 eta0 eta1 rate
        free_surface.residual.arithmetic.Signed.ZERO 0 reply ⦄ :=
  kinematic_numerator_loop_spec context native0 native1 eta0 eta1 rate _ _ 0 0#usize
    (by decide) (by decide) (accumulator_initial _ _ 0)

theorem kinematic_numerator_success (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural) (out : Signed)
    (actual : free_surface.residual.kinematic_numerator context native0 native1 eta0 eta1 rate = ok (.Ok out)) :
    Canonical out ∧ signedValue out = numeratorValue context native0 native1 eta0 eta1 rate := by
  have correct := kinematic_numerator_spec context native0 native1 eta0 eta1 rate
  rw [actual] at correct
  change Accumulator _ _ 0 2 out at correct
  refine ⟨correct.2 (by decide), ?_⟩
  simpa only [partial_zero, signed_zero_value, zero_add, numeratorValue] using correct.1

theorem numerator_nonnegative (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural) :
    0 ≤ numeratorValue context native0 native1 eta0 eta1 rate := by
  apply Finset.sum_nonneg
  intro index _
  unfold phaseTerm
  split
  · exact quadratic_nonnegative _ _
  · exact le_refl _

theorem kinematic_numerator_terminal (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural)
    (current : Signed) (phase : Std.Usize) (finished : 2 ≤ phase.val) :
    free_surface.residual.kinematic_numerator_loop context native0 native1 eta0 eta1 rate current phase =
      ok (.Ok current) := by
  have inactive : ¬phase < 2#usize := by
    simpa only [UScalar.lt_equiv, show (2#usize : Std.Usize).val = 2 from rfl] using (by omega : ¬phase.val < 2)
  have body : free_surface.residual.kinematic_numerator_loop.body
      context native0 native1 eta0 eta1 rate current phase = ok (.done (.Ok current)) := by
    simp only [free_surface.residual.kinematic_numerator_loop.body, if_neg inactive]
  have total : free_surface.residual.kinematic_numerator_loop context native0 native1 eta0 eta1 rate current phase
      ⦃ reply => reply = .Ok current ⦄ := by
    unfold free_surface.residual.kinematic_numerator_loop
    apply loop.spec_decr_nat (measure := fun _ => 0)
      (inv := fun state : Signed × Std.Usize => state.1 = current ∧ state.2 = phase)
      (post := fun reply => reply = core.result.Result.Ok current)
      (body := fun (value, index) => free_surface.residual.kinematic_numerator_loop.body
        context native0 native1 eta0 eta1 rate value index) (x := (current, phase))
    · rintro ⟨value, index⟩ ⟨sameV, sameI⟩
      change value = current at sameV
      change index = phase at sameI
      simp only [sameV, sameI, body, spec_ok]
    · exact ⟨rfl, rfl⟩
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

theorem kinematic_numerator_body_total (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural)
    (current : Signed) (phase : Std.Usize) :
    ∃ reply, free_surface.residual.kinematic_numerator_loop.body
      context native0 native1 eta0 eta1 rate current phase = ok reply := by
  by_cases bounded : phase.val ≤ 2
  · obtain ⟨reply, called, _⟩ := spec_imp_exists
      (kinematic_numerator_body_spec context native0 native1 eta0 eta1 rate current current phase.val phase
        (Nat.le_refl _) bounded (accumulator_initial _ _ _))
    exact ⟨reply, called⟩
  · have inactive : ¬phase < 2#usize := by
      simpa only [UScalar.lt_equiv, show (2#usize : Std.Usize).val = 2 from rfl] using (by omega : ¬phase.val < 2)
    exact ⟨.done (.Ok current), by
      simp only [free_surface.residual.kinematic_numerator_loop.body, if_neg inactive]⟩

theorem kinematic_numerator_loop_total (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural)
    (current : Signed) (phase : Std.Usize) :
    ∃ reply, free_surface.residual.kinematic_numerator_loop
      context native0 native1 eta0 eta1 rate current phase = ok reply := by
  by_cases bounded : phase.val ≤ 2
  · obtain ⟨reply, called, _⟩ := spec_imp_exists
      (kinematic_numerator_loop_spec context native0 native1 eta0 eta1 rate current current phase.val phase
        (Nat.le_refl _) bounded (accumulator_initial _ _ _))
    exact ⟨reply, called⟩
  · exact ⟨.Ok current, kinematic_numerator_terminal context native0 native1 eta0 eta1 rate current phase (by omega)⟩

def scale : Nat := 2 ^ 48

theorem q48_equation : free_surface.residual.Q48 = ok 281474976710656#u64 := by
  unfold free_surface.residual.Q48
  rfl

def rawNumerator (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Nat) : Int :=
  ∑ index ∈ Finset.range 2, if inside : index < 2 then
    quadratic ((wordValue (arrayEntry eta1 ⟨index, inside⟩) - wordValue (arrayEntry eta0 ⟨index, inside⟩)) *
      32 * (rate : Int) - signedValue context.beta * signedValue (arrayEntry native0 ⟨index, inside⟩))
      (z1 context.beta (arrayEntry native0 ⟨index, inside⟩) (arrayEntry native1 ⟨index, inside⟩))
  else 0

theorem numerator_eq_raw (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) :
    numeratorValue context native0 native1 eta0 eta1 rate = rawNumerator context native0 native1 eta0 eta1 (natValue rate) := rfl


def RawReply (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = rawNumerator context native0 native1 eta0 eta1 (natValue rate)
  | .Err error => error = .ArithmeticCapacity .Kinematic ∧ PhaseFailure context native0 native1 eta0 eta1 rate
      free_surface.residual.arithmetic.Signed.ZERO 0

theorem raw_numerator_nonnegative (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Nat) : 0 ≤ rawNumerator context native0 native1 eta0 eta1 rate := by
  apply Finset.sum_nonneg
  intro index _
  split
  · exact quadratic_nonnegative _ _
  · exact le_refl _

theorem kinematic_numerator_raw_spec (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (eta0 eta1 : WordArray) (rate : Natural) :
    free_surface.residual.kinematic_numerator context native0 native1 eta0 eta1 rate ⦃ reply =>
      RawReply context native0 native1 eta0 eta1 rate reply ⦄ := by
  apply spec_mono (kinematic_numerator_spec context native0 native1 eta0 eta1 rate)
  intro reply meaning
  cases reply with
  | Err error => exact meaning
  | Ok out =>
    refine ⟨meaning.2 (by decide), ?_⟩
    calc signedValue out = numeratorValue context native0 native1 eta0 eta1 rate := by
           simpa only [partial_zero, signed_zero_value, zero_add, numeratorValue] using meaning.1
         _ = _ := numerator_eq_raw context native0 native1 eta0 eta1 rate

def etaStart (receipt : free_surface.CellReceipt) : WordArray := receipt.reconstruction.eta_start.words
def etaEnd (receipt : free_surface.CellReceipt) : WordArray := receipt.reconstruction.eta_end.words

def denominator (context : free_surface.residual.Context) : Nat :=
  (natValue context.native_denominator * scale) ^ 2 * 192

def KinematicFailure (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (error : Refusal) : Prop :=
  (error = .ArithmeticCapacity .Kinematic ∧
    (Navier.FreeSurface.ResidualContext.PrefixOverflow [natValue context.kappa_denominator, scale] ∨
     Navier.FreeSurface.ResidualContext.PrefixOverflow [natValue context.native_denominator, scale] ∨
     (∃ rate : Natural, natValue rate = natValue context.kappa_denominator * scale ∧
       PhaseFailure context native0 native1 (etaStart receipt) (etaEnd receipt) rate
         free_surface.residual.arithmetic.Signed.ZERO 0) ∨
     capacity ≤ (natValue context.native_denominator * scale) ^ 2 ∨
     capacity ≤ denominator context)) ∨
  (error = .ArithmeticInvariant .Kinematic ∧ natValue context.native_denominator = 0)

def KinematicReply (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray)
    (reply : core.result.Result ResidualRational.Stored Refusal) : Prop :=
  match reply with
  | .Ok out => 0 < ResidualRational.denominatorValue out ∧
      0 < natValue context.native_denominator ∧
      ResidualRational.value out =
        (rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
          (natValue context.kappa_denominator * scale) : ℚ) / denominator context ∧
      (rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue context.kappa_denominator * scale) = 0 → ResidualRational.ZeroNormalized out)
  | .Err error => KinematicFailure context receipt native0 native1 error

attribute [local irreducible] natValue signedValue coefficient rawNumerator denominator scale capacity

private theorem canonical_nonnegative (value : Signed) (canonical : Canonical value)
    (positive : 0 ≤ signedValue value) : value.negative = false := by
  unfold signedValue at positive
  cases negative : value.negative with
  | false => rfl
  | true =>
    rw [negative, if_pos rfl] at positive
    have empty : natValue value.magnitude = 0 := by omega
    have correct := canonical empty
    rw [negative] at correct
    cases correct

private def resultBind {α β : Type} (calculation : Check α) (next : α → Check β) : Check β := do
  let reply ← calculation
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue value => next value
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      β (core.convert.FromSame Refusal) residual

private theorem resultBind_spec {α β : Type} (calculation : Check α) (next : α → Check β)
    (post : core.result.Result β Refusal → Prop)
    (total : calculation ⦃ reply => match reply with
      | .Ok value => next value ⦃ out => post out ⦄
      | .Err error => post (.Err error) ⦄) :
    resultBind calculation next ⦃ reply => post reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok value =>
    simpa only [resultBind, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] using meaning
  | Err error =>
    simpa only [resultBind, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok] using meaning

private theorem checkedNatural_spec (calculation : Result (core.result.Result Natural Unit))
    (wanted : Nat) (total : calculation ⦃ reply => NaturalReply reply wanted ⦄) :
    (do let reply ← calculation; free_surface.residual.checked reply .Kinematic) ⦃ reply =>
      Navier.FreeSurface.ResidualContext.CapacityReply .Kinematic wanted reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok value =>
    change natValue value = wanted at meaning
    simpa only [called, bind_tc_ok, free_surface.residual.checked, spec_ok,
      Navier.FreeSurface.ResidualContext.CapacityReply] using meaning
  | Err error =>
    simp only [called, bind_tc_ok, free_surface.residual.checked, spec_ok,
      Navier.FreeSurface.ResidualContext.CapacityReply]
    exact ⟨True.intro, meaning⟩

private def kinematicRecipe (rateCall baseCall : Check Natural) (numeratorCall : Natural → Check Signed)
    (squareCall denominatorCall : Natural → Check Natural)
    (rationalCall : Signed → Natural → Check ResidualRational.Stored) : Check ResidualRational.Stored :=
  resultBind rateCall fun rate =>
  resultBind baseCall fun base =>
  resultBind (numeratorCall rate) fun numerator =>
  resultBind (squareCall base) fun square =>
  resultBind (denominatorCall square) fun den =>
  rationalCall numerator den

private def kinematicCalculation (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (s : Natural) : Check ResidualRational.Stored :=
  kinematicRecipe (free_surface.residual.product2 context.kappa_denominator s .Kinematic)
    (free_surface.residual.product2 context.native_denominator s .Kinematic)
    (fun rate => free_surface.residual.kinematic_numerator context native0 native1 (etaStart receipt) (etaEnd receipt) rate)
    (fun base => free_surface.residual.square base .Kinematic)
    (fun square => do
      let reply ← free_surface.residual.arithmetic.mul_word square 192#u64
      free_surface.residual.checked reply .Kinematic)
    (fun numerator den => free_surface.residual.NonnegativeRational.new numerator den .Kinematic)

private theorem kinematic_new_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (numerator : Signed) (den : Natural)
    (negative_false : numerator.negative = false)
    (numerator_value : signedValue numerator = rawNumerator context native0 native1
      (etaStart receipt) (etaEnd receipt) (natValue context.kappa_denominator * scale))
    (meaning : natValue den = denominator context) :
    free_surface.residual.NonnegativeRational.new numerator den .Kinematic ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  apply spec_mono (ResidualRational.new_spec numerator den .Kinematic)
  intro reply correct
  cases reply with
  | Err error =>
    simp only [KinematicReply, KinematicFailure]
    have empty : natValue den = 0 := by
      rcases correct.2 with negative | empty
      · rw [negative_false] at negative
        cases negative
      · exact empty
    have native_zero : natValue context.native_denominator = 0 := by
      rw [meaning, denominator] at empty
      have s_positive : 0 < scale := by unfold scale; positivity
      by_contra nonzero
      have product_positive := Nat.mul_pos (Nat.pos_of_ne_zero nonzero) s_positive
      have den_positive := Nat.mul_pos (pow_pos product_positive 2) (by decide : 0 < 192)
      omega
    exact Or.inr ⟨correct.1, native_zero⟩
  | Ok out =>
    simp only [KinematicReply]
    refine ⟨correct.2.2.1, ?_, ?_, ?_⟩
    · have positive := correct.2.1
      rw [meaning, denominator] at positive
      by_contra nonzero
      have empty : natValue context.native_denominator = 0 := by omega
      simp only [empty, Nat.zero_mul, zero_pow (by decide : 2 ≠ 0)] at positive
      omega
    · simpa only [numerator_value, meaning] using correct.2.2.2.1
    · intro zero
      apply correct.2.2.2.2.1
      have absolute := signed_value_natAbs numerator
      rw [numerator_value, zero] at absolute
      exact absolute.symm

private theorem kinematicTail_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (numerator : Signed) (base : Natural)
    (base_value : natValue base = natValue context.native_denominator * scale)
    (negative_false : numerator.negative = false)
    (numerator_value : signedValue numerator = rawNumerator context native0 native1
      (etaStart receipt) (etaEnd receipt) (natValue context.kappa_denominator * scale))
    (squareCall denominatorCall : Natural → Check Natural)
    (rationalCall : Signed → Natural → Check ResidualRational.Stored)
    (square_total : ∀ base, squareCall base ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue base * natValue base) reply ⦄)
    (denominator_total : ∀ square, denominatorCall square ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue square * 192) reply ⦄)
    (rational_total : ∀ numerator den, numerator.negative = false →
      signedValue numerator = rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue context.kappa_denominator * scale) → natValue den = denominator context →
      rationalCall numerator den ⦃ reply => KinematicReply context receipt native0 native1 reply ⦄) :
    resultBind (squareCall base) (fun square => resultBind (denominatorCall square)
      (rationalCall numerator)) ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  apply resultBind_spec
  apply spec_mono (square_total base)
  intro reply meaning
  rw [base_value] at meaning
  cases reply with
  | Err error =>
    change KinematicFailure context receipt native0 native1 error
    exact Or.inl ⟨meaning.1, Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [pow_two] using meaning.2))))⟩
  | Ok square =>
    change natValue square = (natValue context.native_denominator * scale) *
      (natValue context.native_denominator * scale) at meaning
    have square_value := meaning
    apply resultBind_spec
    apply spec_mono (denominator_total square)
    intro reply meaning
    have denominator_value : natValue square * 192 = denominator context := by
      simp only [square_value, denominator, pow_two]
    rw [denominator_value] at meaning
    cases reply with
    | Err error =>
      change KinematicFailure context receipt native0 native1 error
      exact Or.inl ⟨meaning.1, Or.inr (Or.inr (Or.inr (Or.inr meaning.2)))⟩
    | Ok den =>
      change natValue den = denominator context at meaning
      exact rational_total numerator den negative_false numerator_value meaning

private theorem kinematicNumerator_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (rate base : Natural)
    (rate_value : natValue rate = natValue context.kappa_denominator * scale)
    (base_value : natValue base = natValue context.native_denominator * scale)
    (numeratorCall : Natural → Check Signed)
    (squareCall denominatorCall : Natural → Check Natural)
    (rationalCall : Signed → Natural → Check ResidualRational.Stored)
    (numerator_total : ∀ rate, numeratorCall rate ⦃ reply => RawReply context native0 native1
      (etaStart receipt) (etaEnd receipt) rate reply ⦄)
    (square_total : ∀ base, squareCall base ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue base * natValue base) reply ⦄)
    (denominator_total : ∀ square, denominatorCall square ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue square * 192) reply ⦄)
    (rational_total : ∀ numerator den, numerator.negative = false →
      signedValue numerator = rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue context.kappa_denominator * scale) → natValue den = denominator context →
      rationalCall numerator den ⦃ reply => KinematicReply context receipt native0 native1 reply ⦄) :
    resultBind (numeratorCall rate) (fun numerator => resultBind (squareCall base)
      (fun square => resultBind (denominatorCall square) (rationalCall numerator))) ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  apply resultBind_spec
  apply spec_mono (numerator_total rate)
  intro reply meaning
  cases reply with
  | Err error =>
    change KinematicFailure context receipt native0 native1 error
    exact Or.inl ⟨meaning.1, Or.inr (Or.inr (Or.inl ⟨rate, rate_value, meaning.2⟩))⟩
  | Ok numerator =>
    change Canonical numerator ∧ signedValue numerator = rawNumerator context native0 native1
      (etaStart receipt) (etaEnd receipt) (natValue rate) at meaning
    have numerator_value : signedValue numerator = rawNumerator context native0 native1
        (etaStart receipt) (etaEnd receipt) (natValue context.kappa_denominator * scale) := by
      exact meaning.2.trans (congrArg
        (rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)) rate_value)
    have nonnegative : 0 ≤ signedValue numerator :=
      (raw_numerator_nonnegative context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue rate)).trans_eq meaning.2.symm
    have negative_false := canonical_nonnegative numerator meaning.1 nonnegative
    exact kinematicTail_spec context receipt native0 native1 numerator base base_value
      negative_false numerator_value squareCall denominatorCall rationalCall square_total denominator_total rational_total


private theorem productBind_spec {β : Type} (factors : List Nat) (stage : Stage)
    (calculation : Check Natural) (next : Natural → Check β) (post : core.result.Result β Refusal → Prop)
    (total : calculation ⦃ reply => ResidualContext.ProductReply factors stage reply ⦄)
    (failed : ∀ error, error = .ArithmeticCapacity stage → ResidualContext.PrefixOverflow factors → post (.Err error))
    (continued : ∀ value, natValue value = factors.prod → next value ⦃ reply => post reply ⦄) :
    resultBind calculation next ⦃ reply => post reply ⦄ := by
  apply resultBind_spec
  apply spec_mono total
  intro reply meaning
  cases reply with
  | Ok value => exact continued value meaning
  | Err error => exact failed error meaning.1 meaning.2

private theorem list_product_two (a b : Nat) : [a, b].prod = a * b := by
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one]

private theorem kinematicBase_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (rate : Natural) (baseCall : Check Natural)
    (rate_value : natValue rate = natValue context.kappa_denominator * scale)
    (numeratorCall : Natural → Check Signed)
    (squareCall denominatorCall : Natural → Check Natural)
    (rationalCall : Signed → Natural → Check ResidualRational.Stored)
    (base_total : baseCall ⦃ reply => ResidualContext.ProductReply [natValue context.native_denominator, scale] .Kinematic reply ⦄)
    (numerator_total : ∀ rate, numeratorCall rate ⦃ reply => RawReply context native0 native1
      (etaStart receipt) (etaEnd receipt) rate reply ⦄)
    (square_total : ∀ base, squareCall base ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue base * natValue base) reply ⦄)
    (denominator_total : ∀ square, denominatorCall square ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue square * 192) reply ⦄)
    (rational_total : ∀ numerator den, numerator.negative = false →
      signedValue numerator = rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue context.kappa_denominator * scale) → natValue den = denominator context →
      rationalCall numerator den ⦃ reply => KinematicReply context receipt native0 native1 reply ⦄) :
    resultBind baseCall (fun base => resultBind (numeratorCall rate) (fun numerator => resultBind (squareCall base)
      (fun square => resultBind (denominatorCall square) (rationalCall numerator)))) ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  apply productBind_spec [natValue context.native_denominator, scale] .Kinematic baseCall _ _ base_total
  · intro error stage overflow
    change KinematicFailure context receipt native0 native1 error
    exact Or.inl ⟨stage, Or.inr (Or.inl overflow)⟩
  · intro base exact_base
    have base_value : natValue base = natValue context.native_denominator * scale :=
      exact_base.trans (list_product_two _ _)
    exact kinematicNumerator_spec context receipt native0 native1 rate base rate_value base_value
      numeratorCall squareCall denominatorCall rationalCall numerator_total square_total denominator_total rational_total

private theorem kinematicRecipe_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (rateCall baseCall : Check Natural) (numeratorCall : Natural → Check Signed)
    (squareCall denominatorCall : Natural → Check Natural)
    (rationalCall : Signed → Natural → Check ResidualRational.Stored)
    (rate_total : rateCall ⦃ reply => ResidualContext.ProductReply [natValue context.kappa_denominator, scale] .Kinematic reply ⦄)
    (base_total : baseCall ⦃ reply => ResidualContext.ProductReply [natValue context.native_denominator, scale] .Kinematic reply ⦄)
    (numerator_total : ∀ rate, numeratorCall rate ⦃ reply => RawReply context native0 native1
      (etaStart receipt) (etaEnd receipt) rate reply ⦄)
    (square_total : ∀ base, squareCall base ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue base * natValue base) reply ⦄)
    (denominator_total : ∀ square, denominatorCall square ⦃ reply =>
      ResidualContext.CapacityReply .Kinematic (natValue square * 192) reply ⦄)
    (rational_total : ∀ numerator den, numerator.negative = false →
      signedValue numerator = rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue context.kappa_denominator * scale) → natValue den = denominator context →
      rationalCall numerator den ⦃ reply => KinematicReply context receipt native0 native1 reply ⦄) :
    kinematicRecipe rateCall baseCall numeratorCall squareCall denominatorCall rationalCall ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  unfold kinematicRecipe
  apply productBind_spec [natValue context.kappa_denominator, scale] .Kinematic rateCall _ _ rate_total
  · intro error stage overflow
    change KinematicFailure context receipt native0 native1 error
    exact Or.inl ⟨stage, Or.inl overflow⟩
  · intro rate exact_rate
    have rate_value : natValue rate = natValue context.kappa_denominator * scale :=
      exact_rate.trans (list_product_two _ _)
    exact kinematicBase_spec context receipt native0 native1 rate baseCall rate_value
      numeratorCall squareCall denominatorCall rationalCall base_total numerator_total square_total denominator_total rational_total

private theorem kinematicCalculation_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (s : Natural) (s_exact : natValue s = scale) :
    kinematicCalculation context receipt native0 native1 s ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  unfold kinematicCalculation
  apply kinematicRecipe_spec context receipt native0 native1
  · simpa only [s_exact] using ResidualContext.product2_spec context.kappa_denominator s .Kinematic
  · simpa only [s_exact] using ResidualContext.product2_spec context.native_denominator s .Kinematic
  · exact fun rate => kinematic_numerator_raw_spec context native0 native1 (etaStart receipt) (etaEnd receipt) rate
  · exact fun base => ResidualContext.square_spec base .Kinematic
  · intro square
    simpa only [show (192#u64 : Std.U64).val = 192 from rfl] using
      checkedNatural_spec _ _ (mul_word_spec square 192#u64)
  · exact kinematic_new_spec context receipt native0 native1


theorem kinematic_spec (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) :
    free_surface.residual.kinematic context receipt native0 native1 ⦃ reply =>
      KinematicReply context receipt native0 native1 reply ⦄ := by
  simp only [free_surface.residual.kinematic, free_surface.CellReceipt.impl.reconstruction,
    free_surface.CellReconstruction.impl.eta_start, free_surface.CellReconstruction.impl.eta_end,
    free_surface.Q44Phase.impl.words, NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words,
    q48_equation, bind_tc_ok]
  obtain ⟨s, s_call, s_value⟩ := spec_imp_exists (natural_spec 281474976710656#u64)
  have s_exact : natValue s = scale := by
    calc natValue s = 281474976710656 := s_value
         _ = scale := by norm_num [scale]
  simp only [s_call, bind_tc_ok]
  have total := kinematicCalculation_spec context receipt native0 native1 s s_exact
  simp only [kinematicCalculation, kinematicRecipe, resultBind, etaStart, etaEnd, bind_assoc_eq] at total
  convert total using 1
  congr 1
  funext reply0
  congr 1
  funext flow0
  cases flow0 with
  | Break residual => rfl
  | Continue rate =>
    dsimp only []
    congr 1
    funext reply1
    congr 1
    funext flow1
    cases flow1 with
    | Break residual => rfl
    | Continue base =>
      dsimp only []
      congr 1
      funext reply2
      congr 1
      funext flow2
      cases flow2 with
      | Break residual => rfl
      | Continue numerator =>
        dsimp only []
        congr 1
        funext reply3
        congr 1
        funext flow3
        cases flow3 with
        | Break residual => rfl
        | Continue square =>
          dsimp only []
          congr 1
          funext reply4
          congr 1
          funext reply5
          congr 1
          funext flow4
          cases flow4 <;> rfl


theorem kinematic_total (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) :
    ∃ reply, free_surface.residual.kinematic context receipt native0 native1 = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists (kinematic_spec context receipt native0 native1)
  exact ⟨reply, called⟩

theorem kinematic_success (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (out : ResidualRational.Stored)
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Ok out)) :
    0 < ResidualRational.denominatorValue out ∧ 0 < natValue context.native_denominator ∧
      ResidualRational.value out =
        (rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
          (natValue context.kappa_denominator * scale) : ℚ) / denominator context ∧
      (rawNumerator context native0 native1 (etaStart receipt) (etaEnd receipt)
        (natValue context.kappa_denominator * scale) = 0 → ResidualRational.ZeroNormalized out) := by
  have correct := kinematic_spec context receipt native0 native1
  rw [actual] at correct
  exact correct

theorem kinematic_refusal_stage (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (error : Refusal)
    (actual : free_surface.residual.kinematic context receipt native0 native1 = ok (.Err error)) :
    error = .ArithmeticCapacity .Kinematic ∨ error = .ArithmeticInvariant .Kinematic := by
  have correct := kinematic_spec context receipt native0 native1
  rw [actual] at correct
  exact correct.elim (fun failed => Or.inl failed.1) (fun failed => Or.inr failed.1)

end
end Navier.FreeSurface.ResidualKinematic
