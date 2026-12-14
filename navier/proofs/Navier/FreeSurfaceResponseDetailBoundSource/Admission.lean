import Navier.FreeSurfaceResponseDetailBoundSource.Context
import Navier.FreeSurfaceResponseDetailBoundSource.WordMeaning
import Navier.FreeSurfaceResponseDetailBoundSource.LoopFacts
import Navier.FreeSurfaceResponseResidualSource.OwnerInputs

/-! Exact meanings of the admitted chart words and the actual common scale.
No fitting premise replaces a successful emitted admission call. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurfaceResponseDetailBoundSource.Admission

open NavierFreeSurfaceResponseDetailBoundSource
open free_surface.response.observation_bound
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponse (wordValue)
open SharedArithmetic ResultFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (8#usize).val := ⟨by decide⟩

def chartWord (words : DetailPressureWords) (index : Fin 7) : U64 :=
  match index.val with
  | 0 => entry words.transfer.previous.«parameters» ⟨0, by decide⟩
  | 1 => entry words.transfer.previous.«parameters» ⟨1, by decide⟩
  | 2 => entry words.transfer.previous.«parameters» ⟨2, by decide⟩
  | 3 => entry words.transfer.previous.«parameters» ⟨5, by decide⟩
  | 4 => words.transfer.previous.duration
  | 5 => words.successor.duration
  | _ => words.depth.bits

def chartAddress (index : Fin 7) : Usize := Usize.ofNatCore index.val (by scalar_tac)

def chartSlot (index : Fin 7) : Fin (8#usize).val :=
  ⟨index.val, by change index.val < 8; have := index.isLt; omega⟩

@[simp] theorem chartSlot_val (index : Fin 7) : (chartSlot index).val = index.val := rfl

theorem selected_chart_call (words : DetailPressureWords) (index : Fin 7) :
    kernel.selected_word words (chartAddress index) = ok (chartWord words index) := by
  fin_cases index <;>
    simp [kernel.selected_word, chartAddress, chartWord, entry_call]

theorem selected_chart (words : DetailPressureWords) (index : Usize) (inside : index.val < 7) :
    kernel.selected_word words index = ok (chartWord words ⟨index.val, inside⟩) := by
  have same : chartAddress ⟨index.val, inside⟩ = index := UScalar.eq_imp _ _ rfl
  simpa only [same] using selected_chart_call words ⟨index.val, inside⟩

def Stored (words : DetailPressureWords) (bits : U32)
    (values : Array (reference.Register 4#usize) 8#usize) (count : ℕ) : Prop :=
  ∀ index : Fin 7, index.val < count → ∃ integer,
    free_surface.response.residual.scaled_small (chartWord words index) bits = ok (.Ok integer) ∧
      entry values (chartSlot index) = integer.magnitude

def ScaledMeaning (words : DetailPressureWords) (bits : U32)
    (returned : core.result.Result (Array (reference.Register 4#usize) 8#usize)
      free_surface.response.residual.arithmetic.Capacity) : Prop :=
  match returned with
  | .Err _ => True
  | .Ok values => Stored words bits values 7 ∧ natDenote (entry values 7) = 2^bits.val

private def chartScale (bits : U32) : Result (reference.Register 4#usize) := do
  let offset ← bits % 64#u32
  let converted ← lift (UScalar.cast .Usize bits)
  let index ← converted / 64#usize
  let word ← 1#u64 <<< offset
  let values ← Array.update (Array.repeat 4#usize 0#u64) index word
  reference.Register.from_limbs values

theorem chartScale_spec (bits : U32) (bound : bits.val < 256) :
    chartScale bits ⦃ output => natDenote output = 2^bits.val ⦄ := by
  exact OwnerInputs.scale_spec bits bound

private theorem finish_spec (words : DetailPressureWords) (bits : U32)
    (values : Array (reference.Register 4#usize) 8#usize) (bound : bits.val < 256)
    (stored : Stored words bits values 7) :
    (do let scale ← chartScale bits
        let updated ← Array.update values 7#usize scale
        ok (core.result.Result.Ok updated)) ⦃ returned => ScaledMeaning words bits returned ⦄ := by
  obtain ⟨scale, called, meaning⟩ := spec_imp_exists (chartScale_spec bits bound)
  rw [called, bind_tc_ok, update_call values 7#usize (by decide) scale, bind_tc_ok, spec_ok]
  refine ⟨?_, ?_⟩
  · intro index before
    obtain ⟨integer, integerCall, retained⟩ := stored index before
    refine ⟨integer, integerCall, ?_⟩
    rw [entry_set, chartSlot_val, if_neg (by change ¬index.val = 7; have := index.isLt; omega)]
    exact retained
  · rw [entry_set, if_pos (by rfl)]
    exact meaning

theorem scaled_loop_spec (words : DetailPressureWords) (bits : U32)
    (values : Array (reference.Register 4#usize) 8#usize) (start : Usize)
    (bound : bits.val < 256) (inside : start.val ≤ 7) (stored : Stored words bits values start.val) :
    kernel.scaled_inputs_loop words bits values start ⦃ returned => ScaledMeaning words bits returned ⦄ := by
  unfold kernel.scaled_inputs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 7-index.val)
    (inv := fun (values, index) => index.val ≤ 7 ∧ Stored words bits values index.val)
    (post := ScaledMeaning words bits)
    (body := fun (values, index) => kernel.scaled_inputs_loop.body words bits values index)
    (x := (values, start))
  · rintro ⟨values, index⟩ ⟨within, prior⟩
    dsimp only
    by_cases active : index.val < 7
    · have guard : index < 7#usize := by scalar_tac
      obtain ⟨returned, called, _⟩ := spec_imp_exists
        (scaled_small_spec (chartWord words ⟨index.val, active⟩) bits bound)
      rw [kernel.scaled_inputs_loop.body, if_pos guard,
        selected_chart words index active, bind_tc_ok, called, bind_tc_ok]
      cases returned with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          spec_ok, ScaledMeaning]
      | Ok integer =>
        obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have nextVal : next.val = index.val+1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          update_call values index (by change index.val < 8; omega) integer.magnitude,
          advanced, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro requested visited
        by_cases same : requested.val = index.val
        · refine ⟨integer, ?_, ?_⟩
          · have equal : requested = ⟨index.val, active⟩ := Fin.ext same
            simpa only [equal] using called
          · rw [entry_set, chartSlot_val, if_pos same]
        · obtain ⟨integer, integerCall, retained⟩ := prior requested (by omega)
          exact ⟨integer, integerCall,
            by simpa only [entry_set, chartSlot_val, if_neg same] using retained⟩
    · have guard : ¬index < 7#usize := by scalar_tac
      have last : index.val = 7 := by omega
      have body : kernel.scaled_inputs_loop.body words bits values index = (do
          let returned ← (do let scale ← chartScale bits
                             let updated ← Array.update values 7#usize scale
                             ok (core.result.Result.Ok updated))
          ok (ControlFlow.done returned)) := by
        simp only [kernel.scaled_inputs_loop.body, if_neg guard, chartScale,
          bind_assoc, bind_tc_ok]
      obtain ⟨returned, called, meaning⟩ := spec_imp_exists
        (finish_spec words bits values bound (by simpa only [last] using prior))
      rw [body, called, bind_tc_ok, spec_ok]
      exact meaning
  · exact ⟨inside, stored⟩

theorem scaled_inputs_successful (words : DetailPressureWords) (bits : U32)
    (values : Array (reference.Register 4#usize) 8#usize)
    (actual : kernel.scaled_inputs words bits = ok (.Ok values)) :
    bits.val < 256 ∧ Stored words bits values 7 ∧ natDenote (entry values 7) = 2^bits.val := by
  unfold kernel.scaled_inputs at actual
  by_cases excessive : bits >= DETAIL_PRESSURE_INPUT_BITS
  · rw [if_pos excessive] at actual
    cases actual
  · have bound : bits.val < 256 := by
      unfold DETAIL_PRESSURE_INPUT_BITS at excessive
      scalar_tac
    rw [if_neg excessive] at actual
    let initial : Array (reference.Register 4#usize) 8#usize :=
      Array.repeat 8#usize ({ limbs := Array.repeat 4#usize 0#u64 } : reference.Register 4#usize)
    change kernel.scaled_inputs_loop words bits initial 0#usize = ok (.Ok values) at actual
    have specification := scaled_loop_spec words bits initial 0#usize bound (by decide)
      (by intro index before; change index.val < 0 at before; omega)
    have meaning : ScaledMeaning words bits (.Ok values) := by
      simpa only [actual, spec_ok] using specification
    exact ⟨bound, meaning⟩

theorem input_words_call : kernel.INPUT_WORDS = ok 63#usize := by
  unfold kernel.INPUT_WORDS free_surface.response.MAX_VERTICAL
  obtain ⟨product, multiplied, productValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 7#usize) (y := 8#usize) (by scalar_tac))
  have productEq : product = 56#usize := by scalar_tac
  rw [productEq] at multiplied
  obtain ⟨sum, added, sumValue⟩ := spec_imp_exists
    (Usize.add_spec (x := 7#usize) (y := 56#usize) (by scalar_tac))
  have sumEq : sum = 63#usize := by scalar_tac
  rw [multiplied, bind_tc_ok, added, sumEq]

private theorem decoded_positive (word : U64) (part : free_surface.response.residual.Parts)
    (decoded : WordAdmission.Decoded word part) (sign : part.negative = false)
    (nonzero : part.mantissa.val ≠ 0) : 0 < wordValue word.val := by
  have mantissaPositive : 0 < (part.mantissa.val : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero nonzero
  have positive : 0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val := by
    rw [← decoded.exact, WordAdmission.partsValue, sign]
    simp only [Bool.false_eq_true, reduceIte]
    exact mul_pos mantissaPositive (zpow_pos (by norm_num) _)
  have realPositive : 0 < (Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val : ℝ) := by
    exact_mod_cast positive
  simpa only [Navier.FreeSurfaceResponse.ResidualWords.rationalWord_cast] using realPositive

private theorem tail_successful (first : Result (I32 × I32)) (index : Usize)
    (inside : index.val < 63)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs DetailPressureRefusal))
    (actual : (do let (minimum, maximum) ← first
                  let next ← index + 1#usize
                  ok (ControlFlow.cont (minimum, maximum, next))) = ok flow) :
    ∃ next, flow = .cont next ∧ next.2.2.val = index.val+1 := by
  obtain ⟨⟨minimum, maximum⟩, _, actual⟩ := bind_success first _ _ actual
  obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  simp only [advanced, bind_tc_ok] at actual
  refine ⟨(minimum, maximum, next), (Result.ok.inj actual).symm, ?_⟩
  scalar_tac

def ActiveMeaning (words : DetailPressureWords) (index : Usize)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs DetailPressureRefusal)) : Prop :=
  match flow with
  | .cont next => next.2.2.val = index.val+1 ∧
      ∀ first : index.val < 6, 0 < wordValue (chartWord words ⟨index.val, by omega⟩).val
  | .done (.Err _) => True
  | .done (.Ok _) => False

theorem active_successful (words : DetailPressureWords) (minimum maximum : I32) (index : Usize)
    (inside : index.val < 63)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs DetailPressureRefusal))
    (actual : kernel.admit_words_loop.body words minimum maximum index = ok flow) :
    ActiveMeaning words index flow := by
  have guard : index < 63#usize := by scalar_tac
  rw [kernel.admit_words_loop.body, input_words_call, bind_tc_ok, if_pos guard] at actual
  obtain ⟨word, wordCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨parts, partsCall, actual⟩ := bind_success _ _ _ actual
  cases parts with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at actual
    cases actual
    trivial
  | some part =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    by_cases first : index < 6#usize
    · rw [if_pos first] at actual
      cases sign : part.negative with
      | true =>
        simp only [sign, reduceIte] at actual
        cases actual
        trivial
      | false =>
        simp only [sign, Bool.false_eq_true, reduceIte] at actual
        by_cases zero : part.mantissa = 0#u64
        · rw [if_pos zero] at actual
          cases actual
          trivial
        · rw [if_neg zero] at actual
          obtain ⟨next, same, advance⟩ := tail_successful _ index inside flow actual
          rw [same]
          refine ⟨advance, ?_⟩
          intro firstBound
          have selected := selected_chart words index (by omega)
          have sameWord : chartWord words ⟨index.val, by omega⟩ = word := by
            rw [selected] at wordCall
            exact Result.ok.inj wordCall
          rw [sameWord]
          exact decoded_positive word part (parts_successful word part partsCall) sign (by scalar_tac)
    · rw [if_neg first] at actual
      obtain ⟨next, same, advance⟩ := tail_successful _ index inside flow actual
      rw [same]
      refine ⟨advance, ?_⟩
      intro impossible
      have : index < 6#usize := by scalar_tac
      exact False.elim (first this)

def TerminalMeaning (words : DetailPressureWords)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs DetailPressureRefusal)) : Prop :=
  match flow with
  | .cont _ => False
  | .done (.Err _) => True
  | .done (.Ok inputs) => inputs.fractional_bits.val < 256 ∧
      kernel.scaled_inputs words inputs.fractional_bits = ok (.Ok inputs.values)

theorem terminal_successful (words : DetailPressureWords) (minimum maximum : I32) (index : Usize)
    (outside : 63 ≤ index.val)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs DetailPressureRefusal))
    (actual : kernel.admit_words_loop.body words minimum maximum index = ok flow) :
    TerminalMeaning words flow := by
  have guard : ¬index < 63#usize := by scalar_tac
  rw [kernel.admit_words_loop.body, input_words_call, bind_tc_ok, if_neg guard] at actual
  obtain ⟨negative, _, actual⟩ := bind_success _ _ _ actual
  try simp only [lift, bind_tc_ok] at actual
  obtain ⟨top, _, actual⟩ := bind_success _ _ _ actual
  try simp only [lift, bind_tc_ok] at actual
  split at actual
  · cases actual
    trivial
  · rename_i fractionalGuard
    split at actual
    · cases actual
      trivial
    · obtain ⟨returned, scaledCall, actual⟩ := bind_success _ _ _ actual
      cases returned with
      | Err error =>
        simp only [core.result.Result.map_err,
          kernel.admit_words.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityDetailPressureRefusal.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok] at actual
        cases actual
        trivial
      | Ok values =>
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
        cases actual
        refine ⟨?_, scaledCall⟩
        unfold DETAIL_PRESSURE_INPUT_BITS at fractionalGuard
        scalar_tac

def PositivePrefix (words : DetailPressureWords) (count : ℕ) : Prop :=
  ∀ index : Fin 6, index.val < count →
    0 < wordValue (chartWord words ⟨index.val, by have := index.isLt; omega⟩).val

theorem scan_successful (words : DetailPressureWords) (inputs : kernel.Inputs)
    (actual : kernel.admit_words_loop words 0#i32 0#i32 0#usize = ok (.Ok inputs)) :
    PositivePrefix words 6 ∧ inputs.fractional_bits.val < 256 ∧
      kernel.scaled_inputs words inputs.fractional_bits = ok (.Ok inputs.values) := by
  unfold kernel.admit_words_loop at actual
  refine LoopFacts.successful
    (body := fun (minimum, maximum, index) => kernel.admit_words_loop.body words minimum maximum index)
    (invariant := fun state : I32 × I32 × Usize => state.2.2.val ≤ 63 ∧ PositivePrefix words state.2.2.val)
    (measure := fun state : I32 × I32 × Usize => 63-state.2.2.val)
    (post := fun returned : core.result.Result kernel.Inputs DetailPressureRefusal =>
      match returned with
      | .Err _ => True
      | .Ok inputs => PositivePrefix words 6 ∧ inputs.fractional_bits.val < 256 ∧
          kernel.scaled_inputs words inputs.fractional_bits = ok (.Ok inputs.values))
    (preserves := ?_) (finishes := ?_)
    (state := (0#i32, 0#i32, 0#usize))
    (valid := ⟨by decide, by intro index before; change index.val < 0 at before; omega⟩)
    (output := .Ok inputs) (actual := actual)
  · rintro ⟨minimum, maximum, index⟩ next ⟨within, prior⟩ called
    dsimp only at *
    by_cases active : index.val < 63
    · obtain ⟨advance, positive⟩ := active_successful words minimum maximum index active (.cont next) called
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro requested visited
      by_cases earlier : requested.val < index.val
      · exact prior requested earlier
      · have same : requested.val = index.val := by omega
        have atIndex := positive (by have := requested.isLt; omega)
        have equal : (⟨requested.val, by have := requested.isLt; omega⟩ : Fin 7) =
            ⟨index.val, by have := requested.isLt; omega⟩ := Fin.ext same
        simpa only [equal] using atIndex
    · exact False.elim (terminal_successful words minimum maximum index (by omega) (.cont next) called)
  · rintro ⟨minimum, maximum, index⟩ returned ⟨within, prior⟩ called
    dsimp only at *
    cases returned with
    | Err error => trivial
    | Ok inputs =>
      by_cases active : index.val < 63
      · exact False.elim (active_successful words minimum maximum index active (.done (.Ok inputs)) called)
      · obtain ⟨bound, scaledCall⟩ := terminal_successful words minimum maximum index
          (by omega) (.done (.Ok inputs)) called
        exact ⟨fun requested _ => prior requested (by have := requested.isLt; omega), bound, scaledCall⟩

structure InputsMeaning (words : DetailPressureWords) (inputs : kernel.Inputs) : Prop where
  context : Context.ContextMeaning words
  bound : inputs.fractional_bits.val < 256
  values : ∀ index : Fin 7,
    (natDenote (entry inputs.values (chartSlot index)) : ℝ) =
      WordMeaning.scale inputs.fractional_bits * wordValue (chartWord words index).val
  scale : (natDenote (entry inputs.values 7) : ℝ) = WordMeaning.scale inputs.fractional_bits
  positive_chart : ∀ index : Fin 6,
    0 < wordValue (chartWord words ⟨index.val, by have := index.isLt; omega⟩).val

theorem successful (words : DetailPressureWords) (inputs : kernel.Inputs)
    (actual : kernel.admit_words words = ok (.Ok inputs)) : InputsMeaning words inputs := by
  unfold kernel.admit_words at actual
  obtain ⟨valid, contextCall, actual⟩ := bind_success _ _ _ actual
  cases valid with
  | false => simp only [Bool.false_eq_true, reduceIte] at actual; cases actual
  | true =>
    simp only [reduceIte] at actual
    have context := Context.successful words contextCall
    obtain ⟨positive, bound, scaledCall⟩ := scan_successful words inputs actual
    obtain ⟨_, stored, scaleValue⟩ := scaled_inputs_successful words inputs.fractional_bits inputs.values scaledCall
    refine ⟨context, bound, ?_, ?_, fun index => positive index index.isLt⟩
    · intro index
      obtain ⟨integer, called, retained⟩ := stored index index.isLt
      rw [retained, WordMeaning.small_magnitude _ _ bound integer called]
      have nonnegative : 0 ≤ wordValue (chartWord words index).val := by
        by_cases first : index.val < 6
        · exact le_of_lt (positive ⟨index.val, first⟩ first)
        · have last : index.val = 6 := by have := index.isLt; omega
          simpa only [chartWord, last] using context.depth_nonnegative
      rw [abs_of_nonneg nonnegative]
    · change (natDenote (entry inputs.values 7) : ℝ) = (2 : ℝ)^inputs.fractional_bits.val
      exact_mod_cast scaleValue

end
end Navier.FreeSurfaceResponseDetailBoundSource.Admission
