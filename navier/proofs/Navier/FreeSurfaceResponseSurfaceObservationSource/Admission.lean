import Navier.FreeSurfaceResponseSurfaceObservationSource.WordMeaning
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurfaceResponseResidualSource.OwnerInputs
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Actual successful word admission retains the original positive fundamental
word, checked common coefficient chart, and both full row-context checks.
No fitting premise or caller-supplied coefficient certificate replaces it. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Admission

open free_surface.response.catalogue_observation
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseResidualSource
open Navier.FreeSurfaceResponse (wordValue)
open SharedArithmetic
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def k0Word (words : CatalogueObservationWords) : U64 :=
  entry (entry (entry words.rows ⟨0, by decide⟩) ⟨0, by decide⟩).«parameters» ⟨5, by decide⟩

theorem selected_zero (words : CatalogueObservationWords) :
    kernel.selected_word words 0#usize = ok (k0Word words) := by
  simp [kernel.selected_word, k0Word, entry_call]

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

set_option backward.isDefEq.respectTransparency false in
theorem scaled_inputs_successful (words : CatalogueObservationWords) (bits : U32)
    (inputs : kernel.Inputs) (actual : kernel.scaled_inputs words bits = ok (.Ok inputs)) :
    bits.val < 256 ∧ inputs.fractional_bits = bits ∧
      (∃ value, free_surface.response.residual.scaled_small (k0Word words) bits = ok (.Ok value) ∧
        inputs.k0 = value.magnitude) ∧ natDenote inputs.scale = 2^bits.val := by
  unfold kernel.scaled_inputs at actual
  by_cases excessive : bits >= CATALOGUE_OBSERVATION_INPUT_BITS
  · rw [if_pos excessive] at actual
    cases actual
  · have bound : bits.val < 256 := by unfold CATALOGUE_OBSERVATION_INPUT_BITS at excessive; scalar_tac
    rw [if_neg excessive, selected_zero, bind_tc_ok] at actual
    obtain ⟨returned, valueCall, actual⟩ := bind_success _ _ _ actual
    cases returned with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
      obtain ⟨offset, remainder, actual⟩ := bind_success _ _ _ actual
      simp only [lift, bind_tc_ok] at actual
      obtain ⟨index, divided, actual⟩ := bind_success _ _ _ actual
      obtain ⟨word, shifted, actual⟩ := bind_success _ _ _ actual
      obtain ⟨updated, updatedCall, actual⟩ := bind_success _ _ _ actual
      obtain ⟨scale, installed, actual⟩ := bind_success _ _ _ actual
      cases actual
      have chartCall : chartScale bits = ok scale := by
        simp only [chartScale, remainder, bind_tc_ok, lift, divided, shifted, updatedCall, installed]
      have chartMeaning := chartScale_spec bits bound
      have scaleValue : natDenote scale = 2^bits.val := by
        simpa only [chartCall, spec_ok] using chartMeaning
      exact ⟨bound, rfl, ⟨value, valueCall, rfl⟩, scaleValue⟩

private theorem decoded_positive (word : U64) (part : free_surface.response.residual.Parts)
    (decoded : WordAdmission.Decoded word part) (sign : part.negative = false)
    (nonzero : part.mantissa.val ≠ 0) : 0 < wordValue word.val := by
  have mantissaPositive : 0 < (part.mantissa.val : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero nonzero
  have positive : 0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val := by
    rw [← decoded.exact, WordAdmission.partsValue, sign]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mul_pos mantissaPositive (zpow_pos (by norm_num) _)
  have realPositive : 0 < (Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val : ℝ) := by
    exact_mod_cast positive
  simpa only [Navier.FreeSurfaceResponse.ResidualWords.rationalWord_cast] using realPositive

private theorem tail_successful (first : Result (I32 × I32)) (index : Usize)
    (inside : index.val < 19)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs CatalogueObservationRefusal))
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

def ActiveMeaning (words : CatalogueObservationWords) (index : Usize)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs CatalogueObservationRefusal)) : Prop :=
  match flow with
  | .cont next => next.2.2.val = index.val+1 ∧ (index.val = 0 → 0 < wordValue (k0Word words).val)
  | .done (.Err _) => True
  | .done (.Ok _) => False

theorem active_successful (words : CatalogueObservationWords) (minimum maximum : I32) (index : Usize)
    (inside : index.val < 19)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs CatalogueObservationRefusal))
    (actual : kernel.admit_scalars_loop.body words minimum maximum index = ok flow) :
    ActiveMeaning words index flow := by
  have guard : index < kernel.INPUT_WORDS := by unfold kernel.INPUT_WORDS; scalar_tac
  rw [kernel.admit_scalars_loop.body, if_pos guard] at actual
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
    by_cases first : index = 0#usize
    · rw [if_pos first] at actual
      cases sign : part.negative with
      | true =>
        simp only [sign, ↓reduceIte] at actual
        cases actual
        trivial
      | false =>
        simp only [sign, Bool.false_eq_true, ↓reduceIte] at actual
        by_cases zero : part.mantissa = 0#u64
        · rw [if_pos zero] at actual
          cases actual
          trivial
        · rw [if_neg zero] at actual
          obtain ⟨next, same, advance⟩ := tail_successful _ index inside flow actual
          rw [same]
          refine ⟨advance, fun _ => ?_⟩
          rw [first, selected_zero] at wordCall
          have sameWord : k0Word words = word := Result.ok.inj wordCall
          rw [sameWord]
          exact decoded_positive word part (parts_successful word part partsCall) sign (by scalar_tac)
    · rw [if_neg first] at actual
      obtain ⟨next, same, advance⟩ := tail_successful _ index inside flow actual
      rw [same]
      exact ⟨advance, fun impossible => False.elim (first (UScalar.eq_imp _ _ impossible))⟩

def TerminalMeaning (words : CatalogueObservationWords)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs CatalogueObservationRefusal)) : Prop :=
  match flow with
  | .cont _ => False
  | .done (.Err _) => True
  | .done (.Ok inputs) => ∃ bits : U32, bits.val < 256 ∧ kernel.scaled_inputs words bits = ok (.Ok inputs)

theorem terminal_successful (words : CatalogueObservationWords) (minimum maximum : I32) (index : Usize)
    (outside : 19 ≤ index.val)
    (flow : ControlFlow (I32 × I32 × Usize) (core.result.Result kernel.Inputs CatalogueObservationRefusal))
    (actual : kernel.admit_scalars_loop.body words minimum maximum index = ok flow) :
    TerminalMeaning words flow := by
  have guard : ¬index < kernel.INPUT_WORDS := by unfold kernel.INPUT_WORDS; scalar_tac
  rw [kernel.admit_scalars_loop.body, if_neg guard] at actual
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
          kernel.admit_scalars.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityCatalogueObservationRefusal.call_once,
          bind_tc_ok] at actual
        cases actual
        trivial
      | Ok inputs =>
        simp only [core.result.Result.map_err, bind_tc_ok] at actual
        cases actual
        refine ⟨_, ?_, scaledCall⟩
        unfold CATALOGUE_OBSERVATION_INPUT_BITS at fractionalGuard
        scalar_tac

theorem scan_successful (words : CatalogueObservationWords) (inputs : kernel.Inputs)
    (actual : kernel.admit_scalars_loop words 0#i32 0#i32 0#usize = ok (.Ok inputs)) :
    0 < wordValue (k0Word words).val ∧
      ∃ bits : U32, bits.val < 256 ∧ kernel.scaled_inputs words bits = ok (.Ok inputs) := by
  unfold kernel.admit_scalars_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (minimum, maximum, index) => kernel.admit_scalars_loop.body words minimum maximum index)
    (invariant := fun state : I32 × I32 × Usize => state.2.2.val ≤ 19 ∧
      (0 < state.2.2.val → 0 < wordValue (k0Word words).val))
    (measure := fun state : I32 × I32 × Usize => 19-state.2.2.val)
    (post := fun returned : core.result.Result kernel.Inputs CatalogueObservationRefusal =>
      match returned with
      | .Err _ => True
      | .Ok output => 0 < wordValue (k0Word words).val ∧
          ∃ bits : U32, bits.val < 256 ∧ kernel.scaled_inputs words bits = ok (.Ok output))
    (preserves := ?_) (finishes := ?_)
    (state := (0#i32, 0#i32, 0#usize)) (valid := ⟨by decide, by simp⟩)
    (output := .Ok inputs) (actual := actual)
  · rintro ⟨minimum, maximum, index⟩ next ⟨within, prior⟩ called
    dsimp only at *
    by_cases active : index.val < 19
    · obtain ⟨advance, positive⟩ := active_successful words minimum maximum index active (.cont next) called
      refine ⟨⟨by omega, fun _ => ?_⟩, by omega⟩
      by_cases first : index.val = 0
      · exact positive first
      · exact prior (by omega)
    · exact False.elim (terminal_successful words minimum maximum index (by omega) (.cont next) called)
  · rintro ⟨minimum, maximum, index⟩ returned ⟨within, prior⟩ called
    dsimp only at *
    cases returned with
    | Err error => trivial
    | Ok output =>
      by_cases active : index.val < 19
      · exact False.elim (active_successful words minimum maximum index active (.done (.Ok output)) called)
      · exact ⟨prior (by omega), terminal_successful words minimum maximum index
          (by omega) (.done (.Ok output)) called⟩

structure Meaning (words : CatalogueObservationWords) (inputs : kernel.Inputs) : Prop where
  contextBase : kernel.valid_base words = ok true
  contextRows : kernel.valid_rows words = ok true
  bound : inputs.fractional_bits.val < 256
  k0_positive : 0 < wordValue (k0Word words).val
  k0_exact : (natDenote inputs.k0 : ℝ) = WordMeaning.scale inputs.fractional_bits * wordValue (k0Word words).val
  scale_exact : natDenote inputs.scale = 2^inputs.fractional_bits.val

theorem successful (words : CatalogueObservationWords) (inputs : kernel.Inputs)
    (actual : kernel.admit_words words = ok (.Ok inputs)) : Meaning words inputs := by
  unfold kernel.admit_words at actual
  obtain ⟨base, baseCall, actual⟩ := bind_success _ _ _ actual
  cases base with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at actual; cases actual
  | true =>
    simp only [↓reduceIte] at actual
    obtain ⟨rows, rowsCall, actual⟩ := bind_success _ _ _ actual
    cases rows with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at actual; cases actual
    | true =>
      simp only [↓reduceIte, kernel.admit_scalars] at actual
      obtain ⟨positive, bits, bound, scaledCall⟩ := scan_successful words inputs actual
      obtain ⟨_, sameBits, ⟨value, valueCall, sameK0⟩, scaleValue⟩ := scaled_inputs_successful words bits inputs scaledCall
      subst bits
      refine ⟨baseCall, rowsCall, bound, positive, ?_, scaleValue⟩
      rw [sameK0, WordMeaning.small_magnitude _ _ bound value valueCall, abs_of_pos positive]

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.Admission
