import Navier.FreeSurfaceResponseResidualSource.AdmissionPrefix
import Navier.FreeSurfaceResponseResidualSource.OwnerInputs

/-! A successful actual Setup call discharges the fractional-bit premise of
word scaling. Complete initialized admission supplies positivity and extrema;
neither a caller-provided fit bound nor rounded proposal data supplies them. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic

namespace Navier.FreeSurfaceResponseResidualSource.SetupInputs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt

private theorem bind_success {α β : Type} {input : Result α} {next : α → Result β}
    {returned : β} (called : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

/-- The source's width guards, actual input call and installed input value
remain linked. Denominator assembly is retained as an actual successful call. -/
theorem setup_successful (receipt : Receipt) (state next : State)
    (history : AdmissionPrefix.History receipt 352 state)
    (called : step receipt state = ok (.Ok (), next)) :
    ∃ bits output denominator,
      bits.val < 256 ∧ (bits.val : ℤ) = -state.minimum_exponent.val ∧
      state.maximum_top.val + bits.val ≤ 256 ∧
      inputs receipt bits = ok (.Ok output) ∧
      assembly.denominator output = ok (.Ok denominator) ∧
      next.workspace.inputs = output ∧ next.workspace.denominator = denominator ∧
      next.stage = .Clocks ∧
      output.fractional_bits = bits ∧ OwnerInputs.Stored receipt bits output.values 7 ∧
      denote (OwnerInputs.slot output.values 7) = 2^bits.val := by
  have invariant := AdmissionPrefix.history_prefix receipt 352 state history
  have stage : state.stage = .Setup := by simpa using invariant.stage
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (by decide : (2#usize : Usize).val ≠ 0))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (by decide : (2#usize : Usize).val ≠ 0))
  have not_minimum : state.minimum_exponent ≠ IScalar.min .I32 := by
    have lower := invariant.minimum_lower
    scalar_tac
  obtain ⟨negative, negative_call, negative_value⟩ := spec_imp_exists
    (HNeg.hNeg.step state.minimum_exponent not_minimum)
  let bits := IScalar.hcast .U32 negative
  have bits_value : (bits.val : ℤ) = -state.minimum_exponent.val := by
    have cast := IScalar.hcast_inBounds_spec .U32 negative (by
      have lower := invariant.minimum_lower
      have upper := invariant.minimum_upper
      scalar_tac)
    have cast_value : (bits.val : ℤ) = negative.val := by simpa only [lift, spec_ok] using cast
    exact cast_value.trans negative_value
  have bits_bounded : bits.val ≤ 1074 := by have lower := invariant.minimum_lower; omega
  have converted : (UScalar.hcast .I32 bits).val = bits.val := by
    have cast := UScalar.hcast_inBounds_spec .I32 bits (by scalar_tac)
    simpa only [lift, spec_ok] using cast
  obtain ⟨width, width_call, width_value⟩ := spec_imp_exists
    (I32.add_spec (x := state.maximum_top) (y := UScalar.hcast .I32 bits)
      (by have lower := invariant.maximum_lower; scalar_tac)
      (by have upper := invariant.maximum_upper; scalar_tac))
  have width_sum : width.val = state.maximum_top.val + bits.val := by
    simpa only [converted] using width_value
  let integer_bits := IScalar.hcast .U32 width
  have integer_value : (integer_bits.val : ℤ) = state.maximum_top.val + bits.val := by
    have cast := IScalar.hcast_inBounds_spec .U32 width (by
      have lower := invariant.maximum_lower
      have upper := invariant.maximum_upper
      scalar_tac)
    have cast_value : (integer_bits.val : ℤ) = width.val := by
      simpa only [lift, spec_ok] using cast
    exact cast_value.trans width_sum
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  split at called <;> try cases called
  split at called <;> try cases called
  split at called <;> try cases called
  split at called <;> try cases called
  rw [negative_call, bind_tc_ok] at called
  simp only [lift, bind_tc_ok] at called
  change (do
    let width ← state.maximum_top + UScalar.hcast .I32 bits
    let integer_bits ← lift (IScalar.hcast .U32 width)
    if bits ≥ RESIDUAL_INPUT_BITS then _ else _) = ok (core.result.Result.Ok (), next) at called
  rw [width_call, bind_tc_ok] at called
  simp only [lift, bind_tc_ok] at called
  by_cases refused : bits ≥ RESIDUAL_INPUT_BITS
  · rw [if_pos refused] at called
    cases called
  · rw [if_neg refused] at called
    have bound : bits.val < 256 := by
      have original : RESIDUAL_INPUT_BITS.val = 256 := by simp [RESIDUAL_INPUT_BITS]
      scalar_tac
    by_cases integer_refused : integer_bits > RESIDUAL_INPUT_BITS
    · rw [if_pos integer_refused] at called
      cases called
    rw [if_neg integer_refused] at called
    have integer_bound : state.maximum_top.val + bits.val ≤ 256 := by
      have original : RESIDUAL_INPUT_BITS.val = 256 := by simp [RESIDUAL_INPUT_BITS]
      scalar_tac
    obtain ⟨returned, input_call, continued⟩ := bind_success called
    cases returned with
    | Err error =>
      simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
      cases continued
    | Ok output =>
      simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
      obtain ⟨denominator_result, denominator_call, continued⟩ := bind_success continued
      cases denominator_result with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
        cases continued
      | Ok denominator =>
        simp only [bind_tc_ok] at continued
        obtain ⟨batches, counted, final⟩ := bind_success continued
        have same : next = { state with
            workspace := {state.workspace with inputs := output, denominator := denominator}
            stage := .Clocks
            completed_batches := batches } := by
          simpa only [Result.ok.injEq, Prod.mk.injEq, true_and] using final.symm
        subst next
        have input_meaning := OwnerInputs.inputs_successful receipt bits bound output input_call
        exact ⟨bits, output, denominator, bound, bits_value, integer_bound, input_call, denominator_call,
          rfl, rfl, rfl, input_meaning⟩

/-- Every physical original word has the admitted common exponent window.
Clock words are intentionally outside this statement. -/
theorem physical_word_window (receipt : Receipt) (state next : State)
    (history : AdmissionPrefix.History receipt 352 state)
    (called : step receipt state = ok (.Ok (), next)) :
    ∃ bits, bits.val < 256 ∧ next.workspace.inputs.fractional_bits = bits ∧
      ∀ index : Fin 349, ∃ part,
        parts (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩) = ok (some part) ∧
        WordAdmission.Decoded
          (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩) part ∧
        (part.mantissa.val ≠ 0 →
          0 ≤ part.exponent.val + bits.val ∧
          part.exponent.val + bits.val + AdmissionTraversal.bitWidth part.mantissa ≤ 256) := by
  obtain ⟨bits, output, denominator, bound, bits_value, integer_bound, _, _, installed, _, _,
      fractional, _, _⟩ := setup_successful receipt state next history called
  refine ⟨bits, bound, by rw [installed]; exact fractional, ?_⟩
  intro index
  obtain ⟨_, _, words⟩ := AdmissionPrefix.complete_words receipt state history
  obtain ⟨part, decoded_call, decoded, _, extrema⟩ :=
    words ⟨index.val, by have := index.isLt; omega⟩
  refine ⟨part, decoded_call, decoded, ?_⟩
  intro nonzero
  obtain ⟨lower, upper⟩ := extrema (by change index.val < 349; exact index.isLt) nonzero
  constructor <;> omega

/-- The seven unsigned assembly inputs denote the original positive physical
parameters and duration, at exactly the scale installed by this Setup call. -/
theorem original_input_values (receipt : Receipt) (state next : State)
    (history : AdmissionPrefix.History receipt 352 state)
    (called : step receipt state = ok (.Ok (), next)) :
    ∃ bits, bits.val < 256 ∧ next.workspace.inputs.fractional_bits = bits ∧
      denote (OwnerInputs.slot next.workspace.inputs.values 7) = 2^bits.val ∧
      ∀ index : Fin 7,
        (denote (OwnerInputs.slot next.workspace.inputs.values
          ⟨index.val, by have := index.isLt; omega⟩) : ℚ) / (2 : ℚ)^bits.val =
          Navier.FreeSurfaceResponse.ResidualWords.rationalWord
            (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩).val := by
  obtain ⟨bits, output, denominator, bound, _, _, _, _, installed, _, _, fractional, stored, scale⟩ :=
    setup_successful receipt state next history called
  refine ⟨bits, bound, by rw [installed]; exact fractional, by rw [installed]; exact scale, ?_⟩
  intro index
  rw [installed]
  obtain ⟨integer, retained, _, exact_value, _⟩ := OwnerInputs.stored_word receipt bits bound output.values stored index
  obtain ⟨_, _, words⟩ := AdmissionPrefix.complete_words receipt state history
  obtain ⟨_, _, _, positive, _⟩ := words ⟨index.val, by have := index.isLt; omega⟩
  have physical_positive := (positive (by change index.val < 7; exact index.isLt)).2
  have denominator_positive : 0 < (2 : ℚ)^bits.val := pow_pos (by norm_num) _
  rw [← exact_value] at physical_positive
  have signed_positive : 0 < SignedArithmetic.denote integer := by
    exact_mod_cast (div_pos_iff_of_pos_right denominator_positive).mp physical_positive
  have unsigned : SignedArithmetic.denote integer = (denote integer.magnitude : ℤ) := by
    change (if integer.negative then -(denote integer.magnitude : ℤ)
      else (denote integer.magnitude : ℤ)) = (denote integer.magnitude : ℤ)
    change 0 < (if integer.negative then -(denote integer.magnitude : ℤ)
      else (denote integer.magnitude : ℤ)) at signed_positive
    by_cases sign : integer.negative = true
    · rw [if_pos sign] at signed_positive
      have nonnegative : 0 ≤ (denote integer.magnitude : ℤ) := by positivity
      omega
    · exact if_neg sign
  have rational_unsigned : (SignedArithmetic.denote integer : ℚ) = (denote integer.magnitude : ℚ) := by
    exact_mod_cast unsigned
  rw [retained]
  simpa only [rational_unsigned] using exact_value

end
end Navier.FreeSurfaceResponseResidualSource.SetupInputs
