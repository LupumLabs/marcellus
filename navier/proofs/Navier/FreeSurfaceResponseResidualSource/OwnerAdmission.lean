import Navier.FreeSurfaceResponseResidualSource.OriginalWords
import Navier.FreeSurfaceResponseResidualSource.WordAdmission
import Navier.FreeSurfaceResponseResidualSource.FunsParts.Step

/-! Admission consumes the actual immutable owner's words. The finite clocks
are decoded but do not enter the common physical scale. The source branches,
rather than caller-provided physical or capacity bounds, establish positivity
and the successful input-width guard. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerAdmission

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual

abbrev Receipt := free_surface.response.Receipt

private theorem decoded_positive (word : U64) (part : Parts)
    (decoded : WordAdmission.Decoded word part) (sign : part.negative = false)
    (nonzero : part.mantissa.val ≠ 0) :
    Navier.FreeSurfaceResponse.PositiveWord word.val ∧
      0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val := by
  have unsigned : word.val / 2^63 = 0 := by
    have negative := decoded.negative
    rw [sign] at negative
    exact not_not.mp (of_decide_eq_false negative.symm)
  have below : word.val < 2^63 := by omega
  have magnitude_positive : 0 < Navier.SourceProofs.Word.magnitude word := by
    rw [← decoded.magnitude]
    exact Nat.mul_pos (Nat.pos_of_ne_zero nonzero) (Nat.two_pow_pos _)
  have word_nonzero : word.val ≠ 0 := by
    intro zero
    have bits_zero : word = 0#u64 := UScalar.eq_imp _ _ zero
    rw [bits_zero] at magnitude_positive
    norm_num [Navier.SourceProofs.Word.magnitude, Navier.SourceProofs.Word.exponent,
      Navier.SourceProofs.Word.fraction] at magnitude_positive
  have admitted : Navier.FreeSurfaceResponse.PositiveWord word.val :=
    ⟨below, word_nonzero, by
      have finite := decoded.finite
      change word.val / 2^52 % 2048 < 2047 at finite
      omega⟩
  exact ⟨admitted, Navier.FreeSurfaceResponse.ResidualWords.rationalWord_positive _ admitted⟩

/-- This is exactly the common tail of the two emitted positivity branches. -/
def admissionUpdate (state : State) (part : Parts) :
    Result ((core.result.Result Unit ResidualTerminal) × State) := do
  let (minimum, maximum) ←
    if state.index < PHYSICAL_WORDS then
      if part.mantissa != 0#u64 then do
        let minimum ← core.cmp.Ord.min.trait_default core.cmp.OrdI32
          state.minimum_exponent part.exponent
        let length ← bit_length part.mantissa
        let top ← part.exponent + length
        let maximum ← if state.maximum_top < top then ok top else ok state.maximum_top
        ok (minimum, maximum)
      else ok (state.minimum_exponent, state.maximum_top)
    else ok (state.minimum_exponent, state.maximum_top)
  let next ← state.index + 1#usize
  let (stage, index) ←
    if next = ADMISSION_WORDS then ok (ResidualStage.Setup, 0#usize)
    else ok (ResidualStage.Admission, next)
  let batches ← state.completed_batches + 1#u64
  ok (.Ok (), { state with
    stage := stage
    index := index
    minimum_exponent := minimum
    maximum_top := maximum
    completed_batches := batches })

def admissionPart (state : State) (part : Parts) :
    Result ((core.result.Result Unit ResidualTerminal) × State) :=
  if state.index < 7#usize then
    if part.negative then ok (.Err (.Nonpositive state.index), state)
    else if part.mantissa = 0#u64 then ok (.Err (.Nonpositive state.index), state)
    else admissionUpdate state part
  else admissionUpdate state part

def admission (receipt : Receipt) (state : State) :
    Result ((core.result.Result Unit ResidualTerminal) × State) := do
  let selected ← owner_word receipt state.index
  match selected with
  | none => ok (.Err (.ArithmeticInvariant .Admission), state)
  | some word =>
    let decoded ← parts word
    match decoded with
    | none => ok (.Err (.Nonfinite state.index), state)
    | some part => admissionPart state part

theorem step_admission (receipt : Receipt) (state : State)
    (stage : state.stage = .Admission) : step receipt state = admission receipt state := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (by decide : (2#usize : Usize).val ≠ 0))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (by decide : (2#usize : Usize).val ≠ 0))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage]
  rfl

theorem admission_part_successful (state : State) (part : Parts) (next : State)
    (called : admissionPart state part = ok (.Ok (), next)) :
    (state.index.val < 7 → part.negative = false ∧ part.mantissa.val ≠ 0) ∧
      admissionUpdate state part = ok (.Ok (), next) := by
  by_cases positive : state.index < 7#usize
  · simp only [admissionPart, if_pos positive] at called
    cases sign : part.negative with
    | true => simp only [sign, ↓reduceIte] at called; cases called
    | false =>
      simp only [sign, Bool.false_eq_true, ↓reduceIte] at called
      by_cases zero : part.mantissa = 0#u64
      · simp only [if_pos zero] at called; cases called
      · rw [if_neg zero] at called
        exact ⟨fun _ => ⟨rfl, by scalar_tac⟩, called⟩
  · simp only [admissionPart, if_neg positive] at called
    exact ⟨fun bounded => False.elim (positive (by scalar_tac)), called⟩

/-- Success identifies the same owner word and retains the source's actual
decoded part. No finiteness, positivity or fitting premise is supplied. -/
theorem admission_successful (receipt : Receipt) (state next : State)
    (stage : state.stage = .Admission) (inside : state.index.val < 352)
    (called : step receipt state = ok (.Ok (), next)) :
    ∃ part, parts (OriginalWords.originalWord receipt ⟨state.index.val, inside⟩) = ok (some part) ∧
      WordAdmission.Decoded (OriginalWords.originalWord receipt ⟨state.index.val, inside⟩) part ∧
      (state.index.val < 7 →
        Navier.FreeSurfaceResponse.PositiveWord
          (OriginalWords.originalWord receipt ⟨state.index.val, inside⟩).val ∧
        0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord
          (OriginalWords.originalWord receipt ⟨state.index.val, inside⟩).val) ∧
      admissionUpdate state part = ok (.Ok (), next) := by
  rw [step_admission receipt state stage, admission,
    OriginalWords.owner_successful receipt state.index inside, bind_tc_ok] at called
  obtain ⟨decoded, decode_call, meaning⟩ := spec_imp_exists
    (WordAdmission.parts_spec (OriginalWords.originalWord receipt ⟨state.index.val, inside⟩))
  dsimp only at called
  rw [decode_call, bind_tc_ok] at called
  cases decoded with
  | none => cases called
  | some part =>
    have exact_part : WordAdmission.Decoded
        (OriginalWords.originalWord receipt ⟨state.index.val, inside⟩) part := meaning.2
    obtain ⟨positive, update⟩ := admission_part_successful state part next called
    refine ⟨part, decode_call, exact_part, ?_, update⟩
    intro first
    exact decoded_positive _ _ exact_part (positive first).1 (positive first).2

end
end Navier.FreeSurfaceResponseResidualSource.OwnerAdmission
