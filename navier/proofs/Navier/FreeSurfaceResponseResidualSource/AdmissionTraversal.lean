import Navier.FreeSurfaceResponseResidualSource.OwnerAdmission

/-! Successful admission prefixes retain every original word. Clocks require
finite decoding but are excluded from the physical dyadic extrema. Cursor and
counter bounds come from the initialized finite traversal, not a fitting claim. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.AdmissionTraversal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt

def bitWidth (word : U64) : Nat := if word.val = 0 then 0 else word.val.log2 + 1

def Frame (state next : State) : Prop :=
  next = { state with
    stage := next.stage
    index := next.index
    minimum_exponent := next.minimum_exponent
    maximum_top := next.maximum_top
    completed_batches := next.completed_batches }

structure Updated (state : State) (part : Parts) (next : State) : Prop where
  minimum : next.minimum_exponent.val =
    if state.index.val < 349 ∧ part.mantissa.val ≠ 0 then
      min state.minimum_exponent.val part.exponent.val else state.minimum_exponent.val
  maximum : next.maximum_top.val =
    if state.index.val < 349 ∧ part.mantissa.val ≠ 0 then
      max state.maximum_top.val (part.exponent.val + bitWidth part.mantissa)
    else state.maximum_top.val
  index : next.index.val = if state.index.val + 1 = 352 then 0 else state.index.val + 1
  stage : next.stage = if state.index.val + 1 = 352 then .Setup else .Admission
  batches : next.completed_batches.val = state.completed_batches.val + 1
  frame : Frame state next

private def tail (state : State) (minimum maximum : I32) :
    Result ((core.result.Result Unit ResidualTerminal) × State) := do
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

private theorem tail_spec (state : State) (minimum maximum : I32)
    (inside : state.index.val < 352) (counter : state.completed_batches.val ≤ 352) :
    tail state minimum maximum ⦃ returned =>
      returned.1 = .Ok () ∧ returned.2.minimum_exponent = minimum ∧
      returned.2.maximum_top = maximum ∧
      returned.2.index.val = (if state.index.val + 1 = 352 then 0 else state.index.val + 1) ∧
      returned.2.stage = (if state.index.val + 1 = 352 then .Setup else .Admission) ∧
      returned.2.completed_batches.val = state.completed_batches.val + 1 ∧ Frame state returned.2 ⦄ := by
  obtain ⟨index, advanced, index_value⟩ := spec_imp_exists
    (Usize.add_spec (x := state.index) (y := 1#usize) (by scalar_tac))
  obtain ⟨batches, counted, batches_value⟩ := spec_imp_exists
    (U64.add_spec (x := state.completed_batches) (y := 1#u64) (by scalar_tac))
  have index_eq : index.val = state.index.val + 1 := by scalar_tac
  have batches_eq : batches.val = state.completed_batches.val + 1 := by scalar_tac
  unfold tail
  rw [advanced, bind_tc_ok]
  by_cases last : index = ADMISSION_WORDS
  · have value : state.index.val + 1 = 352 := by
      rw [last] at index_eq
      simpa [ADMISSION_WORDS] using index_eq.symm
    simp only [if_pos last, bind_tc_ok, counted, if_pos value, Frame]
    exact ⟨rfl, rfl, rfl, rfl, rfl, batches_eq, rfl⟩
  · have value : state.index.val + 1 ≠ 352 := by
      intro equal
      apply last
      apply UScalar.eq_imp
      simpa [ADMISSION_WORDS] using index_eq.trans equal
    simp only [if_neg last, bind_tc_ok, counted, if_neg value, Frame]
    exact ⟨rfl, rfl, rfl, index_eq, rfl, batches_eq, rfl⟩

private theorem minimum_call (left right : I32) :
    core.cmp.Ord.min.trait_default core.cmp.OrdI32 left right =
      ok (if left < right then left else right) := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default,
    core.cmp.Ord.min_body, core.cmp.impls.PartialOrdI32.lt, liftFun2, bind_tc_ok]
  by_cases ordered : left.val < right.val
  · have scalar : left < right := by scalar_tac
    simp only [ordered, decide_true, ↓reduceIte, if_pos scalar]
  · have scalar : ¬left < right := by scalar_tac
    simp only [ordered, decide_false, Bool.false_eq_true, ↓reduceIte, if_neg scalar]

/-- The actual update is total under finite cursor/counter bounds. A decoded
word supplies the exponent bounds needed by the source's checked addition. -/
theorem update_spec (state : State) (word : U64) (part : Parts)
    (decoded : WordAdmission.Decoded word part) (inside : state.index.val < 352)
    (counter : state.completed_batches.val ≤ 352) :
    OwnerAdmission.admissionUpdate state part ⦃ returned =>
      returned.1 = .Ok () ∧ Updated state part returned.2 ⦄ := by
  by_cases physical : state.index.val < 349
  · have guard : state.index < PHYSICAL_WORDS := by
      simp only [PHYSICAL_WORDS]
      scalar_tac
    by_cases nonzero : part.mantissa.val ≠ 0
    · have active : (part.mantissa != 0#u64) = true := by scalar_tac
      obtain ⟨length, length_call, length_value, length_lower, length_upper⟩ := spec_imp_exists
        (WordAdmission.bit_length_spec part.mantissa)
      have length_eq : length.val = bitWidth part.mantissa := length_value
      obtain ⟨top, top_call, top_value⟩ := spec_imp_exists
        (I32.add_spec (x := part.exponent) (y := length)
          (by have lower := decoded.lower; scalar_tac)
          (by have upper := decoded.upper; scalar_tac))
      have top_eq : top.val = part.exponent.val + bitWidth part.mantissa := by
        simpa only [length_eq] using top_value
      unfold OwnerAdmission.admissionUpdate
      rw [if_pos guard, if_pos active, minimum_call, bind_tc_ok, length_call,
        bind_tc_ok, top_call, bind_tc_ok]
      by_cases more : state.maximum_top < top
      all_goals by_cases lesser : state.minimum_exponent < part.exponent
      all_goals simp only [more, lesser, ↓reduceIte, bind_tc_ok]
      all_goals change tail state _ _ ⦃ _ ⦄
      all_goals obtain ⟨returned, called, status, minimum, maximum, index, stage, batches, frame⟩ :=
        spec_imp_exists (tail_spec state _ _ inside counter)
      all_goals rw [called, spec_ok]
      all_goals refine ⟨status, ⟨?_, ?_, index, stage, batches, frame⟩⟩
      all_goals simp only [minimum, maximum, if_pos (And.intro physical nonzero)]
      all_goals first
        | exact (min_eq_left (by scalar_tac)).symm
        | exact (min_eq_right (by scalar_tac)).symm
        | rw [top_eq]; exact (max_eq_right (by scalar_tac)).symm
        | exact (max_eq_left (by rw [← top_eq]; scalar_tac)).symm
    · have zero : part.mantissa = 0#u64 := by scalar_tac
      have inactive : (part.mantissa != 0#u64) = false := by simp [zero]
      have omitted : ¬(state.index.val < 349 ∧ part.mantissa.val ≠ 0) := by tauto
      unfold OwnerAdmission.admissionUpdate
      simp only [if_pos guard, inactive, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      change tail state _ _ ⦃ _ ⦄
      obtain ⟨returned, called, status, minimum, maximum, index, stage, batches, frame⟩ :=
        spec_imp_exists (tail_spec state _ _ inside counter)
      rw [called, spec_ok]
      exact ⟨status, ⟨by simp only [minimum, if_neg omitted],
        by simp only [maximum, if_neg omitted], index, stage, batches, frame⟩⟩
  · have guard : ¬state.index < PHYSICAL_WORDS := by
      simp only [PHYSICAL_WORDS]
      scalar_tac
    have omitted : ¬(state.index.val < 349 ∧ part.mantissa.val ≠ 0) := by tauto
    unfold OwnerAdmission.admissionUpdate
    rw [if_neg guard, bind_tc_ok]
    change tail state _ _ ⦃ _ ⦄
    obtain ⟨returned, called, status, minimum, maximum, index, stage, batches, frame⟩ :=
      spec_imp_exists (tail_spec state _ _ inside counter)
    rw [called, spec_ok]
    exact ⟨status, ⟨by simp only [minimum, if_neg omitted],
      by simp only [maximum, if_neg omitted], index, stage, batches, frame⟩⟩

theorem update_successful (state : State) (word : U64) (part : Parts) (next : State)
    (decoded : WordAdmission.Decoded word part) (inside : state.index.val < 352)
    (counter : state.completed_batches.val ≤ 352)
    (called : OwnerAdmission.admissionUpdate state part = ok (.Ok (), next)) :
    Updated state part next := by
  have correct := update_spec state word part decoded inside counter
  simpa only [called, spec_ok, true_and] using correct

end
end Navier.FreeSurfaceResponseResidualSource.AdmissionTraversal
