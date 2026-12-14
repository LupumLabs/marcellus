import Navier.FreeSurfaceResponseResidualSource.AdmissionTraversal

/-! The initialized, actual admission history supplies the complete owner-word
and dyadic-extrema invariant. Interrupted histories retain their proved invariant;
no skipped word, caller inventory, or assumed physical bound completes it. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.AdmissionPrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual AdmissionTraversal
abbrev Receipt := free_surface.response.Receipt

def AcceptedWord (receipt : Receipt) (index : Fin 352) (minimum maximum : ℤ) : Prop :=
  ∃ part, parts (OriginalWords.originalWord receipt index) = ok (some part) ∧
    WordAdmission.Decoded (OriginalWords.originalWord receipt index) part ∧
    (index.val < 7 → Navier.FreeSurfaceResponse.PositiveWord
      (OriginalWords.originalWord receipt index).val ∧
      0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord
        (OriginalWords.originalWord receipt index).val) ∧
    (index.val < 349 → part.mantissa.val ≠ 0 →
      minimum ≤ part.exponent.val ∧ part.exponent.val + bitWidth part.mantissa ≤ maximum)

structure Prefix (receipt : Receipt) (count : Nat) (state : State) : Prop where
  count_bound : count ≤ 352
  stage : state.stage = if count = 352 then .Setup else .Admission
  index : state.index.val = if count = 352 then 0 else count
  batches : state.completed_batches.val = count
  minimum_lower : -1074 ≤ state.minimum_exponent.val
  minimum_upper : state.minimum_exponent.val ≤ 0
  maximum_lower : 0 ≤ state.maximum_top.val
  maximum_upper : state.maximum_top.val ≤ 1087
  words : ∀ index : Fin 352, index.val < count →
    AcceptedWord receipt index state.minimum_exponent.val state.maximum_top.val

theorem bitWidth_bound (word : U64) : bitWidth word ≤ 64 := by
  by_cases zero : word.val = 0
  · simp only [bitWidth, if_pos zero]
    omega
  · have logarithm : word.val.log2 < 64 := (Nat.log2_lt zero).2 word.bv.isLt
    simp only [bitWidth, if_neg zero]
    omega

theorem initial_prefix (receipt : Receipt) : Prefix receipt 0 (Initialization.initial receipt).state := by
  refine ⟨by decide, rfl, rfl, rfl,
    by change (-1074 : ℤ) ≤ (0#i32 : I32).val; decide,
    by change (0#i32 : I32).val ≤ 0; decide,
    by change 0 ≤ (0#i32 : I32).val; decide,
    by change (0#i32 : I32).val ≤ 1087; decide, ?_⟩
  intro index before
  omega

theorem prefix_successor (receipt : Receipt) (count : Nat) (state next : State)
    (invariant : Prefix receipt count state) (more : count < 352)
    (called : step receipt state = ok (.Ok (), next)) : Prefix receipt (count+1) next := by
  have incomplete : count ≠ 352 := by omega
  have stage : state.stage = .Admission := by simpa only [if_neg incomplete] using invariant.stage
  have index_value : state.index.val = count := by simpa only [if_neg incomplete] using invariant.index
  have inside : state.index.val < 352 := by omega
  have counter : state.completed_batches.val ≤ 352 := by rw [invariant.batches]; exact invariant.count_bound
  obtain ⟨part, decoded_call, decoded, positive, updated_call⟩ :=
    OwnerAdmission.admission_successful receipt state next stage inside called
  have updated := update_successful state _ part next decoded inside counter updated_call
  have minimum_mono : next.minimum_exponent.val ≤ state.minimum_exponent.val := by
    rw [updated.minimum]
    split
    · exact min_le_left _ _
    · exact le_rfl
  have maximum_mono : state.maximum_top.val ≤ next.maximum_top.val := by
    rw [updated.maximum]
    split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨by omega, ?_, ?_, ?_, ?_, minimum_mono.trans invariant.minimum_upper,
    invariant.maximum_lower.trans maximum_mono, ?_, ?_⟩
  · simpa only [index_value] using updated.stage
  · simpa only [index_value] using updated.index
  · rw [updated.batches, invariant.batches]
  · rw [updated.minimum]
    split
    · exact le_min invariant.minimum_lower decoded.lower
    · exact invariant.minimum_lower
  · rw [updated.maximum]
    split
    · apply max_le invariant.maximum_upper
      have upper := decoded.upper
      have width := bitWidth_bound part.mantissa
      omega
    · exact invariant.maximum_upper
  · intro index before
    by_cases old : index.val < count
    · obtain ⟨previous, previous_call, previous_decoded, previous_positive, previous_extrema⟩ :=
        invariant.words index old
      refine ⟨previous, previous_call, previous_decoded, previous_positive, ?_⟩
      intro physical nonzero
      obtain ⟨lower, upper⟩ := previous_extrema physical nonzero
      exact ⟨minimum_mono.trans lower, upper.trans maximum_mono⟩
    · have current : index = ⟨state.index.val, inside⟩ := Fin.ext (by
        change index.val = state.index.val
        omega)
      subst index
      refine ⟨part, decoded_call, decoded, positive, ?_⟩
      intro physical nonzero
      rw [updated.minimum, updated.maximum,
        if_pos (And.intro physical nonzero), if_pos (And.intro physical nonzero)]
      exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Every extension is one actual successful source call from the original
initialized owner. The count is the exact number of admitted owner words. -/
inductive History (receipt : Receipt) : Nat → State → Prop where
  | initial : History receipt 0 (Initialization.initial receipt).state
  | advance {count : Nat} {state next : State} (previous : History receipt count state)
      (more : count < 352) (called : step receipt state = ok (.Ok (), next)) :
      History receipt (count+1) next

theorem history_prefix (receipt : Receipt) (count : Nat) (state : State)
    (history : History receipt count state) : Prefix receipt count state := by
  induction history with
  | initial => exact initial_prefix receipt
  | advance previous more called inherited => exact prefix_successor receipt _ _ _ inherited more called

theorem complete_words (receipt : Receipt) (state : State) (history : History receipt 352 state) :
    state.stage = .Setup ∧ state.index.val = 0 ∧
      ∀ index : Fin 352, AcceptedWord receipt index state.minimum_exponent.val state.maximum_top.val := by
  have invariant := history_prefix receipt 352 state history
  exact ⟨by simpa using invariant.stage, by simpa using invariant.index,
    fun index => invariant.words index index.isLt⟩

theorem complete_parameters (receipt : Receipt) (state : State)
    (history : History receipt 352 state) (index : Fin 6) :
    Navier.FreeSurfaceResponse.PositiveWord
      (OwnerWords.arrayAt receipt.operator.«parameters».bits index).val := by
  obtain ⟨_, _, words⟩ := complete_words receipt state history
  obtain ⟨part, _, _, positive, _⟩ := words ⟨index.val, by have := index.isLt; omega⟩
  have accepted := (positive (by change index.val < 7; have := index.isLt; omega)).1
  simpa only [OriginalWords.parameter_word] using accepted

theorem complete_duration (receipt : Receipt) (state : State)
    (history : History receipt 352 state) :
    Navier.FreeSurfaceResponse.PositiveWord receipt.duration.bits.val ∧
      0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord receipt.duration.bits.val := by
  obtain ⟨_, _, words⟩ := complete_words receipt state history
  obtain ⟨part, _, _, positive, _⟩ := words ⟨6, by decide⟩
  simpa only [OriginalWords.duration_word] using positive (by decide)

theorem clocks_preserve_extrema (state next : State) (part : Parts)
    (updated : Updated state part next) (clock : 349 ≤ state.index.val) :
    next.minimum_exponent = state.minimum_exponent ∧ next.maximum_top = state.maximum_top := by
  have nonphysical : ¬(state.index.val < 349 ∧ part.mantissa.val ≠ 0) := by omega
  exact ⟨IScalar.eq_imp _ _ (by simpa only [if_neg nonphysical] using updated.minimum),
    IScalar.eq_imp _ _ (by simpa only [if_neg nonphysical] using updated.maximum)⟩

end
end Navier.FreeSurfaceResponseResidualSource.AdmissionPrefix
