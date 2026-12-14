import Navier.WetVolumeSource.WetDescriptor

/-! Meaning of the integer descriptors used in the wet-form moment loop. -/

namespace NavierWetVolumeSource

open Aeneas Aeneas.Std Aeneas.Std.Result

set_option autoImplicit false
set_option warningAsError true

/-- One successful word serves as both the exponent and divisor. -/
theorem column_primitive_words {degree primitive : U32}
    (called : column_primitive degree = ok (some primitive)) : primitive.val = degree.val + 1 := by
  have returned : degree.checked_add 1#u32 = some primitive := by
    simpa only [column_primitive, Result.ok.injEq] using called
  have typed := U32.checked_add_bv_spec degree 1#u32
  rw [returned] at typed
  simpa using typed.2.1

theorem column_primitive_success (degree : U32) (bounded : degree.val < U32.max) :
    ∃ primitive, column_primitive degree = ok (some primitive) ∧ primitive.val = degree.val + 1 := by
  have typed := U32.checked_add_bv_spec degree 1#u32
  cases returned : degree.checked_add 1#u32 with
  | none => rw [returned] at typed; scalar_tac
  | some primitive =>
    have called : column_primitive degree = ok (some primitive) := by simp [column_primitive, returned]
    exact ⟨primitive, called, column_primitive_words called⟩

theorem column_primitive_full (degree : U32) (full : degree.val = U32.max) :
    column_primitive degree = ok none := by
  have typed := U32.checked_add_bv_spec degree 1#u32
  cases returned : degree.checked_add 1#u32 with
  | none => simp [column_primitive, returned]
  | some primitive =>
    rw [returned] at typed
    have within := typed.1
    scalar_tac

/-- Diagonal slots store an undoubled coordinate derivative. -/
theorem strain_weight_words (first second : U32) :
    ∃ result, strain_weight first second = ok result ∧
      result.val = if first.val = second.val then 2 else 1 := by
  by_cases same : first = second
  · subst second
    exact ⟨2#u32, by simp [strain_weight], by simp⟩
  · have different : first.val ≠ second.val := by
      intro values
      apply same
      scalar_tac
    exact ⟨1#u32, by simp [strain_weight, same], by simp [different]⟩

end NavierWetVolumeSource
