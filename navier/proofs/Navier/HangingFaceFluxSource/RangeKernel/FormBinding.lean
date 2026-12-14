import Navier.HangingFaceFluxSource.RangeKernel.TermChecked
import Navier.HangingFaceFluxSource.RT0Repair.Generated

/-!
# The form node bound to the extracted segment form

`segment_form_eq_exec` states that `leaf.segment_form` of `RT0Repair.Generated` is `Term.exec`
of the sum form on its two arguments. With the decided `segment_fits` and `segment_bound`,
`segment_form_spec_of_range` proves from the checker that on two words within `2 ^ 32` of zero
`leaf.segment_form` returns `formValue false` of them, in `[0, 3 · 2 ^ 64]`. This module imports
the capture and not `RT0Repair.Arithmetic`.
`segment_form_eq_exec` and `segment_form_spec_of_range` are statements about the capture's
`leaf.segment_form` on arbitrary Aeneas words.
-/

open Aeneas Aeneas.Std Result WP

namespace Navier.HangingFaceFluxSource.RangeKernel.Term

open NavierRt0RepairSource

/-- The two argument words of the segment form: input `0` is `first`, every other input `last`. -/
def segmentWords (first last : I128) (i : ℕ) : I128 := if i = 0 then first else last

/-- Every input box is `[-2 ^ 32, 2 ^ 32]`. -/
def segmentEnv (_ : ℕ) : Box := ⟨-2 ^ 32, 2 ^ 32⟩

/-- The sum form on inputs `0` and `1`. -/
def segment : Term := .form false (.var 0) (.var 1)

/-- `leaf.segment_form` is checked execution of `segment` on its argument words. -/
theorem segment_form_eq_exec (first last : I128) :
    leaf.segment_form first last = exec (segmentWords first last) segment := by
  range_exec [leaf.segment_form, exec, segment, segmentWords, Bool.false_eq_true]

/-- The sum form fits `i128` on `segmentEnv`. -/
theorem segment_fits : fits 128 segmentEnv segment = true := by decide +kernel

/-- The interval of the sum form on `segmentEnv` is `[0, 3 · 2 ^ 64]`. -/
theorem segment_bound : bound segmentEnv segment = ⟨0, 3 * 2 ^ 64⟩ := by decide +kernel

/-- On two words within `2 ^ 32` of zero, `leaf.segment_form` returns `formValue false` of them,
in `[0, 3 · 2 ^ 64]`; from `segment_form_eq_exec`, `segment_fits` and `segment_bound`. -/
theorem segment_form_spec_of_range (first last : I128)
    (hFirst : |first.val| ≤ (2 : ℤ) ^ 32) (hLast : |last.val| ≤ (2 : ℤ) ^ 32) :
    leaf.segment_form first last ⦃ n => n.val = formValue false first.val last.val ∧
      0 ≤ n.val ∧ n.val ≤ 3 * (2 : ℤ) ^ 64 ⦄ := by
  have hσ : ∀ i, (segmentEnv i).Mem (segmentWords first last i).val := by
    intro i
    unfold segmentWords segmentEnv Box.Mem
    split_ifs
    · exact abs_le.mp hFirst
    · exact abs_le.mp hLast
  obtain ⟨z, call, value⟩ := exec_of_fits hσ segment_fits
  have inside := eval_mem_bound hσ segment
  rw [segment_bound] at inside
  have meaning : eval (fun i => (segmentWords first last i).val) segment =
      formValue false first.val last.val := by
    simp only [segment, eval, segmentWords, ↓reduceIte, Nat.one_ne_zero]
  rw [segment_form_eq_exec, call, spec_ok, value, meaning]
  rw [meaning] at inside
  exact ⟨rfl, inside.1, inside.2⟩

end Navier.HangingFaceFluxSource.RangeKernel.Term
