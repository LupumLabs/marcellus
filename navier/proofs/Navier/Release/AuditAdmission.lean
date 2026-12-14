import Navier.Release.AuditInput
import Navier.Release.Coordinate

/-! Successful computation establishes admission of the exact input words. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem compute_admitted_of_no_refusal (words : Words)
    (refusal : ∀ error, compute words ≠ ok (.Err error)) : InputAdmitted words := by
  unfold compute at refusal
  dsimp only at refusal
  have minimum : 3#usize ≤ Slice.len words.source := by
    by_contra outside
    simp only [if_neg outside] at refusal
    exact refusal _ rfl
  rw [if_pos minimum] at refusal
  have maximum : Slice.len words.source ≤ 64#usize := by
    by_contra outside
    simp only [if_neg outside] at refusal
    exact refusal _ rfl
  rw [if_pos maximum] at refusal
  have shape : ¬(Slice.len words.candidate != Slice.len words.source) := by
    intro mismatch
    simp only [if_pos mismatch] at refusal
    exact refusal _ rfl
  rw [if_neg shape] at refusal
  have equal_length : words.source.val.length = words.candidate.val.length := by
    simp only [bne_iff_ne, ne_eq, not_not] at shape
    exact (congrArg UScalar.val shape).symm
  obtain ⟨length_result, length_checked, length_classified⟩ := spec_imp_exists (positive_spec words.length .Length)
  rw [length_checked, bind_tc_ok] at refusal
  have length_ok : ∃ decoded, length_result = .Ok decoded ∧
      binary64.Nonnegative.from_bits words.length = ok (.Ok decoded) ∧
      Word.Decoded words.length decoded ∧ 0 < Word.magnitude words.length := by
    cases length_result with
    | Ok decoded => exact ⟨decoded, rfl, length_classified⟩
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at refusal
      exact False.elim (refusal _ rfl)
  obtain ⟨length_decoded, rfl, length_decoded_call, length_decoded_value, length_positive⟩ := length_ok
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at refusal
  obtain ⟨scaled_length, length_call, length_value⟩ := spec_imp_exists
    (register_spec words.length length_decoded length_decoded_call)
  rw [length_call, bind_tc_ok, clone_spec, bind_tc_ok] at refusal
  obtain ⟨divisor, nonzero_call, divisor_value⟩ := spec_imp_exists (nonzero_new_spec scaled_length)
  have nonzero : denote scaled_length ≠ 0 := by rw [length_value]; omega
  rw [if_neg nonzero] at divisor_value
  subst divisor
  rw [nonzero_call, bind_tc_ok] at refusal
  dsimp only at refusal
  obtain ⟨geometry_result, geometry_call, geometry_value⟩ := spec_imp_exists
    (ReleaseCoordinate.geometry_new_spec (Slice.len words.source) scaled_length)
  have dimensions : ¬((Slice.len words.source).val < 3 ∨ 64 < (Slice.len words.source).val) := by scalar_tac
  have bounded : ¬2 ^ 2098 ≤ denote scaled_length := by
    rw [length_value]
    exact Nat.not_le.mpr (Word.magnitude_bound words.length length_decoded_value.1.1)
  rw [if_neg dimensions, if_neg bounded] at geometry_value
  subst geometry_result
  rw [geometry_call, bind_tc_ok] at refusal
  simp only [bind_tc_ok] at refusal
  let geometry : reference.release.Geometry := ⟨Slice.len words.source, scaled_length⟩
  have geometry_admitted : ReleaseCoordinate.Admitted geometry := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact minimum
    · exact maximum
    · simpa only [geometry, length_value] using length_positive
    · simpa only [geometry] using Nat.lt_of_not_ge bounded
  obtain ⟨position_result, position_checked, position_classified⟩ := spec_imp_exists (admit_spec words.position .Position)
  rw [position_checked, bind_tc_ok] at refusal
  have position_ok : ∃ decoded, position_result = .Ok decoded ∧ Word.Decoded words.position decoded := by
    cases position_result with
    | Ok decoded => exact ⟨decoded, rfl, position_classified⟩
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at refusal
      exact False.elim (refusal _ rfl)
  obtain ⟨position_decoded, rfl, position_decoded_value⟩ := position_ok
  have position_decoded_call := admit_decoder words.position .Position position_decoded position_checked
  simp only [bind_tc_ok] at refusal
  obtain ⟨position, position_call, position_value⟩ := spec_imp_exists
    (register_spec words.position position_decoded position_decoded_call)
  rw [position_call, bind_tc_ok] at refusal
  have position_inside : denote position < denote geometry.length := by
    by_contra outside
    have refused := ReleaseCoordinate.locate_outside geometry position (Nat.le_of_not_gt outside)
    dsimp only [geometry] at refused
    simp only [refused, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      AuditError.Insts.CoreConvertFromCoordinateError.from] at refusal
    exact refusal _ rfl
  obtain ⟨coordinate_result, coordinate_call, coordinate, coordinate_value, _, _, left_bound⟩ :=
    spec_imp_exists (ReleaseCoordinate.locate_inside geometry geometry_admitted position position_inside)
  subst coordinate_result
  dsimp only [geometry] at coordinate_call
  rw [coordinate_call, bind_tc_ok] at refusal
  simp only [bind_tc_ok] at refusal
  obtain ⟨stock_result, stock_checked, stock_classified⟩ := spec_imp_exists (positive_spec words.stock .Stock)
  rw [stock_checked, bind_tc_ok] at refusal
  have stock_ok : ∃ decoded, stock_result = .Ok decoded ∧
      binary64.Nonnegative.from_bits words.stock = ok (.Ok decoded) ∧
      Word.Decoded words.stock decoded ∧ 0 < Word.magnitude words.stock := by
    cases stock_result with
    | Ok decoded => exact ⟨decoded, rfl, stock_classified⟩
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at refusal
      exact False.elim (refusal _ rfl)
  obtain ⟨stock_decoded, rfl, _, stock_decoded_value, stock_positive⟩ := stock_ok
  simp only [bind_tc_ok,
    ReleaseCoordinate.coordinate_left] at refusal
  let left := core.convert.num.FromUsizeU8.from coordinate.left
  have left_value : left.val = coordinate.left.val := core.convert.num.FromUsizeU8.from_val_eq _
  have left_inside : left.val < words.source.val.length := by rw [left_value]; exact left_bound
  obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
  obtain ⟨right, right_call, right_value⟩ := spec_imp_exists
    (Std.Usize.rem_spec (x := next) (y := Slice.len words.source) (by scalar_tac))
  change next.val = left.val + 1 at next_value
  change right.val = next.val % words.source.val.length at right_value
  dsimp only [left] at next_call
  rw [next_call, bind_tc_ok, right_call, bind_tc_ok] at refusal
  have right_inside : right.val < words.source.val.length := by
    rw [right_value]
    exact Nat.mod_lt _ (by scalar_tac)
  have distinct : left ≠ right := by
    intro same
    have index : left.val = (left.val + 1) % words.source.val.length := by
      rw [← next_value, ← right_value]
      exact congrArg UScalar.val same
    have lower : 3 ≤ words.source.val.length := minimum
    by_cases last : left.val + 1 = words.source.val.length
    · rw [last, Nat.mod_self] at index
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at index
      omega
  obtain ⟨collected, collection_call, collection_value⟩ := spec_imp_exists
    (collect_spec words.source words.candidate left right equal_length maximum left_inside right_inside distinct)
  dsimp only [left] at collection_call
  rw [collection_call, bind_tc_ok] at refusal
  have fields : Cells.PrefixAdmitted words.source words.candidate words.source.val.length := by
    cases collected with
    | Ok workspace => exact collection_value.1
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at refusal
      exact False.elim (refusal _ rfl)
  exact ⟨minimum, maximum, equal_length, length_decoded_value.1, length_positive,
    position_decoded_value.1, by simpa only [geometry, position_value, length_value] using position_inside,
    stock_decoded_value.1, stock_positive, fields⟩

theorem compute_input_admitted (words : Words) (length : reference.Register 33#usize)
    (numerator : reference.Register 66#usize)
    (actual : compute words = ok (.Ok (length, numerator))) : InputAdmitted words := by
  apply compute_admitted_of_no_refusal words
  intro error
  rw [actual]
  simp

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.compute_input_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.compute_input_admitted

/-- info: 'Navier.SourceProofs.ReleaseAudit.compute_admitted_of_no_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseAudit.compute_admitted_of_no_refusal
