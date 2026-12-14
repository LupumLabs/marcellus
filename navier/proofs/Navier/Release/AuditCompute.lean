import Navier.Release.AuditAdmission

/-! The actual evaluator returns the complete numerator for its admitted input words. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem compute_admitted (words : Words) (valid : InputAdmitted words) :
    ∃ length numerator, compute words = ok (.Ok (length, numerator)) ∧
      denote length = Word.magnitude words.length ∧
      denote numerator = (wordSubject words valid).numerator := by
  let subject := wordSubject words valid
  let cells := Slice.len words.source
  have cell_count : cells.val = subject.cells := rfl
  have minimum : 3#usize ≤ cells := by have := valid.minimum; scalar_tac
  have maximum : cells ≤ 64#usize := by have := valid.maximum; scalar_tac
  have shape : ¬(Slice.len words.candidate != cells) := by
    have := valid.shape
    simp only [bne_iff_ne, ne_eq]
    scalar_tac
  obtain ⟨length_decoded, length_decoded_call, length_positive⟩ :=
    positive_admitted words.length .Length valid.length valid.length_positive
  obtain ⟨length, length_call, length_value⟩ := spec_imp_exists
    (register_spec words.length length_decoded length_decoded_call)
  have length_nonzero : denote length ≠ 0 := by rw [length_value]; exact Nat.ne_of_gt valid.length_positive
  obtain ⟨divisor, nonzero_call, divisor_value⟩ := spec_imp_exists (nonzero_new_spec length)
  rw [if_neg length_nonzero] at divisor_value
  subst divisor
  obtain ⟨geometry_result, geometry_call, geometry_value⟩ := spec_imp_exists
    (ReleaseCoordinate.geometry_new_spec cells length)
  have dimensions : ¬(cells.val < 3 ∨ 64 < cells.val) := by scalar_tac
  have length_bound : ¬2 ^ 2098 ≤ denote length := by
    rw [length_value]
    exact Nat.not_le.mpr (Word.magnitude_bound words.length valid.length.1)
  rw [if_neg dimensions, if_neg length_bound] at geometry_value
  subst geometry_result
  let geometry : reference.release.Geometry := ⟨cells, length⟩
  have geometry_admitted : ReleaseCoordinate.Admitted geometry := by
    exact ⟨valid.minimum, valid.maximum, by simpa only [geometry, length_value] using valid.length_positive,
      by simpa only [geometry, length_value] using Word.magnitude_bound words.length valid.length.1⟩
  obtain ⟨position_decoded, position_decoded_call, position_admitted⟩ :=
    admit_admitted words.position .Position valid.position
  obtain ⟨position, position_call, position_value⟩ := spec_imp_exists
    (register_spec words.position position_decoded position_decoded_call)
  have inside : denote position < denote geometry.length := by
    simpa only [geometry, position_value, length_value] using valid.position_inside
  obtain ⟨coordinate_result, coordinate_call, coordinate, coordinate_value, _, remainder_bound, left_bound⟩ :=
    spec_imp_exists (ReleaseCoordinate.locate_inside geometry geometry_admitted position inside)
  subst coordinate_result
  obtain ⟨left_index, remainder_value⟩ := ReleaseCoordinate.locate_lattice geometry geometry_admitted
    position subject.lattice cell_count length_value position_value coordinate coordinate_call
  obtain ⟨stock_decoded, stock_decoded_call, stock_positive⟩ :=
    positive_admitted words.stock .Stock valid.stock valid.stock_positive
  let left := core.convert.num.FromUsizeU8.from coordinate.left
  have left_value : left.val = subject.lattice.left.val := by
    simpa only [left, core.convert.num.FromUsizeU8.from_val_eq] using left_index
  have left_inside : left.val < words.source.val.length := by rw [left_value]; exact subject.lattice.left.isLt
  obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := left) (y := 1#usize) (by have := valid.maximum; scalar_tac))
  obtain ⟨right, right_call, right_value⟩ := spec_imp_exists
    (Std.Usize.rem_spec (x := next) (y := cells) (by scalar_tac))
  have right_index : right.val = subject.lattice.right.val := by
    change right.val = (subject.lattice.left.val + 1) % subject.cells
    rw [right_value, next_value, left_value, cell_count]
    rfl
  have right_inside : right.val < words.source.val.length := by rw [right_index]; exact subject.lattice.right.isLt
  have distinct : left ≠ right := by
    intro same
    have indices : subject.lattice.right.val = subject.lattice.left.val :=
      right_index.symm.trans ((congrArg UScalar.val same.symm).trans left_value)
    exact subject.lattice.right_ne_left (Fin.ext indices)
  obtain ⟨workspace, collected, collection_value⟩ := collect_admitted words.source words.candidate
    left right valid.shape valid.maximum left_inside right_inside distinct valid.fields
  obtain ⟨off, off_call, off_value⟩ := spec_imp_exists
    (product_spec workspace.off_support words.length length_decoded length_decoded_call)
  have weight_order : denote coordinate.remainder ≤ denote length := by exact Nat.le_of_lt remainder_bound
  obtain ⟨left_weight, left_weight_call, left_weight_value⟩ := spec_imp_exists
    (subtract_exact length coordinate.remainder weight_order)
  obtain ⟨left_result, left_error_call, left_error, left_error_status, left_error_value⟩ := spec_imp_exists
    (support_error_spec workspace.left left_weight words.length words.stock length_decoded stock_decoded
      length_decoded_call stock_decoded_call)
  subst left_result
  obtain ⟨right_result, right_error_call, right_error, right_error_status, right_error_value⟩ := spec_imp_exists
    (support_error_spec workspace.right coordinate.remainder words.length words.stock length_decoded stock_decoded
      length_decoded_call stock_decoded_call)
  subst right_result
  have weight_value : denote left_weight = denote length - denote coordinate.remainder := by omega
  have numerator_value : denote off + denote left_error + denote right_error = subject.numerator := by
    rw [off_value, left_error_value, right_error_value, weight_value, length_value, remainder_value]
    rw [Nat.mul_comm (denote workspace.off_support)]
    exact collected_numerator words.source words.candidate left right subject.lattice workspace
      (Word.magnitude words.stock) valid.shape valid.maximum rfl left_value right_index collected
  have numerator_capacity : subject.numerator < radix ^ (66#usize).val := by
    refine subject.numerator_fits.trans_le ?_
    change 2 ^ 4203 ≤ (2 ^ 64) ^ 66
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have first_fits : denote off + denote left_error < radix ^ (66#usize).val := by
    omega
  obtain ⟨⟨first_status, subtotal⟩, first_call, first_status_value, subtotal_value⟩ := spec_imp_exists
    (add_exact off left_error first_fits)
  dsimp only at first_status_value subtotal_value
  subst first_status
  have final_fits : denote subtotal + denote right_error < radix ^ (66#usize).val := by
    rw [subtotal_value, numerator_value]
    exact numerator_capacity
  obtain ⟨⟨final_status, numerator⟩, final_call, final_status_value, final_value⟩ := spec_imp_exists
    (add_exact subtotal right_error final_fits)
  dsimp only at final_status_value final_value
  subst final_status
  refine ⟨length, numerator, ?_, length_value, ?_⟩
  · dsimp only [cells, geometry, left] at minimum maximum shape geometry_call coordinate_call next_call right_call collected
    simp! only [compute, if_pos minimum, if_pos maximum, if_neg shape,
      length_positive, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      length_call, clone_spec, nonzero_call, geometry_call,
      position_admitted, position_call, coordinate_call, stock_positive,
      ReleaseCoordinate.coordinate_left, next_call, right_call, collected,
      off_call, ReleaseCoordinate.coordinate_remainder, left_weight_call, left_error_call,
      first_call, right_error_call, final_call]
  · rw [final_value, subtotal_value, numerator_value]

theorem compute_returned (words : Words) (length : reference.Register 33#usize)
    (numerator : reference.Register 66#usize)
    (actual : compute words = ok (.Ok (length, numerator))) :
    ∃ valid : InputAdmitted words, denote length = Word.magnitude words.length ∧
      denote numerator = (wordSubject words valid).numerator := by
  have valid := compute_input_admitted words length numerator actual
  obtain ⟨expected_length, expected_numerator, called, length_value, numerator_value⟩ :=
    compute_admitted words valid
  rw [actual] at called
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at called
  obtain ⟨rfl, rfl⟩ := called
  exact ⟨valid, length_value, numerator_value⟩

theorem compute_success_iff (words : Words) :
    (∃ length numerator, compute words = ok (.Ok (length, numerator))) ↔ InputAdmitted words := by
  constructor
  · rintro ⟨length, numerator, actual⟩
    exact compute_input_admitted words length numerator actual
  · intro valid
    obtain ⟨length, numerator, called, _, _⟩ := compute_admitted words valid
    exact ⟨length, numerator, called⟩

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.compute_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.compute_admitted
/-- info: 'Navier.SourceProofs.ReleaseAudit.compute_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.compute_returned
/-- info: 'Navier.SourceProofs.ReleaseAudit.compute_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.compute_success_iff
