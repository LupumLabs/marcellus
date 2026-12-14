import Navier.FreeSurfaceResponseResidualSource.TraversalContext

/-! Exact small cursor operations used by the emitted workspace traversals. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurfaceResponseResidualSource.TraversalArithmetic

set_option autoImplicit false
set_option warningAsError true

open TraversalContext

theorem div_call (left right : Usize) (bounded : left.val ≤ 128) (positive : right.val ≠ 0) :
    left / right = ok (word (left.val / right.val) ((Nat.div_le_self _ _).trans bounded)) := by
  obtain ⟨output, called, value⟩ := spec_imp_exists (Usize.div_spec left (y := right) positive)
  have same : output = word (left.val / right.val) ((Nat.div_le_self _ _).trans bounded) := by
    apply UScalar.eq_of_val_eq
    exact value
  simpa only [same] using called

theorem rem_call (left right : Usize) (bounded : left.val ≤ 128) (positive : right.val ≠ 0) :
    left % right = ok (word (left.val % right.val) ((Nat.mod_le _ _).trans bounded)) := by
  obtain ⟨output, called, value⟩ := spec_imp_exists (Usize.rem_spec left (y := right) positive)
  have same : output = word (left.val % right.val) ((Nat.mod_le _ _).trans bounded) := by
    apply UScalar.eq_of_val_eq
    exact value
  simpa only [same] using called

theorem sub_call (left right : Usize) (bounded : left.val ≤ 128) (ordered : right.val ≤ left.val) :
    left - right = ok (word (left.val - right.val) ((Nat.sub_le _ _).trans bounded)) := by
  obtain ⟨output, called, value⟩ := spec_imp_exists (Usize.sub_spec (x := left) (y := right) ordered)
  have same : output = word (left.val - right.val) ((Nat.sub_le _ _).trans bounded) := by
    apply UScalar.eq_of_val_eq
    exact value.1
  simpa only [same] using called

end Navier.FreeSurfaceResponseResidualSource.TraversalArithmetic
