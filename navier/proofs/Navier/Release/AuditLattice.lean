import Navier.Release.AuditCollection
import Navier.Release.Residual
import Mathlib.Algebra.BigOperators.Fin

/-! The actual collection return supplies the lattice residual's field terms. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

def wordField (words : Slice Std.U64) (cells : Nat) : Fin cells → Nat :=
  fun cell => Word.magnitude words.val[cell.val]!

theorem offPrefix_lattice (source candidate : Slice Std.U64) (left right : Std.Usize)
    (lattice : Navier.Release.Lattice)
    (left_index : left.val = lattice.left.val) (right_index : right.val = lattice.right.val) :
    offPrefix source candidate left right lattice.cells =
      lattice.offSupport (wordField source lattice.cells) (wordField candidate lattice.cells) := by
  unfold offPrefix Navier.Release.Lattice.offSupport
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro cell _
  simp only [left_index, right_index, cellDifference, Navier.Release.Lattice.difference,
    wordField, Fin.ext_iff]

theorem collect_lattice (source candidate : Slice Std.U64) (left right : Std.Usize)
    (lattice : Navier.Release.Lattice) (workspace : Workspace)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (cells : source.val.length = lattice.cells)
    (left_index : left.val = lattice.left.val) (right_index : right.val = lattice.right.val)
    (actual : collect source candidate left right = ok (.Ok workspace)) :
    Cells.PrefixAdmitted source candidate source.val.length ∧
    denote workspace.off_support =
      lattice.offSupport (wordField source lattice.cells) (wordField candidate lattice.cells) ∧
    signedValue workspace.left =
      lattice.difference (wordField source lattice.cells) (wordField candidate lattice.cells) lattice.left ∧
    signedValue workspace.right =
      lattice.difference (wordField source lattice.cells) (wordField candidate lattice.cells) lattice.right := by
  have left_inside : left.val < source.val.length := by rw [cells, left_index]; exact lattice.left.isLt
  have right_inside : right.val < source.val.length := by rw [cells, right_index]; exact lattice.right.isLt
  have distinct : left ≠ right := by
    intro same
    have indices : lattice.right.val = lattice.left.val := by scalar_tac
    exact lattice.right_ne_left (Fin.ext indices)
  have checked := collect_spec source candidate left right shape bounded left_inside right_inside distinct
  rw [actual] at checked
  obtain ⟨admitted, off_support, left_value, right_value⟩ := checked
  refine ⟨admitted, ?_, ?_, ?_⟩
  · rw [off_support, cells]
    exact offPrefix_lattice source candidate left right lattice left_index right_index
  · simpa only [left_index, Navier.Release.Lattice.difference, wordField] using
      difference_signed _ _ workspace.left left_value
  · simpa only [right_index, Navier.Release.Lattice.difference, wordField] using
      difference_signed _ _ workspace.right right_value

theorem collected_numerator (source candidate : Slice Std.U64) (left right : Std.Usize)
    (lattice : Navier.Release.Lattice) (workspace : Workspace) (stock : Nat)
    (shape : source.val.length = candidate.val.length) (bounded : source.val.length ≤ 64)
    (cells : source.val.length = lattice.cells)
    (left_index : left.val = lattice.left.val) (right_index : right.val = lattice.right.val)
    (actual : collect source candidate left right = ok (.Ok workspace)) :
    lattice.length * denote workspace.off_support +
      ((lattice.length : Int) * signedValue workspace.left -
        (stock : Int) * (lattice.length - lattice.remainder.val : Nat)).natAbs +
      ((lattice.length : Int) * signedValue workspace.right -
        (stock : Int) * lattice.remainder.val).natAbs =
      lattice.numerator stock (wordField source lattice.cells) (wordField candidate lattice.cells) := by
  obtain ⟨_, off_support, left_value, right_value⟩ :=
    collect_lattice source candidate left right lattice workspace shape bounded cells left_index right_index actual
  rw [off_support, left_value, right_value]
  exact (lattice.numerator_factored stock _ _).symm

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.wordField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.wordField
/-- info: 'Navier.SourceProofs.ReleaseAudit.offPrefix_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.offPrefix_lattice
/-- info: 'Navier.SourceProofs.ReleaseAudit.collect_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.collect_lattice
/-- info: 'Navier.SourceProofs.ReleaseAudit.collected_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.collected_numerator
