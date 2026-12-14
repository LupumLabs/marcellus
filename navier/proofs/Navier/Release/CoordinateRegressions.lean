import Navier.Release.Coordinate

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.SourceProofs.ReleaseCoordinate.Regressions

theorem origin (geometry : reference.release.Geometry) (admitted : Admitted geometry)
    (position : reference.Register 33#usize) (zero : denote position = 0) :
    ∃ coordinate, reference.release.Geometry.locate geometry position = ok (.Ok coordinate) ∧
      coordinate.left.val = 0 ∧ denote coordinate.remainder = 0 := by
  have positive := admitted.2.2.1
  obtain ⟨returned, called, coordinate, same, equation, _, _⟩ := spec_imp_exists
    (locate_inside geometry admitted position (by omega))
  rw [zero, Nat.mul_zero] at equation
  rw [same] at called
  exact ⟨coordinate, called, by nlinarith only [positive, equation], by omega⟩

theorem periodic_seam (geometry : reference.release.Geometry) (admitted : Admitted geometry)
    (cells : geometry.cells.val = 64) (length : denote geometry.length = 67)
    (position : reference.Register 33#usize) (point : denote position = 66) :
    ∃ coordinate, reference.release.Geometry.locate geometry position = ok (.Ok coordinate) ∧
      coordinate.left.val = 63 ∧ denote coordinate.remainder = 3 ∧
      (coordinate.left.val + 1) % geometry.cells.val = 0 := by
  obtain ⟨returned, called, coordinate, same, equation, reduced, _⟩ := spec_imp_exists
    (locate_inside geometry admitted position (by omega))
  rw [cells, length, point] at equation
  rw [length] at reduced
  rw [same] at called
  refine ⟨coordinate, called, by omega, by omega, ?_⟩
  have left : coordinate.left.val = 63 := by omega
  rw [left, cells]

theorem circumference_refused (geometry : reference.release.Geometry) :
    reference.release.Geometry.locate geometry geometry.length = ok (.Err .Position) :=
  locate_outside geometry geometry.length (Nat.le_refl _)

theorem dimension_refusal_first (length : reference.NonZeroRegister 33#usize) :
    reference.release.Geometry.new 0#usize length = ok (.Err (.Dimension 0#usize)) := by
  obtain ⟨returned, called, classified⟩ := spec_imp_exists (geometry_new_spec 0#usize length)
  have outside : (0#usize).val < 3 ∨ 64 < (0#usize).val := Or.inl (by decide)
  rw [if_pos outside] at classified
  rw [classified] at called
  exact called

end Navier.SourceProofs.ReleaseCoordinate.Regressions

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.Regressions.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.Regressions.origin

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.Regressions.periodic_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.Regressions.periodic_seam

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.Regressions.circumference_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.Regressions.circumference_refused

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.Regressions.dimension_refusal_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.Regressions.dimension_refusal_first
