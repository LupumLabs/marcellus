import Navier.Grid3ConstructorCapture.NativeGeometry
import Mathlib.Tactic.FinCases

/-! Regressions for the same constructor model used by publication. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result
open NavierGrid3ConstructorCapture (F64)
open NavierGrid3ConstructorCapture.cartesian.grid (GridLimits)
open NavierGrid3ConstructorCapture.cartesian.grid3 (Grid3 Grid3Error grid3_geometry)
open NavierGrid3ConstructorCapture.cartesian.grid3.Grid3 (new)
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open Navier.Grid3 (Triple component nx ny nz AdmittedIntegerLayout admitted_of_counts layout_new_success_iff)

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

private def shape : Triple := Std.Array.make 3#usize [3#usize, 3#usize, 3#usize]
private def limits : GridLimits := ⟨27#usize, 81#usize⟩
private def layout : Layout3 := ⟨shape, 27#usize, 81#usize⟩
private def three : F64 := ⟨0x4008000000000000#u64⟩
private def one : F64 := ⟨0x3ff0000000000000#u64⟩
private def minimum : F64 := ⟨1#u64⟩
private def lengths : GridWords := Std.Array.make 3#usize [three, three, three]

private def unitGrid : Grid3 :=
  ⟨layout, lengths, Std.Array.make 3#usize [one, one, one], one⟩

private theorem integer_layout : Layout3.new shape = ok (some layout) := by
  have admitted : AdmittedIntegerLayout layout := by
    apply admitted_of_counts
    all_goals norm_num [layout, shape, nx, ny, nz, component, Std.Array.make]
  apply (layout_new_success_iff shape layout).mpr
  refine ⟨?_, rfl, admitted⟩
  constructor
  all_goals norm_num [shape, component, Std.Array.make]
  simpa [layout, shape, nx, ny, nz, component, Std.Array.make] using admitted.count_safe

private theorem cell_limit : ¬ limits.cells < layout.cells := by
  exact lt_irrefl _

private theorem face_limit : ¬ limits.faces < layout.faces := by
  exact lt_irrefl _

private theorem count_three_word : nativeGeometry.countWord 3#usize = ok three := by
  with_unfolding_all rfl

/-- The used count cast emits the exact nearest-even word for three. -/
theorem count_three_nearest :
    nativeGeometry.countWord 3#usize = ok three ∧
      Navier.SourceProofs.Handoff.Rounding.NearestEven (3 * 2 ^ 1074) 1 three.bits := by
  refine ⟨count_three_word, Navier.SourceProofs.Handoff.Rounding.nearest_exact _ _ _ ?_ ?_ ?_⟩
  · unfold Navier.SourceProofs.Handoff.Rounding.FiniteWord
    decide
  · decide
  · decide +kernel

/-- The actual constructor model yields binary64 unit spacing and volume
at exactly admitted storage limits. -/
theorem unit_grid : new nativeGeometry shape lengths limits = ok (.Ok unitGrid) := by
  have geometry : grid3_geometry nativeGeometry shape lengths = ok (.Ok (unitGrid.spacing, unitGrid.volume)) := by
    with_unfolding_all rfl
  rw [after_limits _ _ _ _ _ integer_layout cell_limit face_limit, geometry]
  rfl

/-- The old adversarial result cannot inhabit the publication premise. -/
theorem unit_grid_rejects_nan (grid : Grid3)
    (invalid : (∃ i : Fin 3, Binary64.isNaN (wordAt grid.spacing i.val) = true) ∨
      Binary64.isNaN grid.volume = true) :
    new nativeGeometry shape lengths limits ≠ ok (.Ok grid) := by
  intro made
  rw [unit_grid] at made
  have same := core.result.Result.Ok.inj (Result.ok.inj made)
  subst grid
  rcases invalid with ⟨i, invalid⟩ | invalid
  · fin_cases i <;> cases invalid
  · cases invalid

theorem native_spacing_precedes_invalid_y :
    new nativeGeometry shape (Std.Array.make 3#usize [minimum, ⟨0#u64⟩, three]) limits =
      ok (.Err (.Spacing .X)) := by
  have geometry : grid3_geometry nativeGeometry shape (Std.Array.make 3#usize [minimum, ⟨0#u64⟩, three]) =
      ok (.Err (.Spacing .X)) := by
    with_unfolding_all rfl
  rw [after_limits _ _ _ _ _ integer_layout cell_limit face_limit, geometry]
  rfl

private def subnormalLengths : GridWords := Std.Array.make 3#usize [⟨3#u64⟩, three, three]
private def subnormalGrid : Grid3 :=
  ⟨layout, subnormalLengths,
    Std.Array.make 3#usize [minimum, one, one], minimum⟩

theorem native_representable_subnormal :
    new nativeGeometry shape subnormalLengths limits = ok (.Ok subnormalGrid) := by
  have geometry : grid3_geometry nativeGeometry shape subnormalLengths =
      ok (.Ok (subnormalGrid.spacing, subnormalGrid.volume)) := by
    with_unfolding_all rfl
  rw [after_limits _ _ _ _ _ integer_layout cell_limit face_limit, geometry]
  rfl

end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.unit_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.unit_grid

/-- info: 'Navier.Grid3ConstructorCapture.unit_grid_rejects_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.unit_grid_rejects_nan

/-- info: 'Navier.Grid3ConstructorCapture.native_representable_subnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.native_representable_subnormal

/-- info: 'Navier.Grid3ConstructorCapture.native_spacing_precedes_invalid_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.native_spacing_precedes_invalid_y
