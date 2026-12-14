import Max.Arithmetic.BoxTransferConstructorSuccess

/-! Exact public constructor controls for raw and reduced matching-grid scales. -/

namespace Max.BoxTransferMatchingRegressions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferAssembly Max.BoxTransferConstructor

set_option autoImplicit false

private theorem length_fits : 3 ≤ Usize.max := by
  rcases Usize.bounds_eq with bound | bound
  · rw [bound, U32.max_eq]; decide
  · rw [bound, U64.max_eq]; decide

private def knots (middle last : U16) : Slice U16 := ⟨[0#u16, middle, last], length_fits⟩

private theorem valid (middle last : U16) (positive : 0 < middle.val) (rises : middle.val < last.val) :
    ValidGrid (knots middle last) := by
  refine ⟨by change 2 ≤ 3 ∧ 3 ≤ 64; decide, ?_⟩
  intro i h
  change i + 1 < 3 at h
  have ii : i = 0 ∨ i = 1 := by omega
  rcases ii with rfl | rfl
  · exact positive
  · exact rises

private def small : AxisInput := ⟨knots 2#u16 5#u16, knots 2#u16 5#u16⟩
private def large : AxisInput := ⟨knots 100#u16 201#u16, knots 100#u16 201#u16⟩
private def edited : AxisInput := ⟨knots 100#u16 201#u16, knots 101#u16 201#u16⟩

private theorem small_admitted : Admitted small :=
  ⟨valid _ _ (by decide) (by decide), valid _ _ (by decide) (by decide), rfl, rfl⟩

private theorem large_admitted : Admitted large :=
  ⟨valid _ _ (by decide) (by decide), valid _ _ (by decide) (by decide), rfl, rfl⟩

private theorem edited_admitted : Admitted edited :=
  ⟨valid _ _ (by decide) (by decide), valid _ _ (by decide) (by decide), rfl, rfl⟩

/-- On the matching [0,2,5] grids all 1/8 entries keep their original raw scale. -/
theorem representable_matching_scale (allocation : ConstructorAllocations)
    (available : AllocationsAvailable allocation) :
    ∃ self, BoxTransfer.new allocation (conductorAxes small small small) (fieldAxes small small small) =
      ok (.Ok self) ∧ self.denominator.val = 373248 := by
  obtain ⟨self, run, checked⟩ := new_execution_available allocation small small small
    small_admitted small_admitted small_admitted (by rw [U64.max_eq]; decide) (by decide) available
  exact ⟨self, run,(Construction.denominator checked).trans (by decide)⟩

/-- The matching [0,100,201] cube has coprime widths. Its 1,944 pairs are admitted at eight. -/
theorem coprime_matching_cube (allocation : ConstructorAllocations)
    (available : AllocationsAvailable allocation) :
    ∃ self, BoxTransfer.new allocation (conductorAxes large large large) (fieldAxes large large large) =
      ok (.Ok self) ∧ self.denominator.val = 8 ∧ self.faces.length = 36 ∧ self.edges.length = 54 := by
  obtain ⟨self, run, checked, eight⟩ := new_reduced_available allocation large large large
    large_admitted large_admitted large_admitted (by rw [U64.max_eq]; decide)
    (by decide) ⟨rfl, rfl, rfl⟩ available
  obtain ⟨cs, fs⟩ := canonical_sizes large large large large_admitted large_admitted large_admitted
    ⟨rfl, rfl, rfl⟩
  exact ⟨self, run, eight, (Construction.face_count checked).trans (cs ▸ (by decide)),
    (Construction.edge_count checked).trans (fs ▸ (by decide))⟩

/-- One changed interior knot preserves support, size and both width LCMs, but defeats the fallback. -/
theorem unequal_interior_refused (allocation : ConstructorAllocations) :
    BoxTransfer.new allocation (conductorAxes large large edited) (fieldAxes large large edited) =
      ok (.Err .Denominator) := by
  apply new_denominator_refusal allocation large large edited large_admitted large_admitted edited_admitted
  · rw [U64.max_eq]; decide
  · decide
  · decide

end Max.BoxTransferMatchingRegressions

/-- info: 'Max.BoxTransferMatchingRegressions.coprime_matching_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferMatchingRegressions.coprime_matching_cube

/-- info: 'Max.BoxTransferMatchingRegressions.unequal_interior_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferMatchingRegressions.unequal_interior_refused
