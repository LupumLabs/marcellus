import Navier.TwoScaleCrossings.Corridor
import Navier.GroundedPotential.Voxel

/-! The omitted source and omitted third contact change the current in actual solved voxel rows. -/

namespace Navier.TwoScaleCrossings

open GroundedPotential

private def fullBox : Certificate :=
  ⟨⟨3, 2, 1⟩, 2, fun p => some (5 - 2 * p.x, 2 - p.x)⟩

private theorem covered : fullBox.Covered := fullBox.covered_of_check_box (by decide)

private theorem boxAdmissible : fullBox.mask.Admissible :=
  ⟨by decide, by decide, fullBox.full_openings covered, fullBox.outlet_reachable covered⟩

private theorem boxSolved : fullBox.mask.graph.Solution fullBox.potential :=
  fullBox.solution covered (by decide)

private def inletLower : fullBox.mask.Active := ⟨⟨0, 0, 0⟩, by decide⟩
private def inletUpper : fullBox.mask.Active := ⟨⟨0, 1, 0⟩, by decide⟩
private def middleLower : fullBox.mask.Active := ⟨⟨1, 0, 0⟩, by decide⟩
private def middleUpper : fullBox.mask.Active := ⟨⟨1, 1, 0⟩, by decide⟩
private def outletLower : fullBox.mask.Active := ⟨⟨2, 0, 0⟩, by decide⟩

/-- Two shared faces alone do not enforce constant current if the middle cell is a source.
This admissible full box has currents zero and one along the indicated path. -/
theorem source_interior_breaks_series :
    ∃ (field : Certificate) (p q r : field.mask.Active),
      field.mask.Admissible ∧ field.mask.graph.Solution field.potential ∧
      field.mask.graph.inlet q = true ∧ field.mask.graph.outlet q = false ∧
      field.mask.graph.neighbor q .yMin = some p ∧
      field.mask.graph.neighbor q .xMax = some r ∧
      (∀ face, face ≠ .yMin → face ≠ .xMax → field.mask.graph.neighbor q face = none) ∧
      field.potential p - field.potential q = 0 ∧ field.potential q - field.potential r = 1 := by
  refine ⟨fullBox, inletLower, inletUpper, middleUpper, boxAdmissible, boxSolved,
    by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro face back forward
    cases face <;> first | contradiction | decide
  · norm_num [Certificate.potential, Certificate.numerator, fullBox, inletLower, inletUpper]
  · norm_num [Certificate.potential, Certificate.numerator, fullBox, inletUpper, middleUpper]

/-- An unforced middle cell with a third active contact also breaks constant current.
Here the extra axial contact carries away the unit current. -/
theorem third_contact_breaks_series :
    ∃ (field : Certificate) (p q r extra : field.mask.Active),
      field.mask.Admissible ∧ field.mask.graph.Solution field.potential ∧
      field.mask.graph.inlet q = false ∧ field.mask.graph.outlet q = false ∧
      field.mask.graph.neighbor q .xMin = some p ∧
      field.mask.graph.neighbor q .yMax = some r ∧
      field.mask.graph.neighbor q .xMax = some extra ∧
      field.potential p - field.potential q = 1 ∧ field.potential q - field.potential r = 0 ∧
      field.potential q - field.potential extra = 1 := by
  refine ⟨fullBox, inletLower, middleLower, middleUpper, outletLower, boxAdmissible, boxSolved,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · norm_num [Certificate.potential, Certificate.numerator, fullBox, inletLower, middleLower]
  · norm_num [Certificate.potential, Certificate.numerator, fullBox, middleLower, middleUpper]
  · norm_num [Certificate.potential, Certificate.numerator, fullBox, middleLower, outletLower]

end Navier.TwoScaleCrossings
