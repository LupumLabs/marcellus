import Max.Geometry.WindingProjection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact controls for the distributed winding

The transverse strip has unit width in its other coordinate. The conduction
partition cuts at 1/2 and the independent field partition at 1/4 and 5/8.
The fixed profile is affine between the listed knots, with nonzero support
from 1/4 to 3/4 and peak height 4 at 5/8. The average of an affine piece is
the mean of its endpoint heights. Since each cell field is constant on the
common atoms, the resulting voltage pairings are exact integrals of this
profile. The energies here use the atom means.
-/

namespace Max.WindingProjection.Fixture

open scoped BigOperators Matrix

private def knots : Fin 6 → ℚ := ![0, 1 / 4, 1 / 2, 5 / 8, 3 / 4, 1]

private def heights : Fin 6 → ℚ := ![0, 0, 8 / 3, 4, 0, 0]

private def atomWidth (a : Fin 5) : ℚ := knots a.succ - knots a.castSucc

private def refinement : Refinement (Fin 5) where
  measure := atomWidth
  positive := by
    intro a
    fin_cases a <;> decide +kernel

private def profile (a : Fin 5) : ℚ := (heights a.castSucc + heights a.succ) / 2

private def conductorKnots : Fin 3 → ℚ := ![0, 1 / 2, 1]

private def fieldKnots : Fin 4 → ℚ := ![0, 1 / 4, 5 / 8, 1]

private def conductor : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

private def field : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

private def longitudinalField : Fin 3 → ℚ := ![1, 2, -1]

private def projectedProfile : Fin 5 → ℚ := refinement.project conductor profile

private def spans : Fin 2 → ℚ := ![1 / 4, 3 / 4]

/-- The second forward link crosses the seam. In this unit-length
longitudinally constant case, its signed sum gives the scalar lift. -/
private def seamPeriod (sign : ℚ) : ℚ :=
  longitudinalDrop 1 spans 0 () + sign * longitudinalDrop 1 spans 1 ()

private def lift (sign : ℚ) : Fin 5 → ℚ := fun _ => seamPeriod sign

private def weakLoad (sign : ℚ) (b : Fin 3) : ℚ :=
  refinement.blockIntegral field (refinement.returnedDensity conductor profile (lift sign)
    projectedProfile) b

theorem shifted_refinement (a : Fin 5) :
    conductorKnots (conductor a).castSucc ≤ knots a.castSucc ∧
      knots a.succ ≤ conductorKnots (conductor a).succ ∧
      fieldKnots (field a).castSucc ≤ knots a.castSucc ∧
      knots a.succ ≤ fieldKnots (field a).succ := by
  fin_cases a <;> decide +kernel

theorem fixed_profile :
    knots 4 - knots 1 = 1 / 2 ∧
      0 < profile 1 ∧ profile 1 < profile 2 ∧ 0 < profile 3 ∧
      refinement.pair profile (fun _ => 1) = 1 := by
  decide +kernel

theorem shifted_projection :
    projectedProfile = ![2 / 3, 2 / 3, 4 / 3, 4 / 3, 4 / 3] := by
  funext a
  fin_cases a <;> decide +kernel

theorem shifted_voltages :
    refinement.pair profile (longitudinalField ∘ field) = 5 / 4 ∧
      refinement.pair projectedProfile
        (refinement.project conductor (longitudinalField ∘ field)) = 1 / 3 ∧
      refinement.defect conductor profile (longitudinalField ∘ field) = 11 / 12 ∧
      refinement.energy (refinement.residual conductor profile) = 11 / 9 ∧
      refinement.energy (refinement.residual conductor (longitudinalField ∘ field)) = 31 / 32 ∧
      refinement.pair projectedProfile
        (refinement.correctedVoltage conductor profile (lift 1) (longitudinalField ∘ field)) =
          5 / 4 := by
  decide +kernel

/-- Unit current deposits the physical fractions on all three independent
field cells, including the cell whose intersection with the profile is empty. -/
theorem shifted_weak_load : weakLoad 1 = ![0, 3 / 4, 1 / 4] := by
  funext b
  fin_cases b <;> decide +kernel

/-- Flipping just the seam changes the physical period and the load. The
transpose still gives exactly the same work as the wrongly oriented voltage. -/
theorem reverse_seam_control :
    seamPeriod 1 = 1 ∧ seamPeriod (-1) = -1 / 2 ∧
      refinement.pair projectedProfile
        (refinement.correctedVoltage conductor profile (lift (-1))
          (longitudinalField ∘ field)) = -1 / 8 ∧
      ∑ b, weakLoad (-1) b * longitudinalField b = -1 / 8 := by
  decide +kernel

theorem reversed_seam_load : weakLoad (-1) = ![1 / 4, 1 / 8, 5 / 8] := by
  funext b
  fin_cases b <;> decide +kernel

private def rawRow : Fin 5 → ℚ := ![2, 2, 0, 0, 0]

theorem one_cell_raw_control :
    refinement.pair rawRow (fun _ => 1) = 1 ∧
      refinement.pair rawRow (longitudinalField ∘ field) = 3 / 2 ∧
      refinement.energy (profile - rawRow) = 3 := by
  decide +kernel

private def thinMeasures (width : ℚ) : Fin 3 → ℚ := ![width, 1 / 2 - width, 1 / 2]

private def thinRefinement {width : ℚ} (positive : 0 < width) (small : width < 1 / 2) :
    Refinement (Fin 3) where
  measure := thinMeasures width
  positive := by
    intro a
    fin_cases a
    · exact positive
    · exact sub_pos.mpr small
    · norm_num [thinMeasures]

private def fixedHalfProfile : Fin 3 → ℚ := ![0, 0, 2]

private def thinRawRow (width : ℚ) : Fin 3 → ℚ := ![1 / width, 0, 0]

/-- The fixed profile is uniform on the right half of the unit strip. A raw
unit-flux row on a cell of width ε passes the constant-field check at every
width, with squared physical error 2 + 1/ε. -/
theorem thin_raw_control {width : ℚ} (positive : 0 < width) (small : width < 1 / 2) :
    (thinRefinement positive small).pair fixedHalfProfile (fun _ => 1) = 1 ∧
      (thinRefinement positive small).pair (thinRawRow width) (fun _ => 1) = 1 ∧
      (thinRefinement positive small).energy (fixedHalfProfile - thinRawRow width) =
        2 + 1 / width := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [Refinement.pair, Refinement.energy, thinRefinement, thinMeasures,
      fixedHalfProfile, thinRawRow, Fin.sum_univ_succ, positive.ne']
    try (field_simp [positive.ne']; ring)

end Max.WindingProjection.Fixture

/-- info: 'Max.WindingProjection.Fixture.shifted_voltages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Fixture.shifted_voltages

/-- info: 'Max.WindingProjection.Fixture.shifted_weak_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Fixture.shifted_weak_load

/-- info: 'Max.WindingProjection.Fixture.reverse_seam_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Fixture.reverse_seam_control

/-- info: 'Max.WindingProjection.Fixture.thin_raw_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Fixture.thin_raw_control
