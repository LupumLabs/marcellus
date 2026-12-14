import Max.Whitney.ReciprocalGradientBipyramidData
import Max.Whitney.ReciprocalGradientNormal
import Max.Whitney.ReciprocalGradientWeights
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The extracted bipyramid rows realize the joint gradient defect in the
Gram-orthogonal frames computed by the exact Cartesian oracle. -/

namespace Max.ReciprocalGradientBipyramidPhysical

open MaxReciprocalGradientSource.reciprocal_gradient (GradientDefectRows)
open Max.ReciprocalGradientBipyramidData Max.ReciprocalGradientNormal
open Max.ReciprocalGradientScans (coefficient entry32)
open Max.ReciprocalGradientWeights (weightAt)

set_option autoImplicit false
set_option maxRecDepth 2048

abbrev Edge := Fin 5
abbrev Hat := Fin 1
abbrev DefectRow := Edge × Hat
abbrev WorkColumn := Edge × Edge

def rowIndex (r : DefectRow) : Nat := r.1.val

def columnIndex (c : WorkColumn) : Nat := 5 * c.1.val + c.2.val

/-- Interpret the raw replay rows on the physical pairs of edge and scalar
indices. The work columns are ordered by target edge and then source edge. -/
def physicalRows (data : GradientDefectRows) : Rows DefectRow WorkColumn where
  coeff r c := coefficient columns data.coefficients (rowIndex r) (columnIndex c)
  rhs r := entry32 data.rhs (rowIndex r)
  weight r :=
    let w := weightAt data.weights (rowIndex r)
    (w.numerator.val : ℚ) / (w.denominator.val : ℚ)

private def hatMass : DiagonalMass Hat where
  mass := fun _ => 1 / 10
  positive _ := by norm_num

private def sourceEdges : DiagonalMass Edge where
  mass := ![45 / 8, 1305 / 2, 3866715 / 2, 37517017105 / 16, 29188391249710]
  positive e := by fin_cases e <;> norm_num [Matrix.cons_val]

private def midpointEdges : DiagonalMass Edge where
  mass := ![5, 95, 3325 / 2, 12425 / 2, 1028790]
  positive e := by fin_cases e <;> norm_num [Matrix.cons_val]

private def reflectedEdges : DiagonalMass Edge where
  mass := ![45 / 8, 12645 / 8, 7493427 / 40, 37517017105 / 16, 29188391249710]
  positive e := by fin_cases e <;> norm_num [Matrix.cons_val]

private noncomputable def gradient (e : Edge) (_ : Hat) : ℝ := if e = 0 then 1 else 0

private noncomputable def geometry (target : DiagonalMass Edge) (transfer : ℚ) :
    GradientData Hat Hat Edge Edge where
  sourceScalar := hatMass
  targetScalar := hatMass
  sourceEdge := sourceEdges
  targetEdge := target
  Ds := gradient
  Dt := gradient
  scalarForward _ _ := (transfer : ℝ)

/-- The scalar overlap of the midpoint split is 23/240, with both hat masses 1/10. -/
noncomputable def positiveGeometry : GradientData Hat Hat Edge Edge :=
  geometry midpointEdges (23 / 24)

/-- The scalar overlap of the reflected split is 7/80, with both hat masses 1/10. -/
noncomputable def reflectedGeometry : GradientData Hat Hat Edge Edge :=
  geometry reflectedEdges (7 / 8)

private def integerScale (activeScale : Nat) (r : DefectRow) : Nat :=
  if r.1 = 0 then activeScale else 1

private def rowClear (mass : DiagonalMass Edge) (activeScale : Nat) (r : DefectRow) : ℚ :=
  mass.mass r.1 * integerScale activeScale r

private def forwardEntry (activeScale : Nat) (r : DefectRow) (c : WorkColumn) : ℤ :=
  if c.1 = r.1 ∧ c.2 = 0 then integerScale activeScale r else 0

private def reverseEntry (activeScale : Nat) (r : DefectRow) (c : WorkColumn) : ℤ :=
  if c.2 = r.1 ∧ c.1 = 0 then integerScale activeScale r else 0

private theorem forward_entry_eq (target : DiagonalMass Edge) (transfer : ℚ)
    (activeScale : Nat) (r : DefectRow) (c : WorkColumn) :
    (forwardEntry activeScale r c : ℝ) =
      (rowClear target activeScale r : ℝ) * (geometry target transfer).forwardKernel r c := by
  by_cases hl : c.1 = r.1 <;> by_cases hk : c.2 = 0 <;>
    simp [forwardEntry, rowClear, GradientData.forwardKernel, geometry, gradient, hl, hk]
  field_simp [(target.real_pos r.1).ne']

private theorem reverse_entry_eq (target : DiagonalMass Edge) (transfer : ℚ)
    (activeScale : Nat) (r : DefectRow) (c : WorkColumn) :
    (reverseEntry activeScale r c : ℝ) =
      (rowClear sourceEdges activeScale r : ℝ) * (geometry target transfer).reverseKernel r c := by
  by_cases hk : c.2 = r.1 <;> by_cases hl : c.1 = 0 <;>
    simp [reverseEntry, rowClear, GradientData.reverseKernel, geometry, gradient, hk, hl]
  field_simp [(sourceEdges.real_pos r.1).ne']

theorem positiveForward_assembled :
    (physicalRows positiveForward).Assembled (rowClear midpointEdges 24)
      positiveGeometry.forwardKernel positiveGeometry.forwardLoad positiveGeometry.forwardWeight := by
  have coeff : ∀ r c, (physicalRows positiveForward).coeff r c = forwardEntry 24 r c := by
    decide +kernel
  have rhs : ∀ r : DefectRow, (physicalRows positiveForward).rhs r = if r.1 = 0 then 115 else 0 := by
    decide +kernel
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro r c
    rw [coeff]
    exact forward_entry_eq _ _ _ _ _
  · intro r
    rw [rhs]
    rcases r with ⟨e, i⟩
    fin_cases e <;> norm_num [positiveGeometry, geometry, rowClear, integerScale, midpointEdges,
      GradientData.forwardLoad, gradient, Matrix.cons_val, Fin.sum_univ_one]

theorem positiveReverse_assembled :
    (physicalRows positiveReverse).Assembled (rowClear sourceEdges 64)
      positiveGeometry.reverseKernel positiveGeometry.reverseLoad positiveGeometry.reverseWeight := by
  have coeff : ∀ r c, (physicalRows positiveReverse).coeff r c = reverseEntry 64 r c := by
    decide +kernel
  have rhs : ∀ r : DefectRow, (physicalRows positiveReverse).rhs r = if r.1 = 0 then 345 else 0 := by
    decide +kernel
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro r c
    rw [coeff]
    exact reverse_entry_eq _ _ _ _ _
  · intro r
    rw [rhs]
    rcases r with ⟨e, i⟩
    fin_cases e <;> norm_num [positiveGeometry, geometry, rowClear, integerScale, sourceEdges,
      GradientData.reverseLoad, GradientData.scalarReverse, DiagonalMass.adjoint, hatMass,
      gradient, Matrix.cons_val, Fin.sum_univ_one]

theorem reflectedForward_assembled :
    (physicalRows reflectedForward).Assembled (rowClear reflectedEdges 64)
      reflectedGeometry.forwardKernel reflectedGeometry.forwardLoad reflectedGeometry.forwardWeight := by
  have coeff : ∀ r c, (physicalRows reflectedForward).coeff r c = forwardEntry 64 r c := by
    decide +kernel
  have rhs : ∀ r : DefectRow, (physicalRows reflectedForward).rhs r = if r.1 = 0 then 315 else 0 := by
    decide +kernel
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro r c
    rw [coeff]
    exact forward_entry_eq _ _ _ _ _
  · intro r
    rw [rhs]
    rcases r with ⟨e, i⟩
    fin_cases e <;> norm_num [reflectedGeometry, geometry, rowClear, integerScale, reflectedEdges,
      GradientData.forwardLoad, gradient, Matrix.cons_val, Fin.sum_univ_one]

theorem reflectedReverse_assembled :
    (physicalRows reflectedReverse).Assembled (rowClear sourceEdges 64)
      reflectedGeometry.reverseKernel reflectedGeometry.reverseLoad reflectedGeometry.reverseWeight := by
  have coeff : ∀ r c, (physicalRows reflectedReverse).coeff r c = reverseEntry 64 r c := by
    decide +kernel
  have rhs : ∀ r : DefectRow, (physicalRows reflectedReverse).rhs r = if r.1 = 0 then 315 else 0 := by
    decide +kernel
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro r c
    rw [coeff]
    exact reverse_entry_eq _ _ _ _ _
  · intro r
    rw [rhs]
    rcases r with ⟨e, i⟩
    fin_cases e <;> norm_num [reflectedGeometry, geometry, rowClear, integerScale, sourceEdges,
      GradientData.reverseLoad, GradientData.scalarReverse, DiagonalMass.adjoint, hatMass,
      gradient, Matrix.cons_val, Fin.sum_univ_one]

end Max.ReciprocalGradientBipyramidPhysical
