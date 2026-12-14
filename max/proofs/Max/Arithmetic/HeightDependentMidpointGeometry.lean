import Max.Arithmetic.HeightDependentSlabGeometry
import Max.Arithmetic.HeightOrdering
import Max.Remeshing.NearTangentSlabGeometry

/-! Height-dependent Piola work on the shifted slab charts. In the field
reference height the formal branches run from `-gap x` to `1` and from `0`
to `1 - gap x`. Both have mean height `(1 - gap x) / 2`. -/

namespace Max.HeightDependentMidpointGeometry

open MeasureTheory Set Matrix
open Max.IndependentSlabGeometry (Point Vector3 current currentChart currentHeight fieldSlope
  fieldPiola fieldPiola_coordinates)
open Max.HeightDependentSlabGeometry (referenceField pairing_at_reference_height integral_affine)
open Max.NearTangentSlabGeometry (gap fieldChart fieldHeight height_gap intersection overlapLower
  overlapUpper overlap_width integral_intersection_xz)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def field (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fieldPiola (fieldSlope q.1) (referenceField e q)

/-- Replace the inverse used for the reference basis and retain the field-chart derivative. -/
def fieldUsingCurrentInverse (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fieldPiola (fieldSlope q.1) (referenceField e (currentChart.symm p))

theorem field_coordinates (e : Fin 2 → ℝ) (p : Point) :
    field e p = !₂[e 0 - fieldSlope p.1 * (e 1 * (p.2.2 - fieldHeight p.1)), 0,
      e 1 * (p.2.2 - fieldHeight p.1)] := by
  simp [field, referenceField, fieldPiola_coordinates, Max.NearTangentSlabGeometry.fieldChart_symm_apply]

theorem field_using_current_inverse_coordinates (e : Fin 2 → ℝ) (p : Point) :
    fieldUsingCurrentInverse e p =
      !₂[e 0 - fieldSlope p.1 * (e 1 * (p.2.2 - currentHeight p.1)), 0,
        e 1 * (p.2.2 - currentHeight p.1)] := by
  simp [fieldUsingCurrentInverse, referenceField, fieldPiola_coordinates,
    Max.IndependentSlabGeometry.currentChart_symm_apply, Max.NearTangentSlabGeometry.fieldChart_symm_apply]

theorem field_chart (e : Fin 2 → ℝ) (p : Point) :
    field e (fieldChart p) = !₂[e 0 - fieldSlope p.1 * (e 1 * p.2.2), 0, e 1 * p.2.2] := by
  rw [field, MeasurableEquiv.symm_apply_apply]
  simp [fieldPiola_coordinates, referenceField]

theorem inverse_height_difference (p : Point) :
    (currentChart.symm p).2.2 - (fieldChart.symm p).2.2 = gap p.1 := by
  rw [Max.IndependentSlabGeometry.currentChart_symm_apply, Max.NearTangentSlabGeometry.fieldChart_symm_apply,
    ← height_gap]
  ring

theorem pairing_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, field e p⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * p.1 ^ 2 * (p.2.2 - fieldHeight p.1)) := by
  rw [field_coordinates, pairing_at_reference_height]

theorem pairing_using_current_inverse_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * p.1 ^ 2 * (p.2.2 - currentHeight p.1)) := by
  rw [field_using_current_inverse_coordinates, pairing_at_reference_height]

theorem inverse_pairing_difference (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ - ⟪current i p, field e p⟫_ℝ =
      -(3 / 2) * i 0 * e 1 * p.1 ^ 2 * gap p.1 := by
  rw [pairing_using_current_inverse_density, pairing_density, ← height_gap]
  ring

def fiberDensity (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  i 0 * (e 0 - (3 / 4) * e 1 * x ^ 2 * (1 - gap x))

def wrongFiberDensity (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  i 0 * (e 0 - (3 / 4) * e 1 * x ^ 2 * (1 + gap x))

def fullWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in intersection, ⟪current i p, field e p⟫_ℝ

private def splitPairing (i : Fin 1 → ℝ) (E : Point → Vector3) (cut : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..cut, ∫ z in currentHeight x..(1 + fieldHeight x),
    ⟪current i (x, 0, z), E (x, 0, z)⟫_ℝ) +
  ∫ x in cut..(1 : ℝ), ∫ z in fieldHeight x..(1 + currentHeight x),
    ⟪current i (x, 0, z), E (x, 0, z)⟫_ℝ

/-- The two assigned branches use oriented inner integrals at their physical endpoints. -/
def splitWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) : ℝ :=
  splitPairing i (field e) cut

def wrongSplitWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) : ℝ :=
  splitPairing i (fieldUsingCurrentInverse e) cut

private theorem integral_pairing_at_height (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x offset lo hi : ℝ) :
    (∫ z in lo..hi, i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - offset))) =
      i 0 * (e 0 - (3 / 4) * e 1 * x ^ 2 * (hi + lo - 2 * offset)) * (hi - lo) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => e 0 - (3 / 2) * e 1 * x ^ 2 * t),
    integral_affine]
  ring

private theorem split_pairing_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (E : Point → Vector3)
    (offset : ℝ → ℝ) (cut : ℝ)
    (hpair : ∀ x z : ℝ, ⟪current i (x, 0, z), E (x, 0, z)⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - offset x))) :
    splitPairing i E cut = HeightOrdering.splitWork gap
      (fun x => i 0 * (e 0 - (3 / 4) * e 1 * x ^ 2 *
        (1 + fieldHeight x + currentHeight x - 2 * offset x))) (-1) 1 cut := by
  simp_rw [splitPairing, hpair, integral_pairing_at_height i e, HeightOrdering.splitWork]
  congr 1 <;> apply intervalIntegral.integral_congr
  all_goals
    intro x _
    dsimp only
    rw [← height_gap x]
    ring

theorem split_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    splitWork i e cut = HeightOrdering.splitWork gap (fiberDensity i e) (-1) 1 cut := by
  rw [splitWork, split_pairing_eq i e (field e) fieldHeight cut (fun x z => pairing_density i e (x, 0, z))]
  have center (x : ℝ) : 1 + fieldHeight x + currentHeight x - 2 * fieldHeight x = 1 - gap x := by
    rw [← height_gap]
    ring
  simp only [center]
  rfl

theorem wrong_split_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    wrongSplitWork i e cut = HeightOrdering.splitWork gap (wrongFiberDensity i e) (-1) 1 cut := by
  rw [wrongSplitWork, split_pairing_eq i e (fieldUsingCurrentInverse e) currentHeight cut
    (fun x z => pairing_using_current_inverse_density i e (x, 0, z))]
  have center (x : ℝ) : 1 + fieldHeight x + currentHeight x - 2 * currentHeight x = 1 + gap x := by
    rw [← height_gap]
    ring
  simp only [center]
  rfl

private theorem overlap_center (x : ℝ) :
    overlapUpper x + overlapLower x - 2 * fieldHeight x = 1 - gap x := by
  rw [← height_gap]
  rcases le_total (currentHeight x) (fieldHeight x) with h | h
  · rw [overlapUpper, overlapLower, min_eq_left h, max_eq_right h]
    ring
  · rw [overlapUpper, overlapLower, min_eq_right h, max_eq_left h]
    ring

/-- The exact work integrates the same fiber mean against the actual overlap width. -/
theorem full_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    fullWork i e = HeightOrdering.exactWork gap (fiberDensity i e) (-1) 1 := by
  rw [fullWork, HeightOrdering.exactWork]
  simp_rw [pairing_density]
  rw [integral_intersection_xz (fun x z => i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - fieldHeight x)))
    (by
      unfold fieldHeight Max.IndependentSlabGeometry.fieldHeight
      fun_prop)]
  simp_rw [integral_pairing_at_height i e, overlap_width, overlap_center, fiberDensity]

end

end Max.HeightDependentMidpointGeometry

/-- info: 'Max.HeightDependentMidpointGeometry.inverse_pairing_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointGeometry.inverse_pairing_difference

/-- info: 'Max.HeightDependentMidpointGeometry.split_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointGeometry.split_work_eq

/-- info: 'Max.HeightDependentMidpointGeometry.wrong_split_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointGeometry.wrong_split_work_eq

/-- info: 'Max.HeightDependentMidpointGeometry.full_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpointGeometry.full_work_eq
