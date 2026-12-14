import Max.Arithmetic.HeightDependentSlabGeometry
import Max.Arithmetic.HeightOrdering
import Max.Remeshing.NearTangentSlabGeometry

/-! Quadratic reference-height work on the shifted slab charts. Exact fiber
integration separates a common term from the term affected by branch order. -/

namespace Max.QuadraticHeightMidpointGeometry

open MeasureTheory Matrix
open Max.IndependentSlabGeometry (Point Vector3 current currentHeight fieldSlope fieldPiola
  fieldPiola_coordinates)
open Max.HeightDependentSlabGeometry (pairing_at_reference_height)
open Max.NearTangentSlabGeometry (gap gap_continuous fieldChart fieldHeight height_gap intersection
  overlapLower overlapUpper integral_intersection_xz)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def referenceField (e : Fin 2 → ℝ) (p : Point) : Vector3 := !₂[e 0, 0, e 1 * p.2.2 ^ 2]

def field (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fieldPiola (fieldSlope q.1) (referenceField e q)

theorem field_coordinates (e : Fin 2 → ℝ) (p : Point) :
    field e p = !₂[e 0 - fieldSlope p.1 * (e 1 * (p.2.2 - fieldHeight p.1) ^ 2), 0,
      e 1 * (p.2.2 - fieldHeight p.1) ^ 2] := by
  simp [field, referenceField, fieldPiola_coordinates, Max.NearTangentSlabGeometry.fieldChart_symm_apply]

theorem field_chart (e : Fin 2 → ℝ) (p : Point) :
    field e (fieldChart p) = !₂[e 0 - fieldSlope p.1 * (e 1 * p.2.2 ^ 2), 0, e 1 * p.2.2 ^ 2] := by
  rw [field, MeasurableEquiv.symm_apply_apply]
  simp [fieldPiola_coordinates, referenceField]

theorem pairing_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, field e p⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * p.1 ^ 2 * (p.2.2 - fieldHeight p.1) ^ 2) := by
  rw [field_coordinates, pairing_at_reference_height]

/-- In the field reference height this formal branch integrates from `-gap x` to `1`. -/
def leftFiber (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  ∫ z in currentHeight x..(1 + fieldHeight x), ⟪current i (x, 1 / 2, z), field e (x, 1 / 2, z)⟫_ℝ

/-- In the field reference height this formal branch integrates from `0` to `1 - gap x`. -/
def rightFiber (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  ∫ z in fieldHeight x..(1 + currentHeight x), ⟪current i (x, 1 / 2, z), field e (x, 1 / 2, z)⟫_ℝ

private theorem integral_pairing (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x lo hi : ℝ) :
    (∫ z in lo..hi, i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - fieldHeight x) ^ 2)) =
      i 0 * (e 0 * (hi - lo) -
        e 1 * x ^ 2 * ((hi - fieldHeight x) ^ 3 - (lo - fieldHeight x) ^ 3) / 2) := by
  let l := lo - fieldHeight x
  let r := hi - fieldHeight x
  have constant : IntervalIntegrable (fun _ : ℝ => e 0) volume l r :=
    continuous_const.intervalIntegrable l r
  have quadratic : IntervalIntegrable (fun t : ℝ => (3 / 2) * e 1 * x ^ 2 * t ^ 2) volume l r :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable l r
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => e 0 - (3 / 2) * e 1 * x ^ 2 * t ^ 2),
    intervalIntegral.integral_sub constant quadratic, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  dsimp [l, r]
  ring

theorem left_fiber_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    leftFiber i e x = i 0 * (e 0 * (1 + gap x) - e 1 * x ^ 2 * (1 + gap x ^ 3) / 2) := by
  simp_rw [leftFiber, pairing_density, integral_pairing i e]
  rw [← height_gap]
  ring

theorem right_fiber_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    rightFiber i e x = i 0 * (e 0 * (1 - gap x) - e 1 * x ^ 2 * (1 - gap x) ^ 3 / 2) := by
  simp_rw [rightFiber, pairing_density, integral_pairing i e]
  rw [← height_gap]
  ring

def jumpDensity (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (1 / 2 - gap x / 2 + gap x ^ 2 / 3))

def commonDensity (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  i 0 * e 1 * x ^ 2 * (1 - gap x ^ 2) / 4

theorem jump_density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : Continuous (jumpDensity i e) := by
  unfold jumpDensity gap
  fun_prop

private theorem common_density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    Continuous (commonDensity i e) := by
  unfold commonDensity gap
  fun_prop

theorem left_fiber_decomposition (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    leftFiber i e x = commonDensity i e x + jumpDensity i e x * (1 + gap x) := by
  rw [left_fiber_eq, commonDensity, jumpDensity]
  ring

theorem right_fiber_decomposition (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    rightFiber i e x = commonDensity i e x + jumpDensity i e x * (1 - gap x) := by
  rw [right_fiber_eq, commonDensity, jumpDensity]
  ring

def fullWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in intersection, ⟪current i p, field e p⟫_ℝ

def splitWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..cut, leftFiber i e x) + ∫ x in cut..(1 : ℝ), rightFiber i e x

private theorem overlap_fiber_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    (∫ z in overlapLower x..overlapUpper x,
      i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - fieldHeight x) ^ 2)) =
      commonDensity i e x + jumpDensity i e x * (1 - |gap x|) := by
  rcases le_total (fieldHeight x) (currentHeight x) with left | right
  · have nonpositive : gap x ≤ 0 := (height_gap x) ▸ sub_nonpos.mpr left
    rw [overlapLower, overlapUpper, max_eq_left left, min_eq_right left, abs_of_nonpos nonpositive,
      sub_neg_eq_add]
    simpa only [leftFiber, pairing_density] using left_fiber_decomposition i e x
  · have nonnegative : 0 ≤ gap x := (height_gap x) ▸ sub_nonneg.mpr right
    rw [overlapLower, overlapUpper, max_eq_right right, min_eq_left right, abs_of_nonneg nonnegative]
    simpa only [rightFiber, pairing_density] using right_fiber_decomposition i e x

/-- The common fiber term integrates over the full overlap independently of the crossing. -/
theorem full_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    fullWork i e = (∫ x in (-1 : ℝ)..1, commonDensity i e x) +
      HeightOrdering.exactWork gap (jumpDensity i e) (-1) 1 := by
  rw [fullWork, HeightOrdering.exactWork]
  simp_rw [pairing_density]
  rw [integral_intersection_xz
    (fun x z => i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - fieldHeight x) ^ 2))
    (by
      unfold fieldHeight Max.IndependentSlabGeometry.fieldHeight
      fun_prop)]
  simp_rw [overlap_fiber_eq]
  have weighted : Continuous (fun x => jumpDensity i e x * (1 - |gap x|)) :=
    (jump_density_continuous i e).mul (continuous_const.sub gap_continuous.abs)
  exact intervalIntegral.integral_add ((common_density_continuous i e).intervalIntegrable (-1) 1)
    (weighted.intervalIntegrable (-1) 1)

theorem split_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    splitWork i e cut = (∫ x in (-1 : ℝ)..1, commonDensity i e x) +
      HeightOrdering.splitWork gap (jumpDensity i e) (-1) 1 cut := by
  have common := common_density_continuous i e
  have left : Continuous (fun x => jumpDensity i e x * (1 + gap x)) :=
    (jump_density_continuous i e).mul (continuous_const.add gap_continuous)
  have right : Continuous (fun x => jumpDensity i e x * (1 - gap x)) :=
    (jump_density_continuous i e).mul (continuous_const.sub gap_continuous)
  simp_rw [splitWork, left_fiber_decomposition, right_fiber_decomposition, HeightOrdering.splitWork]
  rw [intervalIntegral.integral_add (common.intervalIntegrable (-1) cut) (left.intervalIntegrable (-1) cut),
    intervalIntegral.integral_add (common.intervalIntegrable cut 1) (right.intervalIntegrable cut 1),
    ← intervalIntegral.integral_add_adjacent_intervals (common.intervalIntegrable (-1) cut)
      (common.intervalIntegrable cut 1)]
  ring

private def midpointPairing (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  let p : Point := (x, 1 / 2, fieldHeight x + (1 - gap x) / 2)
  ⟪current i p, field e p⟫_ℝ

private theorem midpoint_pairing_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    midpointPairing i e x = i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * ((1 - gap x) / 2) ^ 2) := by
  rw [midpointPairing, pairing_density]
  dsimp only
  ring

def sampledLeftFiber (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  (1 + gap x) * midpointPairing i e x

def sampledRightFiber (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  (1 - gap x) * midpointPairing i e x

def sampledSplitWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..cut, sampledLeftFiber i e x) + ∫ x in cut..(1 : ℝ), sampledRightFiber i e x

theorem sampled_left_fiber_defect (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    sampledLeftFiber i e x - leftFiber i e x = i 0 * e 1 * x ^ 2 * (1 + gap x) ^ 3 / 8 := by
  rw [sampledLeftFiber, midpoint_pairing_eq, left_fiber_eq]
  ring

theorem sampled_right_fiber_defect (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    sampledRightFiber i e x - rightFiber i e x = i 0 * e 1 * x ^ 2 * (1 - gap x) ^ 3 / 8 := by
  rw [sampledRightFiber, midpoint_pairing_eq, right_fiber_eq]
  ring

/-- The variance of the reference height contributes a cubic-width defect on each branch. -/
theorem sampled_split_defect (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    sampledSplitWork i e cut - splitWork i e cut =
      (∫ x in (-1 : ℝ)..cut, i 0 * e 1 * x ^ 2 * (1 + gap x) ^ 3 / 8) +
      ∫ x in cut..(1 : ℝ), i 0 * e 1 * x ^ 2 * (1 - gap x) ^ 3 / 8 := by
  have midpoint : Continuous (midpointPairing i e) := by
    rw [funext (midpoint_pairing_eq i e)]
    unfold gap
    fun_prop
  have sampledLeft : Continuous (sampledLeftFiber i e) := (continuous_const.add gap_continuous).mul midpoint
  have sampledRight : Continuous (sampledRightFiber i e) := (continuous_const.sub gap_continuous).mul midpoint
  have left : Continuous (leftFiber i e) := by
    rw [funext (left_fiber_eq i e)]
    unfold gap
    fun_prop
  have right : Continuous (rightFiber i e) := by
    rw [funext (right_fiber_eq i e)]
    unfold gap
    fun_prop
  rw [sampledSplitWork, splitWork]
  calc
    _ = ((∫ x in (-1 : ℝ)..cut, sampledLeftFiber i e x) - ∫ x in (-1 : ℝ)..cut, leftFiber i e x) +
        ((∫ x in cut..(1 : ℝ), sampledRightFiber i e x) - ∫ x in cut..(1 : ℝ), rightFiber i e x) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_sub (sampledLeft.intervalIntegrable (-1) cut)
          (left.intervalIntegrable (-1) cut),
        ← intervalIntegral.integral_sub (sampledRight.intervalIntegrable cut 1)
          (right.intervalIntegrable cut 1)]
      simp_rw [sampled_left_fiber_defect, sampled_right_fiber_defect]

end

end Max.QuadraticHeightMidpointGeometry

/-- info: 'Max.QuadraticHeightMidpointGeometry.full_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointGeometry.full_work_eq

/-- info: 'Max.QuadraticHeightMidpointGeometry.split_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointGeometry.split_work_eq

/-- info: 'Max.QuadraticHeightMidpointGeometry.sampled_split_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointGeometry.sampled_split_defect
