import Max.Frontiers.QuadraticHeightMidpoint

/-! Using the current inverse in the quadratic reference field changes the
stored split work, even with the field Jacobian and both owners fixed. -/

namespace Max.QuadraticHeightReplayInverse

open Matrix MeasureTheory Max.MixedPairing
open Max.IndependentSlabGeometry (Point Vector3 current currentChart currentHeight fieldSlope
  fieldPiola fieldPiola_coordinates)
open Max.NearTangentSlabGeometry (gap delta fieldChart fieldHeight height_gap)
open Max.QuadraticHeightMidpointGeometry (referenceField leftFiber rightFiber left_fiber_eq
  right_fiber_eq splitWork fullWork)
open Max.HeightDependentMidpointGeometry (fiberDensity wrongFiberDensity)
open Max.NearTangentSlabMidpoint (midpointCut)
open Max.NearTangentSlabBounds (currentMetric)
open Max.QuadraticHeightMidpointMetrics (volumeMetric)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The covariant Piola map still uses the field chart's derivative. Only the
reference point passed to the quadratic basis uses the other parent. -/
def fieldUsingCurrentInverse (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  fieldPiola (fieldSlope (fieldChart.symm p).1) (referenceField e (currentChart.symm p))

private theorem wrong_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * p.1^2 * (p.2.2 - currentHeight p.1)^2) := by
  simp only [fieldUsingCurrentInverse, referenceField, fieldPiola_coordinates,
    NearTangentSlabGeometry.fieldChart_symm_apply, IndependentSlabGeometry.currentChart_symm_apply]
  exact HeightDependentSlabGeometry.pairing_at_reference_height i e p _

private def wrongFiber (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x lo hi : ℝ) : ℝ :=
  ∫ z in lo..hi, ⟪current i (x, 1 / 2, z), fieldUsingCurrentInverse e (x, 1 / 2, z)⟫_ℝ

def wrongSplitWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..cut, wrongFiber i e x (currentHeight x) (1 + fieldHeight x)) +
    ∫ x in cut..(1 : ℝ), wrongFiber i e x (fieldHeight x) (1 + currentHeight x)

private theorem wrong_fiber_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x lo hi : ℝ) :
    wrongFiber i e x lo hi = i 0 * (e 0 * (hi - lo) - e 1 * x^2 *
      ((hi - currentHeight x)^3 - (lo - currentHeight x)^3) / 2) := by
  simp only [wrongFiber, wrong_density, intervalIntegral.integral_const_mul]
  have constant : IntervalIntegrable (fun _ : ℝ => e 0) volume lo hi :=
    continuous_const.intervalIntegrable lo hi
  have quadratic : Continuous (fun z : ℝ => (3 / 2) * e 1 * x^2 * (z - currentHeight x)^2) := by fun_prop
  rw [intervalIntegral.integral_sub constant (quadratic.intervalIntegrable lo hi),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^2), integral_pow]
  ring

private theorem integral_change {wrong correct a b : ℝ → ℝ} (lo hi : ℝ)
    (h : ∀ x, wrong x = correct x + (a x - b x)) (hc : Continuous correct)
    (ha : Continuous a) (hb : Continuous b) :
    (∫ x in lo..hi, wrong x) = (∫ x in lo..hi, correct x) +
      ((∫ x in lo..hi, a x) - ∫ x in lo..hi, b x) := by
  simp_rw [h]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) ((ha.sub hb).intervalIntegrable _ _),
    intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]

/-- On both branches the reference height has mean `(1 - gap x) / 2`.
Substituting the current height therefore changes its integrated square by
the same amount as it changes the integrated linear height. -/
theorem inverse_split_difference (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    wrongSplitWork i e cut - splitWork i e cut =
      i 0 * e 1 * (delta / 2 - cut^9 / 12 + delta * cut^6 / 2 - delta^2 * cut^3) := by
  have left (x : ℝ) : wrongFiber i e x (currentHeight x) (1 + fieldHeight x) =
      leftFiber i e x + (wrongFiberDensity i e x * (1 + gap x) - fiberDensity i e x * (1 + gap x)) := by
    rw [wrong_fiber_eq, left_fiber_eq, wrongFiberDensity, fiberDensity, ← height_gap]
    ring
  have right (x : ℝ) : wrongFiber i e x (fieldHeight x) (1 + currentHeight x) =
      rightFiber i e x + (wrongFiberDensity i e x * (1 - gap x) - fiberDensity i e x * (1 - gap x)) := by
    rw [wrong_fiber_eq, right_fiber_eq, wrongFiberDensity, fiberDensity, ← height_gap]
    ring
  have changedLeft := integral_change (-1) cut left (by rw [funext (left_fiber_eq i e)]; unfold gap; fun_prop)
    (by unfold wrongFiberDensity gap; fun_prop) (by unfold fiberDensity gap; fun_prop)
  have changedRight := integral_change cut 1 right (by rw [funext (right_fiber_eq i e)]; unfold gap; fun_prop)
    (by unfold wrongFiberDensity gap; fun_prop) (by unfold fiberDensity gap; fun_prop)
  have linear := HeightDependentMidpoint.inverse_split_difference i e cut
  rw [HeightDependentMidpointGeometry.wrong_split_work_eq, HeightDependentMidpointGeometry.split_work_eq,
    HeightOrdering.splitWork, HeightOrdering.splitWork] at linear
  unfold wrongSplitWork splitWork
  rw [changedLeft, changedRight]
  linarith only [linear]

def wrongRow : Matrix (Fin 1) (Fin 2) ℝ :=
  HeightDependentMidpoint.decodeRow 7605903601369376408980219232256#i128
    13310330729071602904822519431168#i128 (-1822242297649167764983257942737)#i128

/-- The submitted inverse-only mutation is the exact quadratic split action
of the substituted physical reconstruction on the same two branches. -/
theorem wrong_row_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed wrongRow i e = wrongSplitWork i e midpointCut := by
  have changeInWork := inverse_split_difference i e midpointCut
  rw [QuadraticHeightMidpoint.split_work_moments] at changeInWork
  have d : (7605903601369376408980219232256#i128 : Aeneas.Std.I128).val = 7605903601369376408980219232256 := rfl
  have a : (13310330729071602904822519431168#i128 : Aeneas.Std.I128).val = 13310330729071602904822519431168 := rfl
  have b : ((-1822242297649167764983257942737)#i128 : Aeneas.Std.I128).val = -1822242297649167764983257942737 := rfl
  rw [wrongRow, HeightDependentMidpoint.decodeRow, d, a, b]
  norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_two, HeightDependentMidpoint.firstMoment,
    QuadraticHeightMidpoint.secondMoment, midpointCut, delta] at changeInWork ⊢
  linarith only [changeInWork]

/-- On the unit second mode the corrupted row exceeds the physical work budget. -/
theorem wrong_inverse_budget_rejected :
    (1 / 2^26 : ℝ)^2 * energy currentMetric ![1] * energy volumeMetric ![0, 1] <
      (mixed wrongRow ![1] ![0, 1] - fullWork ![1] ![0, 1])^2 := by
  have changed := inverse_split_difference ![1] ![0, 1] midpointCut
  have correct := QuadraticHeightMidpoint.midpoint_residual_abs_le ![1] ![0, 1]
  rw [QuadraticHeightMidpoint.midpoint_row_action] at correct
  norm_num [midpointCut, delta] at changed correct
  rw [wrong_row_action]
  have large : (1 / 2^21 : ℝ) < wrongSplitWork ![1] ![0, 1] midpointCut - fullWork ![1] ![0, 1] := by
    unfold midpointCut
    linarith only [changed, (abs_le.mp correct).1]
  refine lt_trans ?_ ((sq_lt_sq₀ (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2^21).trans large.le)).mpr large)
  norm_num [IndependentSlabMetrics.current_metric_eq, QuadraticHeightMidpointMetrics.volume_metric_eq]

end

end Max.QuadraticHeightReplayInverse

/-- info: 'Max.QuadraticHeightReplayInverse.wrong_row_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplayInverse.wrong_row_action

/-- info: 'Max.QuadraticHeightReplayInverse.wrong_inverse_budget_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplayInverse.wrong_inverse_budget_rejected
