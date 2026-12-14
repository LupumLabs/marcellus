import Max.Remeshing.RemeshingJointCopy

/-! Exact rational controls for simultaneous copied rows and singular row families. -/

namespace Max.RemeshingJointCopy.Controls

open LinearMap (BilinForm)
open Module (Dual)
open PassiveFeedback (IsMetric productForm productForm_apply)
open RemeshingWriteHalo (riesz)

set_option autoImplicit false

private abbrev Plane := ℚ × ℚ

private def scalarMass : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
private def planeMass : BilinForm ℚ Plane := productForm scalarMass scalarMass

private theorem scalarMetric : IsMetric scalarMass :=
  ⟨⟨mul_comm⟩, fun _ nonzero => mul_self_pos.mpr nonzero⟩

private theorem planeMetric : IsMetric planeMass := by
  refine ⟨⟨fun x y => by simp only [planeMass, productForm_apply, scalarMetric.symm.eq x.1,
    scalarMetric.symm.eq x.2]⟩, ?_⟩
  rintro ⟨x, y⟩ nonzero
  change 0 < x * x + y * y
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => nonzero (Prod.ext hx hy)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg x) (mul_self_pos.mpr hy)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg y)

private def coordinateRows : Plane →ₗ[ℚ] Plane := LinearMap.id
private def diagonal : ℚ →ₗ[ℚ] Plane := LinearMap.id.prod LinearMap.id
private def sumRows : Dual ℚ Plane := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ

/-- Each coordinate alone can be copied with excess one. -/
theorem coordinate_rows_separately (J : Dual ℚ Plane)
    (coordinate : J = LinearMap.fst ℚ ℚ ℚ ∨ J = LinearMap.snd ℚ ℚ ℚ) :
    ∃ L : ℚ →ₗ[ℚ] Plane, J.comp L = LinearMap.id ∧
      ∀ d, planeMass (L d) (L d) ≤ 1 * scalarMass d d := by
  rcases coordinate with rfl | rfl
  · refine ⟨LinearMap.inl ℚ ℚ ℚ, LinearMap.ext fun _ => rfl, fun d => ?_⟩
    change d * d + 0 * 0 ≤ 1 * (d * d)
    simp
  · refine ⟨LinearMap.inr ℚ ℚ ℚ, LinearMap.ext fun _ => rfl, fun d => ?_⟩
    change 0 * 0 + d * d ≤ 1 * (d * d)
    simp

private theorem sum_coarse_solve (x : Plane) : planeMass (1, 1) x = sumRows (coordinateRows x) := by
  change 1 * x.1 + 1 * x.2 = x.1 + x.2
  simp only [one_mul]

private theorem sum_detail_solve (d : ℚ) : scalarMass 2 d = sumRows (diagonal d) := two_mul d

/-- The multiplier `(1, 1)` gives a strict dual refusal at the individually passing
budget. Its detail representative `2` supplies a failing detail input. -/
theorem coordinate_rows_joint_refusal :
    ¬ ∃ L : ℚ →ₗ[ℚ] Plane, coordinateRows.comp L = diagonal ∧
      ∀ d, planeMass (L d) (L d) ≤ 1 * scalarMass d d := by
  rintro ⟨L, copies, budget⟩
  have strict : (1 : ℚ) * planeMass (1, 1) (1, 1) < scalarMass 2 2 := by
    norm_num [planeMass, scalarMass, productForm_apply]
  have failed := budget_violation_of_dual_certificate planeMetric scalarMetric (by norm_num)
    sum_coarse_solve sum_detail_solve strict (LinearMap.congr_fun copies 2)
  exact failed.not_ge (budget 2)

/-- The two coordinate copies together have exact excess two. -/
theorem coordinate_rows_joint_threshold (ε : ℚ) :
    (∃ L : ℚ →ₗ[ℚ] Plane, coordinateRows.comp L = diagonal ∧
      ∀ d, planeMass (L d) (L d) ≤ ε * scalarMass d d) ↔ 2 ≤ ε := by
  constructor
  · rintro ⟨L, copies, budget⟩
    have atOne : L 1 = (1, 1) := LinearMap.congr_fun copies 1
    have bound := budget 1
    rw [atOne] at bound
    norm_num [planeMass, scalarMass, productForm_apply] at bound
    exact bound
  · intro threshold
    refine ⟨diagonal, LinearMap.ext fun _ => rfl, fun d => ?_⟩
    change d * d + d * d ≤ ε * (d * d)
    rw [← two_mul (d * d)]
    exact mul_le_mul_of_nonneg_right threshold (mul_self_nonneg d)

/-- The reproduced coarse input `(1, 1)` and detail input `2` attain squared gain three. -/
theorem coordinate_rows_joint_gain_attained :
    planeMass ((1, 1) + diagonal 2) ((1, 1) + diagonal 2) =
      3 * (planeMass (1, 1) (1, 1) + scalarMass 2 2) := by
  norm_num [planeMass, scalarMass, diagonal, productForm_apply]

private def duplicateRows : Plane →ₗ[ℚ] Plane := diagonal.comp sumRows
private def balanced : ℚ →ₗ[ℚ] Plane := (1 / 2 : ℚ) • diagonal

private theorem balanced_copies : duplicateRows.comp balanced = diagonal := by
  apply LinearMap.ext
  intro d
  change (1 / 2 * d + 1 / 2 * d, 1 / 2 * d + 1 / 2 * d) = (d, d)
  exact Prod.ext (by ring) (by ring)

private theorem balanced_stationary (d : ℚ) (k : Plane) (zero : duplicateRows k = 0) :
    planeMass (balanced d) k = 0 := by
  have pair : k.1 + k.2 = 0 := congrArg Prod.fst zero
  change (1 / 2 * d) * k.1 + (1 / 2 * d) * k.2 = 0
  rw [← mul_add, pair, mul_zero]

private theorem balanced_energy (d : ℚ) :
    planeMass (balanced d) (balanced d) = (1 / 2 : ℚ) * scalarMass d d := by
  change (1 / 2 * d) * (1 / 2 * d) + (1 / 2 * d) * (1 / 2 * d) = 1 / 2 * (d * d)
  ring

/-- Duplicating the sum row leaves a singular row family with exact excess one-half.
The balanced lift passes the primal stationarity replay. -/
theorem dependent_rows_threshold (ε : ℚ) :
    (∃ L : ℚ →ₗ[ℚ] Plane, duplicateRows.comp L = diagonal ∧
      ∀ d, planeMass (L d) (L d) ≤ ε * scalarMass d d) ↔ 1 / 2 ≤ ε := by
  constructor
  · rintro ⟨L, copies, budget⟩
    have compatible := compatible_of_lift balanced_copies
    have replay := leastLift_eq_of_stationary planeMetric duplicateRows diagonal compatible
      balanced_copies balanced_stationary
    have minimum := leastLift_optimal planeMetric duplicateRows diagonal compatible copies 1
    rw [← replay, balanced_energy] at minimum
    simpa [scalarMass] using minimum.trans (budget 1)
  · intro threshold
    refine ⟨balanced, balanced_copies, fun d => ?_⟩
    rw [balanced_energy]
    exact mul_le_mul_of_nonneg_right threshold (mul_self_nonneg d)

private theorem diagonal_pairing (y : Dual ℚ Plane) (d : ℚ) : y (diagonal d) = d * y (1, 1) := by
  have vector : diagonal d = d • ((1, 1) : Plane) := by
    apply Prod.ext <;> simp [diagonal, smul_eq_mul]
  rw [vector, map_smul, smul_eq_mul]

/-- At the threshold the two dual quadratic forms agree, including on the relation
between the duplicate rows. -/
theorem dependent_rows_dual_threshold (y : Dual ℚ Plane) :
    scalarMass (riesz scalarMetric (y.comp diagonal)) (riesz scalarMetric (y.comp diagonal)) =
      (1 / 2 : ℚ) * planeMass (riesz planeMetric (y.comp duplicateRows))
        (riesz planeMetric (y.comp duplicateRows)) := by
  let a := y (1, 1)
  have coarse (x : Plane) : planeMass (a, a) x = (y.comp duplicateRows) x := by
    change a * x.1 + a * x.2 = y (diagonal (x.1 + x.2))
    rw [diagonal_pairing]
    change a * x.1 + a * x.2 = (x.1 + x.2) * a
    ring
  have detail (d : ℚ) : scalarMass a d = (y.comp diagonal) d := by
    change a * d = y (diagonal d)
    rw [diagonal_pairing]
    exact mul_comm a d
  rw [riesz_eq_of_pairing scalarMetric _ detail, riesz_eq_of_pairing planeMetric _ coarse]
  change a * a = 1 / 2 * (a * a + a * a)
  ring

private def differenceRows : Dual ℚ Plane := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ

/-- Requiring different values for the duplicate rows has no feasible lift. The
multiplier `(1, -1)` witnesses the inconsistent row relation. -/
theorem dependent_rows_incompatible_control :
    ¬ ∃ L : ℚ →ₗ[ℚ] Plane, duplicateRows.comp L = LinearMap.inl ℚ ℚ ℚ := by
  rintro ⟨L, copies⟩
  have relation : differenceRows.comp duplicateRows = 0 := LinearMap.ext fun x =>
    sub_self (x.1 + x.2)
  have inconsistency := (compatible_iff_row_relations duplicateRows (LinearMap.inl ℚ ℚ ℚ)).mp
    (compatible_of_lift copies) differenceRows relation
  have atOne : (1 : ℚ) - 0 = 0 := LinearMap.congr_fun inconsistency 1
  norm_num at atOne

/-- An empty exterior has zero discrepancy and the zero lift passes every nonnegative budget. -/
theorem empty_rows_control (ε : ℚ) (nonnegative : 0 ≤ ε) :
    ∃ L : ℚ →ₗ[ℚ] Plane, (0 : Plane →ₗ[ℚ] (Fin 0 → ℚ)).comp L = 0 ∧
      ∀ d, planeMass (L d) (L d) ≤ ε * scalarMass d d := by
  refine ⟨0, LinearMap.zero_comp 0, fun d => ?_⟩
  rw [LinearMap.zero_apply, BilinForm.zero_left]
  exact mul_nonneg nonnegative (mul_self_nonneg d)

end Max.RemeshingJointCopy.Controls

/-- info: 'Max.RemeshingJointCopy.Controls.coordinate_rows_separately' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.coordinate_rows_separately

/-- info: 'Max.RemeshingJointCopy.Controls.coordinate_rows_joint_refusal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.coordinate_rows_joint_refusal

/-- info: 'Max.RemeshingJointCopy.Controls.coordinate_rows_joint_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.coordinate_rows_joint_threshold

/-- info: 'Max.RemeshingJointCopy.Controls.coordinate_rows_joint_gain_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.coordinate_rows_joint_gain_attained

/-- info: 'Max.RemeshingJointCopy.Controls.dependent_rows_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.dependent_rows_threshold

/-- info: 'Max.RemeshingJointCopy.Controls.dependent_rows_dual_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.dependent_rows_dual_threshold

/-- info: 'Max.RemeshingJointCopy.Controls.dependent_rows_incompatible_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.dependent_rows_incompatible_control

/-- info: 'Max.RemeshingJointCopy.Controls.empty_rows_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingJointCopy.Controls.empty_rows_control
