import Max.Remeshing.IndependentSlabGeometry

/-! Exact physical moments and squared error bounds for independently mapped slabs. -/

namespace Max.IndependentSlabMetrics

open Matrix MeasureTheory Max.MixedPairing Max.MaskedPairing Max.IndependentSlabGeometry
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

def leftRow : Matrix (Fin 1) (Fin 2) ℝ := !![294 / 336, -36 / 336]

def rightRow : Matrix (Fin 1) (Fin 2) ℝ := !![294 / 336, -216 / 336]

def reference : Matrix (Fin 1) (Fin 2) ℝ := leftRow + rightRow

def residual : Matrix (Fin 1) (Fin 2) ℝ := -rightRow

def currentMetric : Matrix (Fin 1) (Fin 1) ℝ := !![14 / 3]

def volumeMetric : Matrix (Fin 2) (Fin 2) ℝ := !![2, -7 / 3; -7 / 3, 1394 / 105]

def fieldMetric : Matrix (Fin 2) (Fin 2) ℝ := !![2, -7 / 3; -7 / 3, 1394 / 105 + 2]

def restrictedCurrentMetric : Matrix (Fin 1) (Fin 1) ℝ := !![15 / 8]

def restrictedFieldMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  !![7 / 8, -68 / 35; -68 / 35, 62563 / 6720]

theorem left_residual : leftRow - reference = residual := by
  unfold reference residual
  abel

private theorem symmetric_energy (d₀ cross d₁ : ℝ) (e : Fin 2 → ℝ) :
    energy (!![d₀, cross; cross, d₁] : Matrix (Fin 2) (Fin 2) ℝ) e =
      d₀ * (e 0)^2 + 2 * cross * e 0 * e 1 + d₁ * (e 1)^2 := by
  simp [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring


private theorem row_action (a b : ℝ) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (!![a, b] : Matrix (Fin 1) (Fin 2) ℝ) i e = i 0 * (a * e 0 + b * e 1) := by
  simp [mixed, dotProduct, mulVec, Fin.sum_univ_two]

theorem left_coordinates (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed leftRow i e = i 0 * ((7 / 8) * e 0 - (3 / 28) * e 1) := by
  rw [leftRow, row_action]
  ring

theorem right_coordinates (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed rightRow i e = i 0 * ((7 / 8) * e 0 - (9 / 14) * e 1) := by
  rw [rightRow, row_action]
  ring

theorem reference_coordinates (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed reference i e = i 0 * ((7 / 4) * e 0 - (3 / 4) * e 1) := by
  simp only [reference, mixed, add_mulVec, dotProduct_add]
  change mixed leftRow i e + mixed rightRow i e = _
  rw [left_coordinates, right_coordinates]
  ring

theorem residual_coordinates (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed residual i e = i 0 * (-(7 / 8) * e 0 + (9 / 14) * e 1) := by
  simp only [residual, mixed, neg_mulVec, dotProduct_neg]
  change -mixed rightRow i e = _
  rw [right_coordinates]
  ring

theorem current_metric_eq (i : Fin 1 → ℝ) : energy currentMetric i = (14 / 3) * (i 0)^2 := by
  simp [currentMetric, mixed, dotProduct, mulVec]
  ring

theorem volume_metric_eq (e : Fin 2 → ℝ) :
    energy volumeMetric e = 2 * (e 0)^2 - (14 / 3) * e 0 * e 1 + (1394 / 105) * (e 1)^2 := by
  rw [volumeMetric, symmetric_energy]
  ring

theorem field_metric_eq (e : Fin 2 → ℝ) :
    energy fieldMetric e = 2 * (e 0)^2 - (14 / 3) * e 0 * e 1 + (1604 / 105) * (e 1)^2 := by
  rw [fieldMetric, symmetric_energy]
  ring

theorem current_metric_positive {i : Fin 1 → ℝ} (nonzero : i ≠ 0) : 0 < energy currentMetric i := by
  have component : i 0 ≠ 0 := by
    intro h
    apply nonzero
    funext k
    fin_cases k
    exact h
  rw [current_metric_eq]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero component)

private theorem shifted_square_positive (e : Fin 2 → ℝ) (nonzero : e ≠ 0)
    (a c shift : ℝ) (aPos : 0 < a) (cPos : 0 < c) :
    0 < a * (e 0 - shift * e 1)^2 + c * (e 1)^2 := by
  by_cases zero : e 1 = 0
  · have first : e 0 ≠ 0 := by
      intro h
      apply nonzero
      funext k
      fin_cases k <;> simp [h, zero]
    simpa [zero] using mul_pos aPos (sq_pos_of_ne_zero first)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg aPos.le (sq_nonneg _))
      (mul_pos cPos (sq_pos_of_ne_zero zero))

theorem volume_metric_positive {e : Fin 2 → ℝ} (nonzero : e ≠ 0) : 0 < energy volumeMetric e := by
  have completed : energy volumeMetric e =
      2 * (e 0 - (7 / 6) * e 1)^2 + (6649 / 630) * (e 1)^2 := by
    rw [volume_metric_eq]
    ring
  rw [completed]
  exact shifted_square_positive e nonzero _ _ _ (by norm_num) (by norm_num)

theorem field_metric_positive {e : Fin 2 → ℝ} (nonzero : e ≠ 0) : 0 < energy fieldMetric e := by
  have completed : energy fieldMetric e =
      2 * (e 0 - (7 / 6) * e 1)^2 + (7909 / 630) * (e 1)^2 := by
    rw [field_metric_eq]
    ring
  rw [completed]
  exact shifted_square_positive e nonzero _ _ _ (by norm_num) (by norm_num)

/-- The omitted right contribution is the entire signed residual of the left-only rule. -/
theorem volume_mask_bound : UniformBound residual currentMetric volumeMetric
    (1770939 / 20851264) := by
  intro i e
  rw [residual_coordinates, current_metric_eq, volume_metric_eq]
  have slack : (1770939 / 20851264 : ℝ) * ((14 / 3) * (i 0)^2) *
      (2 * (e 0)^2 - (14 / 3) * e 0 * e 1 + (1394 / 105) * (e 1)^2) -
      (i 0 * (-(7 / 8) * e 0 + (9 / 14) * e 1))^2 =
        (i 0 * (635 * e 0 - 8498 * e 1))^2 / 14893760 := by
    ring
  exact sub_nonneg.mp (slack.symm ▸ (div_nonneg (sq_nonneg _) (by norm_num)))

theorem graph_mask_bound : UniformBound residual currentMetric fieldMetric
    (1047537 / 12401312) := by
  intro i e
  rw [residual_coordinates, current_metric_eq, field_metric_eq]
  have slack : (1047537 / 12401312 : ℝ) * ((14 / 3) * (i 0)^2) *
      (2 * (e 0)^2 - (14 / 3) * e 0 * e 1 + (1604 / 105) * (e 1)^2) -
      (i 0 * (-(7 / 8) * e 0 + (9 / 14) * e 1))^2 =
        (i 0 * (635 * e 0 - 9968 * e 1))^2 / 17716160 := by
    ring
  exact sub_nonneg.mp (slack.symm ▸ (div_nonneg (sq_nonneg _) (by norm_num)))

theorem volume_sharp :
    (mixed residual ![1] ![8498, 635])^2 =
      (1770939 / 20851264 : ℝ) * energy currentMetric ![1] * energy volumeMetric ![8498, 635] := by
  norm_num [residual_coordinates, current_metric_eq, volume_metric_eq]

theorem graph_sharp :
    (mixed residual ![1] ![9968, 635])^2 =
      (1047537 / 12401312 : ℝ) * energy currentMetric ![1] * energy fieldMetric ![9968, 635] := by
  norm_num [residual_coordinates, current_metric_eq, field_metric_eq]

theorem volume_optimal {boundSq : ℝ} (checked : UniformBound residual currentMetric volumeMetric boundSq) :
    1770939 / 20851264 ≤ boundSq := by
  apply le_of_mul_le_mul_right _ (show 0 < energy currentMetric ![1] *
    energy volumeMetric ![8498, 635] by norm_num [current_metric_eq, volume_metric_eq])
  simpa only [volume_sharp, mul_assoc] using checked ![1] ![8498, 635]

theorem graph_optimal {boundSq : ℝ} (checked : UniformBound residual currentMetric fieldMetric boundSq) :
    1047537 / 12401312 ≤ boundSq := by
  apply le_of_mul_le_mul_right _ (show 0 < energy currentMetric ![1] *
    energy fieldMetric ![9968, 635] by norm_num [current_metric_eq, field_metric_eq])
  simpa only [graph_sharp, mul_assoc] using checked ![1] ![9968, 635]

private theorem vector_norm_sq (x y z : ℝ) : ‖!₂[x, y, z]‖^2 = x^2 + y^2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- A one-dimensional monomial moment on the physical x interval. -/
def powerMoment (n : ℕ) (c d : ℝ) : ℝ :=
  (d^(n + 1) - c^(n + 1)) / ((n : ℝ) + 1)

private def moment (n : ℕ) (c d w : ℝ) : ℝ :=
  powerMoment n c d + w * powerMoment (n + 3) c d

private theorem integrate_monomial (n : ℕ) (c d w : ℝ) :
    (∫ x in c..d, x^n * (1 + w * x^3)) = moment n c d w := by
  have expanded : (fun x : ℝ => x^n * (1 + w * x^3)) = fun x => x^n + w * x^(n + 3) := by
    funext x
    rw [pow_add]
    ring
  have base : IntervalIntegrable (fun x : ℝ => x^n) volume c d :=
    (continuous_id.pow n).intervalIntegrable c d
  have cubic : IntervalIntegrable (fun x : ℝ => w * x^(n + 3)) volume c d :=
    (continuous_const.mul (continuous_id.pow (n + 3))).intervalIntegrable c d
  rw [expanded, intervalIntegral.integral_add base cubic, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  rfl

private theorem integrate_coefficients {n : ℕ} (coeff : Fin n → ℝ) (c d w : ℝ) :
    (∫ x in c..d, (∑ k : Fin n, coeff k * x^k.val) * (1 + w * x^3)) =
      ∑ k : Fin n, coeff k * moment k.val c d w := by
  have terms (k : Fin n) : IntervalIntegrable
      (fun x : ℝ => coeff k * x^k.val * (1 + w * x^3)) volume c d := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun k _ => terms k)]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, integrate_monomial]

/-- The current energy density in physical x coordinates. -/
def currentDensity (i : Fin 1 → ℝ) (x : ℝ) : ℝ := ‖!₂[i 0, 0, 2 * x * i 0]‖^2

/-- The field volume energy density in physical x coordinates. -/
def fieldDensity (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  ‖!₂[e 0 - e 1 * (1 + x) * (2 * x + 3 * x^2 / 2), 0, e 1 * (1 + x)]‖^2

private def pairingDensity (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  i 0 * (e 0 - (3 / 2) * e 1 * (x^2 + x^3))

private def currentCoeffs (i : Fin 1 → ℝ) : Fin 3 → ℝ := ![(i 0)^2, 0, 4 * (i 0)^2]

private def fieldCoeffs (e : Fin 2 → ℝ) : Fin 7 → ℝ :=
  let a := e 0
  let b := e 1
  ![a^2 + b^2, -4*a*b + 2*b^2, -7*a*b + 5*b^2, -3*a*b + 14*b^2,
    (73 / 4) * b^2, (21 / 2) * b^2, (9 / 4) * b^2]

private def pairingCoeffs (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![i 0 * e 0, 0, -(3 / 2) * i 0 * e 1, -(3 / 2) * i 0 * e 1]

private theorem current_polynomial (i : Fin 1 → ℝ) (x : ℝ) :
    currentDensity i x = ∑ k : Fin 3, currentCoeffs i k * x^k.val := by
  rw [currentDensity, vector_norm_sq]
  norm_num [currentCoeffs, Fin.sum_univ_succ]
  ring

private theorem field_polynomial (e : Fin 2 → ℝ) (x : ℝ) :
    fieldDensity e x = ∑ k : Fin 7, fieldCoeffs e k * x^k.val := by
  rw [fieldDensity, vector_norm_sq]
  norm_num [fieldCoeffs, Fin.sum_univ_succ]
  ring

private theorem pairing_polynomial (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x : ℝ) :
    pairingDensity i e x = ∑ k : Fin 4, pairingCoeffs i e k * x^k.val := by
  norm_num [pairingDensity, pairingCoeffs, Fin.sum_univ_succ]
  ring

theorem current_density_continuous (i : Fin 1 → ℝ) : Continuous (currentDensity i) := by
  unfold currentDensity
  simp only [vector_norm_sq]
  fun_prop

theorem field_density_continuous (e : Fin 2 → ℝ) : Continuous (fieldDensity e) := by
  unfold fieldDensity
  simp only [vector_norm_sq]
  fun_prop

private theorem pairing_density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    Continuous (pairingDensity i e) := by
  unfold pairingDensity
  fun_prop

private theorem left_weight (x : ℝ) : 1 + x^3/2 = 1 + (1/2) * x^3 := by ring

private theorem right_weight (x : ℝ) : 1 - x^3/2 = 1 + (-1/2) * x^3 := by ring

private theorem integrate_unweighted {n : ℕ} (coeff : Fin n → ℝ) (c d : ℝ) :
    (∫ x in c..d, ∑ k : Fin n, coeff k * x^k.val) =
      ∑ k : Fin n, coeff k * powerMoment k.val c d := by
  simpa only [moment, zero_mul, add_zero, mul_one] using integrate_coefficients coeff c d 0

theorem integral_current_density (i : Fin 1 → ℝ) (c d : ℝ) :
    (∫ x in c..d, currentDensity i x) =
      (powerMoment 0 c d + 4 * powerMoment 2 c d) * (i 0)^2 := by
  simp_rw [current_polynomial]
  rw [integrate_unweighted]
  norm_num [currentCoeffs, Fin.sum_univ_succ]
  ring

theorem integral_field_density (e : Fin 2 → ℝ) (c d : ℝ) :
    (∫ x in c..d, fieldDensity e x) =
      powerMoment 0 c d * (e 0)^2 -
      (4 * powerMoment 1 c d + 7 * powerMoment 2 c d + 3 * powerMoment 3 c d) * e 0 * e 1 +
      (powerMoment 0 c d + 2 * powerMoment 1 c d + 5 * powerMoment 2 c d +
        14 * powerMoment 3 c d + (73 / 4) * powerMoment 4 c d + (21 / 2) * powerMoment 5 c d +
        (9 / 4) * powerMoment 6 c d) * (e 1)^2 := by
  simp_rw [field_polynomial]
  rw [integrate_unweighted]
  norm_num [fieldCoeffs, Fin.sum_univ_succ]
  ring

theorem left_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed leftRow i e = ∫ p in intersectionLeft, ⟪current i p, field e p⟫_ℝ := by
  rw [left_coordinates]
  simp_rw [pairing_density]
  change _ = (∫ p in intersectionLeft, pairingDensity i e p.1)
  rw [integral_intersection_left _ (pairing_density_continuous i e)]
  simp_rw [left_weight, pairing_polynomial]
  rw [integrate_coefficients]
  norm_num [pairingCoeffs, moment, powerMoment, Fin.sum_univ_succ]
  ring

theorem right_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed rightRow i e = ∫ p in intersectionRight, ⟪current i p, field e p⟫_ℝ := by
  rw [right_coordinates]
  simp_rw [pairing_density]
  change _ = (∫ p in intersectionRight, pairingDensity i e p.1)
  rw [integral_intersection_right _ (pairing_density_continuous i e)]
  simp_rw [right_weight, pairing_polynomial]
  rw [integrate_coefficients]
  norm_num [pairingCoeffs, moment, powerMoment, Fin.sum_univ_succ]
  ring

theorem reference_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed reference i e = ∫ p in intersection, ⟪current i p, field e p⟫_ℝ := by
  have integrable : IntegrableOn (fun p => ⟪current i p, field e p⟫_ℝ) intersection := by
    simp_rw [pairing_density]
    exact intersection_integrable _ (pairing_density_continuous i e)
  have leftInside : intersectionLeft ⊆ intersection := by
    rw [intersection_partition.1]
    exact Set.subset_union_left
  have rightInside : intersectionRight ⊆ intersection := by
    rw [intersection_partition.1]
    exact Set.subset_union_right
  rw [intersection_partition.1, setIntegral_union intersection_partition.2 intersectionRight_measurable
    (integrable.mono_set leftInside) (integrable.mono_set rightInside), ← left_action, ← right_action]
  simp only [reference, mixed, add_mulVec, dotProduct_add]

theorem intersection_left_volume : (volume : Measure Point).real intersectionLeft = 7 / 8 := by
  have transported := integral_intersection_left (fun _ => (1 : ℝ)) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, left_weight] at transported
  rw [transported]
  have momentZero : moment 0 (-1) 0 (1 / 2) = 7 / 8 := by norm_num [moment, powerMoment]
  simpa only [pow_zero, one_mul, momentZero] using integrate_monomial 0 (-1) 0 (1 / 2)

theorem intersection_right_volume : (volume : Measure Point).real intersectionRight = 7 / 8 := by
  have transported := integral_intersection_right (fun _ => (1 : ℝ)) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, right_weight] at transported
  rw [transported]
  have momentZero : moment 0 0 1 (-1 / 2) = 7 / 8 := by norm_num [moment, powerMoment]
  simpa only [pow_zero, one_mul, momentZero] using integrate_monomial 0 0 1 (-1 / 2)

theorem current_metric_physical (i : Fin 1 → ℝ) :
    energy currentMetric i = volumeEnergy (volume.restrict currentDomain) (current i) := by
  rw [current_metric_eq, volumeEnergy]
  simp_rw [current_coordinates]
  change _ = (∫ p in currentDomain, currentDensity i p.1)
  rw [integral_current_x]
  simp_rw [current_polynomial]
  rw [integrate_unweighted]
  norm_num [currentCoeffs, powerMoment, Fin.sum_univ_succ]
  ring

theorem volume_metric_physical (e : Fin 2 → ℝ) :
    energy volumeMetric e = volumeEnergy (volume.restrict fieldDomain) (field e) := by
  rw [volume_metric_eq, volumeEnergy]
  simp_rw [field_coordinates]
  change _ = (∫ p in fieldDomain, fieldDensity e p.1)
  rw [integral_field_x]
  simp_rw [field_polynomial]
  rw [integrate_unweighted]
  norm_num [fieldCoeffs, powerMoment, Fin.sum_univ_succ]
  ring

private theorem curl_energy (e : Fin 2 → ℝ) :
    volumeEnergy (volume.restrict fieldDomain) (curl e) = 2 * (e 1)^2 := by
  rw [volumeEnergy]
  simp only [curl_coordinates, vector_norm_sq, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, neg_sq]
  rw [integral_field_x (fun _ => (e 1)^2)]
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

theorem field_metric_physical (e : Fin 2 → ℝ) :
    energy fieldMetric e = graphEnergy (volume.restrict fieldDomain) 1 (field e) (curl e) := by
  rw [graphEnergy, ← volume_metric_physical, curl_energy, field_metric_eq, volume_metric_eq]
  ring

theorem restricted_current_metric_physical (i : Fin 1 → ℝ) :
    energy restrictedCurrentMetric i = volumeEnergy (volume.restrict intersectionRight) (current i) := by
  rw [volumeEnergy]
  simp_rw [current_coordinates]
  change _ = (∫ p in intersectionRight, currentDensity i p.1)
  rw [integral_intersection_right _ (current_density_continuous i)]
  simp_rw [right_weight, current_polynomial]
  rw [integrate_coefficients]
  norm_num [restrictedCurrentMetric, mixed, dotProduct, mulVec, currentCoeffs, moment, powerMoment,
    Fin.sum_univ_succ]
  ring

theorem restricted_field_metric_physical (e : Fin 2 → ℝ) :
    energy restrictedFieldMetric e = volumeEnergy (volume.restrict intersectionRight) (field e) := by
  rw [restrictedFieldMetric, symmetric_energy, volumeEnergy]
  simp_rw [field_coordinates]
  change _ = (∫ p in intersectionRight, fieldDensity e p.1)
  rw [integral_intersection_right _ (field_density_continuous e)]
  simp_rw [right_weight, field_polynomial]
  rw [integrate_coefficients]
  norm_num [fieldCoeffs, moment, powerMoment, Fin.sum_univ_succ]
  ring

end

end Max.IndependentSlabMetrics

/-- info: 'Max.IndependentSlabMetrics.volume_mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.volume_mask_bound

/-- info: 'Max.IndependentSlabMetrics.graph_mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.graph_mask_bound

/-- info: 'Max.IndependentSlabMetrics.volume_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.volume_optimal

/-- info: 'Max.IndependentSlabMetrics.graph_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.graph_optimal

/-- info: 'Max.IndependentSlabMetrics.current_metric_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.current_metric_positive

/-- info: 'Max.IndependentSlabMetrics.volume_metric_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.volume_metric_positive

/-- info: 'Max.IndependentSlabMetrics.field_metric_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.field_metric_positive

/-- info: 'Max.IndependentSlabMetrics.left_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.left_action

/-- info: 'Max.IndependentSlabMetrics.right_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.right_action

/-- info: 'Max.IndependentSlabMetrics.reference_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.reference_action

/-- info: 'Max.IndependentSlabMetrics.intersection_left_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.intersection_left_volume

/-- info: 'Max.IndependentSlabMetrics.intersection_right_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.intersection_right_volume

/-- info: 'Max.IndependentSlabMetrics.current_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.current_metric_physical

/-- info: 'Max.IndependentSlabMetrics.volume_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.volume_metric_physical

/-- info: 'Max.IndependentSlabMetrics.field_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.field_metric_physical

/-- info: 'Max.IndependentSlabMetrics.restricted_current_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.restricted_current_metric_physical

/-- info: 'Max.IndependentSlabMetrics.restricted_field_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabMetrics.restricted_field_metric_physical
