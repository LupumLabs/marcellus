import Max.Remeshing.IndependentSlabMetrics
import Max.Remeshing.NearTangentSlabGeometry

/-! Outward physical energy and signed work intervals for the omitted strip. -/

namespace Max.NearTangentSlabBounds

open Matrix MeasureTheory Set Max.MixedPairing Max.MaskedPairing Max.NearTangentSlabGeometry
open Max.IndependentSlabMetrics (powerMoment currentDensity fieldDensity current_density_continuous
  field_density_continuous integral_current_density integral_field_density current_metric_eq
  volume_metric_eq)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev currentMetric := Max.IndependentSlabMetrics.currentMetric
abbrev volumeMetric := Max.IndependentSlabMetrics.volumeMetric
abbrev fieldMetric := Max.IndependentSlabMetrics.fieldMetric

theorem current_metric_physical (i : Fin 1 → ℝ) :
    energy currentMetric i = volumeEnergy (volume.restrict currentDomain) (current i) :=
  Max.IndependentSlabMetrics.current_metric_physical i

theorem volume_metric_physical (e : Fin 2 → ℝ) :
    energy volumeMetric e = volumeEnergy (volume.restrict fieldDomain) (field e) := by
  rw [Max.IndependentSlabMetrics.volume_metric_physical, volumeEnergy, volumeEnergy]
  simp_rw [Max.IndependentSlabGeometry.field_coordinates, field_coordinates]
  change (∫ p in Max.IndependentSlabGeometry.fieldDomain, fieldDensity e p.1) =
    ∫ p in fieldDomain, fieldDensity e p.1
  rw [Max.IndependentSlabGeometry.integral_field_x (fieldDensity e), integral_field_x (fieldDensity e)]

private theorem shifted_curl_energy (e : Fin 2 → ℝ) :
    volumeEnergy (volume.restrict Max.IndependentSlabGeometry.fieldDomain)
      (Max.IndependentSlabGeometry.curl e) = volumeEnergy (volume.restrict fieldDomain) (curl e) := by
  rw [volumeEnergy, volumeEnergy]
  simp_rw [Max.IndependentSlabGeometry.curl_coordinates, curl_coordinates]
  rw [Max.IndependentSlabGeometry.integral_field_x (fun _ => ‖!₂[0, -e 1, 0]‖^2),
    integral_field_x (fun _ => ‖!₂[0, -e 1, 0]‖^2)]

theorem field_metric_physical (e : Fin 2 → ℝ) :
    energy fieldMetric e = graphEnergy (volume.restrict fieldDomain) 1 (field e) (curl e) := by
  rw [Max.IndependentSlabMetrics.field_metric_physical, graphEnergy, graphEnergy,
    ← Max.IndependentSlabMetrics.volume_metric_physical, volume_metric_physical, shifted_curl_energy]

/-- Constant-width upper Gram for the current density on the omitted x interval. -/
def stripCurrentUpper : Matrix (Fin 1) (Fin 1) ℝ := !![12307 / 1572864]

/-- Constant-width upper Gram for the field volume density on the same interval. -/
def stripFieldUpper : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 128, -2034761 / 6442450944; -2034761 / 6442450944, 1923110922133837 / 236438980436951040]

def stripWidth (x : ℝ) : ℝ := 1 - |gap x|

theorem strip_width_continuous : Continuous stripWidth :=
  continuous_const.sub gap_continuous.abs

theorem strip_current_upper_eq (i : Fin 1 → ℝ) :
    energy stripCurrentUpper i = (12307 / 1572864) * (i 0)^2 := by
  simp [stripCurrentUpper, mixed, dotProduct, mulVec]
  ring

theorem strip_field_upper_eq (e : Fin 2 → ℝ) :
    energy stripFieldUpper e =
      (1 / 128) * (e 0)^2 - (2034761 / 3221225472) * e 0 * e 1 +
        (1923110922133837 / 236438980436951040) * (e 1)^2 := by
  simp [stripFieldUpper, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem strip_current_upper_integral (i : Fin 1 → ℝ) :
    energy stripCurrentUpper i = ∫ x in stripLower..stripUpper, currentDensity i x := by
  rw [strip_current_upper_eq, integral_current_density]
  norm_num [powerMoment, stripLower, stripUpper]

theorem strip_field_upper_integral (e : Fin 2 → ℝ) :
    energy stripFieldUpper e = ∫ x in stripLower..stripUpper, fieldDensity e x := by
  rw [strip_field_upper_eq, integral_field_density]
  norm_num [powerMoment, stripLower, stripUpper]

theorem omitted_current_integral (i : Fin 1 → ℝ) :
    volumeEnergy (volume.restrict omittedStrip) (current i) =
      ∫ x in stripLower..stripUpper, currentDensity i x * stripWidth x := by
  rw [volumeEnergy]
  simp_rw [current_coordinates]
  exact integral_omitted_strip (currentDensity i) (current_density_continuous i)

theorem omitted_field_integral (e : Fin 2 → ℝ) :
    volumeEnergy (volume.restrict omittedStrip) (field e) =
      ∫ x in stripLower..stripUpper, fieldDensity e x * stripWidth x := by
  rw [volumeEnergy]
  simp_rw [field_coordinates]
  exact integral_omitted_strip (fieldDensity e) (field_density_continuous e)

private theorem integral_width_bounds (f : ℝ → ℝ) (continuous : Continuous f)
    (nonnegative : ∀ x ∈ Icc stripLower stripUpper, 0 ≤ f x) :
    (1 - gamma) * (∫ x in stripLower..stripUpper, f x) ≤
      (∫ x in stripLower..stripUpper, f x * stripWidth x) ∧
    (∫ x in stripLower..stripUpper, f x * stripWidth x) ≤
      ∫ x in stripLower..stripUpper, f x := by
  have weighted : IntervalIntegrable (fun x => f x * stripWidth x) volume stripLower stripUpper :=
    (continuous.mul strip_width_continuous).intervalIntegrable stripLower stripUpper
  have lower : IntervalIntegrable (fun x => (1 - gamma) * f x) volume stripLower stripUpper :=
    (continuous_const.mul continuous).intervalIntegrable stripLower stripUpper
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on strip_order.le lower weighted
    intro x hx
    rw [mul_comm (1 - gamma)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (gap_strip_closed x hx) 1) (nonnegative x hx)
  · apply intervalIntegral.integral_mono_on strip_order.le weighted (continuous.intervalIntegrable _ _)
    intro x hx
    exact mul_le_of_le_one_right (nonnegative x hx) (sub_le_self 1 (abs_nonneg (gap x)))

theorem omitted_current_energy_bounds (i : Fin 1 → ℝ) :
    (1 - gamma) * energy stripCurrentUpper i ≤ volumeEnergy (volume.restrict omittedStrip) (current i) ∧
    volumeEnergy (volume.restrict omittedStrip) (current i) ≤ energy stripCurrentUpper i := by
  rw [omitted_current_integral, strip_current_upper_integral]
  exact integral_width_bounds _ (current_density_continuous i) (fun _ _ => sq_nonneg _)

theorem omitted_field_energy_bounds (e : Fin 2 → ℝ) :
    (1 - gamma) * energy stripFieldUpper e ≤ volumeEnergy (volume.restrict omittedStrip) (field e) ∧
    volumeEnergy (volume.restrict omittedStrip) (field e) ≤ energy stripFieldUpper e := by
  rw [omitted_field_integral, strip_field_upper_integral]
  exact integral_width_bounds _ (field_density_continuous e) (fun _ _ => sq_nonneg _)

def omittedWork (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in omittedStrip, ⟪current i p, field e p⟫_ℝ

def omittedA : ℝ := omittedWork ![1] ![1, 0]

def omittedB : ℝ := omittedWork ![1] ![0, 1]

def momentKernel (x : ℝ) : ℝ := (3 / 2) * (x^2 + x^3)

private theorem moment_kernel_continuous : Continuous momentKernel := by
  unfold momentKernel
  fun_prop

private theorem omitted_pairing_integral (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    omittedWork i e =
      ∫ x in stripLower..stripUpper, (i 0 * (e 0 - e 1 * momentKernel x)) * stripWidth x := by
  have density (p : Max.IndependentSlabGeometry.Point) : ⟪current i p, field e p⟫_ℝ = i 0 * (e 0 - e 1 * momentKernel p.1) := by
    rw [pairing_density, momentKernel]
    ring
  rw [omittedWork]
  simp_rw [density]
  exact integral_omitted_strip (fun x => i 0 * (e 0 - e 1 * momentKernel x))
    (continuous_const.mul (continuous_const.sub (continuous_const.mul moment_kernel_continuous)))

theorem omitted_a_integral : omittedA = ∫ x in stripLower..stripUpper, stripWidth x := by
  simp [omittedA, omitted_pairing_integral]

theorem omitted_b_integral : omittedB = -(∫ x in stripLower..stripUpper, momentKernel x * stripWidth x) := by
  simp [omittedB, omitted_pairing_integral, neg_mul, intervalIntegral.integral_neg]

theorem omitted_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    omittedWork i e = i 0 * (e 0 * omittedA + e 1 * omittedB) := by
  have expanded : (fun x => (i 0 * (e 0 - e 1 * momentKernel x)) * stripWidth x) =
      fun x => i 0 * (e 0 * stripWidth x - e 1 * (momentKernel x * stripWidth x)) := by
    funext x
    ring
  have aTerm : IntervalIntegrable (fun x => e 0 * stripWidth x) volume stripLower stripUpper :=
    (continuous_const.mul strip_width_continuous).intervalIntegrable stripLower stripUpper
  have bTerm : IntervalIntegrable (fun x => e 1 * (momentKernel x * stripWidth x))
      volume stripLower stripUpper :=
    (continuous_const.mul (moment_kernel_continuous.mul strip_width_continuous)).intervalIntegrable
      stripLower stripUpper
  rw [omitted_pairing_integral, omitted_a_integral, omitted_b_integral, expanded,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub aTerm bTerm,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem omitted_a_bounds : (4194289 / 536870912 : ℝ) ≤ omittedA ∧ omittedA ≤ 1 / 128 := by
  have integralOne : (∫ _ in stripLower..stripUpper, (1 : ℝ)) = 1 / 128 := by
    norm_num [intervalIntegral.integral_const, smul_eq_mul, stripLower, stripUpper]
  have bounds := integral_width_bounds (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  rw [integralOne] at bounds
  rw [omitted_a_integral]
  norm_num [gamma] at bounds ⊢
  exact bounds

private theorem integral_kernel :
    (∫ x in stripLower..stripUpper, momentKernel x) = 9923 / 2147483648 := by
  have square : IntervalIntegrable (fun x : ℝ => x^2) volume stripLower stripUpper :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have cube : IntervalIntegrable (fun x : ℝ => x^3) volume stripLower stripUpper :=
    (continuous_id.pow 3).intervalIntegrable _ _
  rw [show momentKernel = fun x => (3 / 2) * (x^2 + x^3) from rfl,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add square cube,
    integral_pow, integral_pow]
  norm_num [stripLower, stripUpper]

theorem omitted_b_bounds : (-9923 / 2147483648 : ℝ) ≤ omittedB ∧
    omittedB ≤ -41619929747 / 9007199254740992 := by
  have kernelNonnegative (x : ℝ) (hx : x ∈ Icc stripLower stripUpper) : 0 ≤ momentKernel x := by
    have xNonnegative : 0 ≤ x := (by norm_num [stripLower] : 0 ≤ stripLower).trans hx.1
    unfold momentKernel
    positivity
  have bounds := integral_width_bounds momentKernel moment_kernel_continuous kernelNonnegative
  rw [integral_kernel] at bounds
  rw [omitted_b_integral]
  have reversed := And.intro (neg_le_neg bounds.2) (neg_le_neg bounds.1)
  norm_num [gamma] at reversed ⊢
  exact reversed

theorem volume_metric_ge_sq (e : Fin 2 → ℝ) :
    (e 0)^2 + (e 1)^2 ≤ energy volumeMetric e := by
  rw [volume_metric_eq]
  have slack : (2 * (e 0)^2 - (14 / 3) * e 0 * e 1 + (1394 / 105) * (e 1)^2) -
      ((e 0)^2 + (e 1)^2) =
        (e 0 - (7 / 3) * e 1)^2 + (1394 / 105 - 1 - 49 / 9) * (e 1)^2 := by ring
  exact sub_nonneg.mp (slack.symm ▸ add_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (sq_nonneg _)))

theorem omitted_current_fraction (i : Fin 1 → ℝ) :
    volumeEnergy (volume.restrict omittedStrip) (current i) ≤ (1 / 512) * energy currentMetric i := by
  apply (omitted_current_energy_bounds i).2.trans
  rw [strip_current_upper_eq, current_metric_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem omitted_field_fraction (e : Fin 2 → ℝ) :
    volumeEnergy (volume.restrict omittedStrip) (field e) ≤ (1 / 64) * energy volumeMetric e := by
  refine (omitted_field_energy_bounds e).2.trans ?_
  have bounded : energy stripFieldUpper e ≤ (1 / 64) * ((e 0)^2 + (e 1)^2) := by
    rw [strip_field_upper_eq]
    let b : ℝ := 2034761 / 6442450944
    have slack : (1 / 64 : ℝ) * ((e 0)^2 + (e 1)^2) -
        ((1 / 128) * (e 0)^2 - (2034761 / 3221225472) * e 0 * e 1 +
          (1923110922133837 / 236438980436951040) * (e 1)^2) =
          (1 / 64 - 1 / 128 - b) * (e 0)^2 +
          (1 / 64 - 1923110922133837 / 236438980436951040 - b) * (e 1)^2 +
          b * (e 0 + e 1)^2 := by
      unfold b
      ring
    exact sub_nonneg.mp (slack.symm ▸ add_nonneg (add_nonneg
      (mul_nonneg (by norm_num [b]) (sq_nonneg _)) (mul_nonneg (by norm_num [b]) (sq_nonneg _)))
      (mul_nonneg (by norm_num [b]) (sq_nonneg _)))
  exact bounded.trans (mul_le_mul_of_nonneg_left (volume_metric_ge_sq e) (by norm_num))

/-- Direct use of the signed moment intervals gives a conservative squared
strong-work bound without treating a signed moment as a positive volume. -/
theorem omitted_work_squared (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (omittedWork i e)^2 ≤ (1 / 65536) * energy currentMetric i * energy volumeMetric e := by
  have aNonnegative : 0 ≤ omittedA := (by norm_num : (0 : ℝ) ≤ 4194289 / 536870912).trans omitted_a_bounds.1
  have bNonpositive : omittedB ≤ 0 := omitted_b_bounds.2.trans (by norm_num)
  have aSquare : omittedA^2 ≤ (1 / 128 : ℝ)^2 :=
    (sq_le_sq₀ aNonnegative (by norm_num)).mpr omitted_a_bounds.2
  have bMagnitude : -omittedB ≤ (1 / 65536 : ℝ) :=
    (neg_le_neg omitted_b_bounds.1).trans (by norm_num)
  have bSquare : omittedB^2 ≤ (1 / 65536 : ℝ)^2 := by
    rw [← neg_sq omittedB]
    exact (sq_le_sq₀ (neg_nonneg.mpr bNonpositive) (by norm_num)).mpr bMagnitude
  have sumBound : omittedA^2 + omittedB^2 ≤ (1 / 65536 : ℝ) * (14 / 3) := by
    linarith only [aSquare, bSquare]
  have mixedBound : (e 0 * omittedA + e 1 * omittedB)^2 ≤
      ((1 / 65536 : ℝ) * (14 / 3)) * energy volumeMetric e := by
    calc
      _ ≤ (omittedA^2 + omittedB^2) * ((e 0)^2 + (e 1)^2) := by
        nlinarith only [sq_nonneg (e 0 * omittedB - e 1 * omittedA)]
      _ ≤ _ := mul_le_mul sumBound (volume_metric_ge_sq e)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  rw [omitted_work_eq, mul_pow, current_metric_eq]
  calc
    _ ≤ (i 0)^2 * (((1 / 65536 : ℝ) * (14 / 3)) * energy volumeMetric e) :=
      mul_le_mul_of_nonneg_left mixedBound (sq_nonneg _)
    _ = _ := by ring

end

end Max.NearTangentSlabBounds

/-- info: 'Max.NearTangentSlabBounds.current_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.current_metric_physical

/-- info: 'Max.NearTangentSlabBounds.volume_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.volume_metric_physical

/-- info: 'Max.NearTangentSlabBounds.field_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.field_metric_physical

/-- info: 'Max.NearTangentSlabBounds.strip_current_upper_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.strip_current_upper_integral

/-- info: 'Max.NearTangentSlabBounds.strip_field_upper_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.strip_field_upper_integral

/-- info: 'Max.NearTangentSlabBounds.omitted_current_energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_current_energy_bounds

/-- info: 'Max.NearTangentSlabBounds.omitted_field_energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_field_energy_bounds

/-- info: 'Max.NearTangentSlabBounds.omitted_work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_work_eq

/-- info: 'Max.NearTangentSlabBounds.omitted_a_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_a_bounds

/-- info: 'Max.NearTangentSlabBounds.omitted_b_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_b_bounds

/-- info: 'Max.NearTangentSlabBounds.omitted_current_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_current_fraction

/-- info: 'Max.NearTangentSlabBounds.omitted_field_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_field_fraction

/-- info: 'Max.NearTangentSlabBounds.omitted_work_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabBounds.omitted_work_squared
