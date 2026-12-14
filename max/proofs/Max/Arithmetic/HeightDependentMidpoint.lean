import Max.Arithmetic.HeightDependentMidpointMetrics
import Max.Arithmetic.HeightDependentSlabGeometry
import Max.Remeshing.NearTangentSlabMidpoint

/-! The captured midpoint row for height-dependent fields, its signed work
residual, and its bound in the physical parent volume metrics. -/

namespace Max.HeightDependentMidpoint

open Aeneas Aeneas.Std Result MaxNearTangentSlabSource
open Matrix MeasureTheory Set Max.MixedPairing Max.MaskedPairing
open Max.NearTangentSlabGeometry (gap gap_continuous gap_strictMono gap_strip_closed delta gamma
  stripLower stripUpper strip_endpoints crossing_in_strip current currentDomain fieldDomain)
open Max.NearTangentSlabMidpoint (decodeCut midpointCut midpoint_distance splitWork_at_midpoint_error
  amplitude_sq_le_energy_product)
open Max.NearTangentSlabBounds (currentMetric current_metric_physical)
open Max.IndependentSlabMetrics (current_metric_eq)
open Max.HeightDependentSlabGeometry (integral_monomials)
open Max.HeightDependentMidpointGeometry (field fiberDensity wrongFiberDensity fullWork splitWork
  wrongSplitWork full_work_eq split_work_eq wrong_split_work_eq)
open Max.HeightDependentMidpointMetrics (volumeMetric volume_metric_ge_sq volume_metric_physical)

set_option autoImplicit false

noncomputable section

def decodeRow (denominator aNumerator bNumerator : I128) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![(aNumerator.val : ℝ) / (denominator.val : ℝ), (bNumerator.val : ℝ) / (denominator.val : ℝ)]

def midpointRow : Matrix (Fin 1) (Fin 2) ℝ :=
  decodeRow 113336795588871485128704#i128 198339383737319751155712#i128
    (-42501379410198571131067)#i128

def firstMoment (cut : ℝ) : ℝ := 7 / 4 - 2 * delta * cut + cut^4 / 4

def secondMoment (cut : ℝ) : ℝ :=
  -3 / 8 - delta / 4 + delta * (1 + delta) * cut^3 / 2 - (1 + 2 * delta) * cut^6 / 8 + cut^9 / 24

private def gapPrimitive (a b p q r x : ℝ) : ℝ :=
  (a - b * delta) * x + (b / 2) * (x^4 / 4) +
    (p - q * delta + r * delta^2) * (x^3 / 3) + (q / 2 - r * delta) * (x^6 / 6) +
    (r / 4) * (x^9 / 9)

private theorem integral_gap_polynomial (a b p q r lo hi : ℝ) :
    (∫ x in lo..hi, a + b * gap x + x^2 * (p + q * gap x + r * (gap x)^2)) =
      gapPrimitive a b p q r hi - gapPrimitive a b p q r lo := by
  let coeff : Fin 5 → ℝ := ![a - b * delta, b / 2, p - q * delta + r * delta^2,
    q / 2 - r * delta, r / 4]
  let degree : Fin 5 → ℕ := ![0, 3, 2, 5, 8]
  have expanded (x : ℝ) : a + b * gap x + x^2 * (p + q * gap x + r * (gap x)^2) =
      ∑ k : Fin 5, coeff k * x ^ degree k := by
    norm_num [coeff, degree, Fin.sum_univ_succ, gap]
    ring
  simp_rw [expanded]
  rw [integral_monomials coeff degree lo hi]
  norm_num [coeff, degree, Fin.sum_univ_succ, gapPrimitive]
  ring

private theorem fiber_density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    Continuous (fiberDensity i e) := by
  unfold fiberDensity gap
  fun_prop

private theorem wrong_fiber_density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    Continuous (wrongFiberDensity i e) := by
  unfold wrongFiberDensity gap
  fun_prop

/-- Exact polynomial moments of the two formally ordered vertical fibers. -/
theorem split_work_moments (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    splitWork i e cut = i 0 * (firstMoment cut * e 0 + secondMoment cut * e 1) := by
  rw [split_work_eq, HeightOrdering.splitWork]
  let a : ℝ := i 0 * e 0
  let b : ℝ := -(3 / 4) * i 0 * e 1
  have left (x : ℝ) : fiberDensity i e x * (1 + gap x) =
      a + a * gap x + x^2 * (b + 0 * gap x + (-b) * (gap x)^2) := by
    unfold fiberDensity a b
    ring
  have right (x : ℝ) : fiberDensity i e x * (1 - gap x) =
      a + (-a) * gap x + x^2 * (b + (-2 * b) * gap x + b * (gap x)^2) := by
    unfold fiberDensity a b
    ring
  simp_rw [left, right]
  rw [integral_gap_polynomial a a b 0 (-b), integral_gap_polynomial a (-a) b (-2 * b) b]
  norm_num [gapPrimitive, firstMoment, secondMoment, a, b]
  ring

/-- Changing only the field inverse evaluation produces a different signed
work with the same formal branch intervals. -/
theorem inverse_split_difference (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    wrongSplitWork i e cut - splitWork i e cut =
      i 0 * e 1 * (delta / 2 - cut^9 / 12 + delta * cut^6 / 2 - delta^2 * cut^3) := by
  rw [wrong_split_work_eq, split_work_eq]
  unfold HeightOrdering.splitWork
  let b : ℝ := -(3 / 2) * i 0 * e 1
  have hleft : Continuous (fun x => 1 + gap x) := continuous_const.add gap_continuous
  have hright : Continuous (fun x => 1 - gap x) := continuous_const.sub gap_continuous
  have hf := fiber_density_continuous i e
  have hw := wrong_fiber_density_continuous i e
  have left (x : ℝ) : wrongFiberDensity i e x * (1 + gap x) - fiberDensity i e x * (1 + gap x) =
      0 + 0 * gap x + x^2 * (0 + b * gap x + b * (gap x)^2) := by
    unfold wrongFiberDensity fiberDensity b
    ring
  have right (x : ℝ) : wrongFiberDensity i e x * (1 - gap x) - fiberDensity i e x * (1 - gap x) =
      0 + 0 * gap x + x^2 * (0 + b * gap x + (-b) * (gap x)^2) := by
    unfold wrongFiberDensity fiberDensity b
    ring
  calc
    _ = (∫ x in (-1 : ℝ)..cut,
          wrongFiberDensity i e x * (1 + gap x) - fiberDensity i e x * (1 + gap x)) +
        ∫ x in cut..(1 : ℝ),
          wrongFiberDensity i e x * (1 - gap x) - fiberDensity i e x * (1 - gap x) := by
      have wrongLeft : IntervalIntegrable (fun x => wrongFiberDensity i e x * (1 + gap x)) volume (-1) cut :=
        (hw.mul hleft).intervalIntegrable _ _
      have correctLeft : IntervalIntegrable (fun x => fiberDensity i e x * (1 + gap x)) volume (-1) cut :=
        (hf.mul hleft).intervalIntegrable _ _
      have wrongRight : IntervalIntegrable (fun x => wrongFiberDensity i e x * (1 - gap x)) volume cut 1 :=
        (hw.mul hright).intervalIntegrable _ _
      have correctRight : IntervalIntegrable (fun x => fiberDensity i e x * (1 - gap x)) volume cut 1 :=
        (hf.mul hright).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub wrongLeft correctLeft, intervalIntegral.integral_sub wrongRight correctRight]
      ring
    _ = _ := by
      simp_rw [left, right]
      rw [integral_gap_polynomial 0 0 0 b b, integral_gap_polynomial 0 0 0 b (-b)]
      norm_num [gapPrimitive, b]
      ring

/-- The decoded coefficient words are the exact moments at the midpoint cut. -/
theorem midpoint_row_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed midpointRow i e = splitWork i e midpointCut := by
  have denominatorValue : (113336795588871485128704#i128 : I128).val = 113336795588871485128704 := rfl
  have firstValue : (198339383737319751155712#i128 : I128).val = 198339383737319751155712 := rfl
  have secondValue : ((-42501379410198571131067)#i128 : I128).val = -42501379410198571131067 := rfl
  rw [split_work_moments, midpointRow, decodeRow, denominatorValue, firstValue, secondValue]
  norm_num [firstMoment, secondMoment, midpointCut, delta, mixed, dotProduct, mulVec, Fin.sum_univ_two]

theorem midpoint_row_residual {root : ℝ} (hroot : root ∈ Icc stripLower stripUpper)
    (hzero : gap root = 0) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed midpointRow i e - fullWork i e = ∫ x in root..midpointCut, 2 * gap x * fiberDensity i e x := by
  rw [midpoint_row_action, split_work_eq, full_work_eq]
  exact HeightOrdering.splitWork_sub_exactWork gap_continuous (fiber_density_continuous i e)
    gap_strictMono.monotone hzero
    ((by norm_num [stripLower] : (-1 : ℝ) ≤ stripLower).trans hroot.1)
    (hroot.2.trans (by norm_num [stripUpper]))

private theorem fiber_density_bound (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) {x : ℝ}
    (hx : x ∈ Icc stripLower stripUpper) :
    |fiberDensity i e x| ≤ |i 0| * (|e 0| + |e 1|) := by
  have nonneg : 0 ≤ x := (by norm_num [stripLower] : (0 : ℝ) ≤ stripLower).trans hx.1
  have small : x ≤ 1 / 2 := hx.2.trans (by norm_num [stripUpper])
  have square : x^2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ nonneg small 2
    norm_num at h
    exact h
  have gapMagnitude : |gap x| ≤ 1 := (gap_strip_closed x hx).trans (by norm_num [gamma])
  have widthNonneg : 0 ≤ 1 - gap x := sub_nonneg.mpr ((le_abs_self _).trans gapMagnitude)
  have widthUpper : 1 - gap x ≤ 2 := by
    have lower := (neg_le_abs (gap x)).trans gapMagnitude
    linarith only [lower]
  have kernel : |(3 / 4 : ℝ) * x^2 * (1 - gap x)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3 / 4 : ℝ) * (1 / 4) * 2 := mul_le_mul
        (mul_le_mul_of_nonneg_left square (by norm_num)) widthUpper widthNonneg (by norm_num)
      _ ≤ 1 := by norm_num
  rw [fiberDensity, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have factor : (3 / 4 : ℝ) * e 1 * x^2 * (1 - gap x) = e 1 * ((3 / 4) * x^2 * (1 - gap x)) := by ring
  rw [factor, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) kernel

theorem midpoint_residual_abs_le (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    |mixed midpointRow i e - fullWork i e| ≤ (27 / 2 ^ 31) * (|i 0| * (|e 0| + |e 1|)) := by
  rw [midpoint_row_action, split_work_eq, full_work_eq]
  exact splitWork_at_midpoint_error (fiber_density_continuous i e) (by positivity)
    (fun _ hx => fiber_density_bound i e hx)

theorem midpoint_work_debit (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (mixed midpointRow i e - fullWork i e)^2 ≤
      (27 / 2 ^ 31 : ℝ)^2 * energy currentMetric i * energy volumeMetric e := by
  have square := pow_le_pow_left₀ (abs_nonneg _) (midpoint_residual_abs_le i e) 2
  rw [sq_abs, mul_pow] at square
  calc
    _ ≤ _ := square
    _ ≤ (27 / 2 ^ 31 : ℝ)^2 * (energy currentMetric i * energy volumeMetric e) :=
      mul_le_mul_of_nonneg_left (amplitude_sq_le_energy_product i e (volume_metric_ge_sq e)) (sq_nonneg _)
    _ = _ := by ring

theorem midpoint_work_squared (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (mixed midpointRow i e - fullWork i e)^2 ≤
      (1 / 2 ^ 26 : ℝ)^2 * energy currentMetric i * energy volumeMetric e := by
  have budget : (27 / 2 ^ 31 : ℝ) < 1 / 2 ^ 26 := by norm_num
  have squaredBudget := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 2 ^ 31) budget.le 2
  have currentNonneg : 0 ≤ energy currentMetric i := by
    rw [current_metric_eq]
    positivity
  have fieldNonneg : 0 ≤ energy volumeMetric e := (by positivity : 0 ≤ (e 0)^2 + (e 1)^2).trans
    (volume_metric_ge_sq e)
  exact (midpoint_work_debit i e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right squaredBudget currentNonneg) fieldNonneg)

/-- The captured bracket and cut index the physical work, signed residual,
and outward bounds for both action orders. -/
theorem midpoint_certificate :
    ∃ (grid lower upper cutNumerator cutDenominator : I64) (rowDenominator a b : I128),
      emit_height_dependent_midpoint_row = ok ((grid, lower, upper), (cutNumerator, cutDenominator),
        (rowDenominator, a, b)) ∧
      0 < grid.val ∧ 0 < cutDenominator.val ∧ 0 < rowDenominator.val ∧
      let lo := decodeCut lower grid
      let hi := decodeCut upper grid
      let cut := decodeCut cutNumerator cutDenominator
      let row := decodeRow rowDenominator a b
      lo = stripLower ∧ hi = stripUpper ∧ gap lo < 0 ∧ 0 < gap hi ∧
      cut = (lo + hi) / 2 ∧ cut ∈ Ioo lo hi ∧
      (∃ root ∈ Ioo lo hi, gap root = 0 ∧ (∀ x, gap x = 0 → x = root) ∧
        |cut - root| ≤ 1 / 256 ∧
        (∀ i e,
          mixed row i e = splitWork i e cut ∧ (rowᵀ *ᵥ i) ⬝ᵥ e = splitWork i e cut ∧
          mixed row i e - fullWork i e = (∫ x in root..cut, 2 * gap x * fiberDensity i e x) ∧
          (mixed row i e - fullWork i e)^2 ≤ (27 / 2 ^ 31 : ℝ)^2 *
            energy currentMetric i * energy volumeMetric e ∧
          (mixed row i e - fullWork i e)^2 ≤ (1 / 2 ^ 26 : ℝ)^2 *
            energy currentMetric i * energy volumeMetric e)) ∧
      (∀ i, energy currentMetric i = volumeEnergy (volume.restrict currentDomain) (current i)) ∧
      (∀ e, energy volumeMetric e = volumeEnergy (volume.restrict fieldDomain) (field e)) := by
  have lowerWord : decodeCut 2#i64 128#i64 = stripLower := by
    change ((2 : ℤ) : ℝ) / ((128 : ℤ) : ℝ) = stripLower
    norm_num [stripLower]
  have upperWord : decodeCut 3#i64 128#i64 = stripUpper := by
    change ((3 : ℤ) : ℝ) / ((128 : ℤ) : ℝ) = stripUpper
    norm_num [stripUpper]
  have cutWord : decodeCut 5#i64 256#i64 = midpointCut := by
    change ((5 : ℤ) : ℝ) / ((256 : ℤ) : ℝ) = midpointCut
    norm_num [midpointCut]
  obtain ⟨root, hroot, hzero⟩ := crossing_in_strip
  have bracket := Ioo_subset_Icc_self hroot
  refine ⟨128#i64, 2#i64, 3#i64, 5#i64, 256#i64, 113336795588871485128704#i128,
    198339383737319751155712#i128, (-42501379410198571131067)#i128,
    NearTangentSlabNative.emit_height_dependent_midpoint_row_exact, by decide, by decide, by decide, ?_⟩
  dsimp only
  rw [lowerWord, upperWord, cutWord]
  refine ⟨rfl, rfl, strip_endpoints.1, strip_endpoints.2, ?_, ?_, ?_,
    current_metric_physical, volume_metric_physical⟩
  · norm_num [midpointCut, stripLower, stripUpper]
  · norm_num [midpointCut, stripLower, stripUpper, mem_Ioo]
  · refine ⟨root, hroot, hzero, fun x hx => gap_strictMono.injective (hx.trans hzero.symm),
      midpoint_distance bracket, ?_⟩
    intro i e
    exact ⟨midpoint_row_action i e, (mixed_transpose _ _ _).symm.trans (midpoint_row_action i e),
      midpoint_row_residual bracket hzero i e, midpoint_work_debit i e, midpoint_work_squared i e⟩

end

end Max.HeightDependentMidpoint

/-- info: 'Max.HeightDependentMidpoint.split_work_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpoint.split_work_moments

/-- info: 'Max.HeightDependentMidpoint.inverse_split_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpoint.inverse_split_difference

/-- info: 'Max.HeightDependentMidpoint.midpoint_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentMidpoint.midpoint_certificate
