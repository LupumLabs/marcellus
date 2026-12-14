import Max.Arithmetic.HeightDependentMidpoint
import Max.Frontiers.QuadraticHeightMidpointMetrics

/-! A captured midpoint row for a quadratic reference-height mode, with its
exact branch moments and signed physical work budget. -/

namespace Max.QuadraticHeightMidpoint

open Aeneas Aeneas.Std Result MaxNearTangentSlabSource
open Matrix MeasureTheory Set Max.MixedPairing Max.MaskedPairing
open Max.NearTangentSlabGeometry (gap gap_continuous gap_strictMono delta
  stripLower stripUpper strip_endpoints crossing_in_strip current currentDomain fieldDomain)
open Max.NearTangentSlabMidpoint (decodeCut midpointCut midpoint_distance splitWork_at_midpoint_error
  amplitude_sq_le_energy_product)
open Max.NearTangentSlabBounds (currentMetric current_metric_physical)
open Max.IndependentSlabMetrics (current_metric_eq)
open Max.HeightDependentSlabGeometry (integral_monomials)
open Max.HeightDependentMidpoint (decodeRow firstMoment)
open Max.QuadraticHeightMidpointGeometry (field leftFiber rightFiber left_fiber_eq right_fiber_eq
  fullWork splitWork full_work_eq split_work_eq jumpDensity jump_density_continuous sampledSplitWork
  sampled_split_defect)
open Max.QuadraticHeightMidpointMetrics (volumeMetric volume_metric_ge_sq volume_metric_physical)

set_option autoImplicit false

noncomputable section

def midpointRow : Matrix (Fin 1) (Fin 2) ℝ :=
  decodeRow 7605903601369376408980219232256#i128 13310330729071602904822519431168#i128
    (-1822253177981544174625138330321)#i128

def secondMoment (cut : ℝ) : ℝ :=
  -23 / 96 - delta / 4 - delta^2 / 4 + delta * (3 + 3 * delta + 2 * delta^2) * cut^3 / 6 -
    (1 + 2 * delta + 2 * delta^2) * cut^6 / 8 + (1 + 2 * delta) * cut^9 / 24 - cut^12 / 96

def samplingMoment (cut : ℝ) : ℝ :=
  5 / 128 + 3 * delta^2 / 16 - (delta / 4 + delta^3 / 12) * cut^3 +
    (1 + delta^2) * cut^6 / 16 - delta * cut^9 / 48 + cut^12 / 384

private def gapPrimitive (a b p q r s x : ℝ) : ℝ :=
  (a - b * delta) * x + (b / 2) * (x^4 / 4) +
    (p - q * delta + r * delta^2 - s * delta^3) * (x^3 / 3) +
    ((q - 2 * r * delta + 3 * s * delta^2) / 2) * (x^6 / 6) +
    ((r - 3 * s * delta) / 4) * (x^9 / 9) + (s / 8) * (x^12 / 12)

private theorem integral_gap_polynomial (a b p q r s lo hi : ℝ) :
    (∫ x in lo..hi, a + b * gap x + x^2 * (p + q * gap x + r * (gap x)^2 + s * (gap x)^3)) =
      gapPrimitive a b p q r s hi - gapPrimitive a b p q r s lo := by
  let coeff : Fin 6 → ℝ := ![a - b * delta, b / 2, p - q * delta + r * delta^2 - s * delta^3,
    (q - 2 * r * delta + 3 * s * delta^2) / 2, (r - 3 * s * delta) / 4, s / 8]
  let degree : Fin 6 → ℕ := ![0, 3, 2, 5, 8, 11]
  have expanded (x : ℝ) : a + b * gap x + x^2 * (p + q * gap x + r * (gap x)^2 + s * (gap x)^3) =
      ∑ k : Fin 6, coeff k * x ^ degree k := by
    norm_num [coeff, degree, Fin.sum_univ_succ, gap]
    ring
  simp_rw [expanded]
  rw [integral_monomials coeff degree lo hi]
  norm_num [coeff, degree, Fin.sum_univ_succ, gapPrimitive]
  ring

/-- The two formal branches integrate the quadratic height mode exactly. -/
theorem split_work_moments (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    splitWork i e cut = i 0 * (firstMoment cut * e 0 + secondMoment cut * e 1) := by
  let a : ℝ := i 0 * e 0
  let b : ℝ := -(i 0 * e 1) / 2
  have left (x : ℝ) : leftFiber i e x =
      a + a * gap x + x^2 * (b + 0 * gap x + 0 * (gap x)^2 + b * (gap x)^3) := by
    rw [left_fiber_eq]
    unfold a b
    ring
  have right (x : ℝ) : rightFiber i e x =
      a + (-a) * gap x + x^2 * (b + (-3 * b) * gap x + (3 * b) * (gap x)^2 + (-b) * (gap x)^3) := by
    rw [right_fiber_eq]
    unfold a b
    ring
  unfold splitWork
  simp_rw [left, right]
  rw [integral_gap_polynomial a a b 0 0 b, integral_gap_polynomial a (-a) b (-3 * b) (3 * b) (-b)]
  norm_num [gapPrimitive, firstMoment, secondMoment, a, b]
  ring

/-- The midpoint sampling defect follows from the cubic width moments of
the very same branches used for the exact split. -/
theorem sampled_split_difference (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (cut : ℝ) :
    sampledSplitWork i e cut - splitWork i e cut = i 0 * e 1 * samplingMoment cut := by
  rw [sampled_split_defect]
  let b : ℝ := i 0 * e 1 / 8
  have left (x : ℝ) : i 0 * e 1 * x^2 * (1 + gap x)^3 / 8 =
      0 + 0 * gap x + x^2 * (b + (3 * b) * gap x + (3 * b) * (gap x)^2 + b * (gap x)^3) := by
    unfold b
    ring
  have right (x : ℝ) : i 0 * e 1 * x^2 * (1 - gap x)^3 / 8 =
      0 + 0 * gap x + x^2 * (b + (-3 * b) * gap x + (3 * b) * (gap x)^2 + (-b) * (gap x)^3) := by
    unfold b
    ring
  simp_rw [left, right]
  rw [integral_gap_polynomial 0 0 b (3 * b) (3 * b) b,
    integral_gap_polynomial 0 0 b (-3 * b) (3 * b) (-b)]
  norm_num [gapPrimitive, samplingMoment, b]
  ring

/-- The captured words decode to the exact quadratic-height split action. -/
theorem midpoint_row_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed midpointRow i e = splitWork i e midpointCut := by
  have denominatorValue : (7605903601369376408980219232256#i128 : I128).val = 7605903601369376408980219232256 := rfl
  have firstValue : (13310330729071602904822519431168#i128 : I128).val = 13310330729071602904822519431168 := rfl
  have secondValue : ((-1822253177981544174625138330321)#i128 : I128).val = -1822253177981544174625138330321 := rfl
  rw [split_work_moments, midpointRow, decodeRow, denominatorValue, firstValue, secondValue]
  norm_num [firstMoment, secondMoment, midpointCut, delta, mixed, dotProduct, mulVec, Fin.sum_univ_two]

/-- The common branch integral cancels, leaving only the signed jump work
between the actual crossing and the emitted cut. -/
theorem midpoint_row_residual {root : ℝ} (hroot : root ∈ Icc stripLower stripUpper)
    (hzero : gap root = 0) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed midpointRow i e - fullWork i e = ∫ x in root..midpointCut, 2 * gap x * jumpDensity i e x := by
  rw [midpoint_row_action, split_work_eq, full_work_eq, add_sub_add_left_eq_sub]
  exact HeightOrdering.splitWork_sub_exactWork gap_continuous (jump_density_continuous i e)
    gap_strictMono.monotone hzero
    ((by norm_num [stripLower] : (-1 : ℝ) ≤ stripLower).trans hroot.1)
    (hroot.2.trans (by norm_num [stripUpper]))

theorem jump_density_bound (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 (1 / 2)) :
    |jumpDensity i e x| ≤ |i 0| * (|e 0| + |e 1|) := by
  have nonneg := hx.1
  have small := hx.2
  have square : x^2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ nonneg small 2
    norm_num at h
    exact h
  have gapMagnitude : |gap x| ≤ 1 := abs_le.mpr
    ⟨(by norm_num [gap, delta] : -1 ≤ gap 0).trans (gap_strictMono.monotone nonneg),
      (gap_strictMono.monotone small).trans (by norm_num [gap, delta])⟩
  have gapBounds := abs_le.mp gapMagnitude
  have gapSquare : (gap x)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) gapMagnitude 2
  have jumpNonneg : 0 ≤ 1 / 2 - gap x / 2 + (gap x)^2 / 3 := by
    linarith only [gapBounds.2, sq_nonneg (gap x)]
  have jumpUpper : 1 / 2 - gap x / 2 + (gap x)^2 / 3 ≤ 4 / 3 := by
    linarith only [gapBounds.1, gapSquare]
  have kernel : |(3 / 2 : ℝ) * x^2 * (1 / 2 - gap x / 2 + (gap x)^2 / 3)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3 / 2 : ℝ) * (1 / 4) * (4 / 3) := mul_le_mul
        (mul_le_mul_of_nonneg_left square (by norm_num)) jumpUpper jumpNonneg (by norm_num)
      _ ≤ 1 := by norm_num
  rw [jumpDensity, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have factor : (3 / 2 : ℝ) * e 1 * x^2 * (1 / 2 - gap x / 2 + (gap x)^2 / 3) =
      e 1 * ((3 / 2) * x^2 * (1 / 2 - gap x / 2 + (gap x)^2 / 3)) := by ring
  rw [factor, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) kernel

theorem midpoint_residual_abs_le (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    |mixed midpointRow i e - fullWork i e| ≤ (27 / 2 ^ 31) * (|i 0| * (|e 0| + |e 1|)) := by
  rw [midpoint_row_action, split_work_eq, full_work_eq, add_sub_add_left_eq_sub]
  exact splitWork_at_midpoint_error (jump_density_continuous i e) (by positivity)
    (fun _ hx => jump_density_bound i e
      ⟨(by norm_num [stripLower] : 0 ≤ stripLower).trans hx.1, hx.2.trans (by norm_num [stripUpper])⟩)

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

/-- The captured bracket, cut, and row determine both actions and their
outward work bounds in the physical parent volumes. -/
theorem midpoint_certificate :
    ∃ (grid lower upper cutNumerator cutDenominator : I64) (rowDenominator a b : I128),
      emit_quadratic_height_midpoint_row = ok ((grid, lower, upper), (cutNumerator, cutDenominator),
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
          mixed row i e - fullWork i e = (∫ x in root..cut, 2 * gap x * jumpDensity i e x) ∧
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
  refine ⟨128#i64, 2#i64, 3#i64, 5#i64, 256#i64, 7605903601369376408980219232256#i128,
    13310330729071602904822519431168#i128, (-1822253177981544174625138330321)#i128,
    NearTangentSlabNative.emit_quadratic_height_midpoint_row_exact, by decide, by decide, by decide, ?_⟩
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

end Max.QuadraticHeightMidpoint

/-- info: 'Max.QuadraticHeightMidpoint.split_work_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpoint.split_work_moments

/-- info: 'Max.QuadraticHeightMidpoint.sampled_split_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpoint.sampled_split_difference

/-- info: 'Max.QuadraticHeightMidpoint.midpoint_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpoint.midpoint_certificate
