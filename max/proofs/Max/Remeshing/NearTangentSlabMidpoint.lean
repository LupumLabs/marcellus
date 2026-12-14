import Max.Arithmetic.HeightOrdering
import Max.Remeshing.NearTangentSlabCertificate

/-! The captured midpoint row integrates both polynomial branches. Its signed
physical error is confined to the interval between the actual crossing and the cut. -/

namespace Max.NearTangentSlabMidpoint

open Aeneas Aeneas.Std Result MaxNearTangentSlabSource
open Matrix MeasureTheory Set Max.MixedPairing Max.MaskedPairing
open Max.NearTangentSlabGeometry
open Max.NearTangentSlabBounds (currentMetric volumeMetric volume_metric_ge_sq)
open Max.NearTangentSlabCertificate (decodeRow fullWork)
open Max.NearTangentSlabMoments (density density_continuous integral_polynomial)
open Max.IndependentSlabMetrics (current_metric_eq volume_metric_eq)

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def decodeCut (numerator denominator : I64) : ℝ :=
  (numerator.val : ℝ) / (denominator.val : ℝ)

def midpointCut : ℝ := 5 / 256

def midpointRow : Matrix (Fin 1) (Fin 2) ℝ :=
  decodeRow 3026418949592973312#i64 5296232933659508736#i64 (-2269820706162527661)#i64

private theorem midpoint_mem : midpointCut ∈ Ioo stripLower stripUpper := by
  norm_num [midpointCut, stripLower, stripUpper]

theorem midpoint_distance {root : ℝ} (hroot : root ∈ Icc stripLower stripUpper) :
    |midpointCut - root| ≤ 1 / 256 := by
  have lower := hroot.1
  have upper := hroot.2
  rw [abs_le]
  norm_num [midpointCut, stripLower, stripUpper] at lower upper ⊢
  exact ⟨by linarith only [upper], by linarith only [lower]⟩

private theorem between_crossing_and_cut {root : ℝ}
    (hroot : root ∈ Icc stripLower stripUpper) : uIcc root midpointCut ⊆ Icc stripLower stripUpper := by
  have hcut := Ioo_subset_Icc_self midpoint_mem
  intro x hx
  exact ⟨(le_min hroot.1 hcut.1).trans hx.1, hx.2.trans (max_le hroot.2 hcut.2)⟩

private theorem strip_nonnegative {x : ℝ} (hx : x ∈ Icc stripLower stripUpper) : 0 ≤ x :=
  (by norm_num [stripLower] : 0 ≤ stripLower).trans hx.1

private theorem gap_bound {root x : ℝ} (hzero : gap root = 0)
    (hroot : root ∈ Icc stripLower stripUpper) (hx : x ∈ Icc stripLower stripUpper) :
    |gap x| ≤ ((3 / 2) * stripUpper ^ 2) * |x - root| := by
  have xNonneg := strip_nonnegative hx
  have rootNonneg := strip_nonnegative hroot
  have upperNonneg : 0 ≤ stripUpper := by norm_num [stripUpper]
  have xx := pow_le_pow_left₀ xNonneg hx.2 2
  have xr := mul_le_mul hx.2 hroot.2 rootNonneg upperNonneg
  have rr := pow_le_pow_left₀ rootNonneg hroot.2 2
  have factorNonneg : 0 ≤ (x ^ 2 + x * root + root ^ 2) / 2 := by positivity
  have factor : gap x = (x ^ 2 + x * root + root ^ 2) / 2 * (x - root) := by
    calc
      gap x = gap x - gap root := by rw [hzero, sub_zero]
      _ = _ := by
        unfold gap
        ring
  rw [factor, abs_mul, abs_of_nonneg factorNonneg]
  exact mul_le_mul_of_nonneg_right (by linarith only [xx, xr, rr]) (abs_nonneg _)

private theorem density_bound (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) {x : ℝ}
    (hx : x ∈ Icc stripLower stripUpper) :
    |density i e x| ≤ |i 0| * (|e 0| + |e 1|) := by
  have nonneg := strip_nonnegative hx
  have small := hx.2.trans (by norm_num [stripUpper] : stripUpper ≤ 1 / 2)
  have square := pow_le_pow_left₀ nonneg small 2
  have cube := pow_le_pow_left₀ nonneg small 3
  have kernel : |(3 / 2 : ℝ) * (x ^ 2 + x ^ 3)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [square, cube]
  rw [density, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have factor : (3 / 2 : ℝ) * e 1 * (x ^ 2 + x ^ 3) = e 1 * ((3 / 2) * (x ^ 2 + x ^ 3)) := by
    ring
  rw [factor, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) kernel

private theorem full_work_eq (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    fullWork i e = HeightOrdering.exactWork gap (density i e) (-1) 1 := by
  unfold fullWork
  simp_rw [pairing_density]
  exact integral_intersection (density i e) (density_continuous i e)

/-- The row evaluates the exact polynomial moments at the emitted cut. -/
theorem midpoint_row_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed midpointRow i e = HeightOrdering.splitWork gap (density i e) (-1) 1 midpointCut := by
  have denominatorValue : (3026418949592973312#i64 : I64).val = 3026418949592973312 := rfl
  have aValue : (5296232933659508736#i64 : I64).val = 5296232933659508736 := rfl
  have bValue : ((-2269820706162527661)#i64 : I64).val = -2269820706162527661 := rfl
  have left_width (x : ℝ) : 1 + gap x = (1 - delta) + (1 / 2) * x ^ 3 := by
    unfold gap
    ring
  have right_width (x : ℝ) : 1 - gap x = (1 + delta) + (-1 / 2) * x ^ 3 := by
    unfold gap
    ring
  rw [midpointRow, decodeRow, denominatorValue, aValue, bValue, HeightOrdering.splitWork]
  simp_rw [left_width, right_width, density]
  rw [integral_polynomial (i 0) (e 0) (e 1) (1 - delta) (1 / 2),
    integral_polynomial (i 0) (e 0) (e 1) (1 + delta) (-1 / 2)]
  norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_two, midpointCut, delta]
  ring

/-- The residual uses the oriented interval from the physical crossing to the cut. -/
theorem midpoint_row_residual {root : ℝ} (hroot : root ∈ Icc stripLower stripUpper)
    (hzero : gap root = 0) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed midpointRow i e - fullWork i e = ∫ x in root..midpointCut, 2 * gap x * density i e x := by
  rw [midpoint_row_action, full_work_eq]
  exact HeightOrdering.splitWork_sub_exactWork gap_continuous (density_continuous i e)
    gap_strictMono.monotone hzero
    ((by norm_num [stripLower] : (-1 : ℝ) ≤ stripLower).trans hroot.1)
    (hroot.2.trans (by norm_num [stripUpper]))

/-- A uniform density bound on the cubic bracket gives an outward work bound
for the fixed midpoint cut. -/
theorem splitWork_at_midpoint_error {f : ℝ → ℝ} {F : ℝ} (hf : Continuous f) (hF : 0 ≤ F)
    (hbound : ∀ x ∈ Icc stripLower stripUpper, |f x| ≤ F) :
    |HeightOrdering.splitWork gap f (-1) 1 midpointCut - HeightOrdering.exactWork gap f (-1) 1| ≤
      (27 / 2 ^ 31) * F := by
  obtain ⟨root, hroot, hzero⟩ := crossing_in_strip
  have bracket := Ioo_subset_Icc_self hroot
  have inside := between_crossing_and_cut bracket
  have hlo : (-1 : ℝ) ≤ root := (by norm_num [stripLower] : (-1 : ℝ) ≤ stripLower).trans bracket.1
  have hhi : root ≤ (1 : ℝ) := bracket.2.trans (by norm_num [stripUpper])
  have bound := HeightOrdering.abs_splitWork_sub_exactWork_le (cut := midpointCut)
    (M := (3 / 2) * stripUpper ^ 2) gap_continuous hf gap_strictMono.monotone hzero hlo hhi
    (by positivity) hF (fun _ hx => gap_bound hzero bracket (inside hx)) (fun _ hx => hbound _ (inside hx))
  calc
    _ ≤ _ := bound
    _ ≤ ((3 / 2) * stripUpper ^ 2) * F * (1 / 256 : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (midpoint_distance bracket) 2)
        (mul_nonneg (by positivity) hF)
    _ = _ := by
      norm_num [stripUpper]
      ring

theorem midpoint_residual_abs_le (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    |mixed midpointRow i e - fullWork i e| ≤ (27 / 2 ^ 31) * (|i 0| * (|e 0| + |e 1|)) := by
  rw [midpoint_row_action, full_work_eq]
  exact splitWork_at_midpoint_error (density_continuous i e) (by positivity) (fun _ hx => density_bound i e hx)

private theorem current_metric_ge_sq (i : Fin 1 → ℝ) : 2 * (i 0)^2 ≤ energy currentMetric i := by
  rw [current_metric_eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- A lower field Gram bound converts the coefficient amplitude into physical energy. -/
theorem amplitude_sq_le_energy_product {fieldMetric : Matrix (Fin 2) (Fin 2) ℝ}
    (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (fieldLower : (e 0)^2 + (e 1)^2 ≤ energy fieldMetric e) :
    (|i 0| * (|e 0| + |e 1|))^2 ≤ energy currentMetric i * energy fieldMetric e := by
  have fieldAmplitude : (|e 0| + |e 1|)^2 ≤ 2 * ((e 0)^2 + (e 1)^2) := by
    rw [← sq_abs (e 0), ← sq_abs (e 1)]
    nlinarith only [sq_nonneg (|e 0| - |e 1|)]
  rw [mul_pow, sq_abs]
  calc
    _ ≤ (i 0)^2 * (2 * ((e 0)^2 + (e 1)^2)) := mul_le_mul_of_nonneg_left fieldAmplitude (sq_nonneg _)
    _ = (2 * (i 0)^2) * ((e 0)^2 + (e 1)^2) := by ring
    _ ≤ _ := mul_le_mul (current_metric_ge_sq i) fieldLower
      (by positivity) (le_trans (by positivity) (current_metric_ge_sq i))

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
  have currentNonneg : 0 ≤ energy currentMetric i := le_trans (by positivity) (current_metric_ge_sq i)
  have fieldNonneg : 0 ≤ energy volumeMetric e := le_trans (by positivity) (volume_metric_ge_sq e)
  exact (midpoint_work_debit i e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right squaredBudget currentNonneg) fieldNonneg)

/-- The emitted words fix the certified crossing bracket, cut and mixed work row. -/
theorem midpoint_certificate :
    ∃ (grid lower upper cutNumerator cutDenominator rowDenominator a b : I64),
      emit_midpoint_row = ok ((grid, lower, upper), (cutNumerator, cutDenominator),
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
          mixed row i e = HeightOrdering.splitWork gap (density i e) (-1) 1 cut ∧
          (rowᵀ *ᵥ i) ⬝ᵥ e = HeightOrdering.splitWork gap (density i e) (-1) 1 cut ∧
          mixed row i e - fullWork i e = (∫ x in root..cut, 2 * gap x * density i e x) ∧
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
  refine ⟨128#i64, 2#i64, 3#i64, 5#i64, 256#i64, 3026418949592973312#i64, 5296232933659508736#i64,
    (-2269820706162527661)#i64, NearTangentSlabNative.emit_midpoint_row_exact, by decide,
    by decide, by decide, ?_⟩
  dsimp only
  rw [lowerWord, upperWord, cutWord]
  refine ⟨rfl, rfl, strip_endpoints.1, strip_endpoints.2, ?_, midpoint_mem, ?_,
    NearTangentSlabBounds.current_metric_physical, NearTangentSlabBounds.volume_metric_physical⟩
  · norm_num [midpointCut, stripLower, stripUpper]
  · refine ⟨root, hroot, hzero, fun x hx => gap_strictMono.injective (hx.trans hzero.symm),
      midpoint_distance bracket, ?_⟩
    intro i e
    exact ⟨midpoint_row_action i e, (mixed_transpose _ _ _).symm.trans (midpoint_row_action i e),
      midpoint_row_residual bracket hzero i e, midpoint_work_squared i e⟩

/-- The exterior row violates the midpoint work budget on the constant field. -/
theorem omission_only_rejected :
    (1 / 2 ^ 26 : ℝ)^2 * energy currentMetric ![1] * energy volumeMetric ![1, 0] <
      (mixed (decodeRow 189151184349560832#i64 329536816388505600#i64 (-141862920114687000)#i64)
        ![1] ![1, 0] - fullWork ![1] ![1, 0])^2 := by
  rw [NearTangentSlabCertificate.retained_row_residual, neg_sq]
  have lower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4194289 / 536870912)
    NearTangentSlabBounds.omitted_a_bounds.1 2
  refine lt_of_lt_of_le ?_ lower
  norm_num [current_metric_eq, volume_metric_eq]

/-- The midpoint row still has a strict physical residual on the constant field. -/
theorem midpoint_constant_residual_positive : 0 < mixed midpointRow ![1] ![1, 0] - fullWork ![1] ![1, 0] := by
  obtain ⟨root, hroot, hzero⟩ := crossing_in_strip
  rw [midpoint_row_residual (Ioo_subset_Icc_self hroot) hzero]
  have positiveCut : 0 < gap midpointCut := by
    rw [midpointCut, gap_at_positive_test]
    norm_num
  have ordered : root < midpointCut := gap_strictMono.lt_iff_lt.mp (hzero.trans_lt positiveCut)
  have continuous : Continuous (fun x => 2 * gap x * density ![1] ![1, 0] x) :=
    (continuous_const.mul gap_continuous).mul (density_continuous _ _)
  have positive : (∫ _ in root..midpointCut, (0 : ℝ)) <
      ∫ x in root..midpointCut, 2 * gap x * density ![1] ![1, 0] x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ordered
      continuous_const.continuousOn continuous.continuousOn
    · intro x hx
      have nonneg := hzero.symm.trans_le (gap_strictMono.monotone hx.1.le)
      simpa [density] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) nonneg
    · refine ⟨midpointCut, ⟨ordered.le, le_rfl⟩, ?_⟩
      simpa [density] using mul_pos (by norm_num : (0 : ℝ) < 2) positiveCut
  simpa using positive

end

end Max.NearTangentSlabMidpoint

/-- info: 'Max.NearTangentSlabMidpoint.splitWork_at_midpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMidpoint.splitWork_at_midpoint_error

/-- info: 'Max.NearTangentSlabMidpoint.amplitude_sq_le_energy_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMidpoint.amplitude_sq_le_energy_product

/-- info: 'Max.NearTangentSlabMidpoint.midpoint_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMidpoint.midpoint_certificate

/-- info: 'Max.NearTangentSlabMidpoint.omission_only_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMidpoint.omission_only_rejected

/-- info: 'Max.NearTangentSlabMidpoint.midpoint_constant_residual_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabMidpoint.midpoint_constant_residual_positive
