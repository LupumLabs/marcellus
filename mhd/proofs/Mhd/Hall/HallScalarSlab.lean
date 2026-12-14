import Mhd.Hall.HallStreamingCoverage
import Mhd.Hall.HallStreamingProducerControl

/-!
# Signed Hall slab integrals from a retained trajectory tube

The exact path and comparator use the same retained linear map. A certified tube
on its range bounds the quadratic rate difference. Only this correction is integrated
in absolute value. The comparator contributes its signed area to the streaming slab.
-/

namespace Mhd.HallScalarSlab

open MeasureTheory Set
open HallAdjoint (Triple)
open HallStreamingCoverage (Slab CoversSlab)
open HallTerminalObservation (nativeGuideForm nativeGuideForm_eq_rate nativeGuideRate nativeSize)
open NativeHallGuide (Density Grid)

section Native

variable {Site : Type*} [Fintype Site]
variable (grid : Grid Site) (k : Site → ℝ) (guide : Triple)

/-- Polarization leaves a mixed term and the quadratic rate of the error itself. -/
theorem native_rate_add_sub (v e : Density Site) :
    nativeGuideRate grid k guide (v + e) - nativeGuideRate grid k guide v =
      2 * nativeGuideForm grid k guide v e + nativeGuideForm grid k guide e e := by
  have hsymm : nativeGuideForm grid k guide e v = nativeGuideForm grid k guide v e := by
    simp only [nativeGuideForm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
      add_comm]
  rw [← nativeGuideForm_eq_rate, ← nativeGuideForm_eq_rate]
  simp only [map_add, LinearMap.add_apply]
  rw [hsymm]
  ring

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {S : Submodule ℝ (Density Site)} (P : X →ₗ[ℝ] S)

/-- The form cap is required only on the common retained sector `S`.
The error cap is for the projection of the actual trajectory difference. -/
theorem native_retained_rate_difference (z v : X) {L V η : ℝ} (hL : 0 ≤ L)
    (hForm : ∀ u w : S, |nativeGuideForm grid k guide u w| ≤
      L * nativeSize grid u * nativeSize grid w)
    (hv : nativeSize grid (P v) ≤ V) (he : nativeSize grid (P (z - v)) ≤ η) :
    |nativeGuideRate grid k guide (P z) - nativeGuideRate grid k guide (P v)| ≤
      L * (2 * V + η) * η := by
  have hcap {u w : S} {U W : ℝ} (hu : nativeSize grid u ≤ U) (hw : nativeSize grid w ≤ W) :
      |nativeGuideForm grid k guide u w| ≤ L * U * W :=
    (hForm u w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hL) hw (Real.sqrt_nonneg _)
      (mul_nonneg hL ((Real.sqrt_nonneg _).trans hu)))
  have hsplit : (P z : Density Site) = (P v : Density Site) + (P (z - v) : Density Site) := by
    rw [map_sub, Submodule.coe_sub]
    abel
  rw [hsplit, native_rate_add_sub]
  calc
    _ ≤ |2 * nativeGuideForm grid k guide (P v) (P (z - v))| +
        |nativeGuideForm grid k guide (P (z - v)) (P (z - v))| := abs_add_le ..
    _ ≤ 2 * (L * V * η) + L * η * η := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hcap hv he) (by norm_num)) (hcap he he)
    _ = _ := by ring

/-- The comparator bracket is in signed integral units. The two endpoint comparisons
certify that the supplied center and radius enclose the bracket enlarged by `E`. -/
theorem native_tube_covers_slab (z v : ℝ → X) (V η : ℝ → ℝ) {slab : Slab}
    {L lo hi E den : ℝ} (hab : slab.start ≤ slab.stop) (hDen : 0 < den) (hL : 0 ≤ L)
    (hForm : ∀ u w : S, |nativeGuideForm grid k guide u w| ≤
      L * nativeSize grid u * nativeSize grid w)
    (hv : ∀ t ∈ Icc slab.start slab.stop, nativeSize grid (P (v t)) ≤ V t)
    (he : ∀ t ∈ Icc slab.start slab.stop, nativeSize grid (P (z t - v t)) ≤ η t)
    (hzInt : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (P (z t)))
      volume slab.start slab.stop)
    (hvInt : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (P (v t)))
      volume slab.start slab.stop)
    (hErrInt : IntervalIntegrable (fun t ↦ L * (2 * V t + η t) * η t)
      volume slab.start slab.stop)
    (hArea : (∫ t in slab.start..slab.stop, nativeGuideRate grid k guide (P (v t))) ∈ Icc lo hi)
    (hBudget : (∫ t in slab.start..slab.stop, L * (2 * V t + η t) * η t) ≤ E)
    (hLower : (slab.center : ℝ) - slab.quadrature ≤ (lo - E) * den)
    (hUpper : (hi + E) * den ≤ (slab.center : ℝ) + slab.quadrature) :
    CoversSlab (fun t ↦ nativeGuideRate grid k guide (P (z t))) den slab := by
  let q (x : X) := nativeGuideRate grid k guide (P x)
  have hgap : |(∫ t in slab.start..slab.stop, q (z t)) -
      (∫ t in slab.start..slab.stop, q (v t))| ≤ E := by
    rw [← intervalIntegral.integral_sub hzInt hvInt]
    calc
      _ ≤ ∫ t in slab.start..slab.stop, |q (z t) - q (v t)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in slab.start..slab.stop, L * (2 * V t + η t) * η t :=
        intervalIntegral.integral_mono_on hab (hzInt.sub hvInt).abs hErrInt (fun t ht ↦
          native_retained_rate_difference grid k guide P (z t) (v t) hL hForm (hv t ht) (he t ht))
      _ ≤ E := hBudget
  obtain ⟨hNeg, hPos⟩ := abs_le.mp hgap
  obtain ⟨hLo, hHi⟩ := hArea
  have hLower' := (div_le_iff₀ hDen).mpr hLower
  have hUpper' := (le_div_iff₀ hDen).mpr hUpper
  rw [sub_div] at hLower'
  rw [add_div] at hUpper'
  dsimp only [q] at hNeg hPos
  apply abs_le.mpr
  constructor <;> linarith only [hNeg, hPos, hLo, hHi, hLower', hUpper']

end Native

/-- A uniform comparator cap and tube give a correction proportional to the slab duration. -/
theorem constant_correction_integral (a b L V η : ℝ) :
    (∫ _ : ℝ in a..b, L * (2 * V + η) * η) = (b - a) * L * (2 * V + η) * η := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_unit_monomial (j : ℕ) :
    (∫ s in (0 : ℝ)..1, s ^ j) = 1 / ((j : ℝ) + 1) := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1) / ((j : ℝ) + 1)) (s ^ j) s := by
    refine ((hasDerivAt_pow (j + 1) s).div_const ((j : ℝ) + 1)).congr_deriv ?_
    simp [mul_div_cancel_left₀, show (j : ℝ) + 1 ≠ 0 by positivity]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((continuous_id.pow j).intervalIntegrable 0 1)]
  simp

/-- Integrate a finite power polynomial in normalized slab time before rounding. -/
theorem power_comparator_integral {a b : ℝ} (hab : a < b) (indices : Finset ℕ) (c : ℕ → ℝ) :
    (∫ t in a..b, ∑ j ∈ indices, c j * ((t - a) / (b - a)) ^ j) =
      (b - a) * ∑ j ∈ indices, c j / ((j : ℝ) + 1) := by
  let p (s : ℝ) := ∑ j ∈ indices, c j * s ^ j
  have hτ : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  change (∫ t in a..b, p ((t - a) / (b - a))) = _
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ p (x / (b - a))),
    intervalIntegral.integral_comp_div p hτ]
  simp only [sub_self, zero_div, div_self hτ, smul_eq_mul]
  congr 1
  dsimp only [p]
  rw [intervalIntegral.integral_finsetSum (f := fun j x ↦ c j * x ^ j)
    (fun j _ ↦ (continuous_const.mul (continuous_id.pow j)).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, integral_unit_monomial]
  ring

private theorem zero_reading_iff (rate : ℝ → ℝ) :
    CoversSlab rate 1 ⟨0, 1, 0, 0⟩ ↔ (∫ t in (0 : ℝ)..1, rate t) = 0 := by
  simp [CoversSlab]

/-- On the unit slab the affine rate reverses sign. Its signed integral has radius zero.
The least constant whole-slab rate enclosure is `[-1,1]`. -/
theorem affine_cancellation_control :
    CoversSlab (fun t ↦ 2 * t - 1) 1 ⟨0, 1, 0, 0⟩ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 ∈ Icc (-1) 1) ∧
    ∀ lo hi : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 ∈ Icc lo hi) → 2 ≤ hi - lo := by
  refine ⟨?_, ?_, ?_⟩
  · have h := power_comparator_integral (a := 0) (b := 1) (by norm_num) (Finset.range 2)
      (fun j ↦ if j = 0 then -1 else 2)
    norm_num [Finset.sum_range_succ, sub_eq_add_neg, add_comm] at h
    apply (zero_reading_iff _).mpr
    simpa [sub_eq_add_neg, add_comm] using h
  · intro t ht
    constructor <;> linarith [ht.1, ht.2]
  · intro lo hi h
    have hLeft := (h 0 (by norm_num)).1
    have hRight := (h 1 (by norm_num)).2
    linarith only [hLeft, hRight]

open HallTerminalFixedGrid in
/-- The zero comparator has zero rate and mixed term. Its zero-radius reading
misses the positive exchange of the exact fine-grid orbit. -/
theorem zero_comparator_misses_native_exchange :
    nativeGuideRate fine fineCoefficient guide 0 = 0 ∧
    (∀ t, nativeGuideForm fine fineCoefficient guide 0 (finePath 1 t - NativeHallGuide.constant guide) = 0) ∧
    ¬ CoversSlab (fun t ↦ nativeGuideRate fine fineCoefficient guide
      (finePath 1 t - NativeHallGuide.constant guide)) 1 ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← nativeGuideForm_eq_rate]
    simp
  · intro t
    simp
  · intro h
    have hz : exchange 1 1 = 0 := by
      simpa only [nativeGuideRate, exchange, exchangeRate, sub_add_cancel] using (zero_reading_iff _).mp h
    linarith only [rational_exchange_control.1, hz]

open HallTerminalFixedGrid HallStreamingProducerControl in
/-- Half the exact fine orbit has one quarter of its signed rate. On this slab the
comparator area is strictly positive and the retained tube spends `3/8`. -/
theorem nonzero_native_tube_control :
    (∫ t in (0 : ℝ)..(1 / 65536), nativeGuideRate fine fineCoefficient guide
      ((1 / 2 : ℝ) • (finePath 1 t - NativeHallGuide.constant guide))) ∈
        Icc (3 / 65536) (1 / 16384) ∧
    CoversSlab (exchangeRate 1) 8 ⟨0, 1 / 65536, 1, 4⟩ := by
  let z (t : ℝ) : (⊤ : Submodule ℝ (Density FineSite)) :=
    ⟨finePath 1 t - NativeHallGuide.constant guide, trivial⟩
  let v (t : ℝ) := (1 / 2 : ℝ) • z t
  have hzRate (t : ℝ) : nativeGuideRate fine fineCoefficient guide (z t) = exchangeRate 1 t :=
    fine_native_rate 1 t
  have hvRate (t : ℝ) : nativeGuideRate fine fineCoefficient guide (v t) = exchangeRate 1 t / 4 := by
    change nativeGuideRate fine fineCoefficient guide ((1 / 2 : ℝ) • (z t : Density FineSite)) = _
    rw [← nativeGuideForm_eq_rate]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, nativeGuideForm_eq_rate, hzRate]
    ring
  have hc : Continuous (exchangeRate 1) := by
    rw [show exchangeRate 1 = (fun t ↦ 16 * 1 * Real.cos (Real.sqrt 5 * t)) from
      funext (exchange_rate_eq 1)]
    fun_prop
  have hvInt : IntervalIntegrable (fun t ↦ nativeGuideRate fine fineCoefficient guide (v t))
      volume 0 (1 / 65536) := by
    simpa only [hvRate] using (hc.div_const 4).intervalIntegrable 0 (1 / 65536)
  have hArea : (∫ t in (0 : ℝ)..(1 / 65536), nativeGuideRate fine fineCoefficient guide (v t)) ∈
      Icc (3 / 65536) (1 / 16384) := by
    have h := HallTerminalObservation.integral_mem_enclosure (lo := fun _ ↦ 3) (hi := fun _ ↦ 4)
      (by norm_num) intervalIntegrable_const hvInt intervalIntegrable_const (fun t ht ↦ by
        obtain ⟨hl, hu⟩ := ((fine_slab_rate_envelopes t).1 ⟨ht.1, ht.2.trans (by norm_num)⟩).1
        rw [hvRate]
        constructor <;> linarith)
    convert h using 1
    norm_num [intervalIntegral.integral_const]
  have hvSize (t : ℝ) : nativeSize fine (v t) ≤ 8 := by
    have hPair : NativeHallGuide.metricPair fine (v t) (v t) =
        (1 / 2 : ℝ) ^ 2 * NativeHallGuide.metricPair fine (z t) (z t) := by
      unfold NativeHallGuide.metricPair HallAdjoint.Periodic.pair
      rw [mul_left_comm ((1 / 2 : ℝ) ^ 2) fine.volume]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp [v, HallAdjoint.dot, smul_eq_mul]
      ring
    rw [nativeSize, hPair, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hcap : Real.sqrt (NativeHallGuide.metricPair fine (z t) (z t)) ≤ 16 :=
      fine_fluctuation_cap 1 t (by norm_num)
    linarith
  refine ⟨hArea, ?_⟩
  rw [← funext hzRate]
  refine native_tube_covers_slab fine fineCoefficient guide LinearMap.id z v
    (fun _ ↦ 8) (fun _ ↦ 8) (L := 128) (E := 3 / 8) (by norm_num) (by norm_num) (by norm_num)
    (fun u w ↦ fine_bilinear_cap u w) (fun t _ ↦ hvSize t) ?_
    (funext hzRate ▸ hc.intervalIntegrable _ _) hvInt intervalIntegrable_const
    hArea ?_ (by norm_num) (by norm_num)
  · intro t _
    have he := (sub_smul (1 : ℝ) (1 / 2 : ℝ) (z t)).symm
    rw [one_smul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at he
    rw [show z t - v t = v t from he]
    exact hvSize t
  · norm_num [constant_correction_integral]

/-- info: 'Mhd.HallScalarSlab.native_rate_add_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_rate_add_sub

/-- info: 'Mhd.HallScalarSlab.native_retained_rate_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_retained_rate_difference

/-- info: 'Mhd.HallScalarSlab.native_tube_covers_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_tube_covers_slab

/-- info: 'Mhd.HallScalarSlab.constant_correction_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_correction_integral

/-- info: 'Mhd.HallScalarSlab.power_comparator_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power_comparator_integral

/-- info: 'Mhd.HallScalarSlab.affine_cancellation_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affine_cancellation_control

/-- info: 'Mhd.HallScalarSlab.zero_comparator_misses_native_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_comparator_misses_native_exchange

/-- info: 'Mhd.HallScalarSlab.nonzero_native_tube_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_native_tube_control

end Mhd.HallScalarSlab
