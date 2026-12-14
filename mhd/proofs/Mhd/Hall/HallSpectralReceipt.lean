import Mhd.Hall.HallGuideFormBound
import Mhd.Hall.HallGuidePeriodGap
import Mhd.Hall.HallSpectralTail
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Mhd.HallSpectralTail

open MeasureTheory
open HallAdjoint (Triple)
open HallGuideCovariance (metricPair_nativeGuideOperator nativeGuideOperator)
open HallGuideFormBound (FirstDifferenceBound formCap formCap_nonneg nativeGuideOperator_le)
open HallGuideStress (axisSpacing axisWrap)
open HallTerminalObservation (nativeGuideRate nativeSize)
open NativeHallGuide (Grid forwardDifference)

/-- An integer checker can enclose the sharp spatial radius without
approximating the square root. The radius word is decoded with denominator `D`. -/
theorem radius_of_squared_words (D c e cScale eScale kNum kDen radius : ℕ)
    (hD : 0 < D) (hcScale : 0 < cScale) (heScale : 0 < eScale)
    (hkNum : 0 < kNum) (hkDen : 0 < kDen)
    (hcheck : 4 * (D * c * e * kDen ^ 2) ^ 2 ≤
      3 * (radius * cScale * eScale * kNum ^ 2) ^ 2) :
    (2 / Real.sqrt 3) * ((c : ℝ) / cScale) * ((e : ℝ) / eScale) / ((kNum : ℝ) / kDen) ^ 2 ≤
      (radius : ℝ) / D := by
  have h₁ : 4 * ((D : ℝ) * c * e * kDen ^ 2) ^ 2 ≤
      3 * ((radius : ℝ) * cScale * eScale * kNum ^ 2) ^ 2 := by exact_mod_cast hcheck
  let a : ℝ := (D : ℝ) * c * e * kDen ^ 2
  let b : ℝ := (radius : ℝ) * cScale * eScale * kNum ^ 2
  have hAB : (2 * a) ^ 2 ≤ (Real.sqrt 3 * b) ^ 2 := by
    calc
      (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      _ ≤ 3 * b ^ 2 := h₁
      _ = (Real.sqrt 3 * b) ^ 2 := by
        calc
          3 * b ^ 2 = Real.sqrt (3 : ℝ) ^ 2 * b ^ 2 := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
          _ = _ := (mul_pow _ _ _).symm
  have hle := le_of_sq_le_sq hAB (show 0 ≤ Real.sqrt 3 * b by dsimp [b]; positivity)
  have hpD : (0 : ℝ) < D := by exact_mod_cast hD
  have hpc : (0 : ℝ) < cScale := by exact_mod_cast hcScale
  have hpe : (0 : ℝ) < eScale := by exact_mod_cast heScale
  have hpN : (0 : ℝ) < kNum := by exact_mod_cast hkNum
  have hpDen : (0 : ℝ) < kDen := by exact_mod_cast hkDen
  have hsqrt : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  let denominator : ℝ := Real.sqrt 3 * cScale * eScale * (kNum : ℝ) ^ 2 * D
  calc
    _ = 2 * a / denominator := by dsimp [a, denominator]; field_simp
    _ ≤ Real.sqrt 3 * b / denominator := div_le_div_of_nonneg_right hle (by dsimp [denominator]; positivity)
    _ = _ := by dsimp [b, denominator]; field_simp

/-- The squared word check yields the spatial premise for the streaming ledger.
The derivative cap and cutoff are witnesses for the native operator and projector. -/
theorem native_window_tail_of_squared_words {Site : Type*} [Fintype Site]
    (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (D c e cScale eScale kNum kDen radius : ℕ)
    (hD : 0 < D) (hcScale : 0 < cScale) (heScale : 0 < eScale)
    (hkNum : 0 < kNum) (hkDen : 0 < kDen)
    (hcheck : 4 * (D * c * e * kDen ^ 2) ^ 2 ≤
      3 * (radius * cScale * eScale * kNum ^ 2) ^ 2)
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid}
    (hP : CutoffWitness grid ((kNum : ℝ) / kDen) P)
    (hderiv : ∀ v : ExactSector grid,
      currentSize grid (nativeGuideOperator grid k guide v) ≤
        ((c : ℝ) / cScale) * currentSize grid v)
    (z : ℝ → ExactSector grid) {a b exchange : ℝ} (hab : a ≤ b)
    (hfull : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (z t)) volume a b)
    (hretained : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (P (z t))) volume a b)
    (hcurrent : IntervalIntegrable (fun t ↦ currentSize grid (z t) ^ 2) volume a b)
    (hbudget : (∫ t in a..b, currentSize grid (z t) ^ 2) ≤ (e : ℝ) / eScale)
    (hbalance : exchange = ∫ t in a..b, nativeGuideRate grid k guide (z t)) :
    |exchange - (∫ t in a..b, nativeGuideRate grid k guide (P (z t)))| ≤ (radius : ℝ) / D := by
  have hK : 0 < (kNum : ℝ) / kDen := div_pos (by exact_mod_cast hkNum) (by exact_mod_cast hkDen)
  have hC : RepresentsGuideForm grid k guide (nativeGuideOperator grid k guide) :=
    fun u v ↦ (metricPair_nativeGuideOperator grid k guide u v).symm
  exact (native_window_tail hK (by positivity) hP hC hderiv z hab hfull hretained hcurrent
    hbudget hbalance).trans (radius_of_squared_words D c e cScale eScale kNum kDen radius
    hD hcScale heScale hkNum hkDen hcheck)

/-- Both witnesses concern the same signed array at its native cell anchors. A row of
`second` bounds the first differences of one forward difference of the original array. -/
structure GuideSampleBounds {Site : Type*} (grid : Grid Site) (k : Site → ℝ)
    (first : Fin 3 → ℝ) (second : Fin 3 → Fin 3 → ℝ) : Prop where
  first_le : FirstDifferenceBound grid k first
  second_le : ∀ i, FirstDifferenceBound grid
    (forwardDifference (axisWrap grid i) (axisSpacing grid i) k) (second i)

/-- A homogeneous current-norm cap decoded from first and second sample differences
and a positive lower bound on the native current on the exact sector. -/
noncomputable def sampleDerivativeCap {Site : Type*} (grid : Grid Site) (guide : Triple)
    (first : Fin 3 → ℝ) (second : Fin 3 → Fin 3 → ℝ) (σ : ℝ) : ℝ :=
  formCap grid guide first + Real.sqrt (∑ i, formCap grid guide (second i) ^ 2) / σ

theorem nativeGuideOperator_current_le_of_sample_differences {Site : Type*} [Fintype Site]
    (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {first : Fin 3 → ℝ} {second : Fin 3 → Fin 3 → ℝ}
    (hsamples : GuideSampleBounds grid k first second)
    {σ : ℝ} (hσ : 0 < σ)
    (hgap : ∀ v : ExactSector grid, σ * nativeSize grid v ≤ currentSize grid v)
    (v : ExactSector grid) :
    currentSize grid (nativeGuideOperator grid k guide v) ≤
      sampleDerivativeCap grid guide first second σ * currentSize grid v := by
  exact HallGuideCurrentBound.nativeGuideOperator_current_le_of_gap
    (formCap_nonneg grid guide first hsamples.first_le.nonneg)
    (nativeGuideOperator_le grid k guide first hsamples.first_le)
    (fun i ↦ nativeGuideOperator_le grid _ guide (second i) (hsamples.second_le i))
    hσ hgap v

/-- When the grid is supplied with checked wrap periods, its lower current gap
can be derived inside Lean from the grid geometry. -/
theorem nativeGuideOperator_current_le_of_wrapPeriods {Site : Type*} [Fintype Site]
    (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    {first : Fin 3 → ℝ} {second : Fin 3 → Fin 3 → ℝ}
    (hsamples : GuideSampleBounds grid k first second)
    (periods : HallGuidePeriodGap.WrapPeriods grid) (v : ExactSector grid) :
    currentSize grid (nativeGuideOperator grid k guide v) ≤
      sampleDerivativeCap grid guide first second periods.length⁻¹ * currentSize grid v :=
  nativeGuideOperator_current_le_of_sample_differences grid k guide hsamples
    (inv_pos.mpr periods.length_pos) periods.current_gap v

/-- The outward radius word follows from sample-difference evidence and the exact-sector
gap. The cap word must enclose the derived current cap. The cutoff and window still
refer to the same native operator and the same true-current budget. -/
theorem native_window_tail_of_sample_differences {Site : Type*} [Fintype Site]
    (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (D c e cScale eScale kNum kDen radius : ℕ)
    (hD : 0 < D) (hcScale : 0 < cScale) (heScale : 0 < eScale)
    (hkNum : 0 < kNum) (hkDen : 0 < kDen)
    (hcheck : 4 * (D * c * e * kDen ^ 2) ^ 2 ≤
      3 * (radius * cScale * eScale * kNum ^ 2) ^ 2)
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid}
    (hP : CutoffWitness grid ((kNum : ℝ) / kDen) P)
    {first : Fin 3 → ℝ} {second : Fin 3 → Fin 3 → ℝ}
    (hsamples : GuideSampleBounds grid k first second)
    {σ : ℝ} (hσ : 0 < σ)
    (hgap : ∀ v : ExactSector grid, σ * nativeSize grid v ≤ currentSize grid v)
    (hcap : sampleDerivativeCap grid guide first second σ ≤ (c : ℝ) / cScale)
    (z : ℝ → ExactSector grid) {a b exchange : ℝ} (hab : a ≤ b)
    (hfull : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (z t)) volume a b)
    (hretained : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (P (z t))) volume a b)
    (hcurrent : IntervalIntegrable (fun t ↦ currentSize grid (z t) ^ 2) volume a b)
    (hbudget : (∫ t in a..b, currentSize grid (z t) ^ 2) ≤ (e : ℝ) / eScale)
    (hbalance : exchange = ∫ t in a..b, nativeGuideRate grid k guide (z t)) :
    |exchange - (∫ t in a..b, nativeGuideRate grid k guide (P (z t)))| ≤ (radius : ℝ) / D := by
  refine native_window_tail_of_squared_words grid k guide D c e cScale eScale kNum kDen radius
    hD hcScale heScale hkNum hkDen hcheck hP ?_ z hab hfull hretained hcurrent hbudget hbalance
  intro v
  exact (nativeGuideOperator_current_le_of_sample_differences grid k guide hsamples hσ hgap v).trans
    (mul_le_mul_of_nonneg_right hcap (HallMidpoint.nativeSize_nonneg grid _))

/-- info: 'Mhd.HallSpectralTail.radius_of_squared_words' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radius_of_squared_words

/-- info: 'Mhd.HallSpectralTail.native_window_tail_of_squared_words' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_window_tail_of_squared_words

/-- info: 'Mhd.HallSpectralTail.native_window_tail_of_sample_differences' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_window_tail_of_sample_differences

end Mhd.HallSpectralTail
