import Mhd.Replay.HallProducerArithmetic
import Mhd.Hall.HallStreamingCoverage
import Mhd.Hall.HallTerminalObservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical interpretation of the streaming Hall producer

A certified rate envelope covers the entire slab. The producer integrates its
endpoints and spends a separate omitted-mode allowance on the full window.
-/

namespace Mhd.HallStreamingProducer

open MeasureTheory Set
open Aeneas Aeneas.Std Result
open Mhd.Generated.HallProducer.hall_producer.kernel
open Mhd.HallProducerArithmetic (slab_words_spec tail_square_threshold_spec covers_radius_spec)
open Mhd.HallStreamingCoverage (CoversSlab)

/-- Reducing the producer words by their common divisors preserves all five
physical inputs to the tail bound. The three caps share one scale, while the
cutoff and clock duration use their own denominators. -/
theorem normalized_evidence_ratios (l f budget scale kNum kDen ticks perUnit : ℕ) :
    let caps := budget.gcd (f.gcd (l.gcd scale))
    let cutoff := kNum.gcd kDen
    let clock := ticks.gcd perUnit
    let ratio (n d : ℕ) : ℝ := (n : ℝ) / d
    ratio (l / caps) (scale / caps) = ratio l scale ∧
    ratio (f / caps) (scale / caps) = ratio f scale ∧
    ratio (budget / caps) (scale / caps) = ratio budget scale ∧
    ratio (kNum / cutoff) (kDen / cutoff) = ratio kNum kDen ∧
    ratio (ticks / clock) (perUnit / clock) = ratio ticks perUnit := by
  let caps := budget.gcd (f.gcd (l.gcd scale))
  have divides : caps ∣ budget.gcd (f.gcd (l.gcd scale)) := dvd_refl caps
  simp only [Nat.dvd_gcd_iff] at divides
  obtain ⟨hb, hf, hl, hs⟩ := divides
  exact ⟨Nat.cast_div_div_div_cancel_right hs hl, Nat.cast_div_div_div_cancel_right hs hf,
    Nat.cast_div_div_div_cancel_right hs hb,
    Nat.cast_div_div_div_cancel_right (Nat.gcd_dvd_right kNum kDen) (Nat.gcd_dvd_left kNum kDen),
    Nat.cast_div_div_div_cancel_right (Nat.gcd_dvd_right ticks perUnit) (Nat.gcd_dvd_left ticks perUnit)⟩

/-- An outward word enclosure of the integral of a constant rate envelope is
valid for any integrable retained rate covered by that envelope. -/
private theorem integral_of_words {a b den ticks perUnit lo hi center radius : ℝ}
    {rate : ℝ → ℝ} (hab : a ≤ b) (hden : 0 < den) (hunit : 0 < perUnit)
    (hwindow : b - a = ticks / perUnit) (hInt : IntervalIntegrable rate volume a b)
    (hRate : ∀ t ∈ Icc a b, rate t ∈ Icc (lo / den) (hi / den))
    (hlo : (center - radius) * perUnit ≤ lo * ticks)
    (hhi : hi * ticks ≤ (center + radius) * perUnit) :
    |(∫ t in a..b, rate t) - center / den| ≤ radius / den := by
  have hArea := HallTerminalObservation.integral_mem_enclosure hab
    intervalIntegrable_const hInt intervalIntegrable_const hRate
  have hLow : (center - radius) / den ≤ (∫ t in a..b, rate t) := by
    calc
      _ = ((center - radius) * perUnit) / (perUnit * den) := by field_simp
      _ ≤ (lo * ticks) / (perUnit * den) :=
        div_le_div_of_nonneg_right hlo (mul_nonneg hunit.le hden.le)
      _ = (b - a) * (lo / den) := by rw [hwindow]; ring
      _ ≤ _ := by simpa only [intervalIntegral.integral_const, smul_eq_mul] using hArea.1
  have hHigh : (∫ t in a..b, rate t) ≤ (center + radius) / den := by
    calc
      _ ≤ (b - a) * (hi / den) := by
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using hArea.2
      _ = (hi * ticks) / (perUnit * den) := by rw [hwindow]; ring
      _ ≤ ((center + radius) * perUnit) / (perUnit * den) :=
        div_le_div_of_nonneg_right hhi (mul_nonneg hunit.le hden.le)
      _ = _ := by field_simp
  rw [sub_div] at hLow
  rw [add_div] at hHigh
  exact abs_le.mpr ⟨by linarith only [hLow], by linarith only [hHigh]⟩

/-- The squared integer budget, interpreted over the reals, covers the
native true-current tail in the positive output scale. -/
private theorem tail_of_squared_budget {l f energy scale kNum kDen ticks perUnit den radius : ℝ}
    (hEnergy : 0 ≤ energy) (hTicks : 0 ≤ ticks) (hScale : 0 < scale)
    (hKNum : 0 < kNum) (hKDen : 0 < kDen) (hUnit : 0 < perUnit) (hDen : 0 < den)
    (hRadius : 0 ≤ radius)
    (hBudget : 4 * den ^ 2 * l ^ 2 * f ^ 2 * energy * ticks * kDen ^ 2 ≤
      radius ^ 2 * (scale ^ 5 * perUnit * kNum ^ 2)) :
    2 * (l / scale) * (f / scale) * Real.sqrt (ticks / perUnit) *
      Real.sqrt (energy / scale) / (kNum / kDen) ≤ radius / den := by
  let divisor := scale ^ 5 * perUnit * kNum ^ 2
  let tail := 2 * (l / scale) * (f / scale) * Real.sqrt (ticks / perUnit) *
    Real.sqrt (energy / scale) / (kNum / kDen)
  have hDivisor : 0 < divisor := by dsimp [divisor]; positivity
  have hSquare : (tail * den) ^ 2 * divisor =
      4 * den ^ 2 * l ^ 2 * f ^ 2 * energy * ticks * kDen ^ 2 := by
    dsimp [tail, divisor]
    simp only [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hTicks hUnit.le),
      Real.sq_sqrt (div_nonneg hEnergy hScale.le)]
    field_simp
    ring
  have hLe : (tail * den) ^ 2 ≤ radius ^ 2 :=
    (mul_le_mul_iff_of_pos_right hDivisor).mp (hSquare.trans_le hBudget)
  exact (le_div_iff₀ hDen).mpr (le_of_sq_le_sq hLe hRadius)

/-- An extracted slab word and radius satisfy the streaming coverage contract
when the supplied envelope bounds the true retained rate throughout the slab. -/
theorem slab_certificate (lower upper : I64) (ticks : U64) (ticksPerUnit : U32) (out : SlabWords)
    (run : slab_words lower upper ticks ticksPerUnit = ok (some out))
    {a b den : ℝ} {rate : ℝ → ℝ} (hDen : 0 < den) (hUnit : 0 < ticksPerUnit.val)
    (hWindow : b - a = (ticks.val : ℝ) / (ticksPerUnit.val : ℝ))
    (hInt : IntervalIntegrable rate volume a b)
    (hRate : ∀ t ∈ Icc a b, rate t ∈ Icc ((lower.val : ℝ) / den) ((upper.val : ℝ) / den)) :
    CoversSlab rate den ⟨a, b, out.center.val, out.quadrature.val⟩ := by
  have hUnitReal : (0 : ℝ) < ticksPerUnit.val := by exact_mod_cast hUnit
  have hab : a ≤ b := by
    rw [← sub_nonneg, hWindow]
    exact div_nonneg (Nat.cast_nonneg _) hUnitReal.le
  obtain ⟨hLo, hHi⟩ := slab_words_spec _ _ _ _ _ run
  refine integral_of_words hab hDen hUnitReal hWindow hInt hRate ?_ ?_
  · exact_mod_cast hLo
  · exact_mod_cast hHi

/-- A checked omitted-mode word covers the full-window difference using the
native tail bound. The producer's squared-current budget is decoded as
`budget / scale`, so the `J₂` of `native_window_tail` is its square root. -/
theorem omitted_certificate (l f budget scale kNum kDen : U32) (ticks : U64)
    (ticksPerUnit : U32) (den : U64) (threshold : U128) (radius : U64)
    (run : tail_square_threshold l f budget scale kNum kDen ticks ticksPerUnit den = ok (some threshold))
    (witness : covers_radius threshold radius = ok true)
    {a b exchange : ℝ} {rate : ℝ → ℝ}
    (hScale : 0 < scale.val) (hKNum : 0 < kNum.val) (hKDen : 0 < kDen.val)
    (hUnit : 0 < ticksPerUnit.val) (hDen : 0 < den.val)
    (hWindow : b - a = (ticks.val : ℝ) / (ticksPerUnit.val : ℝ))
    (hNative : |exchange - (∫ t in a..b, rate t)| ≤
      2 * ((l.val : ℝ) / scale.val) * ((f.val : ℝ) / scale.val) *
        Real.sqrt (b - a) * Real.sqrt ((budget.val : ℝ) / scale.val) /
        ((kNum.val : ℝ) / kDen.val)) :
    |exchange - (∫ t in a..b, rate t)| ≤ (radius.val : ℝ) / den.val := by
  have hThreshold := tail_square_threshold_spec _ _ _ _ _ _ _ _ _ _ run
  have hRadius := covers_radius_spec _ _ witness
  have hBudgetNat := hThreshold.trans
    (Nat.mul_le_mul_right (scale.val ^ 5 * ticksPerUnit.val * kNum.val ^ 2) hRadius)
  have hBudget : 4 * (den.val : ℝ) ^ 2 * l.val ^ 2 * f.val ^ 2 * budget.val * ticks.val * kDen.val ^ 2 ≤
      (radius.val : ℝ) ^ 2 * ((scale.val : ℝ) ^ 5 * ticksPerUnit.val * kNum.val ^ 2) := by
    exact_mod_cast hBudgetNat
  refine hNative.trans ?_
  rw [hWindow]
  exact tail_of_squared_budget (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_pos.mpr hScale)
    (Nat.cast_pos.mpr hKNum) (Nat.cast_pos.mpr hKDen) (Nat.cast_pos.mpr hUnit) (Nat.cast_pos.mpr hDen)
    (Nat.cast_nonneg _) hBudget

open NativeHallGuide (Grid Density current)
open HallTerminalObservation (nativeGuideForm nativeGuideRate nativeSize native_window_tail)

/-- The checked omitted-mode radius covers the exchange lost by projecting a
native fluctuation path. The path and its projection lie in the same sector
`V`, where the bilinear cap holds. The budget bounds the integral of the
squared norm of the ungathered edge current on the full window. -/
theorem native_omitted_certificate {Site : Type*} [Fintype Site] (grid : Grid Site)
    (k : Site → ℝ) (guide : HallAdjoint.Triple) (V : Submodule ℝ (Density Site))
    (P : V →ₗ[ℝ] V) (z : ℝ → V)
    (l f budget scale kNum kDen : U32) (ticks : U64) (ticksPerUnit : U32)
    (den : U64) (threshold : U128) (radius : U64)
    (run : tail_square_threshold l f budget scale kNum kDen ticks ticksPerUnit den = ok (some threshold))
    (witness : covers_radius threshold radius = ok true)
    {a b exchange : ℝ} (hScale : 0 < scale.val) (hKNum : 0 < kNum.val) (hKDen : 0 < kDen.val)
    (hUnit : 0 < ticksPerUnit.val) (hDen : 0 < den.val)
    (hWindow : b - a = (ticks.val : ℝ) / ticksPerUnit.val)
    (hForm : ∀ u v : V, |nativeGuideForm grid k guide u v| ≤
      (l.val : ℝ) / scale.val * nativeSize grid u * nativeSize grid v)
    (hProjection : ∀ v : V, nativeSize grid (P v) ≤ nativeSize grid v)
    (hCap : ∀ t ∈ Icc a b, nativeSize grid (z t) ≤ (f.val : ℝ) / scale.val)
    (hTail : ∀ t ∈ Icc a b, nativeSize grid ((z t - P (z t) : V) : Density Site) ≤
      nativeSize grid (current grid (z t)) / ((kNum.val : ℝ) / kDen.val))
    (hFull : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (z t)) volume a b)
    (hRetained : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (P (z t))) volume a b)
    (hCurrent : IntervalIntegrable (fun t ↦ nativeSize grid (current grid (z t))) volume a b)
    (hCurrentSq : IntervalIntegrable (fun t ↦ nativeSize grid (current grid (z t)) ^ 2) volume a b)
    (hBudget : (∫ t in a..b, nativeSize grid (current grid (z t)) ^ 2) ≤ (budget.val : ℝ) / scale.val)
    (hBalance : exchange = ∫ t in a..b, nativeGuideRate grid k guide (z t)) :
    |exchange - (∫ t in a..b, nativeGuideRate grid k guide (P (z t)))| ≤ (radius.val : ℝ) / den.val := by
  apply omitted_certificate l f budget scale kNum kDen ticks ticksPerUnit den threshold radius
    run witness hScale hKNum hKDen hUnit hDen hWindow
  have hab : a ≤ b := by rw [← sub_nonneg, hWindow]; positivity
  refine native_window_tail grid k guide V P z hab (by positivity) (by positivity) (by positivity)
    (Real.sqrt_nonneg _) hForm hProjection hCap hTail hFull hRetained hCurrent hCurrentSq ?_ hBalance
  rwa [Real.sq_sqrt (by positivity)]

/-- info: 'Mhd.HallStreamingProducer.normalized_evidence_ratios' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalized_evidence_ratios

/-- info: 'Mhd.HallStreamingProducer.slab_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slab_certificate

/-- info: 'Mhd.HallStreamingProducer.omitted_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms omitted_certificate

/-- info: 'Mhd.HallStreamingProducer.native_omitted_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_omitted_certificate

end Mhd.HallStreamingProducer
