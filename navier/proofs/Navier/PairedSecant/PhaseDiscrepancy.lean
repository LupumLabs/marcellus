import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Semantics.NearestRounding

/-! The period-two nearest-even residual and the discrepancy of a finite signed phase sample. -/

namespace Navier.PairedSecant.PhaseDiscrepancy

open Filter MeasureTheory Set Navier.Semantics
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*}

/-- The normalized rounding residual at twice the phase `θ ∈ [0, 1)`. -/
def residual (θ : ℝ) : ℝ :=
  -2 * θ + (if 1 / 4 < θ then 1 else 0) + (if 3 / 4 ≤ θ then 1 else 0)

theorem residual_midpoints : residual (1 / 4) = -(1 / 2) ∧ residual (3 / 4) = 1 / 2 := by
  norm_num [residual]

theorem abs_residual_le {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) : |residual θ| ≤ 1 / 2 := by
  rcases hθ with ⟨hzero, hone⟩
  unfold residual
  split_ifs <;> apply abs_le.2 <;> constructor <;> linarith

/-- The signed cumulative weight through `t`, centered by the total weight times `t`. -/
def discrepancyRight (s : Finset ι) (weight phase : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ s, if phase i ≤ t then weight i else 0) - (∑ i ∈ s, weight i) * t

/-- The signed cumulative weight strictly before `t`, with the same linear centering. -/
def discrepancyLeft (s : Finset ι) (weight phase : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ s, if phase i < t then weight i else 0) - (∑ i ∈ s, weight i) * t

/-- The endpoints and the distinct phase atoms of the finite sample. -/
def breakpoints (s : Finset ι) (phase : ι → ℝ) : Finset ℝ := by
  classical
  exact {0, 1} ∪ s.image phase

/-- Between consecutive breakpoints the discrepancy is affine between the two checked limits. -/
theorem abs_discrepancyRight_le_of_breakpoints {s : Finset ι} {weight phase : ι → ℝ} {d : ℝ}
    (hphase : ∀ i ∈ s, phase i ∈ Ico (0 : ℝ) 1)
    (hcheck : ∀ t ∈ breakpoints s phase,
      |discrepancyRight s weight phase t| ≤ d ∧ |discrepancyLeft s weight phase t| ≤ d) :
    ∀ t ∈ Icc (0 : ℝ) 1, |discrepancyRight s weight phase t| ≤ d := by
  classical
  intro t ht
  by_cases hbreak : t ∈ breakpoints s phase
  · exact (hcheck t hbreak).1
  have hatom (i : ι) (hi : i ∈ s) : phase i ∈ breakpoints s phase := by
    unfold breakpoints
    exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem phase hi))
  let before := (breakpoints s phase).filter (fun u ↦ u ∈ Icc 0 t)
  let after := (breakpoints s phase).filter (fun u ↦ u ∈ Icc t 1)
  have hbefore : before.Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨by simp [breakpoints], le_rfl, ht.1⟩⟩
  have hafter : after.Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨by simp [breakpoints], ht.2, le_rfl⟩⟩
  let l := before.max' hbefore
  let u := after.min' hafter
  obtain ⟨hl, hlIcc⟩ := Finset.mem_filter.mp (Finset.max'_mem before hbefore)
  obtain ⟨hu, huIcc⟩ := Finset.mem_filter.mp (Finset.min'_mem after hafter)
  have hlt : l ≤ t := hlIcc.2
  have htu : t < u := lt_of_le_of_ne huIcc.1 (fun h ↦ hbreak (h.symm ▸ hu))
  have hleft : (∑ i ∈ s, if phase i ≤ l then weight i else 0) =
      ∑ i ∈ s, if phase i ≤ t then weight i else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases h : phase i ≤ t
    · have hli : phase i ≤ l := Finset.le_max' before (phase i)
        (Finset.mem_filter.2 ⟨hatom i hi, (hphase i hi).1, h⟩)
      rw [if_pos hli, if_pos h]
    · rw [if_neg (fun hli ↦ h (hli.trans hlt)), if_neg h]
  have hright : (∑ i ∈ s, if phase i < u then weight i else 0) =
      ∑ i ∈ s, if phase i ≤ t then weight i else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases h : phase i ≤ t
    · rw [if_pos (h.trans_lt htu), if_pos h]
    · have hui : u ≤ phase i := Finset.min'_le after (phase i)
        (Finset.mem_filter.2 ⟨hatom i hi, (lt_of_not_ge h).le, (hphase i hi).2.le⟩)
      rw [if_neg (not_lt_of_ge hui), if_neg h]
  have hlow := (hcheck l hl).1
  have hhigh := (hcheck u hu).2
  unfold discrepancyRight at hlow ⊢
  unfold discrepancyLeft at hhigh
  rw [hleft] at hlow
  rw [hright] at hhigh
  obtain ⟨hlo₁, hlo₂⟩ := abs_le.1 hlow
  obtain ⟨hhi₁, hhi₂⟩ := abs_le.1 hhigh
  rcases le_total 0 (∑ i ∈ s, weight i) with hmass | hmass
  · have hlo := mul_le_mul_of_nonneg_left hlt hmass
    have hhi := mul_le_mul_of_nonneg_left htu.le hmass
    exact abs_le.2 ⟨by linarith only [hhi₁, hhi], by linarith only [hlo₂, hlo]⟩
  · have hlo := mul_le_mul_of_nonpos_left hlt hmass
    have hhi := mul_le_mul_of_nonpos_left htu.le hmass
    exact abs_le.2 ⟨by linarith only [hlo₁, hlo], by linarith only [hhi₂, hhi]⟩

/-- The residual contribution of the finite sample with its signed weights. -/
def pairing (s : Finset ι) (weight phase : ι → ℝ) : ℝ :=
  ∑ i ∈ s, weight i * residual (phase i)

/-- From below, the finite sum stabilizes to the cumulative weight strictly before `t`. -/
theorem tendsto_discrepancyRight_left (s : Finset ι) (weight phase : ι → ℝ) (t : ℝ) :
    Tendsto (discrepancyRight s weight phase) (𝓝[<] t)
      (𝓝 (discrepancyLeft s weight phase t)) := by
  have steps : ∀ᶠ u in 𝓝[<] t, ∀ i ∈ s,
      (if phase i ≤ u then weight i else 0) = (if phase i < t then weight i else 0) := by
    refine (eventually_all_finset s).2 ?_
    intro i _
    by_cases hi : phase i < t
    · filter_upwards [Ioo_mem_nhdsLT hi] with u hu
      rw [if_pos hu.1.le, if_pos hi]
    · filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      rw [if_neg (not_le.mpr (lt_of_lt_of_le hu (not_lt.mp hi))), if_neg hi]
  have linear : Continuous fun u : ℝ ↦
      (∑ i ∈ s, if phase i < t then weight i else 0) - (∑ i ∈ s, weight i) * u :=
    continuous_const.sub (continuous_const.mul continuous_id)
  refine (linear.continuousAt (x := t)).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [steps] with u hu
  rw [discrepancyRight, Finset.sum_congr rfl hu]

theorem abs_discrepancyLeft_le {s : Finset ι} {weight phase : ι → ℝ} {d t : ℝ}
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, |discrepancyRight s weight phase u| ≤ d)
    (ht : t ∈ Ioc (0 : ℝ) 1) : |discrepancyLeft s weight phase t| ≤ d := by
  refine le_of_tendsto (tendsto_discrepancyRight_left s weight phase t).abs ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
  exact hbound u ⟨hu.1.le, hu.2.le.trans ht.2⟩

private theorem intervalIntegrable_weightedStep (u w : ℝ) :
    IntervalIntegrable (fun t ↦ if u ≤ t then w else 0) volume (0 : ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hfun : (Ici u).indicator (fun _ ↦ w) = (fun t ↦ if u ≤ t then w else 0) := by
    funext t
    simp [Set.indicator]
  rw [← hfun]
  exact (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ici

private theorem integral_weightedStep {u : ℝ} (w : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, if u ≤ t then w else 0) = w * (1 - u) := by
  have hs : Ioi u ∩ Ioc (0 : ℝ) 1 = Ioc u 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans_lt h.1, h.2⟩⟩
  calc
    (∫ t in (0 : ℝ)..1, if u ≤ t then w else 0) =
        ∫ t in (0 : ℝ)..1, (Ioi u).indicator (fun _ ↦ w) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne u] with t ht _
      simp [Set.indicator, lt_iff_le_and_ne, Ne.symm ht]
    _ = ∫ _ in u..1, w := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_indicator
        measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hs,
        ← intervalIntegral.integral_of_le hu.2]
    _ = w * (1 - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Area of the centered cumulative function, allowing negative weights and nonzero total weight. -/
theorem integral_discrepancyRight {s : Finset ι} {weight phase : ι → ℝ}
    (hphase : ∀ i ∈ s, phase i ∈ Ico (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, discrepancyRight s weight phase t) =
      (∑ i ∈ s, weight i) / 2 - ∑ i ∈ s, weight i * phase i := by
  have hstep (i : ι) (_ : i ∈ s) := intervalIntegrable_weightedStep (phase i) (weight i)
  have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, if phase i ≤ t then weight i else 0)
      volume (0 : ℝ) 1 := by
    have heq : (fun t : ℝ ↦ ∑ i ∈ s, if phase i ≤ t then weight i else 0) =
        ∑ i ∈ s, fun t : ℝ ↦ if phase i ≤ t then weight i else 0 := by
      funext t
      simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum s hstep
  have hlinear : IntervalIntegrable (fun t ↦ (∑ i ∈ s, weight i) * t) volume (0 : ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have harea : (∑ i ∈ s, ∫ t in (0 : ℝ)..1, if phase i ≤ t then weight i else 0) =
      ∑ i ∈ s, weight i * (1 - phase i) :=
    Finset.sum_congr rfl fun i hi ↦
      integral_weightedStep (weight i) ⟨(hphase i hi).1, (hphase i hi).2.le⟩
  unfold discrepancyRight
  rw [intervalIntegral.integral_sub hsum hlinear,
    intervalIntegral.integral_finsetSum hstep, harea, intervalIntegral.integral_const_mul,
    integral_id]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- The two different one-sided evaluations retain the exact mass at both midpoint ties. -/
theorem pairing_eq_integral {s : Finset ι} {weight phase : ι → ℝ}
    (hphase : ∀ i ∈ s, phase i ∈ Ico (0 : ℝ) 1) :
    pairing s weight phase = 2 * (∫ t in (0 : ℝ)..1, discrepancyRight s weight phase t) -
      discrepancyRight s weight phase (1 / 4) - discrepancyLeft s weight phase (3 / 4) := by
  have hterm (i : ι) : weight i * residual (phase i) =
      2 * weight i - 2 * (weight i * phase i) -
        (if phase i ≤ 1 / 4 then weight i else 0) - (if phase i < 3 / 4 then weight i else 0) := by
    have hfirst : weight i * (if (1 : ℝ) / 4 < phase i then 1 else 0) =
        weight i - (if phase i ≤ 1 / 4 then weight i else 0) := by
      by_cases h : (1 : ℝ) / 4 < phase i
      · rw [if_pos h, if_neg (not_le_of_gt h), mul_one, sub_zero]
      · rw [if_neg h, if_pos (le_of_not_gt h), mul_zero, sub_self]
    have hsecond : weight i * (if (3 : ℝ) / 4 ≤ phase i then 1 else 0) =
        weight i - (if phase i < 3 / 4 then weight i else 0) := by
      by_cases h : (3 : ℝ) / 4 ≤ phase i
      · rw [if_pos h, if_neg (not_lt_of_ge h), mul_one, sub_zero]
      · rw [if_neg h, if_pos (lt_of_not_ge h), mul_zero, sub_self]
    simp only [residual, mul_add, hfirst, hsecond]
    ring
  rw [integral_discrepancyRight hphase]
  simp only [pairing, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    discrepancyRight, discrepancyLeft]
  ring

/-- A uniform bound for the right discrepancy gives the `4 * d` bound on its residual pairing. -/
theorem abs_pairing_le {s : Finset ι} {weight phase : ι → ℝ} {d : ℝ}
    (hphase : ∀ i ∈ s, phase i ∈ Ico (0 : ℝ) 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, |discrepancyRight s weight phase t| ≤ d) :
    |pairing s weight phase| ≤ 4 * d := by
  have hint : |∫ t in (0 : ℝ)..1, discrepancyRight s weight phase t| ≤ d := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := d) (f := discrepancyRight s weight phase) (fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact Real.norm_eq_abs _ ▸ hbound t ⟨ht.1.le, ht.2⟩)
    simpa [Real.norm_eq_abs] using hn
  have hquarter := hbound (1 / 4) (by norm_num [mem_Icc])
  have hthreeQuarter := abs_discrepancyLeft_le hbound (t := 3 / 4) (by norm_num [mem_Ioc])
  rw [pairing_eq_integral hphase]
  obtain ⟨hi₁, hi₂⟩ := abs_le.1 hint
  obtain ⟨hq₁, hq₂⟩ := abs_le.1 hquarter
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 hthreeQuarter
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Using the same one-sided evaluation twice gives a spurious unit contribution. -/
theorem midpoint_wrong_sides_counterexample :
    let s : Finset Bool := Finset.univ
    let weight : Bool → ℝ := fun _ ↦ 1
    let phase : Bool → ℝ := fun upper ↦ if upper then 3 / 4 else 1 / 4
    pairing s weight phase = 0 ∧
      2 * (∫ t in (0 : ℝ)..1, discrepancyRight s weight phase t) -
        discrepancyLeft s weight phase (1 / 4) - discrepancyLeft s weight phase (3 / 4) = 1 ∧
      2 * (∫ t in (0 : ℝ)..1, discrepancyRight s weight phase t) -
        discrepancyRight s weight phase (1 / 4) - discrepancyRight s weight phase (3 / 4) = -1 := by
  dsimp only
  have hphase : ∀ i ∈ (Finset.univ : Finset Bool),
      (if i then 3 / 4 else 1 / 4) ∈ Ico (0 : ℝ) 1 := by
    intro i _
    cases i <;> norm_num [mem_Ico]
  rw [integral_discrepancyRight hphase]
  simp only [pairing, discrepancyRight, discrepancyLeft, Fintype.sum_bool]
  norm_num [residual]

/-- Arbitrarily many balanced midpoint pairs can carry the same signed residual pairing. -/
theorem balanced_unweighted_pairing_counterexample (n : ℕ) (hn : 0 < n) :
    ∃ (s : Finset (ℕ × Bool)) (weight phase : ℕ × Bool → ℝ),
      (∀ i ∈ s, phase i ∈ Ico (0 : ℝ) 1) ∧
      (∑ i ∈ s, if phase i = 1 / 4 then (1 : ℕ) else 0) = n ∧
      (∑ i ∈ s, if phase i = 3 / 4 then (1 : ℕ) else 0) = n ∧
      pairing s (fun _ ↦ 1) phase = 0 ∧
      (∑ i ∈ s, weight i) = 0 ∧ (∑ i ∈ s, |weight i|) = 1 ∧
      pairing s weight phase = 1 / 2 := by
  let w : ℝ := 1 / (2 * (n : ℝ))
  let phase : ℕ × Bool → ℝ := fun i ↦ if i.2 then 3 / 4 else 1 / 4
  let weight : ℕ × Bool → ℝ := fun i ↦ if i.2 then w else -w
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hscale : (n : ℝ) * w = 1 / 2 := by
    dsimp [w]
    field_simp
  refine ⟨Finset.range n ×ˢ Finset.univ, weight, phase, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ _
    cases b <;> norm_num [phase, mem_Ico]
  · simp only [Finset.sum_product, Fintype.sum_bool]
    norm_num [phase]
  · simp only [Finset.sum_product, Fintype.sum_bool]
    norm_num [phase]
  · simp only [pairing, Finset.sum_product, Fintype.sum_bool]
    norm_num [phase, residual]
  · simp only [Finset.sum_product, Fintype.sum_bool]
    simp [weight]
  · simp only [Finset.sum_product, Fintype.sum_bool]
    simp [weight, abs_of_nonneg hw, nsmul_eq_mul]
    linarith only [hscale]
  · simp only [pairing, Finset.sum_product, Fintype.sum_bool]
    norm_num [weight, phase, residual, nsmul_eq_mul]
    linarith only [hscale]

/-- The phase of a nonnegative ratio represented by lower quotient, remainder, and denominator. -/
def quotientPhase (q r d : ℕ) : ℝ := ((↑(q % 2) : ℝ) + (r : ℝ) / d) / 2

private theorem remainder_fraction_bounds {r d : ℕ} (hrd : r < d) :
    0 ≤ (r : ℝ) / d ∧ (r : ℝ) / d < 1 := by
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hrd
  have hr : (r : ℝ) < (d : ℝ) := by exact_mod_cast hrd
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_lt_iff₀ hd).2 (by simpa using hr)⟩

theorem quotientPhase_mem_Ico {q r d : ℕ} (hrd : r < d) :
    quotientPhase q r d ∈ Ico (0 : ℝ) 1 := by
  have hparity : (↑(q % 2) : ℝ) ≤ 1 := by
    exact_mod_cast (show q % 2 ≤ 1 by omega)
  have hnonneg : 0 ≤ (↑(q % 2) : ℝ) := Nat.cast_nonneg _
  obtain ⟨hlo, hhi⟩ := remainder_fraction_bounds hrd
  unfold quotientPhase
  exact ⟨by linarith, by linarith⟩

/-- Twice the phase is the remainder after subtracting an even integer from the ratio. -/
theorem quotientPhase_period_two (q r d : ℕ) :
    (q : ℝ) + (r : ℝ) / d = 2 * (↑(q / 2) : ℝ) + 2 * quotientPhase q r d := by
  have hq : (↑(q % 2) : ℝ) + 2 * (↑(q / 2) : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.mod_add_div q 2
  unfold quotientPhase
  linarith

theorem residual_quotientPhase {q r d : ℕ} (hrd : r < d) :
    residual (quotientPhase q r d) =
      (NearestRounding.quotient q r d : ℝ) - ((q : ℝ) + (r : ℝ) / d) := by
  let x : ℝ := (r : ℝ) / d
  have hx := remainder_fraction_bounds hrd
  change 0 ≤ x ∧ x < 1 at hx
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hrd
  have hlt : 1 / 2 < x ↔ d - r < r := by
    dsimp [x]
    rw [lt_div_iff₀ hd]
    have hdouble : (1 : ℝ) / 2 * d < r ↔ (d : ℝ) < (r : ℝ) + (r : ℝ) := by
      constructor <;> intro h <;> linarith
    rw [hdouble, ← Nat.cast_add, Nat.cast_lt]
    omega
  have hle : 1 / 2 ≤ x ↔ d - r ≤ r := by
    dsimp [x]
    rw [le_div_iff₀ hd]
    have hdouble : (1 : ℝ) / 2 * d ≤ r ↔ (d : ℝ) ≤ (r : ℝ) + (r : ℝ) := by
      constructor <;> intro h <;> linarith
    rw [hdouble, ← Nat.cast_add, Nat.cast_le]
    omega
  have hdelta : (NearestRounding.quotient q r d : ℝ) - ((q : ℝ) + x) =
      -x + (if NearestRounding.RoundUp q r d then 1 else 0) := by
    unfold NearestRounding.quotient
    split_ifs <;> push_cast <;> ring
  change residual (((↑(q % 2) : ℝ) + x) / 2) =
    (NearestRounding.quotient q r d : ℝ) - ((q : ℝ) + x)
  rw [hdelta]
  rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq | hq
  · have hup : NearestRounding.RoundUp q r d ↔ 1 / 4 < x / 2 := by
      simp only [NearestRounding.RoundUp, hq, zero_ne_one, and_false, or_false, ← hlt]
      constructor <;> intro h <;> linarith
    have hupper : ¬ (3 : ℝ) / 4 ≤ x / 2 := by linarith [hx.2]
    simp only [residual, hq, Nat.cast_zero, zero_add, if_neg hupper, hup]
    ring
  · have hup : NearestRounding.RoundUp q r d ↔ 3 / 4 ≤ (1 + x) / 2 := by
      have hnatural : NearestRounding.RoundUp q r d ↔ d - r ≤ r := by
        unfold NearestRounding.RoundUp
        omega
      rw [hnatural, ← hle]
      constructor <;> intro h <;> linarith
    have hlower : (1 : ℝ) / 4 < (1 + x) / 2 := by linarith [hx.1]
    simp only [residual, hq, Nat.cast_one, if_pos hlower, hup]
    ring

/-- A nearest-even certificate for the exact natural ratio supplies this signed residual. -/
theorem residual_eq_nearestEven {n q r d k : ℕ} (hn : n = q * d + r) (hrd : r < d)
    (hk : NearestRounding.NearestEven n d k) :
    residual (quotientPhase q r d) = (k : ℝ) - (n : ℝ) / d := by
  have hround := NearestRounding.unique (Nat.zero_lt_of_lt hrd)
    (NearestRounding.quotient_spec hn hrd) hk
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hrd).ne'
  rw [residual_quotientPhase hrd, hround, hn, Nat.cast_add, Nat.cast_mul]
  field_simp

end

end Navier.PairedSecant.PhaseDiscrepancy

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.abs_residual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.abs_residual_le

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.pairing_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.pairing_eq_integral

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.abs_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.abs_pairing_le

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.abs_discrepancyRight_le_of_breakpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.abs_discrepancyRight_le_of_breakpoints

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.midpoint_wrong_sides_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.midpoint_wrong_sides_counterexample

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.balanced_unweighted_pairing_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.balanced_unweighted_pairing_counterexample

/-- info: 'Navier.PairedSecant.PhaseDiscrepancy.residual_eq_nearestEven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseDiscrepancy.residual_eq_nearestEven
