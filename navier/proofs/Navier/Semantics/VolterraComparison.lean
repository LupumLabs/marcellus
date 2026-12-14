import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional scalar stability from integrated source-to-sample kernel errors. -/

namespace Navier.Semantics.VolterraComparison

open Set MeasureTheory
open scoped NNReal

noncomputable section

theorem kernel_error_split {a b : ℝ → ℝ} {T δ nearA nearB far : ℝ}
    (cut : δ ∈ Icc 0 T)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (near_a : (∫ u in 0..δ, |a u|) ≤ nearA)
    (near_b : (∫ u in 0..δ, |b u|) ≤ nearB)
    (away : (∫ u in δ..T, |a u - b u|) ≤ far) :
    (∫ u in 0..T, |a u - b u|) ≤ nearA + nearB + far := by
  have left : uIcc 0 δ ⊆ uIcc 0 T := by
    rw [uIcc_of_le cut.1, uIcc_of_le (cut.1.trans cut.2)]
    exact Icc_subset_Icc le_rfl cut.2
  have right : uIcc δ T ⊆ uIcc 0 T := by
    rw [uIcc_of_le cut.2, uIcc_of_le (cut.1.trans cut.2)]
    exact Icc_subset_Icc cut.1 le_rfl
  have near := intervalIntegral.integral_mono cut.1
    ((ha.sub hb).abs.mono_set left) ((ha.abs.add hb.abs).mono_set left)
    (fun u => abs_sub (a u) (b u))
  rw [intervalIntegral.integral_add (ha.abs.mono_set left) (hb.abs.mono_set left)] at near
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((ha.sub hb).abs.mono_set left) ((ha.sub hb).abs.mono_set right)]
  linarith

/-- The kernel may be singular at zero; only its shifted integrals are required. -/
structure History (T : ℝ) where
  initialStock : ℝ
  background : ℝ → ℝ
  kernel : ℝ → ℝ
  rate : ℝ → ℝ
  rate_continuous : ContinuousOn rate (Icc 0 T)
  kernel_integrable : ∀ t ∈ Icc 0 T,
    IntervalIntegrable (fun u => kernel (t - u)) volume 0 t

def History.stock {T : ℝ} (h : History T) (t : ℝ) : ℝ :=
  h.initialStock - ∫ u in 0..t, h.rate u

def History.sample {T : ℝ} (h : History T) (t : ℝ) : ℝ :=
  h.background t + ∫ u in 0..t, h.kernel (t - u) * h.rate u

private theorem rate_continuous_on {T : ℝ} (h : History T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn h.rate (uIcc 0 t) := by
  rw [uIcc_of_le ht.1]
  exact h.rate_continuous.mono (Icc_subset_Icc le_rfl ht.2)

theorem stock_difference {T E : ℝ} (a b : History T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (rate_error : ∀ u ∈ Icc 0 t, |a.rate u - b.rate u| ≤ E) :
    |a.stock t - b.stock t| ≤ |a.initialStock - b.initialStock| + t * E := by
  have integral_bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun u => a.rate u - b.rate u) (C := E) ?_
  · simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at integral_bound
    have ha := (rate_continuous_on a ht).intervalIntegrable (μ := volume)
    have hb := (rate_continuous_on b ht).intervalIntegrable (μ := volume)
    unfold History.stock
    rw [show a.initialStock - (∫ u in 0..t, a.rate u) -
        (b.initialStock - ∫ u in 0..t, b.rate u) =
        (a.initialStock - b.initialStock) -
        ((∫ u in 0..t, a.rate u) - ∫ u in 0..t, b.rate u) by ring,
      ← intervalIntegral.integral_sub ha hb]
    exact (abs_sub _ _).trans (by linarith)
  · intro u hu
    rw [uIoc_of_le ht.1] at hu
    simpa only [Real.norm_eq_abs] using rate_error u ⟨hu.1.le, hu.2⟩

theorem sample_difference {T E Q : ℝ} (a b : History T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (rate_error : ∀ u ∈ Icc 0 t, |a.rate u - b.rate u| ≤ E)
    (rate_bound : ∀ u ∈ Icc 0 t, |b.rate u| ≤ Q) :
    |a.sample t - b.sample t| ≤ |a.background t - b.background t| +
      (∫ u in 0..t, |a.kernel (t - u)|) * E +
      (∫ u in 0..t, |a.kernel (t - u) - b.kernel (t - u)|) * Q := by
  have ka := a.kernel_integrable t ht
  have kb := b.kernel_integrable t ht
  have ia := ka.mul_continuousOn (rate_continuous_on a ht)
  have ib := kb.mul_continuousOn (rate_continuous_on b ht)
  have dom := (ka.abs.mul_const E).add ((ka.sub kb).abs.mul_const Q)
  have bound := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (f := fun u => a.kernel (t - u) * a.rate u - b.kernel (t - u) * b.rate u)
    (g := fun u => |a.kernel (t - u)| * E +
      |a.kernel (t - u) - b.kernel (t - u)| * Q) ?_ dom
  · simp only [Real.norm_eq_abs, intervalIntegral.integral_add
      (ka.abs.mul_const E) ((ka.sub kb).abs.mul_const Q),
      intervalIntegral.integral_mul_const] at bound
    unfold History.sample
    rw [show a.background t + (∫ u in 0..t, a.kernel (t - u) * a.rate u) -
        (b.background t + ∫ u in 0..t, b.kernel (t - u) * b.rate u) =
        (a.background t - b.background t) +
        ((∫ u in 0..t, a.kernel (t - u) * a.rate u) -
          ∫ u in 0..t, b.kernel (t - u) * b.rate u) by ring,
      ← intervalIntegral.integral_sub ia ib]
    exact (abs_add_le _ _).trans (by linarith)
  · apply Filter.Eventually.of_forall
    intro u hu
    have time : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, show a.kernel (t - u) * a.rate u -
        b.kernel (t - u) * b.rate u =
        a.kernel (t - u) * (a.rate u - b.rate u) +
        (a.kernel (t - u) - b.kernel (t - u)) * b.rate u by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (rate_error u time) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (rate_bound u time) (abs_nonneg _))

/-- This local bound requires a strict gain margin; it does not assert global existence. -/
theorem rate_stability {T : ℝ} (duration : 0 ≤ T) (a b : History T)
    (stockLip sampleLip kernelMass kernelError rateCap backgroundError stockError : ℝ≥0)
    (initial : |a.initialStock - b.initialStock| ≤ stockError)
    (background : ∀ t ∈ Icc 0 T, |a.background t - b.background t| ≤ backgroundError)
    (mass : ∀ t ∈ Icc 0 T, (∫ u in 0..t, |a.kernel (t - u)|) ≤ kernelMass)
    (kernel_error : ∀ t ∈ Icc 0 T,
      (∫ u in 0..t, |a.kernel (t - u) - b.kernel (t - u)|) ≤ kernelError)
    (rate_cap : ∀ t ∈ Icc 0 T, |b.rate t| ≤ rateCap)
    (kinetics : ∀ t ∈ Icc 0 T, |a.rate t - b.rate t| ≤
      stockLip * |a.stock t - b.stock t| + sampleLip * |a.sample t - b.sample t|)
    (gain : (stockLip : ℝ) * T + sampleLip * kernelMass < 1) :
    ∀ t ∈ Icc 0 T, |a.rate t - b.rate t| ≤
      (stockLip * stockError + sampleLip * (backgroundError + kernelError * rateCap)) /
        (1 - ((stockLip : ℝ) * T + sampleLip * kernelMass)) := by
  obtain ⟨peak, hp, maximal⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr duration) (a.rate_continuous.sub b.rate_continuous).abs
  let E := |a.rate peak - b.rate peak|
  have nonneg : 0 ≤ E := abs_nonneg _
  have rate_error : ∀ u ∈ Icc 0 peak, |a.rate u - b.rate u| ≤ E :=
    fun u hu => maximal ⟨hu.1, hu.2.trans hp.2⟩
  have stocks := stock_difference a b hp rate_error
  have samples := sample_difference a b hp rate_error
    (fun u hu => rate_cap u ⟨hu.1, hu.2.trans hp.2⟩)
  have stock_bound : |a.stock peak - b.stock peak| ≤ (stockError : ℝ) + T * E :=
    stocks.trans (add_le_add initial (mul_le_mul_of_nonneg_right hp.2 nonneg))
  have sample_bound : |a.sample peak - b.sample peak| ≤
      (backgroundError : ℝ) + kernelMass * E + kernelError * rateCap :=
    samples.trans (add_le_add
      (add_le_add (background peak hp) (mul_le_mul_of_nonneg_right (mass peak hp) nonneg))
      (mul_le_mul_of_nonneg_right (kernel_error peak hp) rateCap.coe_nonneg))
  have bound := (kinetics peak hp).trans (add_le_add
    (mul_le_mul_of_nonneg_left stock_bound stockLip.coe_nonneg)
    (mul_le_mul_of_nonneg_left sample_bound sampleLip.coe_nonneg))
  have closed : E ≤
      (stockLip * stockError + sampleLip * (backgroundError + kernelError * rateCap) : ℝ) /
        (1 - ((stockLip : ℝ) * T + sampleLip * kernelMass)) := by
    apply (le_div_iff₀ (by linarith)).mpr
    dsimp [E] at bound ⊢
    nlinarith
  exact fun t ht => (maximal ht).trans closed

theorem identical_data_unique {T : ℝ} (duration : 0 ≤ T) (a b : History T)
    (stockLip sampleLip kernelMass rateCap : ℝ≥0)
    (initial : a.initialStock = b.initialStock)
    (background : ∀ t ∈ Icc 0 T, a.background t = b.background t)
    (kernel : a.kernel = b.kernel)
    (mass : ∀ t ∈ Icc 0 T, (∫ u in 0..t, |a.kernel (t - u)|) ≤ kernelMass)
    (rate_cap : ∀ t ∈ Icc 0 T, |b.rate t| ≤ rateCap)
    (kinetics : ∀ t ∈ Icc 0 T, |a.rate t - b.rate t| ≤
      stockLip * |a.stock t - b.stock t| + sampleLip * |a.sample t - b.sample t|)
    (gain : (stockLip : ℝ) * T + sampleLip * kernelMass < 1) :
    ∀ t ∈ Icc 0 T, a.rate t = b.rate t := by
  have bound := rate_stability duration a b stockLip sampleLip kernelMass 0 rateCap 0 0
    (by simp [initial]) (by intro t ht; simp [background t ht]) mass
    (by intro t ht; simp [kernel]) rate_cap kinetics gain
  intro t ht
  have zero : |a.rate t - b.rate t| ≤ 0 := by simpa using bound t ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zero (abs_nonneg _)))

end

end Navier.Semantics.VolterraComparison

/-- info: 'Navier.Semantics.VolterraComparison.kernel_error_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.kernel_error_split

/-- info: 'Navier.Semantics.VolterraComparison.stock_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.stock_difference

/-- info: 'Navier.Semantics.VolterraComparison.sample_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.sample_difference

/-- info: 'Navier.Semantics.VolterraComparison.rate_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.rate_stability

/-- info: 'Navier.Semantics.VolterraComparison.identical_data_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.identical_data_unique
