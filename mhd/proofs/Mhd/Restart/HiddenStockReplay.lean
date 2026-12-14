import Mhd.Restart.FoldedMagneticMemory
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Replay of total Ohmic heat from equal-rate hidden stock

The prefix records already delivered heat. The suffix consumes a fraction of the
nonnegative stock at the checkpoint. These scalar identities require a checked
energy factor in `[0, 1]`. A physical replay also identifies the factor with the
exponential of the exact common rate and elapsed time.

`Context` identifies the replay stream and its signed coefficients, bases, and
energy normalization. It stays fixed as the covered endpoint advances. `Valid`
checks context equality and the explicit interval endpoints. Physical replay
also needs an authenticated prefix and a projected checkpoint. Visible and
directional power require their own evidence.
-/

namespace Mhd.HiddenStockReplay

open Finset MeasureTheory Set
open Mhd.FoldedMagneticMemory (energy group_ohmic moment ohmic weight weight_pos_iff)

noncomputable section

variable {Context ι : Type*}

/-- The requested interval and the place it crosses the checkpoint. -/
structure Window (Context : Type*) where
  context : Context
  start : ℝ
  checkpoint : ℝ
  stop : ℝ

/-- Already delivered heat with its own coverage. -/
structure HeatPrefix (Context : Type*) where
  context : Context
  start : ℝ
  stop : ℝ
  heat : ℝ

/-- The suffix has an energy factor, the square of its amplitude factor. -/
structure HiddenSuffix (Context : Type*) where
  context : Context
  start : ℝ
  stop : ℝ
  factor : ℝ

/-- Guards for complete reporting. A finite physical rate gives a positive
factor, but the scalar arithmetic also permits zero. -/
structure Valid (w : Window Context) (p : HeatPrefix Context) (s : HiddenSuffix Context)
    (stock : ℝ) : Prop where
  prefix_context : p.context = w.context
  suffix_context : s.context = w.context
  start_le_checkpoint : w.start ≤ w.checkpoint
  checkpoint_le_stop : w.checkpoint ≤ w.stop
  prefix_start : p.start = w.start
  prefix_stop : p.stop = w.checkpoint
  suffix_start : s.start = w.checkpoint
  suffix_stop : s.stop = w.stop
  prefix_nonneg : 0 ≤ p.heat
  stock_nonneg : 0 ≤ stock
  factor_bounds : s.factor ∈ Set.Icc 0 1
  empty_prefix : w.start = w.checkpoint → p.heat = 0
  empty_suffix : w.checkpoint = w.stop → s.factor = 1

def remainingStock (factor stock : ℝ) : ℝ := factor * stock

def futureHeat (factor stock : ℝ) : ℝ := (1 - factor) * stock

def windowHeat (p : HeatPrefix Context) (s : HiddenSuffix Context) (stock : ℝ) : ℝ :=
  p.heat + futureHeat s.factor stock

/-- A complete replay advances the stock and adds the delivered heat once. -/
theorem replay_balance {w : Window Context} {p : HeatPrefix Context} {s : HiddenSuffix Context}
    {stock : ℝ} (h : Valid w p s stock) :
    0 ≤ remainingStock s.factor stock ∧
      p.heat ≤ windowHeat p s stock ∧
      windowHeat p s stock + remainingStock s.factor stock = p.heat + stock := by
  refine ⟨mul_nonneg h.factor_bounds.1 h.stock_nonneg, ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.factor_bounds.2) h.stock_nonneg)
  · simp only [windowHeat, futureHeat, remainingStock]
    ring

/-- Context is checked independently of the heat arithmetic. -/
theorem mismatched_context {w : Window Context} {p : HeatPrefix Context} {s : HiddenSuffix Context}
    {stock : ℝ} (h : p.context ≠ w.context ∨ s.context ≠ w.context) : ¬ Valid w p s stock :=
  h.elim (fun ne checked => ne checked.prefix_context) (fun ne checked => ne checked.suffix_context)

/-- Missing suffix coverage cannot produce a complete-window receipt. -/
theorem incomplete_suffix {w : Window Context} {p : HeatPrefix Context} {s : HiddenSuffix Context}
    {stock : ℝ} (h : s.stop ≠ w.stop) : ¬ Valid w p s stock :=
  fun checked => h checked.suffix_stop

/-- Accumulate a checked interval for use as the prefix at its endpoint. -/
def extendPrefix (p : HeatPrefix Context) (s : HiddenSuffix Context) (stock : ℝ) :
    HeatPrefix Context := ⟨p.context, p.start, s.stop, windowHeat p s stock⟩

/-- Replaying through a second checkpoint agrees with one product factor. The
second replay uses the first endpoint and the stock left there. -/
theorem replay_compose {w₁ w₂ : Window Context} {p : HeatPrefix Context}
    {s₁ s₂ : HiddenSuffix Context} {stock : ℝ}
    (h₁ : Valid w₁ p s₁ stock)
    (h₂ : Valid w₂ (extendPrefix p s₁ stock) s₂ (remainingStock s₁.factor stock)) :
    let joined : HiddenSuffix Context := ⟨s₁.context, s₁.start, s₂.stop, s₁.factor * s₂.factor⟩
    Valid ⟨w₁.context, w₁.start, w₁.checkpoint, w₂.stop⟩ p joined stock ∧
      windowHeat p joined stock =
        windowHeat (extendPrefix p s₁ stock) s₂ (remainingStock s₁.factor stock) ∧
      remainingStock joined.factor stock =
        remainingStock s₂.factor (remainingStock s₁.factor stock) := by
  have adjoining : w₁.stop = w₂.checkpoint := h₁.suffix_stop.symm.trans h₂.prefix_stop
  have checkpoint_le : w₁.checkpoint ≤ w₂.checkpoint :=
    h₁.checkpoint_le_stop.trans_eq adjoining
  refine ⟨⟨h₁.prefix_context, h₁.suffix_context, h₁.start_le_checkpoint,
    checkpoint_le.trans h₂.checkpoint_le_stop, h₁.prefix_start, h₁.prefix_stop,
    h₁.suffix_start, h₂.suffix_stop, h₁.prefix_nonneg, h₁.stock_nonneg, ?_, h₁.empty_prefix, ?_⟩,
    ?_, ?_⟩
  · exact ⟨mul_nonneg h₁.factor_bounds.1 h₂.factor_bounds.1,
      mul_le_one₀ h₁.factor_bounds.2 h₂.factor_bounds.1 h₂.factor_bounds.2⟩
  · intro empty
    change w₁.checkpoint = w₂.stop at empty
    have eq₁ := le_antisymm checkpoint_le (h₂.checkpoint_le_stop.trans_eq empty.symm)
    have eq₂ := eq₁.symm.trans empty
    change s₁.factor * s₂.factor = 1
    rw [h₁.empty_suffix (eq₁.trans adjoining.symm), h₂.empty_suffix eq₂, one_mul]
  · simp only [extendPrefix, windowHeat, futureHeat, remainingStock]
    ring
  · simp only [remainingStock]
    ring

section Physical

def energyDecay (rate duration : ℝ) : ℝ := Real.exp (-2 * rate * duration)

theorem energyDecay_bounds {rate duration : ℝ} (hr : 0 ≤ rate) (ht : 0 ≤ duration) :
    energyDecay rate duration ∈ Set.Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  nlinarith only [mul_nonneg hr ht]

theorem energyDecay_add (rate t₁ t₂ : ℝ) :
    energyDecay rate (t₁ + t₂) = energyDecay rate t₁ * energyDecay rate t₂ := by
  rw [energyDecay, mul_add, Real.exp_add]
  rfl

/-- The trace from an initialized hidden vector in one exactly equal-rate block. -/
def hiddenTrace (rate start : ℝ) (z : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  z i * Real.exp (-rate * (t - start))

theorem hiddenTrace_moment [Fintype ι] {q z : ι → ℝ} (h : moment univ q z = 0)
    (rate start t : ℝ) : moment univ q (hiddenTrace rate start z t) = 0 := by
  have moved : moment univ q (hiddenTrace rate start z t) =
      moment univ q z * Real.exp (-rate * (t - start)) := by
    simp only [moment, hiddenTrace, sum_mul, mul_assoc]
  rw [moved, h, zero_mul]

theorem hiddenTrace_energy [Fintype ι] (rate start : ℝ) (z : ι → ℝ) (t : ℝ) :
    energy univ (hiddenTrace rate start z t) =
      remainingStock (energyDecay rate (t - start)) (energy univ z) := by
  have factor : Real.exp (-rate * (t - start)) ^ 2 = energyDecay rate (t - start) := by
    rw [pow_two, ← Real.exp_add, energyDecay]
    congr 1
    ring
  simp only [energy, hiddenTrace, mul_pow, factor, ← sum_mul, remainingStock]
  ring

/-- A physical equal-rate suffix dissipates precisely the stock spent by its
exponential energy factor. -/
theorem heat_integral [Fintype ι] (rate start stop : ℝ) (z : ι → ℝ) :
    (∫ t in start..stop, ohmic univ (fun _ => rate) (hiddenTrace rate start z t)) =
      futureHeat (energyDecay rate (stop - start)) (energy univ z) := by
  let primitive (t : ℝ) := -(energy univ z) * energyDecay rate (t - start)
  have power_eq (t : ℝ) : ohmic univ (fun _ => rate) (hiddenTrace rate start z t) =
      2 * rate * (energyDecay rate (t - start) * energy univ z) := by
    rw [group_ohmic _ _ _ _ (fun _ _ => rfl), hiddenTrace_energy, remainingStock]
  have deriv (t : ℝ) : HasDerivAt primitive
      (ohmic univ (fun _ => rate) (hiddenTrace rate start z t)) t := by
    rw [power_eq]
    have raw := ((((hasDerivAt_id t).sub_const start).const_mul (-2 * rate)).exp.const_mul
      (-(energy univ z)))
    simp only [id_eq, mul_one] at raw
    convert! raw using 1
    unfold energyDecay
    ring
  have power_continuous : Continuous (fun t =>
      ohmic univ (fun _ => rate) (hiddenTrace rate start z t)) := by
    simp_rw [power_eq, energyDecay]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (power_continuous.intervalIntegrable start stop)]
  simp only [primitive, futureHeat, energyDecay, sub_self, mul_zero, Real.exp_zero, mul_one]
  ring

/-- Given an authenticated prefix and the physical factor for the suffix, the
algebraic replay computes their contribution on the requested interval. -/
theorem replay_eq_prefix_add_integral [Fintype ι] {w : Window Context}
    {p : HeatPrefix Context} {s : HiddenSuffix Context} {stock rate : ℝ} {z : ι → ℝ}
    (h : Valid w p s stock) (hstock : stock = energy univ z)
    (hfactor : s.factor = energyDecay rate (s.stop - s.start)) :
    windowHeat p s stock = p.heat + ∫ t in w.checkpoint..w.stop,
      ohmic univ (fun _ => rate) (hiddenTrace rate w.checkpoint z t) := by
  rw [windowHeat, hstock, hfactor, h.suffix_start, h.suffix_stop, heat_integral]

/-- When the prefix and checkpoint stock come from one earlier hidden vector,
complete replay equals the physical integral over the whole requested window. -/
theorem replay_eq_window_integral [Fintype ι] {w : Window Context}
    {p : HeatPrefix Context} {s : HiddenSuffix Context} {stock rate : ℝ} {z : ι → ℝ}
    (h : Valid w p s stock)
    (hprefix : p.heat = futureHeat (energyDecay rate (w.checkpoint - w.start)) (energy univ z))
    (hstock : stock = remainingStock (energyDecay rate (w.checkpoint - w.start)) (energy univ z))
    (hfactor : s.factor = energyDecay rate (s.stop - s.start)) :
    windowHeat p s stock = ∫ t in w.start..w.stop,
      ohmic univ (fun _ => rate) (hiddenTrace rate w.start z t) := by
  have composed : energyDecay rate (w.stop - w.start) =
      energyDecay rate (w.checkpoint - w.start) * energyDecay rate (w.stop - w.checkpoint) := by
    rw [← energyDecay_add]
    congr 1
    ring
  rw [heat_integral, composed, windowHeat, hprefix, hstock, hfactor, h.suffix_start, h.suffix_stop]
  simp only [futureHeat, remainingStock]
  ring

/-- A positive-dimensional invisible space can realize every nonnegative stock.
A nonzero vector in the signed kernel witnesses that dimension condition. -/
theorem stock_attainable [Fintype ι] {q v : ι → ℝ} (hv : v ≠ 0) (hq : moment univ q v = 0)
    {stock : ℝ} (hstock : 0 ≤ stock) :
    ∃ z : ι → ℝ, moment univ q z = 0 ∧ energy univ z = stock := by
  have witness : ∃ i, v i ≠ 0 := by
    by_contra! zero
    exact hv (funext zero)
  obtain ⟨i, hi⟩ := witness
  have positiveWeight : 0 < weight univ v := (weight_pos_iff univ v).mpr ⟨i, mem_univ i, hi⟩
  have positiveEnergy : 0 < energy univ v := div_pos positiveWeight (by norm_num)
  let scale := Real.sqrt (stock / energy univ v)
  refine ⟨fun i => v i * scale, ?_, ?_⟩
  · rw [show moment univ q (fun i => v i * scale) = moment univ q v * scale by
      simp only [moment, sum_mul, mul_assoc], hq, zero_mul]
  · calc
      energy univ (fun i => v i * scale) = energy univ v * scale ^ 2 := by
        simp only [energy, mul_pow, ← sum_mul]
        ring
      _ = stock := by
        rw [Real.sq_sqrt (div_nonneg hstock positiveEnergy.le), mul_div_cancel₀ _ positiveEnergy.ne']

/-- With a nonzero invisible direction, the heat interval is exact, including
the case where the factor is one and the interval collapses. -/
theorem attainable_heat_interval [Fintype ι] {q v : ι → ℝ} (hv : v ≠ 0)
    (hq : moment univ q v = 0) {lo hi factor : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hf : factor ∈ Set.Icc 0 1) :
    {heat | ∃ z : ι → ℝ, moment univ q z = 0 ∧ energy univ z ∈ Set.Icc lo hi ∧
      heat = futureHeat factor (energy univ z)} =
      Set.Icc (futureHeat factor lo) (futureHeat factor hi) := by
  have fraction_nonneg : 0 ≤ 1 - factor := sub_nonneg.mpr hf.2
  ext heat
  constructor
  · rintro ⟨z, _, hstock, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hstock.1 fraction_nonneg,
      mul_le_mul_of_nonneg_left hstock.2 fraction_nonneg⟩
  · intro hheat
    rcases eq_or_lt_of_le fraction_nonneg with empty | positive
    · obtain ⟨z, hz, stock⟩ := stock_attainable hv hq hlo
      have heat_zero : heat = 0 := by
        simpa only [Set.Icc_self, mem_singleton_iff, futureHeat, ← empty, zero_mul] using hheat
      refine ⟨z, hz, ?_, by rw [heat_zero, futureHeat, ← empty, zero_mul]⟩
      rw [stock]
      exact ⟨le_rfl, hhi⟩
    · have hstock : heat / (1 - factor) ∈ Set.Icc lo hi := by
        refine ⟨(le_div_iff₀ positive).mpr ?_, (div_le_iff₀ positive).mpr ?_⟩
        · simpa only [futureHeat, mul_comm] using hheat.1
        · simpa only [futureHeat, mul_comm] using hheat.2
      obtain ⟨z, hz, stock⟩ := stock_attainable hv hq (hlo.trans hstock.1)
      refine ⟨z, hz, by rwa [stock], ?_⟩
      rw [stock, futureHeat, mul_div_cancel₀ _ positive.ne']

end Physical

section ExactControls

theorem energyDecay_log {rate base : ℝ} (hr : 0 < rate) (hb : 0 < base) :
    energyDecay rate (Real.log base / (2 * rate)) = base⁻¹ := by
  rw [energyDecay, show -2 * rate * (Real.log base / (2 * rate)) = -(Real.log base) by
    field_simp [hr.ne'], Real.exp_neg, Real.exp_log hb]

theorem half_amplitude_energyDecay {rate : ℝ} (hr : 0 < rate) :
    energyDecay rate (Real.log 2 / rate) = 1 / 4 := by
  rw [energyDecay, show -2 * rate * (Real.log 2 / rate) = -(Real.log 2 + Real.log 2) by
    field_simp [hr.ne']; ring, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
  norm_num

/-- At rate two, an adjoining prefix consumes one fifth from stock six fifths.
The suffix consumes three quarters from stock one, with both factors justified
by the actual logarithmic durations. -/
theorem exact_receipt :
    let start := -(Real.log (6 / 5) / 4)
    let stop := Real.log 2 / 2
    let w : Window Unit := ⟨(), start, 0, stop⟩
    let p : HeatPrefix Unit := ⟨(), start, 0, 1 / 5⟩
    let s : HiddenSuffix Unit := ⟨(), 0, stop, 1 / 4⟩
    Valid w p s 1 ∧
      p.heat = futureHeat (energyDecay 2 (w.checkpoint - w.start)) (6 / 5) ∧
      remainingStock (energyDecay 2 (w.checkpoint - w.start)) (6 / 5) = 1 ∧
      s.factor = energyDecay 2 (w.stop - w.checkpoint) ∧
      remainingStock s.factor 1 = 1 / 4 ∧
      futureHeat s.factor 1 = 3 / 4 ∧ windowHeat p s 1 = 19 / 20 := by
  dsimp only
  have start_lt : -(Real.log (6 / 5) / 4) < 0 :=
    neg_lt_zero.mpr (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  have stop_pos : 0 < Real.log 2 / 2 :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have prefix_decay : energyDecay 2 (0 - -(Real.log (6 / 5) / 4)) = 5 / 6 := by
    simpa only [zero_sub, neg_neg, show 2 * (2 : ℝ) = 4 by norm_num,
      show ((6 : ℝ) / 5)⁻¹ = 5 / 6 by norm_num] using
      energyDecay_log (by norm_num : 0 < (2 : ℝ)) (by norm_num : 0 < (6 : ℝ) / 5)
  rw [prefix_decay, sub_zero, half_amplitude_energyDecay (by norm_num : 0 < (2 : ℝ))]
  refine ⟨⟨rfl, rfl, start_lt.le, stop_pos.le, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    fun eq => (start_lt.ne eq).elim, fun eq => (stop_pos.ne eq).elim⟩, ?_⟩
  norm_num [futureHeat, remainingStock, windowHeat]

/-- Physical control in the original signed basis: the initially invisible
vector produces the specified heat with zero velocity. -/
theorem exact_invisible_solution :
    let q : Fin 2 → ℝ := ![1, 0]
    let z : Fin 2 → ℝ := ![0, Real.sqrt 2]
    let stop := Real.log 2 / 2
    let b := hiddenTrace 2 0 z
    FoldedMagneticMemory.IsSolution 0 q (fun _ => 2) (fun _ => 0) b ∧
      energy univ (b stop) = 1 / 4 ∧
      (∫ t in 0..stop, ohmic univ (fun _ => 2) (b t)) = 3 / 4 := by
  dsimp only
  have hz : moment univ ![(1 : ℝ), 0] ![0, Real.sqrt 2] = 0 := by
    simp [moment, Fin.sum_univ_two]
  have init : energy univ ![0, Real.sqrt 2] = 1 := by
    norm_num [energy, Fin.sum_univ_two, Real.sq_sqrt]
  refine ⟨?_, ?_, ?_⟩
  · rw [show hiddenTrace 2 0 ![0, Real.sqrt 2] =
        (fun t i => ![0, Real.sqrt 2] i * Real.exp (-2 * t)) by
          funext t i
          simp only [hiddenTrace, sub_zero]]
    exact (FoldedMagneticMemory.invisible_diffusion 0 2 _ _ hz).1
  · rw [hiddenTrace_energy, sub_zero, half_amplitude_energyDecay (by norm_num : 0 < (2 : ℝ)), init]
    norm_num [remainingStock]
  · rw [heat_integral, sub_zero, half_amplitude_energyDecay (by norm_num : 0 < (2 : ℝ)), init]
    norm_num [futureHeat]

end ExactControls

end

/-- info: 'Mhd.HiddenStockReplay.replay_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_balance

/-- info: 'Mhd.HiddenStockReplay.replay_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_compose

/-- info: 'Mhd.HiddenStockReplay.replay_eq_window_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_eq_window_integral

/-- info: 'Mhd.HiddenStockReplay.attainable_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attainable_heat_interval

/-- info: 'Mhd.HiddenStockReplay.exact_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_receipt

/-- info: 'Mhd.HiddenStockReplay.exact_invisible_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_invisible_solution

end Mhd.HiddenStockReplay
