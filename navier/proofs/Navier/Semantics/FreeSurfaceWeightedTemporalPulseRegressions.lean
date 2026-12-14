import Navier.Semantics.FreeSurfaceWeightedTemporalRegressions

/-! Fresh ordinary L2 normal pulses have width-independent work.
Their admitted work cannot be prorated by elapsed interval length. -/

namespace Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedEnergy
open FreeSurfaceWeightedTemporal FreeSurfaceWeightedPointSlopeEvolution FreeSurfaceModeTractionContinuous
open FreeSurfaceModeTraction FreeSurfaceWeightedTemporalRegressions FreeSurfacePositiveParametersRegressions
open FreeSurfaceCountableEnergy
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

def pulse (start width A : ℝ) (e : PhaseVector) : ℝ → PhaseVector :=
  (Icc start (start + width)).indicator (fun _ => (A / Real.sqrt width) • e)

theorem pulse_memL2 (start width A a b : ℝ) (e : PhaseVector) :
    MemLp (pulse start width A e) 2 (timeMeasure a b) :=
  (memLp_const _).indicator measurableSet_Icc

def pulseDensity (p : Point) (i : Index) (start width A : ℝ) (e : PhaseVector) (r : ℝ) : ℝ :=
  weight i ^ 2 * tractionBudgetDensity p (frequency i)
    (pulse start width A e) (fun _ => 0) (fun _ => 0) r

theorem pulse_work (p : Point) (i : Index) {start width A a b : ℝ}
    (positive : 0 < width) (left : a ≤ start) (right : start + width ≤ b)
    (e : PhaseVector) (unit : ‖e‖ ^ 2 = 1) :
    (∫ r, pulseDensity p i start width A e r ∂timeMeasure a b) =
      weight i ^ 2 * A ^ 2 / (2 * p.1.viscosity * waveNumber (frequency i)) := by
  have square : (fun r => ‖pulse start width A e r‖ ^ 2) =
      (Icc start (start + width)).indicator (fun _ => A ^ 2 / width) := by
    funext r
    by_cases inside : r ∈ Icc start (start + width)
    · simp only [pulse, indicator_of_mem inside, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, unit, mul_one, div_pow, Real.sq_sqrt positive.le]
    · simp only [pulse, indicator_of_notMem inside, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have normIntegral : (∫ r, ‖pulse start width A e r‖ ^ 2 ∂timeMeasure a b) = A ^ 2 := by
    rw [square, integral_indicator_const _ measurableSet_Icc, timeMeasure,
      measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc left right),
      Real.volume_real_Icc_of_le (by linarith : start ≤ start + width)]
    simp only [smul_eq_mul, add_sub_cancel_left]
    field_simp
  simp only [pulseDensity, tractionBudgetDensity, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    add_zero, zero_div, ← div_mul_eq_mul_div, integral_div, integral_const_mul, normIntegral]
  ring

def pulseInput (p : Point) (i : Index) (start width A : ℝ) (e : PhaseVector) : Input p 0 2 where
  normal := fun j => if j = i then pulse start width A e else fun _ => 0
  longitudinal := fun _ _ => 0
  transverse := fun _ _ => 0
  normal_memL2 := fun j => by
    split_ifs
    · exact pulse_memL2 start width A 0 2 e
    · exact memLp_const _
  longitudinal_memL2 := fun _ => memLp_const _
  transverse_memL2 := fun _ => memLp_const _
  budget_summable := summable_of_ne_finset_zero (s := {i}) (by
    intro j outside
    have different : j ≠ i := by simpa only [Finset.mem_singleton] using outside
    simp only [if_neg different, tractionBudgetDensity, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, zero_div, mul_zero, integral_zero])

theorem pulseInput_totalDensity (p : Point) (i : Index) (start width A : ℝ) (e : PhaseVector) (r : ℝ) :
    (∑' j, budgetDensity (pulseInput p i start width A e) j r) = pulseDensity p i start width A e r := by
  have each (j : Index) : budgetDensity (pulseInput p i start width A e) j r =
      if j = i then pulseDensity p i start width A e r else 0 := by
    by_cases same : j = i
    · subst j
      simp [budgetDensity, pulseInput, pulseDensity]
    · simp only [budgetDensity, pulseInput, if_neg same, tractionBudgetDensity, norm_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, zero_div, mul_zero]
  simp only [each, tsum_ite_eq]

theorem pulseInput_energyBudget (p : Point) (i : Index) {start width A : ℝ}
    (positive : 0 < width) (left : 0 ≤ start) (right : start + width ≤ 2)
    (e : PhaseVector) (unit : ‖e‖ ^ 2 = 1) :
    energyBudget (pulseInput p i start width A e) 0 =
      weight i ^ 2 * A ^ 2 / (2 * p.1.viscosity * waveNumber (frequency i)) := by
  have identity := (budget_series (pulseInput p i start width A e)).2.2
  simp only [energyBudget, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
  rw [← identity]
  simp only [pulseInput_totalDensity]
  exact pulse_work p i positive left right e unit

def unitPhase : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), 0]

theorem unitPhase_norm : ‖unitPhase‖ ^ 2 = 1 := by
  norm_num [unitPhase, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem pulse_is_nonzero_physical_load {start width : ℝ} (positive : 0 < width) :
    0 < physicalLoad waterPoint unitFrequency (pulse start width (1 / 1000) unitPhase)
      (fun _ => 0) (fun _ => 0) (start + width / 2) waterVelocity := by
  have inside : start + width / 2 ∈ Icc start (start + width) := by constructor <;> linarith
  simp only [physicalLoad, tractionLoad, map_zero, add_zero, normalLoad_apply, pulse,
    indicator_of_mem inside, water_physical_traces.1, real_inner_smul_left]
  norm_num [unitPhase, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  positivity

/-- The whole admitted work can lie on an arbitrarily short later interval. -/
theorem pulse_not_prorated {start width : ℝ} (fresh : 0 < start) (late : start ≤ 1)
    (positive : 0 < width) (narrow : width < 1) :
    let f := pulseInput waterPoint (xAxis 0) start width (1 / 1000) unitPhase
    energyBudget f 0 = 1 / 500 ∧
      (∫ r in start..start + width, ∑' i, budgetDensity f i r) = 1 / 500 ∧
      energyBudget f 0 * width / 2 < (∫ r in start..start + width, ∑' i, budgetDensity f i r) := by
  intro f
  have work := pulseInput_energyBudget waterPoint (xAxis 0) (A := (1 / 1000 : ℝ)) positive fresh.le
    (by linarith : start + width ≤ 2) unitPhase unitPhase_norm
  have q : waveNumber (frequency (xAxis 0)) = 1 := by norm_num [waveNumber, waveSquare, frequency, xAxis]
  have w : weight (xAxis 0) = 2 := by norm_num [weight, waveSquare, frequency, xAxis]
  have budget : energyBudget f 0 = 1 / 500 := by
    change energyBudget (pulseInput waterPoint (xAxis 0) start width (1 / 1000) unitPhase) 0 = _
    rw [work, q, w]
    norm_num [waterPoint]
  have localWork : (∫ r in start..start + width, ∑' i, budgetDensity f i r) = 1 / 500 := by
    simp only [f, pulseInput_totalDensity]
    rw [← time_integral_eq_interval (by linarith : start ≤ start + width),
      pulse_work waterPoint (xAxis 0) positive le_rfl le_rfl unitPhase unitPhase_norm, q, w]
    norm_num [waterPoint]
  exact ⟨budget, localWork, by rw [budget, localWork]; linarith⟩

/-- Fresh pulses remain actual physical inputs to the full temporal theorem. -/
theorem fresh_pulse_solution_and_modulus {start width : ℝ} (fresh : 0 < start) (late : start ≤ 1)
    (positive : 0 < width) (narrow : width < 1) :
    let f := pulseInput waterPoint (xAxis 0) start width (1 / 1000) unitPhase
    ∃ solution : Solution f 0, energyBudget f 0 = 1 / 500 ∧
      ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2,
        ‖FreeSurfaceWeightedPointSlopeEvolution.slopeTrace solution t -
          FreeSurfaceWeightedPointSlopeEvolution.slopeTrace solution s‖ ≤ radius solution 1 s t := by
  intro f
  obtain ⟨solution, _, _, _⟩ := solution_exists waterPoint 0 2 (by norm_num) f 0
  exact ⟨solution, (pulse_not_prorated fresh late positive narrow).1,
    fun s hs t ht => slope_increment_le solution (by norm_num) 1 (by norm_num) hs ht⟩

end
end Navier.Semantics.FreeSurfaceWeightedTemporalPulseRegressions
