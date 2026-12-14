import Max.Heat.BranchHeatFeasibility
import Mathlib.Tactic.NormNum

/-! Exact rational replay of the overlapping-power controls. -/

namespace Max.BranchHeatFeasibility

set_option autoImplicit false

private def largePower : ℚ := 2 ^ 47

private def baselineBand : PowerBand where
  lower := largePower
  upper := largePower + 1 / 32
  nonnegative := by norm_num [largePower]
  ordered := by norm_num [largePower]

private def probeBand : PowerBand where
  lower := largePower + 3 / 32
  upper := largePower + 4 / 32
  nonnegative := by norm_num [largePower]
  ordered := by norm_num [largePower]

private def readings : Readings where
  baseline := baselineBand
  weaker := probeBand
  stronger := probeBand
  firstChange := 6
  secondChange := 14
  firstPositive := by norm_num
  ordered := by norm_num

private structure ShuntedSeries where
  parallel : ℚ
  returnPath : ℚ
  shunt : ℚ
  parallelPositive : 0 < parallel
  returnPositive : 0 < returnPath
  shuntPositive : 0 < shunt

-- Unit voltage across the parallel conductances g and a in series with b,
-- plus two bypasses of effective conductance 2^47 - 2 and s.
private def ShuntedSeries.power (s : ShuntedSeries) (g : ℚ) : ℚ :=
  largePower - 2 + s.shunt + (g + s.parallel) * s.returnPath / (g + s.parallel + s.returnPath)

private def ShuntedSeries.markedHeat (s : ShuntedSeries) : ℚ :=
  (s.returnPath / (1 + s.parallel + s.returnPath)) ^ 2

private def ShuntedSeries.compliance (s : ShuntedSeries) : ℚ :=
  1 / (1 + s.parallel + s.returnPath)

private theorem ShuntedSeries.response (s : ShuntedSeries) {x : ℚ} (nonneg : 0 ≤ x) :
    s.power (1 + x) = s.power 1 + s.markedHeat * gain x s.compliance := by
  have positive : 0 < 1 + s.parallel + s.returnPath :=
    by linarith only [s.parallelPositive, s.returnPositive]
  have changed : 0 < 1 + x + s.parallel + s.returnPath :=
    by linarith only [positive, nonneg]
  have scaled : 1 + x * s.compliance =
      (1 + x + s.parallel + s.returnPath) / (1 + s.parallel + s.returnPath) := by
    unfold ShuntedSeries.compliance
    field_simp [positive.ne']
    ring
  rw [gain, scaled]
  unfold ShuntedSeries.power ShuntedSeries.markedHeat
  field_simp [positive.ne', changed.ne']
  ring

private theorem ShuntedSeries.fits_readings (s : ShuntedSeries)
    (base : baselineBand.Contains (s.power 1)) (first : probeBand.Contains (s.power 7))
    (second : probeBand.Contains (s.power 15)) :
    readings.Fits (s.power 1) s.markedHeat s.compliance := by
  have den : 1 ≤ 1 + s.parallel + s.returnPath := by linarith only [s.parallelPositive, s.returnPositive]
  have positive := zero_lt_one.trans_le den
  refine ⟨sq_nonneg _, one_div_nonneg.mpr positive.le, (div_le_iff₀ positive).mpr (by simpa using den),
    base, ?_, ?_⟩
  · change probeBand.Contains (s.power 1 + s.markedHeat * gain 6 s.compliance)
    rw [← s.response (by norm_num : (0 : ℚ) ≤ 6)]
    norm_num at first ⊢
    exact first
  · change probeBand.Contains (s.power 1 + s.markedHeat * gain 14 s.compliance)
    rw [← s.response (by norm_num : (0 : ℚ) ≤ 14)]
    norm_num at second ⊢
    exact second

private def original : ShuntedSeries :=
  ⟨1 / 2, 1 / 2, 209 / 128, by norm_num, by norm_num, by norm_num⟩

private def hotter : ShuntedSeries :=
  ⟨31 / 64, 33 / 64, 13313 / 8192, by norm_num, by norm_num, by norm_num⟩

private theorem original_fits : readings.Fits (original.power 1) original.markedHeat original.compliance := by
  apply original.fits_readings <;>
    norm_num [PowerBand.Contains, baselineBand, probeBand, ShuntedSeries.power, original, largePower]

private theorem hotter_fits : readings.Fits (hotter.power 1) hotter.markedHeat hotter.compliance := by
  apply hotter.fits_readings <;>
    norm_num [PowerBand.Contains, baselineBand, probeBand, ShuntedSeries.power, hotter, largePower]

/-- These exact totals lie strictly inside their observed adjacent-word bands. -/
theorem overlapping_probe_exact_totals :
    original.power 1 = largePower + 1 / 128 ∧ original.power 7 = largePower + 13 / 128 ∧
    original.power 15 = largePower + 15 / 128 ∧ original.markedHeat = 1 / 16 := by
  norm_num [ShuntedSeries.power, ShuntedSeries.markedHeat, original, largePower]

/-- The bands overlap strictly, while feasibility proves a positive lower bound. -/
theorem overlapping_probes_decide_above :
    probeBand.lower < probeBand.upper ∧ readings.complianceLower = 5 / 42 ∧
    readings.heatLowerAt readings.complianceLower = 1 / 56 ∧
    readings.classify (1 / 64) = .above ∧
    ∃ a, readings.Fits (original.power 1) original.markedHeat a := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, _, original_fits⟩

/-- At the actual heat threshold the same three bands admit both outcomes. -/
theorem overlapping_probes_ambiguous_at_actual_heat :
    readings.classify (1 / 16) = .inconclusive ∧ original.markedHeat = 1 / 16 ∧
    (∃ a, readings.Fits (original.power 1) original.markedHeat a) ∧
    1 / 16 < hotter.markedHeat ∧ (∃ a, readings.Fits (hotter.power 1) hotter.markedHeat a) := by
  exact ⟨by decide +kernel, overlapping_probe_exact_totals.2.2.2, ⟨_, original_fits⟩,
    by norm_num [ShuntedSeries.markedHeat, hotter], _, hotter_fits⟩

/-- A limit at the computed upper endpoint includes equality. -/
theorem overlapping_probes_upper_endpoint_accepted :
    readings.heatUpperAt 1 = 15 / 112 ∧ readings.classify (15 / 112) = .atOrBelow := by
  decide +kernel

private def highProbeBand : PowerBand where
  lower := largePower + 15 / 32
  upper := largePower + 16 / 32
  nonnegative := by norm_num [largePower]
  ordered := by norm_num [largePower]

private def contradictoryReadings : Readings :=
  { readings with weaker := highProbeBand, stronger := highProbeBand }

/-- Both probe bands overlap, and their gap is too small for the weaker rise. -/
theorem overlapping_probes_can_be_incompatible :
    contradictoryReadings.complianceLower = 53 / 42 ∧
    contradictoryReadings.classify (1 / 64) = .incompatible ∧
    ¬ ∃ b h a, contradictoryReadings.Fits b h a := by
  have verdict : contradictoryReadings.classify (1 / 64) = .incompatible := by decide +kernel
  refine ⟨by decide +kernel, verdict, ?_⟩
  simpa only [verdict] using contradictoryReadings.classify_sound (1 / 64)

end Max.BranchHeatFeasibility

/--
info: 'Max.BranchHeatFeasibility.overlapping_probes_decide_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatFeasibility.overlapping_probes_decide_above

/--
info: 'Max.BranchHeatFeasibility.overlapping_probes_ambiguous_at_actual_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatFeasibility.overlapping_probes_ambiguous_at_actual_heat
