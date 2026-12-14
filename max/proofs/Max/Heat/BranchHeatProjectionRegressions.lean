import Max.Heat.BranchHeatProjection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Exact rational controls for the branch heat projection and its strict domain. -/

namespace Max.BranchHeatProjection.Regressions

set_option autoImplicit false

private def unitScale : HeatScale := ⟨1, by decide +kernel⟩

private def closedBand (lower upper : ℚ) (ordered : lower ≤ upper) : PowerBand :=
  ⟨lower, upper, .closed, ordered⟩

private def singleton (power : ℚ) : PowerBand := closedBand power power le_rfl

private theorem singleton_value {power total : ℚ} (inside : (singleton power).Contains total) :
    total = power := le_antisymm inside.2 inside.1

private def twoProbes (base first second : PowerBand) : Readings 2 where
  record := ![⟨0, by decide +kernel, base⟩, ⟨1, by decide +kernel, first⟩,
    ⟨2, by decide +kernel, second⟩]
  baseline := rfl
  edited := Fin.forall_fin_two.mpr
    ⟨(by decide +kernel : (1 : ℚ) ≠ 0), (by decide +kernel : (2 : ℚ) ≠ 0)⟩

private def jointReadings : Readings 2 :=
  let probe := closedBand 2 (201 / 100) (by decide +kernel)
  twoProbes (closedBand 1 2 (by decide +kernel)) probe probe

private def attaining : Coordinates :=
  ⟨11 / 14, 3 / 14, by decide +kernel, by decide +kernel, by decide +kernel⟩

example : jointReadings.checkCut unitScale 1 2 (11 / 14) (9 / 196) = true := by decide +kernel

/-- The overlapping probes and the physical cap give a heat bound below the requested limit. -/
theorem joint_transcript_bound {point : Coordinates} (fit : jointReadings.Projected unitScale point) :
    point.heat unitScale ≤ 9 / 196 ∧ (9 / 196 : ℚ) < 1 / 20 := by
  have bound := Readings.heat_le_cut (i := 1) (j := 2) (cut := 11 / 14) fit
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cutoff : jointReadings.heatUpperAtCut unitScale 1 2 (11 / 14) = 9 / 196 := by decide +kernel
  rw [cutoff] at bound
  exact ⟨bound, by decide +kernel⟩

/-- The exact scalar witness attains the cutoff bound. -/
theorem joint_transcript_attains_bound :
    jointReadings.Compatible unitScale attaining (691 / 350) ∧
    jointReadings.Projected unitScale attaining ∧ attaining.heat unitScale = 9 / 196 := by
  have fit : jointReadings.Compatible unitScale attaining (691 / 350) := by
    refine ⟨by decide +kernel, ?_⟩
    intro i
    fin_cases i <;> change (_ : ℚ) ≤ _ ∧ _ ≤ _ <;> decide +kernel
  exact ⟨fit, (jointReadings.projected_iff unitScale attaining).mpr ⟨_, fit⟩, by decide +kernel⟩

private def contactReadings (endpoints : Endpoints) : Readings 1 where
  record := ![⟨0, by decide +kernel, singleton 1⟩,
    ⟨2, by decide +kernel, ⟨17 / 16, 17 / 16 + 1 / 2 ^ 52, endpoints,
      endpoints.allows_of_lt (by decide +kernel)⟩⟩]
  baseline := rfl
  edited := Fin.forall_fin_one.mpr (by decide +kernel : (2 : ℚ) ≠ 0)

private def contact : Coordinates :=
  ⟨1 / 2, 1 / 4, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Exact contact at the probe's lower endpoint is admitted precisely when that endpoint is closed. -/
theorem closed_contact_open_rejection :
    (contactReadings .closed).Projected unitScale contact ∧
    ¬ (contactReadings .openInterval).Projected unitScale contact := by
  constructor
  · apply ((contactReadings .closed).projected_iff unitScale contact).mpr
    refine ⟨1, by decide +kernel, ?_⟩
    intro i
    fin_cases i <;> change (_ : ℚ) ≤ _ ∧ _ ≤ _ <;> decide +kernel
  · intro fit
    have contactPair := fit.1 (1 : Fin 2) 0
    change pairResidual contact unitScale ((contactReadings .openInterval).record 1)
      ((contactReadings .openInterval).record 0) < 0 at contactPair
    have residual : pairResidual contact unitScale ((contactReadings .openInterval).record 1)
        ((contactReadings .openInterval).record 0) = 0 := by decide +kernel
    exact (lt_irrefl 0) (residual ▸ contactPair)

private def singletonReadings : Readings 2 := twoProbes (singleton 1) (singleton 2) (singleton 3)

/-- Exact increases of one and two at edits one and two force zero compliance. -/
theorem linear_rises_force_zero_compliance {heat a : ℚ} (first : heat / (1 + a) = 1)
    (second : heat * 2 / (1 + a * 2) = 2) : a = 0 ∧ heat = 1 := by
  have firstDen : 1 + a ≠ 0 := (div_ne_zero_iff.mp (first.symm ▸ one_ne_zero)).2
  have secondDen : 1 + a * 2 ≠ 0 := (div_ne_zero_iff.mp (second.symm ▸ two_ne_zero)).2
  have firstHeat := (div_eq_iff firstDen).mp first
  have secondHeat := (div_eq_iff secondDen).mp second
  exact ⟨by linarith only [firstHeat, secondHeat], by linarith only [firstHeat, secondHeat]⟩

/-- The singleton powers have no compatible point in the positive-compliance domain. -/
theorem singleton_readings_no_fit (point : Coordinates) : ¬ singletonReadings.Projected unitScale point := by
  intro projected
  obtain ⟨b, fit⟩ := (singletonReadings.projected_iff unitScale point).mp projected
  have base := singleton_value (power := 1) (fit.2 0)
  have first := singleton_value (power := 2) (fit.2 1)
  have second := singleton_value (power := 3) (fit.2 2)
  change b + point.heat unitScale * 0 / (1 + point.compliance * 0) = 1 at base
  change b + point.heat unitScale * 1 / (1 + point.compliance * 1) = 2 at first
  change b + point.heat unitScale * 2 / (1 + point.compliance * 2) = 3 at second
  have baseline : b = 1 := by simpa only [mul_zero, zero_div, add_zero] using base
  simp only [baseline, mul_one] at first
  rw [baseline] at second
  have firstRise : point.heat unitScale / (1 + point.compliance) = 1 := by linarith only [first]
  have secondRise : point.heat unitScale * 2 / (1 + point.compliance * 2) = 2 := by linarith only [second]
  exact point.compliancePositive.ne' (linear_rises_force_zero_compliance firstRise secondRise).1

/-- The boundary tuple satisfies the corrected closure inequalities and the exact readings. -/
theorem singleton_readings_match_boundary :
    let a : ℚ := 0
    let z : ℚ := 1
    let b : ℚ := 1
    0 ≤ a ∧ 0 ≤ z ∧ a + z ≤ 1 ∧ z * (1 - z) ≤ a * b ∧ z ≤ b ∧
    ∀ i, (singletonReadings.record i).power.Contains
      (b + z ^ 2 * (singletonReadings.record i).change / (1 + a * (singletonReadings.record i).change)) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> change (_ : ℚ) ≤ _ ∧ _ ≤ _ <;> decide +kernel

end Max.BranchHeatProjection.Regressions

/-- info: 'Max.BranchHeatProjection.Regressions.joint_transcript_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Regressions.joint_transcript_bound

/-- info: 'Max.BranchHeatProjection.Regressions.joint_transcript_attains_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Regressions.joint_transcript_attains_bound

/-- info: 'Max.BranchHeatProjection.Regressions.closed_contact_open_rejection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Regressions.closed_contact_open_rejection

/-- info: 'Max.BranchHeatProjection.Regressions.singleton_readings_no_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Regressions.singleton_readings_no_fit

/-- info: 'Max.BranchHeatProjection.Regressions.singleton_readings_match_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Regressions.singleton_readings_match_boundary
