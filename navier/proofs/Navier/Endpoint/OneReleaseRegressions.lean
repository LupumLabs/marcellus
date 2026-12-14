import Navier.Endpoint.OneRelease

namespace Navier.Endpoint.OneReleaseRegressions

set_option autoImplicit false

open Aeneas Aeneas.Std Navier.SourceProofs Hybrid
open scoped NNReal

noncomputable section

private def unit : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unit_decode : decode unit.val = 1 := by
  norm_num [decode, unit, Word.magnitude, Word.exponent, Word.fraction]

private def unitRing : Ring := ⟨3, le_rfl, by decide, unit, unit⟩
private def domain : Spatial.Domain := ⟨3, by norm_num⟩
private def grid : Spatial.Grid domain := ⟨3, by decide⟩
private def deposit : State unitRing := stationaryDeposit unitRing domain 1 0
private def candidate : State unitRing := unitRing.endpoint (1 / 4) deposit

private theorem outgoing : unitRing.outgoing = 2 := by
  simp only [Ring.outgoing, unitRing, unit_decode]
  norm_num

theorem center_deposit_is_impulse : deposit = ![1, 0, 0] := by
  have left := grid.barycentric_at_left (0 : Fin 3)
    (⟨0, by norm_num⟩ : Set.Ico (0 : ℝ) 1)
  have fraction := grid.barycentric_at_fraction (0 : Fin 3)
    (⟨0, by norm_num⟩ : Set.Ico (0 : ℝ) 1)
  have location : grid.center (0 : Fin 3) + (0 : ℝ) * grid.spacing = 0 := by
    norm_num [grid, Spatial.Grid.center]
  change (grid.barycentric ((grid.center (0 : Fin 3) + (0 : ℝ) * grid.spacing : ℝ) : Spatial.Position domain)).left =
    (0 : Fin 3) at left
  change (grid.barycentric ((grid.center (0 : Fin 3) + (0 : ℝ) * grid.spacing : ℝ) : Spatial.Position domain)).fraction.val =
    (0 : ℝ) at fraction
  rw [location, AddCircle.coe_zero] at left fraction
  funext i
  change Fin 3 at i
  change ((grid.barycentric (0 : Spatial.Position domain)).amounts 1 i : ℝ) =
    (![1, 0, 0] : Fin 3 → ℝ) i
  dsimp only [grid] at left fraction ⊢
  simp only [Spatial.Barycentric.amounts, one_mul, Spatial.Barycentric.weights_coe]
  rw [left, fraction]
  fin_cases i <;> norm_num

private def exampleTrace : Hybrid.Trace unitRing domain 1 0 (.present 0 0) (.released candidate) :=
  .cons (.presentDelay (source := (0 : State unitRing)) (candidate := (0 : State unitRing))
      (point := (0 : Spatial.Position domain)) (candidatePoint := (0 : Spatial.Position domain)) 1 0 0
      (by simp [Ring.endpoint, distance])
      (by simp [advect]))
    (.cons (.release 0 (by
        change distance deposit (0 + deposit) ≤ 0
        simp [distance]))
      (.cons (.releasedDelay (1 / 4) 0 (by simp [candidate, distance])) (.nil _)))

theorem realized_chronology : exampleTrace.elapsed = 5 / 4 ∧ exampleTrace.releaseTimes = [1] := by
  constructor
  · apply NNReal.coe_injective
    norm_num [exampleTrace, Hybrid.Trace.elapsed, Hybrid.Step.duration]
  · norm_num [exampleTrace, Hybrid.Trace.releaseTimes]

private theorem nominal_radius_zero :
    (exampleTrace.grade (Cut.present (0 : State unitRing) (0 : Spatial.Position domain)).zeroGrade).fieldRadius = 0 := by
  have motion : capPosition domain 0 0 = 0 := by
    apply NNReal.coe_injective
    change min (3 / 2 : ℝ) (0 + 0) = 0
    norm_num
  have reset : resetCharge (spatialGrid unitRing domain) 1 0 = 0 := by
    apply NNReal.coe_injective
    change (1 : ℝ) * min (2 : ℝ) (2 * (unitRing.cells : ℝ) * (0 : ℝ) / 3) = 0
    norm_num
  simp [exampleTrace, Hybrid.Trace.grade, Hybrid.Step.grade, Grade.delay, Grade.release,
    Grade.fieldRadius, Cut.zeroGrade, motion, reset]

theorem realized_closed_form :
    exampleTrace.reference (.present 0 0) =
      .released (stationaryEndpoint unitRing domain 1 0 0 (5 / 4) 1) := by
  simpa only [realized_chronology.1, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] using
    exampleTrace.stationary_reference realized_chronology.2 (0 : State unitRing) (0 : Spatial.Position domain)

theorem unit_rate_charge : releaseWindowCharge unitRing 1 1 (3 / 4) (5 / 4) = 1 := by
  rw [releaseWindowCharge, outgoing]
  norm_num

/-- One installed candidate covers both window endpoints, including a reset at the observation cut. -/
theorem fixed_candidate_at_hi :
    ∀ time : ℝ≥0, (3 / 4 : ℝ≥0) ≤ time → time ≤ 5 / 4 →
      distance candidate (stationaryEndpoint unitRing domain 1 0 0 (5 / 4) time) ≤ 1 := by
  have bound := exampleTrace.window_error_at_hi 1 (3 / 4) (5 / 4) realized_chronology.2
    ⟨by change (3 / 4 : ℝ) ≤ 1; norm_num, by change (1 : ℝ) ≤ 5 / 4; norm_num⟩
    realized_chronology.1
  simpa only [realized_chronology.1, nominal_radius_zero, NNReal.coe_zero, zero_add,
    NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, unit_rate_charge] using bound

private def immediateTrace : Hybrid.Trace unitRing domain 1 0 (.present 0 0) (.released deposit) :=
  .cons (.release 0 (by
    change distance deposit (0 + deposit) ≤ 0
    simp [distance])) (.nil _)

theorem zero_duration_release_retains_occurrence :
    immediateTrace.elapsed = 0 ∧ immediateTrace.releaseTimes = [0] := by
  constructor <;> simp [immediateTrace, Hybrid.Trace.elapsed, Hybrid.Step.duration, Hybrid.Trace.releaseTimes]

theorem zero_stock_has_no_timing_charge :
    releaseWindowCharge unitRing 0 1 (3 / 4) (5 / 4) = 0 :=
  releaseWindowCharge_zero_stock unitRing 1 (3 / 4) (5 / 4)

end
end Navier.Endpoint.OneReleaseRegressions

/-- info: 'Navier.Endpoint.OneReleaseRegressions.center_deposit_is_impulse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.center_deposit_is_impulse

/-- info: 'Navier.Endpoint.OneReleaseRegressions.realized_chronology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.realized_chronology

/-- info: 'Navier.Endpoint.OneReleaseRegressions.realized_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.realized_closed_form

/-- info: 'Navier.Endpoint.OneReleaseRegressions.unit_rate_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.unit_rate_charge

/-- info: 'Navier.Endpoint.OneReleaseRegressions.fixed_candidate_at_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.fixed_candidate_at_hi

/-- info: 'Navier.Endpoint.OneReleaseRegressions.zero_duration_release_retains_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.zero_duration_release_retains_occurrence

/-- info: 'Navier.Endpoint.OneReleaseRegressions.zero_stock_has_no_timing_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.OneReleaseRegressions.zero_stock_has_no_timing_charge
