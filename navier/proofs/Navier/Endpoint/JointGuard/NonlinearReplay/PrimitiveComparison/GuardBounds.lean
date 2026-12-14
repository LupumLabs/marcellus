import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Observation
import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Replay

/-! Two-sided error budgets for the fixed guard pair on one accepted chronology. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set MeasureTheory DirectionalBenchmark DirectionalBenchmark.Replay RegisteredBudget

noncomputable section

namespace SmoothPrimitive

variable {lambda : ℝ}

def leadingGuard (ref : SmoothPrimitive lambda) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (1 + x) * ref.density t x) - 37 / 24

def guardDifference (ref : SmoothPrimitive lambda) (t : ℝ) : ℝ :=
  ref.leadingGuard t -
    ((∫ x in (0 : ℝ)..1, (1 + x + chi x / 16) * ref.density t x) - (37 / 24 + 1 / 100))

private theorem observation_bounds (ref : SmoothPrimitive lambda)
    {blocks : ℕ+} {shifted : Bool} {t : ℝ} {K : ℕ} (ht : t ∈ Icc 0 1) {rounding : ℝ}
    (v : ReplayCells blocks shifted)
    (mass : primitive (scheduledVolumeMesh blocks shifted) v
      (Fin.last ((scheduledVolumeMesh blocks shifted).interiorFaces + 1)) = 1)
    (nodal : ∀ j, |primitive (scheduledVolumeMesh blocks shifted) v j -
      ref.cumulative t (scheduledFacePosition blocks shifted j)| ≤
      nodalBudget (cellCount blocks) t K rounding) :
    let n := cellCount blocks - 1
    let error := primitiveBudget (cellCount blocks) t K rounding
    |registeredLeadingGuard n shifted v - ref.leadingGuard t| ≤ error ∧
    |registeredGuardDifference n shifted v - ref.guardDifference t| ≤ (3 / 16) * error := by
  let n := cellCount blocks - 1
  have partitionN : n + 1 = cellCount blocks := scheduledVolumeMesh_count blocks shifted
  have equalMass :
      spatialPrimitive (scheduledPartition blocks shifted) v 1 = ref.cumulative t 1 :=
    (registered_primitive_last n shifted v).trans (mass.trans (ref.cumulative_one ht).symm)
  have bound (x : ℝ) (hx : x ∈ Icc 0 1) :
      |spatialPrimitive (scheduledPartition blocks shifted) v x - ref.cumulative t x| ≤
        primitiveBudget (cellCount blocks) t K rounding := by
    have curvature (x : ℝ) (within : x ∈ Ioo 0 1) : |ref.slope t x| ≤ 13 / 10 :=
      ref.slope_bound t ht x ⟨within.1.le, within.2.le⟩
    have slope (x : ℝ) (within : x ∈ Ioo 0 1) :
        HasDerivAt (ref.density t) (ref.slope t x) x :=
      (ref.density_space t ht x ⟨within.1.le, within.2.le⟩).hasDerivAt (Icc_mem_nhds within.1 within.2)
    have query := smooth_registered_query n shifted v (ref.cumulative_continuous_space ht)
      (fun _ within => ref.cumulative_hasDerivAt ht within) slope curvature
      (error := nodalBudget (cellCount blocks) t K rounding)
      (fun j => (scheduledPartition_face blocks shifted j).symm ▸ nodal j) hx
    exact query.trans_eq (by unfold primitiveBudget; rw [partitionN])
  exact registered_weak_observations v (ref.density_continuous_space ht)
    (fun _ hx => ref.cumulative_hasDerivWithinAt_space ht hx) (ref.cumulative_zero t) equalMass bound

end SmoothPrimitive

/-- Every admitted cut carries the two errors at its own representation and physical time. -/
theorem cut_observation_bounds {blocks : ℕ+} {lambda : ReplayParameter}
    (ref : SmoothPrimitive lambda.val) {a b : ℝ} (positiveLambda : 1 / 40 ≤ lambda.val)
    (initial : ∀ x ∈ Icc 0 1, ref.density 0 x = density a b 0 x)
    {tick : ℕ} {shifted : Bool} {v : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda (registeredReplayInitial blocks a b) tick shifted v)
    {rounding : ℝ} (nonnegative : 0 ≤ rounding) (precise : ReplayRoundsWithin rounding run) :
    let t := tickTime blocks tick
    let n := cellCount blocks - 1
    let error := primitiveBudget (cellCount blocks) t (switchCount run) rounding
    |registeredLeadingGuard n shifted v.nonlinear - ref.leadingGuard t| ≤ error ∧
    |registeredGuardDifference n shifted v.nonlinear - ref.guardDifference t| ≤ (3 / 16) * error := by
  obtain ⟨mass, bound⟩ := prefix_bounds ref positiveLambda initial run nonnegative precise
  exact ref.observation_bounds (tickTime_mem run.toScheduled.tick_le_horizon) v.nonlinear mass bound

/-- The terminal partial window reads its frozen flux through the exact elapsed time. -/
theorem partial_observation_bounds {blocks : ℕ+} {lambda : ReplayParameter}
    (ref : SmoothPrimitive lambda.val) {a b : ℝ} (positiveLambda : 1 / 40 ≤ lambda.val)
    (initial : ∀ x ∈ Icc 0 1, ref.density 0 x = density a b 0 x)
    {tick : ℕ} {shifted : Bool} {v : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda (registeredReplayInitial blocks a b) tick shifted v)
    (step : AcceptedStep blocks lambda tick shifted v)
    {rounding : ℝ} (nonnegative : 0 ≤ rounding) (precise : ReplayRoundsWithin rounding run)
    (stepPrecise : StepRoundsWithin step rounding) (elapsed : Icc (0 : ℝ) (replayWindow blocks)) :
    let t := tickTime blocks tick + elapsed
    let n := cellCount blocks - 1
    let value := (step.partialStates elapsed).nonlinear
    let error := primitiveBudget (cellCount blocks) t (switchCount run) rounding
    |registeredLeadingGuard n shifted value - ref.leadingGuard t| ≤ error ∧
    |registeredGuardDifference n shifted value - ref.guardDifference t| ≤ (3 / 16) * error := by
  obtain ⟨mass, bound⟩ := partial_bounds ref positiveLambda initial run step nonnegative precise stepPrecise elapsed
  exact ref.observation_bounds (partial_time_mem step elapsed) (step.partialStates elapsed).nonlinear mass bound

theorem switchCount_le_elapsed {blocks : ℕ+} {lambda : ReplayParameter} {initial : ReplayCells blocks false}
    {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda initial tick shifted states) {elapsed : ℝ} (hs : 0 ≤ elapsed) :
    (switchCount run : ℝ) ≤ (cellCount blocks : ℝ) * (tickTime blocks tick + elapsed) := by
  have positive : 0 < (cellCount blocks : ℝ) := Nat.cast_pos.mpr (cellCount_pos blocks)
  have scaled : (cellCount blocks : ℝ) * tickTime blocks tick = tick := by
    unfold tickTime
    field_simp [positive.ne']
  calc
    _ ≤ (tick : ℝ) := Nat.cast_le.mpr (switchCount_le_tick run)
    _ = (cellCount blocks : ℝ) * tickTime blocks tick := scaled.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) positive.le

/-- The reserve spends one error allowance on each side of the bracket implication. -/
theorem bracket_reserve_of_observation {cells switches : ℕ} {t numerical physical rounding : ℝ}
    (width : 40 ≤ cells) (within : t ∈ Icc (3 / 8) (5 / 8))
    (cadence : (switches : ℝ) ≤ (cells : ℝ) * t)
    (nonnegative : 0 ≤ rounding) (precision : rounding ≤ fluxRounding)
    (physicalGap : (47381 : ℝ) / 4800000 ≤ physical)
    (bound : |numerical - physical| ≤ (3 / 16) * primitiveBudget cells t switches rounding) :
    (1 : ℝ) / 125 < numerical - (3 / 16) * primitiveBudget cells t switches rounding := by
  have reserve := gap_reserve_at_least width within.2 cadence nonnegative precision
  have low := (abs_le.mp bound).1
  linarith only [reserve, low, physicalGap]

end
end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison
