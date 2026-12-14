import Navier.Endpoint.JointGuard.NonlinearReplay.Registered

/-! Scheduled prefixes of the common-route forcing comparison. A full Euler step consumes
one tick. A switch is available only after an interior tick and acts on that step's left trace. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay

open Finset

noncomputable section

/-- The declared positive cell count fixes both allowed meshes. -/
def scheduledVolumeMesh (blocks : ℕ+) (shifted : Bool) : VolumeMesh :=
  registeredVolumeMesh (cellCount blocks - 1) shifted

theorem scheduledVolumeMesh_count (blocks : ℕ+) (shifted : Bool) :
    (scheduledVolumeMesh blocks shifted).interiorFaces + 1 = cellCount blocks :=
  Nat.sub_add_cancel (cellCount_pos blocks)

def tickTime (blocks : ℕ+) (tick : ℕ) : ℝ :=
  (tick : ℝ) / (cellCount blocks : ℝ)

private theorem tickTime_succ (blocks : ℕ+) (tick : ℕ) :
    tickTime blocks (tick + 1) = tickTime blocks tick + 1 / (cellCount blocks : ℝ) := by
  simp only [tickTime, Nat.cast_add, Nat.cast_one, add_div]

/-- The full forcing step belongs to its incoming mesh and consumes one scheduled window.
Its face bound is checked at the beginning of that window. -/
structure ScheduledStep (blocks : ℕ+) (tick : ℕ) (shifted : Bool) where
  forcing : ForcingStep (scheduledVolumeMesh blocks shifted)
  beforeHorizon : tick < cellCount blocks
  duration_eq : forcing.duration = 1 / (cellCount blocks : ℝ)
  faceBound_le : forcing.faceBound ≤ (1 / 20) * faceRate (tubeRadius (tickTime blocks tick)) + fluxRounding

/-- Each prefix starts on the uniform mesh. A completed interval can end on its left
trace or with exactly one registered switch. The horizon has only its left trace. -/
inductive ScheduledPrefix (blocks : ℕ+) : ℕ → Bool → Type
  | start : ScheduledPrefix blocks 0 false
  | stay {tick shifted} (prior : ScheduledPrefix blocks tick shifted)
      (step : ScheduledStep blocks tick shifted) : ScheduledPrefix blocks (tick + 1) shifted
  | switch {tick shifted} (prior : ScheduledPrefix blocks tick shifted)
      (step : ScheduledStep blocks tick shifted) (interior : tick + 1 < cellCount blocks) :
      ScheduledPrefix blocks (tick + 1) (!shifted)

namespace ScheduledPrefix

variable {blocks : ℕ+} {tick : ℕ} {shifted : Bool}

def toForcingRun : {tick : ℕ} → {shifted : Bool} →
    ScheduledPrefix blocks tick shifted → ForcingRun (scheduledVolumeMesh blocks shifted)
  | _, _, .start => .start _
  | _, _, .stay prior step => .step prior.toForcingRun step.forcing
  | _, _, .switch (shifted := old) prior step _ =>
    .remap (.step prior.toForcingRun step.forcing) (registeredSwitch (cellCount blocks - 1) old)

theorem tick_le_horizon (route : ScheduledPrefix blocks tick shifted) : tick ≤ cellCount blocks := by
  cases route with
  | start => exact Nat.zero_le _
  | stay _ step => exact step.beforeHorizon
  | switch _ _ interior => exact interior.le

/-- Both meshes at a switch represent the same physical clock reading. -/
theorem switch_eq_remap_stay (prior : ScheduledPrefix blocks tick shifted)
    (step : ScheduledStep blocks tick shifted) (interior : tick + 1 < cellCount blocks) :
    (prior.switch step interior).toForcingRun =
      .remap (prior.stay step).toForcingRun (registeredSwitch (cellCount blocks - 1) shifted) :=
  rfl

theorem elapsed_eq (route : ScheduledPrefix blocks tick shifted) :
    route.toForcingRun.elapsed = tickTime blocks tick := by
  induction route with
  | start => simp [toForcingRun, ForcingRun.elapsed, tickTime]
  | stay prior step ih =>
    simp only [toForcingRun, ForcingRun.elapsed, ih, step.duration_eq, tickTime_succ]
  | switch prior step _ ih =>
    simp only [toForcingRun, ForcingRun.elapsed, ih, step.duration_eq, tickTime_succ]

theorem respectsTube (route : ScheduledPrefix blocks tick shifted) : route.toForcingRun.RespectsTube := by
  induction route with
  | start => exact trivial
  | stay prior step ih =>
    simpa only [toForcingRun, ForcingRun.RespectsTube, prior.elapsed_eq] using ⟨ih, step.faceBound_le⟩
  | switch prior step interior ih =>
    simpa only [switch_eq_remap_stay, toForcingRun, ForcingRun.RespectsTube, prior.elapsed_eq] using
      ⟨ih, step.faceBound_le⟩

/-- The left trace of the last interval at a true partial duration. The chosen flux
and its face bound are the full step's frozen data. -/
def partialRun (prior : ScheduledPrefix blocks tick shifted) (step : ScheduledStep blocks tick shifted)
    (elapsed : Set.Icc (0 : ℝ) step.forcing.duration) : ForcingRun (scheduledVolumeMesh blocks shifted) :=
  .step prior.toForcingRun (step.forcing.truncate elapsed)

theorem partialRun_elapsed_eq (prior : ScheduledPrefix blocks tick shifted)
    (step : ScheduledStep blocks tick shifted) (elapsed : Set.Icc (0 : ℝ) step.forcing.duration) :
    (prior.partialRun step elapsed).elapsed = tickTime blocks tick + (elapsed : ℝ) := by
  simp only [partialRun, ForcingRun.elapsed, ForcingStep.truncate, prior.elapsed_eq]

theorem partialRun_respectsTube (prior : ScheduledPrefix blocks tick shifted)
    (step : ScheduledStep blocks tick shifted) (elapsed : Set.Icc (0 : ℝ) step.forcing.duration) :
    (prior.partialRun step elapsed).RespectsTube := by
  simpa only [partialRun, ForcingRun.RespectsTube, ForcingStep.truncate, prior.elapsed_eq] using
    ⟨prior.respectsTube, step.faceBound_le⟩

theorem partialRun_elapsed_le_next_tick (prior : ScheduledPrefix blocks tick shifted)
    (step : ScheduledStep blocks tick shifted) (elapsed : Set.Icc (0 : ℝ) step.forcing.duration) :
    (prior.partialRun step elapsed).elapsed ≤ tickTime blocks (tick + 1) := by
  rw [prior.partialRun_elapsed_eq, tickTime_succ, ← step.duration_eq]
  exact add_le_add le_rfl elapsed.property.2

/-- At its full duration, the partial update is exactly the incoming trace of a possible cut. -/
theorem partialRun_full_eq_stay (prior : ScheduledPrefix blocks tick shifted)
    (step : ScheduledStep blocks tick shifted) :
    prior.partialRun step ⟨step.forcing.duration, step.forcing.duration_nonneg, le_rfl⟩ =
      (prior.stay step).toForcingRun := rfl

/-- A switch after tick `j + 1` is stored by the zero-based predecessor index `j`. -/
def cutIndices : {tick : ℕ} → {shifted : Bool} → ScheduledPrefix blocks tick shifted → Finset ℕ
  | _, _, .start => ∅
  | _, _, .stay prior _ => prior.cutIndices
  | _, _, .switch (tick := j) prior _ _ => insert j prior.cutIndices

theorem cutIndex_bounds (route : ScheduledPrefix blocks tick shifted) {j : ℕ}
    (member : j ∈ route.cutIndices) : j < tick ∧ j + 1 < cellCount blocks := by
  induction route with
  | start => simp [cutIndices] at member
  | stay prior _ ih =>
    obtain ⟨previous, horizon⟩ := ih member
    exact ⟨Nat.lt_succ_of_lt previous, horizon⟩
  | @switch tick shifted prior step interior ih =>
    rw [cutIndices, mem_insert] at member
    rcases member with rfl | previous
    · exact ⟨Nat.lt_succ_self _, interior⟩
    · obtain ⟨earlier, horizon⟩ := ih previous
      exact ⟨Nat.lt_succ_of_lt earlier, horizon⟩

theorem cutIndices_subset_range (route : ScheduledPrefix blocks tick shifted) :
    route.cutIndices ⊆ range tick :=
  fun _ member => mem_range.mpr (route.cutIndex_bounds member).1

theorem nextCut_fresh (route : ScheduledPrefix blocks tick shifted) : tick ∉ route.cutIndices :=
  fun member => (Nat.lt_irrefl tick) (route.cutIndex_bounds member).1

private theorem tick_le_bracket {blocks : ℕ+} {tick : ℕ} (before : tickTime blocks tick ≤ 5 / 8) :
    tick ≤ 5 * (blocks : ℕ) := by
  have positive : (0 : ℝ) < cellCount blocks := by exact_mod_cast cellCount_pos blocks
  have scaled : (tick : ℝ) ≤ 5 / 8 * (cellCount blocks : ℝ) := (div_le_iff₀ positive).mp before
  have index : (tick : ℝ) ≤ ((5 * (blocks : ℕ) : ℕ) : ℝ) := by
    simp only [cellCount, Nat.cast_mul, Nat.cast_ofNat] at scaled ⊢
    linarith only [scaled]
  exact_mod_cast index

/-- The bracket charge retains only the switches that the prefix actually took. -/
def affineCutCharge (route : ScheduledPrefix blocks tick shifted) : ℝ :=
  2 / (3 * (cellCount blocks : ℝ) ^ 2) *
    (13 / 100 + 5 / 8 + ∑ j ∈ route.cutIndices,
      ((13 / 100 : ℝ) + ((j : ℝ) + 1) / (cellCount blocks : ℝ)))

theorem affine_cut_charge_le (route : ScheduledPrefix blocks tick shifted)
    (before : route.toForcingRun.elapsed ≤ 5 / 8) :
    route.affineCutCharge ≤ affineAllowance blocks := by
  rw [route.elapsed_eq] at before
  apply affine_cut_budget
  intro j member
  exact mem_range.mpr ((route.cutIndex_bounds member).1.trans_le (tick_le_bracket before))

/-- Combine the actual cut charge and registered forcing bound for a paired
numerical state. Both physical values refer to the query's own history and time. -/
theorem bracket_bounds (route : ScheduledPrefix blocks tick shifted)
    (before : route.toForcingRun.elapsed ≤ 5 / 8)
    (nonlinear affine : (scheduledVolumeMesh blocks shifted).Cell → ℝ)
    (related : nonlinear - affine = route.toForcingRun.error) (affinePhysical physical : ℝ)
    (baseGap : (79 / 8000 : ℝ) ≤ affinePhysical)
    (affineError :
      |registeredGuardDifference (cellCount blocks - 1) shifted affine - affinePhysical| ≤ route.affineCutCharge)
    (physicalError : |physical - affinePhysical| ≤ physicalBridgeBudget) :
    let numerical := registeredGuardDifference (cellCount blocks - 1) shifted nonlinear
    bracketLowerGap blocks ≤ numerical ∧ numerical - physical ≤ bracketUpperError blocks ∧
      bracketReserve blocks ≤ physical :=
  bracket_observation_bounds blocks affinePhysical _ physical _ baseGap
    (affineError.trans (route.affine_cut_charge_le before))
    (registered_bracket_gap_error_le route.toForcingRun route.respectsTube before nonlinear affine related)
    physicalError

/-- An unfinished window charges its elapsed duration and the preceding cuts. -/
theorem partial_bracket_bounds (prior : ScheduledPrefix blocks tick shifted)
    (step : ScheduledStep blocks tick shifted) (elapsed : Set.Icc (0 : ℝ) step.forcing.duration)
    (before : (prior.partialRun step elapsed).elapsed ≤ 5 / 8)
    (nonlinear affine : (scheduledVolumeMesh blocks shifted).Cell → ℝ)
    (related : nonlinear - affine = (prior.partialRun step elapsed).error) (affinePhysical physical : ℝ)
    (baseGap : (79 / 8000 : ℝ) ≤ affinePhysical)
    (affineError :
      |registeredGuardDifference (cellCount blocks - 1) shifted affine - affinePhysical| ≤ prior.affineCutCharge)
    (physicalError : |physical - affinePhysical| ≤ physicalBridgeBudget) :
    let numerical := registeredGuardDifference (cellCount blocks - 1) shifted nonlinear
    bracketLowerGap blocks ≤ numerical ∧ numerical - physical ≤ bracketUpperError blocks ∧
      bracketReserve blocks ≤ physical := by
  have priorBefore : prior.toForcingRun.elapsed ≤ 5 / 8 := by
    rw [prior.elapsed_eq]
    rw [prior.partialRun_elapsed_eq] at before
    exact (le_add_of_nonneg_right elapsed.property.1).trans before
  exact bracket_observation_bounds blocks affinePhysical _ physical _ baseGap
    (affineError.trans (prior.affine_cut_charge_le priorBefore))
    (registered_bracket_gap_error_le _ (prior.partialRun_respectsTube step elapsed) before nonlinear affine related)
    physicalError

/-- An unrestricted run can switch at time zero. No scheduled prefix represents that run. -/
theorem zero_switch_outside_schedule (blocks : ℕ+) :
    let run : ForcingRun (scheduledVolumeMesh blocks true) :=
      .remap (.start (scheduledVolumeMesh blocks false)) (registeredSwitch (cellCount blocks - 1) false)
    run.elapsed = 0 ∧ ¬ ∃ (tick : ℕ) (route : ScheduledPrefix blocks tick true), route.toForcingRun = run := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rintro ⟨tick, route, same⟩
  have clock : tickTime blocks tick = 0 := (route.elapsed_eq.symm.trans (congrArg ForcingRun.elapsed same))
  have positive : (0 : ℝ) < cellCount blocks := by exact_mod_cast cellCount_pos blocks
  have zero : (tick : ℝ) = 0 := (div_eq_zero_iff.mp clock).resolve_right positive.ne'
  have tickZero : tick = 0 := by exact_mod_cast zero
  subst tick
  cases route

end ScheduledPrefix

end

end Navier.Endpoint.JointGuard.NonlinearReplay
