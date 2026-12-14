import Navier.Semantics.RadauEndpointRepair
import Navier.Semantics.RadauEndpointRepair.Scalar
import Mathlib.Tactic.NormNum

/-! Exact scalar publication controls for the funded endpoint repair. -/

namespace Navier.Semantics.RadauEndpointRepair

open RadauTank

set_option autoImplicit false

/-- The ordinary tied endpoint work is computed from the actual scalar stages. -/
theorem scalar_ordinary_passive (c : Pending Scalar.solvers) (raw : c.EndpointResult) :
    storage (provisional raw) + (c.publishEndpoint raw).storage ≤
      storage (c.accepted.coarse, c.accepted.fine) + c.accepted.storage := by
  have hc := Scalar.passive c.plan.positive.le c.accepted.coarse c.plan.endpoint.coarse
  have hf := Scalar.passive (show 0 ≤ c.plan.h / 2 by linarith [c.plan.positive])
    c.accepted.fine c.plan.endpoint.fine
  have coarse : Scalar.solve c.plan.h c.accepted.coarse c.plan.endpoint.coarse = raw.coarse :=
    Option.some.inj raw.coarseSolved
  have fine : Scalar.solve (c.plan.h / 2) c.accepted.fine c.plan.endpoint.fine = raw.fine :=
    Option.some.inj raw.fineSolved
  rw [coarse] at hc
  rw [fine] at hf
  change storage (provisional raw) + (c.accepted.storage + c.endpointWork raw) ≤ _
  simp only [storage, provisional, Checkpoint.endpointWork, Plan.endCharge, EndpointWaves.energy,
    Checkpoint.EndpointResult.waves]
  linarith

/-- The model pays for the repair and the ordinary steps at their actual cuts. -/
theorem scalar_window_passive {actuator : Actuator} (c : Checkpoint Scalar.solvers .midpoint)
    (mid : c.MidpointResult) (a : Accepted actuator (c.publishMidpoint mid)) :
    storage (a.snapshot.coarse, a.snapshot.fine) + a.snapshot.storage ≤
      storage (c.accepted.coarse, c.accepted.fine) + c.accepted.storage := by
  have hm := Scalar.passive (show 0 ≤ c.plan.h / 2 by linarith [c.plan.positive])
    c.accepted.fine c.plan.midpoint
  have fine : Scalar.solve (c.plan.h / 2) c.accepted.fine c.plan.midpoint = mid.fine :=
    Option.some.inj mid.solved
  rw [fine] at hm
  have he := a.passive (scalar_ordinary_passive (c.publishMidpoint mid) a.ordinary)
  refine he.trans ?_
  change c.accepted.coarse ^ 2 + mid.fine.state ^ 2 + (c.accepted.storage +
    (energy (c.plan.h / 2) mid.fine.waves - energy (c.plan.h / 2) c.plan.midpoint)) ≤
    c.accepted.coarse ^ 2 + c.accepted.fine ^ 2 + c.accepted.storage
  linarith

namespace Fixture

private def inputs : StageWaves := fun _ => 1/4

private def plan : Plan := ⟨1/8, by decide +kernel, inputs, ⟨inputs, inputs⟩⟩

private def initial (funds : ℚ) (nonneg : 0 ≤ funds) : Snapshot ℚ ℚ .commonBoundary :=
  ⟨3/4, 1/4, funds, nonneg⟩

private def start (funds : ℚ) (hold : plan.due .midpoint ≤ funds) :
    Checkpoint Scalar.solvers .midpoint :=
  .prepared ⟨plan, initial funds (le_trans (plan.due_nonneg _) hold), hold⟩

private def midpoint (funds : ℚ) (hold : plan.due .midpoint ≤ funds) :
    (start funds hold).MidpointResult :=
  let c := start funds hold
  ⟨Scalar.solve (c.plan.h / 2) c.accepted.fine c.plan.midpoint, rfl⟩

private def pending (funds : ℚ) (hold : plan.due .midpoint ≤ funds) : Pending Scalar.solvers :=
  (start funds hold).publishMidpoint (midpoint funds hold)

private def ordinary (funds : ℚ) (hold : plan.due .midpoint ≤ funds) :
    (pending funds hold).EndpointResult :=
  let c := pending funds hold
  ⟨Scalar.solve c.plan.h c.accepted.coarse c.plan.endpoint.coarse,
    Scalar.solve (c.plan.h / 2) c.accepted.fine c.plan.endpoint.fine, rfl, rfl⟩

private def ideal : Actuator := ⟨fun raw invariant => some (repairPair invariant raw)⟩

private def unavailable : Actuator := ⟨fun _ _ => none⟩

private def endpointThreshold : ℚ := 3060259/44515584
private def shortage : ℚ := 1/24
private def shortStore : ℚ := endpointThreshold - shortage

private theorem exactHold : plan.due .midpoint ≤ endpointThreshold := by decide +kernel
private theorem shortHold : plan.due .midpoint ≤ shortStore := by decide +kernel

private def equalPending : Pending Scalar.solvers := pending endpointThreshold exactHold
private def shortPending : Pending Scalar.solvers := pending shortStore shortHold

private def equalStages : equalPending.EndpointResult := ordinary endpointThreshold exactHold
private def shortStages : shortPending.EndpointResult := ordinary shortStore shortHold

private theorem equalSolved : equalPending.solveEndpoint = some equalStages := rfl
private theorem shortSolved : shortPending.solveEndpoint = some shortStages := rfl

private def equalPrior : CommonHistory equalPending.preparation.predecessor :=
  ⟨⟨3/4, 1, 5/4⟩, ⟨1/4, 0, -1/4⟩, rfl, rfl⟩

private def shortPrior : CommonHistory shortPending.preparation.predecessor :=
  ⟨⟨3/4, 1, 5/4⟩, ⟨1/4, 0, -1/4⟩, rfl, rfl⟩

private theorem equalFunds : required equalStages = equalPending.accepted.storage := by decide +kernel

private def exactAcceptance : Accepted ideal equalPending :=
  ⟨equalStages, equalSolved, rfl, equalFunds.le⟩

/-- The completed midpoint has zero signed work and leaves ordinary endpoint
funding available for the correction. Equality at that tied cut passes. -/
theorem equality_accepts :
    resolve ideal equalPending = .accepted exactAcceptance :=
  resolve_funded ideal equalPending equalStages equalSolved rfl equalFunds.le

theorem successful_solver_cannot_report_refusal :
    ¬ StopReason.Valid ideal equalPending .solverRefused := by
  intro valid
  cases valid with
  | solverRefused solved => simp [equalSolved] at solved

theorem equality_receipts :
    equalStages.coarse.waves 0 = 1217/1668 ∧ equalStages.coarse.waves 1 = 1153/1668 ∧
    equalPending.accepted.fine = 1/4 ∧ equalStages.fine.state = 1/4 ∧
    equalPending.plan.endCharge = 3/256 ∧ debit equalStages = 79331/1391112 ∧
    equalPending.endpointWork equalStages = 39665/695556 ∧
    exactAcceptance.work = -1/1391112 := by decide +kernel

theorem equality_publishes :
    let out := Outcome.accepted exactAcceptance
    out.snapshot.coarse = 601/834 ∧ out.snapshot.fine = 233/834 ∧
      out.times 0 = (1/8, 1/8) ∧ out.work = -1/1391112 ∧
      out.snapshot.storage = 3060227/44515584 ∧
      (out.advanceHistory equalPrior).coarse.current = 601/834 ∧
      (out.advanceHistory equalPrior).fine.current = 233/834 ∧
      (out.advanceHistory equalPrior).coarse.previous = 3/4 ∧
      (out.advanceHistory equalPrior).fine.previous = 1/4 := by decide +kernel

private theorem exactShortfall : required shortStages - shortPending.accepted.storage = shortage :=
  by decide +kernel

private theorem shortfall : shortPending.accepted.storage < required shortStages := by
  have pos : 0 < shortage := by decide +kernel
  linarith [exactShortfall]

private def refused : Outcome ideal shortPending :=
  .stopped (.correctionUnfunded (required shortStages) shortPending.accepted.storage)
    (.correctionUnfunded shortStages shortSolved rfl shortfall)

theorem shortfall_refuses :
    resolve ideal shortPending = refused :=
  resolve_shortfall ideal shortPending shortStages shortSolved rfl shortfall

/-- The tied batch would appear affordable if it could pledge its own credit. -/
theorem shortfall_cannot_borrow_tied_credit :
    required shortStages - shortPending.accepted.storage = 1/24 ∧
      required shortStages ≤ shortPending.accepted.storage +
        shortStages.waves.energy shortPending.plan.h := by decide +kernel

theorem shortfall_returns_midpoint :
    refused.snapshot.coarse = 3/4 ∧ refused.snapshot.fine = 1/4 ∧
      refused.times 0 = (0, 1/16) ∧ refused.work = 0 ∧
      refused.snapshot.storage = shortStore ∧
      (refused.advanceHistory shortPrior).coarse.current = 3/4 ∧
      (refused.advanceHistory shortPrior).fine.current = 1/4 := by decide +kernel

theorem cancellation_returns_midpoint :
    let out := cancel ideal equalPending
    out.snapshot.coarse = 3/4 ∧ out.snapshot.fine = 1/4 ∧
      out.times 0 = (0, 1/16) ∧ out.work = 0 ∧
      out.snapshot.storage = endpointThreshold ∧
      (out.advanceHistory equalPrior).coarse.current = 3/4 ∧
      (out.advanceHistory equalPrior).fine.current = 1/4 := by decide +kernel

private def zeroPlan : Plan :=
  ⟨1/8, by decide +kernel, fun _ => 0, ⟨fun _ => 0, fun _ => 0⟩⟩

private def zeroStart : Checkpoint Scalar.solvers .midpoint :=
  .prepared ⟨zeroPlan, initial 0 (by decide +kernel), by decide +kernel⟩

private def movingMidpoint : zeroStart.MidpointResult :=
  ⟨Scalar.solve (zeroStart.plan.h / 2) zeroStart.accepted.fine zeroStart.plan.midpoint, rfl⟩

theorem cancellation_keeps_nonzero_prefix :
    let out := cancel ideal (zeroStart.publishMidpoint movingMidpoint)
    out.snapshot.coarse = 3/4 ∧ out.snapshot.fine = 376/1601 ∧
      out.times 0 = (0, 1/16) ∧ out.work = 9412/2563201 ∧
      out.snapshot.storage = 9412/2563201 := by decide +kernel

private def refusingSolvers : LocalSolvers ℚ ℚ :=
  { Scalar.solvers with coarse := fun _ _ _ => none }

private def refusingPending : Pending refusingSolvers :=
  let midpointStart : Checkpoint refusingSolvers .midpoint := .prepared zeroStart.preparation
  midpointStart.publishMidpoint ⟨movingMidpoint.fine, movingMidpoint.solved⟩

private theorem solverRefused : refusingPending.solveEndpoint = none := rfl

theorem solver_refuses :
    let out := resolve ideal refusingPending
    out = .stopped .solverRefused (.solverRefused solverRefused) ∧
      out.snapshot.coarse = 3/4 ∧ out.snapshot.fine = 376/1601 ∧
      out.work = 9412/2563201 :=
  ⟨resolve_solver_refusal ideal refusingPending solverRefused, by decide +kernel⟩

theorem cancellation_before_first_cut :
    (start endpointThreshold exactHold).resolveMidpoint none =
      .error (start endpointThreshold exactHold).accepted := rfl

theorem ordinary_reservation_refuses :
    let source := initial (1/64 - 1/1024) (by decide +kernel)
    prepare Scalar.solvers plan source = .error source :=
  prepare_refuses _ _ _ (by decide +kernel)

private theorem unavailableRefuses :
    unavailable.prepare (provisional equalStages) (target equalPending) ≠
      some (corrected equalStages) := by simp [unavailable]

theorem missing_actuator_refuses :
    resolve unavailable equalPending =
      .stopped .actuatorRefused (.actuatorRefused equalStages equalSolved unavailableRefuses) :=
  resolve_actuator_refusal unavailable equalPending equalStages equalSolved unavailableRefuses

theorem missing_actuator_cannot_accept : ¬ Nonempty (Accepted unavailable equalPending) := by
  rintro ⟨a⟩
  have ready := a.authorized
  simp [unavailable] at ready

private def uncorrected : Actuator := ⟨fun raw _ => some raw⟩

private theorem uncorrectedRefuses :
    uncorrected.prepare (provisional equalStages) (target equalPending) ≠
      some (corrected equalStages) := by decide +kernel

theorem incorrect_actuator_state_refuses :
    resolve uncorrected equalPending =
      .stopped .actuatorRefused (.actuatorRefused equalStages equalSolved uncorrectedRefuses) :=
  resolve_actuator_refusal uncorrected equalPending equalStages equalSolved uncorrectedRefuses

/-- A common shift can raise one component's storage and lower the other's. -/
theorem separate_actuators_require_more_than_net_storage :
    let raw : ℚ × ℚ := (-1, 1)
    let repaired := repairPair 1 raw
    storage repaired - storage raw = 1/2 ∧ repairDebit raw repaired = 5/4 := by decide +kernel

end Fixture
end Navier.Semantics.RadauEndpointRepair
