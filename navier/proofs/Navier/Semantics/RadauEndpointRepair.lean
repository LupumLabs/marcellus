import Navier.Semantics.RadauTank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Funded common-endpoint mean repair

The ordinary Radau checkpoint authenticates the two provisional publications.
This scalar model adds an authorized equal shift at their common cut. The
actuators debit their positive storage changes independently. They can use
earned midpoint work and the pre-cut store.
-/

namespace Navier.Semantics.RadauEndpointRepair

open RadauTank

set_option autoImplicit false

/-- The actual correction in the scalar model preserves the endpoint difference. -/
def meanShift (target coarse fine : ℚ) : ℚ := (target - (coarse + fine)) / 2

def repairPair (target : ℚ) (raw : ℚ × ℚ) : ℚ × ℚ :=
  (raw.1 + meanShift target raw.1 raw.2, raw.2 + meanShift target raw.1 raw.2)

theorem repairPair_conserves (target : ℚ) (raw : ℚ × ℚ) :
    (repairPair target raw).1 + (repairPair target raw).2 = target := by
  simp only [repairPair, meanShift]
  ring

theorem repairPair_difference (target : ℚ) (raw : ℚ × ℚ) :
    (repairPair target raw).1 - (repairPair target raw).2 = raw.1 - raw.2 := by
  simp only [repairPair]
  ring

def storage (pair : ℚ × ℚ) : ℚ := pair.1 ^ 2 + pair.2 ^ 2

/-- Separate actuators each need their positive storage change before the cut. -/
def repairDebit (raw repaired : ℚ × ℚ) : ℚ :=
  max 0 (repaired.1 ^ 2 - raw.1 ^ 2) + max 0 (repaired.2 ^ 2 - raw.2 ^ 2)

theorem repairDebit_nonneg (raw repaired : ℚ × ℚ) : 0 ≤ repairDebit raw repaired :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem storage_increase_le_repairDebit (raw repaired : ℚ × ℚ) :
    storage repaired - storage raw ≤ repairDebit raw repaired := by
  unfold storage repairDebit
  linarith [le_max_right 0 (repaired.1 ^ 2 - raw.1 ^ 2),
    le_max_right 0 (repaired.2 ^ 2 - raw.2 ^ 2)]

theorem storage_floor {target : ℚ} {x : ℚ × ℚ} (mass : x.1 + x.2 = target) :
    target ^ 2 / 2 ≤ storage x := by
  rw [← mass, storage]
  nlinarith only [sq_nonneg (x.1 - x.2)]

variable {solvers : LocalSolvers ℚ ℚ}

abbrev Pending (solvers : LocalSolvers ℚ ℚ) := Checkpoint solvers .endpoint

/-- The invariant to restore is taken from the last common physical state. -/
def target (c : Pending solvers) : ℚ :=
  c.preparation.predecessor.coarse + c.preparation.predecessor.fine

def provisional {c : Pending solvers} (raw : c.EndpointResult) : ℚ × ℚ :=
  (raw.coarse.state, raw.fine.state)

def corrected {c : Pending solvers} (raw : c.EndpointResult) : ℚ × ℚ :=
  repairPair (target c) (provisional raw)

def debit {c : Pending solvers} (raw : c.EndpointResult) : ℚ :=
  repairDebit (provisional raw) (corrected raw)

/-- Both tied input debits and the repair use the one pre-cut budget. -/
def required {c : Pending solvers} (raw : c.EndpointResult) : ℚ :=
  c.plan.endCharge + debit raw

/-- Preparing a repair is pure. The actuator supplies the permission and
the exact reachable pair before the funding decision. -/
structure Actuator where
  prepare : (ℚ × ℚ) → ℚ → Option (ℚ × ℚ)

structure Accepted (actuator : Actuator) (c : Pending solvers) where
  ordinary : c.EndpointResult
  solved : c.solveEndpoint = some ordinary
  authorized : actuator.prepare (provisional ordinary) (target c) = some (corrected ordinary)
  funded : required ordinary ≤ c.accepted.storage

namespace Accepted

variable {actuator : Actuator} {c : Pending solvers} (a : Accepted actuator c)

def work : ℚ := c.endpointWork a.ordinary - debit a.ordinary

def snapshot : Snapshot ℚ ℚ .commonBoundary := by
  refine ⟨(corrected a.ordinary).1, (corrected a.ordinary).2, c.accepted.storage + a.work, ?_⟩
  have credit := a.ordinary.waves.energy_nonneg c.plan.positive.le
  have paid := a.funded
  unfold required at paid
  unfold work Checkpoint.endpointWork
  linarith

theorem conserves : a.snapshot.coarse + a.snapshot.fine = target c :=
  repairPair_conserves _ _

theorem receipt : a.snapshot.storage - c.accepted.storage = a.work := by
  change _ + _ - _ = _
  ring

/-- If the ordinary endpoint is passive, including the paid repair is passive. -/
theorem passive
    (ordinary : storage (provisional a.ordinary) + (c.publishEndpoint a.ordinary).storage
      ≤ storage (c.accepted.coarse, c.accepted.fine) + c.accepted.storage) :
    storage (a.snapshot.coarse, a.snapshot.fine) + a.snapshot.storage
      ≤ storage (c.accepted.coarse, c.accepted.fine) + c.accepted.storage := by
  have charge := storage_increase_le_repairDebit (provisional a.ordinary) (corrected a.ordinary)
  change _ ≤ debit a.ordinary at charge
  change storage (provisional a.ordinary) + (c.accepted.storage + c.endpointWork a.ordinary) ≤ _
    at ordinary
  change storage (corrected a.ordinary) + (c.accepted.storage + a.work) ≤ _
  unfold work
  linarith

end Accepted

inductive StopReason where
  | cancelled
  | solverRefused
  | actuatorRefused
  | correctionUnfunded (required available : ℚ)
  deriving DecidableEq

/-- Each refusal records what the installed solvers, actuator, and pre-cut budget permit. -/
inductive StopReason.Valid (actuator : Actuator) (c : Pending solvers) : StopReason → Prop where
  | cancelled : Valid actuator c .cancelled
  | solverRefused (solved : c.solveEndpoint = none) : Valid actuator c .solverRefused
  | actuatorRefused (raw : c.EndpointResult) (solved : c.solveEndpoint = some raw)
      (refused : actuator.prepare (provisional raw) (target c) ≠ some (corrected raw)) :
      Valid actuator c .actuatorRefused
  | correctionUnfunded (raw : c.EndpointResult) (solved : c.solveEndpoint = some raw)
      (ready : actuator.prepare (provisional raw) (target c) = some (corrected raw))
      (shortfall : c.accepted.storage < required raw) :
      Valid actuator c (.correctionUnfunded (required raw) c.accepted.storage)

/-- A stopped endpoint still returns the accepted fine midpoint. -/
inductive Outcome (actuator : Actuator) (c : Pending solvers) where
  | stopped (reason : StopReason) (valid : reason.Valid actuator c)
  | accepted (endpoint : Accepted actuator c)

private def resolveOrdinary (actuator : Actuator) (c : Pending solvers) (raw : c.EndpointResult)
    (solved : c.solveEndpoint = some raw) : Outcome actuator c :=
  if ready : actuator.prepare (provisional raw) (target c) = some (corrected raw) then
    if paid : required raw ≤ c.accepted.storage then .accepted ⟨raw, solved, ready, paid⟩
    else .stopped (.correctionUnfunded (required raw) c.accepted.storage)
      (.correctionUnfunded raw solved ready (not_le.mp paid))
  else .stopped .actuatorRefused (.actuatorRefused raw solved ready)

def resolve (actuator : Actuator) (c : Pending solvers) : Outcome actuator c :=
  match solved : c.solveEndpoint with
  | none => .stopped .solverRefused (.solverRefused solved)
  | some raw => resolveOrdinary actuator c raw solved

def cancel (actuator : Actuator) (c : Pending solvers) : Outcome actuator c :=
  .stopped .cancelled .cancelled

private theorem resolve_eq_ordinary (actuator : Actuator) (c : Pending solvers)
    (raw : c.EndpointResult) (solved : c.solveEndpoint = some raw) :
    resolve actuator c = resolveOrdinary actuator c raw solved := by
  unfold resolve
  split
  · rename_i refused
    simp [solved] at refused
  · rename_i actual verified
    have same : actual = raw := Option.some.inj (verified.symm.trans solved)
    subst actual
    rfl

theorem resolve_funded (actuator : Actuator) (c : Pending solvers) (raw : c.EndpointResult)
    (solved : c.solveEndpoint = some raw)
    (ready : actuator.prepare (provisional raw) (target c) = some (corrected raw))
    (paid : required raw ≤ c.accepted.storage) :
    resolve actuator c = .accepted ⟨raw, solved, ready, paid⟩ := by
  rw [resolve_eq_ordinary actuator c raw solved]
  simp [resolveOrdinary, ready, paid]

theorem resolve_shortfall (actuator : Actuator) (c : Pending solvers) (raw : c.EndpointResult)
    (solved : c.solveEndpoint = some raw)
    (ready : actuator.prepare (provisional raw) (target c) = some (corrected raw))
    (shortfall : c.accepted.storage < required raw) :
    resolve actuator c = .stopped (.correctionUnfunded (required raw) c.accepted.storage)
      (.correctionUnfunded raw solved ready shortfall) := by
  rw [resolve_eq_ordinary actuator c raw solved]
  simp [resolveOrdinary, ready, not_le.mpr shortfall]

theorem resolve_actuator_refusal (actuator : Actuator) (c : Pending solvers)
    (raw : c.EndpointResult) (solved : c.solveEndpoint = some raw)
    (refused : actuator.prepare (provisional raw) (target c) ≠ some (corrected raw)) :
    resolve actuator c = .stopped .actuatorRefused (.actuatorRefused raw solved refused) := by
  rw [resolve_eq_ordinary actuator c raw solved]
  simp [resolveOrdinary, refused]

theorem resolve_solver_refusal (actuator : Actuator) (c : Pending solvers)
    (refused : c.solveEndpoint = none) :
    resolve actuator c = .stopped .solverRefused (.solverRefused refused) := by
  unfold resolve
  split
  · rfl
  · rename_i raw solved
    simp [refused] at solved

/-- A pre-start upper bound can cover the correction without anticipating credits. -/
theorem funded_of_initial_bound (c : Pending solvers) (raw : c.EndpointResult) {bound : ℚ}
    (cost : debit raw ≤ bound)
    (held : c.plan.due .midpoint + bound ≤ c.preparation.predecessor.storage) :
    required raw ≤ c.accepted.storage := by
  cases c with
  | midpointAccepted prep mid =>
    change prep.plan.midCharge + prep.plan.endCharge + bound ≤ prep.predecessor.storage at held
    change prep.plan.endCharge + debit raw ≤ prep.predecessor.storage + mid.work
    have credit := energy_nonneg (show 0 ≤ prep.plan.h / 2 by linarith [prep.plan.positive])
      mid.fine.waves
    unfold AcceptedMidpoint.work
    linarith

namespace Outcome

variable {actuator : Actuator} {c : Pending solvers}

def cut : Outcome actuator c → Cut
  | .stopped _ _ => .fineMidpoint
  | .accepted _ => .commonBoundary

def snapshot : (out : Outcome actuator c) → Snapshot ℚ ℚ out.cut
  | .stopped _ _ => c.cancel
  | .accepted a => a.snapshot

/-- Instants measured from the accepted common window start. -/
def times (start : ℚ) : Outcome actuator c → ℚ × ℚ
  | .stopped _ _ => (start, start + c.plan.h / 2)
  | .accepted _ => (start + c.plan.h, start + c.plan.h)

def prefixWork (c : Pending solvers) : ℚ :=
  c.accepted.storage - c.preparation.predecessor.storage

def work : Outcome actuator c → ℚ
  | .stopped _ _ => prefixWork c
  | .accepted a => prefixWork c + a.work

theorem receipt (out : Outcome actuator c) :
    out.snapshot.storage - c.preparation.predecessor.storage = out.work := by
  cases out with
  | stopped => rfl
  | accepted a =>
    change a.snapshot.storage - c.preparation.predecessor.storage =
      c.accepted.storage - c.preparation.predecessor.storage + a.work
    linarith [a.receipt]

/-- Prediction samples change only after common acceptance. -/
def common : Outcome actuator c → Snapshot ℚ ℚ .commonBoundary
  | .stopped _ _ => c.preparation.predecessor
  | .accepted a => a.snapshot

end Outcome

structure CommonHistory (s : Snapshot ℚ ℚ .commonBoundary) where
  coarse : History
  fine : History
  coarseCurrent : coarse.current = s.coarse
  fineCurrent : fine.current = s.fine

/-- The repaired physical states supply the newest common-grid samples. -/
def Outcome.advanceHistory {actuator : Actuator} {c : Pending solvers} (out : Outcome actuator c)
    (prior : CommonHistory c.preparation.predecessor) : CommonHistory out.common :=
  match out with
  | .stopped _ _ => prior
  | .accepted a => ⟨⟨a.snapshot.coarse, prior.coarse.current, prior.coarse.previous⟩,
      ⟨a.snapshot.fine, prior.fine.current, prior.fine.previous⟩, rfl, rfl⟩

end Navier.Semantics.RadauEndpointRepair
