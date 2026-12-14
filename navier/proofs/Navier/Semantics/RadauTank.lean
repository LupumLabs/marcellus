import Navier.Semantics.MultirateWork
import Mathlib.Tactic.NormNum

/-! A funded ratio-two window publishes the first fine half-step at the midpoint.
The endpoint commit groups the coarse step and second fine half-step. Input charges are
fixed before the first solve. Both publications use results of the local solvers fixed at
preparation, run on the accepted predecessor states and frozen inputs. -/

namespace Navier.Semantics.RadauTank

set_option autoImplicit false

abbrev StageWaves := Fin 2 → ℚ

/-- A local step uses the same normalized work weights at either step length. -/
def energy (h : ℚ) (u : StageWaves) : ℚ :=
  h * (MultirateWork.radauFullAtNodes.weight 0 * u 0 ^ 2 +
    MultirateWork.radauFullAtNodes.weight 1 * u 1 ^ 2)

theorem energy_nonneg {h : ℚ} (hh : 0 ≤ h) (u : StageWaves) : 0 ≤ energy h u :=
  mul_nonneg hh (add_nonneg
    (mul_nonneg (MultirateWork.radauFullAtNodes.weight_pos 0).le (sq_nonneg _))
    (mul_nonneg (MultirateWork.radauFullAtNodes.weight_pos 1).le (sq_nonneg _)))

theorem energy_scale (h γ : ℚ) (u : StageWaves) :
    energy h (fun i => γ * u i) = γ ^ 2 * energy h u := by
  unfold energy
  ring

theorem portWork_eq (h : ℚ) (u v : StageWaves) :
    h * MultirateWork.Allocation.portWork MultirateWork.radauFullAtEnd 1 u v =
      energy h u - energy h v := by
  rw [MultirateWork.Allocation.portWork_eq, mul_sub]
  unfold energy MultirateWork.Allocation.energy MultirateWork.Allocation.available
  simp [Fin.sum_univ_two, MultirateWork.radauFullAtEnd]

structure History where
  current : ℚ
  previous : ℚ
  oldest : ℚ

def History.predict (u : History) (θ : ℚ) : ℚ :=
  ((θ + 1) * (θ + 2) / 2) * u.current - θ * (θ + 2) * u.previous +
    (θ * (θ + 1) / 2) * u.oldest

theorem History.reproduces_quadratic (a b c θ : ℚ) :
    (⟨c, a - b + c, 4 * a - 2 * b + c⟩ : History).predict θ = a * θ ^ 2 + b * θ + c := by
  unfold predict
  ring

structure EndpointWaves where
  coarse : StageWaves
  fine : StageWaves

def EndpointWaves.energy (h : ℚ) (u : EndpointWaves) : ℚ :=
  RadauTank.energy h u.coarse + RadauTank.energy (h / 2) u.fine

theorem EndpointWaves.energy_nonneg {h : ℚ} (hh : 0 ≤ h) (u : EndpointWaves) :
    0 ≤ u.energy h :=
  add_nonneg (RadauTank.energy_nonneg hh _) (RadauTank.energy_nonneg (by linarith) _)

inductive Cut where
  | commonBoundary
  | fineMidpoint

inductive Phase where
  | midpoint
  | endpoint

def Phase.predecessor : Phase → Cut
  | .midpoint => .commonBoundary
  | .endpoint => .fineMidpoint

/-- The two halves use one frozen input plan for the entire macro window. -/
structure Plan where
  h : ℚ
  positive : 0 < h
  midpoint : StageWaves
  endpoint : EndpointWaves

/-- Freeze the common-boundary samples at `t`, `t - h`, and `t - 2*h` before either solve. -/
def Plan.predict (h : ℚ) (hh : 0 < h) (coarseOut fineOut : History) : Plan where
  h := h
  positive := hh
  midpoint := ![coarseOut.predict (MultirateWork.radauHalvesAtNodes.time 0),
    coarseOut.predict (MultirateWork.radauHalvesAtNodes.time 1)]
  endpoint := ⟨fun i => fineOut.predict (MultirateWork.radauFullAtNodes.time i),
    ![coarseOut.predict (MultirateWork.radauHalvesAtNodes.time 2),
      coarseOut.predict (MultirateWork.radauHalvesAtNodes.time 3)]⟩

def Plan.midCharge (p : Plan) : ℚ := energy (p.h / 2) p.midpoint

def Plan.endCharge (p : Plan) : ℚ := p.endpoint.energy p.h

def Plan.due (p : Plan) : Phase → ℚ
  | .midpoint => p.midCharge + p.endCharge
  | .endpoint => p.endCharge

theorem Plan.midCharge_nonneg (p : Plan) : 0 ≤ p.midCharge :=
  energy_nonneg (by linarith [p.positive]) _

theorem Plan.endCharge_nonneg (p : Plan) : 0 ≤ p.endCharge :=
  p.endpoint.energy_nonneg p.positive.le

theorem Plan.due_nonneg (p : Plan) (phase : Phase) : 0 ≤ p.due phase := by
  cases phase
  · exact add_nonneg p.midCharge_nonneg p.endCharge_nonneg
  · exact p.endCharge_nonneg

def Plan.scale (p : Plan) (γ : ℚ) : Plan where
  h := p.h
  positive := p.positive
  midpoint := fun i => γ * p.midpoint i
  endpoint := ⟨fun i => γ * p.endpoint.coarse i, fun i => γ * p.endpoint.fine i⟩

theorem Plan.due_scale (p : Plan) (γ : ℚ) (phase : Phase) :
    (p.scale γ).due phase = γ ^ 2 * p.due phase := by
  cases phase <;> simp [due, midCharge, endCharge, EndpointWaves.energy, scale, energy_scale, mul_add]

structure Snapshot (Coarse Fine : Type*) (cut : Cut) where
  coarse : Coarse
  fine : Fine
  storage : ℚ
  storage_nonneg : 0 ≤ storage

structure Publication (State Waves : Type*) where
  state : State
  waves : Waves

/-- A local solver returns its successor state and outgoing waves together. -/
structure LocalSolvers (Coarse Fine : Type*) where
  coarse : ℚ → Coarse → StageWaves → Option (Publication Coarse StageWaves)
  fine : ℚ → Fine → StageWaves → Option (Publication Fine StageWaves)

/-- The common boundary reserves both publications before the first solve. -/
structure Preparation (Coarse Fine : Type*) where
  plan : Plan
  predecessor : Snapshot Coarse Fine .commonBoundary
  funded : plan.due .midpoint ≤ predecessor.storage

variable {Coarse Fine : Type*}

structure AcceptedMidpoint (solvers : LocalSolvers Coarse Fine) (prep : Preparation Coarse Fine) where
  fine : Publication Fine StageWaves
  solved : solvers.fine (prep.plan.h / 2) prep.predecessor.fine prep.plan.midpoint = some fine

namespace AcceptedMidpoint

variable {solvers : LocalSolvers Coarse Fine} {prep : Preparation Coarse Fine}

def work (next : AcceptedMidpoint solvers prep) : ℚ :=
  energy (prep.plan.h / 2) next.fine.waves - prep.plan.midCharge

theorem funded (next : AcceptedMidpoint solvers prep) :
    prep.plan.endCharge ≤ prep.predecessor.storage + next.work := by
  have hn := energy_nonneg (show 0 ≤ prep.plan.h / 2 by linarith [prep.plan.positive]) next.fine.waves
  have hf : prep.plan.midCharge + prep.plan.endCharge ≤ prep.predecessor.storage := prep.funded
  unfold work
  linarith

def snapshot (next : AcceptedMidpoint solvers prep) : Snapshot Coarse Fine .fineMidpoint :=
  ⟨prep.predecessor.coarse, next.fine.state, prep.predecessor.storage + next.work,
    le_trans prep.plan.endCharge_nonneg next.funded⟩

end AcceptedMidpoint

/-- The endpoint carries the original reservation and its accepted midpoint publication. -/
inductive Checkpoint (solvers : LocalSolvers Coarse Fine) : Phase → Type _ where
  | prepared (prep : Preparation Coarse Fine) : Checkpoint solvers .midpoint
  | midpointAccepted (prep : Preparation Coarse Fine)
      (next : AcceptedMidpoint solvers prep) : Checkpoint solvers .endpoint

namespace Checkpoint

variable {solvers : LocalSolvers Coarse Fine} {phase : Phase}

def preparation : Checkpoint solvers phase → Preparation Coarse Fine
  | .prepared prep => prep
  | .midpointAccepted prep _ => prep

def plan (c : Checkpoint solvers phase) : Plan := c.preparation.plan

def accepted : {phase : Phase} → Checkpoint solvers phase → Snapshot Coarse Fine phase.predecessor
  | .midpoint => fun c => c.preparation.predecessor
  | .endpoint => fun
    | .midpointAccepted _ next => next.snapshot

theorem funded (c : Checkpoint solvers phase) : c.plan.due phase ≤ c.accepted.storage := by
  cases c with
  | prepared prep => exact prep.funded
  | midpointAccepted prep next => exact next.funded

end Checkpoint

def prepare (solvers : LocalSolvers Coarse Fine) (plan : Plan)
    (s : Snapshot Coarse Fine .commonBoundary) :
    Except (Snapshot Coarse Fine .commonBoundary) (Checkpoint solvers .midpoint) :=
  if h : plan.due .midpoint ≤ s.storage then .ok (.prepared ⟨plan, s, h⟩) else .error s

theorem prepare_refuses (solvers : LocalSolvers Coarse Fine) (plan : Plan)
    (s : Snapshot Coarse Fine .commonBoundary) (h : s.storage < plan.due .midpoint) :
    prepare solvers plan s = .error s := by
  simp [prepare, not_le.mpr h]

theorem prepare_accepts (solvers : LocalSolvers Coarse Fine) (plan : Plan)
    (s : Snapshot Coarse Fine .commonBoundary) (h : plan.due .midpoint ≤ s.storage) :
    prepare solvers plan s = .ok (.prepared ⟨plan, s, h⟩) := by
  simp [prepare, h]

namespace Checkpoint

variable {solvers : LocalSolvers Coarse Fine} {phase : Phase}

abbrev MidpointResult (c : Checkpoint solvers .midpoint) := AcceptedMidpoint solvers c.preparation

/-- The coarse and second fine batches have a single publication cutoff. -/
structure EndpointResult (c : Checkpoint solvers .endpoint) where
  coarse : Publication Coarse StageWaves
  fine : Publication Fine StageWaves
  coarseSolved : solvers.coarse c.plan.h c.accepted.coarse c.plan.endpoint.coarse = some coarse
  fineSolved : solvers.fine (c.plan.h / 2) c.accepted.fine c.plan.endpoint.fine = some fine

def EndpointResult.waves {c : Checkpoint solvers .endpoint} (next : c.EndpointResult) :
    EndpointWaves :=
  ⟨next.coarse.waves, next.fine.waves⟩

def solveMidpoint (c : Checkpoint solvers .midpoint) : Option c.MidpointResult :=
  match solved : solvers.fine (c.plan.h / 2) c.accepted.fine c.plan.midpoint with
  | some fine => some ⟨fine, solved⟩
  | none => none

theorem solveMidpoint_eq_some (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    c.solveMidpoint = some next := by
  unfold solveMidpoint
  split
  · rename_i fine solved
    cases next with
    | mk published verified =>
      have same : fine = published := Option.some.inj (solved.symm.trans verified)
      cases same
      rfl
  · rename_i failed
    have impossible : none = some next.fine := failed.symm.trans next.solved
    cases impossible

def solveEndpoint (c : Checkpoint solvers .endpoint) : Option c.EndpointResult :=
  match coarseSolved : solvers.coarse c.plan.h c.accepted.coarse c.plan.endpoint.coarse,
      fineSolved : solvers.fine (c.plan.h / 2) c.accepted.fine c.plan.endpoint.fine with
  | some coarse, some fine => some ⟨coarse, fine, coarseSolved, fineSolved⟩
  | _, _ => none

/-- Cancellation drops the reservation and preserves which cut was accepted. -/
def cancel (c : Checkpoint solvers phase) : Snapshot Coarse Fine phase.predecessor := c.accepted

def available (c : Checkpoint solvers phase) : ℚ :=
  c.accepted.storage - c.plan.due phase

theorem available_nonneg (c : Checkpoint solvers phase) : 0 ≤ c.available :=
  sub_nonneg.mpr c.funded

theorem cancel_releases_only_unspent (c : Checkpoint solvers phase) :
    c.cancel.storage = c.available + c.plan.due phase := by
  simp [cancel, available]

def midpointWork (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) : ℚ := next.work

def endpointWork (c : Checkpoint solvers .endpoint) (next : c.EndpointResult) : ℚ :=
  next.waves.energy c.plan.h - c.plan.endCharge

def publishMidpoint (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    Checkpoint solvers .endpoint := .midpointAccepted c.preparation next

theorem publishMidpoint_eq (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    c.publishMidpoint next = .midpointAccepted c.preparation next := rfl

def publishEndpoint (c : Checkpoint solvers .endpoint) (next : c.EndpointResult) :
    Snapshot Coarse Fine .commonBoundary := by
  have hn := next.waves.energy_nonneg c.plan.positive.le
  have hf : c.plan.endCharge ≤ c.accepted.storage := c.funded
  refine ⟨next.coarse.state, next.fine.state, c.accepted.storage + c.endpointWork next, ?_⟩
  unfold endpointWork
  linarith

theorem midpoint_keeps_plan (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    (c.publishMidpoint next).plan = c.plan := rfl

/-- An absent publication releases the reservation at the current accepted cut. -/
def resolveMidpoint (c : Checkpoint solvers .midpoint) (next : Option c.MidpointResult) :
    Except (Snapshot Coarse Fine .commonBoundary) (Checkpoint solvers .endpoint) :=
  match next with
  | some next => .ok (c.publishMidpoint next)
  | none => .error c.cancel

/-- Every endpoint continues a successful preparation and its exact midpoint solver result. -/
theorem endpoint_origin (c : Checkpoint solvers .endpoint) :
    ∃ (start : Checkpoint solvers .midpoint) (mid : start.MidpointResult),
      prepare solvers c.plan c.preparation.predecessor = .ok start ∧
      start.solveMidpoint = some mid ∧ start.resolveMidpoint (some mid) = .ok c := by
  cases c with
  | midpointAccepted prep mid =>
    let start : Checkpoint solvers .midpoint := .prepared prep
    exact ⟨start, mid, prepare_accepts _ _ _ prep.funded, start.solveMidpoint_eq_some mid, rfl⟩

def resolveEndpoint (c : Checkpoint solvers .endpoint) (next : Option c.EndpointResult) :
    Except (Snapshot Coarse Fine .fineMidpoint) (Snapshot Coarse Fine .commonBoundary) :=
  match next with
  | some next => .ok (c.publishEndpoint next)
  | none => .error c.cancel

theorem midpoint_solve_refused (c : Checkpoint solvers .midpoint)
    (failed : solvers.fine (c.plan.h / 2) c.accepted.fine c.plan.midpoint = none) :
    c.resolveMidpoint c.solveMidpoint = .error c.accepted := by
  unfold solveMidpoint
  split
  · rename_i solved
    simp [failed] at solved
  · rfl

theorem endpoint_solve_refused (c : Checkpoint solvers .endpoint)
    (failed : solvers.coarse c.plan.h c.accepted.coarse c.plan.endpoint.coarse = none ∨
      solvers.fine (c.plan.h / 2) c.accepted.fine c.plan.endpoint.fine = none) :
    c.resolveEndpoint c.solveEndpoint = .error c.accepted := by
  rcases failed with coarse | fine
  · simp [resolveEndpoint, solveEndpoint, coarse, cancel]
  · simp [resolveEndpoint, solveEndpoint, fine, cancel]

theorem midpoint_work_eq_portWork (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    c.midpointWork next = (c.plan.h / 2) *
      MultirateWork.Allocation.portWork MultirateWork.radauFullAtEnd 1
        next.fine.waves c.plan.midpoint :=
  (portWork_eq _ _ _).symm

theorem endpoint_work_eq_portWork (c : Checkpoint solvers .endpoint) (next : c.EndpointResult) :
    c.endpointWork next =
      c.plan.h * MultirateWork.Allocation.portWork MultirateWork.radauFullAtEnd 1
        next.coarse.waves c.plan.endpoint.coarse +
      (c.plan.h / 2) * MultirateWork.Allocation.portWork MultirateWork.radauFullAtEnd 1
        next.fine.waves c.plan.endpoint.fine := by
  simp only [endpointWork, Plan.endCharge, EndpointWaves.energy, EndpointResult.waves, portWork_eq]
  ring

theorem midpoint_receipt (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    c.midpointWork next = (c.publishMidpoint next).accepted.storage - c.accepted.storage := by
  change _ = c.accepted.storage + c.midpointWork next - c.accepted.storage
  ring

theorem midpoint_available (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    (c.publishMidpoint next).available =
      c.available + energy (c.plan.h / 2) next.fine.waves := by
  change c.accepted.storage + c.midpointWork next - c.plan.endCharge =
    c.accepted.storage - (c.plan.midCharge + c.plan.endCharge) + _
  unfold midpointWork AcceptedMidpoint.work plan
  ring

theorem endpoint_receipt (c : Checkpoint solvers .endpoint) (next : c.EndpointResult) :
    c.endpointWork next = (c.publishEndpoint next).storage - c.accepted.storage := by
  change _ = c.accepted.storage + c.endpointWork next - c.accepted.storage
  ring

theorem resolve_midpoint_receipt (c : Checkpoint solvers .midpoint)
    (next : Option c.MidpointResult) :
    (match c.resolveMidpoint next with
      | .error s => s.storage
      | .ok pending => pending.accepted.storage) - c.accepted.storage =
      next.elim 0 (c.midpointWork ·) := by
  cases next with
  | none => exact sub_self _
  | some next => exact (c.midpoint_receipt next).symm

theorem resolve_endpoint_receipt (c : Checkpoint solvers .endpoint)
    (next : Option c.EndpointResult) :
    (match c.resolveEndpoint next with
      | .error s => s.storage
      | .ok s => s.storage) - c.accepted.storage = next.elim 0 (c.endpointWork ·) := by
  cases next with
  | none => exact sub_self _
  | some next => exact (c.endpoint_receipt next).symm

theorem cancel_after_midpoint (c : Checkpoint solvers .midpoint) (next : c.MidpointResult) :
    (c.publishMidpoint next).cancel.coarse = c.accepted.coarse ∧
    (c.publishMidpoint next).cancel.fine = next.fine.state ∧
    (c.publishMidpoint next).cancel.storage - c.accepted.storage = c.midpointWork next :=
  ⟨rfl, rfl, (c.midpoint_receipt next).symm⟩

theorem window_receipt (c : Checkpoint solvers .midpoint) (mid : c.MidpointResult)
    (finish : (c.publishMidpoint mid).EndpointResult) :
    c.midpointWork mid + (c.publishMidpoint mid).endpointWork finish =
      ((c.publishMidpoint mid).publishEndpoint finish).storage - c.accepted.storage := by
  rw [c.midpoint_receipt mid, (c.publishMidpoint mid).endpoint_receipt finish]
  ring

end Checkpoint

theorem prepare_refused_no_endpoint (solvers : LocalSolvers Coarse Fine) (plan : Plan)
    (s : Snapshot Coarse Fine .commonBoundary) (refused : prepare solvers plan s = .error s) :
    ¬ ∃ c : Checkpoint solvers .endpoint, c.plan = plan ∧ c.preparation.predecessor = s := by
  rintro ⟨c, samePlan, samePredecessor⟩
  obtain ⟨start, _, prepared, _, _⟩ := c.endpoint_origin
  rw [samePlan, samePredecessor, refused] at prepared
  cases prepared

/-- With positive original demand a single rational factor makes every scaled stage affordable. -/
theorem attenuation_funded {storage r : ℚ} (hs : 0 ≤ storage) (hr : 0 < r) :
    min 1 (storage / r) ^ 2 * r ≤ storage := by
  by_cases h : r ≤ storage
  · rw [min_eq_left ((le_div_iff₀ hr).mpr (by simpa using h))]
    simpa using h
  · have hγ : storage / r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using (le_of_not_ge h))
    rw [min_eq_right hγ]
    calc
      (storage / r) ^ 2 * r = (storage / r) * storage := by field_simp
      _ ≤ 1 * storage := mul_le_mul_of_nonneg_right hγ hs
      _ = storage := one_mul _

def Plan.attenuate (p : Plan) (storage : ℚ) : Plan :=
  if p.due .midpoint = 0 then p else p.scale (min 1 (storage / p.due .midpoint))

theorem Plan.attenuate_funded (p : Plan) {storage : ℚ} (hs : 0 ≤ storage) :
    (p.attenuate storage).due .midpoint ≤ storage := by
  by_cases hz : p.due .midpoint = 0
  · simp [attenuate, hz, hs]
  · simp only [attenuate, hz, if_false, due_scale]
    exact attenuation_funded hs (lt_of_le_of_ne (p.due_nonneg .midpoint) (Ne.symm hz))

theorem Plan.attenuate_eq_self (p : Plan) {storage : ℚ} (h : p.due .midpoint ≤ storage) :
    p.attenuate storage = p := by
  by_cases hz : p.due .midpoint = 0
  · simp [attenuate, hz]
  · have hp := lt_of_le_of_ne (p.due_nonneg .midpoint) (Ne.symm hz)
    have hγ : 1 ≤ storage / p.due .midpoint := (le_div_iff₀ hp).mpr (by simpa using h)
    cases p
    simp only [attenuate, hz, if_false, min_eq_left hγ, scale, one_mul]

def storageAt (s : ℚ) (net : Nat → ℚ) (n : Nat) : ℚ :=
  s + ∑ i ∈ Finset.range n, net i

/-- A bound on per-window depletion and on requested reserves suffices up to the horizon. -/
theorem funded_through {s reserve depletion : ℚ} {horizon : Nat}
    {net request : Nat → ℚ} (hd : 0 ≤ depletion)
    (hs : reserve + (horizon : ℚ) * depletion ≤ s)
    (hn : ∀ i < horizon, -depletion ≤ net i)
    (hr : ∀ i < horizon, request i ≤ reserve) {n : Nat} (h : n < horizon) :
    request n ≤ storageAt s net n := by
  have hsum : ∀ i ≤ horizon, -(i : ℚ) * depletion ≤ ∑ j ∈ Finset.range i, net j := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith [ih (by omega), hn i (by omega)]
  have hcast : (n : ℚ) ≤ (horizon : ℚ) := by exact_mod_cast h.le
  have hbudget := mul_le_mul_of_nonneg_right hcast hd
  unfold storageAt
  linarith [hr n h, hsum n h.le]

namespace Controls

private def coarseBatch (h : ℚ) (state : Nat) (incoming : StageWaves) :
    Publication Nat StageWaves :=
  ⟨state + 1, ![2 * h + incoming 0, incoming 1]⟩

private def fineBatch (h : ℚ) (state : Nat) (incoming : StageWaves) :
    Publication Nat StageWaves :=
  ⟨state + 1, fun i => incoming i - 4 * h⟩

private def solvers : LocalSolvers Nat Nat where
  coarse := fun h state incoming => some (coarseBatch h state incoming)
  fine := fun h state incoming => some (fineBatch h state incoming)

private def planWithCoarse (coarse : StageWaves) : Plan :=
  ⟨1, by decide +kernel, fun _ => 2, ⟨coarse, fun _ => 2⟩⟩

private def plan : Plan := planWithCoarse (fun _ => 0)

private def initial : Snapshot Nat Nat .commonBoundary := ⟨10, 20, 9, by decide +kernel⟩

private def started : Checkpoint solvers .midpoint := .prepared ⟨plan, initial, by decide +kernel⟩

private def midpointResult (c : Checkpoint solvers .midpoint) : c.MidpointResult :=
  ⟨fineBatch (c.plan.h / 2) c.accepted.fine c.plan.midpoint, rfl⟩

private def endpointResult (c : Checkpoint solvers .endpoint) : c.EndpointResult :=
  ⟨coarseBatch c.plan.h c.accepted.coarse c.plan.endpoint.coarse,
    fineBatch (c.plan.h / 2) c.accepted.fine c.plan.endpoint.fine, rfl, rfl⟩

private def mid : started.MidpointResult := midpointResult started

private def pending : Checkpoint solvers .endpoint := started.publishMidpoint mid

private def finish : pending.EndpointResult := endpointResult pending

theorem zero_tank_refuses : prepare solvers plan ⟨10, 20, 0, by decide +kernel⟩ =
    .error (⟨10, 20, 0, by decide +kernel⟩ : Snapshot Nat Nat .commonBoundary) :=
  prepare_refuses _ _ _ (by decide +kernel)

private def midpointOnlyPlan : Plan :=
  ⟨1, by decide +kernel, fun _ => 2, ⟨fun _ => 0, fun _ => 0⟩⟩

private def emptyTank : Snapshot Nat Nat .commonBoundary := ⟨10, 20, 0, by decide +kernel⟩

theorem zero_endpoint_demand_cannot_bypass_prepare :
    midpointOnlyPlan.due .midpoint = 2 ∧ midpointOnlyPlan.due .endpoint = 0 ∧
      prepare solvers midpointOnlyPlan emptyTank = .error emptyTank ∧
      ¬ ∃ c : Checkpoint solvers .endpoint,
        c.plan = midpointOnlyPlan ∧ c.preparation.predecessor = emptyTank := by
  have refused := prepare_refuses solvers midpointOnlyPlan emptyTank (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, refused, prepare_refused_no_endpoint _ _ _ refused⟩

theorem zero_history_admits_zero_tank :
    let init : Snapshot Nat Nat .commonBoundary := ⟨10, 20, 0, by decide +kernel⟩
    let p := Plan.predict 1 (by decide +kernel) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
    prepare solvers (p.attenuate init.storage) init =
      .ok (.prepared ⟨p, init, by decide +kernel⟩) := by
  dsimp only
  rw [Plan.attenuate, if_pos (by decide +kernel)]
  exact prepare_accepts _ _ _ (by decide +kernel)

theorem attenuated_proposal_funded :
    let p := Plan.predict 1 (by decide +kernel) ⟨1, 1, 1⟩ ⟨0, 0, 0⟩
    p.due .midpoint = 1 ∧ (p.attenuate (1 / 4)).due .midpoint = 1 / 16 := by
  decide +kernel

theorem signed_partial_release :
    pending.cancel.coarse = 10 ∧ pending.cancel.fine = 21 ∧ pending.cancel.storage = 7 ∧
      pending.available = 5 ∧ started.midpointWork mid = -2 ∧
      pending.cancel.storage ≠ pending.accepted.storage + pending.plan.due .endpoint := by
  decide +kernel

theorem completed_prefix :
    let s := pending.publishEndpoint finish
    s.coarse = 11 ∧ s.fine = 22 ∧ s.storage = 8 ∧ pending.endpointWork finish = 1 ∧
      started.midpointWork mid + pending.endpointWork finish = -1 := by
  decide +kernel

theorem checked_solver_publications :
    started.resolveMidpoint started.solveMidpoint = .ok pending ∧
      pending.resolveEndpoint pending.solveEndpoint = .ok (pending.publishEndpoint finish) :=
  ⟨rfl, rfl⟩

theorem canceled_attempts_preserve_accepted_cuts :
    started.resolveMidpoint none = .error initial ∧
      pending.resolveEndpoint none = .error pending.accepted :=
  ⟨rfl, rfl⟩

private def otherStart : Checkpoint solvers .midpoint :=
  .prepared ⟨plan, {initial with fine := 22}, by decide +kernel⟩

private def otherMidpoint : Checkpoint solvers .endpoint :=
  otherStart.publishMidpoint (midpointResult otherStart)

/-- A budget and a phase do not determine the accepted numerical predecessor. -/
theorem balance_cannot_recover_midpoint :
    pending.accepted.storage = otherMidpoint.accepted.storage ∧
      pending.available = otherMidpoint.available ∧
      pending.cancel.fine ≠ otherMidpoint.cancel.fine := by
  decide +kernel

theorem endpoint_rejects_other_midpoint :
    ¬ ∃ next : pending.EndpointResult, next.fine = (endpointResult otherMidpoint).fine := by
  rintro ⟨next, reused⟩
  have same := Option.some.inj (finish.fineSolved.symm.trans next.fineSolved)
  have wrong : 22 = 24 := congrArg Publication.state (same.trans reused)
  omega

private def changedPlan : Plan := planWithCoarse ![1, 0]

private def otherPlan : Checkpoint solvers .endpoint :=
  let start : Checkpoint solvers .midpoint := .prepared ⟨changedPlan, initial, by decide +kernel⟩
  start.publishMidpoint (midpointResult start)

theorem endpoint_rejects_other_frozen_plan :
    pending.accepted.coarse = otherPlan.accepted.coarse ∧
      pending.accepted.fine = otherPlan.accepted.fine ∧
      pending.plan.endpoint.coarse 0 ≠ otherPlan.plan.endpoint.coarse 0 ∧
      finish.coarse.waves 0 = 2 ∧ (endpointResult otherPlan).coarse.waves 0 = 3 ∧
      ¬ ∃ next : pending.EndpointResult, next.coarse = (endpointResult otherPlan).coarse := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  rintro ⟨next, reused⟩
  have same := Option.some.inj (finish.coarseSolved.symm.trans next.coarseSolved)
  have different : finish.coarse.waves 0 ≠ (endpointResult otherPlan).coarse.waves 0 := by
    decide +kernel
  exact different (congrArg (fun batch => batch.waves 0) (same.trans reused))

end Controls

/-- info: 'Navier.Semantics.RadauTank.History.reproduces_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms History.reproduces_quadratic

/-- info: 'Navier.Semantics.RadauTank.prepare_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepare_refuses

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.endpoint_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.endpoint_origin

/-- info: 'Navier.Semantics.RadauTank.prepare_refused_no_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepare_refused_no_endpoint

/-- info: 'Navier.Semantics.RadauTank.Controls.zero_endpoint_demand_cannot_bypass_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.zero_endpoint_demand_cannot_bypass_prepare

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.endpoint_work_eq_portWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.endpoint_work_eq_portWork

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.midpoint_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.midpoint_available

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.cancel_after_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.cancel_after_midpoint

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.window_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.window_receipt

/-- info: 'Navier.Semantics.RadauTank.Plan.attenuate_funded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.attenuate_funded

/-- info: 'Navier.Semantics.RadauTank.funded_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms funded_through

/-- info: 'Navier.Semantics.RadauTank.Controls.signed_partial_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.signed_partial_release

/-- info: 'Navier.Semantics.RadauTank.Controls.balance_cannot_recover_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.balance_cannot_recover_midpoint

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.endpoint_solve_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.endpoint_solve_refused

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.resolve_midpoint_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.resolve_midpoint_receipt

/-- info: 'Navier.Semantics.RadauTank.Checkpoint.resolve_endpoint_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Checkpoint.resolve_endpoint_receipt

/-- info: 'Navier.Semantics.RadauTank.Controls.endpoint_rejects_other_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.endpoint_rejects_other_midpoint

/-- info: 'Navier.Semantics.RadauTank.Controls.endpoint_rejects_other_frozen_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.endpoint_rejects_other_frozen_plan

end Navier.Semantics.RadauTank
