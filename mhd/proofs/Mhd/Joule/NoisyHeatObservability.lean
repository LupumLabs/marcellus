import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Owner heat under bounded observation error

A report constrains the trajectory that produced it. The policy uses the reports
available before each action, and one calibration applies throughout the trajectory.
-/

namespace Mhd.NoisyHeatObservability

section Contract

variable {Calibration State Action Report : Type*}

/-- `reports` gives the permitted readouts for one transition, including its errors.
Cross-step dependencies can be stored in the state or shared calibration. The safety
predicate is evaluated before the transition and covers the action's excursion. -/
structure Experiment (Calibration State Action Report : Type*) where
  initial : Calibration → Set State
  advance : Calibration → Action → State → Set State
  reports : Calibration → Action → State → State → Set Report
  safe : Calibration → Action → State → Prop

/-- `n` reports enclose `n + 1` states, including the state before the first action. -/
structure Trajectory (Calibration State : Type*) (n : ℕ) where
  calibration : Calibration
  state : Fin (n + 1) → State

def Trajectory.take {m n : ℕ} (trajectory : Trajectory Calibration State n)
    (h : m ≤ n) : Trajectory Calibration State m where
  calibration := trajectory.calibration
  state i := trajectory.state (i.castLE (Nat.succ_le_succ h))

abbrev Policy (Report Action : Type*) := List Report → Action

def Experiment.compatible (experiment : Experiment Calibration State Action Report)
    (policy : Policy Report Action) (history : List Report) :
    Set (Trajectory Calibration State history.length) :=
  { trajectory | trajectory.state 0 ∈ experiment.initial trajectory.calibration ∧
    ∀ k : Fin history.length,
      let action := policy (history.take k.val)
      let before := trajectory.state k.castSucc
      let after := trajectory.state k.succ
      after ∈ experiment.advance trajectory.calibration action before ∧
        history.get k ∈ experiment.reports trajectory.calibration action before after }

theorem Experiment.compatible_take {experiment : Experiment Calibration State Action Report}
    {policy : Policy Report Action} {history : List Report}
    {trajectory : Trajectory Calibration State history.length}
    (fits : trajectory ∈ experiment.compatible policy history) (n : ℕ) :
    trajectory.take (List.length_take_le' n history) ∈
      experiment.compatible policy (history.take n) := by
  refine ⟨fits.1, ?_⟩
  intro k
  have hk : k.val ≤ n := (k.isLt.trans_le (List.length_take_le n history)).le
  have step := fits.2 (k.castLE (List.length_take_le' n history))
  simpa only [Trajectory.take, Fin.val_castLE, List.take_take, Nat.min_eq_left hk,
    List.get_eq_getElem, List.getElem_take, Fin.castLE_succ, Fin.castLE_castSucc,
    Fin.castSucc_castLE] using step

/-- The action must be safe for every trajectory compatible with the reports already
available at the decision. A compatible trajectory separately witnesses reachability. -/
def Experiment.safeAt (experiment : Experiment Calibration State Action Report)
    (policy : Policy Report Action) (history : List Report) : Prop :=
  ∀ ⦃trajectory⦄, trajectory ∈ experiment.compatible policy history →
    experiment.safe trajectory.calibration (policy history) (trajectory.state (Fin.last _))

def Experiment.prefixSafe (experiment : Experiment Calibration State Action Report)
    (policy : Policy Report Action) (history : List Report) : Prop :=
  ∀ k : Fin history.length, experiment.safeAt policy (history.take k.val)

theorem Experiment.safe_along_compatible {experiment : Experiment Calibration State Action Report}
    {policy : Policy Report Action} {history : List Report}
    (safe : experiment.prefixSafe policy history)
    {trajectory : Trajectory Calibration State history.length}
    (fits : trajectory ∈ experiment.compatible policy history) (k : Fin history.length) :
    experiment.safe trajectory.calibration (policy (history.take k.val))
      (trajectory.state k.castSucc) := by
  have h := safe k (experiment.compatible_take fits k.val)
  have index : (Fin.last (history.take k.val).length).castLE
      (Nat.succ_le_succ (List.length_take_le' k.val history)) = k.castSucc :=
    Fin.ext (List.length_take_of_le k.isLt.le)
  simpa only [Trajectory.take, index] using h

section Bounds

variable {K Candidate Coordinate : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def WithinTolerance (feasible : Set Candidate) (target : Candidate → Coordinate → K)
    (estimate tolerance : Coordinate → K) : Prop :=
  ∀ ⦃x⦄, x ∈ feasible → ∀ i, |estimate i - target x i| ≤ tolerance i

/-- Two compatible trajectories constrain any estimate from their common transcript. -/
theorem same_transcript_lower_bound (experiment : Experiment Calibration State Action Report)
    (policy : Policy Report Action) (history : List Report)
    (target : Trajectory Calibration State history.length → Coordinate → K)
    (estimate : List Report → Coordinate → K)
    {left right : Trajectory Calibration State history.length}
    (_ : left ∈ experiment.compatible policy history)
    (_ : right ∈ experiment.compatible policy history) (i : Coordinate) :
    |target left i - target right i| / 2 ≤
      max |estimate history i - target left i| |estimate history i - target right i| := by
  have triangle := abs_sub_le (target left i) (estimate history i) (target right i)
  rw [abs_sub_comm (target left i) (estimate history i)] at triangle
  linarith only [triangle,
    le_max_left |estimate history i - target left i| |estimate history i - target right i|,
    le_max_right |estimate history i - target left i| |estimate history i - target right i|]

theorem separated_pair_refutes_tolerance (experiment : Experiment Calibration State Action Report)
    (policy : Policy Report Action) (history : List Report)
    (target : Trajectory Calibration State history.length → Coordinate → K)
    (estimate : List Report → Coordinate → K) (tolerance : Coordinate → K)
    {left right} (hl : left ∈ experiment.compatible policy history)
    (hr : right ∈ experiment.compatible policy history) {i : Coordinate}
    (wide : tolerance i < |target left i - target right i| / 2) :
    ¬ WithinTolerance (experiment.compatible policy history) target (estimate history) tolerance := by
  intro accurate
  exact (not_le_of_gt wide) ((same_transcript_lower_bound experiment policy history target estimate
    hl hr i).trans (max_le (accurate hl i) (accurate hr i)))

/-- Midpoints of enclosing intervals certify an upper bound on each coordinate error. -/
theorem midpoint_covers (feasible : Set Candidate) (target : Candidate → Coordinate → K)
    {lo hi tolerance : Coordinate → K}
    (cover : ∀ ⦃x⦄, x ∈ feasible → ∀ i, target x i ∈ Set.Icc (lo i) (hi i))
    (width : ∀ i, (hi i - lo i) / 2 ≤ tolerance i) :
    WithinTolerance feasible target (fun i => (lo i + hi i) / 2) tolerance := by
  intro x hx i
  obtain ⟨lower, upper⟩ := cover hx i
  exact abs_le.mpr ⟨by linarith only [upper, width i], by linarith only [lower, width i]⟩

/-- Exact bounds need not be attained. Each half width is the least achievable
coordinate error, and one midpoint estimate achieves all of them. -/
theorem sharp_coordinate_midpoint (feasible : Set Candidate) (nonempty : feasible.Nonempty)
    (target : Candidate → Coordinate → K) (lo hi : Coordinate → K)
    (lower : ∀ i, IsGLB ((fun x => target x i) '' feasible) (lo i))
    (upper : ∀ i, IsLUB ((fun x => target x i) '' feasible) (hi i)) :
    WithinTolerance feasible target (fun i => (lo i + hi i) / 2) (fun i => (hi i - lo i) / 2) ∧
    ∀ estimate tolerance, WithinTolerance feasible target estimate tolerance →
      ∀ i, (hi i - lo i) / 2 ∈ Set.Icc 0 (tolerance i) := by
  constructor
  · refine midpoint_covers feasible target (fun x hx i => ?_) (fun _ => le_rfl)
    have mem := Set.mem_image_of_mem (fun x => target x i) hx
    exact ⟨(lower i).1 mem, (upper i).1 mem⟩
  · intro estimate tolerance accurate i
    have ordered := isGLB_le_isLUB (lower i) (upper i) (nonempty.image _)
    have lowerBound : estimate i - tolerance i ∈ lowerBounds ((fun x => target x i) '' feasible) := by
      rintro _ ⟨x, hx, rfl⟩
      linarith only [(abs_le.mp (accurate hx i)).2]
    have upperBound : estimate i + tolerance i ∈ upperBounds ((fun x => target x i) '' feasible) := by
      rintro _ ⟨x, hx, rfl⟩
      linarith only [(abs_le.mp (accurate hx i)).1]
    exact ⟨by linarith only [ordered],
      by linarith only [(lower i).2 lowerBound, (upper i).2 upperBound]⟩

end Bounds

end Contract

namespace SharedOffset

/-- The ideal reading is zero. Both reports carry the same bounded sensor offset. -/
def experiment : Experiment ℚ Unit Unit ℚ where
  initial offset := fun _ => offset ∈ Set.Icc 0 1
  advance _ _ _ := Set.univ
  reports offset _ _ _ := {offset}
  safe _ _ _ := True

private theorem one_read {offset : ℚ} (admitted : offset ∈ Set.Icc 0 1) :
    (experiment.compatible (fun _ => ()) [offset]).Nonempty := by
  refine ⟨⟨offset, fun _ => ()⟩, admitted, ?_⟩
  intro k
  fin_cases k
  exact ⟨trivial, rfl⟩

theorem marginal_reads_can_conflict :
    (experiment.compatible (fun _ => ()) [0]).Nonempty ∧
    (experiment.compatible (fun _ => ()) [1]).Nonempty ∧
    ¬ (experiment.compatible (fun _ => ()) [0, 1]).Nonempty := by
  refine ⟨one_read (by norm_num), one_read (by norm_num), ?_⟩
  rintro ⟨trajectory, fits⟩
  have zeroReport : (0 : ℚ) = trajectory.calibration := (fits.2 (0 : Fin 2)).2
  have oneReport : (1 : ℚ) = trajectory.calibration := (fits.2 (1 : Fin 2)).2
  norm_num [← zeroReport] at oneReport

end SharedOffset

namespace Cycle

/-!
The four-owner reference cycle has half-cell weights, unit baseline current and unit
heat capacities. The baseline and heater are monotone, and the differential is a
compressed measurement with zero sensing disturbance.
-/

inductive Phase where
  | initial
  | afterBaseline
  | afterHeater

structure State where
  imbalance : ℚ
  phase : Phase

inductive BaselineReadout where
  | driveCurrent
  | nextCurrent

inductive Action where
  | baseline (readout : BaselineReadout)
  | heater

def Action.start : Action → Phase
  | .baseline _ => .initial
  | .heater => .afterBaseline

def Action.advance (action : Action) (state : State) : State :=
  { state with phase := match action with
    | .baseline _ => .afterBaseline
    | .heater => .afterHeater }

def ownerEnergy (a : ℚ) (owner : Fin 4) : ℚ :=
  if owner.val % 2 = 0 then 1 + a else 1 - a

def temperature (state : State) (owner : Fin 4) : ℚ :=
  match state.phase with
  | .initial => 300
  | .afterBaseline => 300 + ownerEnergy state.imbalance owner
  | .afterHeater => 300 + ownerEnergy state.imbalance owner + if owner = 0 then 2 else 0

def nextCurrent (a alpha : ℚ) : ℚ := 1 / (1 + alpha * (1 + a ^ 2))

theorem nextCurrent_denominator_pos (a alpha : ℚ) (nonnegative : 0 ≤ alpha) :
    0 < 1 + alpha * (1 + a ^ 2) := by
  have nonnegativeTerm := mul_nonneg nonnegative (add_nonneg zero_le_one (sq_nonneg a))
  linarith only [nonnegativeTerm]

def heaterDifferential (a alpha : ℚ) : ℚ := alpha * (1 + a)

def BaselineReadout.prediction (readout : BaselineReadout) (a alpha : ℚ) : ℚ :=
  match readout with
  | .driveCurrent => 1
  | .nextCurrent => Cycle.nextCurrent a alpha

def experiment (calibration : Set ℚ) (ceiling : ℚ) : Experiment ℚ State Action ℚ where
  initial alpha := {state | alpha ∈ calibration ∧ 0 ≤ alpha ∧ |state.imbalance| ≤ 99 / 100 ∧
    state.phase = .initial}
  advance _ action state := {after | state.phase = action.start ∧ after = action.advance state}
  reports alpha action state _ := match action with
    | .baseline readout => {readout.prediction state.imbalance alpha}
    | .heater => {p | |p - heaterDifferential state.imbalance alpha| ≤ 1 / 2500}
  safe _ action state := state.phase = action.start ∧ ∀ owner,
    temperature state owner ≤ ceiling ∧ temperature (action.advance state) owner ≤ ceiling

def policy (readout : BaselineReadout) : Policy ℚ Action
  | [] => .baseline readout
  | _ :: _ => .heater

def run (a alpha : ℚ) : Trajectory ℚ State 2 where
  calibration := alpha
  state k := ⟨a, if k = 0 then .initial else if k = 1 then .afterBaseline else .afterHeater⟩

private theorem run_compatible {a alpha current p ceiling : ℚ} {calibration : Set ℚ}
    {readout : BaselineReadout} (ha : |a| ≤ 99 / 100) (hAlpha : alpha ∈ calibration)
    (nonnegative : 0 ≤ alpha)
    (hCurrent : current = readout.prediction a alpha)
    (hDiff : |p - heaterDifferential a alpha| ≤ 1 / 2500) :
    run a alpha ∈ (experiment calibration ceiling).compatible (policy readout) [current, p] := by
  refine ⟨⟨hAlpha, nonnegative, ha, rfl⟩, ?_⟩
  intro k
  fin_cases k
  · exact ⟨⟨rfl, rfl⟩, hCurrent⟩
  · exact ⟨⟨rfl, rfl⟩, hDiff⟩

inductive Target where
  | ownerTemperature (owner : Fin 4)
  | baselineNextCurrent

/-- These targets are frozen after the baseline and before the heater. With unit
heat capacities, the owner temperature error is also the owner energy error. -/
def baselineTarget (trajectory : Trajectory ℚ State 2) : Target → ℚ
  | .ownerTemperature owner => temperature (trajectory.state 1) owner
  | .baselineNextCurrent => nextCurrent (trajectory.state 1).imbalance trajectory.calibration

def tolerance : Target → ℚ
  | .ownerTemperature _ => 1 / 20
  | .baselineNextCurrent => 1 / 1000

def collisionHistory : List ℚ := [62500 / 63269, 37 / 2500]

def collisionExperiment : Experiment ℚ State Action ℚ :=
  experiment (Set.Icc (9 / 1000) (11 / 1000)) 305

def collisionLeft : Trajectory ℚ State 2 := run (12 / 25) (1 / 100)
def collisionRight : Trajectory ℚ State 2 := run (13 / 37) (1369 / 125000)

theorem collision_exact_readings :
    (nextCurrent (12 / 25) (1 / 100), heaterDifferential (12 / 25) (1 / 100)) =
      (62500 / 63269, 37 / 2500) ∧
    (nextCurrent (13 / 37) (1369 / 125000), heaterDifferential (13 / 37) (1369 / 125000)) =
      (62500 / 63269, 37 / 2500) := by
  norm_num [nextCurrent, heaterDifferential, Prod.mk_inj]

theorem collision_compatible :
    collisionLeft ∈ collisionExperiment.compatible (policy .nextCurrent) collisionHistory ∧
    collisionRight ∈ collisionExperiment.compatible (policy .nextCurrent) collisionHistory := by
  constructor <;> apply run_compatible <;>
    norm_num [BaselineReadout.prediction, nextCurrent, heaterDifferential, Set.mem_Icc]

theorem temperature_le_unanchored_bound (state : State) (bound : |state.imbalance| ≤ 99 / 100)
    (owner : Fin 4) : temperature state owner ≤ 30399 / 100 := by
  obtain ⟨imbalance, phase⟩ := state
  obtain ⟨lower, upper⟩ := abs_le.mp bound
  cases phase <;> fin_cases owner <;>
    norm_num [temperature, ownerEnergy] at * <;>
    linarith only [lower, upper]

private theorem safe_at_law_ceiling {calibration : Set ℚ} {alpha : ℚ} {action : Action}
    {state : State} (phase : state.phase = action.start) (bound : |state.imbalance| ≤ 99 / 100) :
    (experiment calibration 305).safe alpha action state := by
  have ceiling : (30399 : ℚ) / 100 ≤ 305 := by norm_num
  exact ⟨phase, fun owner => ⟨(temperature_le_unanchored_bound state bound owner).trans ceiling,
    (temperature_le_unanchored_bound (action.advance state) bound owner).trans ceiling⟩⟩

theorem collision_prefix_safe :
    collisionExperiment.prefixSafe (policy .nextCurrent) collisionHistory := by
  intro k
  fin_cases k
  · intro trajectory fits
    exact safe_at_law_ceiling fits.1.2.2.2 fits.1.2.2.1
  · intro trajectory fits
    have initialBound := fits.1.2.2.1
    have advanced := (fits.2 (0 : Fin 1)).1.2
    change trajectory.state 1 = (Action.baseline .nextCurrent).advance (trajectory.state 0) at advanced
    apply safe_at_law_ceiling
    · change (trajectory.state 1).phase = .afterBaseline
      rw [advanced]
      rfl
    · change |(trajectory.state 1).imbalance| ≤ 99 / 100
      rw [advanced]
      exact initialBound

theorem collision_half_width :
    |baselineTarget collisionLeft (.ownerTemperature 0) -
      baselineTarget collisionRight (.ownerTemperature 0)| / 2 = 119 / 1850 := by
  norm_num [baselineTarget, collisionLeft, collisionRight, run, temperature, ownerEnergy]

theorem collision_refutes_tolerance (estimate : List ℚ → Target → ℚ) :
    ¬ WithinTolerance (collisionExperiment.compatible (policy .nextCurrent) collisionHistory)
      baselineTarget (estimate collisionHistory) tolerance := by
  apply separated_pair_refutes_tolerance collisionExperiment (policy .nextCurrent) collisionHistory
    baselineTarget estimate tolerance collision_compatible.1 collision_compatible.2
    (i := .ownerTemperature 0)
  rw [collision_half_width]
  norm_num [tolerance]

def safetyExperiment : Experiment ℚ State Action ℚ := experiment {1 / 100} (1518 / 5)

def safetyHistory : List ℚ := [1, 3 / 200]

theorem centered_heater_trajectory :
    run (1 / 2) (1 / 100) ∈ safetyExperiment.compatible (policy .driveCurrent) safetyHistory := by
  apply run_compatible <;> norm_num [BaselineReadout.prediction, heaterDifferential]

theorem heater_safe_in_hindsight {trajectory : Trajectory ℚ State 2}
    (fits : trajectory ∈ safetyExperiment.compatible (policy .driveCurrent) safetyHistory) :
    safetyExperiment.safe trajectory.calibration (policy .driveCurrent [1]) (trajectory.state 1) := by
  obtain ⟨phase, report⟩ := fits.2 (1 : Fin 2)
  have alpha : trajectory.calibration = (1 : ℚ) / 100 := fits.1.1
  change (trajectory.state 1).phase = .afterBaseline ∧ _ at phase
  change |(3 : ℚ) / 200 - heaterDifferential (trajectory.state 1).imbalance
    trajectory.calibration| ≤ 1 / 2500 at report
  rw [alpha] at report
  obtain ⟨lower, upper⟩ := abs_le.mp report
  simp only [heaterDifferential] at lower upper
  refine ⟨phase.1, ?_⟩
  intro owner
  fin_cases owner <;> constructor <;>
    norm_num [policy, Action.advance, temperature, ownerEnergy, phase.1] <;>
    linarith only [lower, upper]

theorem safety_history_retrospectively_safe {trajectory : Trajectory ℚ State 2}
    (fits : trajectory ∈ safetyExperiment.compatible (policy .driveCurrent) safetyHistory)
    (k : Fin safetyHistory.length) :
    safetyExperiment.safe trajectory.calibration (policy .driveCurrent (safetyHistory.take k.val))
      (trajectory.state k.castSucc) := by
  fin_cases k
  · have phase := fits.1.2.2.2
    obtain ⟨lower, upper⟩ := abs_le.mp fits.1.2.2.1
    refine ⟨phase, fun owner => ?_⟩
    fin_cases owner <;> constructor <;>
      norm_num [policy, Action.advance, temperature, ownerEnergy, phase] <;>
      linarith only [lower, upper]
  · exact heater_safe_in_hindsight fits

theorem heater_refused_at_prefix : ¬ safetyExperiment.safeAt (policy .driveCurrent) [1] := by
  intro safe
  have hot : run (99 / 100) (1 / 100) ∈ (experiment {1 / 100} (1518 / 5)).compatible
      (policy .driveCurrent) [1, heaterDifferential (99 / 100) (1 / 100)] := by
    apply run_compatible <;> norm_num [BaselineReadout.prediction]
  have safeHot := (safe (Experiment.compatible_take hot 1)).2 (0 : Fin 4) |>.2
  norm_num [policy, Action.advance, Trajectory.take, run, temperature, ownerEnergy] at safeHot

theorem safety_history_not_prefix_safe :
    ¬ safetyExperiment.prefixSafe (policy .driveCurrent) safetyHistory :=
  fun safe => heater_refused_at_prefix (safe (1 : Fin 2))

end Cycle

end Mhd.NoisyHeatObservability
