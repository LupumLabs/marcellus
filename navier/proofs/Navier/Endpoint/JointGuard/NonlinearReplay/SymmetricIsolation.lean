import Navier.Endpoint.JointGuard.NonlinearReplay.AcceptedReplay
import Navier.Endpoint.JointGuard.NonlinearReplay.SignedIsolation
import Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricPhysical
import Mathlib.Algebra.Order.Floor.Semiring

/-! Bind both signed observations to an accepted query and one physical clock. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricIsolation

open Set DirectionalBenchmark
open scoped NNReal

noncomputable section

def parameter : ReplayParameter := ⟨1 / 20, by norm_num⟩

abbrev ReferenceReplay (blocks : ℕ+) :=
  AcceptedReplay blocks parameter (registeredReplayInitial blocks 0 0)

/-- The tick uses the accepted chart. The full-duration partial query preserves
the incoming chart at a switch, with the same clock as the outgoing tick. -/
inductive Query (blocks : ℕ+) : ℝ → Type
  | tick {k shifted states} (prior : ReferenceReplay blocks k shifted states) :
      Query blocks (tickTime blocks k)
  | window {k shifted states} (prior : ReferenceReplay blocks k shifted states)
      (step : AcceptedStep blocks parameter k shifted states)
      (elapsed : Icc (0 : ℝ) (replayWindow blocks)) :
      Query blocks (tickTime blocks k + (elapsed : ℝ))

private structure Sample (blocks : ℕ+) (time : ℝ) where
  shifted : Bool
  states : ReplayStates blocks shifted
  run : ForcingRun (scheduledVolumeMesh blocks shifted)
  time_eq : run.elapsed = time
  accepted : run.RespectsTube
  paired : states.nonlinear - states.affine = run.error

private def Query.sample {blocks : ℕ+} {time : ℝ} : Query blocks time → Sample blocks time
  | .tick prior =>
    ⟨_, _, prior.toScheduled.toForcingRun, prior.toScheduled.elapsed_eq,
      prior.toScheduled.respectsTube, prior.error_eq⟩
  | .window prior step elapsed =>
    ⟨_, step.partialStates elapsed, prior.partialRun step elapsed,
      prior.toScheduled.partialRun_elapsed_eq step.toScheduled elapsed,
      prior.toScheduled.partialRun_respectsTube step.toScheduled elapsed, prior.partial_error_eq step elapsed⟩

variable {blocks : ℕ+} {time : ℝ}

def Query.leading (query : Query blocks time) : ℝ :=
  let sample := query.sample
  registeredLeadingGuard (cellCount blocks - 1) sample.shifted sample.states.nonlinear

def Query.gap (query : Query blocks time) : ℝ :=
  let sample := query.sample
  registeredGuardDifference (cellCount blocks - 1) sample.shifted sample.states.nonlinear

def Query.affineLeading (query : Query blocks time) : ℝ :=
  let sample := query.sample
  registeredLeadingGuard (cellCount blocks - 1) sample.shifted sample.states.affine

def Query.affineGap (query : Query blocks time) : ℝ :=
  let sample := query.sample
  registeredGuardDifference (cellCount blocks - 1) sample.shifted sample.states.affine

def leadingAllowance (affine : ℝ≥0) : ℝ≥0 :=
  ⟨affine + (16 / 3) * differenceForcingBudget (5 / 8), by
    rw [bracket_forcing_budget]
    unfold fluxRounding
    positivity⟩

/-- The two affine checks use this query's comparator state and time. Nonlinear
forcing and the physical comparison are derived from the registered histories. -/
theorem Query.signed_bounds (query : Query blocks time) (h : SymmetricPhysical.History)
    (within : time ∈ Icc (3 / 8) (5 / 8)) (affine : ℝ≥0)
    (affineLeading : query.affineLeading - physicalGuardOne 0 0 time ≤ affine)
    (affineGap : |query.affineGap - 1 / 100| ≤ affineAllowance blocks) :
    query.leading - SymmetricPhysical.leading h time ≤ leadingAllowance affine ∧
      bracketLowerGap blocks ≤ query.gap ∧
      query.gap - (SymmetricPhysical.leading h time - SymmetricPhysical.companion h time) ≤
        bracketUpperError blocks := by
  let sample := query.sample
  have horizon : time ∈ Icc 0 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 3 / 8).trans within.1, within.2.trans (by norm_num)⟩
  have before : sample.run.elapsed ≤ 5 / 8 := sample.time_eq.trans_le within.2
  have gapForcing : |query.gap - query.affineGap| ≤ differenceForcingBudget (5 / 8) :=
    registered_bracket_gap_error_le sample.run sample.accepted before _ _ sample.paired
  have rawLeading : |query.leading - query.affineLeading| ≤
      (16 / 3) * differenceForcingBudget sample.run.elapsed :=
    registered_leading_error_le sample.run sample.accepted _ _ sample.paired
  have leadingForcing := rawLeading.trans (mul_le_mul_of_nonneg_left
    (differenceForcingBudget_monotoneOn (sample.time_eq.symm ▸ horizon.1)
      (by norm_num : (5 / 8 : ℝ) ∈ Ici 0) before) (by norm_num : (0 : ℝ) ≤ 16 / 3))
  have physicalLeading := (SymmetricPhysical.leading_bounds h horizon).1
  have exactGap := SymmetricPhysical.exact_gap h horizon
  rw [exactGap]
  have ⟨numericalLower, overstatement, _⟩ :=
    bracket_observation_bounds blocks (1 / 100) query.affineGap (1 / 100) query.gap
      (by norm_num) affineGap gapForcing (by norm_num [physicalBridgeBudget])
  refine ⟨?_, numericalLower, overstatement⟩
  change query.leading - SymmetricPhysical.leading h time ≤ (affine : ℝ) + (16 / 3) * differenceForcingBudget (5 / 8)
  linarith only [(abs_le.mp leadingForcing).2, physicalLeading, affineLeading]

structure Row (blocks : ℕ+) (affine : ℝ≥0) where
  time : ℝ
  within : time ∈ Icc (3 / 8) (5 / 8)
  query : Query blocks time
  affineLeading : query.affineLeading - physicalGuardOne 0 0 time ≤ affine
  affineGap : |query.affineGap - 1 / 100| ≤ affineAllowance blocks

def bracket : ClosedCover 1 (3 / 8) (5 / 8) :=
  ⟨fun _ => 3 / 8, fun _ => 5 / 8, fun _ mem => ⟨0, mem⟩⟩

def family (reference : SymmetricPhysical.History) :
    ReferenceFamily SymmetricPhysical.History reference := ⟨univ, mem_univ _⟩

theorem isolates {reference : SymmetricPhysical.History} (affine : ℝ≥0)
    (targets : MeetsBracketTargets blocks)
    (covering : ∀ t ∈ Icc (3 / 8) (5 / 8), ∃ row : Row blocks affine, row.time = t) :
    ConditionalIsolation (family reference) SymmetricPhysical.guard 0 bracket
      (fun _ _ => bracketReserve blocks) := by
  refine isolation_of_bracket_rows blocks targets (fun _ => Row blocks affine) (fun _ row => row.query.leading)
    (fun _ row _ => row.query.gap) (fun _ => leadingAllowance affine) ?_ ?_
  · intro _ h _ t within
    obtain ⟨row, same⟩ := covering t within
    have bounds := row.query.signed_bounds h row.within affine row.affineLeading row.affineGap
    refine ⟨row, ?_, fun i different => ?_⟩
    · change row.query.leading - SymmetricPhysical.leading h t ≤ leadingAllowance affine
      rw [← same]
      exact bounds.1
    · simp only [SymmetricPhysical.guard, if_neg different]
      change row.query.gap - (SymmetricPhysical.leading h t - SymmetricPhysical.companion h t) ≤
        bracketUpperError blocks
      rw [← same]
      exact bounds.2.2
  · intro _ row _ _
    exact (row.query.signed_bounds reference row.within affine row.affineLeading row.affineGap).2.1

theorem first_contact {reference : SymmetricPhysical.History} (affine : ℝ≥0)
    (targets : MeetsBracketTargets blocks)
    (covering : ∀ t ∈ Icc (3 / 8) (5 / 8), ∃ row : Row blocks affine, row.time = t) :
    ∀ h ∈ (family reference).members, ∃ t ∈ Icc (3 / 8) (5 / 8),
      FirstContact (SymmetricPhysical.guard h) 0 t ∧
        FirstReach.IsFirstReach (fun s => SymmetricPhysical.guard h s 0) 0 t ∧
        SymmetricPhysical.guard h t 0 = 0 ∧ contactLabels (SymmetricPhysical.guard h) t = {0} := by
  refine firstContactAtCommonCut (isolates affine targets covering) (by norm_num) (by norm_num)
    (fun h _ => SymmetricPhysical.before_bracket h (by norm_num) 0) ?_ ?_
    (⟨trivial, fun h _ => SymmetricPhysical.after_bracket h⟩ : FirstReach.CommonCut (fun _ => True)
      (fun h t => SymmetricPhysical.guard h t 0) (family reference).members (5 / 8))
  · intro h _
    change ContinuousOn (SymmetricPhysical.leading h) (Icc 0 (5 / 8))
    exact (SymmetricPhysical.leading_continuous h).mono (Icc_subset_Icc_right (by norm_num))
  · intro h _ t within i
    exact SymmetricPhysical.before_bracket h ⟨within.1, within.2.le⟩ i

/-- The upper endpoint uses the last window at its full duration. -/
theorem window_at_88 {t : ℝ} (within : t ∈ Icc (3 / 8) (5 / 8)) :
    ∃ k : Fin 88, 33 ≤ k.val ∧ k.val < 55 ∧
      t ∈ Icc ((k.val : ℝ) / 88) (((k.val : ℝ) + 1) / 88) := by
  have nonneg : 0 ≤ 88 * t := by linarith only [within.1]
  let i := ⌊88 * t⌋₊
  let k := min i 54
  have lower : 33 ≤ i := (Nat.le_floor_iff nonneg).mpr (by norm_num; linarith only [within.1])
  have kmax : k ≤ 54 := min_le_right _ _
  refine ⟨⟨k, kmax.trans_lt (by decide)⟩, le_min lower (by decide), Nat.lt_succ_of_le kmax, ?_, ?_⟩
  · have step : (k : ℝ) ≤ i := Nat.cast_le.mpr (min_le_left _ _)
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [step.trans (Nat.floor_le nonneg)])
  · apply (le_div_iff₀ (by norm_num)).mpr
    by_cases before : i ≤ 54
    · have raw := Nat.lt_floor_add_one (88 * t)
      change 88 * t < (i : ℝ) + 1 at raw
      dsimp only [k]
      rw [min_eq_left before]
      linarith only [raw]
    · dsimp only [k]
      rw [min_eq_right (by omega : 54 ≤ i)]
      norm_num
      linarith only [within.2]

end

end Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricIsolation
