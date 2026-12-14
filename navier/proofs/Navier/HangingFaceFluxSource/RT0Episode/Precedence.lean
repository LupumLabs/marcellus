import Navier.HangingFaceFluxSource.RT0Episode.Cycle
import Navier.HangingFaceFluxSource.RT0Repair.Precedence

/-!
# Refusal precedence of the RT₀ episode entry points by constructor order

For each captured entry point, a predicate gives the check of every refusal reason on its own,
without the checks before it, and a theorem states that the entry point refuses with `r` exactly
when the check of `r` fails and the check of every reason declared before `r` in its enum passes
(`Precedence.FirstByRank` with `ctorIdx`):

* `open_refusal_first_by_rank`, `startup_refusal_first_by_rank` and
  `reopen_refusal_first_by_rank` for `episode.open_window`, `episode.start_rt0_episode` and
  `episode.reopen_rt0_episode` (on the input of `reopenInput` with the closed cut's clock and
  ledger), reasons `episode.Rt0StartError`, checks `OpenFails`; the verifier reason `Repair e` is
  the verifier's refusal `e` on the built request, whose own precedence is
  `RT0Repair.verify_refusal_first_by_rank`;
* `step_refusal_first_by_rank` for `episode.step_rt0_episode` under the tick bound of
  `step_spec`, reasons `episode.Rt0StepRefusal`, checks `StepFails`;
* `close_refusal_first_by_rank` for `episode.close_rt0_event`, reasons `episode.Rt0CloseError`,
  checks `CloseFails`;
* `narrow_refusal_first_by_rank` for `episode.narrow_rt0_guard`, reasons
  `episode.Rt0GuardRefusal`, checks `NarrowFails`.

The existing statements are unchanged. The theorems here are derived from `open_refusal_iff`,
`startup_refusal_iff`, `reopen_refusal_iff`, `step_spec`, `close_spec` and `narrow_guard_spec`.
-/

open Aeneas Aeneas.Std Result WP

namespace Navier.HangingFaceFluxSource.RT0Episode

open NavierRt0RepairSource
open Navier.HangingFaceFluxSource.Precedence (FirstByRank)
open RT0Repair (netWord)

/-! ## Opening a window -/

/-- The check of each opening reason on its own, at the input `input` with the ledger `work`. -/
def OpenFails (input : episode.Rt0EpisodeInput) (work : episode.Rt0Work) :
    episode.Rt0StartError → Prop
  | .WorkExhausted => work.remaining.val = 0
  | .InvalidGuard => input.guard.upper.val < input.guard.lower.val
  | .EmptyStock => input.stock.val = 0
  | .GuardInitiallyOpen => input.guard.lower.val ≤ input.east_amount.val / 4
  | .InvalidThreshold => input.threshold.denominator.val = 0
  | .ThresholdOutsideGuard =>
      input.threshold.numerator.val < input.guard.lower.val * input.threshold.denominator.val ∨
        input.guard.upper.val * input.threshold.denominator.val < input.threshold.numerator.val
  | .NonperiodicParents => ¬ PeriodicParents input
  | .NonintegralMidpoint => ¬ IntegralMidpoints input.east
  | .CoarseSourceRange => ¬ CoarseSourceFits input
  | .NonconservativeSources => ¬ FineSourcesConserve input
  | .Repair e => ∃ r, episode.repair_request input = ok (.Ok r) ∧
      leaf.verify_rt0_repair r = ok (.Err e)

private theorem repair_rank (e : leaf.Rt0RepairRefusal) :
    (episode.Rt0StartError.Repair e).ctorIdx = 10 := rfl

/-- Close every goal `¬ OpenFails input work s` of a reason `s` whose index is not below the bound
in `hs`, then the goals that a hypothesis or `omega` decides. -/
local macro "open_ranks" : tactic => `(tactic| (
  intro s hs
  cases s <;> first
    | exact absurd hs (by decide)
    | (rw [repair_rank] at hs; exact absurd hs (by decide))
    | assumption
    | (simp only [OpenFails]; omega)
    | (simp only [OpenFails, not_not]; assumption)))

/-- With positive credit and a built cut, the checks of every reason of index below `6` pass. -/
private theorem cut_passes {input : episode.Rt0EpisodeInput} {tick : U32}
    {work : episode.Rt0Work} {cut : episode.Rt0EpisodeCut} (positive : 0 < work.remaining.val)
    (cutCall : episode.start_cut input tick = ok (.Ok cut)) :
    ∀ s : episode.Rt0StartError, s.ctorIdx < 6 → ¬ OpenFails input work s := by
  obtain ⟨⟨ordered, stock, below⟩, den, bounds⟩ :=
    (start_cut_accepts_iff input tick).1 ⟨cut, cutCall⟩
  unfold ThresholdBounds at bounds
  open_ranks

/-- With positive credit, a built cut and a built request, the checks of every reason of index
below `10` pass. -/
private theorem request_passes {input : episode.Rt0EpisodeInput} {tick : U32}
    {work : episode.Rt0Work} {cut : episode.Rt0EpisodeCut} {r : leaf.Rt0RepairRequest}
    (positive : 0 < work.remaining.val) (cutCall : episode.start_cut input tick = ok (.Ok cut))
    (requestCall : episode.repair_request input = ok (.Ok r)) :
    ∀ s : episode.Rt0StartError, s.ctorIdx < 10 → ¬ OpenFails input work s := by
  have refused (reason : episode.Rt0StartError) (h : RequestRefusal input reason) : False := by
    have call := (repair_request_refusal_iff input reason).2 h
    rw [requestCall] at call
    cases call
  have periodic : PeriodicParents input := by
    by_contra h
    exact refused _ (.nonperiodic h)
  have midpoints : IntegralMidpoints input.east := by
    by_contra h
    exact refused _ (.midpoint periodic h)
  have coarse : CoarseSourceFits input := by
    by_contra h
    exact refused _ (.coarse periodic midpoints h)
  have fine : FineSourcesConserve input := by
    by_contra h
    exact refused _ (.fine periodic midpoints coarse h)
  have early := cut_passes (work := work) positive cutCall
  have h0 := early .WorkExhausted (by decide)
  have h1 := early .InvalidGuard (by decide)
  have h2 := early .EmptyStock (by decide)
  have h3 := early .GuardInitiallyOpen (by decide)
  have h4 := early .InvalidThreshold (by decide)
  have h5 := early .ThresholdOutsideGuard (by decide)
  open_ranks

/-- The checks of every reason of index below `6` pass whenever they pass below some larger
index: the cut is built. -/
private theorem cut_of_passes {input : episode.Rt0EpisodeInput} (tick : U32)
    {work : episode.Rt0Work}
    (passes : ∀ s : episode.Rt0StartError, s.ctorIdx < 6 → ¬ OpenFails input work s) :
    ∃ cut, episode.start_cut input tick = ok (.Ok cut) := by
  have o := passes .InvalidGuard (by decide)
  have p := passes .EmptyStock (by decide)
  have b := passes .GuardInitiallyOpen (by decide)
  have d := passes .InvalidThreshold (by decide)
  have t := passes .ThresholdOutsideGuard (by decide)
  simp only [OpenFails] at o p b d t
  exact (start_cut_accepts_iff input tick).2
    ⟨⟨by omega, by omega, by omega⟩, by omega, by unfold ThresholdBounds; omega⟩

/-- The sequential causes of `OpenCause` are the first failure by constructor order of the
checks of `OpenFails`. -/
theorem openCause_iff_first_by_rank (input : episode.Rt0EpisodeInput) (tick : U32)
    (work : episode.Rt0Work) (reason : episode.Rt0StartError) :
    OpenCause input tick work reason ↔
      FirstByRank episode.Rt0StartError.ctorIdx (OpenFails input work) reason := by
  constructor
  · intro cause
    cases cause with
    | exhausted empty => exact ⟨empty, by open_ranks⟩
    | cut positive call failed =>
      cases failed with
      | invalidGuard reversed => exact ⟨reversed, by open_ranks⟩
      | emptyStock ordered empty => exact ⟨empty, by open_ranks⟩
      | initiallyOpen ordered stock openGuard => exact ⟨openGuard, by open_ranks⟩
      | invalidThreshold ready zero =>
        obtain ⟨ordered, stock, below⟩ := ready
        exact ⟨zero, by open_ranks⟩
      | thresholdOutsideGuard ready den outside =>
        obtain ⟨ordered, stock, below⟩ := ready
        exact ⟨outside, by open_ranks⟩
    | geometry positive cutCall call failed =>
      have early := cut_passes (work := work) positive cutCall
      have h0 := early .WorkExhausted (by decide)
      have h1 := early .InvalidGuard (by decide)
      have h2 := early .EmptyStock (by decide)
      have h3 := early .GuardInitiallyOpen (by decide)
      have h4 := early .InvalidThreshold (by decide)
      have h5 := early .ThresholdOutsideGuard (by decide)
      cases failed with
      | nonperiodic h => exact ⟨h, by open_ranks⟩
      | midpoint periodic h => exact ⟨h, by open_ranks⟩
      | coarse periodic midpoints h => exact ⟨h, by open_ranks⟩
      | fine periodic midpoints coarse h => exact ⟨h, by open_ranks⟩
    | repair positive cutCall requestCall _ call _ =>
      refine ⟨⟨_, requestCall, call⟩, fun s hs => ?_⟩
      rw [repair_rank] at hs
      by_cases low : s.ctorIdx < 10
      · exact request_passes positive cutCall requestCall s low
      · cases s <;> first
          | exact absurd low (by decide)
          | (rw [repair_rank] at hs; omega)
  · rintro ⟨fails, passes⟩
    have positive (h : 0 < reason.ctorIdx) : 0 < work.remaining.val := by
      have h := passes .WorkExhausted h
      simp only [OpenFails] at h
      omega
    have built (h : 6 ≤ reason.ctorIdx) : ∃ cut, episode.start_cut input tick = ok (.Ok cut) :=
      cut_of_passes tick fun s hs => passes s (lt_of_lt_of_le hs h)
    cases reason with
    | WorkExhausted => exact .exhausted fails
    | InvalidGuard =>
      have failed : CutRefusal input .InvalidGuard := .invalidGuard fails
      exact .cut (positive (by decide)) ((start_cut_refusal_iff input tick _).2 failed) failed
    | EmptyStock =>
      have o := passes .InvalidGuard (by decide)
      simp only [OpenFails] at o
      have failed : CutRefusal input .EmptyStock := .emptyStock (by omega) fails
      exact .cut (positive (by decide)) ((start_cut_refusal_iff input tick _).2 failed) failed
    | GuardInitiallyOpen =>
      have o := passes .InvalidGuard (by decide)
      have p := passes .EmptyStock (by decide)
      simp only [OpenFails] at o p
      have failed : CutRefusal input .GuardInitiallyOpen :=
        .initiallyOpen (by omega) (by omega) fails
      exact .cut (positive (by decide)) ((start_cut_refusal_iff input tick _).2 failed) failed
    | InvalidThreshold =>
      have o := passes .InvalidGuard (by decide)
      have p := passes .EmptyStock (by decide)
      have b := passes .GuardInitiallyOpen (by decide)
      simp only [OpenFails] at o p b
      have failed : CutRefusal input .InvalidThreshold :=
        .invalidThreshold ⟨by omega, by omega, by omega⟩ fails
      exact .cut (positive (by decide)) ((start_cut_refusal_iff input tick _).2 failed) failed
    | ThresholdOutsideGuard =>
      have o := passes .InvalidGuard (by decide)
      have p := passes .EmptyStock (by decide)
      have b := passes .GuardInitiallyOpen (by decide)
      have d := passes .InvalidThreshold (by decide)
      simp only [OpenFails] at o p b d
      have failed : CutRefusal input .ThresholdOutsideGuard :=
        .thresholdOutsideGuard ⟨by omega, by omega, by omega⟩ (by omega) fails
      exact .cut (positive (by decide)) ((start_cut_refusal_iff input tick _).2 failed) failed
    | NonperiodicParents =>
      obtain ⟨cut, cutCall⟩ := built (by decide)
      have failed : RequestRefusal input .NonperiodicParents := .nonperiodic fails
      exact .geometry (positive (by decide)) cutCall
        ((repair_request_refusal_iff input _).2 failed) failed
    | NonintegralMidpoint =>
      obtain ⟨cut, cutCall⟩ := built (by decide)
      have g := passes .NonperiodicParents (by decide)
      simp only [OpenFails, not_not] at g
      have failed : RequestRefusal input .NonintegralMidpoint := .midpoint g fails
      exact .geometry (positive (by decide)) cutCall
        ((repair_request_refusal_iff input _).2 failed) failed
    | CoarseSourceRange =>
      obtain ⟨cut, cutCall⟩ := built (by decide)
      have g := passes .NonperiodicParents (by decide)
      have m := passes .NonintegralMidpoint (by decide)
      simp only [OpenFails, not_not] at g m
      have failed : RequestRefusal input .CoarseSourceRange := .coarse g m fails
      exact .geometry (positive (by decide)) cutCall
        ((repair_request_refusal_iff input _).2 failed) failed
    | NonconservativeSources =>
      obtain ⟨cut, cutCall⟩ := built (by decide)
      have g := passes .NonperiodicParents (by decide)
      have m := passes .NonintegralMidpoint (by decide)
      have c := passes .CoarseSourceRange (by decide)
      simp only [OpenFails, not_not] at g m c
      have failed : RequestRefusal input .NonconservativeSources := .fine g m c fails
      exact .geometry (positive (by decide)) cutCall
        ((repair_request_refusal_iff input _).2 failed) failed
    | Repair e =>
      obtain ⟨cut, cutCall⟩ := built (by rw [repair_rank]; decide)
      obtain ⟨r, requestCall, call⟩ := fails
      obtain ⟨out, outCall, outSpec⟩ := spec_imp_exists (repair_request_spec input)
      rw [requestCall] at outCall
      cases outCall
      exact .repair (positive (by rw [repair_rank]; decide)) cutCall requestCall outSpec call
        ((RT0Repair.verify_refusal_iff r e).1 call)

/-- The shared remesh refuses with `reason` exactly when the check of `reason` fails and the check
of every reason declared before it in `episode.Rt0StartError` passes. -/
theorem open_refusal_first_by_rank (input : episode.Rt0EpisodeInput) (tick : U32)
    (work : episode.Rt0Work) (reason : episode.Rt0StartError) :
    (∃ refusal, episode.open_window input tick work = ok (.Err refusal) ∧
        refusal.reason = reason) ↔
      FirstByRank episode.Rt0StartError.ctorIdx (OpenFails input work) reason :=
  (open_refusal_iff input tick work reason).trans
    (openCause_iff_first_by_rank input tick work reason)

/-- The startup instance of `open_refusal_first_by_rank`. -/
theorem startup_refusal_first_by_rank (input : episode.Rt0EpisodeInput)
    (reason : episode.Rt0StartError) :
    (∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧ refusal.reason = reason) ↔
      FirstByRank episode.Rt0StartError.ctorIdx (OpenFails input (startWork input)) reason :=
  (startup_refusal_iff input reason).trans
    (openCause_iff_first_by_rank input 0#u32 (startWork input) reason)

/-- The reopen instance of `open_refusal_first_by_rank`: on the input that `reopenInput` builds
from the closed cut and the window, at the closed cut's clock and ledger, reopen refuses with
`reason` exactly when the check of `reason` fails and the check of every reason declared before it
passes. -/
theorem reopen_refusal_first_by_rank (closed : episode.Rt0Closed) (window : episode.Rt0Window)
    (reason : episode.Rt0StartError) :
    (∃ refusal, episode.reopen_rt0_episode closed window = ok (.Err refusal) ∧
        refusal.reason = reason) ↔
      FirstByRank episode.Rt0StartError.ctorIdx
        (OpenFails (reopenInput closed window) closed.work) reason :=
  (reopen_refusal_iff closed window reason).trans
    (openCause_iff_first_by_rank (reopenInput closed window) closed.tick closed.work reason)

/-! ## A step -/

/-- The check of each step reason on its own. The deposit check reads the transported lower-left
amount of `AdvancesAmounts`. -/
def StepFails (live : episode.Rt0Episode) : episode.Rt0StepRefusal → Prop
  | .WorkExhausted => live.state.work.remaining.val = 0
  | .AmountRange =>
      TransportOutOfRange live.state.repair.request.candidate live.state.cut.amounts
  | .DepositRange =>
      let endpoint : ℤ := live.state.cut.amounts.lower_left.val -
        2 * netWord live.state.repair.request.candidate.lower_left
      ¬ endpoint * live.state.threshold.denominator.val < live.state.threshold.numerator.val ∧
        (U32.max : ℤ) < endpoint + live.state.cut.stock.val

private theorem u32_max : (U32.max : ℤ) = 4294967295 := by
  rw [U32.max_eq]
  rfl

private theorem advances_in_range {flux : leaf.Rt0Patch} {before after : episode.Rt0Amounts}
    (h : AdvancesAmounts flux before after) : ¬ TransportOutOfRange flux before := by
  obtain ⟨c, ll, lr, ur, ul⟩ := h
  have := U32.le_max after.coarse
  have := U32.le_max after.lower_left
  have := U32.le_max after.lower_right
  have := U32.le_max after.upper_right
  have := U32.le_max after.upper_left
  have := u32_max
  unfold TransportOutOfRange OutsideAmountWord
  omega

/-- A refusal of the step is first by constructor order of the checks of `StepFails`. -/
private theorem step_refused_first {live : episode.Rt0Episode} {restart : episode.Rt0Episode}
    {r : episode.Rt0StepRefusal} (sound : StepSound live (.Refused restart r)) :
    FirstByRank episode.Rt0StepRefusal.ctorIdx (StepFails live) r := by
  cases sound with
  | exhausted empty =>
    refine ⟨by simp only [StepFails, empty]; rfl, fun s hs => absurd hs (by cases s <;> decide)⟩
  | amountRange paid outside =>
    refine ⟨outside, fun s hs => ?_⟩
    cases s with
    | WorkExhausted => simp only [StepFails]; omega
    | AmountRange => exact absurd hs (by decide)
    | DepositRange => exact absurd hs (by decide)
  | depositRange paid transported above overflow =>
    have endpoint := transported.2.1
    unfold BelowThreshold at above
    refine ⟨?_, fun s hs => ?_⟩
    · simp only [StepFails, ← endpoint]
      constructor
      · exact_mod_cast above
      · exact_mod_cast overflow
    · cases s with
      | WorkExhausted => simp only [StepFails]; omega
      | AmountRange => exact advances_in_range transported
      | DepositRange => exact absurd hs (by decide)

/-- Under the tick bound of `step_spec`, the step refuses with `r` exactly when the check of `r`
fails and the check of every reason declared before it in `episode.Rt0StepRefusal` passes. -/
theorem step_refusal_first_by_rank (live : episode.Rt0Episode)
    (tickBound : live.state.cut.tick.val ≤ 65535) (r : episode.Rt0StepRefusal) :
    (∃ restart, episode.step_rt0_episode live = ok (.Refused restart r)) ↔
      FirstByRank episode.Rt0StepRefusal.ctorIdx (StepFails live) r := by
  obtain ⟨result, call, sound⟩ := spec_imp_exists (step_spec live tickBound)
  rw [call]
  constructor
  · rintro ⟨restart, returned⟩
    cases returned
    exact step_refused_first sound
  · intro first
    have inj (a b : episode.Rt0StepRefusal) (h : a.ctorIdx = b.ctorIdx) (_ : StepFails live a)
        (_ : StepFails live b) : a = b := by
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
    cases sound with
    | exhausted empty =>
      rw [Precedence.FirstByRank.unique first (step_refused_first (.exhausted empty)) inj]
      exact ⟨_, rfl⟩
    | amountRange paid outside =>
      rw [Precedence.FirstByRank.unique first (step_refused_first (.amountRange paid outside)) inj]
      exact ⟨_, rfl⟩
    | depositRange paid transported above overflow =>
      rw [Precedence.FirstByRank.unique first
        (step_refused_first (.depositRange paid transported above overflow)) inj]
      exact ⟨_, rfl⟩
    | advanced paid transported below =>
      exfalso
      have endpoint := transported.2.1
      unfold BelowThreshold at below
      obtain ⟨fails, _⟩ := first
      cases r with
      | WorkExhausted => simp only [StepFails] at fails; omega
      | AmountRange => exact advances_in_range transported fails
      | DepositRange =>
        simp only [StepFails, ← endpoint] at fails
        exact fails.1 (by exact_mod_cast below)
    | fired paid transported above reset =>
      exfalso
      have endpoint := transported.2.1
      obtain ⟨fails, _⟩ := first
      have := U32.le_max ‹U32›
      have := u32_max
      cases r with
      | WorkExhausted => simp only [StepFails] at fails; omega
      | AmountRange => exact advances_in_range transported fails
      | DepositRange =>
        simp only [StepFails, ← endpoint] at fails
        omega

/-! ## Closing an event -/

/-- The check of each close reason on its own. -/
def CloseFails (event : episode.Rt0Event) : episode.Rt0CloseError → Prop
  | .WorkExhausted => event.state.work.remaining.val = 0
  | .AmountRange => U32.max < childTotal event.state.cut.amounts

/-- A refusal of the close is first by constructor order of the checks of `CloseFails`. -/
private theorem close_refused_first {event : episode.Rt0Event}
    {refusal : episode.Rt0CloseRefusal} (sound : CloseSound event (.Err refusal)) :
    FirstByRank episode.Rt0CloseError.ctorIdx (CloseFails event) refusal.reason := by
  cases sound with
  | exhausted empty =>
    dsimp only
    refine ⟨by simp only [CloseFails, empty]; rfl, fun s hs => absurd hs (by cases s <;> decide)⟩
  | amountRange paid overflow =>
    dsimp only
    refine ⟨overflow, fun s hs => ?_⟩
    cases s with
    | WorkExhausted => simp only [CloseFails]; omega
    | AmountRange => exact absurd hs (by decide)

/-- The close refuses with `r` exactly when the check of `r` fails and the check of every reason
declared before it in `episode.Rt0CloseError` passes. -/
theorem close_refusal_first_by_rank (event : episode.Rt0Event) (r : episode.Rt0CloseError) :
    (∃ refusal, episode.close_rt0_event event = ok (.Err refusal) ∧ refusal.reason = r) ↔
      FirstByRank episode.Rt0CloseError.ctorIdx (CloseFails event) r := by
  obtain ⟨result, call, sound⟩ := spec_imp_exists (close_spec event)
  rw [call]
  constructor
  · rintro ⟨refusal, returned, rfl⟩
    cases returned
    exact close_refused_first sound
  · intro first
    have inj (a b : episode.Rt0CloseError) (h : a.ctorIdx = b.ctorIdx) (_ : CloseFails event a)
        (_ : CloseFails event b) : a = b := by
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
    cases result with
    | Err refusal =>
      exact ⟨refusal, rfl, Precedence.FirstByRank.unique (close_refused_first sound) first inj⟩
    | Ok closed =>
      exfalso
      obtain ⟨fails, _⟩ := first
      cases sound with
      | closed paid sum =>
        have := U32.le_max ‹U32›
        have := u32_max
        cases r with
        | WorkExhausted => simp only [CloseFails] at fails; omega
        | AmountRange => simp only [CloseFails] at fails; omega

/-! ## Narrowing a guard -/

/-- The check of each narrowing reason on its own. -/
def NarrowFails (live : episode.Rt0Episode) (e : episode.Rt0GuardEvidence) :
    episode.Rt0GuardRefusal → Prop
  | .ReversedBand => e.band.upper.val < e.band.lower.val
  | .OutsideCurrentBand =>
      e.band.lower.val < live.state.guard.lower.val ∨ live.state.guard.upper.val < e.band.upper.val
  | .UnchangedBand => e.band.lower = live.state.guard.lower ∧ e.band.upper = live.state.guard.upper
  | .InvalidEvidence => e.threshold.denominator.val = 0
  | .ThresholdMismatch => ¬ ThresholdMatches live.state.threshold e.threshold
  | .ThresholdOutsideBand => ¬ ThresholdBounds live.state.threshold e.band

private theorem unchanged_passes {live : episode.Rt0Episode} {e : episode.Rt0GuardEvidence}
    (p : ProperSubband e.band live.state.guard) : ¬ NarrowFails live e .UnchangedBand := by
  rintro ⟨lo, hi⟩
  have strict := p.strict
  rw [lo, hi] at strict
  omega

/-- A refusal of the narrowing is first by constructor order of the checks of `NarrowFails`. -/
private theorem narrow_refused_first {live : episode.Rt0Episode} {e : episode.Rt0GuardEvidence}
    {r : episode.Rt0GuardRefusal} {next : episode.Rt0Episode}
    (sound : NarrowSound live e (.Err r, next)) :
    FirstByRank episode.Rt0GuardRefusal.ctorIdx (NarrowFails live e) r := by
  cases sound with
  | reversed backwards => exact ⟨backwards, fun s hs => absurd hs (by cases s <;> decide)⟩
  | outside ordered outside =>
    refine ⟨outside, fun s hs => ?_⟩
    cases s with
    | ReversedBand => simp only [NarrowFails]; omega
    | _ => exact absurd hs (by decide)
  | unchanged ordered lo hi =>
    refine ⟨⟨lo, hi⟩, fun s hs => ?_⟩
    cases s with
    | ReversedBand => simp only [NarrowFails]; omega
    | OutsideCurrentBand => simp only [NarrowFails, lo, hi]; omega
    | _ => exact absurd hs (by decide)
  | invalid proper zero =>
    refine ⟨zero, fun s hs => ?_⟩
    have ⟨ordered, lower, upper, _⟩ := proper
    cases s with
    | ReversedBand => simp only [NarrowFails]; omega
    | OutsideCurrentBand => simp only [NarrowFails]; omega
    | UnchangedBand => exact unchanged_passes proper
    | _ => exact absurd hs (by decide)
  | mismatch proper valid different =>
    refine ⟨different, fun s hs => ?_⟩
    have ⟨ordered, lower, upper, _⟩ := proper
    cases s with
    | ReversedBand => simp only [NarrowFails]; omega
    | OutsideCurrentBand => simp only [NarrowFails]; omega
    | UnchangedBand => exact unchanged_passes proper
    | InvalidEvidence => simp only [NarrowFails]; omega
    | _ => exact absurd hs (by decide)
  | excludes proper valid same excluded =>
    refine ⟨excluded, fun s hs => ?_⟩
    have ⟨ordered, lower, upper, _⟩ := proper
    cases s with
    | ReversedBand => simp only [NarrowFails]; omega
    | OutsideCurrentBand => simp only [NarrowFails]; omega
    | UnchangedBand => exact unchanged_passes proper
    | InvalidEvidence => simp only [NarrowFails]; omega
    | ThresholdMismatch => simp only [NarrowFails, not_not]; exact same
    | ThresholdOutsideBand => exact absurd hs (by decide)

/-- The narrowing refuses with `r` exactly when the check of `r` fails and the check of every
reason declared before it in `episode.Rt0GuardRefusal` passes. -/
theorem narrow_refusal_first_by_rank (live : episode.Rt0Episode) (e : episode.Rt0GuardEvidence)
    (r : episode.Rt0GuardRefusal) :
    (∃ next, episode.narrow_rt0_guard live e = ok (.Err r, next)) ↔
      FirstByRank episode.Rt0GuardRefusal.ctorIdx (NarrowFails live e) r := by
  obtain ⟨result, call, sound⟩ := spec_imp_exists (narrow_guard_spec live e)
  rw [call]
  constructor
  · rintro ⟨next, returned⟩
    cases returned
    exact narrow_refused_first sound
  · intro first
    have inj (a b : episode.Rt0GuardRefusal) (h : a.ctorIdx = b.ctorIdx)
        (_ : NarrowFails live e a) (_ : NarrowFails live e b) : a = b := by
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
    obtain ⟨outcome, next⟩ := result
    cases outcome with
    | Err actual =>
      rw [Precedence.FirstByRank.unique first (narrow_refused_first sound) inj]
      exact ⟨next, rfl⟩
    | Ok _ =>
      exfalso
      obtain ⟨fails, _⟩ := first
      cases sound with
      | accepted proper valid same enclosed =>
        have ⟨ordered, lower, upper, _⟩ := proper
        cases r with
        | ReversedBand => simp only [NarrowFails] at fails; omega
        | OutsideCurrentBand => simp only [NarrowFails] at fails; omega
        | UnchangedBand => exact unchanged_passes proper fails
        | InvalidEvidence => simp only [NarrowFails] at fails; omega
        | ThresholdMismatch => exact fails same
        | ThresholdOutsideBand => exact fails enclosed

end Navier.HangingFaceFluxSource.RT0Episode
