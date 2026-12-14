import Navier.HangingFaceFluxSource.RT0Episode.Liveness

/-! Exact source replay of the paired episode and its two-window cycle from
`tests/cartesian/rt0_episode.rs`. Each equality specifies the whole returned object,
including its certified request, stored cut, guard, window threshold, and remaining work. -/

open Aeneas Aeneas.Std Result
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode.Replay

open Navier.HangingFaceFlux (planarDivergence)
open Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Schedule (fineSquare)

set_option autoImplicit false

def parentFaces : leaf.Rt0Faces := ⟨16384#i32, 16384#i32, 0#i32, 0#i32⟩

def target : leaf.Rt0Patch :=
  ⟨parentFaces, parentFaces, parentFaces, parentFaces, parentFaces⟩

def candidate : leaf.Rt0Patch :=
  { target with
    lower_left := { parentFaces with east := 0#i32 }
    lower_right := { parentFaces with west := 0#i32 } }

def sources : episode.Rt0FineSources := ⟨(-32768)#i32, 32768#i32, 0#i32, 0#i32⟩

def firingGuard : episode.Rt0Guard := ⟨327679#u32, 327680#u32⟩

def wideGuard : episode.Rt0Guard := { firingGuard with upper := 327681#u32 }

def startupThreshold : episode.Rt0Threshold := ⟨655360#u32, 2#u32⟩

def input (guard : episode.Rt0Guard) : episode.Rt0EpisodeInput where
  west := parentFaces
  east := parentFaces
  west_amount := 262144#u32
  east_amount := 1048576#u32
  stock := 65536#u32
  candidate := candidate
  fine_sources := sources
  budget := .Absolute 536870912#u128
  guard := guard
  threshold := startupThreshold
  work_limit := 5#u16

private def expectedRepair (s : episode.Rt0FineSources) (p : leaf.Rt0Patch) (mismatch : U128) :
    leaf.CertifiedRt0Repair where
  request := {
    data := {
      coarse_source := 0#i32
      lower_left_source := s.lower_left
      lower_right_source := s.lower_right
      upper_right_source := s.upper_right
      upper_left_source := s.upper_left
      coarse_west := 16384#i32
      coarse_south := 0#i32
      coarse_north := 0#i32
      lower_right_east := 16384#i32
      upper_right_east := 16384#i32
      lower_left_south := 0#i32
      lower_right_south := 0#i32
      upper_left_north := 0#i32
      upper_right_north := 0#i32 }
    target := target
    candidate := p
    budget := .Absolute 536870912#u128 }
  squared_mismatch_numerator := mismatch

def repair : leaf.CertifiedRt0Repair := expectedRepair sources candidate 536870912#u128

private def amounts (ll lr : U32) : episode.Rt0Amounts :=
  ⟨262144#u32, ll, lr, 262144#u32, 262144#u32⟩

def initialCut : episode.Rt0EpisodeCut :=
  ⟨amounts 262144#u32 262144#u32, 0#u32, 65536#u32⟩

def prefixCut : episode.Rt0EpisodeCut :=
  ⟨amounts 294912#u32 229376#u32, 1#u32, 65536#u32⟩

def trialAmounts : episode.Rt0Amounts := amounts 327680#u32 196608#u32

def eventCut : episode.Rt0EpisodeCut :=
  ⟨amounts 393216#u32 196608#u32, 2#u32, 0#u32⟩

def atCut (cert : leaf.CertifiedRt0Repair) (guard : episode.Rt0Guard)
    (cut : episode.Rt0EpisodeCut) (remaining : U16)
    (threshold : episode.Rt0Threshold := startupThreshold) : episode.Rt0Episode :=
  ⟨⟨cert, cut, guard, threshold, ⟨5#u16, remaining⟩⟩⟩

def firingEvent : episode.Rt0Event :=
  ⟨(atCut repair firingGuard eventCut 2#u16).state, 327680#u32⟩

private theorem prolong_parent :
    episode.prolong_flux parentFaces parentFaces = ok (some target) := by
  simp only [episode.prolong_flux, episode.midpoint, HDiv.hDiv, IScalar.div,
    IScalar.min_IScalarTy_I64_eq, I64.min_eq]
  rfl

/-- Both guards admit the same nonzero repair at the exact absolute budget. -/
theorem paired_starts :
    episode.start_rt0_episode (input firingGuard) =
      ok (.Ok (atCut repair firingGuard initialCut 4#u16)) ∧
    episode.start_rt0_episode (input wideGuard) =
      ok (.Ok (atCut repair wideGuard initialCut 4#u16)) := by
  constructor <;>
    simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, input,
      prolong_parent] <;>
    rfl

/-- The first transport commits identical amounts at tick one on both branches. -/
theorem paired_prefix :
    episode.step_rt0_episode (atCut repair firingGuard initialCut 4#u16) =
      ok (.Advanced (atCut repair firingGuard prefixCut 3#u16)) ∧
    episode.step_rt0_episode (atCut repair wideGuard initialCut 4#u16) =
      ok (.Advanced (atCut repair wideGuard prefixCut 3#u16)) := by
  constructor <;> rfl

/-- The fired event of the wide band: the same cut and work as `firingEvent`. -/
def wideEvent : episode.Rt0Event :=
  ⟨(atCut repair wideGuard eventCut 2#u16).state, 327680#u32⟩

/-- The same second transport fires under both bands at the same tick with the same amounts.
The step compares the endpoint `327680` with the threshold `655360/2` exactly, and both bands
enclose that threshold. -/
theorem paired_outcomes :
    episode.step_rt0_episode (atCut repair firingGuard prefixCut 3#u16) =
      ok (.Fired firingEvent) ∧
    episode.step_rt0_episode (atCut repair wideGuard prefixCut 3#u16) = ok (.Fired wideEvent) := by
  constructor <;> rfl

/-- Before the event transfer, the two guards observe the same transported state.
Substituting the prolongated target for the certified candidate changes that transport. -/
theorem transport_depends_on_repair :
    episode.transport prefixCut.amounts repair.request.candidate =
      ok (some trialAmounts) ∧
    episode.transport prefixCut.amounts repair.request.target = ok (some prefixCut.amounts) := by
  constructor <;> rfl

/-- The original two cells plus the stock sum to the inventory of every installed cut
in the paired replay, including the fired state after the entire stock is transferred. -/
theorem exact_inventory :
    (input firingGuard).west_amount.val + (input firingGuard).east_amount.val +
      (input firingGuard).stock.val = 1376256 ∧
    inventory initialCut = 1376256 ∧ inventory prefixCut = 1376256 ∧
    inventory eventCut = 1376256 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def zeroSources : episode.Rt0FineSources := ⟨0#i32, 0#i32, 0#i32, 0#i32⟩

def staleInput : episode.Rt0EpisodeInput := { input firingGuard with fine_sources := zeroSources }

def controlInput : episode.Rt0EpisodeInput := { staleInput with candidate := target }

def controlRepair : leaf.CertifiedRt0Repair := expectedRepair zeroSources target 0#u128

/-- Zeroing the requested source invalidates the old candidate. With the prolongated
target submitted as the new candidate, the verifier admits a zero-mismatch repair. -/
theorem control_admission :
    episode.start_rt0_episode staleInput =
      ok (.Err ⟨.Repair .InadmissibleCandidate, ⟨5#u16, 4#u16⟩⟩) ∧
    episode.start_rt0_episode controlInput =
      ok (.Ok (atCut controlRepair firingGuard initialCut 4#u16)) := by
  constructor <;>
    simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, controlInput,
      staleInput, input, prolong_parent] <;> rfl

/-- The admitted zero-source control stays below the firing guard through tick two,
with all five cell amounts and the stock unchanged. -/
theorem control_steps :
    episode.step_rt0_episode (atCut controlRepair firingGuard initialCut 4#u16) =
      ok (.Advanced (atCut controlRepair firingGuard { initialCut with tick := 1#u32 } 3#u16)) ∧
    episode.step_rt0_episode
      (atCut controlRepair firingGuard { initialCut with tick := 1#u32 } 3#u16) =
      ok (.Advanced (atCut controlRepair firingGuard { initialCut with tick := 2#u32 } 2#u16)) := by
  constructor <;> rfl

private theorem live_after_advance {i : episode.Rt0EpisodeInput} {first next : episode.Rt0Episode}
    (start : episode.start_rt0_episode i = ok (.Ok first))
    (advance : episode.step_rt0_episode first = ok (.Advanced next)) : Live i next := by
  have h := linked_step (live_of_start start)
  simp only [advance, WP.spec_ok] at h
  exact h.2

/-- Both trials follow the same lower-left amount along the physical repaired field. -/
theorem paired_physical_slab (t : ℝ) (z : ℂ) :
    let firing := atCut repair firingGuard prefixCut 3#u16
    let wide := atCut repair wideGuard prefixCut 3#u16
    guardedAmountAt firing t = guardedAmountAt wide t ∧
    guardedAmountAt firing t = amountValue prefixCut.amounts.lower_left +
      t * (-(fineSquare 0 0).side ^ 2 *
        planarDivergence ((RT0Repair.decodePatch candidate).childAt 0 0) z) := by
  exact ⟨rfl, guardedAmountAt_physical _ t z⟩

/-- The window threshold is absent throughout tick one and has its first physical contact on
tick two. Times in each clause are local to that tick. -/
theorem firing_first_contact :
    let q := thresholdValue (input firingGuard).threshold
    let initial := atCut repair firingGuard initialCut 4#u16
    let before := atCut repair firingGuard prefixCut 3#u16
    (∀ t ∈ Set.Icc (0 : ℝ) 1, guardedAmountAt initial t < q) ∧
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, guardedAmountAt before t = q ∧
      ∀ u ∈ Set.Ico (0 : ℝ) t, guardedAmountAt before u < q := by
  exact ⟨fun _ ht => advanced_threshold_absence (live_of_start paired_starts.1) paired_prefix.1 ht,
    fired_threshold_contact (live_after_advance paired_starts.1 paired_prefix.1)
      paired_outcomes.1⟩

def singletonGuard : episode.Rt0Guard := ⟨327680#u32, 327680#u32⟩

def fractionalThreshold : episode.Rt0Threshold := ⟨655361#u32, 2#u32⟩

def tightFractionalGuard : episode.Rt0Guard := ⟨327680#u32, 327681#u32⟩

def mismatchedEvidence : episode.Rt0GuardEvidence :=
  ⟨tightFractionalGuard, fractionalThreshold⟩

def singletonEvidence : episode.Rt0GuardEvidence :=
  ⟨singletonGuard, ⟨983040#u32, 3#u32⟩⟩

/-- Both proposed ratios lie in the upper half of the wide guard. -/
theorem mismatch_band_encloses_both :
    ProperSubband mismatchedEvidence.band wideGuard ∧
    ThresholdInBand startupThreshold mismatchedEvidence.band ∧
    ThresholdInBand mismatchedEvidence.threshold mismatchedEvidence.band := by
  exact ⟨⟨by decide, by decide, by decide, Or.inl (by decide)⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- Narrowing the wide band on the tick-one owner changes only the band. A different ratio is
refused with `ThresholdMismatch` and returns the owner. The singleton band enclosing `983040/3`
is accepted, and the narrowed owner fires on the same slab with the same cut and work. -/
theorem narrowing_keeps_the_fire :
    let wide := atCut repair wideGuard prefixCut 3#u16
    let narrowed := atCut repair singletonGuard prefixCut 3#u16
    episode.narrow_rt0_guard wide mismatchedEvidence = ok (.Err .ThresholdMismatch, wide) ∧
    episode.narrow_rt0_guard wide singletonEvidence = ok (.Ok (), narrowed) ∧
    narrowed.state = { wide.state with guard := singletonGuard } ∧
    episode.step_rt0_episode narrowed =
      ok (.Fired ⟨(atCut repair singletonGuard eventCut 2#u16).state, 327680#u32⟩) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Moving either endpoint of the adjacent-word band inward excludes 655361/2. -/
theorem tight_fractional_guard_minimal {band : episode.Rt0Guard}
    (proper : ProperSubband band tightFractionalGuard) : ¬ ThresholdInBand fractionalThreshold band := by
  rintro ⟨_, lower, upper⟩
  change band.lower.val * 2 ≤ 655361 at lower
  change 655361 ≤ band.upper.val * 2 at upper
  have strict := proper.strict
  change 327680 < band.lower.val ∨ band.upper.val < 327681 at strict
  omega

/-- On an owner with the tight enclosure, every evidence submission fails to produce
a successful narrowing, irrespective of the submitted threshold representation. -/
theorem tight_fractional_guard_cannot_narrow {live next : episode.Rt0Episode}
    (guard : live.state.guard = tightFractionalGuard)
    (threshold : live.state.threshold = fractionalThreshold) (e : episode.Rt0GuardEvidence) :
    episode.narrow_rt0_guard live e ≠ ok (.Ok (), next) := by
  intro returned
  obtain ⟨proper, _, _, enclosed, _⟩ := narrow_guard_accepts_iff.mp returned
  rw [guard] at proper
  rw [threshold] at enclosed
  exact tight_fractional_guard_minimal proper ⟨by decide, enclosed⟩

/-- The tick-two cut of the fractional replay: the lower-left amount is the lower word
`327680` of the band `[327680, 327681]` that encloses `655361/2`. -/
def lowerWordCut : episode.Rt0EpisodeCut := ⟨amounts 327680#u32 196608#u32, 2#u32, 65536#u32⟩

def fractionalRequest : episode.Rt0EpisodeInput :=
  { input wideGuard with threshold := fractionalThreshold }

def fractionalAt (cut : episode.Rt0EpisodeCut) (remaining : U16) : episode.Rt0Episode :=
  atCut repair wideGuard cut remaining fractionalThreshold

/-- The tight-band owner of the fractional replay. -/
def tightAt (cut : episode.Rt0EpisodeCut) (remaining : U16) : episode.Rt0Episode :=
  atCut repair tightFractionalGuard cut remaining fractionalThreshold

def fractionalEvent : episode.Rt0Event :=
  ⟨(tightAt ⟨⟨262144#u32, 425984#u32, 163840#u32, 262144#u32, 262144#u32⟩, 3#u32, 0#u32⟩
    1#u16).state, 360448#u32⟩

/-- With startup ratio `655361/2`, the tick-one owner rejects matching evidence for the lower
singleton `[327680, 327680]` and for the upper singleton `[327681, 327681]`, and accepts the
tight enclosure `[327680, 327681]`. On the narrowed owner the slab ending at the lower word
`327680` advances, since `327680 * 2 < 655361`, and the next slab fires at tick three with
endpoint `360448`, keeping the tight band. -/
theorem fractional_threshold_replay :
    episode.start_rt0_episode fractionalRequest = ok (.Ok (fractionalAt initialCut 4#u16)) ∧
    episode.step_rt0_episode (fractionalAt initialCut 4#u16) =
      ok (.Advanced (fractionalAt prefixCut 3#u16)) ∧
    episode.narrow_rt0_guard (fractionalAt prefixCut 3#u16) singletonEvidence =
      ok (.Err .ThresholdMismatch, fractionalAt prefixCut 3#u16) ∧
    episode.narrow_rt0_guard (fractionalAt prefixCut 3#u16) ⟨singletonGuard, fractionalThreshold⟩ =
      ok (.Err .ThresholdOutsideBand, fractionalAt prefixCut 3#u16) ∧
    episode.narrow_rt0_guard (fractionalAt prefixCut 3#u16)
        ⟨⟨327681#u32, 327681#u32⟩, fractionalThreshold⟩ =
      ok (.Err .ThresholdOutsideBand, fractionalAt prefixCut 3#u16) ∧
    episode.narrow_rt0_guard (fractionalAt prefixCut 3#u16)
        ⟨tightFractionalGuard, fractionalThreshold⟩ = ok (.Ok (), tightAt prefixCut 3#u16) ∧
    episode.step_rt0_episode (tightAt prefixCut 3#u16) =
      ok (.Advanced (tightAt lowerWordCut 2#u16)) ∧
    episode.step_rt0_episode (tightAt lowerWordCut 2#u16) = ok (.Fired fractionalEvent) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request,
    fractionalRequest, input, prolong_parent]
  rfl

/-- The fractional tick-two owner on the tight band is the owner of a run from
`fractionalRequest` whose lower-left amount equals its band's lower word, so it is not below
that word. A live owner of a run therefore need not lie strictly below its band, only below its
threshold. -/
theorem fractional_live_above_band :
    Reach fractionalRequest 0 (.live fractionalRequest (tightAt lowerWordCut 2#u16)) ∧
      ¬ (tightAt lowerWordCut 2#u16).state.cut.amounts.lower_left.val <
        (tightAt lowerWordCut 2#u16).state.guard.lower.val := by
  obtain ⟨started, first, _, _, _, narrowed, second, _⟩ := fractional_threshold_replay
  exact ⟨(((Reach.start started).next (.advance first)).next (.narrowed narrowed)).next
    (.advance second), by decide⟩

/-! The paired firing window continued through two closes on one ledger of eight
credits. The second window keeps the certified flux and supplies stock `131072`. -/

def cycleInput : episode.Rt0EpisodeInput := { input firingGuard with work_limit := 8#u16 }

def cycleAt (cert : leaf.CertifiedRt0Repair) (guard : episode.Rt0Guard)
    (threshold : episode.Rt0Threshold) (cut : episode.Rt0EpisodeCut) (remaining : U16) :
    episode.Rt0Episode :=
  ⟨⟨cert, cut, guard, threshold, ⟨8#u16, remaining⟩⟩⟩

def firstCycleEvent : episode.Rt0Event :=
  ⟨(cycleAt repair firingGuard startupThreshold eventCut 5#u16).state, 327680#u32⟩

def closedAt (east tick : U32) (remaining : U16) : episode.Rt0Closed :=
  ⟨parentFaces, parentFaces, 262144#u32, east, tick, ⟨8#u16, remaining⟩⟩

def firstClosed : episode.Rt0Closed := closedAt 1114112#u32 2#u32 4#u16

/-- A second window with the same flux, a fresh stock and an integral threshold `n/1`
whose band `[n - 1, n]` fires on first contact. -/
def nextWindow (n : U32) (lower : U32) : episode.Rt0Window where
  stock := 131072#u32
  candidate := candidate
  fine_sources := sources
  budget := .Absolute 536870912#u128
  guard := ⟨lower, n⟩
  threshold := ⟨n, 1#u32⟩

def secondWindow : episode.Rt0Window := nextWindow 344064#u32 344063#u32

private def quarters (ll lr : U32) : episode.Rt0Amounts :=
  ⟨262144#u32, ll, lr, 278528#u32, 278528#u32⟩

def reopenedCut : episode.Rt0EpisodeCut := ⟨quarters 278528#u32 278528#u32, 2#u32, 131072#u32⟩

def secondPrefixCut : episode.Rt0EpisodeCut := ⟨quarters 311296#u32 245760#u32, 3#u32, 131072#u32⟩

def secondEventCut : episode.Rt0EpisodeCut := ⟨quarters 475136#u32 212992#u32, 4#u32, 0#u32⟩

def second (cut : episode.Rt0EpisodeCut) (remaining : U16) : episode.Rt0Episode :=
  cycleAt repair secondWindow.guard secondWindow.threshold cut remaining

def secondEvent : episode.Rt0Event := ⟨(second secondEventCut 1#u16).state, 344064#u32⟩

def secondClosed : episode.Rt0Closed := closedAt 1245184#u32 4#u32 0#u16

/-- Theorem G. Start and two slabs spend three of eight credits. Close spends the fourth and
returns the parents with amounts `262144` and `1114112` at tick two. Reopen spends the fifth,
splits the east amount into quarters `278528`, and installs the same certificate. The second
window fires at tick four after the lower-left child gains `32768` per tick, spending the
sixth and seventh. The second close spends the eighth and last credit. -/
theorem two_cycle_replay :
    episode.start_rt0_episode cycleInput =
      ok (.Ok (cycleAt repair firingGuard startupThreshold initialCut 7#u16)) ∧
    episode.step_rt0_episode (cycleAt repair firingGuard startupThreshold initialCut 7#u16) =
      ok (.Advanced (cycleAt repair firingGuard startupThreshold prefixCut 6#u16)) ∧
    episode.step_rt0_episode (cycleAt repair firingGuard startupThreshold prefixCut 6#u16) =
      ok (.Fired firstCycleEvent) ∧
    episode.close_rt0_event firstCycleEvent = ok (.Ok firstClosed) ∧
    episode.reopen_rt0_episode firstClosed secondWindow = ok (.Ok (second reopenedCut 3#u16)) ∧
    episode.step_rt0_episode (second reopenedCut 3#u16) =
      ok (.Advanced (second secondPrefixCut 2#u16)) ∧
    episode.step_rt0_episode (second secondPrefixCut 2#u16) = ok (.Fired secondEvent) ∧
    episode.close_rt0_event secondEvent = ok (.Ok secondClosed) ∧
    episode.reopen_rt0_episode secondClosed secondWindow = ok (.Err ⟨secondClosed, .WorkExhausted⟩) := by
  refine ⟨?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, reopen_without_credit rfl⟩
  · simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, cycleInput,
      input, prolong_parent]
    rfl
  · simp only [episode.reopen_rt0_episode, episode.open_window, episode.repair_request,
      firstClosed, closedAt, prolong_parent]
    rfl

/-- Each close holds the whole inventory in two parents. The total grows from `1376256`
by the second stock. The clock is two and then four, with four and then eight credits spent. -/
theorem two_cycle_ledger :
    firstClosed.west_amount.val + firstClosed.east_amount.val = 1376256 ∧
    inventory reopenedCut = 1376256 + 131072 ∧ inventory secondEventCut = 1376256 + 131072 ∧
    secondClosed.west_amount.val + secondClosed.east_amount.val = 1376256 + 131072 ∧
    firstClosed.tick.val = 2 ∧ secondClosed.tick.val = 4 ∧
    firstClosed.work.limit.val - firstClosed.work.remaining.val = 4 ∧
    secondClosed.work.limit.val - secondClosed.work.remaining.val = 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem G as a counted run from `cycleInput`, built from the returns of
`two_cycle_replay`. The `released` index adds each closed window's stock, and `paid` counts
one credit for each of the start, four slabs, two closes and one reopen. The final reopen
without credit is a `Next` step of cost zero. -/
theorem two_cycle_reach :
    let reopened := reopenInput firstClosed secondWindow
    Counted cycleInput 1 0
        (.live cycleInput (cycleAt repair firingGuard startupThreshold initialCut 7#u16)) ∧
      Counted cycleInput 2 0
        (.live cycleInput (cycleAt repair firingGuard startupThreshold prefixCut 6#u16)) ∧
      Counted cycleInput 3 0 (.fired cycleInput firstCycleEvent) ∧
      Counted cycleInput 4 65536 (.closed firstClosed) ∧
      Counted cycleInput 5 65536 (.live reopened (second reopenedCut 3#u16)) ∧
      Counted cycleInput 6 65536 (.live reopened (second secondPrefixCut 2#u16)) ∧
      Counted cycleInput 7 65536 (.fired reopened secondEvent) ∧
      Counted cycleInput 8 196608 (.closed secondClosed) ∧
      Next (196608, .closed secondClosed) 0 (196608, .closed secondClosed) := by
  intro reopened
  obtain ⟨started, advanced, fired, closing, reopening, advanced', fired', closing', exhausted⟩ :=
    two_cycle_replay
  have first := Counted.start started
  have prefixed := first.next (.advance advanced)
  have event := prefixed.next (.fire fired)
  have closed := event.next (.close closing)
  have opened := closed.next (.reopen reopening)
  have prefixed' := opened.next (.advance advanced')
  have event' := prefixed'.next (.fire fired')
  have closed' := event'.next (.close closing')
  exact ⟨first, prefixed, event, closed, opened, prefixed', event', closed',
    .reopenRefused exhausted⟩

/-- The general cycle theorems apply to the replay. Both closed cuts lie in the lineage of
the startup input. The reopened window is live, so the existing first-contact theorem
holds on its firing slab. The reopened target is the closed window's target. -/
theorem two_cycle_certified :
    let reopened := reopenInput firstClosed secondWindow
    let supplied := cycleInput.stock.val
    supplied = 65536 ∧ secondWindow.stock.val = 131072 ∧
    Between cycleInput supplied firstClosed ∧ Live reopened (second reopenedCut 3#u16) ∧
      Released reopened secondEvent ∧
      Between cycleInput (supplied + secondWindow.stock.val) secondClosed ∧
      (second reopenedCut 3#u16).state.repair.request.target = firstCycleEvent.state.repair.request.target ∧
      (∃ t ∈ Set.Ioc (0 : ℝ) 1,
        guardedAmountAt (second secondPrefixCut 2#u16) t = thresholdValue reopened.threshold ∧
        ∀ u ∈ Set.Ico (0 : ℝ) t,
          guardedAmountAt (second secondPrefixCut 2#u16) u < thresholdValue reopened.threshold) := by
  intro reopened supplied
  obtain ⟨_, _, _, closing, reopening, _, fired', _, _⟩ := two_cycle_replay
  obtain ⟨_, _, event, closed, opened, before, event', closed', _⟩ := two_cycle_reach
  exact ⟨rfl, rfl, closed.reach.good, opened.reach.live, event'.reach.good.2, closed'.reach.good,
    reopen_same_target event.reach.good.2 closing reopening,
    before.reach.fired_first_contact fired'⟩

/-! Controls on the same ledger. -/

def thirdWindow : episode.Rt0Window := nextWindow 376832#u32 376831#u32

def third (cut : episode.Rt0EpisodeCut) (remaining : U16) : episode.Rt0Episode :=
  cycleAt repair thirdWindow.guard thirdWindow.threshold cut remaining

def thirdEvent : episode.Rt0Event :=
  ⟨(third ⟨quarters 507904#u32 180224#u32, 5#u32, 0#u32⟩ 0#u16).state, 376832#u32⟩

/-- A window that fires one tick later uses the last credit on its firing slab. The close
attempt without credit returns that event unchanged. -/
theorem close_without_credit_replay :
    episode.reopen_rt0_episode firstClosed thirdWindow = ok (.Ok (third reopenedCut 3#u16)) ∧
    episode.step_rt0_episode (third reopenedCut 3#u16) =
      ok (.Advanced (third secondPrefixCut 2#u16)) ∧
    episode.step_rt0_episode (third secondPrefixCut 2#u16) =
      ok (.Advanced (third ⟨quarters 344064#u32 212992#u32, 4#u32, 131072#u32⟩ 1#u16)) ∧
    episode.step_rt0_episode (third ⟨quarters 344064#u32 212992#u32, 4#u32, 131072#u32⟩ 1#u16) =
      ok (.Fired thirdEvent) ∧
    episode.close_rt0_event thirdEvent = ok (.Err ⟨thirdEvent, .WorkExhausted⟩) := by
  refine ⟨?_, rfl, rfl, rfl, close_without_credit rfl⟩
  simp only [episode.reopen_rt0_episode, episode.open_window, episode.repair_request,
    firstClosed, closedAt, prolong_parent]
  rfl

/-- A guard already open at the new quarter `278528` is a paid refusal that returns the
closed cut. The caller then reopens it under the second window with one credit less. -/
theorem reopen_open_guard_replay :
    let openGuard := { secondWindow with guard := ⟨278528#u32, 344064#u32⟩ }
    episode.reopen_rt0_episode firstClosed openGuard =
      ok (.Err ⟨closedAt 1114112#u32 2#u32 3#u16, .GuardInitiallyOpen⟩) ∧
    episode.reopen_rt0_episode (closedAt 1114112#u32 2#u32 3#u16) secondWindow =
      ok (.Ok (second reopenedCut 2#u16)) := by
  constructor <;>
    simp only [episode.reopen_rt0_episode, episode.open_window, episode.repair_request,
      firstClosed, closedAt, prolong_parent] <;>
    rfl

def unevenInput : episode.Rt0EpisodeInput := { cycleInput with stock := 65537#u32 }

def unevenAt (cut : episode.Rt0EpisodeCut) (remaining : U16) : episode.Rt0Episode :=
  cycleAt repair firingGuard startupThreshold cut remaining

/-- The reopened uneven cut: quarters `278528` with the one remaining word on the lower right. -/
def unevenReopenedCut : episode.Rt0EpisodeCut :=
  ⟨⟨262144#u32, 278528#u32, 278529#u32, 278528#u32, 278528#u32⟩, 2#u32, 131072#u32⟩

/-- Stock `65537` leaves an east amount `1114113 = 4 * 278528 + 1`. Reopen with the second
window splits it into `278528` on the lower left and `278529` on the lower right. -/
theorem reopen_uneven_replay :
    episode.start_rt0_episode unevenInput =
      ok (.Ok (unevenAt ⟨amounts 262144#u32 262144#u32, 0#u32, 65537#u32⟩ 7#u16)) ∧
    episode.step_rt0_episode (unevenAt ⟨amounts 262144#u32 262144#u32, 0#u32, 65537#u32⟩ 7#u16) =
      ok (.Advanced (unevenAt ⟨amounts 294912#u32 229376#u32, 1#u32, 65537#u32⟩ 6#u16)) ∧
    episode.step_rt0_episode (unevenAt ⟨amounts 294912#u32 229376#u32, 1#u32, 65537#u32⟩ 6#u16) =
      ok (.Fired ⟨(unevenAt ⟨amounts 393217#u32 196608#u32, 2#u32, 0#u32⟩ 5#u16).state, 327680#u32⟩) ∧
    episode.close_rt0_event
        ⟨(unevenAt ⟨amounts 393217#u32 196608#u32, 2#u32, 0#u32⟩ 5#u16).state, 327680#u32⟩ =
      ok (.Ok (closedAt 1114113#u32 2#u32 4#u16)) ∧
    episode.reopen_rt0_episode (closedAt 1114113#u32 2#u32 4#u16) secondWindow =
      ok (.Ok (second unevenReopenedCut 3#u16)) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, unevenInput,
      cycleInput, input, prolong_parent]
    rfl
  · simp only [episode.reopen_rt0_episode, episode.open_window, episode.repair_request,
      closedAt, prolong_parent]
    rfl

def unevenSecondEvent : episode.Rt0Event :=
  ⟨(second ⟨⟨262144#u32, 475136#u32, 212993#u32, 278528#u32, 278528#u32⟩, 4#u32, 0#u32⟩
    1#u16).state, 344064#u32⟩

/-- The reopened uneven window fires at tick four with endpoint `344064` and closes with east
amount `1245185`, total `1507329`. The closed cut is the owner of a run from `unevenInput` with
released stock `65537 + 131072`. -/
theorem uneven_replay_reopens :
    episode.step_rt0_episode (second unevenReopenedCut 3#u16) =
      ok (.Advanced (second
        ⟨⟨262144#u32, 311296#u32, 245761#u32, 278528#u32, 278528#u32⟩, 3#u32, 131072#u32⟩ 2#u16)) ∧
    episode.step_rt0_episode (second
        ⟨⟨262144#u32, 311296#u32, 245761#u32, 278528#u32, 278528#u32⟩, 3#u32, 131072#u32⟩ 2#u16) =
      ok (.Fired unevenSecondEvent) ∧
    episode.close_rt0_event unevenSecondEvent = ok (.Ok (closedAt 1245185#u32 4#u32 0#u16)) ∧
    262144 + 1245185 = 1507329 ∧
    Reach unevenInput (65537 + 131072) (.closed (closedAt 1245185#u32 4#u32 0#u16)) := by
  obtain ⟨started, advanced, fired, closing, reopening⟩ := reopen_uneven_replay
  have first : episode.step_rt0_episode (second unevenReopenedCut 3#u16) =
      ok (.Advanced (second
        ⟨⟨262144#u32, 311296#u32, 245761#u32, 278528#u32, 278528#u32⟩, 3#u32, 131072#u32⟩
          2#u16)) := rfl
  have firing : episode.step_rt0_episode (second
      ⟨⟨262144#u32, 311296#u32, 245761#u32, 278528#u32, 278528#u32⟩, 3#u32, 131072#u32⟩ 2#u16) =
      ok (.Fired unevenSecondEvent) := rfl
  have final : episode.close_rt0_event unevenSecondEvent =
      ok (.Ok (closedAt 1245185#u32 4#u32 0#u16)) := rfl
  refine ⟨first, firing, final, rfl, ?_⟩
  exact (((((((Reach.start started).next (.advance advanced)).next (.fire fired)).next
    (.close closing)).next (.reopen reopening)).next (.advance first)).next (.fire firing)).next
    (.close final)

/-- A west parent whose net is the least signed word. -/
def minimumNetWest : leaf.Rt0Faces := ⟨0#i32, (-2147483648)#i32, 0#i32, 0#i32⟩

/-- The east parent periodic with `minimumNetWest`. -/
def minimumNetEast : leaf.Rt0Faces := ⟨(-2147483648)#i32, 0#i32, 0#i32, 0#i32⟩

/-- The parent pair `minimumNetWest`, `minimumNetEast`, whose west net is the least signed word,
passes the three parent checks, yet no window reopens a closed cut constructed on it: the four
fine sources are signed words, so their sum cannot be `-4 * netWord minimumNetWest = 2^33`. No
start succeeds on these parents either (`Opened.west_net_lower`), so no run reaches such a cut.
The three parent checks alone therefore do not make a closed cut reopenable. -/
theorem minimum_net_never_reopens (westAmount eastAmount tick : U32) (work : episode.Rt0Work)
    (window : episode.Rt0Window) :
    ParentsAdmitted minimumNetWest minimumNetEast ∧
      ∀ live, episode.reopen_rt0_episode
        ⟨minimumNetWest, minimumNetEast, westAmount, eastAmount, tick, work⟩ window ≠
        ok (.Ok live) := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩, fun live returned => ?_⟩
  have spec := reopen_spec ⟨minimumNetWest, minimumNetEast, westAmount, eastAmount, tick, work⟩
    window
  rw [returned, WP.spec_ok] at spec
  have lower := spec.west_net_lower
  change -2147483647 ≤ RT0Repair.netWord minimumNetWest at lower
  exact absurd lower (by decide)

def overflowInput : episode.Rt0EpisodeInput := { input firingGuard with stock := 4294639615#u32 }

def overflowEvent : episode.Rt0Event :=
  ⟨(atCut repair firingGuard ⟨amounts 4294967295#u32 196608#u32, 2#u32, 0#u32⟩ 2#u16).state,
    327680#u32⟩

/-- The deposit fills the lower-left word exactly, so the four children exceed one word.
The close is a paid refusal that returns the event with one more debit. -/
theorem close_overflow_replay :
    episode.start_rt0_episode overflowInput = ok (.Ok
      (atCut repair firingGuard ⟨amounts 262144#u32 262144#u32, 0#u32, 4294639615#u32⟩ 4#u16)) ∧
    episode.step_rt0_episode
        (atCut repair firingGuard ⟨amounts 262144#u32 262144#u32, 0#u32, 4294639615#u32⟩ 4#u16) =
      ok (.Advanced
        (atCut repair firingGuard ⟨amounts 294912#u32 229376#u32, 1#u32, 4294639615#u32⟩ 3#u16)) ∧
    episode.step_rt0_episode
        (atCut repair firingGuard ⟨amounts 294912#u32 229376#u32, 1#u32, 4294639615#u32⟩ 3#u16) =
      ok (.Fired overflowEvent) ∧
    episode.close_rt0_event overflowEvent = ok (.Err
      ⟨⟨debited overflowEvent.state 1#u16, 327680#u32⟩, .AmountRange⟩) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, overflowInput,
    input, prolong_parent]
  rfl

/-! The liveness theorems on replayed runs. -/

/-- The pairs of `two_cycle_reach` in order, then the second closed cut forever. -/
def twoCycleRun : ℕ → ℕ × Phase
  | 0 => (0, .live cycleInput (cycleAt repair firingGuard startupThreshold initialCut 7#u16))
  | 1 => (0, .live cycleInput (cycleAt repair firingGuard startupThreshold prefixCut 6#u16))
  | 2 => (0, .fired cycleInput firstCycleEvent)
  | 3 => (65536, .closed firstClosed)
  | 4 => (65536, .live (reopenInput firstClosed secondWindow) (second reopenedCut 3#u16))
  | 5 => (65536, .live (reopenInput firstClosed secondWindow) (second secondPrefixCut 2#u16))
  | 6 => (65536, .fired (reopenInput firstClosed secondWindow) secondEvent)
  | _ + 7 => (196608, .closed secondClosed)

/-- One credit for each of the seven returns of `two_cycle_replay` after the start, then none. -/
def twoCycleCost : ℕ → ℕ
  | _ + 7 => 0
  | _ => 1

/-- An endless sequence of returns for the liveness theorems. The pairs of the two-cycle
replay, continued by its refused reopen without credit forever, are joined by `Next` returns
from the counted start of `two_cycle_reach`. By `Counted.eventually_constant` the pair is, from
some index on, the second closed cut with released stock `196608`. By
`Counted.paid_returns_le`, among the first `N` returns, for each `N`, at most seven are paid,
the remaining work after the start. -/
theorem two_cycle_parks :
    (∀ n, Next (twoCycleRun n) (twoCycleCost n) (twoCycleRun (n + 1))) ∧
      (∃ N, ∀ n, N ≤ n → twoCycleRun n = (196608, .closed secondClosed)) ∧
      ∀ N, ((Finset.range N).filter (fun n => twoCycleCost n ≠ 0)).card ≤ 7 := by
  obtain ⟨_, advanced, fired, closing, reopening, advanced', fired', closing', _⟩ :=
    two_cycle_replay
  obtain ⟨first, _, _, _, _, _, _, _, exhausted⟩ := two_cycle_reach
  have steps : ∀ n, Next (twoCycleRun n) (twoCycleCost n) (twoCycleRun (n + 1))
    | 0 => .advance advanced
    | 1 => .fire fired
    | 2 => .close closing
    | 3 => .reopen reopening
    | 4 => .advance advanced'
    | 5 => .fire fired'
    | 6 => .close closing'
    | _ + 7 => exhausted
  obtain ⟨N, constant⟩ := first.eventually_constant twoCycleRun twoCycleCost rfl steps
  exact ⟨steps, ⟨N, fun n later => (constant n later).trans (constant (N + 7) (by omega)).symm⟩,
    first.paid_returns_le twoCycleRun twoCycleCost rfl steps⟩

/-- The admitted zero-source control after four advances, with its ledger spent. -/
def spentControl : episode.Rt0Episode :=
  atCut controlRepair firingGuard { initialCut with tick := 4#u32 } 0#u16

/-- A reachable live owner with no remaining work. The zero-source control advances four times
from `controlInput` and is counted with `paid` equal to the work limit five. Its singleton
narrowing is still accepted, and a step on the narrowed owner refuses with `WorkExhausted` and
returns it. By `Reach.spent_live`, each sequence of `Step`s from the spent owner ends at a
reachable live owner of the same window input, with released stock zero, the tick-four cut, the
same certificate and threshold, no remaining work, and some guard. -/
theorem control_spent_window {after : ℕ × Phase}
    (run : Relation.ReflTransGen Step (0, .live controlInput spentControl) after) :
    Counted controlInput 5 0 (.live controlInput spentControl) ∧
      episode.narrow_rt0_guard spentControl singletonEvidence =
        ok (.Ok (), atCut controlRepair singletonGuard { initialCut with tick := 4#u32 } 0#u16) ∧
      episode.step_rt0_episode
          (atCut controlRepair singletonGuard { initialCut with tick := 4#u32 } 0#u16) =
        ok (.Refused (atCut controlRepair singletonGuard { initialCut with tick := 4#u32 } 0#u16)
          .WorkExhausted) ∧
      ∃ guard, after = (0, .live controlInput
          (atCut controlRepair guard { initialCut with tick := 4#u32 } 0#u16)) ∧
        Reach controlInput 0 after.2 := by
  have third : episode.step_rt0_episode
      (atCut controlRepair firingGuard { initialCut with tick := 2#u32 } 2#u16) =
      ok (.Advanced (atCut controlRepair firingGuard { initialCut with tick := 3#u32 } 1#u16)) :=
    rfl
  have fourth : episode.step_rt0_episode
      (atCut controlRepair firingGuard { initialCut with tick := 3#u32 } 1#u16) =
      ok (.Advanced spentControl) := rfl
  have counted : Counted controlInput 5 0 (.live controlInput spentControl) :=
    ((((Counted.start control_admission.2).next (.advance control_steps.1)).next
      (.advance control_steps.2)).next (.advance third)).next (.advance fourth)
  obtain ⟨guard, same, reach, _⟩ := counted.reach.spent_live rfl run
  exact ⟨counted, rfl, rfl, guard, same, reach⟩

end Navier.HangingFaceFluxSource.RT0Episode.Replay
