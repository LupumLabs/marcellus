import Navier.HangingFaceFluxSource.RT0Episode.Physical
import Navier.HangingFaceFluxSource.RT0Episode.Threshold
import Navier.HangingFaceFlux.WordLattice.GuardLast

/-! Custody of the physical field, amounts, guard and work returned by the native
two-parent refinement and RT₀ admission. Startup and reopening share one remesh. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.HangingFaceFluxSource.RT0Episode

open NavierRt0RepairSource
open Navier.HangingFaceFlux.RepairContract.RectangularSweep
open RT0Repair (AdmitsWords netWord decodeData decodePatch)

set_option autoImplicit false

private theorem widen (x : I32) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

theorem net_spec (faces : leaf.Rt0Faces) :
    episode.net faces ⦃ n => n.val = netWord faces ⦄ := by
  unfold episode.net netWord
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  simp only [ha, hb, hc, widen]

/-- An exact midpoint exists when each signed endpoint sum is divisible by two. -/
def IntegralMidpoints (east : leaf.Rt0Faces) : Prop :=
  (east.west.val + east.east.val).tmod 2 = 0 ∧
  (east.south.val + east.north.val).tmod 2 = 0

private theorem midpoint_spec (a b : I32) :
    episode.midpoint a b ⦃ out => match out with
      | some m => 2 * m.val = a.val + b.val ∧ (a.val + b.val).tmod 2 = 0
      | none => (a.val + b.val).tmod 2 ≠ 0 ⦄ := by
  unfold episode.midpoint
  simp only [lift, bind_tc_ok]
  step as ⟨sum, sumValue⟩
  rw [widen, widen] at sumValue
  step as ⟨rem, remValue⟩
  change rem.val = sum.val.tmod 2 at remValue
  split
  next h =>
    step as ⟨q, qValue⟩
    have id := Int.tdiv_mul_add_tmod sum.val 2
    change q.val = sum.val.tdiv 2 at qValue
    have rv : rem.val = 0 := by scalar_tac
    have doubled : 2 * q.val = a.val + b.val := by omega
    have fits : IScalar.min .I32 ≤ q.val ∧ q.val ≤ IScalar.max .I32 := by scalar_tac
    have cast := IScalar.cast_inBounds_spec .I32 q fits
    simp only [lift, WP.spec_ok] at cast
    exact ⟨by simpa only [cast] using doubled, by rw [← sumValue, ← remValue, rv]⟩
  next notZero =>
    intro zero
    have rv : rem.val = 0 := by rw [remValue, sumValue, zero]
    exact notZero (IScalar.eq_of_val_eq rv)

private theorem prolong_spec (west east : leaf.Rt0Faces) :
    episode.prolong_flux west east ⦃ out => match out with
      | none => ¬ IntegralMidpoints east
      | some target => IntegralMidpoints east ∧ target.coarse = west ∧ ∀ i j : Fin 2,
        AxisRestriction east.west east.east (fineFaces target i j).west (fineFaces target i j).east i ∧
        AxisRestriction east.south east.north (fineFaces target i j).south (fineFaces target i j).north j ⦄ := by
  unfold episode.prolong_flux
  step with midpoint_spec as ⟨x, hx⟩
  cases x with
  | none => exact fun exactPair => hx exactPair.1
  | some x =>
    step with midpoint_spec as ⟨y, hy⟩
    cases y with
    | none => exact fun exactPair => hy exactPair.2
    | some y =>
      refine ⟨⟨hx.2, hy.2⟩, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [AxisRestriction, fineFaces, hx.1, hy.1]

/-- Exact source and child amounts of the native remesh, including the initial
live-guard condition, retained stock, and the continued clock. The lower-left child holds the
quarter `E / 4` of the east amount `E`. The lower-right, upper-right and upper-left children
hold one more word when `E % 4` is at least one, two and three. -/
structure StartedCut (input : episode.Rt0EpisodeInput) (tick : U32) (cut : episode.Rt0EpisodeCut) :
    Prop where
  tick : cut.tick = tick
  west : cut.amounts.coarse = input.west_amount
  quarter : cut.amounts.lower_left.val = input.east_amount.val / 4
  lowerRight : cut.amounts.lower_right.val =
    input.east_amount.val / 4 + if 1 ≤ input.east_amount.val % 4 then 1 else 0
  upperRight : cut.amounts.upper_right.val =
    input.east_amount.val / 4 + if 2 ≤ input.east_amount.val % 4 then 1 else 0
  upperLeft : cut.amounts.upper_left.val =
    input.east_amount.val / 4 + if 3 ≤ input.east_amount.val % 4 then 1 else 0
  stock : cut.stock = input.stock
  positiveStock : 0 < cut.stock.val
  below : cut.amounts.lower_left.val < input.guard.lower.val
  ordered : input.guard.lower.val ≤ input.guard.upper.val
  inBand : ThresholdInBand input.threshold input.guard

/-- The four installed children sum to the east amount. -/
theorem StartedCut.children {input : episode.Rt0EpisodeInput} {tick : U32}
    {cut : episode.Rt0EpisodeCut} (h : StartedCut input tick cut) :
    cut.amounts.lower_left.val + cut.amounts.lower_right.val + cut.amounts.upper_right.val +
      cut.amounts.upper_left.val = input.east_amount.val := by
  rw [h.quarter, h.lowerRight, h.upperRight, h.upperLeft]
  split_ifs <;> omega

/-- The installed children are `WordLattice.guardLast` of the east amount, in the order lower
left, lower right, upper right, upper left. -/
theorem StartedCut.guardLast {input : episode.Rt0EpisodeInput} {tick : U32}
    {cut : episode.Rt0EpisodeCut} (h : StartedCut input tick cut) :
    let e : ℤ := input.east_amount.val
    (cut.amounts.lower_left.val : ℤ) = HangingFaceFlux.WordLattice.guardLast e 0 ∧
      (cut.amounts.lower_right.val : ℤ) = HangingFaceFlux.WordLattice.guardLast e 1 ∧
      (cut.amounts.upper_right.val : ℤ) = HangingFaceFlux.WordLattice.guardLast e 2 ∧
      (cut.amounts.upper_left.val : ℤ) = HangingFaceFlux.WordLattice.guardLast e 3 := by
  intro e
  simp only [HangingFaceFlux.WordLattice.guardLast_eq, e, h.quarter, h.lowerRight, h.upperRight,
    h.upperLeft]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> split_ifs <;> omega

/-- The installed five-cell inventory includes exactly the original two masses and stock. -/
theorem StartedCut.inventory {input : episode.Rt0EpisodeInput} {tick : U32}
    {cut : episode.Rt0EpisodeCut} (h : StartedCut input tick cut) :
    cut.amounts.coarse.val + cut.amounts.lower_left.val + cut.amounts.lower_right.val +
      cut.amounts.upper_right.val + cut.amounts.upper_left.val + cut.stock.val =
      input.west_amount.val + input.east_amount.val + input.stock.val := by
  have children := h.children
  rw [h.west, h.stock]
  omega

/-- The three tests that precede the first inspection of the supplied threshold. -/
def CutReadyForThreshold (input : episode.Rt0EpisodeInput) : Prop :=
  input.guard.lower.val ≤ input.guard.upper.val ∧ 0 < input.stock.val ∧
    input.east_amount.val / 4 < input.guard.lower.val

/-- Cut refusal conditions in native check order. A singleton band is ordered. -/
inductive CutRefusal (input : episode.Rt0EpisodeInput) : episode.Rt0StartError → Prop where
  | invalidGuard (reversed : input.guard.upper.val < input.guard.lower.val) :
      CutRefusal input .InvalidGuard
  | emptyStock (ordered : input.guard.lower.val ≤ input.guard.upper.val)
      (empty : input.stock.val = 0) : CutRefusal input .EmptyStock
  | initiallyOpen (ordered : input.guard.lower.val ≤ input.guard.upper.val)
      (positive : 0 < input.stock.val)
      (openGuard : input.guard.lower.val ≤ input.east_amount.val / 4) :
      CutRefusal input .GuardInitiallyOpen
  | invalidThreshold (ready : CutReadyForThreshold input) (zero : input.threshold.denominator.val = 0) :
      CutRefusal input .InvalidThreshold
  | thresholdOutsideGuard (ready : CutReadyForThreshold input) (positive : 0 < input.threshold.denominator.val)
      (outside : input.threshold.numerator.val < input.guard.lower.val * input.threshold.denominator.val ∨
        input.guard.upper.val * input.threshold.denominator.val < input.threshold.numerator.val) :
      CutRefusal input .ThresholdOutsideGuard

theorem start_cut_spec (input : episode.Rt0EpisodeInput) (tick : U32) :
    episode.start_cut input tick ⦃ out => match out with
      | .Ok cut => StartedCut input tick cut
      | .Err reason => CutRefusal input reason ⦄ := by
  unfold episode.start_cut
  split
  · exact .invalidGuard (by scalar_tac)
  split
  · exact .emptyStock (by scalar_tac) (by scalar_tac)
  step as ⟨q, hq⟩
  split
  · exact .initiallyOpen (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have ready : CutReadyForThreshold input := ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
  split
  · exact .invalidThreshold ready (by scalar_tac)
  have positive : 0 < input.threshold.denominator.val := by scalar_tac
  step with threshold_fits_spec as ⟨fits, testBand⟩
  cases fits with
  | true =>
    have inBand : ThresholdInBand input.threshold input.guard := ⟨positive, testBand.mp rfl⟩
    simp only [↓reduceIte]
    step as ⟨r, hr⟩
    have room : q.val + 1 ≤ U32.max := by scalar_tac
    have small : r.val < 4 := by scalar_tac
    have nextSpec (k : U32) : (if r ≥ k then q + 1#u32 else ok q) ⦃ w =>
        w.val =
          input.east_amount.val / 4 + if k.val ≤ input.east_amount.val % 4 then 1 else 0 ⦄ := by
      split
      · step as ⟨w, hw⟩
        rw [hw, hq, if_pos (by scalar_tac)]
      · simp only [WP.spec_ok]
        rw [hq, if_neg (by scalar_tac)]
        rfl
    step with nextSpec 1#u32 as ⟨lowerRight, hLowerRight⟩
    step with nextSpec 2#u32 as ⟨upperRight, hUpperRight⟩
    split
    · step as ⟨upperLeft, hUpperLeft⟩
      refine ⟨rfl, rfl, hq, hLowerRight, hUpperRight, ?_, rfl, by scalar_tac, by scalar_tac,
        by scalar_tac, inBand⟩
      rw [hUpperLeft, hq, if_pos (by scalar_tac)]
    · refine ⟨rfl, rfl, hq, hLowerRight, hUpperRight, ?_, rfl, by scalar_tac, by scalar_tac,
        by scalar_tac, inBand⟩
      rw [hq, if_neg (by scalar_tac), Nat.add_zero]
  | false =>
    apply CutRefusal.thresholdOutsideGuard ready positive
    have outside := mt testBand.mpr Bool.false_ne_true
    unfold ThresholdBounds at outside
    omega

/-- The generated cut refuses exactly the first failed check. A guard initially at
its lower endpoint is already open. -/
theorem start_cut_refusal_iff (input : episode.Rt0EpisodeInput) (tick : U32)
    (reason : episode.Rt0StartError) :
    episode.start_cut input tick = ok (.Err reason) ↔ CutRefusal input reason := by
  obtain ⟨result, call, spec⟩ := spec_imp_exists (start_cut_spec input tick)
  rw [call]
  cases result with
  | Err error =>
    constructor
    · intro eq
      cases eq
      exact spec
    · intro other
      have unique {a b} (x : CutRefusal input a) (y : CutRefusal input b) : a = b := by
        cases x <;> cases y <;> first | rfl | (simp only [CutReadyForThreshold] at *; omega)
      rw [unique spec other]
  | Ok cut =>
    constructor
    · intro eq; cases eq
    · intro other
      have h : StartedCut input tick cut := spec
      obtain ⟨_, _, quarter, _, _, _, stockEq, stock, below, ordered, den, endpoints⟩ := h
      rw [stockEq] at stock
      unfold ThresholdBounds at endpoints
      cases other <;> omega

/-- Admission requires the original guard order, positive stock and initial-contact conditions
and a positive-denominator threshold in the closed band. -/
theorem start_cut_accepts_iff (input : episode.Rt0EpisodeInput) (tick : U32) :
    (∃ cut, episode.start_cut input tick = ok (.Ok cut)) ↔
      CutReadyForThreshold input ∧ ThresholdInBand input.threshold input.guard := by
  obtain ⟨result, call, spec⟩ := spec_imp_exists (start_cut_spec input tick)
  rw [call]
  cases result with
  | Ok cut =>
    have h : StartedCut input tick cut := spec
    obtain ⟨_, _, split, _, _, _, stock, pos, below, ordered, band⟩ := h
    rw [stock] at pos
    exact ⟨fun _ => ⟨⟨ordered, pos, by omega⟩, band⟩, fun _ => ⟨_, rfl⟩⟩
  | Err reason =>
    constructor
    · rintro ⟨_, eq⟩; cases eq
    · rintro ⟨⟨ordered, pos, below⟩, den, endpoints⟩
      unfold ThresholdBounds at endpoints
      have failed : CutRefusal input reason := spec
      cases failed <;> omega

def PeriodicParents (i : episode.Rt0EpisodeInput) : Prop :=
  i.west.east.val = i.east.west.val ∧ i.west.west.val = i.east.east.val ∧
  i.west.south.val = i.west.north.val ∧ i.east.south.val = i.east.north.val

def CoarseSourceFits (i : episode.Rt0EpisodeInput) : Prop :=
  -2147483648 ≤ netWord i.west ∧ netWord i.west ≤ 2147483647

def FineSourcesConserve (i : episode.Rt0EpisodeInput) : Prop :=
  i.fine_sources.lower_left.val + i.fine_sources.lower_right.val +
    i.fine_sources.upper_right.val + i.fine_sources.upper_left.val = 4 * netWord i.east

/-- The successful request construction uses the old physical field as target and
derives constraints from the supplied parents and the proposed fine sources. The
target is the native prolongation of the parents, which passed every parent check. -/
structure StartedRequest (input : episode.Rt0EpisodeInput) (r : leaf.Rt0RepairRequest) : Prop where
  candidate : r.candidate = input.candidate
  budget : r.budget = input.budget
  prolonged : episode.prolong_flux input.west input.east = ok (some r.target)
  targetWest : r.target.coarse = input.west
  targetEast : ∀ i j z, (decodePatch r.target).childAt i j z =
    (RT0Repair.decodeFaces input.east).onSquare eastParent z
  periodic : PeriodicData r.data
  lowerLeftSource : r.data.lower_left_source = input.fine_sources.lower_left
  lowerRightSource : r.data.lower_right_source = input.fine_sources.lower_right
  upperRightSource : r.data.upper_right_source = input.fine_sources.upper_right
  upperLeftSource : r.data.upper_left_source = input.fine_sources.upper_left
  coarse : ∀ {p}, AdmitsWords r.data p → p.coarse = input.west
  eastBoundary : ∀ {p}, AdmitsWords r.data p → EastBoundary input.east r.data p
  parents : PeriodicParents input ∧ IntegralMidpoints input.east ∧ CoarseSourceFits input

private theorem faces_equal {a b : leaf.Rt0Faces} (w : a.west.val = b.west.val)
    (s : a.south.val = b.south.val) (n : a.north.val = b.north.val)
    (balance : netWord a = netWord b) : a = b := by
  have e : a.east.val = b.east.val := by unfold netWord at balance; omega
  cases a
  cases b
  congr <;> apply IScalar.eq_of_val_eq <;> assumption

/-- Geometry failures carry each preceding admission and the failed mathematical test. -/
inductive RequestRefusal (i : episode.Rt0EpisodeInput) : episode.Rt0StartError → Prop where
  | nonperiodic (failed : ¬ PeriodicParents i) : RequestRefusal i .NonperiodicParents
  | midpoint (periodic : PeriodicParents i) (failed : ¬ IntegralMidpoints i.east) :
      RequestRefusal i .NonintegralMidpoint
  | coarse (periodic : PeriodicParents i) (midpoints : IntegralMidpoints i.east)
      (failed : ¬ CoarseSourceFits i) : RequestRefusal i .CoarseSourceRange
  | fine (periodic : PeriodicParents i) (midpoints : IntegralMidpoints i.east)
      (fits : CoarseSourceFits i) (failed : ¬ FineSourcesConserve i) :
      RequestRefusal i .NonconservativeSources

private theorem repair_request_cases (input : episode.Rt0EpisodeInput) :
    episode.repair_request input ⦃ out => match out with
      | .Ok r => StartedRequest input r ∧ PeriodicParents input ∧ IntegralMidpoints input.east ∧
          CoarseSourceFits input ∧ FineSourcesConserve input
      | .Err reason => RequestRefusal input reason ⦄ := by
  unfold episode.repair_request
  split
  · exact .nonperiodic (fun ⟨_, _, _, _⟩ => by scalar_tac)
  split
  · exact .nonperiodic (fun ⟨_, _, _, _⟩ => by scalar_tac)
  split
  · exact .nonperiodic (fun ⟨_, _, _, _⟩ => by scalar_tac)
  split
  · exact .nonperiodic (fun ⟨_, _, _, _⟩ => by scalar_tac)
  have period : PeriodicParents input := ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
  obtain ⟨target, prolonged, ht⟩ := spec_imp_exists (prolong_spec input.west input.east)
  rw [prolonged, bind_tc_ok]
  cases target with
  | none => exact .midpoint period ht
  | some target =>
    step with net_spec as ⟨coarse, coarseNet⟩
    split
    · exact .coarse period ht.1 (fun ⟨_, _⟩ => by scalar_tac)
    split
    · exact .coarse period ht.1 (fun ⟨_, _⟩ => by scalar_tac)
    have sourceFits : CoarseSourceFits input := ⟨by scalar_tac, by scalar_tac⟩
    simp only [lift, bind_tc_ok]
    step as ⟨lower, hl⟩
    step as ⟨three, ht₃⟩
    step as ⟨fine, hf⟩
    step with net_spec as ⟨eastNet, he⟩
    unfold netWord at he
    step as ⟨weighted, hw⟩
    split
    · apply RequestRefusal.fine period ht.1 sourceFits
      unfold FineSourcesConserve
      simp only [widen] at hl ht₃ hf
      intro same
      unfold netWord at same
      scalar_tac
    have fits : IScalar.min .I32 ≤ coarse.val ∧ coarse.val ≤ IScalar.max .I32 := by scalar_tac
    have cast := IScalar.cast_inBounds_spec .I32 coarse fits
    simp only [lift, WP.spec_ok] at cast
    obtain ⟨midpoints, retained, axes⟩ := ht
    have conservative : FineSourcesConserve input := by
      unfold FineSourcesConserve netWord
      simp only [widen] at hl ht₃ hf
      scalar_tac
    refine ⟨?_, period, midpoints, sourceFits, conservative⟩
    have westEq {p : leaf.Rt0Patch} (a : AdmitsWords
        ⟨IScalar.cast .I32 coarse, input.fine_sources.lower_left, input.fine_sources.lower_right,
          input.fine_sources.upper_right, input.fine_sources.upper_left, input.west.west,
          input.west.south, input.west.north, input.east.east, input.east.east, input.east.south,
          input.east.south, input.east.north, input.east.north⟩ p) : p.coarse = input.west :=
      faces_equal a.coarse_west a.coarse_south a.coarse_north
        (a.coarse_source.trans (cast.trans coarseNet))
    refine ⟨rfl, rfl, prolonged, retained, ?_, ?_, rfl, rfl, rfl, rfl, westEq, ?_,
      ⟨period, midpoints, sourceFits⟩⟩
    · intro i j z
      exact prolongation_physical _ _ i j z (axes i j).1 (axes i j).2
    · constructor <;> scalar_tac
    · intro p a
      constructor <;> first | rfl | rw [westEq a]; scalar_tac

/-- The four request-building errors are mutually exclusive and exhaustive for
rejected geometry. The divisibility tests apply to signed endpoint sums. -/
theorem repair_request_refusal_iff (input : episode.Rt0EpisodeInput) (reason : episode.Rt0StartError) :
    episode.repair_request input = ok (.Err reason) ↔ RequestRefusal input reason := by
  obtain ⟨result, call, spec⟩ := spec_imp_exists (repair_request_cases input)
  rw [call]
  cases result with
  | Err error =>
    constructor
    · intro eq; cases eq; exact spec
    · intro other
      have unique {a b} (x : RequestRefusal input a) (y : RequestRefusal input b) : a = b := by
        cases x <;> cases y <;> first | rfl | contradiction
      rw [unique spec other]
  | Ok r =>
    constructor
    · intro eq; cases eq
    · intro failed
      obtain ⟨_, _, _, _, _⟩ := spec
      cases failed <;> contradiction

theorem repair_request_spec (input : episode.Rt0EpisodeInput) :
    episode.repair_request input ⦃ out => match out with
      | .Ok r => StartedRequest input r
      | .Err reason => RequestRefusal input reason ⦄ := by
  apply WP.spec_mono (repair_request_cases input)
  intro out h
  cases out <;> first | exact h.1 | exact h

/-- The episode produced by one native remesh carries the input's guard and stock,
the given clock, a paid remesh, and the certificate for this very request. -/
structure Opened (input : episode.Rt0EpisodeInput) (tick : U32) (work : episode.Rt0Work)
    (live : episode.Rt0Episode) : Prop where
  cut : StartedCut input tick live.state.cut
  guard : live.state.guard = input.guard
  threshold : live.state.threshold = input.threshold
  limit : live.state.work.limit = work.limit
  paid : live.state.work.remaining.val + 1 = work.remaining.val
  request : StartedRequest input live.state.repair.request
  checked : leaf.verify_rt0_repair live.state.repair.request = ok (.Ok live.state.repair)
  admitted : AdmitsWords live.state.repair.request.data live.state.repair.request.candidate
  physical : RT0Schedule.PhysicalAdmits (decodeData live.state.repair.request.data)
    (decodePatch live.state.repair.request.candidate)
  weak : RT0Weak.WeakFeasible (decodeData live.state.repair.request.data)
    (RT0Repair.patchField live.state.repair.request.candidate)
  mismatch : (live.state.repair.squared_mismatch_numerator.val : ℝ) / RT0Repair.squaredDenominator =
    ‖RT0Repair.patchField live.state.repair.request.target -
      RT0Repair.patchField live.state.repair.request.candidate‖ ^ 2
  budget : RT0Repair.MeetsBudget live.state.repair.request

/-- Startup opens with the whole limit available. -/
abbrev startWork (input : episode.Rt0EpisodeInput) : episode.Rt0Work :=
  ⟨input.work_limit, input.work_limit⟩

/-- Startup is the shared remesh at tick zero with the whole limit. -/
theorem start_eq_open (input : episode.Rt0EpisodeInput) :
    episode.start_rt0_episode input = episode.open_window input 0#u32 (startWork input) := rfl

/-- The episode produced by the native start call carries the original guard and
stock, a paid remesh, and the certificate for this very request. -/
abbrev Started (input : episode.Rt0EpisodeInput) (live : episode.Rt0Episode) : Prop :=
  Opened input 0#u32 (startWork input) live

/-- The stored words denote a valid threshold in the installed guard. -/
theorem Opened.threshold_in_band {input tick work live} (h : Opened input tick work live) :
    ThresholdInBand live.state.threshold live.state.guard := by
  simpa only [h.threshold, h.guard] using h.cut.inBand

theorem Started.threshold_in_band {input live} (h : Started input live) :
    ThresholdInBand live.state.threshold live.state.guard :=
  Opened.threshold_in_band h

/-- The first native stage that refused. Later stages carry the successful calls
that preceded them, so the origin of the reported reason is determined. -/
inductive OpenCause (input : episode.Rt0EpisodeInput) (tick : U32) (work : episode.Rt0Work) :
    episode.Rt0StartError → Prop where
  | exhausted (empty : work.remaining.val = 0) : OpenCause input tick work .WorkExhausted
  | cut {reason} (positive : 0 < work.remaining.val)
      (call : episode.start_cut input tick = ok (.Err reason)) (failed : CutRefusal input reason) :
      OpenCause input tick work reason
  | geometry {cut reason} (positive : 0 < work.remaining.val)
      (cutCall : episode.start_cut input tick = ok (.Ok cut))
      (call : episode.repair_request input = ok (.Err reason)) (failed : RequestRefusal input reason) :
      OpenCause input tick work reason
  | repair {cut r error} (positive : 0 < work.remaining.val)
      (cutCall : episode.start_cut input tick = ok (.Ok cut))
      (requestCall : episode.repair_request input = ok (.Ok r)) (source : StartedRequest input r)
      (call : leaf.verify_rt0_repair r = ok (.Err error)) (failed : RT0Repair.RefusalMatches r error) :
      OpenCause input tick work (.Repair error)

abbrev StartupCause (input : episode.Rt0EpisodeInput) : episode.Rt0StartError → Prop :=
  OpenCause input 0#u32 (startWork input)

/-- An exhausted attempt is free. Every attempt that reaches a cut, geometry or
verifier failure returns the ledger with one fewer available credit. -/
structure OpenRefused (input : episode.Rt0EpisodeInput) (tick : U32) (work : episode.Rt0Work)
    (refusal : episode.Rt0StartRefusal) : Prop where
  limit : refusal.work.limit = work.limit
  remaining : refusal.work.remaining.val = work.remaining.val - 1
  cause : OpenCause input tick work refusal.reason

abbrev StartRefused (input : episode.Rt0EpisodeInput) : episode.Rt0StartRefusal → Prop :=
  OpenRefused input 0#u32 (startWork input)

/-- The shared remesh returns on every input, ledger, and clock. -/
theorem open_window_spec (input : episode.Rt0EpisodeInput) (tick : U32) (work : episode.Rt0Work) :
    episode.open_window input tick work ⦃ out => match out with
      | .Ok live => Opened input tick work live
      | .Err refusal => OpenRefused input tick work refusal ⦄ := by
  unfold episode.open_window
  split
  · exact ⟨rfl, by scalar_tac, .exhausted (by scalar_tac)⟩
  step as ⟨rest, hw⟩
  have positive : 0 < work.remaining.val := by scalar_tac
  obtain ⟨cut, cutCall, hc⟩ := spec_imp_exists (start_cut_spec input tick)
  rw [cutCall, bind_tc_ok]
  cases cut with
  | Err reason => exact ⟨rfl, hw, .cut positive cutCall hc⟩
  | Ok cut =>
    obtain ⟨r, requestCall, hr⟩ := spec_imp_exists (repair_request_spec input)
    simp only at hc ⊢
    rw [requestCall, bind_tc_ok]
    cases r with
    | Err reason => exact ⟨rfl, hw, .geometry positive cutCall requestCall hr⟩
    | Ok r =>
      obtain ⟨out, call, certSpec⟩ := spec_imp_exists (RT0Repair.verify_physical_spec r)
      simp only at hc hr ⊢
      rw [call, bind_tc_ok]
      cases out with
      | Err error => exact ⟨rfl, hw, .repair positive cutCall requestCall hr call certSpec⟩
      | Ok cert =>
        obtain ⟨same, physical, weak, mismatch, budget⟩ := certSpec
        have admitted := (RT0Repair.admission_iff _ _).mpr physical
        constructor
        · exact hc
        · rfl
        · rfl
        · rfl
        · dsimp; scalar_tac
        all_goals dsimp only
        all_goals rw [same]
        all_goals assumption

/-- A successful shared remesh establishes every opening invariant from its inputs. -/
theorem opened_sound {input : episode.Rt0EpisodeInput} {tick : U32} {work : episode.Rt0Work}
    {live : episode.Rt0Episode} (returned : episode.open_window input tick work = ok (.Ok live)) :
    Opened input tick work live := by
  have h := open_window_spec input tick work
  simpa only [returned, WP.spec_ok] using h

/-- A refused shared remesh retains its exact reason, provenance and work. -/
theorem open_refusal_sound {input : episode.Rt0EpisodeInput} {tick : U32} {work : episode.Rt0Work}
    {refusal : episode.Rt0StartRefusal}
    (returned : episode.open_window input tick work = ok (.Err refusal)) :
    OpenRefused input tick work refusal := by
  have h := open_window_spec input tick work
  simpa only [returned, WP.spec_ok] using h

/-- A successful shared remesh built its certificate from the request that `repair_request`
returns on its input. -/
theorem opened_request {input : episode.Rt0EpisodeInput} {tick : U32} {work : episode.Rt0Work}
    {live : episode.Rt0Episode} (returned : episode.open_window input tick work = ok (.Ok live)) :
    episode.repair_request input = ok (.Ok live.state.repair.request) := by
  have nonzero : work.remaining ≠ 0#u16 := by
    intro empty
    rw [episode.open_window, if_pos empty] at returned
    cases returned
  obtain ⟨rest, paid, _⟩ := spec_imp_exists
    (U16.sub_spec (x := work.remaining) (y := 1#u16) (by scalar_tac))
  obtain ⟨cut, cutCall, _⟩ := spec_imp_exists (start_cut_spec input tick)
  obtain ⟨r, requestCall, _⟩ := spec_imp_exists (repair_request_spec input)
  rw [episode.open_window, if_neg nonzero, paid, bind_tc_ok, cutCall, bind_tc_ok] at returned
  cases cut with
  | Err _ => cases returned
  | Ok cut =>
    simp only [requestCall, bind_tc_ok] at returned
    cases r with
    | Err _ => cases returned
    | Ok r =>
      obtain ⟨out, call, certSpec⟩ := spec_imp_exists (RT0Repair.verify_physical_spec r)
      simp only [call, bind_tc_ok] at returned
      cases out with
      | Err _ => cases returned
      | Ok cert =>
        cases returned
        rw [requestCall, certSpec.1]

/-- On an opened window the west parent net is above the least signed word. The four fine
sources are signed words and sum to `-4 * netWord input.west`. -/
theorem Opened.west_net_lower {input : episode.Rt0EpisodeInput} {tick : U32}
    {work : episode.Rt0Work} {live : episode.Rt0Episode} (h : Opened input tick work live) :
    -2147483647 ≤ netWord input.west := by
  have balance := periodic_amount_rates_sum h.admitted h.request.periodic
  have coarse := h.request.coarse h.admitted
  have a := h.admitted
  rw [coarse] at balance
  have ll := a.lower_left_source
  have lr := a.lower_right_source
  have ur := a.upper_right_source
  have ul := a.upper_left_source
  have b₁ : live.state.repair.request.data.lower_left_source.val ≤ 2147483647 := by scalar_tac
  have b₂ : live.state.repair.request.data.lower_right_source.val ≤ 2147483647 := by scalar_tac
  have b₃ : live.state.repair.request.data.upper_right_source.val ≤ 2147483647 := by scalar_tac
  have b₄ : live.state.repair.request.data.upper_left_source.val ≤ 2147483647 := by scalar_tac
  omega

/-- A successful generated Rust return establishes every startup invariant from its inputs. -/
theorem startup_sound {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (returned : episode.start_rt0_episode input = ok (.Ok live)) : Started input live :=
  opened_sound returned

/-- The complete native startup refusal retains its exact reason, provenance and work. -/
theorem startup_refusal_sound {input : episode.Rt0EpisodeInput} {refusal : episode.Rt0StartRefusal}
    (returned : episode.start_rt0_episode input = ok (.Err refusal)) : StartRefused input refusal :=
  open_refusal_sound returned

private theorem open_cut_refuses {input : episode.Rt0EpisodeInput} {tick : U32}
    {work : episode.Rt0Work} {reason : episode.Rt0StartError}
    (positive : 0 < work.remaining.val) (failed : CutRefusal input reason) :
    ∃ refusal, episode.open_window input tick work = ok (.Err refusal) ∧ refusal.reason = reason := by
  have nonzero : work.remaining ≠ 0#u16 := by scalar_tac
  obtain ⟨rest, paid, _⟩ := spec_imp_exists
    (U16.sub_spec (x := work.remaining) (y := 1#u16) (by scalar_tac))
  rw [episode.open_window, if_neg nonzero, paid, bind_tc_ok,
    (start_cut_refusal_iff _ _ _).mpr failed, bind_tc_ok]
  exact ⟨_, rfl, rfl⟩

private theorem startup_cut_refuses {input : episode.Rt0EpisodeInput} {reason : episode.Rt0StartError}
    (positive : 0 < input.work_limit.val) (failed : CutRefusal input reason) :
    ∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧ refusal.reason = reason :=
  open_cut_refuses (tick := 0#u32) (work := startWork input) positive failed

/-- Refusal precedence of the shared remesh. The reason is that of the first failing check
in the order credit, then the cut checks of `CutRefusal` (guard order, stock, initial
contact, threshold denominator, threshold band), then the request checks of `RequestRefusal`
(periodic parents, midpoints, coarse source, fine sources), then the verifier. Each later
stage of `OpenCause` carries the success of every earlier one. -/
theorem open_refusal_iff (input : episode.Rt0EpisodeInput) (tick : U32) (work : episode.Rt0Work)
    (reason : episode.Rt0StartError) :
    (∃ refusal, episode.open_window input tick work = ok (.Err refusal) ∧ refusal.reason = reason) ↔
      OpenCause input tick work reason := by
  constructor
  · rintro ⟨refusal, returned, rfl⟩
    exact (open_refusal_sound returned).cause
  · intro cause
    cases cause with
    | exhausted empty =>
      have zero : work.remaining = 0#u16 := by scalar_tac
      rw [episode.open_window, if_pos zero]
      exact ⟨_, rfl, rfl⟩
    | cut positive call =>
      have nonzero : work.remaining ≠ 0#u16 := by scalar_tac
      obtain ⟨rest, paid, _⟩ := spec_imp_exists
        (U16.sub_spec (x := work.remaining) (y := 1#u16) (by scalar_tac))
      rw [episode.open_window, if_neg nonzero, paid, bind_tc_ok, call, bind_tc_ok]
      exact ⟨_, rfl, rfl⟩
    | geometry positive cutCall call =>
      have nonzero : work.remaining ≠ 0#u16 := by scalar_tac
      obtain ⟨rest, paid, _⟩ := spec_imp_exists
        (U16.sub_spec (x := work.remaining) (y := 1#u16) (by scalar_tac))
      simp only [episode.open_window, if_neg nonzero, paid, bind_tc_ok, cutCall, call]
      exact ⟨_, rfl, rfl⟩
    | repair positive cutCall requestCall _ call =>
      have nonzero : work.remaining ≠ 0#u16 := by scalar_tac
      obtain ⟨rest, paid, _⟩ := spec_imp_exists
        (U16.sub_spec (x := work.remaining) (y := 1#u16) (by scalar_tac))
      simp only [episode.open_window, if_neg nonzero, paid, bind_tc_ok, cutCall, requestCall, call]
      exact ⟨_, rfl, rfl⟩

/-- The startup instance of `open_refusal_iff`. -/
theorem startup_refusal_iff (input : episode.Rt0EpisodeInput) (reason : episode.Rt0StartError) :
    (∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧ refusal.reason = reason) ↔
      StartupCause input reason :=
  open_refusal_iff input 0#u32 (startWork input) reason

/-- A paid invalid-band refusal occurs precisely for a strictly reversed band. -/
theorem startup_invalid_guard_iff (input : episode.Rt0EpisodeInput) :
    (∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧
      refusal.reason = .InvalidGuard) ↔ 0 < input.work_limit.val ∧
        input.guard.upper.val < input.guard.lower.val := by
  constructor
  · rintro ⟨refusal, returned, reason⟩
    have cause := (startup_refusal_sound returned).cause
    rw [reason] at cause
    cases cause with
    | cut paid _ failed => cases failed with | invalidGuard reversed => exact ⟨paid, reversed⟩
    | geometry _ _ _ failed => cases failed
  · rintro ⟨paid, reversed⟩
    exact startup_cut_refuses paid (.invalidGuard reversed)

/-- Equality at the guard's lower endpoint is already open. This includes an
exactly equal lower and upper threshold for a singleton band. -/
theorem startup_initially_open_iff (input : episode.Rt0EpisodeInput) :
    (∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧
      refusal.reason = .GuardInitiallyOpen) ↔ 0 < input.work_limit.val ∧
        input.guard.lower.val ≤ input.guard.upper.val ∧ 0 < input.stock.val ∧
        input.guard.lower.val ≤ input.east_amount.val / 4 := by
  constructor
  · rintro ⟨refusal, returned, reason⟩
    have cause := (startup_refusal_sound returned).cause
    rw [reason] at cause
    cases cause with
    | cut paid _ failed =>
      cases failed with
      | initiallyOpen ordered stock contact => exact ⟨paid, ordered, stock, contact⟩
    | geometry _ _ _ failed => cases failed
  · rintro ⟨paid, ordered, stock, contact⟩
    exact startup_cut_refuses paid (.initiallyOpen ordered stock contact)

/-- When the lower-left quarter equals the band's lower word, the public startup returns the
guard-open reason and retains exactly the one attempted remesh in its work ledger. The test
reads the band, not the threshold. -/
theorem startup_initial_contact (input : episode.Rt0EpisodeInput)
    (paid : 0 < input.work_limit.val) (ordered : input.guard.lower.val ≤ input.guard.upper.val)
    (stock : 0 < input.stock.val)
    (contact : input.east_amount.val / 4 = input.guard.lower.val) :
    ∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧
      refusal.reason = .GuardInitiallyOpen ∧ refusal.work.limit = input.work_limit ∧
      refusal.work.remaining.val + 1 = input.work_limit.val := by
  obtain ⟨refusal, returned, reason⟩ := (startup_initially_open_iff input).mpr
    ⟨paid, ordered, stock, contact.ge⟩
  obtain ⟨limit, remaining, _⟩ := startup_refusal_sound returned
  simp only at remaining
  exact ⟨refusal, returned, reason, limit, by omega⟩

/-- The public start reaches denominator validation after all three prior cut checks. -/
theorem startup_invalid_threshold_iff (input : episode.Rt0EpisodeInput) :
    (∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧
      refusal.reason = .InvalidThreshold) ↔ 0 < input.work_limit.val ∧
        CutReadyForThreshold input ∧ input.threshold.denominator.val = 0 := by
  constructor
  · rintro ⟨refusal, returned, reason⟩
    have cause := (startup_refusal_sound returned).cause
    rw [reason] at cause
    cases cause with
    | cut paid _ failed => cases failed with | invalidThreshold ready zero => exact ⟨paid, ready, zero⟩
    | geometry _ _ _ failed => cases failed
  · rintro ⟨paid, ready, zero⟩
    exact startup_cut_refuses paid (.invalidThreshold ready zero)

/-- With a valid denominator the public start rejects a threshold strictly outside
either endpoint, after the original cut checks have passed. -/
theorem startup_threshold_outside_guard_iff (input : episode.Rt0EpisodeInput) :
    (∃ refusal, episode.start_rt0_episode input = ok (.Err refusal) ∧
      refusal.reason = .ThresholdOutsideGuard) ↔ 0 < input.work_limit.val ∧
        CutReadyForThreshold input ∧ 0 < input.threshold.denominator.val ∧
        (input.threshold.numerator.val < input.guard.lower.val * input.threshold.denominator.val ∨
         input.guard.upper.val * input.threshold.denominator.val < input.threshold.numerator.val) := by
  constructor
  · rintro ⟨refusal, returned, reason⟩
    have cause := (startup_refusal_sound returned).cause
    rw [reason] at cause
    cases cause with
    | cut paid _ failed =>
      cases failed with
      | thresholdOutsideGuard ready den outside => exact ⟨paid, ready, den, outside⟩
    | geometry _ _ _ failed => cases failed
  · rintro ⟨paid, ready, den, outside⟩
    exact startup_cut_refuses paid (.thresholdOutsideGuard ready den outside)

end Navier.HangingFaceFluxSource.RT0Episode
