import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist

/-!
# A donor, a receiver, and two irreversible guard firings

Each parcel has one persistent identity, a natural amount, a donor release
tick, and a receiver arrival tick. At a receiver tick all simultaneous
arrivals go to the previously open outlet before the valve and alarm are
tested, in that order. The donor returns an accepted or backdated decision
and its owner. Receiver refusals report the tick and, for insufficient
commit credit, the required parcel count.

The model starts from positive masses, causal times and ordered positive
thresholds. The Rust example admits two slots with 16-bit ticks, positive
32-bit masses, 64-bit guards satisfying `alarm ≤ total`, and 32-bit work.
Its grant succeeds only when the updated work fits in 32 bits. Here
`Owner.grant` denotes the successful natural-number addition. The
upper guard bound enters the completion result through threshold
reachability. `two_parcel_word_bounds` bounds physical stocks and the first
firing tick under the stated word bounds. Source-level Rust refinement and
the checked admission and grant error interfaces are separate obligations.
-/

namespace Navier.TimedTransfer

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def cumulative (mass time : ι → ℕ) (cut : ℕ) : ℕ :=
  ∑ i, if time i ≤ cut then mass i else 0

def batchMass (mass time : ι → ℕ) (tick : ℕ) : ℕ :=
  ∑ i, if time i = tick then mass i else 0

/-- The mass of the same named parcels which fall on opposite sides of the
two inclusive cuts. Both schedules share the complete domain and mass map. -/
def crossed (mass a b : ι → ℕ) (s t : ℕ) : ℕ :=
  ∑ i, if (a i ≤ s ↔ b i ≤ t) then 0 else mass i

structure First (f : ℕ → ℕ) (threshold tick : ℕ) : Prop where
  hit : threshold ≤ f tick
  earlier : ∀ j < tick, f j < threshold

theorem cumulative_add_lag (mass a b : ι → ℕ) (δ t : ℕ)
    (lag : ∀ i, 0 < mass i → b i ≤ a i + δ) :
    cumulative mass a t ≤ cumulative mass b (t + δ) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : mass i = 0
  · simp [hz]
  by_cases hi : a i ≤ t
  · have bound := lag i (Nat.pos_of_ne_zero hz)
    simp [hi, show b i ≤ t + δ by omega]
  · simp [hi]

/-- Matching positive parcels within `δ` ticks controls the first hit of
each attained positive cumulative threshold, including jumps and plateaus. -/
theorem first_lag (mass a b : ι → ℕ) {δ θ s t : ℕ}
    (lag : ∀ i, 0 < mass i → Nat.dist (a i) (b i) ≤ δ)
    (l : First (cumulative mass a) θ s) (r : First (cumulative mass b) θ t) :
    Nat.dist s t ≤ δ := by
  have ab := cumulative_add_lag mass a b δ s fun i hi => by
    have h := lag i hi
    unfold Nat.dist at h
    omega
  have ba := cumulative_add_lag mass b a δ t fun i hi => by
    have h := lag i hi
    unfold Nat.dist at h
    omega
  have hl : t ≤ s + δ := le_of_not_gt fun h => (r.earlier _ h).not_ge (l.hit.trans ab)
  have hr : s ≤ t + δ := le_of_not_gt fun h => (l.earlier _ h).not_ge (r.hit.trans ba)
  unfold Nat.dist
  omega

private theorem one_sided_cut (mass a b : ι → ℕ) (s t : ℕ) :
    cumulative mass a s ≤ cumulative mass b t + crossed mass a b s t := by
  unfold cumulative crossed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : a i ≤ s <;> by_cases hj : b i ≤ t <;> simp [hi,hj]

theorem cut_error (mass a b : ι → ℕ) (s t : ℕ) :
    Nat.dist (cumulative mass a s) (cumulative mass b t) ≤ crossed mass a b s t := by
  have l := one_sided_cut mass a b s t
  have r := one_sided_cut mass b a t s
  have symm : crossed mass b a t s = crossed mass a b s t := by
    unfold crossed
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i ≤ s <;> by_cases hj : b i ≤ t <;> simp [hi,hj]
  rw [symm] at r
  unfold Nat.dist
  omega

/-- With separately identified parcels this is an equality, even when
opposite crossings cancel in the unlabelled old-outlet total. -/
theorem tagged_cut_exact (mass a b : ι → ℕ) (s t : ℕ) :
    (∑ i, Nat.dist (if a i ≤ s then mass i else 0) (if b i ≤ t then mass i else 0)) =
      crossed mass a b s t := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i ≤ s <;> by_cases hj : b i ≤ t <;> simp [hi,hj,Nat.dist]

theorem outlet_pair_error {x y total : ℕ} (hx : x ≤ total) (hy : y ≤ total) :
    Nat.dist x y + Nat.dist (total - x) (total - y) = 2 * Nat.dist x y := by
  unfold Nat.dist
  omega

/-- The immutable common index type is the material identity. `mass` and
the two time maps are fixed at the start of an episode. -/
structure Manifest (ι : Type*) where
  mass : ι → ℕ
  positive : ∀ i, 0 < mass i
  release : ι → ℕ
  arrival : ι → ℕ
  causal : ∀ i, release i ≤ arrival i

structure Gates where
  valve : ℕ
  alarm : ℕ
  positive : 0 < valve
  ordered : valve < alarm

inductive Event where | valve | alarm
  deriving DecidableEq, Repr

/-- Once the valve fires, its entire batch is in the old outlet, and the
amount there freezes. An alarm on that amount can fire at that commit only. -/
inductive Trace where
  | waiting
  | valve (tick kept : ℕ)
  | valveAlarm (tick kept : ℕ)
  deriving DecidableEq, Repr

def Trace.word : Trace → List (Event × ℕ)
  | .waiting => []
  | .valve t _ => [(.valve,t)]
  | .valveAlarm t _ => [(.valve,t),(.alarm,t)]

def Trace.test (g : Gates) (tick arrived : ℕ) : Trace → Trace
  | .waiting => if arrived < g.valve then .waiting else
      if arrived < g.alarm then .valve tick arrived else .valveAlarm tick arrived
  | .valve t k => .valve t k
  | .valveAlarm t k => .valveAlarm t k

def Trace.kept (tr : Trace) (arrived : ℕ) : ℕ :=
  match tr with
  | .waiting => arrived
  | .valve _ k | .valveAlarm _ k => k

inductive Place where | donor | escrow | oldOutlet | newOutlet
  deriving DecidableEq, Repr

/-- A closed watermark includes every parcel at its timestamp. `none` is
strictly before the first tick, including a possible tick-zero batch. -/
def through (clock : Option ℕ) (tick : ℕ) : Bool :=
  clock.any fun last => decide (tick ≤ last)

def after (clock : Option ℕ) (tick : ℕ) : Bool :=
  clock.all fun last => decide (last < tick)

/-- The donor accepts a repeated watermark. The receiver selects a strictly
later batch with `after`. Both clocks can start at tick zero. -/
def dispatchAllowed (clock : Option ℕ) (tick : ℕ) : Bool :=
  clock.all fun last => decide (last ≤ tick)

structure Checkpoint where
  donorClock : Option ℕ
  receiverClock : Option ℕ
  arrived : ℕ
  events : Trace
  deriving DecidableEq, Repr

def Checkpoint.start : Checkpoint := ⟨none,none,0,.waiting⟩

def Checkpoint.oldOutlet (p : Checkpoint) := p.events.kept p.arrived
def Checkpoint.newOutlet (p : Checkpoint) := p.arrived - p.oldOutlet

/-- Actual outstanding identities can be read from the retained manifest
and the two closed watermarks. The receiver's first firing decides routing. -/
def place (m : Manifest ι) (p : Checkpoint) (i : ι) : Place :=
  if through p.receiverClock (m.arrival i) then
    match p.events with
    | .waiting => .oldOutlet
    | .valve k _ | .valveAlarm k _ => if m.arrival i ≤ k then .oldOutlet else .newOutlet
  else if through p.donorClock (m.release i) then .escrow else .donor

def amountAt (m : Manifest ι) (p : Checkpoint) (k : Place) : ℕ :=
  ∑ i, if place m p i = k then m.mass i else 0

theorem conservation (m : Manifest ι) (p : Checkpoint) :
    amountAt m p .donor + amountAt m p .escrow + amountAt m p .oldOutlet +
      amountAt m p .newOutlet = ∑ i, m.mass i := by
  simp only [amountAt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases place m p i <;> simp

inductive Request where
  | send (tick : ℕ)
  | receive (tick : ℕ)
  deriving DecidableEq, Repr

/-- A finite manifest proves completeness of a batch. Every earlier tick
must already be sealed and the selected tick must contain a parcel. -/
def nextBatch (time : ι → ℕ) (clock : Option ℕ) (tick : ℕ) : Prop :=
  after clock tick = true ∧ (∃ i, time i = tick) ∧
    ∀ i, time i < tick → through clock (time i) = true

def ready (m : Manifest ι) (p : Checkpoint) : Request → Prop
  | .send tick => dispatchAllowed p.donorClock tick = true
  | .receive tick => nextBatch m.arrival p.receiverClock tick ∧
      ∀ i, m.arrival i = tick → through p.donorClock (m.release i) = true

instance (time : ι → ℕ) (clock : Option ℕ) (tick : ℕ) : Decidable (nextBatch time clock tick) := by
  unfold nextBatch
  infer_instance

instance (m : Manifest ι) (p : Checkpoint) (r : Request) : Decidable (ready m p r) := by
  cases r <;> unfold ready <;> infer_instance

def install (m : Manifest ι) (g : Gates) (p : Checkpoint) : Request → Checkpoint
  | .send t => { p with donorClock := some t }
  | .receive t =>
    let allArrived := p.arrived + batchMass m.mass m.arrival t
    { p with receiverClock := some t, arrived := allArrived, events := p.events.test g t allArrived }

theorem receive_routes_whole_batch (m : Manifest ι) (g : Gates) (p : Checkpoint) (tick : ℕ)
    (openValve : p.events = .waiting) :
    (install m g p (.receive tick)).oldOutlet = p.arrived + batchMass m.mass m.arrival tick := by
  simp only [install, Checkpoint.oldOutlet, openValve, Trace.test]
  split_ifs <;> rfl

theorem receive_freezes_old (m : Manifest ι) (g : Gates) (p : Checkpoint) (tick : ℕ)
    (closed : p.events ≠ .waiting) :
    (install m g p (.receive tick)).oldOutlet = p.oldOutlet ∧
    (install m g p (.receive tick)).events.word = p.events.word := by
  cases h : p.events <;> simp_all [install, Checkpoint.oldOutlet, Trace.test, Trace.kept]

def clockMass (mass time : ι → ℕ) (clock : Option ℕ) : ℕ :=
  ∑ i, if through clock (time i) then mass i else 0

private theorem through_before {clock : Option ℕ} {s t : ℕ}
    (later : after clock t = true) (covered : through clock s = true) : s < t := by
  cases clock with
  | none => simp [through] at covered
  | some k => simp [through,after] at covered later; omega

private theorem through_dispatch {clock : Option ℕ} {s t : ℕ}
    (allowed : dispatchAllowed clock t = true) (covered : through clock s = true) : s ≤ t := by
  cases clock with
  | none => simp [through] at covered
  | some k => simp [through,dispatchAllowed] at covered allowed; omega

private theorem through_of_le {clock : Option ℕ} {s t : ℕ}
    (clockCovers : through clock t = true) (le : s ≤ t) : through clock s = true := by
  cases clock with
  | none => simp [through] at clockCovers
  | some k => simp [through] at clockCovers ⊢; omega

private theorem batch_cache (mass time : ι → ℕ) {clock : Option ℕ} {t : ℕ}
    (next : nextBatch time clock t) :
    clockMass mass time clock + batchMass mass time t = cumulative mass time t := by
  unfold clockMass batchMass cumulative
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases earlier : time i < t
  · simp [next.2.2 i earlier, Nat.ne_of_lt earlier, earlier.le]
  · have notCovered : through clock (time i) = false :=
      Bool.eq_false_iff.mpr fun h => earlier (through_before next.1 h)
    by_cases equal : time i = t
    · rw [if_neg (by simp [notCovered] : ¬ through clock (time i) = true)]
      simp [equal]
    · simp [notCovered,equal,show ¬ time i ≤ t by omega]

private theorem prior_mass_le (mass time : ι → ℕ) {clock : Option ℕ} {s t : ℕ}
    (next : nextBatch time clock t) (earlier : s < t) :
    cumulative mass time s ≤ clockMass mass time clock := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : time i ≤ s
  · simp [hi,next.2.2 i (lt_of_le_of_lt hi earlier)]
  · simp [hi]

private theorem clockMass_some (mass time : ι → ℕ) (t : ℕ) :
    clockMass mass time (some t) = cumulative mass time t := by simp [clockMass,cumulative,through]

/-- Mathematical meaning attached to the returned checkpoint. A first firing
records a real inclusive prefix of this particular parcel manifest. -/
def Trace.evidence (m : Manifest ι) (g : Gates) (p : Checkpoint) : Prop :=
  match p.events with
  | .waiting => p.arrived < g.valve
  | .valve t k => through p.receiverClock t = true ∧
      First (cumulative m.mass m.arrival) g.valve t ∧ k = cumulative m.mass m.arrival t ∧ k < g.alarm
  | .valveAlarm t k => through p.receiverClock t = true ∧
      First (cumulative m.mass m.arrival) g.valve t ∧ k = cumulative m.mass m.arrival t ∧ g.alarm ≤ k

structure Sound (m : Manifest ι) (g : Gates) (p : Checkpoint) : Prop where
  cache : p.arrived = clockMass m.mass m.arrival p.receiverClock
  released : ∀ i, through p.receiverClock (m.arrival i) = true →
    through p.donorClock (m.release i) = true
  chronology : Trace.evidence m g p

theorem sound_start (m : Manifest ι) (g : Gates) : Sound m g .start := by
  refine ⟨by simp [Checkpoint.start,clockMass,through], ?_, g.positive⟩
  simp [Checkpoint.start,through]

theorem Sound.of_ready {m : Manifest ι} {g : Gates} {p : Checkpoint} (ok : Sound m g p)
    {r : Request} (enabled : ready m p r) : Sound m g (install m g p r) := by
  cases r with
  | send tick =>
    refine ⟨ok.cache, fun i hi => ?_, ?_⟩
    · simpa [install,through] using through_dispatch enabled (ok.released i hi)
    · simpa only [Trace.evidence,install] using ok.chronology
  | receive tick =>
    obtain ⟨next, paid⟩ := enabled
    let received := p.arrived + batchMass m.mass m.arrival tick
    have sum : received = cumulative m.mass m.arrival tick :=
      (congrArg (· + batchMass m.mass m.arrival tick) ok.cache).trans (batch_cache _ _ next)
    refine ⟨sum.trans (clockMass_some ..).symm, fun i covered => ?_, ?_⟩
    · have le : m.arrival i ≤ tick := by simpa [install,through] using covered
      rcases lt_or_eq_of_le le with earlier | equal
      · exact ok.released i (next.2.2 i earlier)
      · exact paid i equal
    · have old := ok.chronology
      cases tr : p.events with
      | waiting =>
        have small : p.arrived < g.valve := by simpa [Trace.evidence,tr] using old
        by_cases reaches : received < g.valve
        · change p.arrived + batchMass m.mass m.arrival tick < g.valve at reaches
          simpa only [Trace.evidence,install,tr,Trace.test,if_pos reaches] using reaches
        · have first : First (cumulative m.mass m.arrival) g.valve tick :=
            ⟨sum ▸ Nat.le_of_not_gt reaches, fun j hj =>
              (prior_mass_le _ _ next hj).trans_lt (ok.cache ▸ small)⟩
          have cover : through (some tick) tick = true := by simp [through]
          by_cases alarm : received < g.alarm
          · dsimp only [received] at reaches alarm
            simp only [Trace.evidence,install,tr,Trace.test,if_neg reaches,if_pos alarm]
            exact ⟨cover, first, sum, alarm⟩
          · dsimp only [received] at reaches alarm
            simp only [Trace.evidence,install,tr,Trace.test,if_neg reaches,if_neg alarm]
            exact ⟨cover, first, sum, Nat.le_of_not_gt alarm⟩
      | valve s k =>
        simp only [Trace.evidence,tr] at old
        simp only [Trace.evidence,install,tr,Trace.test]
        exact ⟨by simpa [through] using (through_before next.1 old.1).le, old.2⟩
      | valveAlarm s k =>
        simp only [Trace.evidence,tr] at old
        simp only [Trace.evidence,install,tr,Trace.test]
        exact ⟨by simpa [through] using (through_before next.1 old.1).le, old.2⟩

/-- Pending timestamps come only from the fixed manifest. A donor may still
own parcels at the minimum, so selecting it does not establish readiness. -/
def owedTicks (time : ι → ℕ) (clock : Option ℕ) : Finset ℕ :=
  (Finset.univ.image time).filter (fun t => through clock t = false)

def nextArrival (time : ι → ℕ) (clock : Option ℕ) : Option ℕ :=
  let owed := owedTicks time clock
  if h : owed.Nonempty then some (owed.min' h) else none

theorem nextArrival_spec {time : ι → ℕ} {clock : Option ℕ} {tick : ℕ}
    (chosen : nextArrival time clock = some tick) : nextBatch time clock tick := by
  unfold nextArrival at chosen
  dsimp only at chosen
  split at chosen
  next available =>
    have eq := Option.some.inj chosen
    subst tick
    let owed := owedTicks time clock
    have mem := Finset.min'_mem owed available
    obtain ⟨image, uncovered⟩ := Finset.mem_filter.mp mem
    obtain ⟨i, _, same⟩ := Finset.mem_image.mp image
    refine ⟨?_, ⟨i,same⟩, ?_⟩
    · cases clock with
      | none => rfl
      | some last => simpa [after,through] using uncovered
    · intro j earlier
      apply Bool.eq_true_of_not_eq_false
      intro missing
      have pending : time j ∈ owed :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),missing⟩
      exact (Finset.min'_le owed _ pending).not_gt earlier
  next => simp at chosen

theorem nextArrival_none_iff (time : ι → ℕ) (clock : Option ℕ) :
    nextArrival time clock = none ↔ ∀ i, through clock (time i) = true := by
  unfold nextArrival
  dsimp only
  split
  next nonempty =>
    obtain ⟨t, member⟩ := nonempty
    obtain ⟨image, missing⟩ := Finset.mem_filter.mp member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp image
    simp only [Option.some_ne_none,false_iff]
    exact fun h => Bool.noConfusion (missing.symm.trans (h i))
  next empty =>
    simp only [true_iff]
    intro i
    apply Bool.eq_true_of_not_eq_false
    intro missing
    exact empty ⟨time i,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),missing⟩⟩

def sealedBatch (m : Manifest ι) (p : Checkpoint) (tick : ℕ) : Prop :=
  ∀ i, m.arrival i = tick → through p.donorClock (m.release i) = true

instance (m : Manifest ι) (p : Checkpoint) (tick : ℕ) : Decidable (sealedBatch m p tick) := by
  unfold sealedBatch
  infer_instance

/-- At the next outstanding timestamp, checking the donor watermark is
equivalent to inspecting the unique escrow slot of each due label. -/
theorem sealedBatch_iff_escrow {m : Manifest ι} {p : Checkpoint} {t : ℕ}
    (chosen : nextArrival m.arrival p.receiverClock = some t) :
    sealedBatch m p t ↔ ∀ i, m.arrival i = t → place m p i = .escrow := by
  have future := (nextArrival_spec chosen).1
  have absent : through p.receiverClock t = false :=
    Bool.eq_false_iff.mpr fun covered => Nat.lt_irrefl t (through_before future covered)
  constructor
  · intro yes i due
    simp [place,due,absent,yes i due]
  · intro yes i due
    have escrow := yes i due
    by_contra unsent
    simp [place,due,absent,unsent] at escrow

def commitCost (m : Manifest ι) (tick : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => m.arrival i = tick)).card

structure Owner (m : Manifest ι) (g : Gates) where
  checkpoint : Checkpoint
  remaining : ℕ
  spent : ℕ
  deriving DecidableEq, Repr

namespace Owner

variable {m : Manifest ι} {g : Gates}

def initial (m : Manifest ι) (g : Gates) (work : ℕ) : Owner m g := ⟨.start,work,0⟩

/-- The successful grant branch. The Rust caller checks that the sum fits
in its 32-bit work register before this transition. -/
def grant (s : Owner m g) (extra : ℕ) : Owner m g := { s with remaining := s.remaining + extra }

inductive DispatchDecision where
  | accepted
  | backdated
  deriving DecidableEq, Repr

/-- The donor owns its result on both success and refusal. A repeated
watermark succeeds, and a lower tick observes a backdated dispatch. -/
def sendThrough (s : Owner m g) (tick : ℕ) : DispatchDecision × Owner m g :=
  if ready m s.checkpoint (.send tick) then
    (.accepted, { s with checkpoint := install m g s.checkpoint (.send tick) })
  else (.backdated,s)

theorem dispatch_accepted {s : Owner m g} {t : ℕ} (allowed : dispatchAllowed s.checkpoint.donorClock t = true) :
    s.sendThrough t = (.accepted, { s with checkpoint := install m g s.checkpoint (.send t) }) :=
  if_pos allowed

theorem dispatch_backdated_iff (s : Owner m g) (t : ℕ) :
    s.sendThrough t = (.backdated,s) ↔ ∃ last, s.checkpoint.donorClock = some last ∧ t < last := by
  cases clock : s.checkpoint.donorClock with
  | none => simp [sendThrough,ready,dispatchAllowed,clock]
  | some last =>
    by_cases older : t < last
    · simp [sendThrough,ready,dispatchAllowed,clock,older,not_le.mpr older]
    · simp [sendThrough,ready,dispatchAllowed,clock,older,le_of_not_gt older]

theorem dispatch_repeat {s : Owner m g} {t : ℕ} (clock : s.checkpoint.donorClock = some t) :
    s.sendThrough t = (.accepted,s) := by
  rcases s with ⟨⟨previous,receiver,arrived,events⟩,remaining,spent⟩
  change previous = some t at clock
  subst previous
  simp [sendThrough,ready,dispatchAllowed,install]

/-- Both donor results preserve the receiver history and its entire work ledger. -/
theorem dispatch_preserves_receiver (s : Owner m g) (t : ℕ) :
    let next := (s.sendThrough t).2
    next.checkpoint.receiverClock = s.checkpoint.receiverClock ∧
    next.checkpoint.arrived = s.checkpoint.arrived ∧ next.checkpoint.events = s.checkpoint.events ∧
    next.remaining = s.remaining ∧ next.spent = s.spent := by
  unfold sendThrough
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- An accepted dispatch moves precisely the due donor-owned labels to escrow. -/
theorem dispatch_places {s : Owner m g} {t : ℕ}
    (allowed : dispatchAllowed s.checkpoint.donorClock t = true) (i : ι) :
    place m (s.sendThrough t).2.checkpoint i =
      (if place m s.checkpoint i = .donor ∧ m.release i ≤ t then .escrow else place m s.checkpoint i) := by
  rw [dispatch_accepted allowed]
  simp only [install,place]
  by_cases delivered : through s.checkpoint.receiverClock (m.arrival i) = true
  · simp only [if_pos delivered]
    cases s.checkpoint.events with
    | waiting => simp
    | valve tick kept | valveAlarm tick kept =>
      by_cases prior : m.arrival i ≤ tick <;> simp [prior]
  · simp only [if_neg delivered]
    have now : through (some t) (m.release i) = true ↔ m.release i ≤ t := by simp [through]
    by_cases escrow : through s.checkpoint.donorClock (m.release i) = true
    · simp [now,escrow,through_dispatch allowed escrow]
    · simp [now,escrow]

def prepared (s : Owner m g) : Owner m g :=
  { s with remaining := s.remaining - 1, spent := s.spent + 1 }

inductive Decision where
  | complete
  | noPrep (tick : ℕ)
  | unsealed (tick : ℕ)
  | shortCommit (tick required : ℕ)
  | committed (tick : ℕ)
  deriving DecidableEq, Repr

def receive (s : Owner m g) : Decision × Owner m g :=
  match nextArrival m.arrival s.checkpoint.receiverClock with
  | none => (.complete,s)
  | some t =>
    if s.remaining = 0 then (.noPrep t,s)
    else if sealedBatch m s.checkpoint t then
      if commitCost m t ≤ s.prepared.remaining then
        (.committed t, ⟨install m g s.checkpoint (.receive t),
          s.prepared.remaining - commitCost m t, s.prepared.spent + commitCost m t⟩)
      else (.shortCommit t (commitCost m t),s.prepared)
    else (.unsealed t,s.prepared)

/-- Either paid refusal returns exactly the reached preparation owner. This
retains both watermarks and the location of every parcel for retry. -/
theorem paid_refusal {s : Owner m g} {t : ℕ}
    (refused : s.receive.1 = .unsealed t ∨ ∃ required, s.receive.1 = .shortCommit t required) :
    0 < s.remaining ∧ s.receive.2 = s.prepared := by
  unfold receive at *
  split at *
  · simp at refused
  · split_ifs at * <;> simp_all <;> omega

theorem commits_of_credit {s : Owner m g} {t : ℕ}
    (selected : nextArrival m.arrival s.checkpoint.receiverClock = some t)
    (sealed : sealedBatch m s.checkpoint t) (credit : 1 + commitCost m t ≤ s.remaining) :
    s.receive.1 = .committed t := by
  have noWork : s.remaining ≠ 0 := by omega
  have enough : commitCost m t ≤ s.prepared.remaining := by
    change commitCost m t ≤ s.remaining - 1
    omega
  simp only [receive,selected,if_neg noWork,if_pos sealed,if_pos enough]

/-- The price reported by the refusal is the exact number of labels at
the selected tick. The returned preparation owner has fewer credits. -/
theorem short_commit_details {s : Owner m g} {t required : ℕ}
    (refused : s.receive.1 = .shortCommit t required) :
    nextArrival m.arrival s.checkpoint.receiverClock = some t ∧ sealedBatch m s.checkpoint t ∧
      required = commitCost m t ∧ s.receive.2.remaining < required := by
  unfold receive at *
  split at *
  · simp at refused
  · split_ifs at *
    simp_all
    obtain ⟨rfl,rfl⟩ := refused
    exact ⟨rfl,by assumption⟩

/-- Replenishing the actual returned owner after a short commit can resume
the same sealed batch. The next attempt must fund its own preparation. -/
theorem retry_short {s : Owner m g} {t required extra : ℕ} (refused : s.receive.1 = .shortCommit t required)
    (credit : 1 + required ≤ s.receive.2.remaining + extra) :
    (s.receive.2.grant extra).receive.1 = .committed t := by
  obtain ⟨selected,sealed,price,_⟩ := short_commit_details refused
  rw [price] at credit
  have ret := (paid_refusal (Or.inr ⟨required,refused⟩)).2
  apply commits_of_credit _ _ credit
  · simpa only [ret,grant,prepared] using selected
  · simpa only [ret,grant,prepared] using sealed

theorem receive_accounted (s : Owner m g) :
    s.receive.2.remaining + s.receive.2.spent = s.remaining + s.spent := by
  unfold receive
  split
  · rfl
  · split_ifs <;> simp_all [prepared] <;> omega

theorem send_sound {s : Owner m g} (h : Sound m g s.checkpoint) (t : ℕ) :
    Sound m g (s.sendThrough t).2.checkpoint := by
  unfold sendThrough
  split
  next valid => exact h.of_ready (r := .send t) valid
  next => exact h

theorem receive_sound {s : Owner m g} (h : Sound m g s.checkpoint) :
    Sound m g s.receive.2.checkpoint := by
  unfold receive
  split
  next => exact h
  next tick selected =>
    split_ifs with noWork sealed enough
    · exact h
    · exact h.of_ready (r := .receive tick) ⟨nextArrival_spec selected,sealed⟩
    · exact h
    · exact h

end Owner

/-- Induction on real returned owners permits arbitrary interleavings of
the two clocks, grants, and interrupted receiver retries. -/
inductive Reached (m : Manifest ι) (g : Gates) : Owner m g → Prop where
  | start (work : ℕ) : Reached m g (.initial m g work)
  | send {s} (h : Reached m g s) (t : ℕ) : Reached m g (s.sendThrough t).2
  | receive {s} (h : Reached m g s) : Reached m g s.receive.2
  | grant {s} (h : Reached m g s) (extra : ℕ) : Reached m g (s.grant extra)

theorem Reached.sound {m : Manifest ι} {g : Gates} {s : Owner m g} (h : Reached m g s) :
    Sound m g s.checkpoint := by
  induction h with
  | start => exact sound_start m g
  | send _ _ ih => exact Owner.send_sound ih _
  | receive _ ih => exact Owner.receive_sound ih
  | grant _ _ ih => exact ih

def Trace.firing : Trace → Option ℕ
  | .waiting => none
  | .valve t _ | .valveAlarm t _ => some t

def Trace.alarmed : Trace → Bool
  | .valveAlarm .. => true
  | _ => false

theorem Sound.at_firing {m : Manifest ι} {g : Gates} {p : Checkpoint}
    (h : Sound m g p) {t : ℕ} (fired : p.events.firing = some t) :
    through p.receiverClock t = true ∧ First (cumulative m.mass m.arrival) g.valve t ∧
      p.oldOutlet = cumulative m.mass m.arrival t ∧ (p.events.alarmed = true ↔ g.alarm ≤ p.oldOutlet) := by
  have record := h.chronology
  cases tr : p.events <;> simp_all [Trace.evidence,Trace.firing,Trace.alarmed,Checkpoint.oldOutlet,Trace.kept]
  all_goals exact record.2.2.1 ▸ record.2.2.2

/-- At completion the full manifest has arrived. A reachable positive
valve threshold therefore has an actual recorded global first hit. -/
theorem Reached.finished_valve {m : Manifest ι} {g : Gates} {s : Owner m g} (h : Reached m g s)
    (finished : nextArrival m.arrival s.checkpoint.receiverClock = none)
    (reachable : g.valve ≤ ∑ i, m.mass i) :
    ∃ t, s.checkpoint.events.firing = some t ∧ First (cumulative m.mass m.arrival) g.valve t := by
  have allIn := (nextArrival_none_iff ..).mp finished
  have cache := h.sound.cache
  simp only [clockMass,allIn,if_true] at cache
  cases fire : s.checkpoint.events.firing with
  | none =>
    have waiting : s.checkpoint.events = .waiting := by
      cases tr : s.checkpoint.events <;> simp_all [Trace.firing]
    have record := h.sound.chronology
    simp only [Trace.evidence,waiting] at record
    omega
  | some t => exact ⟨t,rfl,(h.sound.at_firing fire).2.1⟩

omit [Fintype ι] in
theorem old_slot_at_firing {m : Manifest ι} {p : Checkpoint} {t : ℕ}
    (closed : through p.receiverClock t = true) (fired : p.events.firing = some t) (i : ι) :
    place m p i = .oldOutlet ↔ m.arrival i ≤ t := by
  have location : place m p i =
      (if through p.receiverClock (m.arrival i) then
        (if m.arrival i ≤ t then .oldOutlet else .newOutlet)
       else if through p.donorClock (m.release i) then .escrow else .donor) := by
    cases tr : p.events <;> simp_all [Trace.firing,place]
  rw [location]
  by_cases prior : m.arrival i ≤ t
  · simp [prior,through_of_le closed prior]
  · split_ifs <;> simp_all

theorem Sound.measured_outlets {m : Manifest ι} {g : Gates} {p : Checkpoint} (h : Sound m g p) :
    amountAt m p .oldOutlet = p.oldOutlet ∧ amountAt m p .newOutlet = p.newOutlet := by
  have both : amountAt m p .oldOutlet + amountAt m p .newOutlet = p.arrived := by
    rw [h.cache]
    unfold amountAt clockMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold place
    cases tr : p.events <;> split_ifs <;> simp_all
  have old : amountAt m p .oldOutlet = p.oldOutlet := by
    cases tr : p.events.firing with
    | none =>
      have waiting : p.events = .waiting := by
        cases k : p.events <;> simp_all [Trace.firing]
      simp only [Checkpoint.oldOutlet,waiting,Trace.kept,h.cache]
      apply Finset.sum_congr rfl
      intro i _
      simp only [place,waiting]
      split_ifs <;> simp_all
    | some t =>
      have record := h.at_firing tr
      rw [record.2.2.1]
      apply Finset.sum_congr rfl
      intro i _
      simp only [old_slot_at_firing record.1 tr i]
  exact ⟨old,by unfold Checkpoint.newOutlet; omega⟩

/-- A capacity bound on the manifest bounds every physical stock, including
the escrow during a paid refusal. -/
theorem amountAt_le_capacity (m : Manifest ι) (p : Checkpoint) (slot : Place) {capacity : ℕ}
    (bounded : ∑ i, m.mass i ≤ capacity) : amountAt m p slot ≤ capacity := by
  apply le_trans _ bounded
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

/-- The executable admits two positive 32-bit parcels and accumulates each
stock in 64 bits. A first firing cannot require a tick outside the manifest. -/
theorem two_parcel_word_bounds {m : Manifest Bool} {g : Gates} {a : Owner m g} {t : ℕ}
    (h : Reached m g a) (fired : a.checkpoint.events.firing = some t)
    (massWord : ∀ i, m.mass i < 2 ^ 32) (tickWord : ∀ i, m.arrival i ≤ 65535) :
    t ≤ 65535 ∧ ∀ slot, amountAt m a.checkpoint slot < 2 ^ 64 := by
  constructor
  · by_contra! late
    have first := (h.sound.at_firing fired).2.1
    have earlier := first.earlier 65535 late
    have later := first.hit
    have allAt : ∀ i, m.arrival i ≤ t := fun i => (tickWord i).trans late.le
    simp only [cumulative,tickWord,if_true] at earlier
    simp only [cumulative,allAt,if_true] at later
    exact earlier.not_ge later
  · intro slot
    apply lt_of_le_of_lt (amountAt_le_capacity m a.checkpoint slot (le_refl _))
    rw [Fintype.sum_bool]
    exact (Nat.add_lt_add (massWord true) (massWord false)).trans (by decide)

/-- The certificate compares the two reached owners' physical old outlets.
The tagwise discrepancy is exact even if the scalar outlet errors cancel. -/
theorem reached_comparison {m n : Manifest ι} {g : Gates} {a : Owner m g} {b : Owner n g}
    (left : Reached m g a) (right : Reached n g b) (same : n.mass = m.mass)
    {s t δ : ℕ} (fa : a.checkpoint.events.firing = some s) (fb : b.checkpoint.events.firing = some t)
    (lag : ∀ i, Nat.dist (m.arrival i) (n.arrival i) ≤ δ) :
    Nat.dist s t ≤ δ ∧
    Nat.dist (amountAt m a.checkpoint .oldOutlet) (amountAt n b.checkpoint .oldOutlet) ≤
      crossed m.mass m.arrival n.arrival s t ∧
    (∑ i, Nat.dist (if place m a.checkpoint i = .oldOutlet then m.mass i else 0)
      (if place n b.checkpoint i = .oldOutlet then n.mass i else 0)) =
      crossed m.mass m.arrival n.arrival s t := by
  have l := left.sound.at_firing fa
  have r := right.sound.at_firing fb
  have ls := old_slot_at_firing (m := m) l.1 fa
  have rs := old_slot_at_firing (m := n) r.1 fb
  rw [left.sound.measured_outlets.1,right.sound.measured_outlets.1,l.2.2.1,r.2.2.1,same]
  refine ⟨first_lag _ _ _ (fun i _ => lag i) l.2.1 (same ▸ r.2.1), cut_error .., ?_⟩
  simp_rw [ls,rs]
  exact tagged_cut_exact ..

/-- At completion the charge can be read directly by comparing the two
physical slots for each immutable identity, as in the two-parcel executable. -/
theorem completed_location_charge {m n : Manifest ι} {p q : Checkpoint} {s t : ℕ}
    (fa : p.events.firing = some s) (fb : q.events.firing = some t)
    (doneA : nextArrival m.arrival p.receiverClock = none)
    (doneB : nextArrival n.arrival q.receiverClock = none) :
    (∑ i, if place m p i = place n q i then 0 else m.mass i) =
      crossed m.mass m.arrival n.arrival s t := by
  have arrivedA := (nextArrival_none_iff ..).mp doneA
  have arrivedB := (nextArrival_none_iff ..).mp doneB
  have outlet {m : Manifest ι} {p : Checkpoint} {t : ℕ} (fired : p.events.firing = some t)
      (done : ∀ i, through p.receiverClock (m.arrival i) = true) (i : ι) :
      place m p i = (if m.arrival i ≤ t then .oldOutlet else .newOutlet) := by
    cases tr : p.events <;> simp_all [Trace.firing,place]
  apply Finset.sum_congr rfl
  intro i _
  rw [outlet fa arrivedA i,outlet fb arrivedB i]
  by_cases l : m.arrival i ≤ s <;> by_cases r : n.arrival i ≤ t <;> simp [l,r]

/-- A scalar alarm decision is stable when its distance from the threshold
strictly covers the crossed mass on the side below, or weakly covers it above. -/
theorem alarm_margin {left right alarm charge : ℕ} (error : Nat.dist left right ≤ charge)
    (margin : left + charge < alarm ∨ alarm + charge ≤ left) :
    (alarm ≤ left ↔ alarm ≤ right) := by
  unfold Nat.dist at error
  omega

/-- The two reached owners have the same ordered event labels if the old
outlet is separated from the alarm by this one-sided crossed-mass margin.
Their timestamps can still differ by the lag in `reached_comparison`. -/
theorem reached_word_of_margin {m n : Manifest ι} {g : Gates} {a : Owner m g} {b : Owner n g}
    (left : Reached m g a) (right : Reached n g b) (same : n.mass = m.mass) {s t : ℕ}
    (fa : a.checkpoint.events.firing = some s) (fb : b.checkpoint.events.firing = some t)
    (margin : a.checkpoint.oldOutlet + crossed m.mass m.arrival n.arrival s t < g.alarm ∨
      g.alarm + crossed m.mass m.arrival n.arrival s t ≤ a.checkpoint.oldOutlet) :
    a.checkpoint.events.word.map Prod.fst = b.checkpoint.events.word.map Prod.fst := by
  have l := left.sound.at_firing fa
  have r := right.sound.at_firing fb
  have error : Nat.dist a.checkpoint.oldOutlet b.checkpoint.oldOutlet ≤ crossed m.mass m.arrival n.arrival s t := by
    rw [l.2.2.1,r.2.2.1,same]
    exact cut_error ..
  have alarms := l.2.2.2.trans ((alarm_margin error margin).trans r.2.2.2.symm)
  cases ea : a.checkpoint.events <;> cases eb : b.checkpoint.events <;>
    simp_all [Trace.firing,Trace.alarmed,Trace.word]

namespace Fixture

def gates : Gates := ⟨2,3,by decide,by decide⟩

def fine : Manifest Bool where
  mass _ := 2
  positive _ := by decide
  release i := if i then 2 else 1
  arrival i := if i then 5 else 3
  causal i := by cases i <;> decide

def coarse : Manifest Bool where
  mass := fine.mass
  positive := fine.positive
  release := fine.release
  arrival _ := 4
  causal i := by cases i <;> decide

def released (m : Manifest Bool) (work : ℕ) : Owner m gates :=
  (((Owner.initial m gates work).sendThrough 1).2.sendThrough 2).2

theorem released_reached (m : Manifest Bool) (work : ℕ) : Reached m gates (released m work) :=
  ((Reached.start (m := m) (g := gates) work).send 1).send 2

def fineEnd := (released fine 4).receive.2.receive.2
def coarseEnd := (released coarse 3).receive.2

theorem endpoints_reached : Reached fine gates fineEnd ∧ Reached coarse gates coarseEnd :=
  ⟨(released_reached _ _).receive.receive,(released_reached _ _).receive⟩

/-- One tick of labelwise lag and identical final mass still allow distinct
event words. The observed old outlet difference attains the crossed charge. -/
theorem lag_and_conservation_control :
    (∀ i, Nat.dist (fine.arrival i) (coarse.arrival i) ≤ 1) ∧
    fineEnd.checkpoint.arrived = 4 ∧ coarseEnd.checkpoint.arrived = 4 ∧
    fineEnd.checkpoint.events.word = [(.valve,3)] ∧
    coarseEnd.checkpoint.events.word = [(.valve,4),(.alarm,4)] ∧
    fineEnd.checkpoint.oldOutlet = 2 ∧ coarseEnd.checkpoint.oldOutlet = 4 ∧
    crossed fine.mass fine.arrival coarse.arrival 3 4 = 2 := by decide +kernel

/-- At the same coarse timestamp, testing the first parcel before the second
would suppress the alarm. -/
theorem split_batch_loses_alarm :
    ((Trace.waiting.test gates 4 2).test gates 4 4).word = [(.valve,4)] ∧
    (Trace.waiting.test gates 4 4).word = [(.valve,4),(.alarm,4)] := by decide +kernel

def short := (released coarse 2).receive.2
def resumed := (short.grant 2).receive.2

theorem resumed_reached : Reached coarse gates resumed :=
  (((released_reached _ _).receive).grant 2).receive

/-- The returned short-credit checkpoint owns both pending parcels. The
extra paid preparation survives retry even though the physical outcome agrees. -/
theorem short_resume_control :
    (released coarse 2).receive.1 = .shortCommit 4 2 ∧
    short.remaining = 1 ∧ short.spent = 1 ∧ short.checkpoint = (released coarse 2).checkpoint ∧
    (∀ i, place coarse short.checkpoint i = .escrow) ∧
    (short.grant 2).receive.1 = .committed 4 ∧
    resumed.checkpoint = coarseEnd.checkpoint ∧ resumed.remaining = 0 ∧
    resumed.spent = 4 ∧ coarseEnd.spent = 3 ∧ resumed.receive = (.complete,resumed) := by decide +kernel

/-- When only the first donor parcel has arrived in escrow, even ample
work must retain it alongside the second parcel's outstanding donor claim. -/
theorem unsealed_control :
    let s := ((Owner.initial coarse gates 8).sendThrough 1).2
    s.receive.1 = .unsealed 4 ∧ s.receive.2.checkpoint = s.checkpoint ∧
    s.receive.2.remaining = 7 ∧ s.receive.2.spent = 1 ∧
    place coarse s.receive.2.checkpoint false = .escrow ∧
    place coarse s.receive.2.checkpoint true = .donor := by decide +kernel

theorem repeat_and_backdated_control :
    let s := released fine (2^32 - 1)
    s.sendThrough 2 = (.accepted,s) ∧ s.sendThrough 1 = (.backdated,s) ∧
    (∀ i, place fine s.checkpoint i = .escrow) ∧ s.remaining = 2^32 - 1 := by decide +kernel

def tickZero : Manifest Bool where
  mass := fine.mass
  positive := fine.positive
  release _ := 0
  arrival _ := 0
  causal _ := le_rfl

theorem tick_zero_control :
    let start := Owner.initial tickZero gates 3
    let sent := (start.sendThrough 0).2
    let done := sent.receive.2
    (start.sendThrough 0).1 = .accepted ∧ sent.checkpoint.donorClock = some 0 ∧
    sent.checkpoint.receiverClock = none ∧ (∀ i, place tickZero sent.checkpoint i = .escrow) ∧
    sent.receive.1 = .committed 0 ∧ done.checkpoint.receiverClock = some 0 ∧
    done.checkpoint.events.word = [(.valve,0),(.alarm,0)] ∧
    (∀ i, place tickZero done.checkpoint i = .oldOutlet) ∧ done.remaining = 0 := by decide +kernel

def reversedArrivals : Manifest Bool where
  mass := fine.mass
  positive := fine.positive
  release := fine.release
  arrival i := if i then 3 else 5
  causal i := by cases i <;> decide

/-- The earlier arrival is still with the donor. An escrowed later arrival
must wait through the paid refusal and the earlier commit. -/
theorem distinct_unsealed_control :
    let m := reversedArrivals
    let start := Owner.initial m gates 5
    let sent := (start.sendThrough 1).2
    let stopped := sent.receive.2
    let resupplied := (stopped.sendThrough 2).2
    let first := resupplied.receive.2
    let done := first.receive.2
    sent.receive.1 = .unsealed 3 ∧ stopped.checkpoint = sent.checkpoint ∧
    stopped.remaining = 4 ∧ stopped.checkpoint.receiverClock = none ∧
    place m stopped.checkpoint false = .escrow ∧ place m stopped.checkpoint true = .donor ∧
    (stopped.sendThrough 2).1 = .accepted ∧ resupplied.receive.1 = .committed 3 ∧
    first.checkpoint.receiverClock = some 3 ∧ first.checkpoint.events.word = [(.valve,3)] ∧
    place m first.checkpoint false = .escrow ∧ place m first.checkpoint true = .oldOutlet ∧
    first.receive.1 = .committed 5 ∧ done.checkpoint.receiverClock = some 5 ∧
    done.checkpoint.events.word = [(.valve,3)] ∧
    place m done.checkpoint false = .newOutlet ∧ place m done.checkpoint true = .oldOutlet ∧
    done.remaining = 0 := by decide +kernel

theorem one_parcel_price_control :
    let first := (released fine 3).receive.2
    let short := first.receive.2
    first.receive.1 = .shortCommit 5 1 ∧ short.checkpoint = first.checkpoint ∧
    short.remaining = 0 ∧ short.receive = (.noPrep 5,short) ∧
    (short.grant 2).receive.1 = .committed 5 ∧ (short.grant 2).receive.2.remaining = 0 := by decide +kernel

/-- Dropping the second identity forges a zero crossing charge. Exchanging
two identities can also hide a nonzero tagwise charge behind equal totals. -/
theorem incomplete_and_relabelled_controls :
    crossed (fun i => if i then 0 else fine.mass i) fine.arrival coarse.arrival 3 4 = 0 ∧
    crossed fine.mass fine.arrival coarse.arrival 3 4 = 2 ∧
    cumulative fine.mass fine.arrival 3 = cumulative fine.mass (fun i => fine.arrival (!i)) 3 ∧
    crossed fine.mass fine.arrival (fun i => fine.arrival (!i)) 3 3 = 4 := by decide +kernel

end Fixture

end Navier.TimedTransfer
