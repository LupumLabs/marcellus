import Mathlib.Data.Set.Card

/-!
# Public-controller payoff regions

Backward range rules and ordered-prefix composition. The rules are stated
as equalities of material sets, so an interval representation can establish them
without changing the controller semantics.
-/

namespace Navier.SharedPriorEndpoint.Policy

universe u v w r

/-- A node prescribes either a stop or a request. Only its deterministic public
report selects the next node. Ranks count an upper bound on remaining requests. -/
structure Controller (Atom : Type u) (Node : Type v) (Request : Type w)
    (Report : Request → Type r) where
  action : Node → Option Request
  observe : (request : Request) → Atom → Report request
  detect : Request → Atom → Bool
  next : Node → (request : Request) → Report request → Node
  rank : Node → ℕ
  decreases : ∀ {node request}, action node = some request →
    ∀ report, rank (next node request report) < rank node

variable {Atom : Type u} {Node : Type v} {Request : Type w} {Report : Request → Type r}

namespace Controller

variable (C : Controller Atom Node Request Report)

def fibre (request : Request) (report : Report request) : Set Atom :=
  {atom | C.observe request atom = report}

def detector (request : Request) : Set Atom :=
  {atom | C.detect request atom = true}

@[simp] theorem mem_fibre {request : Request} {report : Report request} {atom : Atom} :
    atom ∈ C.fibre request report ↔ C.observe request atom = report := Iff.rfl

@[simp] theorem mem_detector {request : Request} {atom : Atom} :
    atom ∈ C.detector request ↔ C.detect request atom = true := Iff.rfl

/-- The deterministic report fibres partition every active material domain. -/
theorem existsUnique_report (request : Request) {active : Set Atom} {atom : Atom}
    (admitted : atom ∈ active) :
    ∃! report, atom ∈ active ∩ C.fibre request report := by
  refine ⟨C.observe request atom, ⟨admitted, rfl⟩, ?_⟩
  intro report h
  exact h.2.symm

/-- Execute with the given number of available ordered slots. The last available
slot executes a request if one is prescribed. The material atom stays fixed. -/
def finalHit : ℕ → Node → Atom → Bool → Bool
  | 0, _, _, paid => paid
  | slots + 1, node, atom, paid =>
      match C.action node with
      | none => paid
      | some request =>
          finalHit slots (C.next node request (C.observe request atom)) atom
            (paid || C.detect request atom)

end Controller

variable {C : Controller Atom Node Request Report}

/-- Exact backward rules on the submitted domains. The request equality and the
stop rule also imply that every unpaid set lies in its annotated domain. -/
structure BackwardCertificate (C : Controller Atom Node Request Report) where
  domain : Node → Set Atom
  unpaid : Node → Set Atom
  stop : ∀ {node}, C.action node = none → unpaid node = ∅
  edge_coverage : ∀ {node request}, C.action node = some request → ∀ report,
    domain node ∩ C.fibre request report ⊆ domain (C.next node request report)
  request : ∀ {node request}, C.action node = some request →
    unpaid node = (domain node ∩ C.detector request) ∪
      ⋃ report, (domain node ∩ C.fibre request report) ∩ unpaid (C.next node request report)

namespace BackwardCertificate

variable (cert : BackwardCertificate C)

theorem unpaid_subset (node : Node) : cert.unpaid node ⊆ cert.domain node := by
  cases action : C.action node with
  | none => rw [cert.stop action]; exact Set.empty_subset _
  | some request =>
      rw [cert.request action]
      refine Set.union_subset Set.inter_subset_left (Set.iUnion_subset fun report => ?_)
      exact Set.inter_subset_left.trans Set.inter_subset_left

theorem mem_unpaid_iff_of_request {node : Node} {request : Request} {atom : Atom}
    (action : C.action node = some request) (covered : atom ∈ cert.domain node) :
    atom ∈ cert.unpaid node ↔
      C.detect request atom = true ∨ atom ∈ cert.unpaid (C.next node request (C.observe request atom)) := by
  rw [cert.request action]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Controller.mem_detector,
    Controller.mem_fibre, covered, true_and]
  constructor
  · rintro (hit | ⟨report, same, hit⟩)
    · exact Or.inl hit
    · subst report
      exact Or.inr hit
  · rintro (hit | hit)
    · exact Or.inl hit
    · exact Or.inr ⟨C.observe request atom, rfl, hit⟩

/-- The certificate gives the actual final hit on its domain for either incoming
hit bit, provided that the continuation fits in the remaining slots. -/
theorem finalHit_iff {slots : ℕ} {node : Node} {atom : Atom} {paid : Bool}
    (enough : C.rank node ≤ slots) (covered : atom ∈ cert.domain node) :
    C.finalHit slots node atom paid = true ↔ paid = true ∨ atom ∈ cert.unpaid node := by
  induction slots generalizing node paid with
  | zero =>
      cases action : C.action node with
      | none => simp [Controller.finalHit, cert.stop action]
      | some request =>
          have decrease := C.decreases action (C.observe request atom)
          omega
  | succ slots ih =>
      cases action : C.action node with
      | none => simp [Controller.finalHit, action, cert.stop action]
      | some request =>
          have child_enough : C.rank (C.next node request (C.observe request atom)) ≤ slots :=
            Nat.le_of_lt_succ ((C.decreases action (C.observe request atom)).trans_le enough)
          have child_covered := cert.edge_coverage action (C.observe request atom) ⟨covered, rfl⟩
          simp only [Controller.finalHit, action, ih child_enough child_covered,
            cert.mem_unpaid_iff_of_request action covered, Bool.or_eq_true, or_assoc]

end BackwardCertificate

/-- The recorded requests are precisely those prescribed at their public nodes.
Each constructor consumes one slot in the given order. -/
inductive Prefix (C : Controller Atom Node Request Report) : Node → Node → Type (max v w r)
  | nil (node : Node) : Prefix C node node
  | cons {node finish : Node} (request : Request) (prescribed : C.action node = some request)
      (report : Report request) (rest : Prefix C (C.next node request report) finish) :
      Prefix C node finish

/-- The recorded report and the portion of that event already hit. -/
structure PrefixEvents (Atom : Type u) where
  report : Set Atom
  paid : Set Atom
  paid_subset : paid ⊆ report

namespace PrefixEvents

def initial : PrefixEvents Atom where
  report := Set.univ
  paid := ∅
  paid_subset := Set.empty_subset _

/-- Filter by the public report and carry the union of old and new hits. -/
def step (events : PrefixEvents Atom) (C : Controller Atom Node Request Report)
    (request : Request) (report : Report request) : PrefixEvents Atom where
  report := events.report ∩ C.fibre request report
  paid := (events.paid ∪ C.detector request) ∩ (events.report ∩ C.fibre request report)
  paid_subset := Set.inter_subset_right

end PrefixEvents

namespace Prefix

variable {start finish : Node}

def length : {start finish : Node} → Prefix C start finish → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ rest => length rest + 1

def eventsFrom : {start finish : Node} → Prefix C start finish → PrefixEvents Atom → PrefixEvents Atom
  | _, _, .nil _, events => events
  | _, _, .cons request _ report rest, events => eventsFrom rest (events.step C request report)

def events (history : Prefix C start finish) : PrefixEvents Atom :=
  history.eventsFrom PrefixEvents.initial

theorem eventsFrom_report_subset (history : Prefix C start finish) (events : PrefixEvents Atom) :
    (history.eventsFrom events).report ⊆ events.report := by
  induction history generalizing events with
  | nil => exact Set.Subset.rfl
  | cons request prescribed report rest ih =>
      exact (ih (events.step C request report)).trans Set.inter_subset_left

theorem eventsFrom_report_subset_domain (history : Prefix C start finish)
    (cert : BackwardCertificate C) (events : PrefixEvents Atom)
    (covered : events.report ⊆ cert.domain start) :
    (history.eventsFrom events).report ⊆ cert.domain finish := by
  induction history generalizing events with
  | nil => exact covered
  | cons request prescribed report rest ih =>
      apply ih
      intro atom ha
      exact cert.edge_coverage prescribed report ⟨covered ha.1, ha.2⟩

theorem report_subset_domain (history : Prefix C start finish) (cert : BackwardCertificate C)
    (initial_covered : Set.univ ⊆ cert.domain start) :
    history.events.report ⊆ cert.domain finish :=
  history.eventsFrom_report_subset_domain cert PrefixEvents.initial initial_covered

open Classical in
/-- Follow the recorded prefix on one atom, returning its carried bit exactly
when every report matches. -/
noncomputable def follow : {start finish : Node} → Prefix C start finish → Atom → Bool → Option Bool
  | _, _, .nil _, _, paid => some paid
  | _, _, .cons request _ report rest, atom, paid =>
      if C.observe request atom = report then follow rest atom (paid || C.detect request atom)
      else none

theorem eventsFrom_eq_follow (history : Prefix C start finish) (events : PrefixEvents Atom)
    {atom : Atom} {paid : Bool} (admitted : atom ∈ events.report)
    (incoming : paid = true ↔ atom ∈ events.paid) :
    (atom ∈ (history.eventsFrom events).report ↔ (history.follow atom paid).isSome = true) ∧
    (atom ∈ (history.eventsFrom events).paid ↔ history.follow atom paid = some true) := by
  induction history generalizing events paid with
  | nil => simp [eventsFrom, follow, admitted, incoming]
  | cons request prescribed report rest ih =>
      by_cases observed : C.observe request atom = report
      · have next_admitted : atom ∈ (events.step C request report).report := ⟨admitted, observed⟩
        have next_incoming :
            (paid || C.detect request atom) = true ↔ atom ∈ (events.step C request report).paid := by
          simp [PrefixEvents.step, Bool.or_eq_true, incoming, admitted, observed]
        simpa [eventsFrom, follow, observed] using
          ih (events.step C request report) next_admitted next_incoming
      · have rejected : atom ∉ (rest.eventsFrom (events.step C request report)).report :=
          fun ha => observed ((rest.eventsFrom_report_subset _ ha).2)
        have unpaid : atom ∉ (rest.eventsFrom (events.step C request report)).paid :=
          fun ha => rejected ((rest.eventsFrom _).paid_subset ha)
        simp [eventsFrom, follow, observed, rejected, unpaid]

theorem events_eq_follow (history : Prefix C start finish) (atom : Atom) :
    (atom ∈ history.events.report ↔ (history.follow atom false).isSome = true) ∧
    (atom ∈ history.events.paid ↔ history.follow atom false = some true) :=
  history.eventsFrom_eq_follow PrefixEvents.initial (Set.mem_univ atom) (by simp [PrefixEvents.initial])

/-- The joint final-hit region includes any hit already carried by the prefix. -/
def jointHitRegion (history : Prefix C start finish) (cert : BackwardCertificate C) : Set Atom :=
  history.events.paid ∪ (history.events.report ∩ cert.unpaid finish)

theorem jointHitRegion_subset_report (history : Prefix C start finish) (cert : BackwardCertificate C) :
    history.jointHitRegion cert ⊆ history.events.report :=
  Set.union_subset history.events.paid_subset Set.inter_subset_left

/-- A prefix-conditioned readout, using the rest of the same inclusive horizon.
A prefix beyond the horizon or with a mismatched report yields no readout. -/
noncomputable def run (history : Prefix C start finish) (horizon : ℕ) (atom : Atom) : Option Bool :=
  if history.length ≤ horizon then
    (history.follow atom false).map (C.finalHit (horizon - history.length) finish atom)
  else none

/-- Following a matching recorded prefix consumes exactly its ordered slots
and yields the same final bit as executing from the starting node. -/
theorem finalHit_eq_of_follow (history : Prefix C start finish) {horizon : ℕ}
    {atom : Atom} {paid reached : Bool} (prefix_fits : history.length ≤ horizon)
    (matched : history.follow atom paid = some reached) :
    C.finalHit horizon start atom paid =
      C.finalHit (horizon - history.length) finish atom reached := by
  induction history generalizing horizon paid with
  | nil =>
      have same : paid = reached := Option.some.inj (by simpa only [follow] using matched)
      subst reached
      simp [length]
  | cons request prescribed report rest ih =>
      cases horizon with
      | zero => simp [length] at prefix_fits
      | succ remaining =>
          have rest_fits : rest.length ≤ remaining := by
            simpa only [length, ← Nat.succ_eq_add_one, Nat.succ_le_succ_iff] using prefix_fits
          by_cases observed : C.observe request atom = report
          · have rest_matched : rest.follow atom (paid || C.detect request atom) = some reached := by
              simpa only [follow, observed, if_true] using matched
            simpa only [Controller.finalHit, prescribed, observed, length, ← Nat.succ_eq_add_one,
              Nat.succ_sub_succ_eq_sub] using ih rest_fits rest_matched
          · simp [follow, observed] at matched

open Classical in
/-- The prefix readout is full controller execution restricted to the atoms
that produce the recorded public reports. -/
theorem run_eq_filter_finalHit (history : Prefix C start finish) {horizon : ℕ}
    (prefix_fits : history.length ≤ horizon) (atom : Atom) :
    history.run horizon atom =
      if atom ∈ history.events.report then some (C.finalHit horizon start atom false) else none := by
  classical
  obtain ⟨report, _⟩ := history.events_eq_follow atom
  cases followed : history.follow atom false with
  | none =>
      have rejected : atom ∉ history.events.report := by simpa [followed] using report
      simp [run, prefix_fits, followed, rejected]
  | some paid =>
      have admitted : atom ∈ history.events.report := report.mpr (by simp [followed])
      simp only [run, prefix_fits, if_true, followed, Option.map_some, admitted]
      rw [history.finalHit_eq_of_follow prefix_fits followed]

/-- The report and joint-hit regions give exactly the two indicators of the
actual prefix-conditioned readout. -/
theorem regions_eq_execution (history : Prefix C start finish) (cert : BackwardCertificate C)
    {horizon : ℕ} (prefix_fits : history.length ≤ horizon)
    (enough : C.rank finish ≤ horizon - history.length)
    (covered : history.events.report ⊆ cert.domain finish) (atom : Atom) :
    (atom ∈ history.events.report ↔ (history.run horizon atom).isSome = true) ∧
    (atom ∈ history.jointHitRegion cert ↔ history.run horizon atom = some true) := by
  obtain ⟨report, paid⟩ := history.events_eq_follow atom
  cases followed : history.follow atom false with
  | none =>
      simp [followed] at report paid
      simp [run, prefix_fits, followed, jointHitRegion, report, paid]
  | some incoming =>
      have in_report : atom ∈ history.events.report := report.mpr (by simp [followed])
      have in_paid : atom ∈ history.events.paid ↔ incoming = true := by
        simpa [followed] using paid
      simp [run, prefix_fits, followed, jointHitRegion, in_report, in_paid,
        cert.finalHit_iff enough (covered in_report)]

end Prefix

namespace Controls

inductive MergeNode
  | start
  | stopped

/-- The first bit is public and the second bit can cause a latent hit. Both
reports lead to the same stop. -/
def mergeController : Controller (Bool × Bool) MergeNode Unit (fun _ => Bool) where
  action
    | .start => some ()
    | .stopped => none
  observe := fun _ atom => atom.1
  detect := fun _ atom => !atom.1 && atom.2
  next := fun _ _ _ => .stopped
  rank
    | .start => 1
    | .stopped => 0
  decreases := by
    intro node request prescribed report
    cases node
    · decide
    · contradiction

def mergeCertificate : BackwardCertificate mergeController where
  domain := fun _ => Set.univ
  unpaid
    | .start => {(false, true)}
    | .stopped => ∅
  stop := by
    intro node action
    cases node
    · contradiction
    · rfl
  edge_coverage := fun _ _ => Set.subset_univ _
  request := by
    intro node request action
    cases node
    · ext ⟨publicBit, latentBit⟩
      cases publicBit <;> cases latentBit <;>
        simp [mergeController]
    · contradiction

def leftHistory : Prefix mergeController .start .stopped :=
  .cons () rfl false (.nil MergeNode.stopped)

def rightHistory : Prefix mergeController .start .stopped :=
  .cons () rfl true (.nil MergeNode.stopped)

/-- Two distinct one-slot histories have the same stopped node and two atoms
each in their report events. The left history carries one paid hit and the right
history carries none. Their conditional readouts under the uniform prior are
therefore one half and zero. -/
theorem merged_stop_distinct_prefix_payoffs :
    leftHistory ≠ rightHistory ∧
    leftHistory.events.report = {(false, false), (false, true)} ∧
    rightHistory.events.report = {(true, false), (true, true)} ∧
    leftHistory.jointHitRegion mergeCertificate = {(false, true)} ∧
    rightHistory.jointHitRegion mergeCertificate = ∅ ∧
    leftHistory.run 1 (false, false) = some false ∧
    leftHistory.run 1 (false, true) = some true ∧
    rightHistory.run 1 (true, true) = some false := by
  have left_report : leftHistory.events.report = {(false, false), (false, true)} := by
    ext ⟨publicBit, latentBit⟩
    cases publicBit <;> cases latentBit <;>
      simp [leftHistory, Prefix.events, Prefix.eventsFrom, PrefixEvents.initial, PrefixEvents.step,
        mergeController]
  have right_report : rightHistory.events.report = {(true, false), (true, true)} := by
    ext ⟨publicBit, latentBit⟩
    cases publicBit <;> cases latentBit <;>
      simp [rightHistory, Prefix.events, Prefix.eventsFrom, PrefixEvents.initial, PrefixEvents.step,
        mergeController]
  refine ⟨?_, left_report, right_report, ?_, ?_, ?_, ?_, ?_⟩
  · intro same
    have reports := congrArg (fun history => history.events.report) same
    rw [left_report, right_report] at reports
    have left_atom : (false, false) ∈ ({(false, false), (false, true)} : Set (Bool × Bool)) := by simp
    rw [reports] at left_atom
    simp at left_atom
  · ext ⟨publicBit, latentBit⟩
    cases publicBit <;> cases latentBit <;>
      simp [leftHistory, Prefix.jointHitRegion, Prefix.events, Prefix.eventsFrom, PrefixEvents.initial,
        PrefixEvents.step, mergeController, mergeCertificate]
  · ext ⟨publicBit, latentBit⟩
    cases publicBit <;> cases latentBit <;>
      simp [rightHistory, Prefix.jointHitRegion, Prefix.events, Prefix.eventsFrom, PrefixEvents.initial,
        PrefixEvents.step, mergeController, mergeCertificate]
  · simp [leftHistory, Prefix.run, Prefix.length, Prefix.follow, mergeController, Controller.finalHit]
  · simp [leftHistory, Prefix.run, Prefix.length, Prefix.follow, mergeController, Controller.finalHit]
  · simp [rightHistory, Prefix.run, Prefix.length, Prefix.follow, mergeController, Controller.finalHit]

/-- Under a uniform prior the two report masses are equal and positive.
Their joint-hit masses differ by the mass of one atom. -/
theorem merged_stop_report_and_hit_cardinalities :
    leftHistory.events.report.ncard = 2 ∧
    rightHistory.events.report.ncard = 2 ∧
    (leftHistory.jointHitRegion mergeCertificate).ncard = 1 ∧
    (rightHistory.jointHitRegion mergeCertificate).ncard = 0 := by
  obtain ⟨_, left_report, right_report, left_hit, right_hit, _, _, _⟩ :=
    merged_stop_distinct_prefix_payoffs
  rw [left_report, right_report, left_hit, right_hit]
  exact ⟨Set.ncard_pair (by decide), Set.ncard_pair (by decide), Set.ncard_singleton _, Set.ncard_empty _⟩

/-- The last admitted request counts, and a recorded request beyond the
available slots supplies no readout. -/
theorem inclusive_last_request :
    mergeController.finalHit 0 .start (false, true) false = false ∧
    mergeController.finalHit 1 .start (false, true) false = true ∧
    leftHistory.run 0 (false, true) = none := by
  refine ⟨rfl, rfl, ?_⟩
  simp [leftHistory, Prefix.run, Prefix.length]

/-- Coverage of both incoming report edges forces every atom into the shared
stop domain, even when a particular prefix accounts for only one fibre. -/
theorem merged_stop_domain_of_root_coverage (cert : BackwardCertificate mergeController)
    (root_covered : Set.univ ⊆ cert.domain .start) :
    cert.domain .stopped = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  intro atom _
  exact cert.edge_coverage (node := .start) (request := ()) rfl atom.1
    ⟨root_covered (Set.mem_univ atom), rfl⟩

end Controls

end Navier.SharedPriorEndpoint.Policy
