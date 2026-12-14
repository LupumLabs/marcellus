import Navier.FirstGateTransferSource.Soundness

/-! Composition of locally ordered event steps on a prescribed physical clock.
The roots and their completeness are supplied by the continuous event model. -/

namespace Navier.FirstGateTransferSource

open Set

structure Schedule where
  holds : Nat
  tick : Nat → ℝ
  zero : tick 0 = 0
  increasing : StrictMono tick

def Schedule.pending (clock : Schedule) (hold : Nat) : Root :=
  ⟨clock.tick (hold + 1), if hold + 1 < clock.holds then .hold else .deadline⟩

theorem Schedule.hold_unique (clock : Schedule) {i j : Nat} {t : ℝ}
    (hi : clock.tick i ≤ t ∧ t < clock.tick (i + 1))
    (hj : clock.tick j ≤ t ∧ t < clock.tick (j + 1)) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · have earlier := clock.increasing.monotone (show i + 1 ≤ j by omega)
    exact ((hi.2.trans_le earlier).not_ge hj.1).elim
  · exact eq
  · have earlier := clock.increasing.monotone (show j + 1 ≤ i by omega)
    exact ((hj.2.trans_le earlier).not_ge hi.1).elim

structure ClockStep where
  start : ℝ
  hold : Nat
  selected : Root
  competitors : List Root

def ClockStep.nextHold (step : ClockStep) : Nat :=
  if step.selected.kind = .hold then step.hold + 1 else step.hold

/-- Competitors contains one enclosed root for each eligible competing guard.
In the last hold, the pending clock guard is the deadline. -/
structure ClockStep.Checked (clock : Schedule) (step : ClockStep) : Prop where
  hold_exists : step.hold < clock.holds
  after_tick : clock.tick step.hold ≤ step.start
  nonnegative_step : step.start ≤ step.selected.time
  compares : ∀ other ∈ step.competitors, CheckedBefore step.start step.selected other
  pending_checked : step.selected = clock.pending step.hold ∨
    clock.pending step.hold ∈ step.competitors
  switch_is_pending : step.selected.kind = .hold → step.selected = clock.pending step.hold

namespace ClockStep.Checked

variable {clock : Schedule} {step : ClockStep}

theorem earliest (checked : step.Checked clock) {other : Root} (member : other ∈ step.competitors) :
    step.selected.Precedes other :=
  (checked.compares other member).precedes

/-- Root completeness is an input from the swept-arc checker. Every eligible
alternative represented by it loses the local selection. -/
theorem precedes_eligible (checked : step.Checked clock) {eligible : Root → Prop}
    (complete : ∀ other, eligible other → other ∈ step.competitors)
    {other : Root} (candidate : eligible other) : step.selected.Precedes other :=
  checked.earliest (complete other candidate)

theorem by_next_tick (checked : step.Checked clock) :
    step.selected.time ≤ clock.tick (step.hold + 1) := by
  rcases checked.pending_checked with same | member
  · exact (congrArg Root.time same).le
  · exact (checked.earliest member).time_le

theorem by_deadline (checked : step.Checked clock) :
    step.selected.time ≤ clock.tick clock.holds :=
  checked.by_next_tick.trans (clock.increasing.monotone (Nat.succ_le_of_lt checked.hold_exists))

theorem on_own_clock (checked : step.Checked clock) {t : ℝ}
    (live : t ∈ Ico step.start step.selected.time) :
    clock.tick step.hold ≤ t ∧ t < clock.tick (step.hold + 1) :=
  ⟨checked.after_tick.trans live.1, live.2.trans_le checked.by_next_tick⟩

theorem switch_at_own_tick (checked : step.Checked clock) (switch : step.selected.kind = .hold) :
    step.selected.time = clock.tick (step.hold + 1) ∧ step.nextHold = step.hold + 1 := by
  exact ⟨congrArg Root.time (checked.switch_is_pending switch), by simp [ClockStep.nextHold, switch]⟩

theorem face_before_tick (checked : step.Checked clock) (crosses : step.selected.kind = .face) :
    step.selected.time < clock.tick (step.hold + 1) ∧ step.nextHold = step.hold := by
  have onFace : step.selected ≠ clock.pending step.hold := by
    intro same
    have kind := congrArg Root.kind same
    rw [crosses] at kind
    by_cases next : step.hold + 1 < clock.holds <;> simp [Schedule.pending, next] at kind
  have ordered := checked.earliest (checked.pending_checked.resolve_left onFace)
  refine ⟨?_, by simp [ClockStep.nextHold, crosses]⟩
  rcases ordered with strict | ⟨_, physical, _⟩
  · exact strict
  · simp [crosses, GuardKind.priority] at physical

end ClockStep.Checked

/-- The same exact time and hold are carried across each adjacent segment.
A nonterminal step either consumes its own tick or crosses a fluid face. -/
inductive Itinerary (clock : Schedule) : ℝ → Nat → List ClockStep → Root → Prop
  | terminal {step : ClockStep}
      (checked : step.Checked clock) (physical : step.selected.kind.priority < 4) :
      Itinerary clock step.start step.hold [step] step.selected
  | prepend {step : ClockStep} {rest : List ClockStep} {terminal : Root}
      (checked : step.Checked clock) (continues : step.selected.kind = .hold ∨
        step.selected.kind = .face)
      (suffix : Itinerary clock step.selected.time step.nextHold rest terminal) :
      Itinerary clock step.start step.hold (step :: rest) terminal

namespace Itinerary

variable {clock : Schedule} {start : ℝ} {hold : Nat} {steps : List ClockStep} {root : Root}

theorem member_checked (trace : Itinerary clock start hold steps root)
    {step : ClockStep} (member : step ∈ steps) : step.Checked clock := by
  induction trace with
  | terminal checked _ =>
    simpa only [List.mem_singleton.mp member] using checked
  | prepend checked _ _ later =>
    rcases List.mem_cons.mp member with same | member
    · exact same ▸ checked
    · exact later member

theorem time_covered (trace : Itinerary clock start hold steps root) :
    start ≤ root.time ∧ root.time ≤ clock.tick clock.holds ∧ root.kind.priority < 4 ∧
      ∀ t ∈ Ico start root.time, ∃ step ∈ steps, t ∈ Ico step.start step.selected.time ∧
        clock.tick step.hold ≤ t ∧ t < clock.tick (step.hold + 1) := by
  induction trace with
  | terminal checked physical =>
    exact ⟨checked.nonnegative_step, checked.by_deadline, physical,
      fun t live => ⟨_, by simp, live, checked.on_own_clock live⟩⟩
  | @prepend step rest terminal checked _ _ later =>
    refine ⟨checked.nonnegative_step.trans later.1, later.2.1, later.2.2.1, ?_⟩
    intro t live
    by_cases before : t < step.selected.time
    · exact ⟨step, by simp, ⟨live.1, before⟩, checked.on_own_clock ⟨live.1, before⟩⟩
    · obtain ⟨owner, member, inStep, onClock⟩ :=
        later.2.2.2 t ⟨le_of_not_gt before, live.2⟩
      exact ⟨owner, List.mem_cons_of_mem _ member, inStep, onClock⟩

/-- A continuous event model must cover every physical event in a segment's
live interval by a checked competing root no later than that event. With
this premise, the finite itinerary excludes all earlier physical terminals. -/
theorem first_physical_event (trace : Itinerary clock start hold steps root)
    {occurs : Root → Prop} (terminal : occurs root)
    (complete : ∀ step ∈ steps, ∀ other, occurs other →
      other.time ∈ Ico step.start step.selected.time →
      ∃ witness ∈ step.competitors, witness.time ≤ other.time) :
    occurs root ∧ root.kind.priority < 4 ∧ root.time ≤ clock.tick clock.holds ∧
      ∀ other, occurs other → start ≤ other.time → root.time ≤ other.time := by
  obtain ⟨_, deadline, physical, covered⟩ := trace.time_covered
  refine ⟨terminal, physical, deadline, ?_⟩
  intro other occursOther notBefore
  by_contra! earlier
  obtain ⟨step, member, live, _⟩ := covered other.time ⟨notBefore, earlier⟩
  obtain ⟨witness, tested, noLater⟩ := complete step member other occursOther live
  have elected := (trace.member_checked member).earliest tested
  exact live.2.not_ge (elected.time_le.trans noLater)

/-- Coarse and fine itineraries can have different cells and transition times.
Whenever both are live at the same physical time, the hold index agrees. -/
theorem same_physical_hold {coarse fine : List ClockStep} {coarseRoot fineRoot : Root}
    (coarseTrace : Itinerary clock 0 0 coarse coarseRoot)
    (fineTrace : Itinerary clock 0 0 fine fineRoot)
    {c f : ClockStep} (coarseMember : c ∈ coarse) (fineMember : f ∈ fine)
    {t : ℝ} (coarseLive : t ∈ Ico c.start c.selected.time) (fineLive : t ∈ Ico f.start f.selected.time) :
    c.hold = f.hold :=
  clock.hold_unique ((coarseTrace.member_checked coarseMember).on_own_clock coarseLive)
    ((fineTrace.member_checked fineMember).on_own_clock fineLive)

end Itinerary

end Navier.FirstGateTransferSource
