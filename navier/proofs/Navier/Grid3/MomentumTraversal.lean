import Navier.Grid3.MomentumStep
import Navier.Grid3.MomentumSquares

/-!
Finite histories of the actual eligibility and ordinary row transitions.
The same frozen fields and one unsupplied credit account are retained throughout.
Native shell association, polling, consuming return and installation remain external.
-/

open Aeneas Aeneas.Std Result NavierMomentumStepSource
open NavierMomentumStepSource.cartesian.grid3
open NavierMomentumStepSource.cartesian.stokes3.momentum.capture
open NavierMomentumStepSource.cartesian.stokes3.squares.step
open Navier.SourceProofs.Arithmetic
open NavierGrid3Source.cartesian.grid3.layout
open Navier.Grid3.FaceTable
open Navier.Grid3.MomentumStep
open Navier.Grid3.MomentumStep.Shared
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumTraversal

noncomputable section

/-- Historical outcomes carry no installation capability. -/
inductive Event where
  | idle
  | cursor (error : CursorError)
  | refused (error : StepError)
  | accepted

/-- Only reached attempts spend a unit; failed debit does not reach a row. -/
def Event.cost : Event → Nat
  | .idle | .cursor _ | .refused (.Budget _) => 0
  | .refused .Capture | .refused (.Evaluation _) | .refused (.Accumulation _) | .accepted => 1

def Event.success : Event → Nat
  | .accepted => 1
  | _ => 0

def cost (events : List Event) : Nat := (events.map Event.cost).sum

def successes (events : List Event) : Nat := (events.map Event.success).sum

/-- A retryable reached refusal spends credit without extending the invariant. -/
def Event.reachedRefusal : Event → Nat
  | .refused .Capture | .refused (.Evaluation _) | .refused (.Accumulation _) => 1
  | _ => 0

def reachedRefusals (events : List Event) : Nat := (events.map Event.reachedRefusal).sum

/-- Accepted-row counts cannot replace the reached-attempt ledger. -/
theorem cost_decomposition (events : List Event) :
    cost events = successes events + reachedRefusals events := by
  induction events with
  | nil => simp only [cost, successes, reachedRefusals, List.map_nil, List.sum_nil,
      Nat.zero_add]
  | cons event events prior =>
    have one : event.cost = event.success + event.reachedRefusal := by
      cases event with
      | idle => rfl
      | cursor error => rfl
      | accepted => rfl
      | refused error => cases error <;> rfl
    simp only [cost, successes, reachedRefusals, List.map_cons, List.sum_cons] at *
    omega

/-- Each attempt takes its face from the actual returned cursor. -/
inductive History (grid : Grid3) (fields : MomentumFields3)
    (limit initialCredit : Std.U64) :
    List Event → Std.U64 → reference.squares.RowSquares → Prop where
  | start (sum : reference.squares.RowSquares)
      (actual : NavierArithmeticSource.reference.squares.RowSquares.new limit = ok sum) :
      History grid fields limit initialCredit [] initialCredit sum
  | idle {events : List Event} {credit : Std.U64} {sum : reference.squares.RowSquares}
      (prior : History grid fields limit initialCredit events credit sum) (quota : Std.Usize)
      (actual : cartesian.stokes3.squares.step.next_face sum quota = ok (.Ok none)) :
      History grid fields limit initialCredit (events ++ [.idle]) credit sum
  | cursor {events : List Event} {credit : Std.U64} {sum : reference.squares.RowSquares}
      (prior : History grid fields limit initialCredit events credit sum) (quota : Std.Usize)
      (error : CursorError)
      (actual : cartesian.stokes3.squares.step.next_face sum quota = ok (.Err error)) :
      History grid fields limit initialCredit (events ++ [.cursor error]) credit sum
  | refused {events : List Event} {credit nextCredit : Std.U64}
      {sum nextSum : reference.squares.RowSquares}
      (prior : History grid fields limit initialCredit events credit sum)
      (quota face : Std.Usize) (cancelled : Bool) (error : StepError)
      (eligible : cartesian.stokes3.squares.step.next_face sum quota = ok (.Ok (some face)))
      (actual : cartesian.stokes3.squares.step.step_row grid fields face cancelled credit sum =
        ok (.Err error, nextCredit, nextSum)) :
      History grid fields limit initialCredit (events ++ [.refused error]) nextCredit nextSum
  | accepted {events : List Event} {credit nextCredit : Std.U64}
      {sum nextSum : reference.squares.RowSquares}
      (prior : History grid fields limit initialCredit events credit sum)
      (quota face : Std.Usize) (cancelled : Bool)
      (eligible : cartesian.stokes3.squares.step.next_face sum quota = ok (.Ok (some face)))
      (actual : cartesian.stokes3.squares.step.step_row grid fields face cancelled credit sum =
        ok (.Ok (), nextCredit, nextSum)) :
      History grid fields limit initialCredit (events ++ [.accepted]) nextCredit nextSum

private theorem cost_append (events : List Event) (event : Event) :
    cost (events ++ [event]) = cost events + event.cost := by
  simp only [cost, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

private theorem successes_append (events : List Event) (event : Event) :
    successes (events ++ [event]) = successes events + event.success := by
  simp only [successes, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

/-- A prefix contains each canonical face exactly once in increasing order. -/
def Canonical (grid : Layout3) (visits : List (Faces grid × reference.triple.Row)) : Prop :=
  visits.map (fun visit => visit.1.val) = List.range visits.length

private theorem canonical_start (grid : Layout3) : Canonical grid [] := rfl

private theorem canonical_append (grid : Layout3)
    (visits : List (Faces grid × reference.triple.Row)) (face : Faces grid)
    (row : reference.triple.Row) (prior : Canonical grid visits)
    (next : face.val = visits.length) : Canonical grid (visits ++ [(face, row)]) := by
  simp only [Canonical, List.map_append, List.map_singleton, List.length_append,
    List.length_singleton]
  rw [prior, next, List.range_succ]

/-- Completion turns the derived prefix into the exact finite face carrier. -/
theorem canonical_complete (grid : Layout3)
    (visits : List (Faces grid × reference.triple.Row)) (canonical : Canonical grid visits)
    (complete : visits.length = grid.faces.val) :
    visits.map Prod.fst = List.ofFn (fun face : Faces grid => face) := by
  unfold Canonical at canonical
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_ofFn] using complete
  · intro index left right
    apply Fin.ext
    have inside : index < visits.length := by simpa only [List.length_map] using left
    have value : visits[index].1.val = index := by
      have bound : index < (visits.map (fun visit => visit.1.val)).length := by
        simpa only [List.length_map] using inside
      have same : (visits.map (fun visit => visit.1.val))[index]'bound = index := by
        simp only [canonical, List.getElem_range]
      simpa only [List.getElem_map] using same
    simpa only [List.getElem_map, List.getElem_ofFn] using value

/-- The prefix binds canonical visits to actual capture and append calls. -/
structure Prefix (grid : Grid3) (fields : MomentumFields3) (limit initialCredit : Std.U64)
    (events : List Event) (credit : Std.U64) (sum : reference.squares.RowSquares)
    (visits : List (Faces grid.layout × reference.triple.Row)) : Prop where
  canonical : Canonical grid.layout visits
  reachable : RowSquares.Reachable limit (visits.map Prod.snd) sum
  captured : ∀ visit ∈ visits,
    CapturedRow grid fields (wordOfFin grid.layout.faces visit.1) visit.2
  successful : visits.length = successes events
  debited : initialCredit.val = credit.val + cost events

/-- Input interpretation connects the actual row call to finite momentum. -/
theorem captured_source (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (c rate : NavierGrid3Source.cartesian.grid3.Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid.layout → ℝ) (p : Cells grid.layout → ℝ)
    (binding : MomentumCapture.FieldBinding grid.layout fields shapes c rate tau old u force p)
    (face : Faces grid.layout) (row : reference.triple.Row)
    (capture : CapturedRow grid fields (wordOfFin grid.layout.faces face) row) :
    MomentumSquares.SourceFaceRow grid.layout admitted c rate tau old u force p face row := by
  obtain ⟨terms, ⟨stencil, words, constructed, captured, assembled⟩, evaluated⟩ := capture
  have constructed' : NavierGrid3Source.cartesian.grid3.stencil.MomentumStencil3.new
      grid.layout (wordOfFin grid.layout.faces face) = ok (some stencil) := by
    simpa only [NavierMomentumStepSource.cartesian.grid3.Grid3.momentum_stencil,
      cartesian_grid3_stencil_MomentumStencil3_new_shared] using constructed
  have captured' : NavierMomentumCaptureSource.cartesian.stokes3.momentum.capture.MomentumFields3.words
      fields stencil = ok words := by
    simpa only [cartesian_stokes3_momentum_capture_MomentumFields3_words_shared] using captured
  have assembled' : NavierArithmeticSource.reference.momentum.MomentumWords.terms words =
      ok terms := by
    simpa only [reference_momentum_MomentumWords_terms_shared] using assembled
  have evaluated' : NavierArithmeticSource.reference.triple.evaluate terms.to_slice = ok (.Ok row) := by
    simpa only [reference_triple_evaluate_shared] using evaluated
  refine ⟨stencil, words, terms, constructed', assembled', evaluated', ?_⟩
  exact MomentumCapture.captured_fields grid.layout admitted face fields shapes stencil
    (MomentumStencil.new_correspondence grid.layout admitted face stencil constructed')
    words captured' c rate tau old u force p binding

private theorem refused_event (grid : Grid3) (fields : MomentumFields3) (face : Std.Usize)
    (cancelled : Bool) (credit nextCredit : Std.U64)
    (sum nextSum : reference.squares.RowSquares) (error : StepError)
    (outcome : StepOutcome grid fields face cancelled credit sum
      (.Err error, nextCredit, nextSum)) :
    nextSum = sum ∧ credit.val = nextCredit.val + (Event.refused error).cost := by
  cases error with
  | Budget error =>
    obtain ⟨_, debit, retained⟩ := outcome
    have unchanged : nextCredit = credit := by
      cases error with
      | Cancelled => exact debit.2
      | Work => exact debit.2.2
    refine ⟨retained, ?_⟩
    simp only [Event.cost, unchanged, Nat.add_zero]
  | Capture =>
    obtain ⟨charged, _, retained⟩ := outcome
    exact ⟨retained, charged.2.2.symm⟩
  | Evaluation error =>
    obtain ⟨charged, retained, _⟩ := outcome
    exact ⟨retained, charged.2.2.symm⟩
  | Accumulation error =>
    obtain ⟨charged, row, capture, pushed, push, retained⟩ := outcome
    exact ⟨retained, charged.2.2.symm⟩

private theorem captured_valid (grid : Grid3) (fields : MomentumFields3)
    (face : Std.Usize) (row : reference.triple.Row)
    (capture : CapturedRow grid fields face row) : RowSquares.RowValid row := by
  obtain ⟨terms, _, evaluated⟩ := capture
  apply RowSquares.evaluated_valid terms.to_slice row
  simpa only [reference_triple_evaluate_shared] using evaluated

private theorem prefix_accepted (grid : Grid3) (fields : MomentumFields3)
    (limit initialCredit : Std.U64) (events : List Event) (credit nextCredit : Std.U64)
    (sum nextSum : reference.squares.RowSquares)
    (visits : List (Faces grid.layout × reference.triple.Row))
    (prior : Prefix grid fields limit initialCredit events credit sum visits)
    (limit_eq : limit.val = grid.layout.faces.val) (quota face : Std.Usize) (cancelled : Bool)
    (eligible : cartesian.stokes3.squares.step.next_face sum quota = ok (.Ok (some face)))
    (outcome : StepOutcome grid fields face cancelled credit sum (.Ok (), nextCredit, nextSum)) :
    ∃ more, Prefix grid fields limit initialCredit (events ++ [.accepted]) nextCredit nextSum more := by
  have cursor := next_face_success sum quota face eligible
  have exact_prefix := RowSquares.reachable_exact limit (visits.map Prod.snd) sum prior.reachable
  have count : sum.count.val = visits.length := by
    simpa only [List.length_map] using exact_prefix.2.1
  have inside : face.val < grid.layout.faces.val := by
    rw [cursor.2.2]
    simpa only [exact_prefix.1, limit_eq] using cursor.2.1
  let index : Faces grid.layout := ⟨face.val, inside⟩
  have word : wordOfFin grid.layout.faces index = face := by
    apply UScalar.eq_of_val_eq
    exact wordOfFin_val grid.layout.faces index
  obtain ⟨charged, row, capture, pushed, _⟩ := outcome
  refine ⟨visits ++ [(index, row)], ?_⟩
  constructor
  · apply canonical_append grid.layout visits index row prior.canonical
    exact cursor.2.2.trans count
  · simpa only [List.map_append, List.map_singleton] using
      (RowSquares.Reachable.push prior.reachable (captured_valid grid fields face row capture) pushed)
  · intro visit member
    rcases List.mem_append.mp member with earlier | last
    · exact prior.captured visit earlier
    · have same : visit = (index, row) := by simpa only [List.mem_singleton] using last
      subst visit
      simpa only [word] using capture
  · rw [List.length_append, List.length_singleton, successes_append, Event.success]
    exact congrArg (fun value => value + 1) prior.successful
  · rw [cost_append, Event.cost]
    have debited := prior.debited
    have reached : nextCredit.val + 1 = credit.val := charged.2.2
    omega

private theorem history_prefix_with (grid : Grid3) (fields : MomentumFields3)
    (limit initialCredit : Std.U64) (limit_eq : limit.val = grid.layout.faces.val)
    (outcomes : ∀ (face : Std.Usize) (cancelled : Bool) (credit : Std.U64)
      (sum : reference.squares.RowSquares)
      (returned : core.result.Result Unit StepError × Std.U64 × reference.squares.RowSquares),
      cartesian.stokes3.squares.step.step_row grid fields face cancelled credit sum = ok returned →
      StepOutcome grid fields face cancelled credit sum returned)
    (events : List Event) (credit : Std.U64) (sum : reference.squares.RowSquares)
    (history : History grid fields limit initialCredit events credit sum) :
    ∃ visits, Prefix grid fields limit initialCredit events credit sum visits := by
  induction history with
  | start sum actual =>
    refine ⟨[], canonical_start grid.layout, .new sum actual, ?_, rfl, ?_⟩
    · intro visit member
      cases member
    · simp only [cost, List.map_nil, List.sum_nil, Nat.add_zero]
  | idle prior quota actual induction =>
    obtain ⟨visits, invariant⟩ := induction
    refine ⟨visits, invariant.canonical, invariant.reachable, invariant.captured, ?_, ?_⟩
    · simpa only [successes_append, Event.success, Nat.add_zero] using invariant.successful
    · simpa only [cost_append, Event.cost, Nat.add_zero] using invariant.debited
  | cursor prior quota error actual induction =>
    obtain ⟨visits, invariant⟩ := induction
    refine ⟨visits, invariant.canonical, invariant.reachable, invariant.captured, ?_, ?_⟩
    · simpa only [successes_append, Event.success, Nat.add_zero] using invariant.successful
    · simpa only [cost_append, Event.cost, Nat.add_zero] using invariant.debited
  | @refused events credit nextCredit sum nextSum prior quota face cancelled error eligible actual induction =>
    obtain ⟨visits, invariant⟩ := induction
    obtain ⟨retained, debited⟩ := refused_event grid fields face cancelled credit nextCredit
      sum nextSum error (outcomes face cancelled credit sum _ actual)
    subst nextSum
    refine ⟨visits, invariant.canonical, invariant.reachable, invariant.captured, ?_, ?_⟩
    · simpa only [successes_append, Event.success, Nat.add_zero] using invariant.successful
    · rw [cost_append]
      have original := invariant.debited
      omega
  | @accepted events credit nextCredit sum nextSum prior quota face cancelled eligible actual induction =>
    obtain ⟨visits, invariant⟩ := induction
    exact prefix_accepted grid fields limit initialCredit events credit nextCredit sum nextSum
      visits invariant limit_eq quota face cancelled eligible (outcomes face cancelled credit sum _ actual)

/-- Actual ordinary calls derive canonical capture, exact prefix and spent credit. -/
theorem history_prefix (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (limit initialCredit : Std.U64) (limit_eq : limit.val = grid.layout.faces.val)
    (events : List Event) (credit : Std.U64) (sum : reference.squares.RowSquares)
    (history : History grid fields limit initialCredit events credit sum) :
    ∃ visits, Prefix grid fields limit initialCredit events credit sum visits :=
  history_prefix_with grid fields limit initialCredit limit_eq
    (fun face cancelled remaining prior returned actual =>
      step_row_returned grid admitted fields shapes face cancelled remaining prior returned actual)
    events credit sum history

/-- The returned account includes both accepted rows and reached refusals. -/
theorem history_accounted (grid : Grid3) (admitted : AdmittedIntegerLayout grid.layout)
    (fields : MomentumFields3) (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (limit initialCredit : Std.U64) (limit_eq : limit.val = grid.layout.faces.val)
    (events : List Event) (credit : Std.U64) (sum : reference.squares.RowSquares)
    (history : History grid fields limit initialCredit events credit sum) :
    sum.limit = limit ∧ sum.count.val = successes events ∧
      initialCredit.val = credit.val + successes events + reachedRefusals events ∧
      cost events ≤ initialCredit.val := by
  obtain ⟨visits, invariant⟩ :=
    history_prefix grid admitted fields shapes limit initialCredit limit_eq events credit sum history
  have exact_prefix := RowSquares.reachable_exact limit (visits.map Prod.snd) sum invariant.reachable
  have count : sum.count.val = successes events := by
    simpa only [List.length_map, invariant.successful] using exact_prefix.2.1
  have account := invariant.debited
  have decomposition := cost_decomposition events
  exact ⟨exact_prefix.1, count, by omega, by omega⟩

/-- Complete actual histories discharge the former arbitrary face-trace premise. -/
theorem complete_momentum_squares (grid : Grid3)
    (admitted : AdmittedIntegerLayout grid.layout) (fields : MomentumFields3)
    (shapes : MomentumCapture.FieldShapes grid.layout fields)
    (c rate : NavierGrid3Source.cartesian.grid3.Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid.layout → ℝ) (p : Cells grid.layout → ℝ)
    (binding : MomentumCapture.FieldBinding grid.layout fields shapes c rate tau old u force p)
    (limit initialCredit : Std.U64) (limit_eq : limit.val = grid.layout.faces.val)
    (events : List Event) (credit : Std.U64) (sum : reference.squares.RowSquares)
    (history : History grid fields limit initialCredit events credit sum)
    (complete : sum.count.val = limit.val) :
    sum.limit = limit ∧ sum.count.val = grid.layout.faces.val ∧
      initialCredit.val = credit.val + successes events + reachedRefusals events ∧
      (denote sum.numerator : ℝ) / 2 ^ 6444 =
        ∑ face : Faces grid.layout,
          (Semantics.PeriodicStokesResidual.scaledMomentum
            (Viscosity.model grid.layout admitted rate) (FaceTable.model grid.layout admitted c)
            tau old u force p face) ^ 2 := by
  obtain ⟨visits, invariant⟩ :=
    history_prefix grid admitted fields shapes limit initialCredit limit_eq events credit sum history
  have exact_prefix := RowSquares.reachable_exact limit (visits.map Prod.snd) sum invariant.reachable
  have length : visits.length = grid.layout.faces.val := by
    simpa only [List.length_map, complete, limit_eq] using exact_prefix.2.1.symm
  have source : ∀ visit ∈ visits,
      MomentumSquares.SourceFaceRow grid.layout admitted c rate tau old u force p visit.1 visit.2 := by
    intro visit member
    exact captured_source grid admitted fields shapes c rate tau old u force p binding
      visit.1 visit.2 (invariant.captured visit member)
  have full := MomentumSquares.complete_momentum_squares grid.layout admitted c rate tau old u force p
    limit visits sum limit_eq (canonical_complete grid.layout visits invariant.canonical length)
    invariant.reachable source
  have account := invariant.debited
  have decomposition := cost_decomposition events
  exact ⟨full.1, full.2.1, by omega, full.2.2.2⟩

end
end Navier.Grid3.MomentumTraversal

/-- info: 'Navier.Grid3.MomentumTraversal.Event' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.Event

/-- info: 'Navier.Grid3.MomentumTraversal.Event.cost' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.Event.cost

/-- info: 'Navier.Grid3.MomentumTraversal.Event.success' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.Event.success

/-- info: 'Navier.Grid3.MomentumTraversal.Event.reachedRefusal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.Event.reachedRefusal

/-- info: 'Navier.Grid3.MomentumTraversal.cost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.cost

/-- info: 'Navier.Grid3.MomentumTraversal.successes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.successes

/-- info: 'Navier.Grid3.MomentumTraversal.reachedRefusals' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.reachedRefusals

/-- info: 'Navier.Grid3.MomentumTraversal.History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.History

/-- info: 'Navier.Grid3.MomentumTraversal.Canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.Canonical

/-- info: 'Navier.Grid3.MomentumTraversal.Prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.Prefix

/-- info: 'Navier.Grid3.MomentumTraversal.cost_decomposition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.cost_decomposition

/-- info: 'Navier.Grid3.MomentumTraversal.canonical_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.canonical_complete

/-- info: 'Navier.Grid3.MomentumTraversal.captured_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.captured_source

/-- info: 'Navier.Grid3.MomentumTraversal.history_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.history_prefix

/-- info: 'Navier.Grid3.MomentumTraversal.history_accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.history_accounted

/-- info: 'Navier.Grid3.MomentumTraversal.complete_momentum_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumTraversal.complete_momentum_squares
