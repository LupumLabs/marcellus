import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Image
import Navier.Semantics.ObservationClosure

/-!
Joint ordinary returns for a declared request protocol. These are mathematical
outcomes, not live execution capabilities. No totality, numerical adequacy or
interpretation of unrestricted dependent effects is assumed.
-/

namespace Navier.Semantics.OperationalOutcome

universe u v w e r t

section Joint

variable {Index : Type u}

/-- The payload and successor belong to the same actual returned index. -/
structure Return (State : Index → Type v) (Value : Index → Type w) where
  index : Index
  value : Value index
  state : State index

inductive Outcome (State : Index → Type v) (Value : Index → Type w)
    (Error : Index → Type e) where
  | returned : Return State Value → Outcome State Value Error
  | refused : Return State Error → Outcome State Value Error

abbrev Transition (Request : Index → Type r) (State : Index → Type v)
    (Value : Index → Type w) (Error : Index → Type e) :=
  ∀ index, Request index → State index → Set (Outcome State Value Error)

variable {Request : Index → Type r} {State : Index → Type v}
  {Value : Index → Type w} {Error : Index → Type e} {Next : Index → Type t}

/-- Composition retains the successful producer's complete return. -/
inductive Sequence (State : Index → Type v) (Value : Index → Type w)
    (Next : Index → Type t) (Error : Index → Type e) where
  | refused : Return State Error → Sequence State Value Next Error
  | continued : Return State Value → Outcome State Next Error → Sequence State Value Next Error

/-- Exact powerset lifting retains correlations within every possible outcome. -/
def post (step : Transition Request State Value Error) {index : Index}
    (request : Request index) (states : Set (State index)) :
    Set (Outcome State Value Error) :=
  {outcome | ∃ state ∈ states, outcome ∈ step index request state}

/-- Support compatibility preserves the declared tests on complete ordinary outcomes. -/
theorem post_observation_iff {Test Observation OutcomeTest OutcomeObservation : Type*}
    (step : Transition Request State Value Error) {index : Index} (request : Request index)
    (observe : Test → State index → Observation) (tests : Set Test)
    (observeOutcome : OutcomeTest → Outcome State Value Error → OutcomeObservation)
    (outcomeTests : Set OutcomeTest) :
    (∀ states, post step request (observationClosure observe tests states) ⊆
      observationClosure observeOutcome outcomeTests (post step request states)) ↔
    (∀ x y, agreesOn observe tests x y → ∀ outcome ∈ step index request y,
      ∃ previous ∈ step index request x,
        agreesOn observeOutcome outcomeTests previous outcome) :=
  observation_support_iff observe tests observeOutcome outcomeTests (step index request)

def SoundOn (protocol : ∀ index, Set (Request index))
    (step : Transition Request State Value Error)
    (predict : ∀ index, Request index → Set (State index) →
      Set (Outcome State Value Error)) : Prop :=
  ∀ index request, request ∈ protocol index →
    ∀ state states, state ∈ states → step index request state ⊆ predict index request states

theorem post_sound (protocol : ∀ index, Set (Request index))
    (step : Transition Request State Value Error) :
    SoundOn protocol step (fun _ request states => post step request states) := by
  intro index request _ state states member outcome occurs
  exact ⟨state, member, occurs⟩

theorem restrict_sound {small large : ∀ index, Set (Request index)}
    {step : Transition Request State Value Error}
    {predict : ∀ index, Request index → Set (State index) → Set (Outcome State Value Error)}
    (included : ∀ index, small index ⊆ large index)
    (sound : SoundOn large step predict) : SoundOn small step predict := by
  intro index request permitted
  exact sound index request (included index permitted)

/-- The continuation is indexed by the whole actual successful return. -/
def andThen (first : Set (Outcome State Value Error))
    (next : Return State Value → Set (Outcome State Next Error)) :
    Set (Sequence State Value Next Error) :=
  fun sequence => match sequence with
    | .refused refusal => Outcome.refused refusal ∈ first
    | .continued returned outcome => Outcome.returned returned ∈ first ∧ outcome ∈ next returned

theorem andThen_mono {first summary : Set (Outcome State Value Error)}
    {next approximation : Return State Value → Set (Outcome State Next Error)}
    (covered : first ⊆ summary)
    (continuations : ∀ returned, Outcome.returned returned ∈ first →
      next returned ⊆ approximation returned) :
    andThen first next ⊆ andThen summary approximation := by
  intro sequence occurs
  cases sequence with
  | refused refusal => exact covered occurs
  | continued returned outcome =>
    exact ⟨covered occurs.1, continuations returned occurs.1 occurs.2⟩

theorem andThen_protocol_sound
    {protocol : ∀ index, Set (Request index)}
    {step : Transition Request State Next Error}
    {predict : ∀ index, Request index → Set (State index) → Set (Outcome State Next Error)}
    {first summary : Set (Outcome State Value Error)}
    (choose : ∀ returned : Return State Value,
      {request : Request returned.index // request ∈ protocol returned.index})
    (states : ∀ returned : Return State Value, Set (State returned.index))
    (covered : first ⊆ summary)
    (retained : ∀ returned, Outcome.returned returned ∈ first → returned.state ∈ states returned)
    (sound : SoundOn protocol step predict) :
    andThen first (fun returned => step returned.index (choose returned).val returned.state) ⊆
      andThen summary (fun returned => predict returned.index (choose returned).val (states returned)) := by
  apply andThen_mono covered
  intro returned occurs
  exact sound returned.index (choose returned).val (choose returned).property
    returned.state (states returned) (retained returned occurs)

theorem andThen_refusal (refusal : Return State Error)
    (next : Return State Value → Set (Outcome State Next Error)) :
    andThen ({.refused refusal} : Set (Outcome State Value Error)) next =
      {Sequence.refused refusal} := by
  ext sequence
  change andThen {Outcome.refused refusal} next sequence ↔ _
  cases sequence <;> simp [andThen]

theorem andThen_return (returned : Return State Value)
    (next : Return State Value → Set (Outcome State Next Error)) :
    andThen ({.returned returned} : Set (Outcome State Value Error)) next =
      Sequence.continued returned '' next returned := by
  ext sequence
  change andThen {Outcome.returned returned} next sequence ↔ _
  cases sequence <;> simp [andThen, eq_comm, and_comm]
  rintro rfl
  rfl

end Joint

namespace Packet

inductive Salt where
  | suspended (location : Bool)
  | dissolved (location : Bool)
  deriving DecidableEq

structure Field where
  salt : Salt
  warm : Bool
  deriving DecidableEq

def observation (field : Field) : Option Bool :=
  match field.salt with
  | .suspended _ => none
  | .dissolved location => some location

inductive Request where
  | solve
  | release
  | chargedRefusal
  deriving DecidableEq

inductive Refusal where
  | budget
  | noPacket
  | provider
  deriving DecidableEq

abbrev State (_ : Nat) := Field
abbrev Value (_ : Nat) := Option Bool
abbrev Error (_ : Nat) := Refusal
abbrev Result := Outcome State Value Error

/-- Solve preserves allowance on refusal; chargedRefusal retains attempted-work debit. -/
def execute (budget : Nat) (request : Request) (field : Field) : Result :=
  match request with
  | .solve =>
    let cost := if field.warm then 1 else 2
    if budget < cost then .refused ⟨budget, .budget, field⟩
    else .returned ⟨budget - cost, observation field, {field with warm := true}⟩
  | .release =>
    match field.salt with
    | .dissolved _ => .refused ⟨budget, .noPacket, field⟩
    | .suspended location =>
      if budget = 0 then .refused ⟨budget, .budget, field⟩
      else .returned ⟨budget - 1, some location, {field with salt := .dissolved location}⟩
  | .chargedRefusal =>
    if budget = 0 then .refused ⟨budget, .budget, field⟩
    else .refused ⟨budget - 1, .provider, field⟩

def step : Transition (fun _ : Nat => Request) State Value Error :=
  fun budget request field => {execute budget request field}

def cold (location : Bool) : Field := ⟨.suspended location, false⟩
def warm (location : Bool) : Field := ⟨.suspended location, true⟩

def afterSolve (location : Bool) (budget : Nat) : Return State Value :=
  ⟨budget, none, warm location⟩

def releaseNext (returned : Return State Value) : Set Result :=
  {execute returned.index .release returned.state}

theorem equal_readouts_different_release :
    observation (cold false) = observation (cold true) ∧
      execute 1 .release (cold false) ≠ execute 1 .release (cold true) := by
  simp [observation, cold, execute]

theorem no_release_outcome_from_observation :
    ¬ ∃ upgrade : Option Bool → Result,
      ∀ field, execute 1 .release field = upgrade (observation field) := by
  rintro ⟨upgrade, agrees⟩
  exact equal_readouts_different_release.2 ((agrees (cold false)).trans
    ((congrArg upgrade equal_readouts_different_release.1).trans (agrees (cold true)).symm))

theorem same_readout_different_returned_budget :
    observation (cold false) = observation (warm false) ∧
      execute 2 .solve (cold false) = .returned (afterSolve false 0) ∧
      execute 2 .solve (warm false) = .returned (afterSolve false 1) := by
  simp [observation, cold, warm, execute, afterSolve]

/-- A refusal stays distinguishable from a successful zero balance. -/
def returnedBudget : Result → Option Nat
  | .returned returned => some returned.index
  | .refused _ => none

theorem solve_not_observation_compatible (budget : Nat)
    (small : budget = 1 ∨ budget = 2) :
    ¬ ∀ states, post step (index := budget) .solve
        (observationClosure (fun (_ : Unit) => observation) Set.univ states) ⊆
      observationClosure (fun (_ : Unit) => returnedBudget) Set.univ
        (post step (index := budget) .solve states) := by
  rw [post_observation_iff step (index := budget) .solve
    (fun (_ : Unit) => observation) Set.univ (fun (_ : Unit) => returnedBudget) Set.univ]
  intro compatible
  have same : agreesOn (fun (_ : Unit) => observation) Set.univ
      (cold false) (warm false) := fun _ _ => rfl
  obtain ⟨previous, member, related⟩ := compatible (cold false) (warm false) same
    (execute budget .solve (warm false)) (Set.mem_singleton _)
  have previousEq : previous = execute budget .solve (cold false) := member
  have equality := related () (Set.mem_univ ())
  rw [previousEq] at equality
  rcases small with rfl | rfl <;>
    simp [returnedBudget, execute, cold, warm] at equality

theorem cold_continuation_refuses :
    andThen (step 2 .solve (cold false)) releaseNext =
      {Sequence.continued (afterSolve false 0) (.refused ⟨0, .budget, warm false⟩)} := by
  change andThen {Outcome.returned (afterSolve false 0)} releaseNext = _
  rw [andThen_return]
  simp [releaseNext, afterSolve, execute, warm]

theorem warm_continuation_releases :
    andThen (step 2 .solve (warm false)) releaseNext =
      {Sequence.continued (afterSolve false 1) (.returned ⟨0, some false, ⟨.dissolved false, true⟩⟩)} := by
  change andThen {Outcome.returned (afterSolve false 1)} releaseNext = _
  rw [andThen_return]
  simp [releaseNext, afterSolve, execute, warm]

theorem cold_cannot_borrow_warm_return (returned : Return State Value) :
    Sequence.continued returned (.returned ⟨0, some false, ⟨.dissolved false, true⟩⟩ : Result) ∉
      andThen (step 2 .solve (cold false)) releaseNext := by
  rw [cold_continuation_refuses]
  simp

theorem charged_refusal_retains_successor (field : Field) :
    execute 1 .chargedRefusal field = .refused ⟨0, .provider, field⟩ := by
  rfl

theorem budget_refusal_preserves_allowance :
    execute 1 .solve (cold false) = .refused ⟨1, .budget, cold false⟩ := by
  rfl

end Packet
end Navier.Semantics.OperationalOutcome

/-- info: 'Navier.Semantics.OperationalOutcome.post_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.post_sound
/-- info: 'Navier.Semantics.OperationalOutcome.restrict_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.restrict_sound
/-- info: 'Navier.Semantics.OperationalOutcome.andThen_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.andThen_mono
/-- info: 'Navier.Semantics.OperationalOutcome.andThen_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.andThen_refusal
/-- info: 'Navier.Semantics.OperationalOutcome.andThen_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.andThen_return
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.equal_readouts_different_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.equal_readouts_different_release
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.same_readout_different_returned_budget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.same_readout_different_returned_budget
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.cold_continuation_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.cold_continuation_refuses
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.warm_continuation_releases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.warm_continuation_releases
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.cold_cannot_borrow_warm_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.cold_cannot_borrow_warm_return
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.charged_refusal_retains_successor' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.charged_refusal_retains_successor
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.budget_refusal_preserves_allowance' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.budget_refusal_preserves_allowance

/-- info: 'Navier.Semantics.OperationalOutcome.andThen_protocol_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.andThen_protocol_sound
/-- info: 'Navier.Semantics.OperationalOutcome.Packet.no_release_outcome_from_observation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.no_release_outcome_from_observation

/-- info: 'Navier.Semantics.OperationalOutcome.post_observation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.post_observation_iff

/-- info: 'Navier.Semantics.OperationalOutcome.Packet.solve_not_observation_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.OperationalOutcome.Packet.solve_not_observation_compatible
