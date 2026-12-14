import Navier.Semantics.TransportFace

/-! Sequential rounded faces on a periodic ring, including first overflow. -/

namespace Navier.Semantics.PeriodicReference

structure Input where
  cells : Nat
  rightRate : Nat
  leftRate : Nat
  source : Nat → Nat

def nextCell (input : Input) (cell : Nat) : Nat := (cell + 1) % input.cells

def faceInput (input : Input) (state : Nat → Nat) (cell : Nat) : TransportFace.Inputs :=
  ⟨input.rightRate, input.leftRate, input.source cell, input.source (nextCell input cell),
    state cell, state (nextCell input cell)⟩

def update (state : Nat → Nat) (cell next : Nat) (result : TransportFace.Update) : Nat → Nat :=
  fun index => if index = next then result.right else if index = cell then result.left else state index

inductive Prefix (input : Input) : Nat → (Nat → Nat) → Prop where
  | zero : Prefix input 0 (fun _ => 0)
  | step {cell : Nat} {state : Nat → Nat} {result : TransportFace.Update}
      (prior : Prefix input cell state) (inside : cell < input.cells)
      (face : TransportFace.Evaluates (faceInput input state cell) (.success result)) :
      Prefix input (cell + 1) (update state cell (nextCell input cell) result)

inductive Outcome where
  | success (state : Nat → Nat)
  | overflow (cell : Nat) (stage : TransportFace.Stage)

def Evaluates (input : Input) : Outcome → Prop
  | .success state => Prefix input input.cells state
  | .overflow cell stage => cell < input.cells ∧ ∃ state, Prefix input cell state ∧
      TransportFace.Evaluates (faceInput input state cell) (.overflow stage)

theorem prefix_unique {input : Input} {cell : Nat} {first second : Nat → Nat}
    (a : Prefix input cell first) (b : Prefix input cell second) : first = second := by
  induction a generalizing second with
  | zero => cases b; rfl
  | step prior inside face ih =>
    cases b with
    | step prior' _ face' =>
      have same := ih prior'
      subst same
      have equal := TransportFace.unique face face'
      cases equal
      rfl

theorem prefix_bound {input : Input} {cell : Nat} {state : Nat → Nat}
    (trace : Prefix input cell state) : cell ≤ input.cells := by
  cases trace with
  | zero => omega
  | step _ inside _ => omega

theorem next_distinct (input : Input) (minimum : 2 ≤ input.cells) (cell : Nat)
    (inside : cell < input.cells) : nextCell input cell ≠ cell := by
  unfold nextCell
  by_cases last : cell + 1 = input.cells
  · rw [last, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem earlier_success {input : Input} {count : Nat} {state : Nat → Nat}
    (trace : Prefix input count state) (cell : Nat) (earlier : cell < count) :
    ∃ before result, Prefix input cell before ∧ TransportFace.Evaluates (faceInput input before cell) (.success result) := by
  induction trace with
  | zero => omega
  | @step count state result prior inside face ih =>
    by_cases equal : cell = count
    · subst cell
      exact ⟨state, result, prior, face⟩
    · exact ih (by omega)

private theorem no_earlier_overflow {input : Input} {count cell : Nat} {state before : Nat → Nat}
    {stage : TransportFace.Stage} (trace : Prefix input count state) (earlier : cell < count)
    (prior : Prefix input cell before) (failure : TransportFace.Evaluates (faceInput input before cell) (.overflow stage)) : False := by
  obtain ⟨stateAt, result, prior', success⟩ := earlier_success trace cell earlier
  have same := prefix_unique prior prior'
  subst before
  have impossible := TransportFace.unique success failure
  cases impossible

theorem unique {input : Input} {first second : Outcome}
    (a : Evaluates input first) (b : Evaluates input second) : first = second := by
  cases first with
  | success state =>
    cases second with
    | success state' => exact congrArg Outcome.success (prefix_unique a b)
    | overflow cell stage =>
      obtain ⟨inside, before, prior, failure⟩ := b
      exact False.elim (no_earlier_overflow a inside prior failure)
  | overflow cell stage =>
    obtain ⟨inside, before, prior, failure⟩ := a
    cases second with
    | success state => exact False.elim (no_earlier_overflow b inside prior failure)
    | overflow cell' stage' =>
      obtain ⟨inside', before', prior', failure'⟩ := b
      have equal : cell = cell' := by
        by_contra different
        rcases Nat.lt_or_gt_of_ne different with earlier | later
        · exact no_earlier_overflow prior' earlier prior failure
        · exact no_earlier_overflow prior later prior' failure'
      subst cell'
      have same := prefix_unique prior prior'
      subst before'
      have stage_equal := TransportFace.unique failure failure'
      cases stage_equal
      rfl

end Navier.Semantics.PeriodicReference

/-- info: 'Navier.Semantics.PeriodicReference.nextCell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.nextCell
/-- info: 'Navier.Semantics.PeriodicReference.faceInput' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.faceInput
/-- info: 'Navier.Semantics.PeriodicReference.update' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.update
/-- info: 'Navier.Semantics.PeriodicReference.Evaluates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.Evaluates
/-- info: 'Navier.Semantics.PeriodicReference.prefix_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.prefix_unique
/-- info: 'Navier.Semantics.PeriodicReference.prefix_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.prefix_bound
/-- info: 'Navier.Semantics.PeriodicReference.next_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.next_distinct
/-- info: 'Navier.Semantics.PeriodicReference.earlier_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.earlier_success
/-- info: 'Navier.Semantics.PeriodicReference.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicReference.unique
