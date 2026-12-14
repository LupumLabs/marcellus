import Navier.Semantics.FiniteMultiplication
import Navier.Semantics.FiniteAddition

/-! A finite face step preserves every separately rounded intermediate word. -/

namespace Navier.Semantics.TransportFace

open BinaryEncoding

structure Inputs where
  rightRate : Nat
  leftRate : Nat
  leftValue : Nat
  rightValue : Nat
  leftAccumulator : Nat
  rightAccumulator : Nat

structure Update where
  flux : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

inductive Stage where
  | rightProduct | leftProduct | flux | leftAccumulator | rightAccumulator
  deriving DecidableEq

inductive Outcome where
  | success (update : Update)
  | overflow (stage : Stage)
  deriving DecidableEq

def Finite (word : Nat) : Prop := word < 2 ^ 64 ∧ word % 2 ^ 63 < Format.infinity .binary64

def Infinite (word : Nat) : Prop := word < 2 ^ 64 ∧ word % 2 ^ 63 = Format.infinity .binary64

def Continue (stage : Stage) (word : Nat) (next : Nat → Outcome → Prop) (outcome : Outcome) : Prop :=
  (Finite word ∧ next word outcome) ∨ (Infinite word ∧ outcome = .overflow stage)

def Multiply (stage : Stage) (left right : Nat) (next : Nat → Outcome → Prop) (outcome : Outcome) : Prop :=
  ∃ word, FiniteMultiplication.Product left right word ∧ Continue stage word next outcome

def Combine (operation : FiniteAddition.Operation) (stage : Stage) (left right : Nat)
    (next : Nat → Outcome → Prop) (outcome : Outcome) : Prop :=
  ∃ word, FiniteAddition.Evaluates operation left right word ∧ Continue stage word next outcome

def Evaluates (input : Inputs) (outcome : Outcome) : Prop :=
  Multiply .rightProduct input.rightRate input.leftValue (fun rightProduct =>
    Multiply .leftProduct input.leftRate input.rightValue (fun leftProduct =>
      Combine .subtract .flux rightProduct leftProduct (fun flux =>
        Combine .subtract .leftAccumulator input.leftAccumulator flux (fun left =>
          Combine .add .rightAccumulator input.rightAccumulator flux (fun right result =>
            result = .success ⟨flux, left, right⟩))))) outcome

theorem continue_unique {stage : Stage} {word : Nat} {next : Nat → Outcome → Prop}
    (unique : ∀ value first second, next value first → next value second → first = second)
    {first second : Outcome} (a : Continue stage word next first) (b : Continue stage word next second) :
    first = second := by
  rcases a with ⟨finite, a⟩ | ⟨infinite, a⟩ <;> rcases b with ⟨finite', b⟩ | ⟨infinite', b⟩
  · exact unique word first second a b
  · exact False.elim (by have := finite.2; have := infinite'.2; omega)
  · exact False.elim (by have := infinite.2; have := finite'.2; omega)
  · exact a.trans b.symm

theorem multiply_unique {stage : Stage} {left right : Nat} {next : Nat → Outcome → Prop}
    (unique : ∀ value first second, next value first → next value second → first = second)
    {first second : Outcome} (a : Multiply stage left right next first) (b : Multiply stage left right next second) :
    first = second := by
  obtain ⟨x, rounded, a⟩ := a
  obtain ⟨y, rounded', b⟩ := b
  have equal := FiniteMultiplication.unique rounded rounded'
  subst y
  exact continue_unique unique a b

theorem combine_unique {operation : FiniteAddition.Operation} {stage : Stage} {left right : Nat}
    {next : Nat → Outcome → Prop}
    (unique : ∀ value first second, next value first → next value second → first = second)
    {first second : Outcome} (a : Combine operation stage left right next first)
    (b : Combine operation stage left right next second) : first = second := by
  obtain ⟨x, rounded, a⟩ := a
  obtain ⟨y, rounded', b⟩ := b
  have equal := FiniteAddition.unique rounded rounded'
  subst y
  exact continue_unique unique a b

theorem unique {input : Inputs} {first second : Outcome}
    (a : Evaluates input first) (b : Evaluates input second) : first = second := by
  apply multiply_unique ?_ a b
  intro rightProduct
  apply fun first second => multiply_unique ?_
  intro leftProduct
  apply fun first second => combine_unique ?_
  intro flux
  apply fun first second => combine_unique ?_
  intro left
  apply fun first second => combine_unique ?_
  intro right first second a b
  exact a.trans b.symm

theorem success_trace {input : Inputs} {update : Update} (result : Evaluates input (.success update)) :
    ∃ rightProduct leftProduct,
      FiniteMultiplication.Product input.rightRate input.leftValue rightProduct ∧ Finite rightProduct ∧
      FiniteMultiplication.Product input.leftRate input.rightValue leftProduct ∧ Finite leftProduct ∧
      FiniteAddition.Evaluates .subtract rightProduct leftProduct update.flux ∧ Finite update.flux ∧
      FiniteAddition.Evaluates .subtract input.leftAccumulator update.flux update.left ∧ Finite update.left ∧
      FiniteAddition.Evaluates .add input.rightAccumulator update.flux update.right ∧ Finite update.right := by
  obtain ⟨rp, right_product, rest⟩ := result
  rcases rest with ⟨rp_finite, rest⟩ | ⟨_, bad⟩
  swap; cases bad
  obtain ⟨lp, left_product, rest⟩ := rest
  rcases rest with ⟨lp_finite, rest⟩ | ⟨_, bad⟩
  swap; cases bad
  obtain ⟨flux, difference, rest⟩ := rest
  rcases rest with ⟨flux_finite, rest⟩ | ⟨_, bad⟩
  swap; cases bad
  obtain ⟨left, subtracted, rest⟩ := rest
  rcases rest with ⟨left_finite, rest⟩ | ⟨_, bad⟩
  swap; cases bad
  obtain ⟨right, added, rest⟩ := rest
  rcases rest with ⟨right_finite, finished⟩ | ⟨_, bad⟩
  swap; cases bad
  have values : update = ⟨flux, left, right⟩ := Outcome.success.inj finished
  cases values
  exact ⟨rp, lp, right_product, rp_finite, left_product, lp_finite, difference, flux_finite,
    subtracted, left_finite, added, right_finite⟩

end Navier.Semantics.TransportFace

/-- info: 'Navier.Semantics.TransportFace.Finite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.Finite

/-- info: 'Navier.Semantics.TransportFace.Infinite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.Infinite

/-- info: 'Navier.Semantics.TransportFace.Continue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.Continue

/-- info: 'Navier.Semantics.TransportFace.Multiply' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.Multiply

/-- info: 'Navier.Semantics.TransportFace.Combine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.Combine

/-- info: 'Navier.Semantics.TransportFace.Evaluates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.Evaluates

/-- info: 'Navier.Semantics.TransportFace.continue_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.continue_unique

/-- info: 'Navier.Semantics.TransportFace.multiply_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.multiply_unique

/-- info: 'Navier.Semantics.TransportFace.combine_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.combine_unique

/-- info: 'Navier.Semantics.TransportFace.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.unique

/-- info: 'Navier.Semantics.TransportFace.success_trace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TransportFace.success_trace
