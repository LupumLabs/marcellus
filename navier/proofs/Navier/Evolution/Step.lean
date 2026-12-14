import Navier.Evolution.Call

/-! Generated transitions account for fuel without refunding refused calls. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

abbrev Cursor (C : Type) := Owner × C × alloc.vec.Vec Receipt
abbrev Returned := Owner × alloc.vec.Vec Receipt × Termination

def body (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) : Result (ControlFlow (Cursor C) Returned) :=
  Sequence.execute_loop.body cancel source before.1 before.2.1 before.2.2

def refusalCost : Termination → Nat
  | .Refused _ => 1
  | _ => 0

omit [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations] in
theorem charge_spec (fuel : hybrid.program.Fuel) :
    ∃ available next, NavierEvolutionSource.hybrid.program.Fuel.charge fuel = ok (available, next) ∧
      (if available then next.remaining.val + 1 = fuel.remaining.val
       else next = fuel ∧ fuel.remaining = 0#usize) := by
  by_cases empty : fuel.remaining = 0#usize
  · exact ⟨false, fuel, by simp! [NavierEvolutionSource.hybrid.program.Fuel.charge, empty], rfl, empty⟩
  · obtain ⟨remaining, charged, amount⟩ :=
      WP.spec_imp_exists (Usize.sub_spec (x := fuel.remaining) (y := 1#usize) (by scalar_tac))
    refine ⟨true, ⟨remaining⟩, ?_, ?_⟩
    · simp! only [NavierEvolutionSource.hybrid.program.Fuel.charge, empty, ↓reduceIte, charged, bind_tc_ok]
    · simp! only [↓reduceIte]; scalar_tac

structure Committed (source : alloc.vec.Vec Request) (before after : Cursor C) where
  request : Request
  receipt : Receipt
  credit : hybrid.program.Fuel
  indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Request) source (alloc.vec.Vec.len before.2.2) = ok request
  called : Owner.apply { before.1 with fuel := credit } request = ok (.Ok receipt, after.1)
  charged : credit.remaining.val + 1 = before.1.fuel.remaining.val
  published : after.2.2.val = before.2.2.val ++ [receipt]

inductive Stopped (source : alloc.vec.Vec Request) (before : Cursor C) : Returned → Type where
  | idle (termination : Termination) (ordinary : refusalCost termination = 0) :
      Stopped source before (before.1, before.2.2, termination)
  | refused (request : Request) (error : Refusal) (target : Owner) (credit : hybrid.program.Fuel)
      (indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Request) source (alloc.vec.Vec.len before.2.2) = ok request)
      (called : Owner.apply { before.1 with fuel := credit } request = ok (.Err error, target))
      (charged : credit.remaining.val + 1 = before.1.fuel.remaining.val) :
      Stopped source before (target, before.2.2, .Refused error)

def Classified (source : alloc.vec.Vec Request) (before : Cursor C) :
    ControlFlow (Cursor C) Returned → Type
  | .cont after => Committed source before after
  | .done returned => Stopped source before returned

theorem body_returned (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) (transition : ControlFlow (Cursor C) Returned)
    (actual : body cancel source before = ok transition) : Nonempty (Classified source before transition) := by
  rcases before with ⟨owner, cancelled, receipts⟩
  unfold body Sequence.execute_loop.body at actual
  by_cases completed : alloc.vec.Vec.len receipts = alloc.vec.Vec.len source
  · simp! only [completed, ↓reduceIte, Result.ok.injEq] at actual
    subst transition
    exact ⟨.idle .Completed rfl⟩
  · simp! only [completed, ↓reduceIte] at actual
    cases stopped : cancel.call_mut cancelled () with
    | fail error => simp! [stopped] at actual
    | div => simp! [stopped] at actual
    | ok pair =>
      rcases pair with ⟨stop, cancelled'⟩
      cases stop with
      | true =>
        simp! only [stopped, bind_tc_ok, ↓reduceIte, Result.ok.injEq] at actual
        subst transition
        exact ⟨.idle .Cancelled rfl⟩
      | false =>
        simp! only [stopped, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at actual
        obtain ⟨available, credit, charged, amount⟩ := charge_spec owner.fuel
        cases available with
        | false =>
          rcases amount with ⟨rfl, _⟩
          simp! only [charged, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at actual
          subst transition
          exact ⟨.idle .FuelExhausted rfl⟩
        | true =>
          simp! only [charged, bind_tc_ok, ↓reduceIte] at actual
          cases indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Request) source (alloc.vec.Vec.len receipts) with
          | fail error => simp! [indexed] at actual
          | div => simp! [indexed] at actual
          | ok request =>
            simp! only [indexed, bind_tc_ok] at actual
            cases called : Owner.apply { owner with fuel := credit } request with
            | fail error => simp! [called] at actual
            | div => simp! [called] at actual
            | ok reply =>
              rcases reply with ⟨decision, target⟩
              cases decision with
              | Err error =>
                simp! only [called, bind_tc_ok, Result.ok.injEq] at actual
                subst transition
                exact ⟨.refused request error target credit indexed called amount⟩
              | Ok receipt =>
                simp! only [called, bind_tc_ok] at actual
                cases pushed : alloc.vec.Vec.push receipts receipt with
                | fail error => simp! [pushed] at actual
                | div => simp! [pushed] at actual
                | ok appended =>
                  have words : appended.val = receipts.val ++ [receipt] := by
                    simp! only [alloc.vec.Vec.push] at pushed
                    split at pushed
                    · cases pushed; simp
                    · contradiction
                  simp! only [pushed, bind_tc_ok, Result.ok.injEq] at actual
                  subst transition
                  exact ⟨⟨request, receipt, credit, indexed, called, amount, words⟩⟩


theorem Committed.fuel {source : alloc.vec.Vec Request} {before after : Cursor C}
    (step : Committed source before after) : after.1.fuel.remaining.val + 1 = before.1.fuel.remaining.val := by
  rw [apply_fuel _ _ _ _ step.called]
  exact step.charged

theorem Stopped.accounting {source : alloc.vec.Vec Request} {before : Cursor C} {returned : Returned}
    (stop : Stopped source before returned) :
    returned.1.fuel.remaining.val + refusalCost returned.2.2 = before.1.fuel.remaining.val ∧
      returned.2.1 = before.2.2 := by
  cases stop with
  | idle termination ordinary => simp! only [ordinary, Nat.add_zero, and_self]
  | refused request error target credit indexed called charged =>
    rw [apply_fuel _ _ _ _ called]
    exact ⟨charged, rfl⟩

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.charge_spec

/-- info: 'Navier.SourceProofs.Evolution.body_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.body_returned

/-- info: 'Navier.SourceProofs.Evolution.Committed.fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Committed.fuel

/-- info: 'Navier.SourceProofs.Evolution.Stopped.accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Stopped.accounting
