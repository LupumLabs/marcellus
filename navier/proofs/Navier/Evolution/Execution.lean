import Navier.Evolution.History

/-! Public execution exposes the finite trace or returns its untouched owner on reservation refusal. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [operations : ProgramOperations] [NavierReleaseCallerSource.Operations]
variable (cancel : core.ops.function.FnMut C Unit Bool) (sequence : Sequence) (source : Owner) (cancelled : C)

def capacity : Usize := core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len sequence.requests) source.fuel.remaining

def initial : Cursor C := (source, cancelled, alloc.vec.Vec.new Receipt)

def finish (returned : Returned) : Dispatch := ⟨.Ok ⟨returned.2.1, returned.2.2⟩, returned.1⟩

theorem execute_source : Sequence.execute cancel sequence source cancelled = (do
    let reservation ← operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source)
    match reservation with
    | .Err error => ok ⟨.Err error, source⟩
    | .Ok () => do
      let returned ← run cancel sequence.requests (initial source cancelled)
      ok (finish returned)) := by
  obtain ⟨amount, limited, same⟩ := WP.spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec (alloc.vec.Vec.len sequence.requests) source.fuel.remaining)
  subst amount
  unfold Sequence.execute
  simp! only [NavierEvolutionSource.hybrid.program.Fuel.impl.remaining, bind_tc_ok, limited,
    NavierEvolutionSource.alloc.vec.Vec.try_reserve_exact, NavierSource.alloc.vec.Vec.try_reserve_exact,
    bind_assoc_eq, capacity]
  congr 1
  funext reservation
  cases reservation with
  | Err error => rfl
  | Ok value => cases value; rfl

variable {cancel sequence source cancelled}

theorem execute_returned (returned : Dispatch)
    (actual : Sequence.execute cancel sequence source cancelled = ok returned) :
    (∃ error, operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok (.Err error) ∧
      returned = ⟨.Err error, source⟩) ∨
    (operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok (.Ok ()) ∧
      ∃ value, Nonempty (Run cancel sequence.requests (initial source cancelled) value) ∧ returned = finish value) := by
  rw [execute_source] at actual
  cases reserved : operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) with
  | fail error => simp only [reserved] at actual; contradiction
  | div => simp only [reserved] at actual; contradiction
  | ok decision =>
    cases decision with
    | Err error =>
      simp only [reserved, bind_tc_ok, Result.ok.injEq] at actual
      exact .inl ⟨error, rfl, actual.symm⟩
    | Ok trivial =>
      cases trivial
      cases executed : run cancel sequence.requests (initial source cancelled) with
      | fail error => simp only [reserved, bind_tc_ok, executed] at actual; contradiction
      | div => simp only [reserved, bind_tc_ok, executed] at actual; contradiction
      | ok value =>
        simp only [reserved, bind_tc_ok, executed, Result.ok.injEq] at actual
        exact .inr ⟨rfl, value, of_return _ _ executed, actual.symm⟩

theorem allocation_refused (error : alloc.collections.TryReserveError)
    (refused : operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok (.Err error)) :
    Sequence.execute cancel sequence source cancelled = ok ⟨.Err error, source⟩ := by
  rw [execute_source, refused]
  rfl

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.execute_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.execute_source

/-- info: 'Navier.SourceProofs.Evolution.execute_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.execute_returned

/-- info: 'Navier.SourceProofs.Evolution.allocation_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.allocation_refused
