import Max.Generated.BoxTransferSource.Types
import Max.Generated.AccumulatorSource.Reserve

/-! Allocation outcomes for the constructor, the table builder, and both actions. -/

namespace MaxBoxTransferSource

open Aeneas Aeneas.Std Result

/-- Rust's residual Option<Infallible> can only have the zero discriminant. -/
instance : Discriminant (Option core.convert.Infallible) Isize where
  read_discriminant
    | none => 0#isize
    | some value => nomatch value

/-- Rust's compiler intrinsic returns unit when its condition holds.
A false condition is undefined behavior (core/src/intrinsics/mod.rs). -/
@[rust_fun "core::intrinsics::assume"]
def core.intrinsics.assume (condition : Bool) : Result Unit :=
  if condition then ok () else fail .undef

/-- The three table allocation pairs and the two vector reservations. -/
structure ConstructorAllocations where
  tables : circuit.Axis → Bool × Bool
  faces : Bool
  edges : Bool

def transfer.buffer {α : Type} (length : Usize) (value : α) : alloc.vec.Vec α :=
  alloc.slice.Slice.into_vec ⟨List.replicate length.val value, by simp; scalar_tac⟩

def transfer.zeroed {α : Type} (allocate : Bool) (length : Usize) (value : α) :
    Result (core.result.Result (alloc.vec.Vec α) transfer.BoxTransferError) :=
  if allocate then ok (.Ok (transfer.buffer length value)) else ok (.Err .Allocation)

end MaxBoxTransferSource
