import Max.Generated.AccumulatorSource.TypesExternal

open Aeneas Aeneas.Std Result

namespace MaxAccumulatorSource

/-- The supplied outcome interprets the native vector reserve. The vector
model records elements, which reservation leaves unchanged on either branch. -/
def reserveExact (allocate : Bool) {T : Type} (_allocator : Type)
    (words : alloc.vec.Vec T) (_length : Usize) :
    Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) :=
  ok ((if allocate then .Ok () else .Err ()), words)

end MaxAccumulatorSource
