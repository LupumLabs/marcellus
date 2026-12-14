import Aeneas

/-! Concrete views for the reached forward iterator and immutable Arc operations. -/

namespace NavierStokes3ViscosityProducerCapture

set_option autoImplicit false

@[rust_type "core::array::iter::IntoIter"]
structure core.array.iter.IntoIter (T : Type) (N : Aeneas.Std.Usize) where
  array : Aeneas.Std.Array T N
  position : Nat
  bounded : position ≤ N.val

/-- The reached interface observes only immutable dereference, not allocation or counts. -/
@[rust_type "alloc::sync::Arc"]
structure alloc.sync.Arc (T : Type) where
  value : T

end NavierStokes3ViscosityProducerCapture
