import Navier.Stokes3ViscosityProducerCapture.FunsExternal

/-! Operand order, distinct equal-key payloads, and comparison failure are observable. -/

open Aeneas Aeneas.Std Result

namespace Navier.Stokes3ViscosityProducerCapture.StdRegressions

set_option autoImplicit false

private structure Tagged where
  key : Nat
  payload : Nat

private def keyedEq : core.cmp.PartialEq Tagged Tagged := {
  eq := fun a b => ok (a.key = b.key)
}

private def keyedOrd : core.cmp.Ord Tagged := {
  eqInst := { partialEqInst := keyedEq }
  partialOrdInst := {
    partialEqInst := keyedEq
    partial_cmp := fun a b => ok (some (compare a.key b.key))
    lt := fun a b => ok (a.key < b.key)
  }
  cmp := fun a b => ok (compare a.key b.key)
}

theorem equal_keys_keep_second :
    NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default keyedOrd
      ⟨7, 11⟩ ⟨7, 29⟩ = ok ⟨7, 29⟩ := rfl

theorem reversed_equal_keys_keep_second :
    NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default keyedOrd
      ⟨7, 29⟩ ⟨7, 11⟩ = ok ⟨7, 11⟩ := rfl

private def reverseOnly : core.cmp.Ord Usize := {
  core.cmp.OrdUsize with
  partialOrdInst := {
    core.cmp.PartialOrdUsize with
    lt := fun a b => if a.val = 2 ∧ b.val = 1 then ok true else fail .panic
  }
  cmp := fun _ _ => fail .panic
}

theorem reversed_lt_is_the_reached_comparison :
    NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default reverseOnly
      1#usize 2#usize = ok 1#usize := rfl

private def failedComparison : core.cmp.Ord Usize := {
  core.cmp.OrdUsize with
  partialOrdInst := { core.cmp.PartialOrdUsize with lt := fun _ _ => fail .panic }
}

theorem failed_comparison_propagates :
    NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default failedComparison
      1#usize 2#usize = fail .panic := rfl

theorem usize_max_agrees (a b : Usize) :
    NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default core.cmp.OrdUsize a b =
      ok (core.cmp.impls.OrdUsize.max a b) :=
  NavierStokes3ViscosityProducerCapture.max_usize_eq a b

end Navier.Stokes3ViscosityProducerCapture.StdRegressions
