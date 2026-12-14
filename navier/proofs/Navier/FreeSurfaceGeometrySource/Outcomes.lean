import Navier.FreeSurfaceGeometrySource.Certificates

/-! Separate postconditions for geometry authority, inconclusive readout, and
continuing search state. GeometryRefusal never acquires a First or Miss proposition. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Outcomes

open free_surface.geometry Arithmetic SearchMeaning

def Sound (query : Query) (outcome : Outcome) : Prop :=
  match outcome with
  | .First first => Certificates.FirstSound query first
  | .Miss => Miss query
  | .Unresolved _ endpoint saved =>
    0 ≤ endpoint.val ∧ endpoint.val ≤ query.ray.cutoff.val ∧ PrefixFree query endpoint ∧ State.Saved query saved

def StepSound (query : Query) (returned : core.result.Result (Option Outcome) GeometryRefusal)
    (state : search.Search) : Prop :=
  match returned with
  | .Err _ => State.Certificate query state
  | .Ok none => State.Invariant query state
  | .Ok (some outcome) => Sound query outcome

theorem unresolved_sound {query : Query} {state : search.Search}
    (certificate : State.Certificate query state) (reason : UnresolvedReason) :
    Sound query (.Unresolved reason state.«prefix» state.existence) :=
  ⟨certificate.prefix_nonnegative, certificate.prefix_within, certificate.prefix_free, certificate.saved⟩

#print axioms unresolved_sound

end Navier.FreeSurfaceGeometrySource.Outcomes
