import Navier.FreeSurfaceGeometrySource.QualifyLeaf
import Navier.FreeSurfaceGeometrySource.RefineLeaf

/-! The small emitted continuation calls the two actual source leaves.
Qualification alone may construct First; refinement preserves the certificate
or search invariant. The caller separately supplies concrete existence evidence. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SurvivingTail

open free_surface.geometry Arithmetic SearchMeaning State Flow
open core.ops.control_flow (ControlFlow)
open Navier.FreeSurface.PhaseSource (arrayWord)

theorem tail_sound {query : Query} {limits : free_surface.geometry.Limits}
    {state afterSearch : search.Search} {work after : Meter} {middle : I128}
    {point : kernel.Point} {derivative : Interval} {gradient : Array Interval 2#usize}
    {established : Bool} {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (facts : Facts query) (invariant : Invariant query state) (limitsSound : Limits.Sound limits)
    (between : state.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ state.current.interval.upper.val)
    (existence : established = true → Exists query state.current.interval)
    (recorded : established = true → state.existence = some state.current.interval)
    (pointInside : Contains point.clearance (Meaning.clearance query.graph query.words (real middle)))
    (derivativeInside : ∀ parameter, In state.current.interval parameter →
      Contains derivative (Meaning.derivative query.graph query.words parameter))
    (gradientInside : ∀ parameter, In state.current.interval parameter → ∀ axis,
      Contains (arrayWord gradient axis) (Calculus.slopeAlong query.graph query.words axis parameter))
    (called : (do
      let result ← search.qualify query { state.current with existence := established } gradient
      let cf ← core.result.Result.Insts.CoreOpsTry.branch result
      match cf with
      | ControlFlow.Continue pair =>
        let (first, width) := pair
        match first with
        | none => do
          let (result, next) ← search.refine query limits { state.current with existence := established }
            (middle, width) point derivative state
          ok (result, next, work)
        | some first => ok (core.result.Result.Ok (some (.First first)), state, work)
      | ControlFlow.Break residual => do
        let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option Outcome) GeometryRefusal.Insts.CoreConvertFromCapacity residual
        ok (result, state, work)) =
        (ok (returned, afterSearch, after) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter))) :
    Outcomes.StepSound query returned afterSearch := by
  refine result_cases called ?_ ?_
  · intro failure failedCall tail
    change (ok (core.result.Result.Err GeometryRefusal.Capacity, state, work) :
      Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = ok (returned, afterSearch, after) at tail
    simp only [Result.ok.injEq, Prod.mk.injEq] at tail
    obtain ⟨sameResult, sameState, sameMeter⟩ := tail
    cases sameResult
    cases sameState
    exact invariant.certificate
  · intro pair qualifyCall tail
    rcases pair with ⟨first, width⟩
    cases first with
    | none =>
      change (do
        let pair ← search.refine query limits { state.current with existence := established }
          (middle, width) point derivative state
        let (result, next) := pair
        ok (result, next, work)) =
        (ok (returned, afterSearch, after) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) at tail
      obtain ⟨pair, refineCall, tail⟩ := bind_success tail
      rcases pair with ⟨result, next⟩
      change (ok (result, next, work) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) =
        ok (returned, afterSearch, after) at tail
      simp only [Result.ok.injEq, Prod.mk.injEq] at tail
      obtain ⟨sameResult, sameState, sameMeter⟩ := tail
      cases sameResult
      cases sameState
      exact RefineLeaf.refine_sound invariant limitsSound between existence recorded pointInside derivativeInside refineCall
    | some first =>
      change (ok (core.result.Result.Ok (some (.First first)), state, work) :
        Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) = ok (returned, afterSearch, after) at tail
      simp only [Result.ok.injEq, Prod.mk.injEq] at tail
      obtain ⟨sameResult, sameState, sameMeter⟩ := tail
      cases sameResult
      exact QualifyLeaf.some_sound facts invariant existence gradientInside qualifyCall

#print axioms tail_sound

end Navier.FreeSurfaceGeometrySource.SurvivingTail
