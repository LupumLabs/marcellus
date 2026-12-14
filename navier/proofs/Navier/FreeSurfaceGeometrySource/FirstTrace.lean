import Navier.FreeSurfaceGeometrySource.Range
import Navier.FreeSurfaceGeometrySource.Midpoint

/-! Successful First results originate in actual source point/range calls.
This provenance lemma does not yet discharge the ordered-search invariant. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.FirstTrace

open free_surface.geometry Arithmetic Flow

theorem first_has_sample {query : Query} {limits : Limits} {rates : kernel.Rates}
    {prior afterSearch : search.Search} {work after : Meter} {cancelled : Bool} {first : First}
    (called : search.advance query limits rates prior work cancelled =
      ok (.Ok (some (.First first)), afterSearch, after)) :
    ∃ middle pointWork pointAfter point left right radius bundle,
      fixed.Enclosure.midpoint prior.current.interval = ok (.Ok middle) ∧
      kernel.point query.graph query.ray middle pointWork = ok (.Ok point, pointAfter) ∧
      (middle-prior.current.interval.lower : Result I128) = ok left ∧
      (prior.current.interval.upper-middle : Result I128) = ok right ∧
      fixed.maximum left right = ok radius ∧
      kernel.over_interval point radius rates = ok (.Ok bundle) := by
  let completion : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter) :=
    ok (.Ok (some (.First first)), afterSearch, after)
  by_cases exhausted : prior.inspected >= limits.nodes
  · simp [search.advance, exhausted, search.unresolved] at called
  · simp only [search.advance, if_neg exhausted] at called
    obtain ⟨nodeUnit, nodeWork, nodeCall, tail⟩ := action_continued_into called (by
      intro failure priorWork
      refine ⟨failure, (prior, priorWork), ?_⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    change (do let value ← prior.inspected+1#u16; _) = completion at tail
    obtain ⟨inspected, inspectedCall, tail⟩ := bind_success tail
    obtain ⟨middle, middleCall, tail⟩ := state_continued tail (by
      intro failure
      refine ⟨GeometryRefusal.Capacity, ({ prior with inspected }, nodeWork), ?_⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from])
    change (do let value ← kernel.point query.graph query.ray middle nodeWork; _) = completion at tail
    obtain ⟨point, pointWork, pointCall, tail⟩ := action_continued_into tail (by
      intro failure priorWork
      refine ⟨failure, ({ prior with inspected }, priorWork), ?_⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    change (do let value ← (middle-prior.current.interval.lower : Result I128); _) = completion at tail
    obtain ⟨left, leftCall, tail⟩ := bind_success tail
    obtain ⟨right, rightCall, tail⟩ := bind_success tail
    obtain ⟨radius, radiusCall, tail⟩ := bind_success tail
    obtain ⟨bundle, bundleCall, _⟩ := state_continued tail (by
      intro failure
      refine ⟨GeometryRefusal.Capacity, ({ prior with inspected }, pointWork), ?_⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from])
    exact ⟨middle, nodeWork, pointWork, point, left, right, radius, bundle,
      middleCall, pointCall, leftCall, rightCall, radiusCall, bundleCall⟩

#print axioms first_has_sample

end Navier.FreeSurfaceGeometrySource.FirstTrace
