import Navier.FreeSurfaceGeometrySource.Existence
import Navier.FreeSurfaceGeometrySource.Range
import Navier.FreeSurfaceGeometrySource.Midpoint

/-! The surviving interval branch is bound to the actual emitted transition.
Existence comes from the retained witness or the source endpoint tests. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SurvivingFacts

open free_surface.geometry Arithmetic SearchMeaning State

theorem interval_facts {query : Query} {prior : search.Search}
    {rates : kernel.Rates} {nodeWork pointWork : Meter} {middle left right radius : I128}
    {point : kernel.Point} {range derivative : Interval} {gradient : Array Interval 2#usize}
    (facts : Facts query) (invariant : Invariant query prior) (ratesSound : Rates.Sound query.graph query.words rates)
    (middleCall : fixed.Enclosure.midpoint prior.current.interval = ok (.Ok middle))
    (pointCall : kernel.point query.graph query.ray middle nodeWork = ok (.Ok point, pointWork))
    (leftCall : (middle-prior.current.interval.lower : Result I128) = ok left)
    (rightCall : (prior.current.interval.upper-middle : Result I128) = ok right)
    (radiusCall : fixed.maximum left right = ok radius)
    (rangeCall : kernel.over_interval point radius rates = ok (.Ok (range, derivative, gradient))) :
    (prior.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ prior.current.interval.upper.val) ∧
      Contains point.clearance (Meaning.clearance query.graph query.words (real middle)) ∧
      (∀ parameter, In prior.current.interval parameter → Contains derivative (Meaning.derivative query.graph query.words parameter)) ∧
      (∀ parameter, In prior.current.interval parameter → ∀ axis,
        Contains (Navier.FreeSurface.PhaseSource.arrayWord gradient axis)
          (Calculus.slopeAlong query.graph query.words axis parameter)) := by
  have between := Midpoint.midpoint_between invariant.current_bounds.2.1 middleCall
  have pointData := Point.point_encloses facts.graph.decoded facts.ray pointCall
  refine ⟨between, pointData.1, ?_, ?_⟩
  · intro parameter within
    have close := (Midpoint.selected_radius between leftCall rightCall radiusCall within).2
    exact (Range.over_interval_encloses facts.graph facts.ray ratesSound pointCall close rangeCall).2.1
  · intro parameter within
    have close := (Midpoint.selected_radius between leftCall rightCall radiusCall within).2
    exact (Range.over_interval_encloses facts.graph facts.ray ratesSound pointCall close rangeCall).2.2


#print axioms interval_facts

end Navier.FreeSurfaceGeometrySource.SurvivingFacts
