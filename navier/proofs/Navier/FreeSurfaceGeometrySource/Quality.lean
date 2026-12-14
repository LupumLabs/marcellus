import Navier.FreeSurfaceGeometrySource.Certificates

/-! The concrete First construction is justified by actual width, normal and
checked chord-sum calls. The gradient prefilter contributes no normal authority. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Quality

open free_surface.geometry Arithmetic SearchMeaning State
open Navier.FreeSurface.PhaseSource (arrayWord)

theorem qualified {query : Query} {state : search.Search} {gradient : Array Interval 2#usize}
    {normal : Array Interval 3#usize} {width first next last chord : I128}
    (facts : Facts query) (invariant : Invariant query state)
    (existence : Exists query state.current.interval)
    (gradientInside : ∀ parameter, In state.current.interval parameter → ∀ axis,
      Contains (arrayWord gradient axis) (Calculus.slopeAlong query.graph query.words axis parameter))
    (widthCall : fixed.Enclosure.width state.current.interval = ok (.Ok width))
    (normalCall : kernel.normals gradient = ok (.Ok normal))
    (firstCall : fixed.Enclosure.width (Arrays.at3 normal 0) = ok (.Ok first))
    (nextCall : fixed.Enclosure.width (Arrays.at3 normal 1) = ok (.Ok next))
    (lastCall : fixed.Enclosure.width (Arrays.at3 normal 2) = ok (.Ok last))
    (chordCall : fixed.add3 first next last = ok (.Ok chord))
    (widthAdmitted : width.val ≤ query.requirements.«parameter».val)
    (chordAdmitted : chord.val ≤ query.requirements.normal.val) :
    Certificates.FirstSound query { «parameter» := state.current.interval, normal, normal_chord := chord } := by
  constructor
  · exact invariant.current_bounds
  · exact existence
  · rw [invariant.current_prefix]
    exact invariant.certificate.prefix_free
  · exact Certificates.requested_width facts.requirements widthCall widthAdmitted
  · exact Certificates.normal_box gradientInside normalCall
  · exact Certificates.chord_value firstCall nextCall lastCall chordCall
  · exact Certificates.requested_chord facts.requirements chordAdmitted

#print axioms qualified

end Navier.FreeSurfaceGeometrySource.Quality
