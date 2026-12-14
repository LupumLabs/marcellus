import Navier.FreeSurfaceGeometrySource.Funs
import Navier.Semantics.FreeSurfacePhaseEnclosure

/-! Exact identities for the newly emitted phase closure. Only three validated
models of the same Rust structs are shared by the reversible type adapter;
every new function body is the actual emission. These kernel checks establish
reuse of the existing dyadic-turn theorem, not the external metre bridge. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.PhaseIdentity

namespace New
open NavierFreeSurfaceGeometrySource
abbrev Coordinate := free_surface.phase.TurnCoordinate
abbrev Interval := free_surface.phase.Q48Interval
abbrev Enclosure := free_surface.phase.PhaseEnclosure
end New

open NavierFreeSurfaceGeometrySource

theorem period : free_surface.phase.PERIOD =
    NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD := by
  unfold free_surface.phase.PERIOD NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD
  rfl

theorem quarter : free_surface.phase.QUARTER =
    NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER := by
  unfold free_surface.phase.QUARTER NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER
  rfl

theorem eighth : free_surface.phase.EIGHTH =
    NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH := by
  unfold free_surface.phase.EIGHTH NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH
  rfl

theorem half : free_surface.phase.HALF =
    NavierFreeSurfacePhaseSource.free_surface.phase.HALF := by
  unfold free_surface.phase.HALF NavierFreeSurfacePhaseSource.free_surface.phase.HALF
  rfl

theorem scale : free_surface.phase.SCALE =
    NavierFreeSurfacePhaseSource.free_surface.phase.SCALE := by
  unfold free_surface.phase.SCALE NavierFreeSurfacePhaseSource.free_surface.phase.SCALE
  rfl

theorem pi_q48 : free_surface.phase.PI_Q48 =
    NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48 := by
  unfold free_surface.phase.PI_Q48 NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48
  rfl

theorem sqrt_two_q48 : free_surface.phase.SQRT_TWO_Q48 =
    NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48 := by
  unfold free_surface.phase.SQRT_TWO_Q48 NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48
  rfl

theorem radius : free_surface.phase.RADIUS =
    NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS := by
  unfold free_surface.phase.RADIUS NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS
  rfl

theorem from_word (word : U64) :
    free_surface.phase.TurnCoordinate.from_word word =
      NavierFreeSurfacePhaseSource.free_surface.phase.TurnCoordinate.from_word word := rfl

theorem interval (center : I64) :
    free_surface.phase.interval center =
      NavierFreeSurfacePhaseSource.free_surface.phase.interval center := by
  unfold free_surface.phase.interval NavierFreeSurfacePhaseSource.free_surface.phase.interval
  rw [radius]

theorem normalize (word : I64) :
    free_surface.phase.normalize word =
      NavierFreeSurfacePhaseSource.free_surface.phase.normalize word := by
  unfold free_surface.phase.normalize NavierFreeSurfacePhaseSource.free_surface.phase.normalize
  rw [sqrt_two_q48, scale]

theorem next_term (term square denominator : U128) :
    free_surface.phase.next_term term square denominator =
      NavierFreeSurfacePhaseSource.free_surface.phase.next_term term square denominator := rfl

theorem octant_series (angle square : U128) :
    free_surface.phase.octant_series angle square =
      NavierFreeSurfacePhaseSource.free_surface.phase.octant_series angle square := by
  unfold free_surface.phase.octant_series NavierFreeSurfacePhaseSource.free_surface.phase.octant_series
  simp only [scale, next_term]

theorem modular_product (mode : I32) (coordinate : U64) :
    free_surface.phase.modular_product mode coordinate =
      NavierFreeSurfacePhaseSource.free_surface.phase.modular_product mode coordinate := by
  unfold free_surface.phase.modular_product NavierFreeSurfacePhaseSource.free_surface.phase.modular_product
  rw [period]

theorem reduced_phase (mode : Array I32 2#usize) (coordinates : Array New.Coordinate 2#usize) :
    free_surface.phase.reduced_phase mode coordinates =
      NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase mode coordinates := by
  unfold free_surface.phase.reduced_phase NavierFreeSurfacePhaseSource.free_surface.phase.reduced_phase
  simp only [modular_product, period]

theorem evaluate (mode : Array I32 2#usize) (coordinates : Array New.Coordinate 2#usize) :
    free_surface.phase.evaluate mode coordinates =
      NavierFreeSurfacePhaseSource.free_surface.phase.evaluate mode coordinates := by
  unfold free_surface.phase.evaluate NavierFreeSurfacePhaseSource.free_surface.phase.evaluate
  simp only [quarter, eighth, pi_q48, half, scale, reduced_phase,
    octant_series, normalize, interval]

theorem cosine (returned : New.Enclosure) :
    free_surface.phase.PhaseEnclosure.impl.cosine returned =
      NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.cosine returned := rfl

theorem sine (returned : New.Enclosure) :
    free_surface.phase.PhaseEnclosure.impl.sine returned =
      NavierFreeSurfacePhaseSource.free_surface.phase.PhaseEnclosure.impl.sine returned := rfl

theorem lower (returned : New.Interval) :
    free_surface.phase.Q48Interval.lower_q48 returned =
      NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.lower_q48 returned := rfl

theorem upper (returned : New.Interval) :
    free_surface.phase.Q48Interval.upper_q48 returned =
      NavierFreeSurfacePhaseSource.free_surface.phase.Q48Interval.upper_q48 returned := rfl

theorem evaluate_encloses (mode : Array I32 2#usize)
    (coordinates : Array New.Coordinate 2#usize) :
    ∃ returned, free_surface.phase.evaluate mode coordinates = ok returned ∧
      Navier.Semantics.FreeSurfacePhaseEnclosure.Bounds mode coordinates returned := by
  rw [evaluate]
  exact Navier.Semantics.FreeSurfacePhaseEnclosure.evaluate_encloses mode coordinates

#print axioms evaluate
#print axioms evaluate_encloses

end Navier.FreeSurfaceGeometrySource.PhaseIdentity
