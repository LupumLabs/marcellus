import Navier.Stokes3PatchWeightCapture.Types
import Navier.Stokes3SignedNormalCapture.Funs
import Navier.Stokes3PiPilot.Funs

/-! Actual fixed-word arithmetic and phase calls. The differently qualified sinc return
and the wrapped midpoint computation are explicit source interfaces. -/

namespace NavierStokes3PatchWeightCapture

open Aeneas Aeneas.Std Result
open cartesian.stokes3.certificate (CertificateRefusal)
open cartesian.stokes3.certificate.dyadic (Enclosure)
open cartesian.stokes3.stress.patch (PeriodicPatch3 TurnSpan3)

set_option autoImplicit false

class Calls where
  sinc : I64 → TurnSpan3 → Array I128 2#usize →
    Result (core.result.Result (Array I64 2#usize) CertificateRefusal)
  midpoint : PeriodicPatch3 → Array I64 3#usize → Result U64

abbrev cartesian.stokes3.certificate.observation.row.sinc_fixed [p : Calls] := p.sinc
abbrev cartesian.stokes3.certificate.observation.row.midpoint_word [p : Calls] := p.midpoint
abbrev cartesian.stokes3.certificate.observation.row.phase_of :=
  NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row.phase_of
abbrev cartesian.stokes3.certificate.observation.row.reference_normal.phase_enclosure :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row.reference_normal.phase_enclosure
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.integer :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.dyadic.Enclosure.integer
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.multiply :=
  NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply

def cartesian.stokes3.certificate.dyadic.Enclosure.ZERO : Result Enclosure :=
  ok NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.ZERO

end NavierStokes3PatchWeightCapture
