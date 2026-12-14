import Navier.Stokes3SignedNormalCapture.Types

/-! Shared owners for the exact types in the selected patch-weight capture. -/

namespace NavierStokes3PatchWeightCapture

abbrev cartesian.grid3.Axis3 := NavierStokes3SignedNormalCapture.cartesian.grid3.Axis3
abbrev cartesian.stokes3.certificate.reference.ReferenceBound :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.reference.ReferenceBound
abbrev cartesian.stokes3.certificate.CertificateRefusal :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.CertificateRefusal
abbrev cartesian.stokes3.certificate.dyadic.Enclosure :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.dyadic.Enclosure
abbrev cartesian.stokes3.stress.patch.TurnSpan3 :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.TurnSpan3
abbrev cartesian.stokes3.stress.patch.RationalTurn3 :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.RationalTurn3
abbrev cartesian.stokes3.stress.patch.PatchOrientation3 :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.PatchOrientation3
abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 :=
  NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.PeriodicPatch3

end NavierStokes3PatchWeightCapture
