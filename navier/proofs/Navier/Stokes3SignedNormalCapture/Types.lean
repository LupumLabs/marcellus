import Navier.Stokes3NormalJudgmentCapture.Types
import Navier.XPatchReductionSource.Types

/-! Canonical types for the selected native signed-normal calls. Their
constructor and field shapes are checked against the frozen capture. -/

namespace NavierStokes3SignedNormalCapture

abbrev cartesian.grid3.Axis3 := NavierGrid3Source.cartesian.grid3.Axis3
abbrev cartesian.stokes3.certificate.reference.ReferenceBound :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.reference.ReferenceBound
abbrev cartesian.stokes3.certificate.CertificateRefusal :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.CertificateRefusal
abbrev cartesian.stokes3.certificate.arithmetic.Capacity :=
  NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.arithmetic.Capacity
abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational :=
  NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.arithmetic.CertificateRational
abbrev cartesian.stokes3.certificate.dyadic.Dyadic :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.Dyadic
abbrev cartesian.stokes3.certificate.dyadic.Enclosure :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.Enclosure
structure cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3 where
  n : Aeneas.Std.I128
  d : Aeneas.Std.I128

abbrev cartesian.stokes3.stress.patch.TurnSpan3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.TurnSpan3
abbrev cartesian.stokes3.stress.patch.RationalTurn3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.RationalTurn3
abbrev cartesian.stokes3.stress.patch.PatchOrientation3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PatchOrientation3
abbrev cartesian.stokes3.stress.patch.PeriodicPatch3 :=
  NavierXPatchReductionSource.cartesian.stokes3.stress.patch.PeriodicPatch3

end NavierStokes3SignedNormalCapture
