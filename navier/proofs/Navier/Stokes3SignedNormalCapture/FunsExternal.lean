import Navier.Stokes3SignedNormalCapture.Types
import Navier.Stokes3NormalJudgmentCapture.Funs
import Navier.XPatchPressureScanCapture.Funs
import Navier.Stokes3DyadicProductCapture.Funs

/-! The frozen calls reuse the proved fixed-word interval operations. Wide
rational arithmetic and opaque surface and phase reads remain parameters. -/

namespace NavierStokes3SignedNormalCapture

open Aeneas Aeneas.Std Result
open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.arithmetic (Capacity CertificateRational)
open cartesian.stokes3.certificate.dyadic (Enclosure)
open cartesian.stokes3.stress.patch (PatchOrientation3 PeriodicPatch3)
open cartesian.stokes3.stress.patch.initial_pressure.rational (ExactRational3)

set_option autoImplicit false

class Calls where
  Surface : Type
  exact : ExactRational3 → Result CertificateRational
  add : CertificateRational → CertificateRational →
    Result (core.result.Result CertificateRational Capacity)
  multiply : CertificateRational → CertificateRational →
    Result (core.result.Result CertificateRational Capacity)
  fromRational : CertificateRational → Result (core.result.Result Enclosure CertificateRefusal)
  toRational : dyadic.Dyadic → Result (core.result.Result CertificateRational CertificateRefusal)
  area : Surface → Result CertificateRational
  orientation : Surface → Result PatchOrientation3
  patchWeight : PeriodicPatch3 → Array I64 3#usize → U64 → Array I128 2#usize →
    Result (core.result.Result Enclosure CertificateRefusal)
  turnWord : I128 → U64 → U64 → Result U64

abbrev cartesian.stokes3.certificate.surface.SharpSurface3 [p : Calls] := p.Surface
abbrev cartesian.stokes3.certificate.surface.SharpSurface3.area [p : Calls] := p.area
abbrev cartesian.stokes3.certificate.surface.SharpSurface3.orientation [p : Calls] := p.orientation
abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.exact [p : Calls] := p.exact
abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.add [p : Calls] := p.add
abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.multiply [p : Calls] := p.multiply
abbrev cartesian.stokes3.certificate.dyadic.Dyadic.to_rational [p : Calls] := p.toRational
abbrev cartesian.stokes3.certificate.observation.row.reference_normal.patch_weight [p : Calls] := p.patchWeight
abbrev cartesian.stokes3.certificate.observation.row.word [p : Calls] := p.turnWord

abbrev cartesian.stokes3.certificate.CertificateRefusal.Insts.CoreConvertFromCapacity.from :=
  NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.CertificateRefusal.Insts.CoreConvertFromCapacity.from

abbrev cartesian.stokes3.certificate.dyadic.Enclosure.integer :=
  NavierXPatchPressureStencilCapture.cartesian.stokes3.certificate.dyadic.Enclosure.integer
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.hull :=
  NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.dyadic.Enclosure.hull
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.shifted :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.Enclosure.shifted
abbrev cartesian.stokes3.certificate.dyadic.Enclosure.negate :=
  NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.Enclosure.negate

def cartesian.stokes3.certificate.dyadic.Enclosure.lower (value : Enclosure) : Result dyadic.Dyadic :=
  ok value.lo

def cartesian.stokes3.certificate.dyadic.Enclosure.upper (value : Enclosure) : Result dyadic.Dyadic :=
  ok value.hi

/-- The native three-line scale body delegates its outward conversion and
then uses the verified signed interval multiplication. -/
def cartesian.stokes3.certificate.dyadic.Enclosure.scale [p : Calls]
    (input : Enclosure) (value : CertificateRational) :
    Result (core.result.Result Enclosure CertificateRefusal) := do
  let converted ← p.fromRational value
  match converted with
  | .Ok factor =>
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply input factor
  | .Err refusal => ok (.Err refusal)

end NavierStokes3SignedNormalCapture
