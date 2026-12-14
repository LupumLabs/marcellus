import Navier.Stokes3NormalJudgmentCapture.Types
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

open Aeneas Aeneas.Std

namespace NavierStokes3NormalJudgmentCapture

open cartesian.stokes3.certificate.arithmetic

abbrev core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq

abbrev core.option.Option.ok_or {T E : Type} :=
  @NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or T E

/-- The exact signatures of the four opaque Rust arithmetic methods in this capture.
The source correspondence is an explicit provider obligation. -/
class RationalProviders where
  decode : U64 → Result (Option CertificateRational)
  negate : CertificateRational → Result CertificateRational
  subtract : CertificateRational → CertificateRational →
    Result (core.result.Result CertificateRational Capacity)
  compare : CertificateRational → CertificateRational → Result (core.result.Result Ordering Capacity)

abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.from_binary64
    [p : RationalProviders] := p.decode

abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.negate
    [p : RationalProviders] := p.negate

abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.subtract
    [p : RationalProviders] := p.subtract

abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.compare
    [p : RationalProviders] := p.compare

end NavierStokes3NormalJudgmentCapture
