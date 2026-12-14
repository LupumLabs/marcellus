import Navier.Stokes3RationalDecoderCapture.Types
import OptionModel
import ResultModel

open Aeneas Aeneas.Std

namespace NavierStokes3RationalDecoderCapture

open cartesian.stokes3.certificate.arithmetic

class ReductionProvider where
  run : Bool → Array U64 160#usize → Array U64 160#usize → Result CertificateRational

abbrev cartesian.stokes3.certificate.arithmetic.CertificateRational.reduce
    [p : ReductionProvider] := p.run

end NavierStokes3RationalDecoderCapture
