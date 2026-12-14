import Navier.Source.PublicTypes
import Navier.ArithmeticSource.Types

/-! Reuse the retained stored-bit carrier and transport representation. -/

namespace NavierRhsCallerSource
abbrev F64 := NavierSource.F64
abbrev periodic.TransformPlans [NavierSource.PublicTypes] := NavierSource.periodic.TransformPlans
end NavierRhsCallerSource
