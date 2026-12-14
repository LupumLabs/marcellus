import Span.TypesExternal

/-! Nonzero words and stored binary64 bits. Native Rust correspondence remains external. -/

namespace NavierSource

/-- Stored binary64 representation, with no floating arithmetic or numeric equality model. -/
structure F64 where
  bits : Aeneas.Std.U64
deriving Inhabited

end NavierSource
