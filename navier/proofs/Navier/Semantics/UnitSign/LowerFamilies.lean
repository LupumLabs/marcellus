import Navier.Semantics.UnitSign.LowerFamilies.Corrections
import Navier.Semantics.UnitSign.LowerFamilies.HeightOne
import Navier.Semantics.UnitSign.LowerFamilies.Wells
import Navier.Semantics.UnitSign.LowerFamilies.Quarter
import Navier.Semantics.UnitSign.LowerFamilies.Shared

/-! Root-free lower families for dyadic sign certificates, based on
the curvature bounds in `Curvature`.

`LowerFamilies/Corrections`: W3, three corrections against the landed leaf test, and H2, the
dyadic anchor. `LowerFamilies/HeightOne`: W4, linear size at coefficient height one.
`LowerFamilies/Wells`: W5, the rational wells family and its leaf count.
`LowerFamilies/Quarter`: the quarter constant refuted (`quarter_constant_refuted`) and W6, the
sandwich with `certificate_height`. `LowerFamilies/Shared`: H3, shared ancestors. -/

/-- info: 'Navier.Semantics.UnitSign.multiplicity_matters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.multiplicity_matters

/-- info: 'Navier.Semantics.UnitSign.quarter_constant_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quarter_constant_refuted
