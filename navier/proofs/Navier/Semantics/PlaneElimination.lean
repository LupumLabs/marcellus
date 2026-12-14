import Navier.Semantics.PlaneElimination.Degree
import Navier.Semantics.PlaneElimination.Eliminant
import Navier.Semantics.PlaneElimination.Shear
import Navier.Semantics.PlaneElimination.Cuts
import Navier.Semantics.PlaneElimination.Sheets
import Navier.Semantics.PlaneElimination.Regressions
import Navier.Semantics.PlaneElimination.CofactorBounds
import Navier.Semantics.PlaneElimination.Monic
import Navier.Semantics.PlaneElimination.Modular
import Navier.Semantics.PlaneElimination.CoefficientBudget
import Navier.Semantics.PlaneElimination.ProjectionCover

/-! # Elimination for two plane curves

Counting the common points of two plane curves without intersection theory: the degree of a
resultant (`Degree`), elimination certificates and their existence (`Eliminant`), shears and
the affine Bezout inequality (`Shear`), polar points, test points and fibres (`Cuts`), and the
local sheet count by Rolle (`Sheets`). The evidence modules bound Sylvester
cofactors, recover identities by monic division or modular replay, and cover
eliminant roots by closed panels. -/
