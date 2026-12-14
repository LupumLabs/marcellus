import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.Face
import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.NativeBubble

/-! Local ingredients for the relative curl construction. The radial face lift realizes a
zero-sum vector of physical quarter-face normals. On a split parent, the curl of the six centered
edge hats generates the homogeneous strong `Octree.Flux` space and has the center-gradient gauge.

The arbitrary-octree construction requires a native extension lemma. For an active parent face,
the radial hats on the four-cube stars must restrict to all actual descendant leaves of the
outside virtual cubes, with matching tangential polynomials on every overlapped leaf face and
zero exterior tangential trace. This is the assembly step for the all-depth refinement induction. -/
