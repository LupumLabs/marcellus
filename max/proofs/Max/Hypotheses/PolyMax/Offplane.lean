import Max.Hypotheses.PolyMax.Offplane.Determinant
import Max.Hypotheses.PolyMax.Offplane.Five
import Max.Hypotheses.PolyMax.Offplane.Four
import Max.Hypotheses.PolyMax.Offplane.Hessian
import Max.Hypotheses.PolyMax.Offplane.Like
import Max.Hypotheses.PolyMax.Offplane.Lone
import Max.Hypotheses.PolyMax.Offplane.Pair
import Max.Hypotheses.PolyMax.Offplane.Row
import Max.Hypotheses.PolyMax.Offplane.Sharp
import Max.Hypotheses.PolyMax.Offplane.Side.Count
import Max.Hypotheses.PolyMax.Offplane.Split.Eleven
import Max.Hypotheses.PolyMax.Offplane.Split.Five
import Max.Hypotheses.PolyMax.Offplane.Split.Six
import Max.Hypotheses.PolyMax.Offplane.Three
import Max.Hypotheses.PolyMax.Offplane.Three.Bound
import Max.Hypotheses.PolyMax.Offplane.Three.Chain
import Max.Hypotheses.PolyMax.Offplane.Three.Covering
import Max.Hypotheses.PolyMax.Offplane.Three.Crest
import Max.Hypotheses.PolyMax.Offplane.Three.Disc
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Beyond
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Charge
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Core
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Far
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Local
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Loop
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Onto
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Proper
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Region
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Sign
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Smooth
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Zero
import Max.Hypotheses.PolyMax.Offplane.Three.Fibre
import Max.Hypotheses.PolyMax.Offplane.Three.Fibre.Card
import Max.Hypotheses.PolyMax.Offplane.Three.Fold
import Max.Hypotheses.PolyMax.Offplane.Three.Frontier
import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Max.Hypotheses.PolyMax.Offplane.Three.Line.Card
import Max.Hypotheses.PolyMax.Offplane.Three.Line.Crease
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Count
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Cross
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Cusp
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Inside
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Inverse
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Kernel
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Orient
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Outer
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Second
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Tangent
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Turn
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Whole
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Wide
import Max.Hypotheses.PolyMax.Offplane.Three.Mixed
import Max.Hypotheses.PolyMax.Offplane.Three.Moment
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Anti
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Fold
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Law
import Max.Hypotheses.PolyMax.Offplane.Three.Phase
import Max.Hypotheses.PolyMax.Offplane.Three.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Rims
import Max.Hypotheses.PolyMax.Offplane.Three.Section
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Beyond
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Caustic
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Chord
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cover
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cross
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Cusp
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Exact
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Frame
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Inside
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Kernel
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Lit
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Minimum
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.One
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Orient
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Outer
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Outside
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Own
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Param
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rigid
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Second
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Sheet
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Tangent
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Turn
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Whole
import Max.Hypotheses.PolyMax.Offplane.Twin

/-! # Equilibria off the plane of coplanar charges

Off the plane of coplanar sites the normal component of the field forces
zero total inverse-cube weight. `Offplane.equilibrium_iff` identifies the
equilibria there with the points whose weights are an affine dependency
of the sites. `Offplane.moment` is the linear condition that each such
dependency puts on the squared distances from a point to the sites.

In the plane, let two distinct marked sites have nonpositive charges.
Suppose at least one other site exists and every other site is positive
and strictly on the same side of the line through the marked sites.
Then at most one equilibrium has nonpositive total weight and negative
definite planar Hessian (`Side.crest_any`, `Side.crest_encard`). A sweep
onto the perpendicular wall gives tangent support in the chart of the
two inverse distances (`Side.support`).

When the positive sites occupy both sides, there can be strict planar
maxima on opposite sides even with just three positive sites
(`Split.Five.split`). With nine positive sites there can be
three such maxima on a side with just one positive site
(`Split.Eleven.counterexample`). The latter check controls the field
at the centres of three disjoint disks and the Hessian throughout them
(`Split.DiskCheck.sound`). The total count for general configurations
remains open.

`Offplane.four_bound` gives at most two equilibria off the plane for four
nonzero charges at coplanar sites that are not on one line or one circle.
`Offplane.five_bound` gives at most eight for five nonzero charges at
coplanar sites with no three on one line and not all on one circle.
Neither assumes regularity.

Both count each side of the plane separately. With four sites any two
affine dependencies are proportional. With five, no nonzero one vanishes
at two sites, which is the hypothesis of `PowerKernel.cut`.
`Offplane.eq_of_ratio` recovers a point on one side from its squared
distances up to scale. That step uses that the sites are not on one
circle.

`Offplane.pair` is an identity for two equilibria off the plane in which
every term has the sign of its charge or vanishes. By
`Offplane.eq_of_negative` an equilibrium on one side of the plane is
determined by its distances to the sites of negative charge, for nonzero
charges at sites not on one line. `Offplane.injOn_dist` is the case of one
negative charge with every other charge positive: the distance to the site
of the negative charge separates the equilibria on each side. These
statements hold for any number of sites and give no count.

`Offplane.lone_outside` counts that case: one negative charge and positive
charges otherwise, at coplanar sites not on one line, have at most two
equilibria off the plane, for any number of sites. `Offplane.lone_side`
puts at most one on each side and `Offplane.lone_regular` makes each
nondegenerate. `Offplane.lone_dist` puts them all at one distance from the
site of the negative charge. `Offplane.lone_outside_pos` is the statement
for one positive charge among negative ones.

`Offplane.Twin` has statements for two negative charges among positive ones,
at any number of sites. They give no count. An equilibrium off a plane through
all sites has weights of nonpositive sum (`Twin.side_light`). With every
charge outside a set of marked sites nonnegative, an equilibrium whose weights
have nonpositive sum minimizes the potential among the points that are not
sites and are at its distance from every marked site (`Twin.marked_min`), and
the Hessian there is nonnegative on the directions orthogonal to the
displacements from all marked sites (`Twin.transverse`). Let two sites at
distinct points carry negative charges, every other charge be positive and the
other sites not be on one line. Then two equilibria on one side of a plane
through all sites, with the same `Twin.center` and the same `Twin.strength` of
the two negative sites, are equal (`Twin.effective_side`).
`Twin.Peaks.two_peaks` is a configuration of five coplanar sites, not on one
line, with two negative and three positive charges and two distinct
nondegenerate equilibria on one side of the plane. So `Offplane.lone_side`
does not extend to two negative charges.

`Offplane.Three` is for three nonzero charges at sites that are not on one
line. Every equilibrium is coplanar with the sites (`Offplane.three_outside`)
and its weights have nonzero sum (`Offplane.three_mass`). With one negative
charge, two positive charges and positive sum, exactly one equilibrium has
weights of nonpositive sum (`Offplane.three_light`), and it is nondegenerate
(`Offplane.three_regular`). With two negative charges
and one positive charge, at most one equilibrium has weights of nonpositive
sum and negative potential (`Offplane.three_low`).

`Offplane.crest_iff` is for any charges at sites of a plane and a point x of
the plane that is not a site. The second derivative of the potential at x is
negative on every nonzero direction of the plane exactly when the weights at
x have negative sum and `Offplane.fold` is positive at x: nine times the sum
over the pairs of sites of the product of the two weights at x and the
squared sine of the angle at x between the two sites, minus twice the square
of the sum of the weights.

Three sites not on one line carry a positive charge at site k and two
negative charges. If site k and the images of the other two sites under
inversion in the unit sphere about site k are rigid on the plane
(`Dual.Rigid`, a hypothesis proved for no triangle), then at most one
equilibrium has weights of nonpositive sum and second derivative of the
potential negative on every nonzero direction of the plane
(`Offplane.three_crest`).

`Offplane.Frontier.rigid` derives rigidity from an inequality on a frontier,
in an abstract form. Let the equilibria of
positive charges with second derivative positive on S be the points e x,
for x in an open set K with compact closure, with charges a positive
multiple of charges c x whose potential at e x is 1. If for each y in K the
function x ↦ U_{c x}(e y) is continuous on the closure of K, has no local
minimum in K other than y, and is at least 1 on the frontier of K, then the
sites are rigid on S (through `Frontier.pos`). For the condition on local
minima: with ⟪q x, u x⟫ = 1 and q x orthogonal to the range of the
derivative of u at x, the values in a space of one more dimension, and the
form ⟪q z, u'' a b⟫ nondegenerate, a local minimum at z of x ↦ ⟪q x, w⟫
makes w a multiple of u z (`Frontier.critical_of_min`); and two barycentres
of the sites, for weights of sum 1 with positive weighted sums of squared
distances, whose distances to the sites are proportional, are equal
(`Frontier.eq_of_proportional`, by `Frontier.leibniz`). The same argument
gives rigidity for the charges of a set V and the points of a set L
(`Dual.RigidOn`) when only the equilibria in L of the charges of V are
asked to be points e x (`Frontier.rigid_on`).

`Offplane.Triangle` applies it to three sites not on one line. A pair x of
real numbers gives weights λ of sum 1 and the point of the plane of the
sites with these barycentric weights (`Triangle.point`), at distances rᵢ
from the sites. `Triangle.charge` is (λᵢ rᵢ³) divided by the power
Σ λᵢ rᵢ², and `Triangle.region` is the set of x with positive weights at
which the fold of these charges is positive. The inequality on the frontier
(`Triangle.Edge`) is Σ λᵢ(x) rᵢ(x)² ≤ Σ λᵢ(x) rᵢ(x)³ / rᵢ(y) for x on the
frontier of the region and y in the region. It makes the sites rigid on
their plane (`Triangle.rigid`, from `Triangle.cover`,
`Triangle.region_compact`, `Triangle.continuous` and `Triangle.minimum`).
When it holds for the images of the sites under inversion in the unit
sphere about site k, it gives the conclusion of `Offplane.three_crest`
(`Triangle.crest`). It is proved for no triangle.

For x in the region the potential of the charges of x is at least 1 at the
points of the parameters near x (`Triangle.own`, by the second-derivative
test `Dual.well`). So the chords of `Dual.Chord` apply. Let γ be a
continuous path of parameters on [0, 1] with γ t in the region for
0 < t < 1, along which the vector of the inverse distances of the point
from the sites is O + σ t (A + t B), with σ positive and continuous and no
coordinate of O positive, or A + t B + φ t D, with φ continuous, no
coordinate of D negative and one positive. Then the inequality of
`Triangle.Edge` holds with x = γ 0 and y = γ 1 (`Triangle.central`,
`Triangle.parallel`). In the first case it is enough of O that the charges
of γ t, 0 < t < 1, pair with it to less than 1 (`Triangle.centred`).

Paths of the first kind with O = 0 exist when the sites are lit
(`Triangle.Lit`): for x on the frontier of the region, y in the region and
0 < t < 1, the vector (1 − t) u(x) + t u(y), with u the vector of the
inverse distances of the point of a parameter from the sites, is a
positive multiple of u(z) for some z in the region. The parameters z, with
x and y at the ends, form a continuous path, because the ratios of the
inverse distances are continuous and injective on the compact closure of
the region. So lit sites satisfy `Triangle.Edge` (`Triangle.edge_of_lit`).
The cone over the region, the positive multiples of the vectors u(z) for z
in the region, is open (`Triangle.cone_open`, by the inverse function
theorem). Sites whose cone is convex are lit (`Triangle.lit_of_convex`),
so they satisfy `Triangle.Edge` (`Triangle.edge_of_convex`). Convexity of
the cone is proved for no triangle.

The origin may be replaced by a centre (`Triangle.Centre`): a vector O
with which the charges of each parameter of the closure of the region pair
to less than 1, and such that two parameters of the closure are equal when
their vectors u minus O are positive multiples of each other. The origin is
a centre (`Triangle.centre_zero`). Sites lit from a centre O
(`Triangle.LitFrom`, with u − O in place of u) satisfy `Triangle.Edge`
(`Triangle.edge_of_lit_from`). The cone from O over the region, the
positive multiples of the vectors u(z) − O for z in the region, is open
(`Triangle.coneFrom_open`), and sites whose cone from a centre is convex
are lit from it (`Triangle.lit_from_of_convex`), so they satisfy
`Triangle.Edge` (`Triangle.edge_of_convex_from`). No centre other than the
origin is exhibited here, and convexity of a cone for no triangle.

The path need not stay in the region. Let a path pass at time t through a
point with positive weights λᵢ, with velocity a there. If
‖a‖² < 3 Σ λᵢ ⟪nᵢ, a⟫², with nᵢ the unit vectors from the sites to the
point, then the potential of the charges of the point is at least 1 along
the path at the times near t (`Section.own`, from `Section.hessian`,
`Section.min_along` and `Section.taylor`). `Section.central` and
`Section.parallel` are `Triangle.central` and `Triangle.parallel` for
paths between two points of the closure of the region that at each time
between are in the region, or have positive weights and satisfy this
inequality on the velocity (`Section.Fit`). The inequality on the velocity is proved for the chords
of no chart.

At a point of the plane of coplanar sites that is not a site, the
determinant of the derivative of the field is the sum of the weights times
the fold (`Offplane.det_field`). With the signed count of the equilibria
(`Index.signed_card`) this turns `Triangle.Edge` into a count, for charges
all of whose equilibria are nondegenerate. Three positive charges at sites
not on one line, with `Triangle.Edge` for the sites, have at most four
equilibria (`Offplane.three_like`). So do one positive charge at site k
and two negative ones at sites not on one line, with `Triangle.Edge` for
the images of the sites under inversion in the unit sphere about site k
(`Offplane.three_mixed`). If `Triangle.Edge` holds for every three sites
not on one line, then three nonzero charges at distinct sites have at most
four equilibria (`Offplane.three_bound` for sites not on one line,
`Offplane.three_maxwell`). `Triangle.Edge` is proved for no triangle; the
bound of four with every equilibrium nondegenerate is proved without it
(`Offplane.three_nondegenerate`, below).

For three positive charges less is enough. The region is one sheet
(`Triangle.Sheet`) when two parameters of the region whose charges are
positive multiples of each other are equal. Then positive charges have at
most one equilibrium with second derivative positive on the plane
(`Triangle.sheet_subsingleton`), and three positive charges with every
equilibrium nondegenerate have at most four equilibria
(`Offplane.three_sheet`). The inequality on the frontier makes the region
one sheet (`Triangle.sheet_of_edge`). Without it, the region of every
three sites not on one line is one sheet (`Triangle.sheet`, below). So
three charges at distinct sites, all positive or all negative, with
every equilibrium nondegenerate, have at most four equilibria
(`Offplane.three_positive`, `Offplane.three_same`).

A tool of topology for one sheet, applied to no triangle here. A map
that is a covering over a simply connected, locally path connected set A,
from a Hausdorff space, is injective on each preconnected set that it
maps into A (`Covering.injOn`). A closed map with finite fibres over A
that is a homeomorphism near each point of the preimage of A is such a
covering (`Covering.injOn_of_closed`). For a map continuous on a compact
set K of a Hausdorff space, into a Hausdorff space, when the points of K
that it maps into A form an open set near each point of which it agrees
with a homeomorphism, the restriction to K is such a covering, and the
map is injective on each preconnected set of such points
(`Covering.injOn_of_isCompact`). For a continuous map on a compact space,
into a Hausdorff space, that is a homeomorphism near each point of a set
K, a preconnected set that misses the image of the complement of K and
holds a point outside the range misses the image of K
(`Covering.disjoint_image`). The two combine
(`Covering.injOn_of_frontier`). Let K be open with compact closure in a
Hausdorff space, and F continuous on the closure, into a Hausdorff space,
and near each point of K equal to a homeomorphism. Let a preconnected set
C miss the image of the frontier of K, hold a point outside the image of
the closure of K and have the image of the frontier in its closure, and
let the complement of the closure of C be simply connected and locally
path connected. Then F is injective on each preconnected subset of K.

For the triangle, `Triangle.normal` is the pair of the charges 1 and 2 of
a parameter divided by the sum of the three charges. For sites not on one
line the region is one sheet if and only if `Triangle.normal` is
injective on it (`Triangle.sheet_iff`). It is continuous on the closure
of the region (`Triangle.normal_continuousOn`) and a homeomorphism near
each parameter of the region (`Triangle.normal_local`): a direction along
which the derivative of the vector of the charges is a multiple of that
vector is zero (`Triangle.charge_radial`, from `Frontier.radial` and
`Frontier.pairings`). So the region is one sheet if it is preconnected
and some preconnected set C of the plane misses the image of the frontier
of the region under `Triangle.normal`, holds a point outside the image of
the closure, has the image of the frontier in its closure, and has a
simply connected complement of its closure (`Triangle.sheet_of_caustic`).
A point of C with negative first entry is such a point
(`Triangle.sheet_of_caustic'`). The region is connected (below), so the
set C is enough (`Triangle.sheet_of_outside`), and then three positive
charges with every equilibrium nondegenerate have at most four equilibria
(`Offplane.three_caustic`). Such a C is found for no triangle.

The region of a triangle is a set of small values of one complex
function. For three sites p of the complex plane and parameters with
weights λ and point z = Σ λᵢ pᵢ, `Disc.map` is
Ξ = Σ λᵢ (z − pᵢ) / conj (z − pᵢ). Where the point is no site,
‖Ξ‖² = 1 − 4 A² λ₀λ₁λ₂ (λ₂/(r₀²r₁²) + λ₁/(r₀²r₂²) + λ₀/(r₁²r₂²)), with rᵢ
the distances of the point from the sites and A twice the signed area of
the triangle of the sites (`Disc.norm_map_sq_area`). For sites not on one
line, at parameters with positive weights ‖Ξ‖ < 1 (`Disc.norm_lt_one`)
and Ξ is continuous (`Disc.continuousOn`), and for ρ < 1 the parameters
with positive weights and ‖Ξ‖ ≤ ρ form a compact set (`Disc.compact`).
Three sites s of space not on one line have a copy in the complex plane
(`Disc.copy`) for which each point has the same distances from the sites
(`Disc.dist_copy`). With Ξ the map of the copy, the fold of the charges
of a point with positive weights is 9/4 (1/9 − ‖Ξ‖²) divided by the
squared power (`Disc.fold_eq`), so `Triangle.region s` is the set of
parameters with positive weights and ‖Ξ‖ < 1/3 (`Disc.region_eq`).

For sites of the complex plane not on one line, Ξ is a bijection of the
parameters with positive weights onto the open unit disc (`Disc.bijOn`,
from `Disc.injOn` and `Disc.image`), with continuous inverse on the disc
(`Disc.inverse_continuousOn`). Near each such parameter Ξ is a
homeomorphism (`Disc.local`): its derivative there (`Disc.deriv`) is
injective (`Disc.linear_injective`). The proof of injectivity moves the
numbers 1/(z − pᵢ), with weights λᵢ|z − pᵢ|²/Π, by a real linear map to
a law on three points with mean 0, second moment 0 and mean squared
modulus 2 (`Moment.Isotropic`). For such a law the third moment is the
product of the points, the mean of |Z|²Z is their sum, and the product
exceeds the sum in modulus (`Moment.cube`, `Moment.mixed`,
`Moment.sum_lt`); `Disc.Core.zero` is the linear algebra that uses this.
Injectivity on the whole open triangle then follows from
`Covering.injOn_of_isCompact` on the compact sets ‖Ξ‖ ≤ ρ. There is
exactly one parameter with positive weights where Ξ = 0 (`Disc.centre`).
For 0 < ρ ≤ 1 the parameters with positive weights and ‖Ξ‖ < ρ form a
connected open set (`Disc.sublevel_connected`, `Disc.sublevel_open`), and
for 0 < ρ < 1 its closure and frontier are the sets ‖Ξ‖ ≤ ρ and ‖Ξ‖ = ρ
of parameters with positive weights (`Disc.sublevel_closure`,
`Disc.sublevel_frontier`). So the region of three sites of space not on
one line is connected (`Disc.region_connected`), its closure and frontier
are the sets ‖Ξ‖ ≤ 1/3 and ‖Ξ‖ = 1/3 of parameters with positive
weights, for Ξ the map of the copy (`Disc.region_closure`,
`Disc.region_frontier`), and every point of the closure has positive
weights (`Disc.region_closure_inside`).

A second tool for one sheet uses no covering (`Rim.injOn`). Let K be an
open set of the plane with compact closure, and F a map of the plane,
continuous on the closure of K, that agrees near each point of K with a
homeomorphism. Let the frontier of K be the range of a curve x of period
2π that has a derivative, never zero. Let μ be a real function such that
near each point of the frontier the closure of K lies where μ ≥ 0 and K
holds the points where μ > 0; let μ vanish on the frontier, with
derivative not zero there. Let F and μ be twice continuously
differentiable at the points of the frontier, and let κ ψ be a vector,
not zero, that the derivative of F at x ψ kills. This is `Rim`. Call ψ a
cusp if the derivative of μ at x ψ kills κ ψ. Write n · v for
`Line.dot n v`. Suppose that for each vector n ≠ 0 at most one ψ of
[0, 2π) has n · dF(v) = 0 for every v, with dF the derivative of F at
x ψ; that at most three ψ of [0, 2π) are cusps; and that at each cusp ψ,
for each n with n · dF(v) ≠ 0 for some v and all real b and c with
dμ(v) = c (n · dF(v)) for every v, the function
t ↦ μ(x ψ + t κ ψ) − c (n · F(x ψ + t κ ψ) − b) has a negative second
derivative at 0. Then F is injective on K. `Triangle.sheet_of_rim`,
below, applies it to the triangle, and the three hypotheses are proved
after it.

Two more statements hold for `Rim`. `Rim.over`: under the first two of
the three hypotheses, at most two points of the frontier of K have a
given image under F. `Rim.apart`: if F is injective on K, a point of K
and a point of the frontier of K have different images.

The proof counts along a line. `Fibre.subsingleton`: let X be a compact
set of a metric space, f a real function continuous on X, O a subset of
X and p a real number. Suppose that through each point x of O with
p ≤ f x a continuous section of f runs inside X over an interval to the
right of f x (`Fibre.Rises`), that f is injective on X near each point
x of O with p < f x, that f is injective on X near a point y, and that
every point z of X outside O with p < f z and z ≠ y is isolated in X.
Then O has at most one point with f = p. `Line.subsingleton` is the
case of the points of the closure of K that F sends into the line of
the v with n · v = n · P (`Line.fibre`), with f the product of
`Line.turn n` with F: for K and F as above and n ≠ 0, if that product is
injective near y on those points, and every point z ≠ y of the frontier
of K among them at which the product is larger than at P is isolated
among them, then at most one point of K is sent to P.
`Line.subsingleton'` is the same with smaller in place of larger. Two
local statements give the two hypotheses at the frontier. They are
about real functions A, μ, B of the plane, a point y with A y = μ y = 0
and a vector κ that the derivative of A at y, which is not zero, kills.
`Fold.injOn`: if A and μ are continuously differentiable at y, B is
continuous at each point near y, the derivative of μ at y does not kill
κ, and each z near y with μ z > 0 has a neighbourhood on which (A, B) is
injective, then B is injective on the z of a neighbourhood of y with
μ z ≥ 0 and A z = 0. `Fold.isolated`: if A and μ are twice continuously
differentiable at y, κ ≠ 0, the derivative of μ at y is c times that of
A, and t ↦ μ(y + tκ) − c A(y + tκ) has a negative second derivative at
0, then a neighbourhood of y holds no z ≠ y with μ z ≥ 0 and A z = 0.
`Fold.injOn_of_local`: a real function continuous on an order connected
set of ℝ and injective near each interior point of the set is injective
on the set. `Phase.rolle`: for a real function φ of period 2π with
derivative φ' at every point, in each [a, a + 2π) the number of zeros
of φ plus the number of common zeros of φ and φ' is at most the number
of zeros of φ'. In `Rim.injOn` the function φ is n · F(x ψ) − n · P for a
line through P and the image of a cusp; its derivative vanishes only at
cusps and where n · dF(v) = 0 for every v, so at most four times in a
period. In `Rim.over` the line goes through P and the image of a cusp
that is not over P, or is any line through P if every cusp is over P;
the parameters over P are zeros of φ, and a cusp on the line is a common
zero of φ and φ'.

Several sheets. `Fibre.card_le`: let X be a compact set of a metric
space, f a real function continuous on X, O a subset of X, p a real
number and Y a set. Suppose that through each point x of O with p ≤ f x
a continuous section of f runs inside X over an interval to the right of
f x, that f is injective on X near each point x of O with p ≤ f x and
near each point of Y, and that every point z of X outside O and outside
Y with p < f z is isolated in X. Then O has at most as many points with
f = p as Y has points of X with f > p. `Line.card_le`: let K be an open
set of the plane with compact closure, F continuous on the closure of K
and agreeing near each point of K with a homeomorphism, n ≠ 0, and Y a
set. If the product of `Line.turn n` with F is injective near each point
of Y on the points of the closure of K that F sends into the line of the
v with n · v = n · P, and every point of the frontier of K among them
that is not in Y and at which the product is larger than at P is
isolated among them, then K has at most as many points sent to P as Y
has points among them at which the product is larger than at P.
`Line.card_le'` is the same with smaller in place of larger.
`Line.injOn_crease`: for n ≠ 0, if F agrees at the points of the closure
of K near y with a map G that has an invertible strict derivative at y,
the product is injective near y on the points of the closure of K that F
sends into that line. `Rims` is the setting of several loops: K open
with compact closure, F continuous on the closure of K and agreeing near
each point of K with a homeomorphism, the frontier of K the union of the
ranges of a family of curves x i of period 2π, and F ∘ x i with
derivative γ' i at every point. `Rims.card_le`: in that setting with
finitely many curves, for n ≠ 0 and any point P, suppose that each point
of the frontier of K that F sends into the line through P is isolated
among the points of the closure of K sent into that line or has the
product injective near it on them. Then twice the number of points of K
sent to P, plus the number of pairs (i, ψ) with ψ in [0, 2π) such that
F (x i ψ) is on the line and x i ψ is isolated in that way, plus the
number of those pairs with F (x i ψ) on the line and n · γ' i ψ = 0, is
at most the number of pairs (i, ψ) with ψ in [0, 2π) and
n · γ' i ψ = 0. `Rims.encard_le`: in that setting with finitely many
curves and under that hypothesis, if the last number is at most 2k + 1,
at most k points of K are sent to P. The proof is `Phase.rolle` on each
loop and `Line.card_le`, `Line.card_le'` on the two sides of P.

Three more statements on phases are applied in
`Triangle.turns_of_cross`, below.
`Phase.log`: a complex function, continuous and nowhere zero on a compact
set K of a real normed space that is star-shaped about one of its
points, is exp ∘ L on K for a function L continuous on K. `Phase.count`:
let E be a continuous real function with E (ψ + 2π) = E ψ + kπ for every
ψ, k a natural number, such that whenever E ψ = nπ with n an integer,
E > nπ at the points close to ψ on its right and E < nπ at those close
on its left. Then each [a, a + 2π) holds at most k points at which E is
an integer multiple of π. `Phase.up` gives that hypothesis at a point ψ
with E ψ = nπ, n an integer: it asks that E be continuous at ψ, that a
function f have derivative f' at ψ, that f = −R sin E near ψ with R > 0
near ψ, and that f' cos (E ψ) < 0.

A tool of calculus for the cusps (`Chain`). Let E and G be real normed
spaces, f a map from E to G, and write Df and D²f for its first and
second derivatives. Let x and κ be curves in E with derivatives x' and
κ' at ψ, and let f be twice continuously differentiable at x ψ. Then
t ↦ Df(x t)(κ t) has derivative D²f(x ψ)(x')(κ ψ) + Df(x ψ)(κ') at ψ
(`Chain.hasDerivAt`). If f is twice continuously differentiable at y,
the second derivative at 0 of t ↦ f(y + t κ) is D²f(y)(κ)(κ), for each
vector κ (`Chain.line`). So if x' = a κ ψ with a real, that derivative
at ψ is a times the second derivative at 0 of t ↦ f(x ψ + t κ ψ), plus
Df(x ψ)(κ') (`Chain.cusp`). Let μ, real, and F, with values in G, be
twice continuously differentiable at y, ℓ a continuous linear functional
on G and b and c real. Then the second derivative at 0 of
t ↦ μ(y + t κ) − c (ℓ(F(y + t κ)) − b) is that of t ↦ μ(y + t κ) minus c
times ℓ of that of t ↦ F(y + t κ) (`Chain.combo`). The last two are
applied in `Triangle.cusps` and `Triangle.sharp`, below.

The triangle satisfies `Rim` (`Triangle.rim`). For sites p of the complex
plane, Ξ is smooth of every order at each parameter whose point is no
site (`Disc.contDiffAt`), with derivative `Disc.linear` there
(`Disc.fderiv_eq`). Let the sites not be on one line. At positive
weights `Disc.linear` is onto (`Disc.linear_surjective`). The inverse of
Ξ on the open unit disc, `Function.invFunOn (Disc.map p) Disc.inside`,
has values with positive weights (`Disc.inverse_mem`), is a right
inverse there (`Disc.map_inverse`), is smooth of every order at each
point of the disc (`Disc.inverse_contDiffAt`) and has a derivative there
that is a right inverse of `Disc.linear` (`Disc.inverse_hasFDerivAt`).
`Disc.curve p ρ ψ` is that inverse at ρ e^{iψ}; it has period 2π in ψ for
every ρ (`Disc.curve_periodic`). For 0 ≤ ρ < 1 it has positive weights
(`Disc.curve_mem`), Ξ is ρ e^{iψ} on it (`Disc.map_curve`), it is smooth
of every order (`Disc.curve_contDiff`, `Disc.curve_hasDerivAt`),
`Disc.linear` sends its velocity to i ρ e^{iψ} (`Disc.curve_deriv`), and
its range is the set of parameters with positive weights and ‖Ξ‖ = ρ
(`Disc.curve_range`). For 0 < ρ < 1 its velocity is never zero
(`Disc.curve_deriv_ne`) and it is injective on [0, 2π)
(`Disc.curve_injOn`). So the frontier of the region of three sites of
space not on one line is the range of the curve of the copy with ρ = 1/3
(`Disc.region_frontier_curve`). At positive weights ‖Ξ‖² has the strict
derivative h ↦ 2 Re(conj Ξ · `Disc.linear` h) (`Disc.normSqLinear`,
`Disc.normSq_hasStrictFDerivAt`) and is smooth of every order
(`Disc.normSq_contDiffAt`); where also Ξ ≠ 0 its derivative is not zero
(`Disc.normSq_fderiv_ne`).

Let s be three sites of space not on one line, p their copy, and for a
vector a of parameters let δ = `Triangle.shift s a` be the sum of the
`Disc.rate a j` times p j, the displacement of the point along a. The
displacement is linear (`Triangle.shift_add`, `Triangle.shift_smul`),
vanishes only at a = 0 (`Triangle.shift_eq_zero`) and is z at
`Triangle.lift s z` (`Triangle.shift_lift`). At positive weights the
normalised charges are twice continuously differentiable
(`Triangle.normal_contDiffAt`), and their derivative kills a if and only
if δ + 3 Ξ conj δ = 0 (`Triangle.kernel_eq`), if and only if
Re(δ conj δ') + 3 Re(δ δ' conj Ξ) = 0 for the displacement δ' along
every b (`Triangle.kernel_form`). On the frontier of the region the
derivative kills a if and only if |δ|² + 3 Re(δ² conj Ξ) = 0
(`Triangle.kernel_iff`); it kills some a ≠ 0
(`Triangle.kernel_exists`), is not zero (`Triangle.fderiv_ne_zero`), and
two vectors that it kills, the first not zero, are proportional
(`Triangle.kernel_line`). The proof writes the normalised charges near a
parameter with positive weights as (m₁/S, m₂/S), with mᵢ the weight λᵢ
times the cube of the distance rᵢ of the point of the copy from site i
(`Triangle.cube`) and S their sum, which is positive
(`Triangle.normal_near`, `Triangle.cube_pos`). The derivative of mᵢ
along a is rᵢ (ℓᵢ rᵢ² + 3 λᵢ Re(δ conj Pᵢ)), with ℓ = `Disc.rate a` and
Pᵢ the point minus site i (`Triangle.cube_hasFDerivAt`, with
`Triangle.disp` the displacement for sites of the plane), and real
numbers wᵢ with Σ wᵢ Pᵢ = 0 are (Σ wⱼ) λᵢ (`Triangle.relation`).

`Triangle.margin s` is 1/9 − ‖Ξ‖², twice continuously differentiable at
positive weights (`Triangle.margin_contDiffAt`), with derivative
h ↦ −2 Re(conj Ξ · `Disc.linear` h) (`Triangle.margin_fderiv`).
`Triangle.kernel s ψ` is the `Triangle.lift` of i e^{iψ/2}
(`Triangle.shift_kernel`); it is not zero (`Triangle.kernel_ne`), and
the derivative of the normalised charges at the point of parameter ψ of
the frontier curve kills it (`Triangle.kernel_ker`). That point has
positive weights, Ξ = e^{iψ}/3 there, and it is on the frontier
(`Triangle.curve_inside`, `Triangle.map_curve`,
`Triangle.curve_frontier`). So the region, the normalised charges, the
margin, the frontier curve and the kernel satisfy `Rim`
(`Triangle.rim`), and the region is one sheet if the three hypotheses of
`Rim.injOn` hold for them (`Triangle.sheet_of_rim`): at most one
parameter of [0, 2π) for each n ≠ 0, at most three cusps in [0, 2π), and
the negative second derivative at each cusp. The three are proved below
(`Triangle.turns`, `Triangle.cusps`, `Triangle.sharp`).

The first of the three is reduced to an inequality at single points
(`Triangle.turns_of_cross`). For real charges e at the three sites,
`Triangle.field s e x` is G = Σ eᵢ Pᵢ / rᵢ³, with Pᵢ the point of the copy
with parameters x minus site i and rᵢ = |Pᵢ|. For sites not on one line
and positive weights it is not zero when e has sum 0 and is not zero
(`Triangle.field_ne`), and for every e it is differentiable at such
parameters and continuous on their set
(`Triangle.field_differentiableAt`, `Triangle.field_continuousOn`). Let
x be on the frontier of the region of sites not on one line, let the
derivative dF of the normalised charges at x kill a, and let
n · dF(v) = 0 for every v. Then Re(conj G · δ) = 0 for the displacement δ
along a and the field G at x of the charges (n.2 − n.1, −n.2, n.1)
(`Triangle.field_of_turn`). With G the field of e at the point of
parameter ψ of the frontier curve, `Triangle.tilt s e ψ` is
Re(conj G · i e^{iψ/2}) and `Triangle.cotilt s e ψ` is
Re(conj G · e^{iψ/2}); for sites not on one line the tilt is
differentiable in ψ (`Triangle.tilt_differentiable`). Suppose, for sites
not on one line, that for all charges e of sum 0, not all zero, and
every zero ψ of the tilt of e, the derivative of the tilt at ψ times the
cotilt at ψ is negative. Then for each n ≠ 0 at most one ψ of [0, 2π) has
n · dF(v) = 0 for every v, with dF the derivative at the point of
parameter ψ: the first hypothesis of `Triangle.sheet_of_rim`. The proof
writes the tilt as −R sin E with R = |G| and E = ψ/2 − arg G, where arg G
is continuous on the closed disc ‖Ξ‖ ≤ 1/3 by `Phase.log`, so that E gains
π over a period, and applies `Phase.up` and `Phase.count`. The inequality
on the tilt is `Triangle.cross`, below.

A law at a fold (`Moment.Fold w c`) is three positive weights w of sum 1
and three complex numbers c such that, for the mean E with weights w,
E c = 0, E c² = 1/3 and E |c|² = 1. Write X = Re c, Y = Im c and m_jk for
the mean of X^j Y^k (`Moment.mom w c j k`). For such a law E X = E Y = 0,
E X² = 2/3, E Y² = 1/3 and E XY = 0 (`Moment.Fold.second`); every real
function g on the three points is E g + (3/2) E[gX] X + 3 E[gY] Y
(`Moment.Fold.complete`); and the numbers zᵢ = √(3/2) Xᵢ + i √3 Yᵢ carry an
isotropic law with the weights w (`Moment.Fold.isotropic`). With
R + i I = z₀z₁z₂ and R' + i I' = z₀ + z₁ + z₂: √(3/2) (6m₁₂ − m₃₀) = −(2/3) R,
√3 (5m₂₁ − 2m₀₃) = I + I'/3, √3 (6m₂₁ − 4m₀₃) = (4/3) I and
√(3/2) (2m₃₀ − 8m₁₂) = R + R'/3 (`Moment.Fold.third`). Three expressions
in the moments have closed forms and signs:
(5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) is
(4/27)(3R² + 3I² + RR' + II') and is positive (`Moment.Fold.det`,
`Moment.Fold.det_pos`); (m₃₀ − 6m₁₂)² + 4 (3m₂₁ − 2m₀₃)(m₂₁ − m₀₃) is
(2/27)(4R² + 3I² − II') and is positive (`Moment.Fold.turn`,
`Moment.Fold.turn_pos`); and
2 (6m₂₁ − 4m₀₃)² + 2 (2m₃₀ − 8m₁₂)² + (2/3)(−4m₄₀ + 36m₂₂) −
16 (m₂₁ + m₀₃) m₂₁ + (m₃₀ − 6m₁₂)(2m₃₀ − 8m₁₂) is
(2/27)(24R² + 15I² − RR' + II' + R'² + 2I'² + 12) and is at least 8/9
(`Moment.Fold.cusp`, `Moment.Fold.cusp_bound`).

The triangle carries such a law at each point of the frontier of its
region. For three sites s of space not on one line and a parameter x
with positive weights λ, let Pᵢ be the point of the copy minus site i,
rᵢ = |Pᵢ| and Π the power of the point. `Triangle.law s x` is the family
of the numbers λᵢ rᵢ² / Π; they are positive of sum 1 (`Triangle.law_pos`,
`Triangle.law_sum`), and with these weights the mean of 1/P is 0, the
mean of 1/|P|² is 1/Π and the mean of 1/P² is conj Ξ / Π
(`Triangle.law_mean`, `Triangle.law_size`, `Triangle.law_square`).
`Triangle.frame s x ψ` is the family of the numbers √Π e^{iψ/2} / Pᵢ. If
Ξ = e^{iψ}/3 at x, the law and the frame are a law at a fold
(`Triangle.fold_law`); this holds at the point of parameter ψ of the
frontier curve (`Triangle.fold_curve`). So the three expressions above
have their signs at every frontier point of every triangle.

The first expression is the orientation of the derivative of Ξ. Let x
have positive weights with Ξ = e^{iψ}/3 at x, for sites not on one line,
and write v = √Π e^{iψ/2} and m_jk for the moments of the law and the
frame at x (`Triangle.moment s x ψ j k`). If the displacement along a is
v (d₁ + i d₂) with real d₁ and d₂, then `Disc.linear` at x sends a to
e^{iψ} (A₁ d₁ + A₂ d₂), with A₁ = (6m₁₂ − m₃₀) + i (5m₂₁ − 2m₀₃) and
A₂ = (6m₂₁ − 4m₀₃) + i (2m₃₀ − 8m₁₂) (`Triangle.linear_frame`). Hence for
vectors a and b with displacements δ and δ' and images L a and L b under
`Disc.linear`, Im(conj(L a) L b) = −(Δ/Π) Im(conj δ δ'), where
Δ = (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) is positive
(`Triangle.orient`, `Triangle.orient_pos`): at such a point the
derivative of Ξ reverses orientation relative to the displacement. At
the point of parameter ψ of the frontier curve, with Π and the moments
taken there, the derivative of the margin along the kernel is
−(2/3)(6m₂₁ − 4m₀₃)/√Π (`Triangle.margin_kernel`), and along the vector
with displacement e^{iψ/2} it is −(2/3)(6m₁₂ − m₃₀)/√Π
(`Triangle.margin_cokernel`). No hypothesis of `Triangle.sheet_of_rim`
follows from this alone.

The orientation holds inside as well. For sites p of the plane not on
one line and a vector a, x ↦ `Disc.linear p x a` is continuous on the
parameters with positive weights (`Disc.linear_continuousOn`). For sites
s of space not on one line and a parameter x with positive weights, let
L₁ and Lᵢ be the values of `Disc.linear` at x on `Triangle.lift s 1` and
`Triangle.lift s i`, the vectors with displacements 1 and i. Then
Im(conj L₁ Lᵢ) < 0 (`Triangle.orient_inside`): this number is continuous
in x and never zero on a convex set, and it is negative at a point of
the frontier curve. So the derivative of the margin along the kernel
has a polar form (`Triangle.cusp_polar`): there are real functions R and
E of ψ, with E continuous, E (ψ + 2π) = E ψ + 3π and R > 0, such that at
the point of parameter ψ of the frontier curve the derivative of the
margin along the kernel is R ψ sin (E ψ), and
−(2/3)(2m₃₀ − 8m₁₂)/√Π = R ψ cos (E ψ), with Π and the moments taken at
that point. The proof writes the value of `Disc.linear` on the vector
with displacement z as z A + conj z B, with A = (L₁ − i Lᵢ)/2 and
B = (L₁ + i Lᵢ)/2. Then |A| < |B| by the orientation, so B − 3wA, taken
at the parameter with Ξ = w, is continuous and never zero on the closed
disc ‖w‖ ≤ 1/3, and it is exp ∘ Λ there with Λ continuous (`Phase.log`);
E ψ is 3ψ/2 − Im Λ at w = e^{iψ}/3. `Triangle.cusps`, below, counts the
cusps from this form.

The second derivative of Ξ along a line is explicit. Let p be sites of
the plane not on one line, x a parameter with positive weights λ and a
a vector, with ℓ = `Disc.rate a`, δ = Σ ℓⱼ pⱼ and Pᵢ the point minus
site i. The second derivative at 0 of t ↦ Ξ(x + t a) is
2 Σ ℓᵢ (δ/conj Pᵢ − Pᵢ conj δ/(conj Pᵢ)²) +
2 Σ λᵢ (−δ conj δ/(conj Pᵢ)² + Pᵢ (conj δ)²/(conj Pᵢ)³) (`Disc.second`).
Write Ξ'' for it. The second derivative at 0 of t ↦ ‖Ξ(x + t a)‖² is
2 ‖L a‖² + 2 Re(conj Ξ(x) Ξ''), with L a the value of `Disc.linear` at x
on a (`Disc.normSq_second`). Now let s be sites of space not on one
line, x the point of parameter ψ of the frontier curve and a the kernel
at ψ, with Π and the moments taken at x. Then
Re(conj(e^{iψ}) Ξ'') = (−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁)/Π
(`Triangle.map_second`), and the second derivative at 0 of the margin
along t ↦ x + t a is
−(2 (6m₂₁ − 4m₀₃)² + 2 (2m₃₀ − 8m₁₂)² +
(2/3)(−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁))/Π (`Triangle.margin_second`).

The first hypothesis of `Triangle.sheet_of_rim` holds (`Triangle.turns`).
`Triangle.lift s` is additive and commutes with real multiples
(`Triangle.lift_add`, `Triangle.lift_smul`), and the kernel has
derivative −1/2 times `Triangle.lift s` at e^{iψ/2}, at ψ
(`Triangle.kernel_hasDerivAt`); these need no hypothesis on the sites.
Let the sites not be on one line, x the point of parameter ψ of the
frontier curve and t the velocity of the curve at ψ; take Π, the moments
and Δ = `Triangle.delta s x ψ` at x. Δ is the first of the three
expressions of a law at a fold, and it is positive (`Triangle.delta_pos`).
The displacement of t is
√Π e^{iψ/2} ((6m₂₁ − 4m₀₃)/(3Δ) + i (m₃₀ − 6m₁₂)/(3Δ)) (`Triangle.tangent`).
If 6m₂₁ − 4m₀₃ = 0, then 2m₃₀ − 8m₁₂ ≠ 0 and t is √Π/(3 (2m₃₀ − 8m₁₂)) times
the kernel at ψ (`Triangle.tangent_cusp`). At a parameter with positive
weights the derivative of the field G of charges e along a is
Σ eᵢ (δ/rᵢ³ − 3 Pᵢ Re(δ conj Pᵢ)/rᵢ⁵), with δ the displacement along a
(`Triangle.field_fderiv`). The derivative of the tilt of e at ψ is
Re(conj(dG t) · i e^{iψ/2}) minus half the cotilt at ψ, with dG the
derivative of G at x (`Triangle.tilt_deriv`). For any charges e, if the
tilt vanishes at ψ then its derivative at ψ is −T/(2Δ) times the cotilt
at ψ, with T = (m₃₀ − 6m₁₂)² + 4 (3m₂₁ − 2m₀₃)(m₂₁ − m₀₃), the second of
the three expressions (`Triangle.tilt_slope`). T and Δ are positive, and
for e of sum 0, not all zero, the tilt and the cotilt do not vanish at
the same ψ. So at each zero of the tilt the derivative of the tilt times
the cotilt is negative (`Triangle.cross`), and by
`Triangle.turns_of_cross`, for each n ≠ 0 at most one ψ of [0, 2π) has
n · dF(v) = 0 for every v, with dF the derivative of the normalised
charges at the point of parameter ψ (`Triangle.turns`).

The other two hypotheses hold as well, so the region is one sheet
(`Triangle.sheet`). Let the sites not be on one line, write x ψ for the
point of parameter ψ of the frontier curve, κ ψ for the kernel, μ for the
margin and F for the normalised charges, and take Π and the moments at
x ψ. Put a = 6m₁₂ − m₃₀, β = 2m₃₀ − 8m₁₂ and
B = −4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁. At a cusp 6m₂₁ = 4m₀₃
(`Triangle.margin_kernel`), so β ≠ 0, the velocity of the curve is
√Π/(3β) times κ ψ (`Triangle.tangent_cusp`), and the third expression of
a law at a fold is G = 2β² + (2/3) B − a β ≥ 8/9. By `Chain.cusp`, at a
cusp the derivative in ψ of dμ(x ψ)(κ ψ) is
−(2β² + (2/3) B)/(3β√Π) + a/(3√Π). Times R cos E = −(2/3) β/√Π of
`Triangle.cusp_polar` this is (2/9) G/Π > 0. So `Phase.up` applies to
ψ ↦ −dμ(x ψ)(κ ψ), which is −R sin E, and by `Phase.count` at most three
ψ of [0, 2π) are cusps (`Triangle.cusps`). Now let ψ be a cusp, n a
vector and b and c real with dμ(v) = c (n · dF(v)) for every v, the
derivatives taken at x ψ. As dF(x ψ)(κ ψ) = 0 for every ψ
(`Triangle.kernel_ker`), `Chain.cusp` gives c (n · F'') = −a β/Π, with F''
the second derivative at 0 of t ↦ F(x ψ + t κ ψ). By `Chain.combo` the
second derivative at 0 of t ↦ μ(x ψ + t κ ψ) − c (n · F(x ψ + t κ ψ) − b)
is −(2β² + (2/3) B)/Π + a β/Π = −G/Π < 0 (`Triangle.sharp`).
`Triangle.sheet` is `Triangle.sheet_of_rim` with `Triangle.turns`,
`Triangle.cusps` and `Triangle.sharp`. So three positive charges at
distinct sites of space, with every equilibrium nondegenerate, have at
most four equilibria (`Offplane.three_positive`): for sites not on one
line by `Offplane.three_sheet`, and for sites on one line because the
equilibria are then isolated, and nonzero charges at three distinct
sites on one line have at most two isolated equilibria
(`Cauchy.collinear_isolated_encard`). The same holds for charges all
positive or all negative (`Offplane.three_same`).

For sites not on one line the count is exact. Say that positive charges
q at sites p are over the region when q = k • `Triangle.charge p x` for a
parameter x of the region of p and a real k > 0. Three positive charges
at sites not on one line, with every equilibrium nondegenerate, have
exactly four equilibria if they are over the region
(`Offplane.three_four`) and exactly two if they are not
(`Offplane.three_two`). By `Offplane.like_card` the number of equilibria
plus 1 is 3 plus twice the number of minima in the plane; there is at
most one (`Triangle.sheet_subsingleton`), and there is one exactly when
the charges are over the region (`Triangle.cover` one way,
`Triangle.equilibrium` and `Triangle.hessian_pos` the other).

The equilibria of positive charges are parametrised. Write
`Triangle.ratio t` for (t 1/σ, t 2/σ), σ the sum of the entries of a
charge vector t, so that `Triangle.normal s x` is the ratio of
`Triangle.charge s x` (`Triangle.normal_eq`). An equilibrium of positive
charges t at three sites is the point of a parameter with positive
weights, and t is a positive multiple of the charges of the parameter
(`Triangle.param`). For sites not on one line the equilibria of positive
charges t are the points of the parameters with positive weights whose
normalised charges are the ratio of t (`Triangle.equilibria_eq`), and
those at which the second derivative of the potential is positive on
the plane are the points of the parameters of the region with that
ratio (`Triangle.minima_eq`). At such a parameter where the map Ξ to
the disc has norm other than 1/3 the equilibrium is nondegenerate
(`Triangle.regular`): the determinant of the derivative of the field is
the sum of the weights times the fold (`Offplane.det_field`), and the
fold is a positive multiple of 1/9 − ‖Ξ‖² (`Disc.fold_eq`).

`Triangle.outer s` is the set of parameters with positive weights at
which ‖Ξ‖ > 1/3. For sites not on one line a parameter with positive
weights is in the region, on its frontier or in the outer set
(`Triangle.inside_cases`); the outer set is open (`Triangle.outer_open`)
and its closure holds the frontier of the region
(`Triangle.frontier_outer`); the normalised charges are continuous at
each parameter with positive weights (`Triangle.normal_continuousAt`)
and are the map of an open partial homeomorphism near each point of the
outer set (`Triangle.normal_local_outer`), since their derivative kills
a only if δ = −3Ξ conj δ for the displacement δ of a
(`Triangle.kernel_eq`); and the image of the frontier under the
normalised charges has measure zero (`Triangle.caustic_null`), by the
Sard lemma of Mathlib, the derivative having a kernel on the frontier
(`Triangle.kernel_exists`).

Three positive charges at distinct sites of space have at most four
equilibria, with no hypothesis on the equilibria
(`Offplane.three_positive_any`), and so do three charges all positive
or all negative (`Offplane.three_same_any`). For sites on one line this
is `Offplane.like_row`. For sites not on one line it says that at most
four parameters with positive weights have given normalised charges
(`Triangle.fibre_le`). Call a value regular if no point of the frontier
of the region has it. Over a regular value every equilibrium is
nondegenerate, so `Offplane.like_card` applies: at most four parameters
lie over it, at most one in the region and at most three in the outer
set. Now let a point x of the frontier lie over P. No point of the
region lies over P (`Rim.apart`), and at most two points of the
frontier do (`Rim.over`). At most two points of the outer set lie over
P. Suppose three do. Near each of them the normalised charges are a
homeomorphism, so every value close to P is taken close to each. As x
is in the closure of the outer set, where the normalised charges are
open, and the image of the frontier has measure zero, some point of the
outer set close to x has a regular value close to P. That value is
taken at four points of the outer set, against the bound of three.

Positive charges at n ≥ 1 distinct sites of a plane, all of whose
equilibria are nondegenerate, have all their equilibria in the plane
(`Offplane.like_plane`), and the number of equilibria plus 1 is n plus
twice the number of those at which the second derivative of the potential
is positive on the plane (`Offplane.like_card`, from `Offplane.like_iff`
and `Index.signed_balance`). At rigid sites there is at most one of those,
so at most n + 1 equilibria (`Offplane.like_rigid`). `three_like` is the
case n = 3. Rigidity is proved for no sites. If the charges lie in a set V
and m pieces of space, each rigid for V on the plane (`Dual.RigidOn`),
hold every equilibrium at which the second derivative is positive on the
plane, there are at most n − 1 + 2m equilibria (`Offplane.like_pieces`,
from `Dual.pieces`). Rigidity of a piece is proved for no sites.

Positive charges at n ≥ 1 distinct sites on one line have at most n − 1
equilibria, with no hypothesis on the equilibria (`Offplane.like_row`).
Every equilibrium is on the line, because the sum of the weights is
positive and its product with the point is the sum of the weighted
sites (`Offplane.centre`). The equilibria on the line are finite in
number (`Axial.card_on_line`), so each is isolated, and
`Cauchy.collinear_isolated_encard` counts the isolated equilibria.

A signed law on three points (`Moment.Law`) has nonzero real weights of
sum 1 and complex points Z with E Z = 0, E Z² = 0 and E |Z|² = s; an
isotropic law is one with s = 2 (`Moment.Isotropic.law`). Write e₁ and
e₃ for the sum and the product of the points. For s ≠ 0 the mean of
|Z|²Z is (s/2) e₁, |e₃|² = (s/2)² |e₁|² + s³ and
|e₃|² = (s/2)³ (Σ 1/wᵢ − 1) (`Moment.Law.mixed`, `Moment.Law.product`,
`Moment.Law.product_weights`). For s = −2 with w₀ < 0 and w₁ < 0 this
gives 1 < |e₃|² and |e₁| < 3 |e₃| (`Moment.Law.one_lt`,
`Moment.Law.sum_lt`). A signed law at a fold (`Moment.Anti`) has
weights w₀ < 0 and w₁ < 0 of sum 1 and points c with E c = 0,
E c² = −1/3 and E |c|² = −1; the numbers √(3/2) Re c + i √3 Im c carry a
signed law with s = −2 (`Moment.Anti.law`). The expressions of
`Moment.Fold.det_pos` and `Moment.Fold.turn_pos` are positive for it, and
so is that of `Moment.Fold.cusp_bound` with the sign of its term
(2/3)(−4m₄₀ + 36m₂₂) reversed (`Moment.Anti.det_pos`,
`Moment.Anti.turn_pos`, `Moment.Anti.cusp_pos`).

Outside the triangle the identity of `Disc.norm_map_sq_area` keeps its
form. With the power Π = `Disc.power p x` = Σ λᵢ ‖Pᵢ‖², which is the sum
over the pairs i < j of λᵢ λⱼ ‖pᵢ − pⱼ‖² (`Disc.power_eq`), at every
point off the sites 1 − ‖Ξ‖² = 4 A² λ₀ λ₁ λ₂ Π / (‖P₀‖² ‖P₁‖² ‖P₂‖²),
whatever the signs of the weights (`Disc.one_sub_norm_map_sq`). For
sites not on one line: where λ₀ < 0 and λ₁ < 0 the power is negative and
‖Ξ‖ > 1 (`Disc.power_neg`, `Disc.one_lt_of_vertex`); where λ₀ > 0,
λ₁ > 0 and λ₂ < 0, ‖Ξ‖ < 1 if Π < 0 and ‖Ξ‖ > 1 if Π > 0
(`Disc.norm_lt_one_of_edge`, `Disc.one_lt_of_cap`). The far region
(`Disc.far`), the parameters with λ₀ > 0, λ₁ > 0, λ₂ < 0 and Π < 0, is
open (`Disc.far_open`). For sites not on one line, on it
1 − ‖Ξ‖² ≤ 4 λ₀ λ₁ (`Disc.one_sub_le_far`) and (1 − ‖Ξ‖²) |A|³ ‖P₀‖ ‖P₁‖ is at most a
constant of the sites times ‖P₂‖ (`Disc.decay_far`), so for ρ < 1 its
parameters with ‖Ξ‖ ≤ ρ form a compact set (`Disc.far_compact`).

`Disc.Core.zero_law` extends `Disc.Core.zero` to a signed law of size
s ≠ 0 and a, b > 0 with |a² − b²| (|s|/2) ‖e₁‖ < (a² + b²) ‖e₃‖. For
sites not on one line, at a parameter of the far region with ‖Ξ‖ ≤ 1/3
the derivative of Ξ is injective and Ξ is a local homeomorphism (`Disc.linear_injective_far`,
`Disc.local_far`): the numbers u/Pᵢ, with weights λᵢ ‖Pᵢ‖²/Π, rescale to
a signed law of size −2 with w₀ < 0 and w₁ < 0, so ‖e₁‖ < 3 ‖e₃‖, while
|a² − b²| = (a² + b²) ‖Ξ‖. For sites not on one line Ξ has at most one
zero in the far region (`Disc.zero_unique`): at a zero the numbers √(−2Π)/Pᵢ carry a signed law
of size −2, and its weights fix λ₀ c = −λ₂ a and λ₁ c = −λ₂ b, with a,
b, c the lengths of the edges p₁p₂, p₀p₂, p₀p₁ (`Disc.zero_weights`).
A covering over a simply connected, locally path connected set A with
at most one point over some point of A is injective on the preimage of
A (`Covering.injOn_of_subsingleton`). Under the hypotheses of
`Covering.injOn_of_isCompact` on F, a compact set K and A, if K has at
most one point over some point of A, then F is injective on the points
of K that it maps into A (`Covering.injOn_of_isCompact_subsingleton`).

The lobe (`Disc.lobe`) is the set of parameters of the far region with
‖Ξ‖ < 1/3. For sites not on one line: Ξ is continuous on the far region
(`Disc.continuousOn_far`), the lobe is open (`Disc.lobe_open`), and Ξ is
injective on the parameters of the far region with ‖Ξ‖ ≤ 1/3
(`Disc.injOn_far`), by `Covering.injOn_of_isCompact_subsingleton` over
the disc of radius 1/3 with `Disc.far_compact`, `Disc.local_far` and
`Disc.zero_unique`, and at the circle by local homeomorphisms at two
points with one image. The closure and the frontier of the lobe are the
sets ‖Ξ‖ ≤ 1/3 and ‖Ξ‖ = 1/3 of the far region, and the closure is
compact (`Disc.lobe_closure`, `Disc.lobe_frontier`,
`Disc.lobe_compact`). If moreover the lobe is not empty, Ξ maps it onto
the open disc of radius 1/3 and its closure onto the closed disc
(`Disc.image_lobe`, `Disc.image_far`), and the frontier of the lobe is
the range of the loop `Disc.loop p ψ`, the parameter that Ξ takes to
e^{iψ}/3 (`Disc.loop_range`, `Disc.map_loop`): the loop has period 2π
(`Disc.loop_periodic`), is n times continuously differentiable for every
n (`Disc.loop_contDiff`), `Disc.linear` takes its velocity to
i e^{iψ}/3, which is not zero (`Disc.loop_deriv`, `Disc.loop_deriv_ne`),
and it is injective on [0, 2π) (`Disc.loop_injOn`). For three sites of
space not on one line and a parameter with no weight zero and nonzero
power, the fold of its charges at its point is
9/4 (1/9 − ‖Ξ‖²) divided by the squared power (`Disc.fold_eq_any`), so
it is positive exactly when ‖Ξ‖ < 1/3 (`Disc.fold_pos_iff`), and on the
far region a positive fold puts the parameter in the lobe
(`Disc.fold_pos_far`).

`Offplane.three_mixed_of` is `Offplane.three_mixed` with the conclusion
of `Triangle.crest` as its hypothesis in place of the inequality; the
opposite charges have nondegenerate equilibria when the charges do
(`Offplane.reg_neg`), and three nonzero charges at distinct sites on one
line with nondegenerate equilibria have at most two
(`Offplane.three_collinear`). Beyond an edge: `Triangle.beyond s x` is
the pair of charges 0 and 1 of x divided by its charge 2, and
`Triangle.Wide s` says that this map is injective on the lobe of the
copy of s. For three sites of space not on one line and an equilibrium
z of charges t whose weights have a nonzero sum W, the parameter with
weights the Coulomb weights divided by W has point z, and the fold of t
at z is 9/4 W² (1/9 − ‖Ξ‖²) there (`Triangle.fold_param`). With the
sites in the plane where the inner product with the unit vector v is b,
t₂ > 0 and t₀, t₁ < 0, an equilibrium with W ≤ 0 at which the second
derivative of the potential is negative on the plane is the point of a
parameter of the lobe whose charges are a positive multiple of t
(`Triangle.crest_lobe`), so `Triangle.Wide` leaves at most one
(`Triangle.crest_wide`). Hence, at sites not on one line with every
equilibrium nondegenerate, one positive charge at site k and two
negative ones have at most four equilibria if `Triangle.Wide` holds for
the sites relabelled by the transposition of k and 2
(`Offplane.three_mixed_wide`); and if `Triangle.Wide` holds for every
three sites not on one line, three nonzero charges at distinct sites
with nondegenerate equilibria have at most four equilibria
(`Offplane.three_bound_wide`, `Offplane.three_maxwell_wide`).
`Triangle.Wide` holds for every three sites of space not on one line
(`Triangle.wide`, below).

`Offplane.Lobe` redoes the frame of the frontier of the triangle on the lobe,
where the power Π is negative. For three sites of space not on one line, at
a parameter of the far region the point is no site and Π < 0 (`Lobe.off`,
`Lobe.power_neg`). For such sites, at a parameter of the far region where
Ξ = e^{iψ}/3, the numbers λᵢrᵢ²/Π (`Triangle.law`) and √(−Π) e^{iψ/2}/Pᵢ
(`Lobe.frame`) are a signed law at a fold (`Lobe.anti_law`), and for a
nonempty lobe so are those at the loop at ψ (`Lobe.anti_loop`). For a signed
law at a fold every real function g on the three points is
E g − (3/2) E[gX] X − 3 E[gY] Y (`Moment.Anti.complete`). Write mⱼₖ for its
moments (`Lobe.moment`), A₁ = (6m₁₂ − m₃₀) + i (5m₂₁ − 2m₀₃),
A₂ = (6m₂₁ − 4m₀₃) + i (2m₃₀ − 8m₁₂) and Δ = Im A₁ Re A₂ − Re A₁ Im A₂
(`Lobe.delta`). For sites not on one line, at a parameter of the far region
where Ξ = e^{iψ}/3, the derivative of Ξ along a vector of displacement
√(−Π) e^{iψ/2} (d₁ + i d₂) is −e^{iψ} (A₁d₁ + A₂d₂) (`Lobe.linear_frame`),
Δ > 0 (`Lobe.delta_pos`) and Im(conj(L a) L b) = (Δ/Π) Im(conj δ δ′) for the
derivatives L a, L b along vectors of displacements δ, δ′ (`Lobe.orient`).
For sites not on one line and a nonempty lobe, at the loop at ψ: the
derivative of the margin along the kernel is (2/3)(6m₂₁ − 4m₀₃)/√(−Π)
(`Lobe.margin_kernel`); its second derivative along the kernel is
(2(6m₂₁ − 4m₀₃)² + 2(2m₃₀ − 8m₁₂)² − (2/3)(−4m₄₀ + 36m₂₂ + 24(m₂₁ + m₀₃)m₂₁))/Π
(`Lobe.margin_second`); the velocity of the loop has displacement
√(−Π) e^{iψ/2} ((4m₀₃ − 6m₂₁) + i (6m₁₂ − m₃₀))/(3Δ) (`Lobe.tangent`), and
where 6m₂₁ = 4m₀₃ it is −√(−Π)/(3(2m₃₀ − 8m₁₂)) times the kernel
(`Lobe.tangent_cusp`). For sites not on one line and a nonempty lobe, the
inverse of Ξ on the closure of the lobe (`Lobe.inverse`) is continuous on the
closed disc of radius 1/3 (`Lobe.inverse_continuousOn`), and the derivative
of the margin along the kernel at the loop at ψ is R ψ sin (E ψ) with R > 0,
E continuous and E (ψ + 2π) = E ψ + 3π (`Lobe.cusp_polar`). For sites not on
one line, Im(conj L₁ Lᵢ) < 0 on the closure of the lobe, with L₁ and Lᵢ the
derivatives of Ξ along the vectors of displacement 1 and i
(`Lobe.orient_closure`).

For sites not on one line, `Triangle.beyond s` is twice continuously
differentiable at each parameter of the far region, its derivative there
kills a vector exactly when the displacement δ of the vector satisfies
δ + 3Ξ conj δ = 0 (`Lobe.kernel_eq`), and that derivative is not zero
(`Lobe.fderiv_ne_zero`); near each parameter of the lobe the map agrees
with a homeomorphism (`Lobe.beyond_local`). For sites not on one line and a
nonempty lobe its derivative at the loop at ψ kills the kernel at ψ
(`Lobe.kernel_ker`). For sites not on one line and charges e with e₂ = 0, not
all 0, the field Σ eᵢPᵢ/rᵢ³ at a parameter of the far region is not zero
(`Lobe.field_ne`). For sites not on one line and a nonempty lobe, where the
tilt Re(conj G · i e^{iψ/2}) of charges e at the loop vanishes, its
derivative is −T/(2Δ) times the cotilt Re(conj G · e^{iψ/2}), with
T = (m₃₀ − 6m₁₂)² + 4(3m₂₁ − 2m₀₃)(m₂₁ − m₀₃) (`Lobe.tilt_slope`); T > 0, so
for each vector n ≠ 0 at most one parameter of [0, 2π) has the image of the
derivative of `Triangle.beyond s` at the loop orthogonal to n
(`Lobe.turns`). For sites not on one line and a nonempty lobe, [0, 2π) holds
at most three parameters at which the derivative of the margin at the loop
kills the kernel (`Lobe.cusps`), and at each of them, for a vector n and
reals b, c such that the derivative of the margin is c times the product of
n with the derivative of `Triangle.beyond s`, the second derivative at 0 of
t ↦ μ(x + t κ) − c (n · `Triangle.beyond s` (x + t κ) − b) is negative, with
μ the margin, x the loop and κ the kernel at that parameter (`Lobe.sharp`).

For three sites of space not on one line and a nonempty lobe, the lobe of
the copy, `Triangle.beyond s`, the margin, the loop and the kernel satisfy
`Rim` (`Lobe.rim`); the derivative of the margin at the loop is not zero
(`Lobe.margin_fderiv_ne`). With `Lobe.turns`, `Lobe.cusps` and `Lobe.sharp`
as the three hypotheses of `Rim.injOn`, `Triangle.Wide s` holds for every
three sites s of space not on one line (`Triangle.wide`; an empty lobe needs
nothing). So three nonzero charges at distinct sites, with every
equilibrium nondegenerate, have at most four equilibria
(`Offplane.three_nondegenerate`).

Take three charges at sites not on one line, in the plane where the inner
product with the unit vector v is b, one positive at site k and two
negative, and call a crest an equilibrium whose weights have nonpositive
sum and at which the second derivative of the potential is negative on the
nonzero vectors orthogonal to v. With every equilibrium nondegenerate, the
equilibria are finite in number, and their number is twice the sum of the
number of crests and the number of equilibria whose weights have
nonnegative sum, plus the sign of the sum Q of the charges, plus 1
(`Offplane.three_mixed_count`): twice the number of crests plus 2 if Q ≠ 0
(`Offplane.three_mixed_card`) and plus 1 if Q = 0
(`Offplane.three_neutral_card`). In that setting there is at most one crest,
with no hypothesis of nondegeneracy (`Offplane.three_crest_any`), and with
every equilibrium nondegenerate at most three equilibria are not crests
(`Offplane.three_rest`). Three nonzero charges of zero sum at distinct sites
of space, with every equilibrium nondegenerate, have at most three
equilibria (`Offplane.three_neutral`).

With no hypothesis of nondegeneracy: for three sites of space not on one
line, `Lobe.ratio s` takes a parameter to (λ₀r₀³/(λ₂r₂³), λ₁r₁³/(λ₂r₂³)),
and for nonzero charges q the equilibria are the points of the parameters
with nonzero weights whose ratio is (q₀/q₂, q₁/q₂) (`Lobe.equilibria_ratio`).
For sites not on one line the ratio is `Triangle.beyond s` where the power
is not zero (`Lobe.ratio_eq_beyond`); where the weights are nonzero and
‖Ξ‖ ≠ 1/3 it agrees near the parameter with a homeomorphism
(`Lobe.ratio_local`) and the equilibria there are nondegenerate
(`Lobe.regular_ratio`); for q₀, q₁ < 0 < q₂ and sites in the plane where the
inner product with the unit vector v is b, the crests are the points of the
parameters of the lobe whose ratio is (q₀/q₂, q₁/q₂) (`Lobe.crests_eq`); a
parameter with nonzero weights and λ₀λ₁ > 0 > λ₀λ₂ is in the lobe, on its
frontier, or has ‖Ξ‖ > 1/3 (`Lobe.cases_of_signs`); every point of the
frontier of the lobe is a limit of parameters with nonzero weights and
‖Ξ‖ > 1/3 (`Lobe.frontier_rest`); and the image of that frontier under the
ratio has measure zero (`Lobe.caustic_null`). For sites not on one line and
a value with two negative entries, at most four parameters with nonzero
weights have that value as ratio (`Lobe.fibre_le`). So three nonzero
charges at sites of space not on one line have at most four equilibria
(`Offplane.three_any`).




`Offplane.Sharp.infinite` gives five nonzero charges at coplanar sites,
not all on one line and not all on one circle, with infinitely many
equilibria off the plane. Those sites have two collinear triples
(`Offplane.Sharp.triples`). So `five_bound` fails if its hypothesis on
triples is weakened to the sites not all being on one line.
-/
