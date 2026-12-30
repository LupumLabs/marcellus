# Polynomial Maxwell

**Open.** For N distinct point charges of arbitrary nonzero real strengths
in three dimensions, can one polynomial in N bound all isolated equilibria?
Every such polynomial has degree at least three. The cubic obstruction
persists with equal numbers of +1 and −1 charges inside any prescribed
open spherical cap. The best asymptotic bound proved here is
[O(2ᴺ N^(5/2))](Max/Hypotheses/PolyMax/Challenge/Concentration/SquareRoot.lean).
The [exact complex degree](Max/Hypotheses/PolyMax/ComplexDegree.lean)
explains the factor 2ᴺ.

See the [challenge guide](POLYMAX_CHALLENGE.md) for the Palomar
statement, comparison with the published reductions, and the current
bounds on the share of a single signing. The [December handoff](POLYMAX_HANDOFF.md)
compares the approaches, their assumptions and their failure cases.

## Entry points

All module names below follow `Max.Hypotheses.PolyMax`. Import
[Basic](Max/Hypotheses/PolyMax/Basic.lean) for the original problem.
Its only project dependency is the [physical field](Max/Hypotheses/Electrostatics/Coulomb.lean).
A site is never an equilibrium. Isolation is relative to the entire
equilibrium set. `IsolatedBound B` tests **every finite subset** so
the convention that an infinite set has natural cardinality zero cannot
make the bound vacuous.

| Goal | Statement | Transfer to the isolated count |
| --- | --- | --- |
| Original question | [Basic](Max/Hypotheses/PolyMax/Basic.lean) · `PolynomialMaxwell` | A single C and d work for all N and all inputs |
| Regular equilibria | [Regular](Max/Hypotheses/PolyMax/Regular.lean) · `RegularBound` | [Same B](Max/Hypotheses/PolyMax/Reduction.lean), even if other zeros are singular |
| Integer data with rational certificates | [Witness.Basic](Max/Hypotheses/PolyMax/Witness/Basic.lean) · `CertificateBound` | [Same B](Max/Hypotheses/PolyMax/Witness.lean), no precision cutoff |
| One small-field component | [Occupancy](Max/Hypotheses/PolyMax/Occupancy.lean) · `OccupancyBound` | [B(N+4)](Max/Hypotheses/PolyMax/Reduction.lean) for any positive threshold schedule |
| Smaller orientation class | [Index.Basic](Max/Hypotheses/PolyMax/Index/Basic.lean) · `Index.MinorityBound` | [2B(N) + N − 1](Max/Hypotheses/PolyMax/Index/Reduction.lean) |
| One signed level count | [Energy.Bounds](Max/Hypotheses/PolyMax/Energy/Bounds.lean) · `Energy.FiberBound` | [B(N) + N](Max/Hypotheses/PolyMax/Energy/Reduction.lean) |
| Signed volume in bounded coordinates | [Energy.Bounds](Max/Hypotheses/PolyMax/Energy/Bounds.lean) · `Energy.AreaBound` | [B(N) + N](Max/Hypotheses/PolyMax/Energy/Reduction.lean) |

The last three tests may assume a nonzero dipole and regularity at
**every** equilibrium. The reductions preserve the existence of a polynomial
bound of each fixed positive degree. The [aggregate](Max/Hypotheses/PolyMax.lean)
imports the proofs and examples. Keep a problem statement independent of
that aggregate so it can be used without importing a solution route.

## Research priorities

1. **Bound the share of one signing.** On a family attaining the
   maximum for each N, [Sheets](Max/Hypotheses/PolyMax/Challenge/Sheets.lean)
   compares one physical count to the average over all signings.
   A polynomial ratio suffices and is necessary.
2. **Control cancellation.** The [angular trace](../docs/maxwell-angular.typ)
   has cubic total and weights in [0,1] at every real position.
   [Sheets.Angular](Max/Hypotheses/PolyMax/Challenge/Sheets/Angular.lean)
   reduces the question in both directions to a polynomial lower bound
   on the sum over nonreal positions. The [signed volume](#signed-volume)
   gives another formulation where cancellations matter.
3. **Remove the geometric and strength restrictions.** The
   [annulus bounds](Max/Hypotheses/PolyMax/Annulus.lean) save an
   exponential factor on broad families. The
   [deep gap estimate](../docs/maxwell-deep-gap.typ) on paper allows
   two groups of arbitrary sizes, including a tail with no lower bound
   on the strengths. A [sparse gap](../docs/maxwell-sparse-gap.typ)
   can contain intermediate charges. Their number and the logarithm
   of their maximum depth enter the bound. See
   [the assumptions](POLYMAX_CHALLENGE.md#two-groups-of-strengths).
   At L = O(log N) the [signed core estimate](../docs/maxwell-signed-core.typ)
   bounds the count by exp(N^0.94) if at most N^δ normalized
   strengths exceed exp(−N^0.90) in magnitude, for some fixed δ > 0.
   It includes singular roots and allows arbitrary intermediate
   strengths in that core. The [normal equation argument](../docs/maxwell-normal-suppression.typ)
   works for any fixed cutoff exponent 0 < β ≤ 1 with count
   exp(N^ρ) for max(5/6, 1−β/2) < ρ < 1. The permitted size N^δ
   depends on these exponents and the margin. The
   [radial continuation proof](../docs/maxwell-radial-suppression.typ)
   makes the error from the omitted charges smaller on large
   components at high Green levels. See the [suppression estimate](POLYMAX_CHALLENGE.md#complex-packets-and-exit-laws).
   With the same four-column margin the [low jet count](../docs/maxwell-jet-tiers.typ)
   allows every strength distribution. For L = O(log N) it bounds
   the roots with ‖DF‖ ≥ exp(−N^(2/3) log N) by exp(O(N^(5/6) log N)),
   after normalizing sites to the unit ball and maximum strength
   magnitude to one. The [higher derivative version](POLYMAX_CHALLENGE.md#arbitrary-strengths-and-a-jet-threshold)
   extends this to some roots with smaller first derivatives.
   [One calibrated interval](../docs/maxwell-ordered-reentry.typ)
   suffices for polynomial dependence in the exponent on the jet order.
   [Clusters of simple roots](../docs/maxwell-flat-clusters.typ) can
   still have arbitrarily small derivatives through order ⌊N/32⌋.
   The [integer transfer](#integer-inputs) does not yet reach these
   families at the required scales. For positive charges with
   L = O(log N), the [local count](../docs/maxwell-positive-dispersion.typ)
   gives exp(o(N)) for arbitrary ratios if every ball of radius N^(−ε)
   has o(N) sites for each fixed ε > 0. The
   [concentrated cloud count](../docs/maxwell-weak-interior.typ)
   allows a linear number of very weak charges of either sign
   near an equilibrium. It needs a bound on the directions between
   weak sites and few groups of polynomially strong positive charges.
4. **Control motion near two weak sites.** At prescribed strengths
   the [spatial count](../docs/maxwell-spatial-collars.typ) permits
   very small positive defects from collinearity or concyclicity.
   For [one sampled charge](../docs/maxwell-spatial-strengths.typ)
   the subexponential estimate permits arbitrary fixed strengths
   at its site margins. Reaching a prescribed sample and removing
   the site margins are separate problems. The
   [angular sign test](../docs/maxwell-weak-collars.typ) works on
   a complex surface. A corresponding estimate for the full system
   would need to handle motion on the three-dimensional cover.
   On the [polar curve](../docs/maxwell-hyperbolic-visits.typ),
   an exponential population with inverse polynomial margins would
   force a large weighted count of Green critical points from almost
   every physical start. The [projection estimate](../docs/maxwell-green-tangent.typ)
   transfers this requirement to critical points of a random
   complex projection of the field. Controlling either count
   would suffice for subexponential growth at those margins.

The sections below link to Lean statements, specify the missing steps,
and distinguish the accompanying paper arguments.

## Distances and separation

The [overview](../docs/polynomial-maxwell.typ) connects distance counts,
relative perturbations and the two-radius rank theorem. Count isolated
equilibria that each see at most K distinct distances to the N sites.
The paper argument gives O(K⁴) for 2K < N and O(K³) for 3K ≤ N.
For N ≥ 5 at most 30 such equilibria see one or two distances. With positive
strengths these centers together produce at most O(N) nearby roots
under a sufficiently small generic displacement of one site.

The [splitting argument](../docs/maxwell-splitting.typ) also applies to
mixed signs. Moving one prescribed site in one of two opposite directions
can preserve at least the isolated count while making every zero regular.
For N ≥ 3 the same site motion can remove all distance ties
at zeros. The worst-case count at fixed strengths is unchanged by these
restrictions. Lean checks the one-site count comparison, generic regularity
and distance-tie removal. The local upper estimate is on paper.

In the small-field estimates put wᵢ = qᵢ/‖x−pᵢ‖³ and S = ∑ |wᵢ|.
Let r be the nearest-site distance.
The [separation argument](../docs/maxwell-conditioning.typ) bounds the
number of components of ‖F‖ < τ r S containing an equilibrium by
O(N(1+log(1/τ))³) for 0 < τ ≤ 1. This includes singular equilibria.
The same order bounds the count of individual roots with least singular
value of the field derivative at least τ S. A four-site control shows
that one component can contain several regular roots.

Lean checks the following steps.

- [Power reduction](Max/Hypotheses/PolyMax/Degree.lean)
  bounds the number of solutions of xᵢᴰ = fᵢ(x) with deg fᵢ < D over any
  field. [Interior maxima](Max/Hypotheses/PolyMax/Peaks.lean)
  supply this system after a common perturbation.
- [Box components](Max/Hypotheses/PolyMax/Components.lean)
  bounds the number of positive components of a degree-D polynomial on
  an open k-dimensional box by (D+2k)ᵏ for k ≥ 1.
- [Field charts](Max/Hypotheses/PolyMax/Field.lean)
  give `component_count` and `equilibrium_count`. With K charts of degree d
  satisfying `FieldChart.Controls`, at most K(2d+6)³ distinct components
  can have covered witnesses with ‖F‖ ≤ τ r S / 16 and r S > 0.
  The charts may depend on the finite list of witnesses.
- [Conditioned](Max/Hypotheses/PolyMax/Conditioned.lean) counts at most
  31 N (2464 L + 64084)³ equilibria where S ‖v‖ ≤ 2ᴸ ‖DF v‖ for all v.
  [Occupied components](Max/Hypotheses/PolyMax/Conditioned/Components.lean)
  number at most C N (L+1)³ when τ ≥ 2^(−L). Both bounds require at
  least one active site.

## Distance classes can vary from root to root

For arbitrary real charges, [Bisectors](Max/Hypotheses/PolyMax/Bisectors.lean)
proves `distance_count`. The isolated equilibria that see at most K
different distances to the sites number at most (K+1)⁶ 8^(K+3).
In particular this is polynomial in N for K = O(log N).
The partition need not be prescribed or shared by the equilibria.

If more than K distance functions remain distinct on a set of roots,
choose K+1 of them. Each root lies on at least one of the pairwise
bisectors. Each cut lowers the affine dimension, so three levels suffice.
At a leaf, `labeled_equilibrium_bound` shares an inverse distance within
each class while retaining a radial equation at every site.

For distinct sites with 2K < N, [RadialCount](Max/Hypotheses/PolyMax/RadialCount.lean)
proves the uniform bound (2K+1)³ 2(K+1)(12(K+1)²+1) on those roots.
The bound is independent of N.
Select any 2K+1 sites. Some three have the same distance to the root.
[Triple](Max/Hypotheses/PolyMax/Triple.lean) puts
their common bisector on a line when nonempty. The triple can differ
at every root. The related `triple_count` allows auxiliary reference
points independent of the field.

On each line, [Profiles](Max/Hypotheses/PolyMax/Profiles.lean)
uses the fact that two distinct distance functions agree at most once.
If there are more than K functions, fix any K+1. At each counted point
a pair from this list agrees. Otherwise `Slice.line_profile_bound` groups
the projected field numerators by their common distance function before
applying the oscillation bound.

## Order of a Coulomb zero

[JetOrder](Max/Hypotheses/PolyMax/JetOrder.lean) proves
`exists_leading_coulomb_jet`. At any equilibrium of N distinct sites
with at least one nonzero strength, the first nonzero field derivative
has order 1 ≤ k < N. The first nonconstant potential derivative has
order k+1. Neither positivity nor isolation is needed.

[JetDirection](Max/Hypotheses/PolyMax/JetDirection.lean) contracts real
Fréchet derivatives along a complex null direction. The two
[contraction formulas](Max/Hypotheses/PolyMax/JetMoments.lean) turn
these jets into power moments of the inverted sites. One direction
separates all the sites and the origin, so Vandermonde inversion applies.

[Principal](Max/Hypotheses/PolyMax/Splitting/Principal.lean) records
the leading homogeneous field, its approximation error, and convergence
of the rescaled derivative along rays. The [analytic extraction](Max/Hypotheses/PolyMax/Splitting/Leading.lean)
preserves symmetry and zero trace. [Coulomb](Max/Hypotheses/PolyMax/Splitting/Coulomb.lean)
applies this at every equilibrium and bounds the degree by N−1.

[Squarefree](Max/Hypotheses/PolyMax/Squarefree.lean) selects one
pair of directions for any nonempty finite collection of equilibria.
At each point the two planar derivatives of the leading potential have
no common nonzero **complex** zero on that plane. A conical neighborhood
of the real plane excludes all other nearby equilibria. Its aperture and
radius may depend on the point. The argument starts with an algebraic
[positivity identity](Max/Hypotheses/PolyMax/Squarefree/Real.lean)
showing that any nonzero real harmonic polynomial in finitely many
variables is squarefree. [Complexification](Max/Hypotheses/PolyMax/Squarefree/Complex.lean)
preserves squarefreeness.

[Angular descent](../docs/maxwell-angular-descent.typ) gives a paper
bound on the number of nearby isolated roots after perturbation,
including splitting along critical lines and circles at a vanishing
Hessian. The polynomial estimate uses the incidence, direction and
edge tests on pages one to three. The proof counts zeros of one
holomorphic product on a fixed disk before resolving smaller scales.
It also gives an open family of perturbed signed boxes with a global
polynomial count, and examples where several nonconic branches
share the tangent to a critical line.

[Flat contacts](../docs/maxwell-resonant-cuts.typ) treats a critical
circle with invertible transverse Hessian. For a fixed inversion of
a dominant alternating square and separated weak balanced quartets
the paper gives uniform perturbation radii and global counts. The
proof continues the reduced potential, then compares the values
obtained by changing up to four group signs at complex poles.
For a fixed rank-two circle, [seven groups](../docs/maxwell-anchor-tubes.typ)
with nonzero forms spanning the traceless plane suffice for a tube
estimate with arbitrarily close weak sites away from the circle.
The weighted tail mass and the changes to the fixed data must be
sufficiently small in terms of the final number of sites.

[Mirror Wronskians](../docs/maxwell-mirror-wronskians.typ) tests jets
at complex contacts of pairs of squared distances. Under the stated
margins it gives a paper bound for splitting near a rank-two mirror
locus. The proof sums over a contact disk before removing the
singular logarithm. Pages 28 to 34 treat a one-parameter random
motion and two ways to omit contacts from the test.

[Extremal](Max/Hypotheses/PolyMax/Extremal.lean) proves that at most
one equilibrium attains field order N−1. [Rigidity](Max/Hypotheses/PolyMax/Extremal/Rigidity.lean)
forces every site and the equilibrium onto a line. The
[distance identity](Max/Hypotheses/PolyMax/Extremal/Distances.lean)
fixes all the distance ratios and gives
[uniqueness](Max/Hypotheses/PolyMax/Extremal/Unique.lean).
The [order note](../docs/maxwell-order.typ) gives the converse
construction for collinear sites and a paper proof of a linear local splitting law.

[Cauchy](Max/Hypotheses/PolyMax/Cauchy.lean) gives the sharp bound N−1
for distinct collinear sites of nonzero signed strength. It counts the
sum of the full spatial field orders on the axis plus the order at
infinity. Every isolated equilibrium lies on the axis. Conversely, one
can prescribe all axial orders and the order at infinity with that sum.
For any choice of one point per bounded gap, [positive strengths](Max/Hypotheses/PolyMax/Cauchy/Positive.lean)
realize exactly those points as the entire equilibrium locus, all regular.
The [scalar bound](Max/Hypotheses/PolyMax/Cauchy/Bound.lean) and
[interpolation](Max/Hypotheses/PolyMax/Cauchy/Sharp.lean) cover every
positive even exponent. See [the proof and real-exponent extension](../docs/maxwell-cauchy.typ).

The earlier [Axial](Max/Hypotheses/PolyMax/Axial.lean) argument bounds the sum of the
spatial field orders of all axial equilibria of N collinear signed
charges by N(N+1)/2 − 1, saving another unit for even N. The
[projective induction](Max/Hypotheses/PolyMax/Axial/Bound.lean)
counts the point at infinity and uses [Rolle with multiplicity](Max/Hypotheses/PolyMax/Axial/Rolle.lean).
[Axial and spatial orders agree](Max/Hypotheses/PolyMax/Axial/Jets.lean).
An [off-axis root](Max/Hypotheses/PolyMax/Axial/Orbit.lean) lies on a circle of
equilibria. Thus `collinear_isolated_encard` bounds the entire isolated locus.
For increasing parameters and nonzero charges with σ sign changes these
circles number [at most ⌊σ/2⌋](Max/Hypotheses/PolyMax/Axial/Level.lean).
At an equilibrium off the line, the squared distances to the sites
divided by ‖u‖², for the direction u of the line, are the node values
of a monic quadratic that is positive on ℝ and lies in the zero level
of the first moment system. Two equilibria off the line have the same
quadratic exactly when they are at the same distance from every point
of the line. With one nonzero charge and every other charge positive
there is at most one circle.

[Planar](Max/Hypotheses/PolyMax/Planar.lean) exploits the plane or sphere
constraint on the inverted sites. The N sites must be distinct and each
strength nonzero. Write M = N at zero potential and N+1
otherwise. The field order k obeys 2k+2 ≤ M outside the line and circle
exceptions. Off the site plane one always has the half bound, and
3k+2 ≤ M unless the potential vanishes and the sites are concyclic.
[Sharp](Max/Hypotheses/PolyMax/Planar/Sharp.lean) gives integer
examples for both potential cases and the necessary circle exception.

[Spatial](Max/Hypotheses/PolyMax/Spatial.lean) strengthens the last
estimate to max(3k+2, 4k) ≤ M under the same noncoplanarity condition
and circle exception. Its [support theorem](Max/Hypotheses/PolyMax/Spatial/Support.lean)
applies to arbitrary complex polynomial relations on a real sphere.
The [spherical version](Max/Hypotheses/PolyMax/Spatial/Spherical.lean)
gives the same bound with M = N off the sphere at zero potential for
noncoplanar sites. On the sphere one has k < ⌊N/2⌋ for these sites.

[Interior](Max/Hypotheses/PolyMax/Spatial/Interior.lean) counts only
the sites of the same sign as the nonzero potential at a point strictly
inside their sphere. If there are m such indices, then
(⌊k/2⌋+1)² ≤ m. In particular, every equilibrium of N positive
cospherical charges has field order < 2⌊√N⌋. This bound allows repeated
sites. The proof uses [harmonic extension](Max/Hypotheses/PolyMax/Spatial/Extension.lean)
and [strict positivity](Max/Hypotheses/PolyMax/Spatial/Minimum.lean)
applied to polynomial squares. See [the order note](../docs/maxwell-order.typ).

[Exterior](Max/Hypotheses/PolyMax/Spatial/Exterior.lean) treats points
strictly outside the sphere at nonzero potential. If the field vanishes
through order d−1, put s = ⌊d/2⌋ and h = ⌈d/2⌉. At least
s² + (h−s)(2⌊s/2⌋+1) strengths are nonzero. At least ⌈h²/2⌉ are
opposite in sign to the potential. Both bounds allow repeated sites.
The [exterior proof](../docs/maxwell-spherical.typ) continues a
polynomial identity for the Poisson integral and separates azimuthal
frequencies to recover a definite form outside the sphere.

[Circles](Max/Hypotheses/PolyMax/Circles.lean) fixes m+1 distinct
parameters for pairs of opposite charges on the unit circle.
Alternating nonzero strengths prescribe scalar zeros with positive
multiplicities summing to m. On the perpendicular testing plane these
are circles, a line at parameter zero or collapsed endpoint points.
The spatial order equals the prescribed multiplicity and doubles at
a collapsed endpoint. The locus statement is confined to that plane.
Even for simple zeros m distinct levels require at least m+1 pairs.

## Moving one site

[Motion](Max/Hypotheses/PolyMax/Splitting/Motion.lean) shows that an
equilibrium determines the displacement of the chosen nonzero charge
uniquely. The first-order approximation to that displacement
has error small relative to the field itself, even when the spatial
derivative vanishes. [Generic](Max/Hypotheses/PolyMax/Splitting/Generic.lean)
uses Sard's lemma in equal dimensions. For almost every displacement
all equilibria are regular. This result alone does not ensure that any
specified number of roots survives.

[Directions](Max/Hypotheses/PolyMax/Splitting/Directions.lean) proves that
almost every target line admits a transverse disk on which the projected
leading field starts with a complex power. If the leading field has
no zero on the sphere, [a phase maximum](Max/Hypotheses/PolyMax/Splitting/Phase.lean)
gives a hit and [regular values](Max/Hypotheses/PolyMax/Splitting/RegularSection.lean)
give a linear term. Otherwise one [singular direction](Max/Hypotheses/PolyMax/Splitting/Singular.lean)
suffices. The next leading field there reduces to a conjugate power
on the perpendicular plane.

[Angular](Max/Hypotheses/PolyMax/Splitting/Angular.lean) transfers the
intersection to every sufficiently small nonzero spatial scale of
either sign. The [disk argument](Max/Hypotheses/PolyMax/Splitting/Winding.lean)
uses a continuous logarithm to exclude loss of a zero through the boundary.

[Crossing](Max/Hypotheses/PolyMax/Splitting/Crossing.lean) takes two
opposite cones. Isolation excludes zero displacement off the vertex.
The [lift](Max/Hypotheses/PolyMax/Splitting/Access.lean) adds a signed
displacement coordinate and projects to its absolute value. Arbitrarily
small hits imply all sufficiently small magnitudes occur, since
[alternating hits and gaps](Max/Hypotheses/PolyMax/Splitting/AccessIntervals.lean)
would give too many disjoint isolating regions. This step needs no
cell decomposition.

[Selection](Max/Hypotheses/PolyMax/Splitting/Selection.lean) chooses
one direction for the finite isolated locus and a single sign for the
whole configuration. [OneSite](Max/Hypotheses/PolyMax/OneSite.lean)
proves `oneSiteRegularization` as stated in the lightweight
[Regular](Max/Hypotheses/PolyMax/Regular.lean) module.
`OneSite.regularize_in` also makes every new root regular. The selected
points can be kept in any prescribed neighborhood of the original
isolated locus. An individual neighborhood may lose both points.

## Generic configurations

[OneSite.regularize_with](Max/Hypotheses/PolyMax/OneSite.lean) can also
impose any full-measure condition on the displacement. The
[transfer lemma](Max/Hypotheses/PolyMax/Genericity/Transfer.lean) lets all
new roots avoid a prescribed null set in physical space.

[Genericity](Max/Hypotheses/PolyMax/Genericity.lean) proves
`isolated_iff_independent` for any bound B and any countable set S of real
constants. For N ≥ 3 one can require every root to have
[independent distances](Max/Hypotheses/PolyMax/Genericity/Basic.lean).
Two different monomials in those distances never have ratio in S.
In particular S = {1} excludes ties. The two-site case permits forced
ratios. [AtRoot](Max/Hypotheses/PolyMax/Genericity/AtRoot.lean) eliminates
the moving distance. The [pole limits](Max/Hypotheses/PolyMax/Genericity/Product.lean)
rule out [monomial identities](Max/Hypotheses/PolyMax/Genericity/Monomial.lean),
and [analyticity](Max/Hypotheses/PolyMax/Genericity/Analytic.lean) gives a
null exceptional set. The same arbitrarily small motion of one site
retains the count with all strengths fixed.

[WeightGeneric](Max/Hypotheses/PolyMax/WeightGeneric.lean) fixes every
site. If they affinely span space, almost every strength vector gives
only regular equilibria. A [single chart](Max/Hypotheses/PolyMax/WeightGeneric/Chart.lean)
using the total mass and first moment works even when the total
inverse-cube weight vanishes. With distinct sites and positive strengths
one may also take nearby positive rational strengths and retain any
finite family of regular roots by persistence. For an already regular
positive configuration the exact count survives rational approximation
even without affine spanning.

[Signed weights](Max/Hypotheses/PolyMax/WeightGeneric/Signed.lean)
extend exact count stability to regular signed configurations with
distinct sites, nonzero charges and nonzero total charge. For fixed
distinct sites spanning three-space, arbitrarily close to any weight
vector there are rational nonzero weights with nonzero total charge
and finitely many equilibria, all regular.

For fixed strengths, [NeutralStability](Max/Hypotheses/PolyMax/NeutralStability.lean)
gives local count stability when total charge is zero, the dipole is
nonzero and every root is regular. [SphereGeneric](Max/Hypotheses/PolyMax/SphereGeneric.lean)
moves any chosen set of at least four unit sites, with all strengths
and other sites fixed. Arbitrarily small motion gives rational active
sites on the sphere, nonzero dipole and a finite, globally regular
locus. This statement alone does not transfer an isolated count.

## Signs and global counts

[SignedBranch](Max/Hypotheses/PolyMax/SignedBranch.lean) tracks the
sign of the spatial Jacobian along each regular branch. In particular
[signed_regular_branch](Max/Hypotheses/PolyMax/Persistence.lean)
allows all sites and strengths to vary.

[Index.balance](Max/Hypotheses/PolyMax/Index/Degree.lean) proves that
a C² map on three-space agreeing with the identity off a compact set
has one more positive than negative Jacobian determinant on its zero
fiber, given a finite enumeration of regular zeros. The proof compares
a [product test](Max/Hypotheses/PolyMax/Index/Integral.lean) using
[integration by parts](Max/Hypotheses/PolyMax/Index/Integral/Null.lean)
with the sum over [local inverses](Max/Hypotheses/PolyMax/Index/Degree/Local.lean).

[Physical](Max/Hypotheses/PolyMax/Index/Physical.lean) constructs such
a compact perturbation for distinct positive sources. Multiplication by
the product of all cubed distances adds a regular zero of positive
orientation at each pole and preserves the orientation of every
regular equilibrium. A smooth cutoff to the identity adds no zeros.

[Signed](Max/Hypotheses/PolyMax/Index/Signed.lean) proves that for a
globally regular configuration with nonzero mass or nonzero dipole, the
sum of field determinant signs equals the sign of the total charge
minus the sum of the site signs. [Three sites](Max/Hypotheses/PolyMax/Index/NeutralExample.lean)
show why a neutral configuration needs a dipole hypothesis.

[Index](Max/Hypotheses/PolyMax/Index.lean) counts all equilibria
for globally regular positive charges. The total is `N - 1 + 2P` where
P counts positive field determinants. For a globally regular neutral
configuration with equally many charges of each sign and nonzero dipole,
the two classes have equal size by `balanced_count`. A one-site perturbation
also permits nonzero dipole without losing the isolated count. [Reduction](Max/Hypotheses/PolyMax/Index/Reduction.lean)
transfers a bound B(N) on the smaller orientation class to an isolated
bound 2B(N) + N - 1. The reverse bound is ⌊B(N)/2⌋. This preserves
each positive polynomial exponent. See the [index note](../docs/maxwell-index.typ).

## Signed volume

Write F for the field and A for its derivative. Off sites and zeros,
[the level map](Max/Hypotheses/PolyMax/Energy/Basic.lean) is
L = −AF/‖F‖² = −∇ log ‖F‖. Let M denote the full equilibrium count.
Assume regularity at every equilibrium, with nonzero total charge or
nonzero dipole. The [balance law](Max/Hypotheses/PolyMax/Energy/Balance.lean)
gives

```text
M = N + ∑_{L(x)=a} sign det DL(x)
```

for every nonzero regular value a. Such a can be chosen arbitrarily
close to any prescribed vector. The proof [clears the poles](Max/Hypotheses/PolyMax/Energy/Cleared.lean)
of AF + ‖F‖²a. Each site has index −1 and each physical zero has
index +1. The other zeros reverse the signs of the level derivatives.
[Exterior dominance](Max/Hypotheses/PolyMax/Energy/Exterior.lean) gives
zero index at infinity. [Properness](Max/Hypotheses/PolyMax/Energy/Proper.lean)
holds over compact sets avoiding the zero level.

For any integrable real test w, [Energy.area](Max/Hypotheses/PolyMax/Energy/Area/General.lean)
integrates w(L) det DL to (M−N)∫w. With arctangents taken in the three
coordinates separately the [signed Jacobian integral](Max/Hypotheses/PolyMax/Energy/Area/Cauchy.lean)
is π³(M−N). The [absolute integral](Max/Hypotheses/PolyMax/Energy/Area.lean)
counts all branches with positive weight. The [polynomial lift](Max/Hypotheses/PolyMax/Energy/Area/Lift.lean)
gives an exponential bound 22^(3+N) for regular fibers, used only
to justify absolute integrability. The [compact-test proof](Max/Hypotheses/PolyMax/Energy/Area/Compact.lean)
avoids this bound for continuous tests with compact support missing zero.

## Positive flux

In this section only, set S = ‖F‖ and V = ∑ qᵢ/‖x−pᵢ‖. On the regular domain the
[curvature identity](Max/Hypotheses/PolyMax/Energy/Curvature.lean)
gives div L = 2K for the Gaussian curvature K of the equipotential.
The defect E = ‖L‖²−4K is nonnegative. For positive strengths,
[the density](Max/Hypotheses/PolyMax/Energy/Flux.lean) is the classical
Laplacian of ρ = S/V, extended by zero at poles and field zeros.

```text
Δρ = ρ (E + ‖L − 2F/V‖²) / 2
∫ Δρ = 4π(N−1)
```

The second line integrates the extended density over space. The
[distributional identity off the sites](Max/Hypotheses/PolyMax/Energy/Exact.lean)
rules out additional mass on arbitrary equilibrium sets. At the sites
the singular terms have the opposite sign. The [exhaustion proof](Max/Hypotheses/PolyMax/Energy/Flux/Exhaust.lean)
uses a normalized radial cutoff and the [endpoint limits](Max/Hypotheses/PolyMax/Energy/Flux/Limits.lean).
No separation scale or lower bound on charge ratios enters.

## Ordered moments and the parabola

[Projective](Max/Hypotheses/PolyMax/Projective.lean) treats a positive
monic polynomial Q of degree 2a at increasing real nodes tⱼ with signed
nonzero coefficients cⱼ. For α ≥ 1 the simultaneous equations

    Σⱼ cⱼ tⱼᵏ / Q(tⱼ)^α = 0    (0 ≤ k < 2a)

have at most binom(w,a) solutions, where w is half the number of adjacent
sign changes rounded down. The [sharp result](Max/Hypotheses/PolyMax/Projective/Sharp.lean)
allows the magnitudes to vary at fixed nodes and signs. The
[phase theorem](Max/Hypotheses/PolyMax/Projective/Phase.lean)
can replace missing final rows by prescribed values at distinct
real nonnodes. With one row missing the
[boundary count](Max/Hypotheses/PolyMax/Projective/Boundary.lean)
allows a nonnegative Q, positive at the nodes, and counts at most
n(n−1)^a pairs with a marked real root. See the
[moment argument](../docs/maxwell-projective-moments.typ) for the weights.

[Parabola](Max/Hypotheses/PolyMax/Parabola.lean) identifies off-plane
equilibria at sites (t,t²,0) with two reflected points per physical
quartic. At α = 3/2 the field equations impose M₀ = M₁ = M₂ = 0.
There is no separate condition on M₃. A common upper root
with the Cauchy numerator [forces degeneracy](Max/Hypotheses/PolyMax/Parabola/Hessian.lean).
The [real arc count](../docs/maxwell-projective-resonance.typ) on paper
uses the fourth moment as a parameter. The cubic coefficient of Q must
vanish at physical points and can [turn or remain constant](../docs/maxwell-projective-turns.typ).
The [crossing estimate](../docs/maxwell-quartic-crossings.typ) bounds
the total multiplicity by n^O(1+K) under the node and strength margins
and the contact tests (2) to (6) there. The parameter K measures the
variation of the correcting exponents on prefixes of the node order.
It can stay bounded even when every label belongs to a resonant
quartet. The estimate is on paper. Counting those crossings without
quantitative contact hypotheses is open.

[Level](Max/Hypotheses/PolyMax/Projective/Level.lean) formalizes the
local structure. Omit the last row of a polynomial of degree 2a+2 and
prescribe its value s. With σ adjacent sign changes each
[level](Max/Hypotheses/PolyMax/Projective/Level/Transfer.lean) has at most
binom(⌊(σ+1)/2⌋,a+1) polynomials, and binom(⌊σ/2⌋,a+1) when s and the
last coefficient do not have the same sign. Inversion about a pole left
of the nodes moves s to a new node. The
[frozen Cauchy sum](Max/Hypotheses/PolyMax/Projective/Level/Resonance.lean)
with weights cⱼ Q(tⱼ)^(1−α) equals s at every complex root. Along a
tangent direction the derivative
of each real phase at v off the nodes is Q(v)^(α−1) times
[that of s](Max/Hypotheses/PolyMax/Projective/Level/Transport.lean).
The shared-root test uses the Cauchy sum with weights cⱼ Q(tⱼ)^(−α)
instead. When that sum vanishes at no complex root of Q
the rows are [independent to first order](Max/Hypotheses/PolyMax/Projective/Level/Regular.lean)
and s is a [local parameter](Max/Hypotheses/PolyMax/Projective/Level/Local.lean)
on a C¹ arc. The [energy](Max/Hypotheses/PolyMax/Projective/Level/Energy.lean)
Σⱼ cⱼ Q(tⱼ)^(1−α) has gradient 1−α times the rows in the coefficients.
On a level this is (1−α)s in the top coefficient and zero in the others.

For the parabola each value of M₃ has at most 2 binom(⌊(σ+1)/2⌋,2)
[equilibria off the plane](Max/Hypotheses/PolyMax/Parabola/Level.lean).
There are none when σ ≤ 2, and M₃ has the sign of the last charge
when σ = 3. The potential there equals M₄. The Hessian hypothesis is
[equivalent](Max/Hypotheses/PolyMax/Parabola/Turn.lean) to a nonzero
determinant of the 3×3 Hankel matrix of the sums Σⱼ cⱼ tⱼᵏ/rⱼ⁵ in the
distances rⱼ. At such a point
the quartic lies on an [arc](Max/Hypotheses/PolyMax/Parabola/Arc.lean)
parametrized by M₃, and the cubic coefficient crosses zero at nonzero
speed. This is a local statement. It does not bound the number of
crossings. The hypothesis can fail off the plane:
[five nonzero charges](Max/Hypotheses/PolyMax/Parabola/Singular.lean)
at the parameters −2, −1, 1/5, 1, 3, with signs −, +, +, −, +, have an
equilibrium at (0,0,1) where the Hankel determinant vanishes.

The arcs give a count up to one unknown. Call a quartic with the three
rows and without shared root a turn when it has a tangent direction of
unit speed in M₃ whose cubic coefficient vanishes. By Rolle's theorem
two equilibria joined by an arc have a turn strictly between them. An
arc followed towards larger M₃ can stop only at one of finitely many
values: zero, the value at a quartic with a real root, or the value at
a quartic with a shared root. So n+1 nonzero charges at increasing
parameters have at most
[2(n+1)⁵ nondegenerate equilibria off the plane plus twice the number of turns](Max/Hypotheses/PolyMax/Parabola/Rolle.lean).
With at most four sign changes no quartic with the three rows has a
shared root, and all equilibria off the plane number at most
2(3 + (n+1)n²) plus twice the number of turns. The
[general statement](Max/Hypotheses/PolyMax/Projective/Level/Rolle.lean)
holds for degree 2a+2 and every exponent at least one. The turns are
not counted, and the bounds say nothing when there are infinitely many.

The speed of the cubic coefficient is explicit. Along a curve of quartics with the three rows, parametrized by M₃, at the quartic of a point off the plane it
is −2/3 times the ratio of the
[Hankel determinants](Max/Hypotheses/PolyMax/Parabola/Speed.lean) of
sizes three and four of the sums Σⱼ cⱼ tⱼᵏ/rⱼ⁵. At an equilibrium off
the plane without shared root the quartic is a turn exactly when the
determinant of size three vanishes. When its four complex roots are
also distinct the determinant of size four is positive, and the one of
size three is its product with the sum of 1/(Q′(u)S(u)) over the roots
u, where S is the Cauchy transform of the weights cⱼ/rⱼ³. The
[general forms](Max/Hypotheses/PolyMax/Projective/Level/Hankel.lean)
hold in degree 2a+2. Along a curve of levels the next row M has
derivative [−(A + αsA′)](Max/Hypotheses/PolyMax/Projective/Level/Flow.lean)
in s, where A is the coefficient of degree 2a+1. At a polynomial with the first 2a+1 rows and at most 2a+1
sign changes the real zeros of S off the nodes are simple and lie
[one in each gap](Max/Hypotheses/PolyMax/Projective/Level/Gap.lean)
between consecutive charges of the same sign, and with at most 2a+2
each moves monotonically in s. With exactly 2a+1 sign changes
[M = s(Σⱼ tⱼ − Σₖ ηₖ)](Max/Hypotheses/PolyMax/Projective/Level/Roots.lean)
for these zeros ηₖ. If there is such a gap and the charges at these
gaps have one sign ε, then ε(E + αs²A′) > 0 along a tangent direction
of unit speed, where E = Σⱼ cⱼ Q(tⱼ)^(1−α) is the energy. So the
energy has the sign ε at every turn. This restricts where turns occur
and does not count them. With 2a+3 nodes the coefficient A takes each
value [at most 2a+2 times](Max/Hypotheses/PolyMax/Projective/Level/Value.lean).

One sign of the energy is counted with no term for the turns. Take
exactly 2a+1 sign changes, a gap between consecutive charges of the
same sign, the sign ε at all these gaps, and α ≥ 1. Along a curve of
levels the energy has derivative (1 − α)sA′ in s. So along a branch
over an interval c₀ε|s|^(1/α−1)E is
[monotone in s](Max/Hypotheses/PolyMax/Projective/Level/Sign.lean),
strictly for α > 1, where c₀ is the first charge. The parameters of
the branch with εE ≤ 0 therefore form an interval, and on it εA is
strictly increasing. Two polynomials joined by a branch, with the same
A and both with εE ≤ 0, coincide. So the polynomials with the first
2a+1 rows, a prescribed A and εE ≤ 0 number at most 1 + (n+1)n^(a+1)
for n+1 nodes. On the parabola the energy is the potential V at the
equilibrium. So n+1 nonzero charges at increasing parameters with
exactly three sign changes, at least one pair of consecutive charges
of the same sign and the sign ε at every such pair have at most
[2(1 + (n+1)n²) equilibria off the plane with εV ≤ 0](Max/Hypotheses/PolyMax/Parabola/Sign.lean).
No regularity is assumed. With five or more charges the hypothesis
holds when all charges but two have the sign of ε, the two others are
not consecutive and exactly one of them is first or last. With four
such charges the signs alternate, there is no pair of consecutive
charges of the same sign, and the count does not apply. The equilibria
with εV > 0 are not counted. Every turn has εE > 0, so an equilibrium
whose quartic is a turn has εV > 0.

In the same setting the place of A decides the sign of the energy in two
ranges. At a polynomial with the first 2a+1 rows the energy is
s(A + Σⱼ tⱼ − Σₖ ηₖ), with one point ηₖ strictly between the two nodes of
each pair of consecutive charges of the same sign. Let there be such a
pair, the sign ε at every such pair, and α ≥ 1. Let the first charge
have the sign ε and A + Σⱼ tⱼ be at least the sum of the upper nodes of
these pairs, or let the first charge have the sign −ε and A + Σⱼ tⱼ be
at most the sum of the lower nodes. Then εE < 0 at every polynomial with
the first 2a+1 rows and this A, and
[all of them are counted](Max/Hypotheses/PolyMax/Projective/Level/Position.lean):
at most 1 + (n+1)n^(a+1). On the parabola A = 0. So n+1 nonzero charges
at increasing parameters with exactly three sign changes, at least one
pair of consecutive charges of the same sign and the sign ε at every
such pair have at most
[2(1 + (n+1)n²) equilibria off the plane](Max/Hypotheses/PolyMax/Parabola/Arm.lean)
in two cases: the first charge has the sign ε and Σⱼ tⱼ is at least the
sum of the upper parameters of these pairs, or the first charge has the
sign −ε and Σⱼ tⱼ is at most the sum of the lower parameters. No
regularity is assumed. The first inequality holds when no parameter is
negative, the second when none is positive. This covers five or more
charges with all parameters nonnegative or all nonpositive, of the sign
−ε at the outermost charge and at one more that is neither next to it
nor the innermost, and of the sign ε at all others. When Σⱼ tⱼ lies
strictly between the two sums, the equilibria with εV > 0 remain
uncounted.

With four charges the count is exact enough to close. Two solutions of
the three rows have proportional values at the nodes, so they lie in one
pencil with the nodal quartic ∏ⱼ (X − tⱼ). Its cubic coefficient is
−Σⱼ tⱼ. [Four](Max/Hypotheses/PolyMax/Parabola/Four.lean) gives at most
two equilibria off the plane when Σⱼ tⱼ ≠ 0, for distinct parameters and
all nonzero strengths. When Σⱼ tⱼ = 0 the nodal quartic moves every
physical quartic inside the three rows and every equilibrium off the
plane is degenerate. Under the Hessian hypothesis the bound of two
therefore holds in both cases. The equilibria in the plane are not
counted here.

With five charges the weights cⱼ Q(tⱼ)^(−3/2) of the solutions lie in a
plane. Relative to one solution R they are ξ(1 + aⱼx) times its
weights, with distinct slopes aⱼ, so
Q(tⱼ) = ξ^(−2/3) (1 + aⱼx)^(−2/3) R(tⱼ). The cubic coefficient of a
quartic is a fixed nonzero combination of its five node values. On the
family it is a combination of five translated powers of x, which has at
most four zeros by the
[weighted Rolle count](Max/Hypotheses/PolyMax/Balance/PowerKernel/Rolle.lean).
[Five](Max/Hypotheses/PolyMax/Parabola/Five.lean) gives at most four
physical quartics and eight equilibria off the plane, for distinct
parameters and nonzero strengths, with no regularity assumption. The
statement for polynomial rows is
[Level.cut](Max/Hypotheses/PolyMax/Projective/Level/Cut.lean): k rows on
k+2 nodes and a nonzero linear condition on the node values leave at
most k+1 polynomials of degree below k+2. With six or more charges the
weights have at least two parameters up to common scale. For a solution
the node values must in addition satisfy the linear conditions that
make them those of a quartic, and that quartic must still be monic and
positive on ℝ. The one-variable count does not apply.

For n ≥ 5 charges Lean reduces the count to polynomials of degree at
most n − 4 without counting them. Weights that kill 1, t and t² at n
distinct nodes are the nodal weights νⱼ = ∏ₗ (tⱼ − tₗ)^(−1), over l ≠ j,
times the values of a polynomial p of degree at most n − 4. Off the
nodes p is the Cauchy transform Σⱼ wⱼ/(u − tⱼ) of the weights times the
nodal polynomial
([Level.Dual](Max/Hypotheses/PolyMax/Projective/Level/Dual.lean)). For
a physical quartic Q every cⱼ/(νⱼ p(tⱼ)) is positive, which fixes the
sign of p at each node, and Q(tⱼ) = (cⱼ/(νⱼ p(tⱼ)))^(2/3). The
coefficients of degree three to n − 1 read off from these node values
must be those of a monic quartic without cubic term.
[Parabola.Dual](Max/Hypotheses/PolyMax/Parabola/Dual.lean) bounds the
physical quartics by the number of such p, and the equilibria off the
plane by twice that number, for nonzero charges at distinct parameters.
The conditions on p are necessary only. They do not include positivity
of Q off the nodes or positive height. With five charges p has degree
at most one. With six it has degree at most two, with three equations
on its three coefficients, and their solutions are not counted. For
pairs the statement is exact at n ≥ 4 distinct parameters: a monic
quartic Q without cubic term, positive on ℝ and of positive height, is
physical exactly when cⱼ Q(tⱼ)^(−3/2) = νⱼ p(tⱼ) at every node for some
polynomial p of degree at most n − 4. These are n equations for the n
coefficients of p and Q.

The count itself does not use the parabola.
[PowerKernel.cut](Max/Hypotheses/PolyMax/Balance/PowerKernel/Cut.lean)
takes finitely many samples with positive node values on k+2 nodes, no
two of them proportional. Their weights cⱼ yⱼ^(−α), with every cⱼ
nonzero and α positive, must lie in one space with no nonzero vector
vanishing at two nodes, and their node values must satisfy one nonzero
linear condition. There are then at most k+1 samples. For coplanar
sites pⱼ the node values are the squared distances rⱼ² from a point off
the plane. Such a point is an
[equilibrium](Max/Hypotheses/PolyMax/Offplane/Field.lean) exactly when
its weights cⱼ/rⱼ³ are an affine dependency of the sites, and every
affine dependency k of the sites gives Σⱼ kⱼ rⱼ² = Σⱼ kⱼ |pⱼ|².
[Four](Max/Hypotheses/PolyMax/Offplane/Four.lean) nonzero charges at
coplanar sites that are not on one line or one circle have at most two
equilibria off the plane.
[Five](Max/Hypotheses/PolyMax/Offplane/Five.lean) at coplanar sites with
no three on one line and not all on one circle have at most eight.
Neither bound assumes regularity, and the equilibria in the plane are
not counted. The condition on triples cannot be weakened to the sites
not all being on one line.
[Sharp](Max/Hypotheses/PolyMax/Offplane/Sharp.lean) places charges 1
and −1/2 at distances 2 and 1/2 from a fifth site on each of two
perpendicular lines through it, and the charge 3/4 at that site. These
five sites are coplanar, not all on one line and not all on one circle,
and the charges have infinitely many equilibria off the plane, on the
unit sphere about the fifth site.

For any number of coplanar sites, two equilibria x and x′ off the plane
with distances rⱼ and r′ⱼ to the sites satisfy
[Σⱼ cⱼ (r′ⱼ² − rⱼ²)(rⱼ⁻³ − r′ⱼ⁻³) = 0](Max/Hypotheses/PolyMax/Offplane/Pair.lean).
Every term has the sign of cⱼ or vanishes. So for nonzero charges at
sites not on one line, an equilibrium on one side of the plane is
determined by its distances to the sites of negative charge, and
likewise by those to the sites of positive charge. With one negative
charge and every other charge positive, the distance to the site of the
negative charge is injective on the equilibria of each side. This gives
no count.

One negative charge among positive ones is counted. At coplanar sites
not on one line, for any number of positive charges, there are
[at most two equilibria off the plane](Max/Hypotheses/PolyMax/Offplane/Lone.lean),
at most one on each side, and each is nondegenerate. No regularity is
assumed. At an equilibrium x off the plane the weights are an affine
dependency of the sites, and the inverse square root lies above its
tangent lines. So among the points at the distance of x from the site
of the negative charge that are not sites, the potential is least at x.
The Hessian at x is negative on the displacement from that site. Two
equilibria at different distances would bound a shell in which the
potential dips below its values on both spheres, so it would have a
local minimum inside, and it has none. Hence all equilibria off the
plane are at one distance from that site, and the pair identity
separates those on each side. The same holds for one positive charge
among negative ones.

The plane is not needed for the class of equilibria whose weights
cⱼ/rⱼ³ have nonpositive sum. Off the plane of coplanar sites that sum
is zero. At arbitrary sites not on one line, with every charge but one
positive, [all equilibria of this class are at one distance from each site](Max/Hypotheses/PolyMax/Lone.lean).
So there is at most one if the sites are not coplanar and at most two
otherwise, for any number of sites and with no regularity assumed. If
the sites lie in a plane and one such equilibrium is in it, it is the
only one. Each is nondegenerate if the sum is negative or the point is
not coplanar with the sites. Two steps change. At any equilibrium x of
charges of any signs, the potential at a point y that is not a site is
that at x, plus
[Σⱼ cⱼ times a nonnegative height](Max/Hypotheses/PolyMax/Lone/Identity.lean),
minus half the sum of the weights at x times |y − x|². The height of
site j vanishes when y and x are at one distance from it. So when the
sum is nonpositive and only one charge is not positive, x still
minimizes the potential among the points of its sphere about that site
that are not sites. The value inside the
shell below both sphere minima is excluded by a
[minimum principle](Max/Hypotheses/PolyMax/Lone/Minimum.lean): over a
compact set without sites, no value of the potential is below all its
values on the frontier. It follows from the zero trace of the Hessian.
For two equilibria the first identity gives
Σⱼ cⱼ (r′ⱼ² − rⱼ²)(rⱼ⁻³ − r′ⱼ⁻³) = (W + W′)|x − x′|², with W and W′ the
sums of the weights. So for nonzero charges of any signs at sites that
are not coplanar, an equilibrium of this class is determined within the
class by its distances to the sites of negative charge. The equilibria
whose weights have positive sum are not counted. With all charges
positive they are all the equilibria. The statements hold with the
signs exchanged, for the class of nonnegative sum.

With every charge but one positive, take a sphere about the site of
that charge and a lower bound v for the potential at its points that
are not sites.
[At the points on or outside the sphere that are not sites, the potential is at least the smaller of v and zero](Max/Hypotheses/PolyMax/Lone/Exterior.lean).
With the sites not on one line, let V be the potential at an
equilibrium whose weights have nonpositive sum and r its distance from
that site. Then 0 < V and V r ≤ Σⱼ cⱼ. So no equilibrium has weights of
nonpositive sum when Σⱼ cⱼ ≤ 0. With every charge but one negative, an
equilibrium whose weights have nonnegative sum has V < 0 and
V r ≥ Σⱼ cⱼ, and there is none when Σⱼ cⱼ ≥ 0.
Let x be an equilibrium of charges cⱼ of any signs at sites pⱼ, with
distances rⱼ from x, weights wⱼ = cⱼ/rⱼ³, potential V at x and
W = Σⱼ wⱼ. Then
[Σⱼ wⱼ |pᵢ − pⱼ|² = V + W rᵢ² for every site i](Max/Hypotheses/PolyMax/Lone/Site.lean),
and Σᵢ Σⱼ wᵢ wⱼ |pᵢ − pⱼ|² = 2 V W. With every charge but the one at
pₖ positive and some site not at pₖ, V + W rₖ² > 0 at every
equilibrium.

The sites can also be put in a larger space. Embed space isometrically
and linearly in a real inner product space and take the weights, the
field and the potential of the embedded sites at the points of that
space.
[An equilibrium there that is not in the embedded space has weights of zero sum](Max/Hypotheses/PolyMax/Lone/Hidden.lean).
With every charge but one positive and some site not at the site of
that charge, let V be the potential at an equilibrium of the embedded
sites whose weights have nonpositive sum, and r its distance from that
site. Then 0 < V and V r ≤ Σⱼ cⱼ. So when Σⱼ cⱼ ≤ 0, every equilibrium
of the embedded sites has weights of positive sum and lies in the
embedded space. The step in space, under the same condition on the
charges, is that a positive lower bound v for the potential at the
points of a sphere of radius r about that site that are not sites has
v r ≤ Σⱼ cⱼ.

In a finite-dimensional larger space the minimum principle holds for
the potential of the embedded sites:
[over a compact set without sites, no value of it is below all its values on the frontier](Max/Hypotheses/PolyMax/Lone/Hidden/Minimum.lean).
The proof takes no derivative. It
[expands the change of the potential along a line through a point that is not a site](Max/Hypotheses/PolyMax/Lone/Hidden/Line.lean)
as t times a constant plus t² times a function continuous at t = 0,
reads the two conditions for a local minimum of the potential minus δ
times the squared norm from the expansion, and sums the second one over
orthonormal directions. So with every charge but one positive and the
sites not on one line,
[all equilibria of the embedded sites whose weights have nonpositive sum are at one distance from each site](Max/Hypotheses/PolyMax/Lone/Hidden/Count.lean).
If the sites are not coplanar, any two of them are at one distance from
every point of the embedded space. If one of them lies in the embedded
space, it is the only one, and every equilibrium of the embedded sites
lies in the embedded space. If the larger space has dimension four,
[at most two equilibria of the embedded sites have weights of nonpositive sum](Max/Hypotheses/PolyMax/Lone/Hidden/Mirror.lean),
still with every charge but one positive and the sites not coplanar.

Such an equilibrium exists when the total charge is positive. Let the
sites lie in a hyperplane of a finite-dimensional real inner product
space, one charge be negative, every other charge positive, the total
charge positive and no other site at the place of the negative charge.
Then
[some equilibrium has weights of nonpositive sum](Max/Hypotheses/PolyMax/Lone/Hidden/Summit.lean).
Among the points that are not sites, the potential has a least value on
every sphere about the negative site. As a function of the radius this
value is upper semicontinuous, positive at some radius, negative at
small radii and at most the total charge over the radius. So it is
greatest at some radius. Let z be a point of that sphere where the
least value is attained, at squared distance ρ² from the negative site.
For a point y that is not a site, at squared distance s² near ρ², the
sphere of squared radius 2ρ² − s² has a point w that is not a site
with potential at most that at z. Some point has, from every point of
the hyperplane, a squared distance equal to
[the mean of the squared distances](Max/Hypotheses/PolyMax/Lone/Hidden/Middle.lean)
of y and w. It lies on the sphere of z, and the inverse distance from a
site there is at most the mean of the inverse distances of y and w. So
the potential at y is at least that at z minus a multiple of
(s² − ρ²)². The expansion along lines then makes the field vanish at z
and the weights have nonpositive sum. For space embedded in dimension
four and sites that are not coplanar, with these charges, the
equilibria of the embedded sites whose weights have nonpositive sum
number one or two. For sites of one plane of space with these charges,
some equilibrium of space has weights of nonpositive sum.

The step from the point z to an equilibrium holds
[for a finite set of marked sites](Max/Hypotheses/PolyMax/Lone/Hidden/Crest.lean),
at sites of a hyperplane, with every charge of the set nonpositive and
every other charge nonnegative. Let z be a point that is not a site
where the potential is least among the points that are not sites and
are at its distance from every marked site. For every point y near z
let some point that is not a site have potential at most that at z and,
from every marked site, a squared distance twice that of z minus that
of y. Then z is an equilibrium whose weights have nonpositive sum. The
statement gives no such point.

The count is then exact. In dimension four these equilibria are
[either one point of the embedded space or one point off it and its mirror image](Max/Hypotheses/PolyMax/Lone/Hidden/Flip.lean).
For sites of one plane of space, not on one line, with these charges,
[the equilibria off the plane number none or two](Max/Hypotheses/PolyMax/Offplane/Lone/Exact.lean),
and two exactly when no equilibrium in the plane has weights of
nonpositive sum. In the first case one equilibrium in the plane has
such weights and it is the only one. In the second the two are mirror
images and no equilibrium in the plane has such weights. With every
charge but one positive and the charges of nonpositive sum, no
equilibrium is off the plane.

[Affinely independent sites](Max/Hypotheses/PolyMax/Lone/Hidden/Simplex.lean)
of a real inner product space, with some charge nonzero, have weights
of nonzero sum at every equilibrium. So every equilibrium is in each
hyperplane through the sites, and a charge vector with an equilibrium
at a point is a multiple of each charge vector, with some charge
nonzero, that has an equilibrium there. For four sites of space that
are not coplanar, with one negative charge, three positive charges and
positive sum, exactly one equilibrium has weights of nonpositive sum:
the mirror pair in dimension four does not occur.

Inversion at a site trades its charge for the level of the potential.
Invert the sites of a real inner product space in the unit sphere about
one of them, divide every other charge by the distance of its site from
that centre, and put the charge −C at the centre. If x is an
equilibrium of the original charges, with any sum of the weights, and C
is the potential at x, then
[the image of x is an equilibrium of the new charges](Max/Hypotheses/PolyMax/Lone/Dual.lean),
the potential there is minus the original charge of the centre, and the
weights there have the sum of the weights at x times the fifth power of
the distance of x from the centre. For an equilibrium x the image is an
equilibrium of the new charges only for that C. So an equilibrium at
the level C of the potential goes to an equilibrium for the inverted
sites with the same sign of the sum of the weights, at the level minus
the original charge of the centre, with the charge −C at the centre.

For sites in space the same inversion
[scales the Hessian](Max/Hypotheses/PolyMax/Lone/Dual/Hessian.lean).
With x an equilibrium at distance r from the centre and C the potential
at x, take two directions, mirror each in the plane orthogonal to the
displacement of x from the centre and multiply it by r². The second
derivative of the new potential at the image of x on these two is r⁹
times the second derivative of the original potential at x on the two
directions. So the image has a
nondegenerate Hessian exactly when x has, and for a subspace that holds
the displacement of x from the centre the second derivative at the image
is negative on its nonzero directions exactly when the one at x is. The
[identity for the formula of the second derivative](Max/Hypotheses/PolyMax/Lone/Dual/Form.lean)
holds in any real inner product space.

For distinct sites the inversion is
[an involution on levels](Max/Hypotheses/PolyMax/Lone/Dual/Level.lean).
If y is an equilibrium of the new charges and the potential at y is
minus the original charge of the centre, then the image of y is an
equilibrium of the original charges with potential C. So the original
charges have as many equilibria at the level C as the new charges have
at the level minus the original charge of the centre, and as many whose
weights have negative sum.

The inversion turns a statement on like charges into a count for mixed
signs, [as a conditional](Max/Hypotheses/PolyMax/Lone/Dual/Rigid.lean).
Call sites rigid on a subspace S when, for positive charges t and t', an
equilibrium z of t and a different equilibrium y of t', at each of which
the second derivative of its own potential is positive on the nonzero
directions of S, satisfy U_t(z) < U_t(y). This is a hypothesis: it is
proved here for no sites. Positive charges at rigid sites have at most
one equilibrium with second derivative positive on S. The comparison
may be asked
[of charges of a set V and points of a set K only](Max/Hypotheses/PolyMax/Lone/Dual/Piece.lean):
then positive charges of V have at most one such equilibrium in K, and
at most m in the union of m pieces each rigid for V. This too is proved
for no sites and no piece. With negative
charges away from the centre and the inverted sites rigid on S, at most
one equilibrium x has positive potential, x minus the centre in S, and
second derivative negative on the nonzero directions of S. For
[three charges](Max/Hypotheses/PolyMax/Offplane/Three/Crest.lean), one
positive and two negative at sites not on one line, the first two
conditions hold at every equilibrium whose weights have nonpositive sum
and whose second derivative is negative on the plane, so there is at
most one such equilibrium when the inverted triangle is rigid on the
plane.

Rigidity
[follows from an inequality on a frontier](Max/Hypotheses/PolyMax/Offplane/Three/Frontier.lean),
in an abstract form. Let the
equilibria of positive charges with second derivative positive on S be
the points e x, for x in an open set K with compact closure, with
charges a positive multiple of charges c x whose potential at e x is 1.
If for each y in K the function x ↦ U_{c x}(e y) is continuous on the
closure of K, has no local minimum in K other than y, and is at least 1
on the frontier of K, then the sites are rigid on S. Two facts serve the
condition on local minima. Let q and u map a space to one of one more
dimension, with ⟪q x, u x⟫ = 1 and q x orthogonal to the range of the
derivative of u at x, as for charges and inverse distances; where the
form ⟪q z, u'' a b⟫ is nondegenerate, a local minimum at z of
x ↦ ⟪q x, w⟫ makes w a multiple of u z. And two barycentres of the sites,
for weights of sum 1 with positive weighted sums of squared distances,
whose distances to the sites are proportional, are equal. The same
argument gives rigidity for the charges of a set V and the points of a
set L when only the equilibria in L of the charges of V are asked to be
points e x.

The abstract form applies to
[three sites not on one line](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Rigid.lean).
A pair x of real numbers gives weights λ of sum 1 and the point of the
plane of the sites with these barycentric weights, at distances rᵢ from
the sites. Its charges are (λᵢ rᵢ³) divided by Σ λᵢ rᵢ², and the region
is the set of x with positive weights at which the fold of these charges
is positive; there the second derivative of their potential is positive
on the plane. The inequality on the frontier is
Σ λᵢ(x) rᵢ(x)² ≤ Σ λᵢ(x) rᵢ(x)³ / rᵢ(y), for x on the frontier of the
region and y in the region. It makes the three sites rigid on their
plane. So one positive and two negative charges have at most one
equilibrium with weights of nonpositive sum and second derivative
negative on the plane, if the inequality on the frontier holds for the
images of the sites under inversion in the unit sphere about the site of
the positive charge. The inequality on the frontier is proved for no
triangle.

A weak form of the comparison of rigidity holds for two points
[joined by a chord of a chart](Max/Hypotheses/PolyMax/Lone/Dual/Chord.lean),
and the proof uses no derivative. Let y(t), 0 ≤ t ≤ 1, be points and
q(t) charges, continuous in t, such that for 0 < t < 1 the potential of
q(t) is 1 at y(t) and at least 1 at y(r) for r near t. Let the vector of
the inverse distances of y(t) from the sites be O + σ(t)(A + tB), with σ
positive and continuous, or A + tB + φ(t)D, with φ continuous. If the
charges q(t), 0 < t < 1, pair with O to less than 1, or with D to a
positive number, then the potential of q(0) at y(1) is at least 1. The
weak form alone does not give rigidity. The statement is one on vectors:
it holds for any vectors u(t) in place of the inverse distances, with
the pairing of q(t) and u(r) in place of the potential, so also for
charges that are combinations of three fixed patterns, paired with the
potentials of the patterns.

For [the triangle](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Chord.lean)
this gives the inequality on the frontier for the two ends of a chord.
Let a continuous path of parameters on [0, 1] lie in the region for
0 < t < 1, and let the vector of the inverse distances of its points
from the sites be O + σ(t)(A + tB), with σ positive and continuous and
no coordinate of O positive, or A + tB + φ(t)D, with φ continuous, no
coordinate of D negative and one positive. Then the inequality on the
frontier holds with x the first end and y the last. The local minimum
that the chords need comes from
[a second-derivative test](Max/Hypotheses/PolyMax/Lone/Dual/Well.lean):
at an equilibrium at which the second derivative of the potential is
positive on the nonzero vectors of a subspace, the potential has a local
minimum along the subspace.

Paths of the first kind with O = 0 exist for
[lit sites](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Lit.lean).
Write u(x) for the vector of the inverse distances of the point of a
parameter x from the sites. The sites are lit when, for x on the
frontier of the region, y in the region and 0 < t < 1, the vector
(1 − t)u(x) + t u(y) is a positive multiple of u(z) for some z in the
region. The parameters z, with x and y at the ends, form a continuous
path, because the ratios of the inverse distances are continuous and
injective on the compact closure of the region. So lit sites satisfy
the inequality on the frontier. The cone over the region, the positive
multiples of the vectors u(z) for z in the region, is open, by the
inverse function theorem. Sites whose cone is convex are lit, so they
satisfy the inequality on the frontier. Convexity of the cone is proved
for no triangle.

The origin may be replaced by a centre: a vector O with which the
charges of each parameter of the closure of the region pair to less than
1, and such that two parameters of the closure are equal when their
vectors u minus O are positive multiples of each other. A chord of the
first kind needs only the first property of its O. The origin is a
centre. With u − O in place of u, sites lit from a centre satisfy the
inequality on the frontier, the cone from O over the region is open,
and sites whose cone from a centre is convex are lit from it. No centre
other than the origin is exhibited, and convexity of a cone for no
triangle.

The path
[need not stay in the region](Max/Hypotheses/PolyMax/Offplane/Three/Section.lean).
Let the parameter at some time have positive weights λᵢ, and let the
point of the path have velocity a there with |a|² < 3 Σ λᵢ ⟨nᵢ, a⟩², the
nᵢ being the unit vectors from the sites to the point. Then the
potential of the charges of the parameter is at least 1 along the path
nearby. So the inequality on the frontier holds for the two ends of a
chord between two points of the closure of the region that at each time
between is in the region, or has positive weights and satisfies this
inequality on its velocity.
The inequality on the velocity is proved for the chords of no chart.

The inequality on the frontier would give Maxwell's bound for three
charges. At a point of the plane of coplanar sites that is not a site,
[the determinant](Max/Hypotheses/PolyMax/Offplane/Determinant.lean) of
the derivative of the field is the sum of the weights times the fold.
With [the signed count](Max/Hypotheses/PolyMax/Index/Reduction/Counts.lean)
of the equilibria this bounds
[three charges](Max/Hypotheses/PolyMax/Offplane/Three/Bound.lean) all of
whose equilibria are nondegenerate. Three positive charges at sites not
on one line have at most four equilibria if the inequality holds for the
sites. One positive and two negative charges at sites not on one line
have at most four if it holds for the images of the sites under
inversion in the unit sphere about the site of the positive charge. If
it holds for every three sites not on one line, three nonzero charges at
distinct sites have at most four equilibria. The inequality is proved
for no triangle. With every equilibrium nondegenerate the bound of four is
proved below without it.

For three positive charges
[less is enough](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Sheet.lean).
Call the region one sheet when two parameters of the region whose
charges are positive multiples of each other are equal. Then positive
charges have at most one equilibrium with second derivative positive on
the plane, and three positive charges with every equilibrium
nondegenerate have at most four equilibria. The inequality on the
frontier makes the region one sheet. That the region is one sheet is
proved below for every three sites not on one line, without that
inequality.

One [tool of topology](Max/Hypotheses/PolyMax/Offplane/Three/Covering.lean)
for one sheet is ready, and is applied to no triangle yet. A map that is
a covering over a simply connected, locally path connected set, from a
Hausdorff space, is injective on each preconnected set that it maps into
that set. A closed map with finite fibres that is a homeomorphism near
each point of the preimage is such a covering. For a map continuous on a
compact set K of a Hausdorff space, into a Hausdorff space, when the
points of K mapped into the set form an open set, near each point of
which the map agrees with a homeomorphism, the restriction to K is such
a covering, and the map is injective on each preconnected set of such
points. For a continuous map on a compact space, into a Hausdorff space,
that is a homeomorphism near each point of a set K, a preconnected set
that misses the image of the complement of K and holds a point outside
the range misses the image of K. The two combine. Let K be open with
compact closure in a Hausdorff space, and F continuous on the closure,
into a Hausdorff space, and near each point of K equal to a
homeomorphism. Let a preconnected set C miss the image of the frontier
of K, hold a point outside the image of the closure of K and have the
image of the frontier in its closure, and let the complement of the
closure of C be simply connected and locally path connected. Then F is
injective on each preconnected subset of K.

For the triangle the map is the
[normalised charges](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Caustic.lean):
the charges 1 and 2 of a parameter divided by the sum of the three. For
sites not on one line the region is one sheet if and only if this map is
injective on it. It is continuous on the closure of the region and a
homeomorphism near each parameter of the region, because a direction
along which the derivative of the vector of the charges is a multiple of
that vector is zero. So the region is one sheet if it is preconnected
and some preconnected set C of the plane misses the image of the
frontier of the region, holds a point outside the image of the closure,
has the image of the frontier in its closure, and has a simply connected
complement of its closure. A point of C with negative first entry is
such a point. The region is connected, as the next paragraphs show, so
[the set C is enough](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Outside.lean),
and then three positive charges with every equilibrium nondegenerate
have at most four equilibria. Such a C is found for no triangle.

The region of a triangle is a set of small values of
[one complex function](Max/Hypotheses/PolyMax/Offplane/Three/Disc.lean).
For three sites of the complex plane and a point z with barycentric
weights λ, let Ξ be the sum of the λᵢ (z − pᵢ) / conj (z − pᵢ), the mean
of the squares of the unit vectors from the sites to the point. Where
the point is no site,
1 − ‖Ξ‖² = 4 A² λ₀λ₁λ₂ (λ₂/(r₀²r₁²) + λ₁/(r₀²r₂²) + λ₀/(r₁²r₂²)), with rᵢ
the distances of the point from the sites and A twice the signed area of
the triangle of the sites. For sites not on one line this
[makes ‖Ξ‖ < 1](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Proper.lean)
at positive weights, where Ξ is continuous, and for ρ < 1 the parameters
with positive weights and ‖Ξ‖ ≤ ρ form a compact set. Three sites of
space not on one line have
[a copy in the complex plane](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Region.lean)
with the same distances from each point to the sites. With Ξ the map of
the copy, the fold of the charges of a point with positive weights is
9/4 (1/9 − ‖Ξ‖²) divided by the squared power, so the region of the
triangle is the set of parameters with positive weights and ‖Ξ‖ < 1/3.

For sites of the complex plane not on one line, Ξ is
[a bijection](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Onto.lean) of
the parameters with positive weights onto the open unit disc, with
continuous inverse on the disc. Near each such parameter Ξ is
[a homeomorphism](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Local.lean),
because its derivative there is injective. The proof moves the numbers
1/(z − pᵢ), with weights λᵢ|z − pᵢ|²/Π, by a real linear map to
[a law on three points](Max/Hypotheses/PolyMax/Offplane/Three/Moment.lean)
with mean 0, second moment 0 and mean squared modulus 2. For such a law
the third moment is the product of the points, the mean of |Z|²Z is
their sum, and the product exceeds the sum in modulus;
[the linear algebra](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Core.lean)
uses this. Injectivity on the whole open triangle then follows from the
covering statement on the compact sets ‖Ξ‖ ≤ ρ. There is exactly one
parameter with positive weights where Ξ = 0. For 0 < ρ ≤ 1 the
parameters with positive weights and ‖Ξ‖ < ρ form a connected open set,
and for 0 < ρ < 1 its closure and frontier are the sets ‖Ξ‖ ≤ ρ and
‖Ξ‖ = ρ of parameters with positive weights. So the region of three
sites of space not on one line is connected, its closure and frontier
are the sets ‖Ξ‖ ≤ 1/3 and ‖Ξ‖ = 1/3 of parameters with positive
weights, for Ξ the map of the copy, and every point of the closure has
positive weights.

A second tool for one sheet needs no covering:
[a map that folds along the frontier](Max/Hypotheses/PolyMax/Offplane/Three/Rim.lean)
is injective when it has few cusps. Let K be an open set of the plane
with compact closure, and F a map of the plane, continuous on the
closure of K, that agrees near each point of K with a homeomorphism.
Let the frontier of K be the range of a curve x of period 2π that has a
derivative, never zero. Let μ be a real function such that near each
point of the frontier the closure of K lies where μ ≥ 0 and K holds the
points where μ > 0, with μ zero on the frontier and its derivative not
zero there. Let F and μ be twice continuously differentiable at the
points of the frontier, and let the derivative of F at x ψ kill a
vector κ ψ ≠ 0. Call ψ a cusp if the derivative of μ at x ψ kills κ ψ:
there the kernel of the derivative is tangent to the frontier. Suppose
that for each vector n ≠ 0 at most one ψ of [0, 2π) has the image of
the derivative of F at x ψ orthogonal to n, that at most three ψ of
[0, 2π) are cusps, and that at each cusp ψ, for each n to which that
image is not orthogonal and all real b and c for which the derivative
of μ at x ψ is c times the derivative there of the product of n with F,
the function t ↦ μ(x ψ + t κ ψ) − c (n · F(x ψ + t κ ψ) − b) has a
negative second derivative at 0. Then F is injective on K. It is
applied to the triangle below, where the three hypotheses are proved.

Two more facts hold in this setting. Under the first two hypotheses at
most two points of the frontier have a given image P: for a line
through P and the image of a cusp that is not over P, or any line
through P if every cusp is over P, the points over P are zeros of
n · F(x ψ) − n · P, a cusp on the line is a zero of it and of its
derivative, and the derivative has at most one zero more than there are
cusps. And if F is injective on K, no point of K has the image of a
point of the frontier.

The proof counts along a line through P and the image of a cusp. The
topology is
[one statement on a compact set](Max/Hypotheses/PolyMax/Offplane/Three/Fibre.lean).
Let X be a compact set of a metric space, f a real function continuous
on X, O a subset of X and p a real number. Suppose that through each
point x of O with p ≤ f x a continuous section of f runs inside X over
an interval to the right of f x, that f is injective on X near each
point x of O with p < f x and near one more point y, and that every
point z of X outside O with p < f z and z ≠ y is isolated in X. Then O
has at most one point with f = p.
[For the plane](Max/Hypotheses/PolyMax/Offplane/Three/Line.lean) X is
the set of points of the closure of K that F sends into the line
through P orthogonal to a vector n ≠ 0, O is the part of X in K, and f
is the position along the line. If the position is injective near y on
X, and every point z ≠ y of the frontier of K in X with a larger
position than P is isolated in X, then at most one point of K is sent
to P; the same holds with smaller in place of larger. Two
[local statements](Max/Hypotheses/PolyMax/Offplane/Three/Fold.lean) give
these hypotheses at a frontier point y. They are about real functions A,
μ, B of the plane with A y = μ y = 0 and a vector κ killed by the
derivative of A at y, which is not zero. If A and μ are continuously
differentiable at y, B is continuous at each point near y, the
derivative of μ at y does not kill κ, and each z near y with μ z > 0 has
a neighbourhood on which the pair (A, B) is injective, then B is
injective on the z of a neighbourhood of y with μ z ≥ 0 and A z = 0. If
A and μ are twice continuously differentiable at y, κ ≠ 0, the
derivative of μ at y is c times that of A, and
t ↦ μ(y + tκ) − c A(y + tκ) has a negative second derivative at 0, then
a neighbourhood of y holds no z ≠ y with μ z ≥ 0 and A z = 0. The count
of frontier points on the line is
[Rolle's theorem on a circle](Max/Hypotheses/PolyMax/Offplane/Three/Phase.lean):
for a real function φ of period 2π with derivative φ' at every point,
in each [a, a + 2π) the number of zeros of φ plus the number of common
zeros of φ and φ' is at most the number of zeros of φ'. Here φ is the
product of n with F along the frontier, less that of P; its derivative
vanishes only at cusps and where the image of the derivative of F is
orthogonal to n, so at most four times in a period.

The same count gives several sheets.
[The statement on a compact set](Max/Hypotheses/PolyMax/Offplane/Three/Fibre/Card.lean)
has a version with many summits. Let X be a compact set of a metric
space, f a real function continuous on X, O a subset of X, p a real
number and Y a set. Suppose that through each point x of O with p ≤ f x
a continuous section of f runs inside X over an interval to the right of
f x, that f is injective on X near each point x of O with p ≤ f x and
near each point of Y, and that every point z of X outside O and outside
Y with p < f z is isolated in X. Then O has at most as many points with
f = p as Y has points of X with f > p.
[For the plane](Max/Hypotheses/PolyMax/Offplane/Three/Line/Card.lean),
let K be an open set of the plane with compact closure, F continuous on
the closure of K and agreeing near each point of K with a homeomorphism,
n ≠ 0, X the points of the closure of K that F sends into the line
through P orthogonal to n, and Y a set. If the position along the line is
injective on X near each point of Y, and every point of the frontier of
K in X that is not in Y and has a larger position than P is isolated in
X, then K has at most as many points sent to P as Y has points of X with
a larger position than P; the same holds with smaller in place of
larger. [At a crease](Max/Hypotheses/PolyMax/Offplane/Three/Line/Crease.lean)
the position is injective on X near a point y when n ≠ 0 and F agrees, at
the points of the closure of K near y, with a map that has an invertible
strict derivative at y.
[Several loops](Max/Hypotheses/PolyMax/Offplane/Three/Rims.lean): let K
be an open set of the plane with compact closure, F continuous on the
closure of K and agreeing near each point of K with a homeomorphism, and
let the frontier of K be the union of the ranges of finitely many curves
x i of period 2π, with F ∘ x i having a derivative γ' i at every point.
Let n ≠ 0, P any point and X as above, and let each point of the frontier
of K in X be isolated in X or have the position injective near it on X.
Then twice the number of points of K sent to P, plus the number of pairs
(i, ψ) with ψ in [0, 2π) whose point x i ψ is in X and isolated in X,
plus the number of those pairs with x i ψ in X and n · γ' i ψ = 0, is at
most the number of pairs (i, ψ) with ψ in [0, 2π) and n · γ' i ψ = 0.
So if that last number is at most 2k + 1, at most k points of K are sent
to P. The proof is Rolle's theorem on each loop and the count along the
line on each side of P.

[The file of Rolle's theorem](Max/Hypotheses/PolyMax/Offplane/Three/Phase.lean)
has three statements that the count of turns for the triangle, below,
applies. A complex
function, continuous and nowhere zero on a compact set of a real normed
space that is star-shaped about one of its points, has a continuous
logarithm on the set. Let E be a continuous real function with
E (ψ + 2π) = E ψ + kπ for every ψ, k a natural number, such that
whenever E ψ = nπ with n an integer, E > nπ at the points close to ψ on
its right and E < nπ at those close on its left; then each [a, a + 2π)
holds at most k points at which E is an integer multiple of π. That
crossing condition holds at ψ with E ψ = nπ when E is continuous at ψ,
a function f has derivative f' at ψ, f = −R sin E near ψ with R > 0
near ψ, and f' cos (E ψ) < 0.

For the cusps there is
[a chain rule of second order](Max/Hypotheses/PolyMax/Offplane/Three/Chain.lean).
Let f map a real normed space to another and be twice continuously
differentiable at x ψ, where x and κ are curves with derivatives x' and
κ' at ψ. Then t ↦ Df(x t)(κ t) has derivative
D²f(x ψ)(x')(κ ψ) + Df(x ψ)(κ') at ψ. The second derivative at 0 of
t ↦ f(y + t κ) is D²f(y)(κ)(κ) when f is twice continuously
differentiable at y. So when x' = a κ ψ the first derivative is a times
the second derivative of f along the line through x ψ with direction
κ ψ, plus Df(x ψ)(κ'). And along a line the second derivative at 0 of
μ − c (ℓ ∘ F − b) is that of μ minus c times ℓ of that of F, for μ real
and F twice continuously differentiable at the base point, ℓ a
continuous linear functional and b and c real. The count of the cusps
and the second derivative at a cusp, below, use them.

The triangle is such a fold. For sites of the complex plane not on one
line, Ξ and its inverse on the open unit disc are
[smooth of every order](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Smooth.lean),
at positive weights and on the disc. For 0 < ρ < 1 the curve
ψ ↦ Ξ⁻¹(ρ e^{iψ}) has period 2π, is smooth with velocity never zero, is
injective on [0, 2π), and its range is the set of parameters with
positive weights and ‖Ξ‖ = ρ; the derivative of Ξ sends its velocity to
i ρ e^{iψ}. So the frontier of the region of three sites of space not on
one line is the range of this curve for the copy and ρ = 1/3. At
positive weights ‖Ξ‖² is smooth, with derivative h ↦ 2 Re(conj Ξ dΞ(h)),
which is not zero where Ξ ≠ 0.

The derivative of the normalised charges has
[a kernel on the frontier](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Kernel.lean).
For three sites of space not on one line and a vector a of parameters,
let δ be the displacement of the point of the copy along a; every
complex number is the displacement along exactly one a. At positive
weights the normalised charges are twice continuously differentiable,
and their derivative kills a if and only if δ + 3 Ξ conj δ = 0. On the
frontier of the region, where ‖Ξ‖ = 1/3, that is
|δ|² + 3 Re(δ² conj Ξ) = 0; there the derivative kills some a ≠ 0, is
not zero, and two vectors that it kills, the first not zero, are
proportional. At the point Ξ = e^{iψ}/3 of the frontier it kills the
vector with displacement i e^{iψ/2}.

So the region, the normalised charges, the function 1/9 − ‖Ξ‖², the
frontier curve and that vector
[satisfy the hypotheses of the fold](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Rim.lean),
for three sites not on one line. The region is then one sheet if three
statements hold on the frontier curve: for each vector n ≠ 0 at most
one parameter of [0, 2π) at which the image of the derivative of the
normalised charges is orthogonal to n; at most three cusps in [0, 2π);
and the negative second derivative at each cusp, as stated above. The
three are proved below.

The first of the three statements comes down to
[an inequality at single points](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Turn.lean).
For real charges e at the three sites let G = Σ eᵢ Pᵢ / rᵢ³ be their
field at the point of the copy, with Pᵢ the point minus site i and rᵢ
its modulus. For sites not on one line and positive weights, G is not
zero when e has sum 0 and is not zero. If, at a point of the frontier,
the image of the derivative of the normalised charges is orthogonal to
n, then Re(conj G · δ) = 0 for the field G of the charges
(n.2 − n.1, −n.2, n.1) and the displacement δ along a vector that the
derivative kills. Along the frontier curve call Re(conj G · i e^{iψ/2})
the tilt of e and Re(conj G · e^{iψ/2}) its cotilt. Suppose that for all
charges e of sum 0, not all zero, at every zero of the tilt of e, the
derivative of the tilt times the cotilt is negative. Then for each n ≠ 0
at most one parameter of [0, 2π) has the image of the derivative
orthogonal to n. The tilt is −|G| sin E with E = ψ/2 − arg G, and arg G
is continuous on the closed disc ‖Ξ‖ ≤ 1/3, so E gains π over a period;
the hypothesis makes E cross the multiples of π upwards. The inequality
on the tilt is proved below.

The algebra behind the three statements is that of
[a law at a fold](Max/Hypotheses/PolyMax/Offplane/Three/Moment/Fold.lean):
three positive weights of sum 1 and three complex numbers c with, for
the weighted mean E, E c = 0, E c² = 1/3 and E |c|² = 1. Write X and Y
for the real and imaginary parts of c and m_jk for the mean of X^j Y^k.
Then E X² = 2/3, E Y² = 1/3 and E XY = 0, every real function g on the
three points is E g + (3/2) E[gX] X + 3 E[gY] Y, and the numbers
√(3/2) X + i √3 Y carry an isotropic law, the kind used for the
bijection onto the disc. With R + i I their product and R' + i I' their
sum, three expressions in the moments have closed forms.
(5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) equals
(4/27)(3R² + 3I² + RR' + II') and is positive.
(m₃₀ − 6m₁₂)² + 4 (3m₂₁ − 2m₀₃)(m₂₁ − m₀₃) equals (2/27)(4R² + 3I² − II')
and is positive. And 2 (6m₂₁ − 4m₀₃)² + 2 (2m₃₀ − 8m₁₂)² +
(2/3)(−4m₄₀ + 36m₂₂) − 16 (m₂₁ + m₀₃) m₂₁ + (m₃₀ − 6m₁₂)(2m₃₀ − 8m₁₂) equals
(2/27)(24R² + 15I² − RR' + II' + R'² + 2I'² + 12) and is at least 8/9.
The first two use R² + I² = R'² + I'² + 8. In the third the polynomial
in the parentheses is a sum of squares plus 12, so the expression is at
least (2/27) · 12 = 8/9.

The triangle carries
[such a law at each frontier point](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Frame.lean).
For three sites of space not on one line and a parameter with positive
weights λ, let Pᵢ be the point of the copy minus site i, rᵢ its modulus
and Π the power of the point. The numbers λᵢ rᵢ² / Π are positive of sum
1, and with them as weights the mean of 1/P is 0, the mean of 1/|P|² is
1/Π and the mean of 1/P² is conj Ξ / Π. Where Ξ = e^{iψ}/3, these weights
and the numbers √Π e^{iψ/2} / Pᵢ are a law at a fold. So the three
expressions have their signs at every frontier point of every triangle.

The first expression is
[the orientation of the derivative of Ξ](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Orient.lean)
on the frontier. At a parameter with positive weights where Ξ = e^{iψ}/3,
for sites not on one line, write v = √Π e^{iψ/2}. If the displacement
along a is v (d₁ + i d₂) with real d₁ and d₂, the derivative of Ξ sends a
to e^{iψ} (A₁ d₁ + A₂ d₂), with A₁ = (6m₁₂ − m₃₀) + i (5m₂₁ − 2m₀₃) and
A₂ = (6m₂₁ − 4m₀₃) + i (2m₃₀ − 8m₁₂) in the moments of the law there. So
for vectors a and b with displacements δ and δ' and images L a and L b,
Im(conj(L a) L b) = −(Δ/Π) Im(conj δ δ') with Δ the first expression,
which is positive: the derivative of Ξ reverses orientation at every
such point. Along the frontier curve the derivative of 1/9 − ‖Ξ‖² along
the kernel vector is −(2/3)(6m₂₁ − 4m₀₃)/√Π, and along the vector with
displacement e^{iψ/2} it is −(2/3)(6m₁₂ − m₃₀)/√Π, with Π and the moments
taken at the point of the curve. No hypothesis of the fold follows from
this alone.

The orientation
[holds inside the triangle too](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Inside.lean).
For sites not on one line the derivative of Ξ along a fixed vector is
continuous on the parameters with positive weights. Let L₁ and Lᵢ be the
derivatives of Ξ along the vectors with displacements 1 and i. Then
Im(conj L₁ Lᵢ) < 0 at every parameter with positive weights: it is
continuous and never zero on a convex set, and negative on the frontier.
So Ξ reverses orientation everywhere in the open triangle. This gives a
polar form for the cusps. There are real functions R > 0 and E of ψ,
with E continuous and E (ψ + 2π) = E ψ + 3π, such that along the frontier
curve the derivative of 1/9 − ‖Ξ‖² along the kernel vector is R sin E,
and −(2/3)(2m₃₀ − 8m₁₂)/√Π is R cos E. The derivative of Ξ along the
vector with displacement z is z A + conj z B with |A| < |B|, so B − 3ΞA
is never zero on ‖Ξ‖ ≤ 1/3 and has a continuous argument there; E is 3ψ/2
minus that argument. The cusps are the ψ with sin E = 0. They are
counted below.

The
[second derivative of Ξ along a line](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Second.lean)
is explicit. For sites of the plane not on one line, a parameter x with
positive weights λ and a vector a, let ℓ be the derivative of the
weights along a, δ the displacement along a and Pᵢ the point minus site
i. The second derivative at 0 of t ↦ Ξ(x + t a) is
2 Σ ℓᵢ (δ/conj Pᵢ − Pᵢ conj δ/(conj Pᵢ)²) +
2 Σ λᵢ (−δ conj δ/(conj Pᵢ)² + Pᵢ (conj δ)²/(conj Pᵢ)³); call it Ξ''. That
of t ↦ ‖Ξ(x + t a)‖² is 2 ‖dΞ(a)‖² + 2 Re(conj Ξ Ξ''). At the point of
parameter ψ of the frontier curve of three sites of space not on one
line, and along the kernel vector,
Re(conj(e^{iψ}) Ξ'') = (−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁)/Π, so the second
derivative of 1/9 − ‖Ξ‖² along the kernel vector is
−(2 (6m₂₁ − 4m₀₃)² + 2 (2m₃₀ − 8m₁₂)² +
(2/3)(−4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁))/Π, with Π and the moments taken
at that point.

The first of the three statements
[holds](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Cross.lean). Along
the frontier curve of three sites not on one line, the
[velocity](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Tangent.lean)
has displacement √Π e^{iψ/2} ((6m₂₁ − 4m₀₃) + i (m₃₀ − 6m₁₂))/(3Δ), with Δ
the first of the three expressions; this comes from the derivative of Ξ
in the frame. Where 6m₂₁ = 4m₀₃ the velocity is √Π/(3 (2m₃₀ − 8m₁₂)) times
the kernel vector. The kernel vector turns at half speed: its derivative
in ψ is −1/2 times the vector with displacement e^{iψ/2}. The field G of
charges e has derivative Σ eᵢ (δ/rᵢ³ − 3 Pᵢ Re(δ conj Pᵢ)/rᵢ⁵) along a
vector with displacement δ, at positive weights. So where the tilt of e
vanishes, its derivative is −T/(2Δ) times the cotilt, with T the second
expression; this holds for any charges. T and Δ are positive, and for
charges of sum 0, not all zero, the tilt and the cotilt do not vanish
together, since G ≠ 0. So the derivative of the tilt times the cotilt is
negative at every zero of the tilt, and for each n ≠ 0 at most one
parameter of [0, 2π) has the image of the derivative of the normalised
charges orthogonal to n.

The other two statements
[hold as well](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Cusp.lean).
Take Π and the moments at the point of parameter ψ of the frontier
curve, and write a = 6m₁₂ − m₃₀, β = 2m₃₀ − 8m₁₂ and
B = −4m₄₀ + 36m₂₂ − 24 (m₂₁ + m₀₃) m₂₁. At a cusp 6m₂₁ = 4m₀₃, so β ≠ 0, the
velocity of the curve is √Π/(3β) times the kernel vector κ, and the
third expression is G = 2β² + (2/3) B − a β ≥ 8/9. By the chain rule of
second order, at a cusp the derivative in ψ of the derivative of
1/9 − ‖Ξ‖² along κ is −(2β² + (2/3) B)/(3β√Π) + a/(3√Π); times
R cos E = −(2/3) β/√Π it is (2/9) G/Π > 0. So E crosses the multiples of
π upwards, and as E gains 3π over a period, at most three parameters of
[0, 2π) are cusps. For the last statement, the derivative of the
normalised charges F kills κ along the whole curve. Differentiating
this in ψ at a cusp gives (√Π/(3β)) F'' = dF(w)/2, with F'' the second
derivative of F along κ and w the vector with displacement e^{iψ/2}. So
if the derivative of 1/9 − ‖Ξ‖² at the cusp is c times that of n · F,
then the second derivative along κ of 1/9 − ‖Ξ‖² − c (n · F − b) is
−(2β² + (2/3) B)/Π + a β/Π = −G/Π < 0.

So [the region is one sheet](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/One.lean)
for every three sites of space not on one line. Three positive charges
at distinct sites, with every equilibrium nondegenerate, therefore have
at most four equilibria: for sites not on one line by the count above,
and for sites on one line because the equilibria are isolated, of which
three nonzero charges on a line have at most two. The same holds for
three negative charges. For charges of mixed signs the bound of four
needs the injectivity beyond an edge described below, which holds for
every three sites of space not on one line.

For sites not on one line
[the count is exact](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Exact.lean).
Three positive charges with every equilibrium nondegenerate have
exactly four equilibria when they are a positive multiple of the charges
of a parameter of the region, and exactly two otherwise. The number of
equilibria plus 1 is 3 plus twice the number of minima in the plane, and
there is one minimum in the plane, the point of that parameter, exactly
in the first case.

The equilibria of positive charges at sites not on one line
[are parametrised](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Param.lean):
they are the points of the parameters with positive weights whose
normalised charges are those of the charges, and the minima in the
plane are those of the region. Where ‖Ξ‖ ≠ 1/3 the equilibrium is
nondegenerate, the fold being a positive multiple of 1/9 − ‖Ξ‖². The
parameters with positive weights and ‖Ξ‖ > 1/3 form
[the outer set](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Outer.lean).
It is open, its closure holds the frontier of the region, and near each
of its points the normalised charges are a homeomorphism, because their
derivative is injective there. The image of the frontier under the
normalised charges, the caustic, has measure zero.

With these, three charges of one sign have
[at most four equilibria](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Whole.lean)
with no hypothesis on the equilibria: three charges at distinct sites
of space, all positive or all negative. For sites on one line there are
at most two. For sites not on one line, call a value of the normalised
charges regular if no point of the frontier of the region has it. Over
a regular value every equilibrium is nondegenerate, and the count above
gives at most four parameters, at most one in the region and at most
three in the outer set. Let a point x of the frontier lie over P. No
point of the region lies over P, since the map is injective on the
region, and at most two points of the frontier do. If three points of
the outer set lay over P, every value close to P would be taken close
to each of them; and since x is a limit of points of the outer set,
where the map is open, and the caustic has measure zero, a regular
value close to P would be taken at a fourth point of the outer set,
close to x. So at most two points of the outer set lie over P, and at
most four parameters in all.

The case of three positive charges is one of any number. For
[positive charges at n coplanar sites](Max/Hypotheses/PolyMax/Offplane/Like.lean),
n ≥ 1, the sites distinct and every equilibrium nondegenerate, every
equilibrium is in the plane, and the number of equilibria plus 1 is n
plus twice the number of equilibria at which the second derivative of
the potential is positive on the plane. At rigid sites there is at most
one of those, so there are at most n + 1 equilibria. Rigidity is proved
for no sites. Four coplanar sites are not rigid in general. If the
charges lie in a set V, and m pieces of space, each rigid for V on the
plane, hold every equilibrium at which the second derivative is positive
on the plane, there are at most n − 1 + 2m equilibria. Rigidity of a
piece is proved for no sites.

[Positive charges at sites on one line](Max/Hypotheses/PolyMax/Offplane/Row.lean),
n ≥ 1 of them and distinct, have at most n − 1 equilibria, with no
hypothesis on the equilibria. Every equilibrium is on the line, the
equilibria on the line are finite in number, so each is isolated, and
the count of isolated equilibria at sites on one line applies.

The algebra of the law at a fold has
[a signed version](Max/Hypotheses/PolyMax/Offplane/Three/Moment/Law.lean).
A signed law has three nonzero real weights of sum 1 and complex points
Z with E Z = 0, E Z² = 0 and E |Z|² = s; an isotropic law is one with
s = 2. With e₁ and e₃ the sum and the product of the points, the third
moment is e₃ and the fourth is e₁e₃, and for s ≠ 0 the points are
distinct, the mean of |Z|²Z is (s/2) e₁,
|e₃|² = (s/2)² |e₁|² + s³ and |e₃|² = (s/2)³ (Σ 1/wᵢ − 1). For s = −2
with w₀ < 0 and w₁ < 0 this gives 1 < |e₃|² and |e₁| < 3 |e₃|.
[A signed law at a fold](Max/Hypotheses/PolyMax/Offplane/Three/Moment/Anti.lean)
has weights w₀ < 0 and w₁ < 0 of sum 1 and points c with E c = 0,
E c² = −1/3 and E |c|² = −1. With X, Y and m_jk as for the law at a
fold, √(3/2) X + i √3 Y carry a signed law with s = −2, and with
R + i I their product and R' + i I' their sum,
(5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂) equals
(4/27)(3R² + 3I² − RR' − II'), (m₃₀ − 6m₁₂)² + 4 (3m₂₁ − 2m₀₃)(m₂₁ − m₀₃)
equals (2/27)(4R² + 3I² + II'), and the expression of the law at a fold
with the sign of (2/3)(−4m₄₀ + 36m₂₂) reversed equals
(2/27)(24R² + 15I² + RR' − II' + R'² + 2I'² − 12). All three are
positive, since R'² + I'² = R² + I² + 8 and R² + I² > 1.

Outside the triangle the identity for ‖Ξ‖ keeps its form:
[at every point off the sites](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Sign.lean),
whatever the signs of the weights,
1 − ‖Ξ‖² = 4 A² λ₀λ₁λ₂ Π / (r₀² r₁² r₂²), with the power
Π = Σ λᵢ rᵢ², which is the sum over the pairs i < j of λᵢ λⱼ |pᵢ − pⱼ|².
For sites not on one line, ‖Ξ‖ > 1 where two weights λ₀, λ₁ are
negative, since Π < 0 there by the triangle inequality; and where λ₀ and
λ₁ are positive and λ₂ negative, ‖Ξ‖ < 1 if Π < 0 and ‖Ξ‖ > 1 if Π > 0.
[The far region](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Far.lean),
the parameters with λ₀ > 0, λ₁ > 0, λ₂ < 0 and Π < 0, is open, and for
sites not on one line and ρ < 1 its parameters with ‖Ξ‖ ≤ ρ form a
compact set: there 1 − ‖Ξ‖² ≤ 4 λ₀ λ₁, which keeps them away from the
sites, and (1 − ‖Ξ‖²) |A|³ r₀ r₁ is at most a constant of the sites
times r₂, which keeps them bounded.

The algebraic core of the local homeomorphism
[extends to signed laws](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Beyond.lean)
of size s ≠ 0, for a, b > 0 with |a² − b²| (|s|/2) |e₁| < (a² + b²) |e₃|.
For sites not on one line, at a parameter of the far region with
‖Ξ‖ ≤ 1/3 the numbers 1/(z − pᵢ), with weights λᵢ rᵢ²/Π,
move to a signed law of size −2 with two negative weights, for which
|e₁| < 3 |e₃|, and the inequality holds since |a² − b²| = (a² + b²) ‖Ξ‖.
So the derivative of Ξ is injective there and Ξ is a local
homeomorphism. For sites not on one line Ξ has
[at most one zero](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Zero.lean)
in the far region: at a zero the numbers √(−2Π)/(z − pᵢ) carry a signed
law of size −2, and the relations wᵢ (s + 2|zᵢ|²) = s and
Re(zᵢ conj zⱼ) = −s/2 make λ₀, λ₁ and −λ₂ proportional to the lengths
of the edges opposite sites 0, 1 and 2. With no connectedness of the
source,
[a covering](Max/Hypotheses/PolyMax/Offplane/Three/Covering.lean) over
a simply connected, locally path connected set A that has at most one
point over some point of A is injective on the preimage of A.

For sites not on one line,
[the lobe](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Lobe.lean), the
parameters of the far region with ‖Ξ‖ < 1/3, is open with compact
closure, its closure and frontier are the sets ‖Ξ‖ ≤ 1/3 and ‖Ξ‖ = 1/3
of the far region, and Ξ is injective on the closure: the covering
statement over the disc of radius 1/3 needs at most one point over 0, and Ξ has
at most one zero there. If the lobe is not empty, Ξ maps it onto the
open disc of radius 1/3, and its frontier is
[a smooth closed curve](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Loop.lean),
the parameter that Ξ takes to e^{iψ}/3, with nonzero velocity and
injective on [0, 2π). For three sites of space not on one line, at a
parameter with no weight zero and nonzero power, the fold of its charges
[is still](Max/Hypotheses/PolyMax/Offplane/Three/Disc/Charge.lean)
9/4 (1/9 − ‖Ξ‖²) divided by the squared power, so on the far region a
positive fold puts the parameter in the lobe.

[Beyond an edge](Max/Hypotheses/PolyMax/Offplane/Three/Triangle/Beyond.lean)
the mixed case takes the form of one sheet. At an equilibrium in the
plane of three sites not on one line whose weights have a nonzero sum W,
the barycentric weights are the Coulomb weights divided by W, and the
fold of the charges there is 9/4 W² (1/9 − ‖Ξ‖²), with no condition on
the power. For a positive charge at site 2 and negative ones at sites 0
and 1, an equilibrium with W ≤ 0 at which the second derivative of the
potential is negative on the plane has W < 0 and a positive fold, so its
parameter has λ₀, λ₁ > 0 > λ₂ and ‖Ξ‖ < 1/3, hence Π < 0: it lies in
the lobe, and the charges are a positive multiple of its charges. So
there is at most one such equilibrium if the map taking a parameter to
its charges 0 and 1 divided by its charge 2 is injective on the lobe.
[With that hypothesis](Max/Hypotheses/PolyMax/Offplane/Three/Mixed.lean)
for the sites relabelled so that the positive charge is at site 2, one
positive and two negative charges at sites not on one line, with every
equilibrium nondegenerate, have at most four equilibria; and if it holds
for every three sites not on one line, so do any three nonzero charges
at distinct sites with every equilibrium nondegenerate, the cases of
one sign needing nothing. The hypothesis holds for every three sites of
space not on one line, as the next paragraphs show.

[On the lobe](Max/Hypotheses/PolyMax/Offplane/Three/Lobe.lean) the
frame of the frontier is redone with a negative power. For three sites
of space not on one line, at a parameter of the far region where
Ξ = e^{iψ}/3, the numbers λᵢrᵢ²/Π with the numbers √(−Π) e^{iψ/2}/Pᵢ
are a signed law at a fold: weights 0 and 1 negative, of sum 1, mean 0,
second moment −1/3 and mean squared modulus −1. For sites not on one
line and a nonempty lobe this holds at the loop at every ψ. For such a law every real function g on
the three points is E g − (3/2) E[gX] X − 3 E[gY] Y. With the moments of
this law, A₁, A₂ and Δ as for the triangle, and for sites not on one
line, [the derivative of Ξ](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Orient.lean)
there along a vector of displacement √(−Π) e^{iψ/2} (d₁ + i d₂) is
−e^{iψ} (A₁d₁ + A₂d₂), and Im(conj(L a) L b) = (Δ/Π) Im(conj δ δ′) with
Δ > 0; as Π < 0, Im(conj(L a) L b) and Im(conj δ δ′) have opposite signs
or both vanish. For sites not on one
line and a nonempty lobe, the derivative of 1/9 − ‖Ξ‖² along the kernel
at the loop is (2/3)(6m₂₁ − 4m₀₃)/√(−Π), and
[its second derivative](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Second.lean)
along the kernel is
(2(6m₂₁ − 4m₀₃)² + 2(2m₃₀ − 8m₁₂)² − (2/3)(−4m₄₀ + 36m₂₂ + 24(m₂₁ + m₀₃)m₂₁))/Π;
[the velocity of the loop](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Tangent.lean)
has displacement √(−Π) e^{iψ/2} ((4m₀₃ − 6m₂₁) + i (6m₁₂ − m₃₀))/(3Δ),
and where 6m₂₁ = 4m₀₃ it is −√(−Π)/(3(2m₃₀ − 8m₁₂)) times the kernel.
For sites not on one line and a nonempty lobe,
[the inverse of Ξ](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Inverse.lean)
on the closure of the lobe is continuous on the closed disc of radius
1/3, so [Im(conj L₁ Lᵢ) < 0](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Inside.lean)
on the whole closure of the lobe, with L₁ and Lᵢ the derivatives of Ξ
along the vectors of displacement 1 and i, and the derivative of 1/9 − ‖Ξ‖² along
the kernel at the loop at ψ is R sin E with R > 0 and a continuous phase
E that gains 3π per turn.

For sites not on one line the map taking a parameter to its charges 0
and 1 divided by its charge 2 is
[twice continuously differentiable](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Kernel.lean)
on the far region, its derivative there kills a vector exactly when its
displacement δ satisfies δ + 3Ξ conj δ = 0, that derivative is not zero,
and near each point of the lobe the map agrees with a homeomorphism; for
a nonempty lobe its derivative kills the kernel at the loop. For sites
not on one line and charges e with e₂ = 0, not all 0,
[the field](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Turn.lean) at a
parameter of the far region is not zero, and if the image of the
derivative of the map is orthogonal to a vector n there, then
Re(conj G δ) = 0 for G the field of (n₂, −n₁, 0) and δ the displacement
of any vector that the derivative kills. For sites not on one
line and a nonempty lobe,
[where the tilt vanishes](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Cross.lean),
the tilt of charges e being Re(conj G · i e^{iψ/2}) with G their field at
the loop, its derivative is −T/(2Δ) times the cotilt Re(conj G · e^{iψ/2}),
with T > 0 and Δ > 0, so for each
n ≠ 0 at most one parameter of [0, 2π) has the image of the derivative
of the map at the loop orthogonal to n; and
[at most three parameters](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Cusp.lean)
of [0, 2π) are cusps, where the derivative of 1/9 − ‖Ξ‖² at the loop
kills the kernel; at each cusp, for each vector n, the combination of 1/9 − ‖Ξ‖² and
of n times the map with derivative zero there has a negative second
derivative along the kernel. These are the three hypotheses of the fold
theorem.

[The fold theorem applies](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Rim.lean)
beyond the edge: for three sites of space not on one line and a nonempty
lobe, the lobe, the map taking a parameter to its charges 0 and 1
divided by its charge 2, 1/9 − ‖Ξ‖², the loop and the kernel satisfy its
setting. So for every three sites of space not on one line
[that map is injective on the lobe](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Wide.lean),
and three nonzero charges at distinct sites of space, with every
equilibrium nondegenerate, have at most four equilibria, whatever their
signs.

For mixed signs [the count is exact](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Count.lean).
Take three charges at sites not on one line, one positive and two
negative, and call a crest an equilibrium whose weights have nonpositive
sum and at which the second derivative of the potential is negative on
the plane of the sites. With every equilibrium nondegenerate the number
of equilibria is twice the number of crests plus 2 when the total charge
is not zero, and twice the number of crests plus 1 when it is zero, and
there is at most one crest. So three nonzero charges of zero sum at
distinct sites of space, with every equilibrium nondegenerate, have at
most three equilibria.

[Degenerate equilibria](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Whole.lean)
need no separate treatment. For three sites of space not on one line and
nonzero charges, the equilibria are the points of the parameters with
nonzero weights at which
[the ratio](Max/Hypotheses/PolyMax/Offplane/Three/Lobe/Outer.lean)
(λ₀r₀³/(λ₂r₂³), λ₁r₁³/(λ₂r₂³)) takes the value (q₀/q₂, q₁/q₂). Where
‖Ξ‖ ≠ 1/3 the ratio is a local homeomorphism and the equilibria are
nondegenerate. For negative charges at sites 0 and 1 and a positive one at
site 2, to which relabelling the sites and negating the charges reduce
any mixed signs, the parameters over (q₀/q₂, q₁/q₂) with ‖Ξ‖ = 1/3 lie on
the frontier of the lobe, whose image has measure zero.
As for one sign, over a value that is the image of no frontier point the
exact count and one sheet leave at most three parameters outside the
lobe and at most one in it; over the image of a frontier point none lies
in the lobe, at most two lie on its frontier, and at most two outside,
since a third would give four outside over a nearby regular value. So
three nonzero charges at sites of space not on one line have at most four
equilibria, with no hypothesis on the equilibria.



The statements on levels, on nondegeneracy and on a negative second
derivative are also given for
[sites indexed from 0](Max/Hypotheses/PolyMax/Lone/Dual/Fin.lean), with
the centre at site 0, and for the set of equilibria of the challenge.
As [a first use](Max/Hypotheses/PolyMax/Lone/Dual/Single.lean), if the
new sites are not coplanar and every new charge but one is positive, at
most one equilibrium at the level C has weights of negative sum.

For any number of negative charges there is a description without a
count. Mark a set of sites, with every charge outside it nonnegative,
and give each marked site the constant minus half its weight at a point
z. Let the sites lie in a hyperplane of a real inner product space.
Then z is an equilibrium whose weights have nonpositive sum exactly
when z is not a site and
[minimizes the potential of the charges outside the set plus the sum over the marked sites of the constant times the squared distance](Max/Hypotheses/PolyMax/Lone/Hidden/Spring.lean)
among the points that are not sites outside the set. The charges of the
marked sites enter only through the constants. Let the charges outside
the set be positive. Two minimizers of one such function, for any
constants, are at equal distances from every site outside the set. In a
nontrivial finite-dimensional space, with no hyperplane assumed, such a
function with nonnegative constants, one of them positive, has a
minimizer among the points that are not sites outside the set. For
charges of any signs outside the set, at every point that is not a site
outside the set, the
function with the constants c t + d t′, for nonnegative c and d of sum
one, is at least c times the least value of the function with the
constants t plus d times that of the function with the constants t′, if
both are attained.

Two statements in the larger space are for charges of any signs. An
equilibrium of sites in a real inner product space whose weights have
nonpositive sum minimizes the potential among the points that are not
sites and are at its distances from all sites of negative charge. For
nonzero charges at sites of space that are not coplanar, embedded in a
finite-dimensional larger space, two equilibria of the embedded sites
whose weights have nonpositive sum, at equal distances from every site
of negative charge, are at one distance from every point of the
embedded space.

With two negative charges among positive ones the count of one
equilibrium per side fails.
[Five coplanar sites](Max/Hypotheses/PolyMax/Offplane/Twin/Peaks.lean),
not on one line, with two negative and three positive charges have two
distinct nondegenerate equilibria on one side of the plane. At each of
them the Hessian is negative on every nonzero direction parallel to the
plane and positive on some direction. The next statements give no
count; a count where the potential is negative follows them. With every
charge outside a set of marked sites nonnegative,
an equilibrium whose weights have nonpositive sum
[minimizes the potential](Max/Hypotheses/PolyMax/Offplane/Twin/Support.lean)
among the points that are not sites and are at its distance from every
marked site, and
[the Hessian there is nonnegative](Max/Hypotheses/PolyMax/Offplane/Twin/Form.lean)
on the directions orthogonal to the displacements from all marked
sites. Both statements hold
[for sites of any real inner product space](Max/Hypotheses/PolyMax/Lone/Hidden/Marked.lean),
with the Hessian replaced by three times the sum of the charges times
the squared inner products of the displacements with the direction,
over the fifth powers of the distances, minus the sum of the weights
times the squared norm of the direction. With every charge but two
nonnegative, if the Hessian at such an
equilibrium is negative on every combination of two given vectors with
coefficients not both zero, the potential there is positive. Let two
sites at distinct points carry negative charges, every other charge be
positive and the other sites not be on one line. Then two equilibria on
one side of a plane through all sites
[with the same center and the same strength](Max/Hypotheses/PolyMax/Offplane/Twin/Effective.lean)
are equal. The center is the mean of the two negative sites with their
weights at the equilibrium, and the strength is the sum of these two
weights times the cube of the distance from the equilibrium to the
center.

Where the potential is negative there is a count. Let two sites at
distinct points carry negative charges and every other charge be
positive. At sites of one plane that are not on one line,
[each side of the plane holds at most one equilibrium of negative potential](Max/Hypotheses/PolyMax/Offplane/Twin/Count/Shell.lean),
for any number of positive charges and with no assumption of
regularity. At sites that are not coplanar, at most one equilibrium has
weights of nonpositive sum and negative potential. The proof is the
shell argument for one negative charge, with the spheres about the
negative site replaced by the level sets of the ratio of the distances
to the two negative sites. For a marked set with every other charge
nonnegative, the potential at a point that is not a site, whose
distance to every marked site is μ times that of an equilibrium whose
weights have nonpositive sum, is
[at least (3μ² − 1)/(2μ³) times the potential at the equilibrium](Max/Hypotheses/PolyMax/Offplane/Twin/Count/Scale.lean).
So an equilibrium of that kind whose potential is not positive
minimizes the potential among the points that are not sites and have
its ratio. If the potential is negative, with weights of negative sum
or the equilibrium not coplanar with the sites,
[the Hessian is positive](Max/Hypotheses/PolyMax/Offplane/Twin/Count/Sphere.lean)
on the nonzero directions orthogonal to one vector and negative on some
direction, and the minimum principle excludes two such equilibria with
different ratios.

Let every site of positive charge be strictly inside the ball on the
two negative sites as a diameter: its displacements from the two sites
have negative inner product. Then every equilibrium whose weights have
zero sum has negative potential. So for sites of one plane that are not
on one line, each side of the plane holds at most one equilibrium, it
is nondegenerate, and at most two equilibria are not coplanar with the
sites, for any number of positive charges. For any number of negative
charges, if a level of a linear function has the sites of positive
charge strictly above it and no site of negative charge above it, and
some charge is positive, no equilibrium is off a plane through all the
sites.

In the plane the same argument counts the equilibria whose weights have
negative sum: at sites of one plane that are not on one line, with two
negative charges at distinct sites and every other charge positive,
[at most one equilibrium in the plane has weights of negative sum and negative potential](Max/Hypotheses/PolyMax/Offplane/Twin/Count/Plane.lean).

[Three nonzero charges at sites that are not on one line](Max/Hypotheses/PolyMax/Offplane/Three.lean)
have every equilibrium in the plane of the sites, with weights of
nonzero sum, and two vectors of nonzero charges with a common
equilibrium are proportional. With one negative charge, two positive charges and
positive sum, exactly one equilibrium has weights of nonpositive sum,
and it is nondegenerate;
with nonpositive sum there is none. With two negative charges and one
positive charge, at most one equilibrium has weights of nonpositive sum
and negative potential. Both statements are also given for the negated
charges. For two positive charges and one negative charge
they leave one class uncounted: the equilibria whose weights have
positive sum and whose potential is not positive.

[For sites on one sphere](Max/Hypotheses/PolyMax/Offplane/Twin/Count/Circum.lean),
of centre o and radius R, the potential at an equilibrium is the sum of
the weights times R² minus the squared distance to o. So where the
weights have negative sum the potential is negative exactly nearer to o
than R. For three charges at sites of such a sphere that are not on one
line, with two negative charges and one positive charge, at most one
equilibrium whose weights have nonpositive sum is nearer to o than R.
The same holds for four charges at sites of a sphere that are not
coplanar, two negative and two positive. Let one charge be positive and
every other charge be at most its negative, with at least two other
sites. Then the potential is negative at every point that is not a site
where the weights have nonpositive sum. Three such charges at sites
that are not on one line have at most one equilibrium whose weights
have nonpositive sum, and at most two equilibria.

For any charges at sites of one plane and a point x of the plane that is
not a site,
[the second derivative of the potential at x is negative on every nonzero direction of the plane](Max/Hypotheses/PolyMax/Offplane/Hessian.lean)
exactly when the weights at x have negative sum W and
9 Σ wᵢ wⱼ sin² γᵢⱼ > 2 W², the sum over the pairs of sites, with wᵢ the
weights at x and γᵢⱼ the angle at x between sites i and j. The point
need not be an equilibrium. The proof writes the second derivative in
an orthonormal frame of the plane as a quadratic form of trace W whose
determinant is the difference of the two sides.

For a C² function on a proper real normed space,
[Local.nondegenerate_iff](Max/Hypotheses/PolyMax/Local.lean) identifies a
local maximum with trivial Hessian kernel by the vanishing first derivative
and negative definite second derivative. The test applies in local coordinates
on a plane or a smooth section. The necessary direction needs no compactness.

For sites in a plane, mark two distinct sites with nonpositive charges.
Suppose at least one other site exists and every other site has positive
charge and lies strictly on the same side of the line through the marks.
[Side.crest_encard](Max/Hypotheses/PolyMax/Offplane/Side/Count.lean)
bounds by one the number of equilibria with nonpositive total weight
and negative definite Hessian on the plane. In particular, there is at
most one nondegenerate maximum of the potential restricted to the plane
away from the sites. The proof sweeps each positive charge onto the wall
perpendicular to the plane through the marked line. The
[swept potential](Max/Hypotheses/PolyMax/Offplane/Side/Sweep/Point.lean)
and its [first two directional derivatives](Max/Hypotheses/PolyMax/Offplane/Side/Sweep/Push.lean)
agree throughout the opposite open half-space. A
[three-atom inequality](Max/Hypotheses/PolyMax/Offplane/Side/Certificate.lean)
then yields tangent support in the two inverse distances. This result
allows arbitrarily many positive sites on the one strict side.

On the plane X = 0 set m equal to the number of distinct tⱼ².
[Parabola.folded_bound](Max/Hypotheses/PolyMax/Parabola/Fold/Count.lean)
gives at most m(m−1) isolated equilibria with Z ≠ 0, without
separation or magnitude assumptions. The monic quadratic in T² needs
to be positive only at the sampled values. For the two moment
equations [Projective.Quadratic.bound](Max/Hypotheses/PolyMax/Projective/Quadratic/Bound.lean)
gives at most m(m−1)/2 quadratics if some coefficient is nonzero.
When every aggregate charge vanishes, an isolated root of the
[remaining scalar equation](Max/Hypotheses/PolyMax/Parabola/Fold/Isolation.lean)
must also be stationary. This restores two rows for the count.

The [distance hull estimate](../docs/maxwell-distance-hull.typ)
on paper adds at most 2n−1 roots where X = Z = 0. It also counts
away from the strip |X| < δ(1+‖x‖²) with quantitative margins.
See the [planar estimates](POLYMAX_CHALLENGE.md#planar-sites-and-circle-contacts)
for conditions under which the bounds extend through the strip.
For both grid results below take reflected parameters in [−1,1].
The [symmetric grids](../docs/maxwell-symmetric-grid.typ) with gaps
comparable to 1/n admit a subexponential count for every choice of
unit signs. On grids without zero the
[opposite-pair case](../docs/maxwell-opposite-grid.typ) gives a
polynomial count of isolated roots even with arbitrary gaps bounded
below by a fixed inverse power of n, including the gap from zero.

For reflected parameters let Rᵢ be the evaluations of a monic quadratic
at the distinct squared parameters, with rᵢ² = Rᵢ. On a nonconstant arc
where Σ Aᵢ/rᵢ³ = 0 and Σ Dᵢ/rᵢ is constant, with all Aᵢ nonzero and
the Dᵢ real and not all zero, the [classification](../docs/maxwell-folded-curves.typ)
on paper forces a line and pairwise cancellation of both sums. It
characterizes identical vanishing of the first amplitude coefficient.
A small nonzero coefficient need not satisfy a useful lower bound
from this argument alone. The [approximation estimate](../docs/maxwell-folded-approximation.typ)
handles arcs admitting a sufficiently accurate algebraic approximation.
At a fixed angular gap, the [growing support result](../docs/maxwell-folded-amplitudes.typ)
gives a subexponential off-plane count for k ≤ (1−ε) log₂ n nonzero pair sums
at every allowed amplitude, with fixed 0 < ε < 1 and the stated margins.
At very small amplitudes [one-sided tests](../docs/maxwell-folded-residues.typ)
can handle dense support. For example, the tests require no additional
data at a two-level contact when one or two levels lie strictly between
the chosen levels. For [clusters of contacts](../docs/maxwell-folded-clusters.typ)
there are two subexponential bounds with restrictions on the unresolved
pairs. Theorem 3 gives a polynomial count at fixed quartet gap for
all even profiles at once under its close pairing and slope conditions.
A [cube count](../docs/maxwell-folded-cubes.typ) on triples of contact
data and a [test on nonreal cube roots](../docs/maxwell-folded-range.typ)
give bounds throughout 0 < σ ≤ 1. The latter estimate needs one
strong node per level and charges separately for long runs of weak
nodes. It allows the other charge in each pair to vanish.

For [tight triples of levels](../docs/maxwell-parabolic-triples.typ),
the polynomial estimate allows all charge signs at arbitrary pair-sum
amplitudes under the quartet, separation and individual charge margins.
The basic example has levels cᵢ + n^(−B){0,1/3,1}. The
[projective test](../docs/maxwell-reversed-triples.typ) also handles
midpoint triples of sufficiently different widths. There are estimates
for [sparse](../docs/maxwell-sparse-reversals.typ) and
[dense](../docs/maxwell-dense-reversals.typ) families of exact matches.
See the [ledger](POLYMAX_CHALLENGE.md#planar-sites-and-circle-contacts)
for their different costs and assumptions.

On a single [cyclic grid](../docs/maxwell-cyclic-levels.typ) a sign
test on the odd strengths permits arbitrary even parts in range.
For [arithmetic grids](../docs/maxwell-arithmetic-levels.typ) in a
fractional linear coordinate there is no restriction on odd signs.
The [local sign argument](../docs/maxwell-local-signs.typ) gives
exp(O(√n (log n)^(3/2))) with fixed relative tolerances on spacings
and odd magnitudes at the indicated margins. It gives a polynomial
when the normalized even magnitudes |μₗ| in (2) there reach 99.9%
of their maximum with bounded gaps. The [varying profile estimate](../docs/maxwell-smooth-levels.typ)
allows polynomial variation of the gaps and odd magnitudes under
its local ratio and growth tests. At zero even amplitude count
isolated roots only.

A [continuation around two neighboring levels](../docs/maxwell-parabolic-loop.typ)
allows arbitrary departures from cancellation at the prescribed
strengths. It gives a polynomial count under the clustered level
hypotheses there. A separate [cycle criterion](../docs/maxwell-line-blocks.typ)
treats collinearities and circle incidences together. For
[inversion pairs on two lines](../docs/maxwell-inversion-grid.typ)
a local loop can handle quadratically many four-site circles
with positive power at the intersection.

## Equilibria on a rational curve

[Curve](Max/Hypotheses/PolyMax/Curve.lean) bounds the number of
distinct physical equilibria isolated relative to the image of a
rational parametrization of degree at most d by
max(1, N + 2d(N³ + 2N²)). Polynomial paths are a special case.
Repeated parameters and constant charts are allowed. The count
excludes poles of the chart and of the physical field.

[Power](Max/Hypotheses/PolyMax/Curve/Power.lean) treats sums of
N terms, each a polynomial times a real power of a positive polynomial.
Both polynomials in each term have degree at most d.
On a positive interval either the sum vanishes throughout or it has
at most N + d(N³ + N²) distinct zeros. [Bound](Max/Hypotheses/PolyMax/Curve/Bound.lean)
counts via interpolation of jets, choosing the next column only when
it increases rank. No independence assumption on the full list is needed.

On a compact complex curve, [the packet estimate](../docs/maxwell-packet-curves.typ)
on paper counts isolated zeros with multiplicity of a sum of meromorphic
coefficients times products of square roots. One open half-plane through
zero is specified per radical. The bound is polynomial in the genus,
the degrees and the number of terms. It gives O(N⁵) on the conic of
two simultaneous Coulomb contacts for the remaining scalar equation.
The [angular area bound](../docs/maxwell-packet-area.typ) controls two
rational arguments on a scalar radical curve in a surface, without any
depth cutoff. For a [linear first row](../docs/maxwell-nested-packets.typ)
on a multiquadratic graph the cost of freeing m radicals can be kept to
2ᵐ times a polynomial under the degree conditions there.

Normalize nonzero strengths by |q₁| = maxᵢ |qᵢ| = 1.
The [polar curve](../docs/maxwell-polar-area.typ)
through all physical equilibria uses two fixed linear combinations of
the six inverted field components H. With the four-column margin exp(−L)
above, each packet has area at most exp(O(L)) in ‖H‖ ≤ 2 and exit flux
at most exp(O(L)) on any regular level ‖H‖ = r with 1 < r < 2. The
[grouping argument](../docs/maxwell-clouds.typ) gives **(2−ε)ⁿ** for
large n at L ≤ A log(n+2), with ε > 0 depending on A. There is no
strength margin. The [exit examples](../docs/maxwell-polar-entropy.typ)
show why the fraction of labels recovered matters.

The [Green domain estimate](../docs/maxwell-green-charts.typ) puts
many physical starts in one small chart if the count is large.
[Sweeping the starts](../docs/maxwell-exit-exceptions.typ) bounds
the combined radii of the exceptional sets where even a single
packet can have large exit probability. The packet may vary with
the launch. A [pair test](../docs/maxwell-pair-rank.typ) shows
that two independent exits must often give large determinants
for many pairs of squared distance ratios. If the high component
reaches nearly the lower scale of motion, [crossing a shell](../docs/maxwell-shell-axes.typ)
forces many nearly parallel real site chords.
One [successful jet test](../docs/maxwell-green-jets.typ) anywhere
on the closure of the corresponding high Green component would
instead force small diameter. On sufficiently large components
failure throughout gives small derivatives at the real starts for
real charges. With positive charges these yield
[dispersed weights](../docs/maxwell-positive-moments.typ)
for controlling the signs, even at widely different scales.
At very small field levels, [directed edges](../docs/maxwell-contact-transfers.typ)
constrain transfers between weak contacts. It suffices to count
[direct outgoing neighbors](../docs/maxwell-fixed-marker.typ).
For arbitrary strength depths the sufficient outdegree in the
ledger is o(n/log¹⁰ n). The [polynomial windows](../docs/maxwell-polynomial-window.typ)
improve this to o(n/log⁹ n), allow that many vertex deletions and
use polynomial depth cutoffs on both endpoints.
With polynomial log strength depths one can further restrict to
[trapped pairs accessible from one start](../docs/maxwell-pair-escape.typ),
using a [winding estimate](../docs/maxwell-pair-windings.typ).
One can [omit both charges](../docs/maxwell-pair-omission.typ) in
a contact test at a common squared potential. The
[transverse tests](../docs/maxwell-contact-jets.typ) would also
have to fail at quadratically many separated contacts if the
count grew exponentially. With arbitrary strength depths,
[clearance on the cone](../docs/maxwell-cone-clearance.typ) and
[ascent with two small distances](../docs/maxwell-pair-ascent.typ)
give a [corresponding result](../docs/maxwell-marker-promotion.typ)
with Ω(n²/log¹⁸ n) witnesses. The [boundary estimate](../docs/maxwell-pair-jensen.typ)
controls the sum of normalized log distances on large connected
sets at high Green levels, including with arbitrary charge ratios.
A [coefficient bound on a graph](../docs/maxwell-null-graph.typ)
controls the field near one active pole. Together with the
boundary estimate it gives [uniform suppression](../docs/maxwell-active-minors.typ)
of the field terms of very weak charges on large connected sets
at high Green levels. A [more precise estimate](../docs/maxwell-deep-suppression.typ)
allows removing all charges of magnitude at most exp(−n log²⁰⁰⁰(n+2))
while keeping the remaining field norm ≤ exp(−n log¹⁰⁰(n+2)).
The [normal coefficient test](../docs/maxwell-visible-activity.typ)
recovers the depth from the field on a cone. Where recovery is unavailable,
a [three-dimensional test](../docs/maxwell-normal-wall.typ)
can keep one depth near its maximum with additional bounds on the
other depths. Neither estimate counts all the resulting signs.
In the graph test both charges are omitted. Only the tests at a
possible third label change for very large depths.
[Scaling by the local exterior field](../docs/maxwell-relative-contacts.typ)
keeps the same order of witnesses while testing every contact
label and more of the exterior signs. This excludes the displayed
contacts of a [flat signed example](../docs/maxwell-flat-exchange.typ)
where even complete graphs can pass the earlier static tests.
With polynomial depths such growth would force [large covering degree](../docs/maxwell-angular-degree.typ)
on one angular component at each of a linear number of weak sites.
It would also force [linear entropy](../docs/maxwell-angular-area.typ)
in the signs on successful exits averaged over launch radii.
The [harmonic constraint example](../docs/maxwell-reserve-obstruction.typ)
reproduces this entropy even with positive starting signs and the
radial differential, but fails the angular stationarity test.
A [nested example](../docs/maxwell-nested-exchange.typ) has real
marks, many Green levels and a harmonic wall near its maximum.
The field equations exclude all but O(n) of its marks.
On a [single analytic disk](../docs/maxwell-disk-exchange.typ)
genuine distance ratios can give at least (1−ε)n bits of sign
min-entropy for any fixed 0 < ε < 1/2 without the field constraint.
In a chart near the null cone of a small cloud, [successive angular tests](../docs/maxwell-angular-blocks.typ)
control visits and signs. The [normalization](../docs/maxwell-angular-normalization.typ)
uses the four-column margin to remove two distribution tests.
[Following moving zeros](../docs/maxwell-angular-clusters.typ) permits
even coinciding original directions under a separation condition
on the corrected positions. Two simultaneous
[collisions](../docs/maxwell-angular-rigidity.typ) to sufficiently
high precision force small angular diameter throughout the path
when the field is small.

For [two active weak charges](../docs/maxwell-active-shells.typ)
one can retain both contacts with high probability and recover
short exit lists even with arbitrarily small strengths. For
[one active charge](../docs/maxwell-active-pivot.typ), sufficiently
spread launches relative to the scale of the motion suffice to
find one with a short exit list. The two-charge argument gives
a subexponential count at polynomially bounded positions under
two tests on the exterior field. A [directional estimate](../docs/maxwell-directional-ratios.typ)
also treats components approximated by a rational parametrization
of fixed degree at sublinear log site margins.

At log scale h ≥ L the [local packing estimate](../docs/maxwell-local-packing.typ)
obtains nearby exact zeros of two field rows from log precision
O(nh). The [ambient version](../docs/maxwell-ambient-packing.typ)
keeps the same cost through arbitrarily deep contacts by including
up to three roots and their field terms as coordinates after
removing zero-strength labels. A [single projection](../docs/maxwell-uniform-fibers.typ)
works with high probability at every center and all finer scales of
one chart. It uses both position and the individual lifted terms.
A triple contact can defeat projection by position alone.
With three upper bounds on
concentric balls, a [quadratic jet test](../docs/maxwell-balanced-jets.typ)
instead gives separation in a fixed transverse plane and local
polynomial models of the qualifying centers. The
[sign test](../docs/maxwell-jet-windows.typ) transfers directions
of all roots, including those omitted in the field computation.
At most exp(o(n)) physical marks can satisfy the three bounds
throughout their component with a matching lower bound at the
mark, under the clearance and level costs given in the ledger.

The [distance argument](../docs/maxwell-distance-priority.typ)
controls signs in harmonic measure near a polynomial degree curve
with enough precision relative to its local fiber size. The
[area estimate](../docs/maxwell-model-area.typ) permits much higher
degree if there is a holomorphic choice of approximating point
on a finite cover of a whole component. A [scalar potential level](../docs/maxwell-scalar-levels.typ)
supplies a curve for the distance argument in a fixed chart near
one small distance. This requires a nonnegligible exterior moment in that chart. It
leaves the number of chart changes open.

For a nonzero [real homogeneous harmonic polynomial](../docs/maxwell-null-gradient.typ)
of degree at least two, normalization on the real sphere gives
quantitative separation from a common zero with the bilinear
square of its gradient near a suitable plane on the complex unit
sphere. There are finite projections for [small levels](../docs/maxwell-harmonic-levels.typ)
of a series of real homogeneous harmonic polynomials. A separate
[test on short null lines](../docs/maxwell-null-lines.typ) permits
complex coefficients without a prescribed leading term. For the concentrated cloud count
one verifies the latter test by [grouping poles](../docs/maxwell-grouped-poles.typ)
with positive real parts of the residues.

For positive exterior charges one can test the [limiting counting support](../docs/maxwell-moment-pressure.typ)
or the [rank of the limiting pressure](../docs/maxwell-pressure-rank.typ).
New tests apply to [separating surfaces](../docs/maxwell-surface-pressure.typ)
and [exterior balls](../docs/maxwell-tilted-pressure.typ).
[Counting at relative scales](../docs/maxwell-radial-pressure.typ)
can detect a moment even if the normalized mass tends to zero
on each fixed annulus. With radial tightness one can also
[discard thin sets](../docs/maxwell-thin-pressure.typ) in
the limiting counts, including [sets of dimension below one](../docs/maxwell-trace-pressure.typ).
An [endpoint example](../docs/maxwell-trace-endpoint.typ) shows the
limit of that argument for one planar projection.
The [transverse coupling](../docs/maxwell-axial-tube.typ) for
positive masses in tubes of radius C/n extends to
[all axial counts](../docs/maxwell-axial-contact.typ) under a
lower bound at one label away from zero.
[Shearing the transverse positions](../docs/maxwell-shear-entropy.typ)
permits tube widths h with 1 ≤ nh = n^o(1) under the same
one-label hypothesis. At log precision at least c′ n log(n+2)
the [fixed power estimate](../docs/maxwell-shear-transfer.typ)
allows h = C n^(−1+α) with a fixed α > 0 for scalar transport
under the stated normalization and chart bounds. The power
depends on c′ and the tube data. A
[transverse count condition](../docs/maxwell-transverse-width.typ)
allows widths o(1/√n). The
[separation argument](../docs/maxwell-axial-jets.typ) permits
other tubes with axes approaching the selected one. A slab version
excludes singular projected count limits under moment cancellation.
A [signed construction](../docs/maxwell-signed-centers.typ) defeats
the moment hypothesis at linearly many centers on one array.

A [connected example](../docs/maxwell-connected-transfers.typ)
reaches exponentially many sheets from a physical start. A separate
[annulus](../docs/maxwell-trapped-pair.typ) has zero probability of
field exit before either contact is lost. The
[cone estimate](../docs/maxwell-cone-capacity.typ) confines motion
on one exact contact at much higher precision. The
[near-cone theorem](../docs/maxwell-deep-cone.typ) removes the
strength margin at inverse polynomial site margins and controls
individual contributions on large Green components. For
[small contributions](../docs/maxwell-dormant-distances.typ)
one can also control the distances through a range of depths
and compare Taylor coefficients after truncation. With a
[second distance](../docs/maxwell-dormant-witnesses.typ) one can
find a common missing radius even as the retained charges change.
A separate [active contact test](../docs/maxwell-active-cone.typ) excludes
appreciable contributions at a much lower depth threshold.
[Displaced stationary points](../docs/maxwell-active-witnesses.typ)
reduce this threshold to a polynomial in the site count.
The [radial quantile estimate](../docs/maxwell-radial-quantiles.typ)
forces excursions close to a complex null cone from most physical
starts at an exponential count, with few disagreements between
adjacent signs in the prescribed order at each point along
the way. See the
[ledger](POLYMAX_CHALLENGE.md#what-would-suffice-for-subexponential-growth)
for hypotheses and obstructions.

When two rows of the field itself define the curve, the
[Wronskian denominator obstruction](../docs/maxwell-wronskian-denominators.typ)
applies even after cancelling a common tangent speed. For generic sites,
after solving for the pivot amplitudes, a polynomial degree budget per
parity term in the final Rolle comparison can require 2ᴺ/N^C denominator
parities. This concerns representation on a family with varying strengths.
It gives no lower bound for the number of equilibria.

[Energy.Line](Max/Hypotheses/PolyMax/Energy/Line.lean) applies the
same method to scalar projections of the logarithmic gradient L.
On a chart interval off poles and field zeros a projection is identically
at the chosen level or hits it at most N² + 6d(N⁶+N⁴) times. On any
line its arctangent has variation at most 25πN⁶ on the **whole**
admissible set, including jumps across gaps.

[Discriminant](Max/Hypotheses/PolyMax/Discriminant.lean) counts
parameters where det DF vanishes off the sites. For nonzero total
charge the [critical set is compact](Max/Hypotheses/PolyMax/Discriminant/Far.lean).
Every nonconstant polynomial path of degree at most d meets it at
most N³ + 6d(N⁹+N⁶) + 2dN⁴ times. The same bound holds for a rational
path with a nowhere-zero denominator if a numerator has higher degree.
If the chart visits a site, [the pole limit](Max/Hypotheses/PolyMax/Discriminant/ThroughSite.lean)
suffices even at zero total charge. Distinct sites and nonzero strengths
are required for these conclusions. Punctures and identically critical
arcs are handled separately in [Paths](Max/Hypotheses/PolyMax/Discriminant/Paths.lean).

## Equilibria on polynomial and rational paths

For N ≥ 1 distinct sites carrying positive charges in a real inner product
space, any nonconstant polynomial path of degree at most m has at most
2(N+1)(12(N+1)²m+1) distinct equilibrium parameters. The path may
pass through sites between counted points. No derivative condition
is imposed on an equilibrium.

[Slice](Max/Hypotheses/PolyMax/Slice.lean) proves
the scalar estimate `oscillation`. A sum of N terms Pᵢ Dᵢ^bᵢ, for real
exponents, everywhere positive polynomial bases and polynomials of
degree at most d, is identically zero or has at most N(6N²d+1) distinct
real zeros. Recomputing the differential operator at each elimination
step keeps its degree polynomial. See also the [Wronskian approach to
the real τ-conjecture](https://arxiv.org/abs/1205.1015).

[SliceField](Max/Hypotheses/PolyMax/SliceField.lean)
regularizes the squared distances and uses two nearby levels so that
tangencies count. For distinct sites with nonzero signed charges, `rational_bound`
requires a continuous path, a nowhere-zero common denominator,
degree bounds on the cleared projections and squared distances, and
one parameter outside the equilibrium set. For positive charges,
`polynomial_bound` uses convex hull confinement and `cover_bound`
sums over a finite polynomial cover, allowing intersections.
For straight lines, [Oliveira’s Theorem 2](https://arxiv.org/pdf/2609.00336#page=2)
gives a sharper 2N−1 bound for each field component that is nonzero
somewhere on the line. The [ray argument](../docs/maxwell-rays.typ)
uses this theorem to obtain a weighted quadratic count on paper
for positive charges, including roots whose derivative has a kernel
but is nonzero.

## Directional growth

[Doubling](Max/Hypotheses/PolyMax/Doubling.lean) controls the tails of
[normalized null contractions](Max/Hypotheses/PolyMax/Doubling/Moments.lean)
by a finite initial segment, even with signed charges and coincident
projected nodes. Take a null direction with unit real part and t > 0.
For sites at distance ≥ 8t the order-k derivative contraction is
multiplied by `t^k / (2k−1)!!`, using the empty product at k = 0. A
[recurrence](Max/Hypotheses/PolyMax/Doubling/Recurrence.lean) of order N
suffices for the potential and order 2N for each field component. For a
[shell](Max/Hypotheses/PolyMax/Doubling/Shell.lean), the inner sites are at
distance ≤ t/8 and two radii separate the inner and outer expansions.

[Angular](Max/Hypotheses/PolyMax/Angular.lean) proves physical doubling.
For r > 0 with sites at least 4r from the center, a bound on a component
or on the norm of the field on the open r-ball propagates to the
closed 2r-ball with factor 2^(132N). Arbitrary signed strengths and
coincident sites are allowed. [Circular averaging](Max/Hypotheses/PolyMax/Angular/Expansion.lean)
recovers a physical component. [Interpolation](Max/Hypotheses/PolyMax/Angular/Extraction.lean)
and [tail absorption](Max/Hypotheses/PolyMax/Angular/Bridge.lean)
give the reverse estimate on the initial moments.

## Integer inputs

[Discrete](Max/Hypotheses/PolyMax/Discrete.lean) proves
`isolated_iff_integer` for every proposed bound. The
[integer problem](Max/Hypotheses/PolyMax/Discrete/Basic.lean) counts
regular real roots of systems with integer sites and strengths.
[Persistence](Max/Hypotheses/PolyMax/Persistence.lean) continues any
finite family of regular roots under small changes to all parameters.
After any sufficiently large common integer dilation,
[rounding](Max/Hypotheses/PolyMax/Discrete/Rounding.lean) every parameter
down preserves strength signs and retains at least that many regular roots
by [homogeneity](Max/Hypotheses/PolyMax/Discrete/Dilation.lean).
Apply one-site regularization before rounding an isolated count.
Rounding alone gives no uniform bit bound on the witnesses.

The separate [height theorem](Max/Hypotheses/PolyMax/Challenge/Height.lean)
attains the maximum with all integer coordinates and strengths of
absolute value at most 2^(2^(500 N²)). The
[decision procedure](Max/Hypotheses/PolyMax/Challenge/Decision.lean)
computes this maximum in principle for each positive N.

## Rational certificates for real roots

[Witness.sound](Max/Hypotheses/PolyMax/Witness/Sound.lean) turns
passing, pairwise separated [rational boxes](Max/Hypotheses/PolyMax/Witness/Test.lean)
into distinct regular equilibria for integer input data. Each box
uses the same [coordinates](Max/Hypotheses/PolyMax/Lift/Coordinates.lean)
as the isolated-root count. The [degree-four system](Max/Hypotheses/PolyMax/Witness/System.lean)
preserves [physical regularity](Max/Hypotheses/PolyMax/Witness/Physical.lean)
on the positive inverse-distance branch.

The finite test bounds the Newton correction and the defect of a proposed
left inverse. [Polarization](Max/Hypotheses/PolyMax/Witness/Polar.lean)
makes each position slot affine, and the
[diagonal](Max/Hypotheses/PolyMax/Witness/Diagonal.lean) is the derivative.
In dimension D = N+3, [2D axis probes](Max/Hypotheses/PolyMax/Witness/Probes.lean)
enclose the unit cube. [Four independent probe choices](Max/Hypotheses/PolyMax/Witness/Bound.lean)
bound the defect throughout a box, using (2D)⁴ vector tests.
[Contraction](Max/Hypotheses/PolyMax/Witness/Contraction.lean) then
gives a unique lifted root in the closed box, strictly inside it.

[Witness](Max/Hypotheses/PolyMax/Witness.lean) proves the converse.
[Exact inverse matrices](Max/Hypotheses/PolyMax/Witness/Exact.lean) at
regular roots pass with strict margins at small positive radii.
[Stability](Max/Hypotheses/PolyMax/Witness/Stability.lean) allows
[simultaneous rational approximation](Max/Hypotheses/PolyMax/Witness/Complete.lean).
Thus `isolated_iff_certificate` makes any bound B equivalent to excluding
[finite certificates](Max/Hypotheses/PolyMax/Witness/Basic.lean)
for B(N)+1 roots. Each test is decidable. Searching all certificates
has no given stopping time when the bound holds.

[Five](Max/Hypotheses/PolyMax/Five.lean) proves `Five.twenty_four`.
The example, adapted from the [five-charge paper](https://arxiv.org/abs/2607.27197),
places strength 243 at each permutation of (8,−4,−4) and strength 1
at each of ±(1,1,1). These sites have at least 24 regular roots,
so `Five.not_classical_bound` refutes (N−1)². With any one chosen site
allowed to move arbitrarily little, `Five.nearby_all_regular` also
ensures regularity of every root. The
[integer and dyadic data](Max/Hypotheses/PolyMax/Five/Data.lean)
come with a [kernel check](Max/Hypotheses/PolyMax/Five/Verification.lean).
The [central test](Max/Hypotheses/PolyMax/Witness/Fast.lean) uses only
2D derivative probes and a cubic variation bound. The
[certificate note](../docs/maxwell-certificates.typ) gives the construction,
correctness argument and limits.

## Spherical lower bounds

[Realization](Max/Hypotheses/PolyMax/Realization.lean) turns the
nested harmonic polynomial into regular physical clusters of
K = D(D−1)(D−2)/3 equilibria for D ≥ 3. For positive strengths, take at least
the smaller of (D+1)² and 4⌊D/4⌋(⌊D/2⌋+1)+4(D+1) sites. The selected
cluster fits in an arbitrarily small ball. The index gives a global
lower bound of N−1+K for even D and N−1+K+D−1 for odd D. Rational sites and
strengths, with all roots regular, are available for any prescribed ball
about the origin.

For signed strengths, N ≥ 4D sites suffice for two simultaneous
clusters, one arbitrarily close to the origin and one arbitrarily far
away. The rational sites may be fixed on two arbitrarily short arcs
of perpendicular unit circles. Only strengths vary with the requested
scales. Both signs occur, the total charge is nonzero, and every
equilibrium is regular. See [Examples](Max/Hypotheses/PolyMax/Realization/Examples.lean).

For any rational 0 < a < 1, [shared poles](Max/Hypotheses/PolyMax/Realization/Tight.lean)
and [phase-matched interpolation](Max/Hypotheses/PolyMax/Realization/Tight/Interpolation.lean)
let N ≥ 4D−4 suffice for clusters around a and 1/a on the same axis.
Here the sites may depend on a. They still lie on the two unit circles.

[Bounds](Max/Hypotheses/PolyMax/Realization/Bounds.lean) gives exact
integer certificate existence on a common sphere, including at least
331 roots for 92 positive sites and 9,200 for 96 signed sites.
Any isolated bound satisfies (N−3)³ ≤ 96B(N) + 16N for N ≥ 3. Each
polynomial bound on either isolated roots or the smaller orientation
class must have degree at least three. No upper bound on certificate
precision follows.

[Unit charges](Max/Hypotheses/PolyMax/Realization/Unit.lean) fix
the signs before choosing the scales. For even N ≥ 4D+4 and any
b < 1 the distinct rational unit sites may all lie in the cap y > b.
The two K-point clusters lie on opposite sides of the sphere in any
prescribed ball about its north pole. The sites lie on two perpendicular
meridians. Total charge is zero, the dipole is nonzero and all equilibria
are regular. With even N ≥ 4D+8 one may instead put one cluster near
the origin and the other arbitrarily far away.

For N = 8k+8, k ≥ 1, the [unit certificate](Max/Hypotheses/PolyMax/Realization/Unit/Certificate.lean)
gives at least ((8k)³ + 32(8k))/96 roots. The index accounts for roots
beyond the two selected lists. In particular `unit_120` gives
at least 14,672. The sites scale to integer coordinates without changing
the charges. This proves existence of the boxes. Only the five-site
example above supplies a complete list of checked boxes.

## Occupancy of a single component

The [finite precision argument](../docs/maxwell-resolution.typ) on
paper starts from a globally regular integer maximizer of bounded
height. At its terminal precision the [branching argument](../docs/maxwell-branching.typ)
gives exactly one zero per component and star-shapedness about it.
Splitting one charge of an n-site maximizer can realize M(n)+1
occupied children in a single precision doubling. A succession of
such splits rules out a uniform sublinear cost for equal shares, even
on collinear inputs. Both results are on paper. For the remaining
growth question see the [challenge guide](POLYMAX_CHALLENGE.md).

[Occupancy](Max/Hypotheses/PolyMax/Occupancy.lean) proves
`regular_iff_occupancy`. For every strictly positive threshold schedule
τ(N), a polynomial bound on the number of regular equilibria in one
component of ‖F‖ < τ r S is equivalent to a polynomial bound on all
regular equilibria. Other roots may be singular. The fixed-exponent
version is `regular_power_iff_occupancy`. More generally,
`OccupancyBound.regular` gives B(N+4) from any component bound B(N).

[Reduction](Max/Hypotheses/PolyMax/Reduction.lean) connects the finite
tests to the cardinality of the whole isolated locus. For every proposed
bound B, `isolated_iff_regular` proves `IsolatedBound B ↔ RegularBound B`.
Hence `polynomial_iff_occupancy` and `isolated_power_iff_occupancy`
apply to the full signed problem for every positive threshold schedule.
`OccupancyBound.isolated` transfers B(N) to B(N+4). The root count
inside a single component remains open.

The [tetrahedron](Max/Hypotheses/PolyMax/Tetrahedron.lean) has zero
field and zero field derivative at its center. Four distant positive
charges [cover a compact set](Max/Hypotheses/PolyMax/Mask.lean) in
the low-field region. `Tetrahedron.one_component` preserves the old
sites and strengths and continues the selected regular roots.

There is also a construction using only a single unit circle.
[Interpolation](Max/Hypotheses/PolyMax/Cluster.lean) prescribes small axial
field values and slopes along any fixed direction in data space.
[The physical realization](Max/Hypotheses/PolyMax/ClusterField.lean)
places regular roots at m prescribed distinct points of one open radius
with at most 4m+2 positive charges of total mass one. For m ≥ 1 and
points strictly within radius r ≤ 1/2 with 512r < τ, [the entire ball](Max/Hypotheses/PolyMax/ClusterSegment.lean)
lies in a single component. All site distances on the ball lie in [1/2,3/2].

In [Positive refinement trees](../docs/maxwell-positive-trees.typ),
contract every single-child edge of the retained tree in one component
through the final scheduled split. The resulting tree can be any
ordered rooted tree with m leaves and at least two children per
internal node, for sufficiently large m and split levels as in (1).
Only positive strengths vary on 2m+4 fixed sites carried by one
rational curve. The paper proof controls the transverse derivative,
divides the axial field by a prescribed polynomial, and rounds on a
grid avoiding singular equilibria.

The [sphere interpolation argument](../docs/maxwell-interpolation.typ)
prescribes zero gradients and small invertible trace-free Hessians at
m arbitrary distinct targets inside the unit ball, using 8m+1 fixed
sites on its boundary. With positive strengths of unit total mass this
site count is optimal for independent control of all gradients and
trace-free Hessians in a neighborhood of zero. This generalization
is on paper.

## Counting isolated equilibria and perturbing positive strengths

[Lift](Max/Hypotheses/PolyMax/Lift.lean) proves
`isolated_equilibria_finite` for arbitrary real charges in three dimensions.
At most 8^(N+3) isolated equilibria can occur, even alongside equilibrium
curves. This exponential bound uses one inverse distance per site and
a degree-eight sum of squares. Positivity of the inverse distances
selects the physical branch locally. For distinct sites and nonzero
strengths take the smallest of the three upper bounds in the
[challenge guide](POLYMAX_CHALLENGE.md).

The [reference sign argument](../docs/maxwell-reference-signs.typ)
removes the logarithm from the [earlier concentration estimate](Max/Hypotheses/PolyMax/Challenge/Concentration.lean).
[Pack the sites](Max/Hypotheses/PolyMax/Sheet/Packing.lean) to choose
a fixed number of large test blocks. Each positive root passes an
[agreement test](Max/Hypotheses/PolyMax/Sheet/Reference.lean) on some
block. [Monic coordinates](Max/Hypotheses/PolyMax/Sheet/Monic.lean)
keep the degree in the tested ratios bounded independently of N.
The [rank computation](Max/Hypotheses/PolyMax/Bidegree/Truncated/Sharp.lean)
pays for excess spatial degree only when the available ratio degree
runs out. [Count the positive roots](Max/Hypotheses/PolyMax/Sheet/Reference/Count.lean)
and apply [squareRoot_isolated](Max/Hypotheses/PolyMax/Challenge/Concentration/SquareRoot.lean)
for the unrestricted bound. A [paper example](../docs/maxwell-window-limit.typ)
attains this order for general signed tests, with different force equations.

[One radical per cloud](../docs/maxwell-coherent-clouds.typ) gives a
paper bound outside tight groups of sites. It depends on the number
of centers and uses the net charge and dipole at each center,
with quantitative margins on the centers and active directions.
For groups of size at most two the argument also counts the
interiors, including pairs with exactly zero net charge.

The [smoothed estimate](../docs/maxwell-smoothed.typ) fixes distinct
sites and positive strengths and multiplies the strengths independently
by uniform samples from [1,1+ε] with 0 < ε ≤ 1. The expected count is
O(N(1+log(N/ε))³). The [finite grid argument](../docs/maxwell-grid.typ)
retains this order for the isolated count using 9N+60 random bits per
strength. Both smoothing arguments are on paper. Lean supplies the
absolute isolated count and the [projection bound](Max/Hypotheses/PolyMax/Projection.lean)
for compact [isolating regions](Max/Hypotheses/PolyMax/Regions.lean).

## Relative perturbations of signed charges

The [signed argument](../docs/maxwell-graph.typ) gives the same
O(N(1+log(N/ε))³) expected count of isolated equilibria for distinct
sites and nonzero strengths of arbitrary sign. It solves the field
equations for at most three multipliers in each chart. Bounded rational
coordinates allow large derivatives, since it is the integral of the
absolute Jacobian that enters the count. Lean checks the [regular fiber
bound](Max/Hypotheses/PolyMax/Fiber.lean) used in that
integration. The integration and probability estimates are on paper.

The [signed grid transfer](../docs/maxwell-signed-grid.typ) bounds the
difference in probability of any event determined by the isolated
count by 2N·18^(N+10)/M for M equally spaced midpoint choices per site.
A shorter grid with O(1+log(N/(εδ))) bits per site suffices to bound
the count by O(N(1+log(N/(εδ)))³) with probability at least 1−δ.
The proof allows off-axis circles of zeros for collinear signed sites.

The [one-parameter estimate](../docs/maxwell-strength-lines.typ)
on paper gives one list of O(N) rational directions for all inputs.
For each array, at least three quarters of the directions u give
the following bound simultaneously for every integer m ≥ C log N.
On multiplying the charges by 1+s uᵢ with −1 ≤ s ≤ 1, the count can
exceed C N m³ only on a union of C N m³ intervals of length exp(−c m).
For qᵢ(bᵢ(s)+h(s)uᵢ) with real polynomials of degree at most D ≥ 1
and absolute value at most one on [−1,1], use a list of O(ND)
directions and m ≥ C log(ND). The conclusion for at least three
quarters of the list now covers the exceptional counts only where
|h(s)| ≥ 2^(−m/16), with O(ND m³) intervals of the same length.
Zero strengths are allowed here and all original sites stay excluded.

At a specified relative scale ε, a separate list of O(N) directions
gives at least three quarters regular on the isolated locus with count
O(N(1+log(N/ε))³). One needs only O(log(N+log(1/ε))) bits per
direction entry. Every list of at most N/9 fixed positive multiplier
vectors fails to ensure even one regular choice on some positive array.
This obstruction concerns regularity. It gives no such lower bound for
the count alone.

## Varying one or two charges

Take sites in the unit ball with gaps ≥ exp(−L), L ≥ log(n+2).
Keep all fixed strengths in [−1,1], allowing zeros. Sample any
two charges uniformly in an axis-parallel square of side exp(−H)
inside [−1,1]², H ≥ 0. With B = L+H+s and s ≥ 0, except with
probability at most exp(−s), the [isolated count](../docs/maxwell-two-strengths.typ)
is at most n^C B³. For the line through the two sites put m equal
to the maximum of |qᵢ| times distance from this line over the fixed
sites, capped at one. If m > 0 the [robust estimate](../docs/maxwell-robust-pair.typ)
bounds **all** equilibria by n^C min(B³, B+log(1/m)). This holds
simultaneously under changes of size exp(−CB) in the sampled pair
and m exp(−CnB) in the other strengths and all positions, with
the norms specified there.

Sample instead [one charge](../docs/maxwell-one-probe.typ) uniformly
on any interval of length exp(−H). On a prescribed nonzero polynomial
equation of degree d the isolated count is at most (n+d)^C B²
with the same probability guarantee. In all of space the bound is
2ᵏ n^C B² if at most k active sites lie off a line through the
sampled site. These estimates are on paper. A specified charge can
still be exceptional.

There are also full spatial counts with one random strength.
The [classification](../docs/maxwell-angular-surfaces.typ) identifies
the cases in which an interval of samples has infinitely many
equilibria. For a nondegenerate conic through the probe, a
[transverse jet](../docs/maxwell-conic-probe.typ) gives a
[robust count](../docs/maxwell-robust-probe.typ) of n^C B at its
geometry margins. On [two coplanar lines](../docs/maxwell-two-line-probe.typ)
the isolated count costs n^C (1+B)⁴ at just the spacing margin.

In space, translate the probe to zero. With inverse polynomial
site gaps, triangle double areas and volumes of tetrahedra through
the probe, and polynomial H, the
[arbitrary strength bound](../docs/maxwell-spatial-strengths.typ)
gives expected count exp(O(n^(5/6) log⁵ n)). Its tail includes all
singular zeros and allows small simultaneous changes to the array.
See the [ledger](POLYMAX_CHALLENGE.md#one-sampled-charge-in-space)
for the sharper estimates with additional assumptions.

## Moving sites and strengths

For N polynomial paths of sites and signed strengths of degree at
most D ≥ 1, take 0 < ε ≤ 1. Draw multipliers independently and
uniformly in [1,1+ε] and keep them fixed for the entire real time axis. The
[moving-array estimates](../docs/maxwell-moving-arrays.typ) give

    E (sup Z + Var Z + S) ≤ (N D)^C (1+log(1/ε))⁸.

Here Z counts isolated spatial zeros, Var is total variation and S
counts singular isolated point-time pairs. Exclude every site even
at a collision or when a strength vanishes. The paper proof solves
the linear parameter equations by a largest minor. The remaining
determinant can involve all distances. A Wronskian bound on real
algebraic curves controls the integral for this extra equation.

A [single list](../docs/maxwell-moving-list.typ) of O(ND) vectors
b in [1,2]ᴺ with O(N+log(D+1)) dyadic bits per entry works for all
paths. With factors 1+ε(bᵢ−1), at least three quarters of the list
satisfy the same bound without expectation. Isolated zeros then
have order at most two and order two requires collinear active
sites. These order requirements force list length Ω(ND) for N ≥ 4.
The successful subset can depend on the input and ε.

For affinely spanning sites and nonzero strengths, the
[complex line estimate](../docs/maxwell-complex-coarea.typ) bounds
both expected counts and projected area on one prescribed sign
region away from the central parameter. The [contact example](../docs/maxwell-contact-annuli.typ)
shows that two log distances can vary by order N log N there with
almost constant sum.

## Escape to infinity

The [exterior construction](../docs/maxwell-escape.typ) gives signed
configurations with nonzero strengths, zero total charge and only regular
equilibria. For odd ℓ ≥ 3 and N = 2ℓ+2, an arbitrarily small nonzero
relative change at any one axial site adds exactly ℓ² regular equilibria
for either sign of the change. They escape to infinity as the change
shrinks. The original roots persist. This paper argument explains why
the signed grid proof excludes zero total charge separately.

[Exterior](Max/Hypotheses/PolyMax/Exterior.lean) proves the uniform
limit of ‖x‖²(‖F‖ − τ r S) as the observation point goes to infinity
and the data vary toward fixed sites and strengths. Nonzero total
charge excludes distant roots uniformly. For zero total charge with
at least one nonzero strength and τ > 0, one fixed exterior belongs
to a single small-field component for every sufficiently close configuration.
Combined with the paper construction, this gives N²/4 − O(N) regular
roots in a single component for any prescribed positive threshold.

## Shared equilibria and independent responses

For a subspace W of strengths of codimension r, [Pencil](Max/Hypotheses/PolyMax/Pencil.lean)
proves `common_root_bound`. At most 16^(3+r) isolated points belong to
the common equilibrium locus. Isolation is tested in the intersection.
Only r sites need auxiliary variables because their individual forces
determine all the others at a common root.

Conversely, given M distinct isolated equilibria for one choice of
strengths, `sparse_response` finds d distinct root-coordinate pairs and
d sites with M ≤ 16^(3+d). Varying strengths at just these sites realizes
arbitrary changes in the d selected field components at the fixed points.
This is a linear response statement. It does not prescribe the positions
of equilibria after a perturbation.

The [response rank argument](../docs/maxwell-response.typ) on paper
gives min(M,N) ≤ C r⁶ for the rank r of the 3M by N matrix of responses
at M distinct isolated common roots, assuming N distinct sites. It uses
the squared norms of the force vectors to restrict the possible distance
functions on each algebraic component. The comparison controls M when
N > C r⁶ and leaves the high-rank case open.

## Working on a proof

From `proofs/`, use the checkout's external build storage and pinned
toolchain. For example, to load only the signed questions, build their
proofs, or inspect the modules affected by a change to the statements,

```sh
lake build Max.Hypotheses.PolyMax.Energy.Bounds
lake build Max.Hypotheses.PolyMax.Energy.Reduction
lean --run ProofImpact.lean Max.Hypotheses.PolyMax.Energy.Bounds
```

Use [the development guide](DEVELOPMENT.md) for the reverse-import build
and integration checks. Check the elaborated hypotheses and `#print axioms`
of the endpoints you rely on. A successful build of the aggregate alone
cannot check a new file it does not import.
