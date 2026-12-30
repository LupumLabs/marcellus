# Polynomial Maxwell challenge

**Open.** Let M(n) be the largest number of isolated equilibria of n
distinct signed point charges in three dimensions. For n ≥ 3 the
[current lower bound](Max/Hypotheses/PolyMax/Realization.lean)
and the [degree](Max/Hypotheses/PolyMax/Challenge/Degree.lean),
[orthant](Max/Hypotheses/PolyMax/Challenge/Concentration.lean) and
[reference](Max/Hypotheses/PolyMax/Challenge/Concentration/SquareRoot.lean)
bounds in this checkout give

    (n − 3)³ ≤ 96 M(n) + 16 n
    16 M(n) ≤ 2ⁿ (n−1) (9(n−1)(n−2) + 16)
    M(n) ≤ 12 · 2ⁿ n² (⌊√n⌋ + 1) (6⌊log₂ n⌋ + 12)
    M(n) ≤ 10^155 · 2ⁿ n² (⌊√n⌋ + 1).

Take the smallest upper bound. The last gives O(2ⁿ n^(5/2)) uniformly,
with a large absolute constant. The first two remain useful at finite n.

The target is one pair of natural numbers C,d with M(n) ≤ C n^d for
every positive n. Necessarily d ≥ 3. Improving the exponential
upper bound or restricting the class in which cubic growth is possible
would change this picture. Closing an implication between equivalent
formulations leaves the gap in place.

## Entry point for Palomar

Use [Challenge.Statement](Max/Hypotheses/PolyMax/Challenge/Statement.lean)
alone for the problem. `Challenge.PolynomialBound` is a proposition, with
no proof stub or axiom. The argument order is strengths, then positions.
Keep arbitrary real signs, distinct sites, all strengths nonzero, the
off-site condition, a nondegenerate Hessian at **every** equilibrium,
and extended cardinality. In particular a proof about nondegenerate
points in a possibly singular configuration has a different statement.

Compare the [Left to Solve problem](https://lefttosolve.com/p/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound)
with the [Formal Conjectures definition at 9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f/FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean).
An import of the [aggregate](Max/Hypotheses/PolyMax.lean) is useful for
checking solutions, but introduces hundreds of modules irrelevant to a
statement-only challenge. The proofs are independent of the board and its
records. A fresh build still needs the project dependencies. Names below
are relative to `Max.Hypotheses.PolyMax`.

| Contract | Kernel bridge | What is preserved |
| --- | --- | --- |
| Potential gradient and iterated derivative | [Challenge.mem_iff and mem_nondegenerate_iff](Max/Hypotheses/PolyMax/Challenge/Differential.lean) | Pointwise equivalence to field zero and invertible field derivative |
| Count all isolated roots | [Challenge.bound_iff_isolated](Max/Hypotheses/PolyMax/Challenge/Bound.lean) | Same budget B(n), every n |
| Count maximum over configurations | [Challenge.bound_iff_maxCount](Max/Hypotheses/PolyMax/Challenge/Maximum.lean) | Same budget B(n), every n |
| Count regular roots of integer inputs | [Challenge.bound_iff_lattice](Max/Hypotheses/PolyMax/Challenge/Lattice.lean) | Same budget B(n), roots still real |
| Check rational boxes | [Challenge.bound_iff_certificate](Max/Hypotheses/PolyMax/Challenge/Lattice.lean) | Same budget B(n), arbitrary box precision |

[Attainment](Max/Hypotheses/PolyMax/Challenge/Maximum.lean) is stronger
than finiteness. For n > 0, M(n) occurs on a globally regular integer
configuration with nonzero total charge and dipole. For n ≥ 4 every
four sites can be required to be affinely independent. The strengths
can have distinct sums with coefficient vectors in `{0,…,h}ⁿ` for any
prescribed finite h. The [full-fiber transfer](Max/Hypotheses/PolyMax/Challenge/Sheets/Record.lean)
can impose the exact complex count at the same time. A separate
[height theorem](Max/Hypotheses/PolyMax/Challenge/Height.lean) attains
M(n) at height at most 2^(2^(500n²)). Keep these two witnesses separate.
[Parity](Max/Hypotheses/PolyMax/Challenge/Parity.lean) gives
M(n) + 1 ≡ n (mod 2), and M(n+1) > M(n).

## Reduction ledger

These entries describe local proofs. A row labelled equivalent still
requires a proof or counterexample. Local proofs do not establish upstream acceptance. The board paths below start at
`maxwell_conjecture.variants.polynomial_bound`. Compare the declarations
in [R1](https://github.com/lefttosolve2/open-math-agents/pull/19814),
[R2](https://github.com/lefttosolve2/open-math-agents/pull/52488)
and [R3](https://github.com/lefttosolve2/open-math-agents/pull/56531).

| Path | Local result | Remaining question |
| --- | --- | --- |
| R1.H1 | Noncollinear planar sites, roots in their plane. [Translated copies](Max/Hypotheses/PolyMax/Challenge/Planar/Translated.lean) include singular in-plane roots at a cost of at most n⌈n/2⌉ sites. | Uniform global count across neighborhoods |
| R1.H2 | [Outside](Max/Hypotheses/PolyMax/Challenge/Outside.lean) gives both extra balance equations for free. For noncollinear sites, one minority charge gives at most two off-span equilibria. [Four sites](Max/Hypotheses/PolyMax/Challenge/Minimal.lean) give at most two. [Five sites](Max/Hypotheses/PolyMax/Challenge/Five.lean) can attain the sharp bound eight. | Growth with the number of independent relations |
| R1.H3 and R2.H2 | Same full-span question. [Equivalent](Max/Hypotheses/PolyMax/Challenge.lean) at each degree. | Uniform count for sites spanning three dimensions |
| R2.H1 | [Insertion](Max/Hypotheses/PolyMax/Challenge/Insertion.lean) adds a site in any open region, preserves the old regular count and gains at least one. | No transfer gap |
| R2.H2.R1.H1 | [Conditioned count](Max/Hypotheses/PolyMax/Conditioned.lean) is linear in n at fixed precision, with a weaker slope test. | No local counting gap |
| R2.H2.R1.H2 | [Retention](Max/Hypotheses/PolyMax/Challenge/Conditioning.lean) is equivalent. | Replace the array with explicit count loss and precision |
| R2.H2.R2.H1 | [Positive-volume transfer](Max/Hypotheses/PolyMax/Challenge/Volume.lean) is equivalent. | Control the cost of sampling a replacement |
| R2.H2.R2.H2 | [Quantile estimate](Max/Hypotheses/PolyMax/Challenge/Volume.lean) gives exponent four. | No sampling-tail gap |
| R2.H2.R3.H1 | [Common-sign narrow cone](Max/Hypotheses/PolyMax/Challenge/Cone.lean) has a linear bound. | No local counting gap |
| R2.H2.R3.H2 | Transverse directions about a maximal label. [Exact records](Max/Hypotheses/PolyMax/Challenge/Record/Stress.lean) can have none. | Uniform count under the board's minimality hypothesis |
| R2.H2.R3.H3 | [Mixed-sign narrow cone](Max/Hypotheses/PolyMax/Challenge/Record.lean) alone is equivalent, with the exact minimality test and no degree loss. | Same polynomial gap as the main conjecture |
| R3.H1 and H2 | [Integer transfer](Max/Hypotheses/PolyMax/Challenge/Lattice.lean) proved. The unrestricted integer count is equivalent. | Dependence on height cannot enter B(n) |
| R3.H2.R1.H1 and H2 | [Quartic lift](Max/Hypotheses/PolyMax/Challenge/Quartic.lean) gives a bijection preserving regularity. The count on the positive reciprocal sheet is equivalent. | Bound that sheet without paying for all complex sheets |
| R3.H2.R2.H1 | [Effective.h1](Max/Hypotheses/PolyMax/Challenge/Height.lean) supplies the double exponential cutoff with inner exponent 500n². | No height-transfer gap |
| R3.H2.R2.H2 | [Effective.polynomial_iff](Max/Hypotheses/PolyMax/Challenge/Height.lean) gives equivalence. A degree d bound in n+s+1 for height 2^(2^s) gives degree 2d in n. | Polynomial dependence on n and the double logarithm of height |

The [conditioning step](https://github.com/lefttosolve2/open-math-agents/pull/64583)
and [volume step](https://github.com/lefttosolve2/open-math-agents/pull/193414)
already have external proofs. Compare the *strength* of the inequalities
and the domains when reusing them. The local
[cone theorem](https://lefttosolve.com/p/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R3.H1)
uses the [original significance and angular thresholds](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R3.lean).

Compare [the height reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R3.H2.R2.lean)
for the precise nonzero-total and regularity hypotheses.
None of these comparisons asserts a change in board status.

## The exponential gap

For complex position x put Qᵢ = ∑ⱼ (xⱼ−pᵢⱼ)², with no conjugates.
The [square system](Max/Hypotheses/PolyMax/Annulus/Lift.lean) adds one
inverse distance per site. Its equations allow both roots of Qᵢ.
At each real off-site x exactly one assignment of distances is all
positive. It solves the full lifted system precisely at an equilibrium.
The same test for a different distance signing is the physical equation
with the corresponding strength signs changed.

The [exact degree](Max/Hypotheses/PolyMax/ComplexDegree.lean) is

    D(n) = 2ⁿ (n−1) (9(n−1)(n−2)+16) / 8.

At positive n every fiber has at most this many simple points. For general
sites it is the actual count outside an algebraic exception in strength
space. Here [general](Max/Hypotheses/PolyMax/ComplexDegree/Geometry/Basic.lean)
means distinct, no three collinear, no four coplanar and no right
triangle. A [full fiber](Max/Hypotheses/PolyMax/ComplexDegree/Generic/Full.lean)
has exactly D(n) points and each is simple. At positive n such fibers
occur on a [nonempty polynomial open set](Max/Hypotheses/PolyMax/ComplexDegree/Generic/Discriminant.lean).
The simultaneous reversal of every distance gives the bound D(n)/2.
The separate [concentration argument](Max/Hypotheses/PolyMax/Challenge/Concentration.lean)
saves a further factor of order √n/log n for large n.

The [reference sign proof](../docs/maxwell-reference-signs.typ)
saves the full factor of order √n. Nearby pairs are tested for
agreement. On every accepted sheet a polynomial in the reference
coordinates cancels the parity of all signs. A constant number of tests
cover the positive sheet. The [Lean proof](Max/Hypotheses/PolyMax/Challenge/Concentration/SquareRoot.lean)
uses the same maximum theorem and includes isolated roots of singular
arrays. The factor 2ⁿ remains.

Under the four-column margin (including infinity) ≥ (n+2)^(−A)
for sites in the unit ball, the [grouping bound](../docs/maxwell-clouds.typ)
saves a **fixed fraction of the exponent** on paper. It gives at most
(2−ε)ⁿ real equilibria for large n with ε > 0 depending on A, even
for arbitrary nonzero strengths. The unrestricted exponent remains open.

A [sharpness example](../docs/maxwell-window-limit.typ) keeps the true
distance equations but replaces the force rows. A majority test then
attains order 2ⁿ n^(5/2) for the signed discrepancy. Thus a stronger
bound needs information beyond the hypotheses of
[`Monic.signed_bound`](Max/Hypotheses/PolyMax/Sheet/Monic/Window.lean).
The example has only polynomially many all-positive roots.

Counting only lifts with real positions still permits exponential
growth. In [exact_contrast](Max/Hypotheses/PolyMax/ComplexDegree/Counting.lean)
each signing has exactly n−1 equilibria, while all signs together
supply 2ⁿ(n−1) real-position lifts. These are counts on the *same*
array with the same strength magnitudes.

### Signed counts on a full fiber

Take a full fiber at general sites as above, with n ≥ 3. Let ε
be the sign of the determinant of the derivative on each real sheet. For any product χ of distance signs and any Hermitian
polynomial matrix B of size b and degree d, the
[contact calculation](../docs/maxwell-oriented-contacts.typ) gives

    |∑ ε χ signature(B)| ≤ C b 2ⁿ (d+1)(n+d+1)².

This paper estimate also holds on any one sheet. Removing ε by
predicting orientation has a cost. For n > 12m+12 there are
[full fibers](../docs/maxwell-orientation-limits.typ) with a cut of
m physical points on which the absolute sum with χ = 1 is at most
b(8d+1). Thus a fixed correlation with orientation on every such cut
requires b(d+1) of order at least m.

[Separate degree cutoffs](../docs/maxwell-graded-signature.typ)
can multiply the savings if the corresponding factors preserve
one another's degrees, with the stated rank allowances. The needed
factorization is open. Known limits on specific approaches include
[selecting monomials for several parities](../docs/maxwell-parity-moments.typ),
[bordering by one block per site](../docs/maxwell-border-limits.typ)
and [interpolating on a polar curve](../docs/maxwell-polar-series.typ).
These are limits on the methods, with no exponential lower bound on M.

### The count that matters

On the integer family of [Sheets](Max/Hypotheses/PolyMax/Challenge/Sheets.lean),
let P denote the positive-distance count and R the count of all
real-position lifts. All subset sums of the strengths are distinct.
The family is general and the complex fiber full. For each positive n,
one member has P = M(n). In this family each of the two inequalities

    2ⁿ P ≤ C nᵈ R
    2ⁿ P ≤ C nᵈ D(n)

with uniform C,d is equivalent to the original conjecture.
Indeed R ≤ D(n). In the other direction,
[real_fraction](Max/Hypotheses/PolyMax/Challenge/Sheets/Roots.lean)
gives 2ⁿ ≤ 3R for n ≥ 2 by using signed index counts across all signs.
The one-site case has P = 0. The first comparison asks how much
larger one signing can be than the average. It allows polynomial losses.

### A trace that cancels every factor of two

Write rᵢ for signed distances, so rᵢ² = Qᵢ. For any cyclic ordering set

    W(r) = ∏ᵢ (rᵢ + rᵢ₊₁)/(2 rᵢ).

For general sites on a full fiber with nonzero strengths the
[exact identity](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Cycle.lean)
gives 4 ∑ W = (n−1)(9(n−1)(n−2)+16). On positive distances W ≥ 1
by the arithmetic-geometric mean inequality. The trace adds complex
values with their signs and phases. Replacing W by its modulus loses
the identity.

- [Reflection](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Law.lean)
  fixes the trace of an entire homogeneous numerator of degree 2n divided by
  ∏ rᵢ² as the nonzero strengths vary on the maximal simple locus.
- [Mixing the radii](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Permanent.lean)
  by any complex matrix A gives ∑ ∏ᵢ (Ar)ᵢ/rᵢ = D(n) per(A).
- [Physical comparison](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Physical.lean)
  bounds P by the real part of the trace plus the magnitude of the
  negative real contributions.
- [Cancellation](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Cancellation.lean)
  rules out a uniform bound on that last term. Fix any general n ≥ 2
  sites. Strengths k⁶ at one label and one elsewhere have exactly n−1
  physical roots for all large integers k. The negative contribution
  diverges uniformly in the ordering. Even for W² this happens, with
  [only nonreal positions](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Square.lean)
  responsible for negative terms.

The [moment note](../docs/maxwell-trace-moments.typ) distinguishes the
checked identities from further paper arguments. Any proposed treatment
of cancellation should explain how it handles the k⁶ example.

A [path comparison](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Margin.lean)
chooses coefficients after seeing a fiber. It uses the symmetric means
cᵢⱼ = (rᵢ/rⱼ + rⱼ/rᵢ)/2 on disjoint paths. Linear inequalities suffice for
∏(1+tᵢⱼ cᵢⱼ) to have nonnegative real part, giving P ∏(1+tᵢⱼ) ≤ D(n)
for nonnegative coefficients. [A stronger obstruction](../docs/maxwell-path-tests.typ)
applies to *all* multiaffine polynomials of these means with constant
term one. On some [full integer fibers](Max/Hypotheses/PolyMax/Challenge/Sheets/PathTests.lean)
with distinct subset sums, nonnegativity on the real-position lifts
alone forces a ceiling of 4+ε on every such lift. This holds at every
fixed general site array of size n ≥ 2 for suitable strengths depending
on ε > 0. At n ≥ 3 the ceiling is [sharp](Max/Hypotheses/PolyMax/ComplexDegree/Moments/Sharp.lean)
for real-position positivity. Two edges suffice in every order for
a value above 4−ε at one physical root. All signings on these examples
have n−1 physical roots.

### A signed sum equivalent to the challenge

The [angular kernel](../docs/maxwell-angular.typ) uses a spanning path
and an off-site center y. Each edge uses Ptolemy's inequality on its
endpoints, the observation point and y. The
[weight](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Kernel.lean)
equals one on the positive lift at y and lies in [0,1] on every
real-position lift. For n ≥ 4, general sites, nonzero real strengths
and a full complex fiber, write A(y) for the sum of real parts on
real-position lifts and U(y) for that sum on the other lifts. Then

    A(y) + U(y) = (n−1) (9(n−1)(n−2) + 16) / 4.

* [Capture](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Split.lean)
  gives P ≤ 8³(4n+1)³ A(y) for some physical center when P > 0.
  The order is arbitrary and fixed before selecting y.
* [Rounding](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Upper.lean)
  bounds A(y) by the sum of the physical counts of at most 2·8³(2n+1)³
  signings, for any off-site y. This also bounds −U(y).

[Polynomial Maxwell is equivalent](Max/Hypotheses/PolyMax/Challenge/Sheets/Angular.lean)
to U(y) ≥ −C nᵈ under these hypotheses. For the
[integer version](Max/Hypotheses/PolyMax/Challenge/Sheets/Cancellation.lean)
it suffices to find one path per input which works at all physical
centers. The distinct-sums cutoff may grow arbitrarily fast with n.
The estimate is on the sum over all nonreal positions, allowing
cancellation. The number of terms can still be exponential.

**A case with U(y) strictly positive.** Suppose M ≥ max(4,n), every
pairwise separation lies in [4/M,M], and all strengths except one
are at most M⁻²⁴ times the largest in absolute value. The
[cluster estimate](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Dominant.lean)
gives A(y) ≤ 9(n−1) for every path and center. Hence U(y) > 0 under
the full-fiber hypotheses above. The
[integer examples](Max/Hypotheses/PolyMax/Challenge/Sheets/PathTests.lean)
have 2ⁿ(n−1) real lifts, with just n−1 on each signing. Grouping by
site bounds the mass independently of the number of signings.
The dominance assumption excludes the general case.

**Two strong sites.** Keep M ≥ max(4,n) and separations in [4/M,M].
Let a second strength be at least M⁻²⁴ times and at most half the
largest in absolute value, every other strength be at most M⁻⁴⁸ times
the largest,
and every weak site stay at least 1/M from both axial zeros of the
field of the two strong sites. [Duo](Max/Hypotheses/PolyMax/Annulus/Duo.lean)
finds one regular equilibrium near each weak site of nonzero strength
and one near the axial zero selected by the relative sign of the two
strong charges, and no others. This holds for every choice of signs.
Grouping the real lifts by these positions gives
[A(y) ≤ 9(n−1)](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Duo/Mass.lean)
for every path and center, hence U(y) > 0 under the same full-fiber
hypotheses. [Below the gap](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Duo/Range.lean)
the single-site estimate takes over, so the second strength may be any
nonzero value up to half the largest. With strict inequalities the
class is open in the strengths. It is
[inhabited](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Duo/Generic.lean)
over every general geometry with n ≥ 4.

The [wide class](Max/Hypotheses/PolyMax/Annulus/Duo/Peer.lean) carries
the count and its regularity past one half. For like signs of the two
strong charges the second strength may be anything up to the first,
equality included, with the weak sites at least 1/M from the axial zero
between the strong sites. For opposite signs the first strength must be
larger by the factor 1 + 1/M, with the weak sites at least 1/M from the
axial zero beyond the weaker strong site. In both cases
[the count](Max/Hypotheses/PolyMax/Annulus/Duo/Count.lean) is the
number of weak sites of nonzero strength plus one, and every equilibrium
is regular. With the factor 1 + 1/M and both axial zeros clear,
[U(y) > 0](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Duo/Range.lean)
holds as before. The trace needs both relative signs because its real
lifts come from all signings.

For opposite signs the factor 1 + 1/M is not needed. In the wide class
with opposite signs of the two strong charges and the first at least as
strong as the second,
[the count](Max/Hypotheses/PolyMax/Annulus/Duo/Unlike.lean) is the
number of weak sites of nonzero strength, plus one unless all charges
sum to zero, and every equilibrium is regular. The weak sites must stay
at least 1/M from the axial zero beyond the weaker strong site only
when that zero is within 2M of the first strong site. Three regimes
overlap. Up to the factor 1 + 1/M⁹ between the strong strengths
[no clearance](Max/Hypotheses/PolyMax/Annulus/Duo/Flat.lean) is asked.
An equilibrium outside the weak balls then lies at least 4M from the
first strong site. There is exactly one unless all charges sum to
zero, and none then. It comes from the
[far-field analysis](Max/Hypotheses/PolyMax/Annulus/Duo/Far.lean) of
the pair in which one strong charge carries the total weak charge.
From 1 + 1/M⁹ to 4 the argument of the wide class runs with
the excess of the distance ratio as
[margin](Max/Hypotheses/PolyMax/Annulus/Duo/Slim.lean). From 1 + 1/M on
it is the count above. For
[equal strengths of opposite signs](Max/Hypotheses/PolyMax/Annulus/Duo/Dipole.lean)
the two strong sites have no axial zero, and the count is the number of
weak sites of nonzero strength when all charges sum to zero and one
more otherwise.

Let the weak sites stay at least 1/M from the axial zero between the
strong sites, and from the one beyond the weaker strong site when it is
within 2M of the first strong site. Under the full-fiber hypotheses as
before,
[U(y) > 0](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Duo/Mixed.lean)
holds in the wide class for both relative signs, and
[for every nonzero second strength](Max/Hypotheses/PolyMax/ComplexDegree/Angular/Duo/Range.lean)
of absolute value at most the first. In the signings with opposite
strong signs the far equilibria take the place of the group at the
axial zero, so the bound A(y) ≤ 9(n−1) is unchanged.

Not covered: more than two strong sites, and a weak site near an axial
zero.

On paper the [capture cost](../docs/maxwell-angular-cover.typ)
and [list size](../docs/maxwell-angular-signs.typ) improve to O(n²)
for any prescribed path and O(n) for one path chosen from the sites.
The lower examples concern samples or arbitrary choices of positions.
Sharpness for the comparison to the entire real mass remains open.

### Replacing paths by disjoint pairs

Choose a set of d labels. The [spherical test](Max/Hypotheses/PolyMax/ComplexDegree/Spherical.lean)
averages a product of d linear weights on the unit sphere. At real
positions the vectors are the signed directions after inversion at y.
The weight lies in [0,1] and equals 1/(d+1) at the positive lift over y.
[Rotational symmetry](Max/Hypotheses/PolyMax/ComplexDegree/Spherical/Variation.lean)
expands the average into disjoint pairs. No term uses more than one
inverse radius per label. The resulting formula also makes sense at
complex positions, where no real directions need exist.

On the same full fibers as above, the complex sum equals D(n)/2ᵈ.
In fact the [trace calculation](Max/Hypotheses/PolyMax/ComplexDegree/Spherical/Trace.lean)
allows any linear forms in (1,x,x·x) as the edge numerators. Taking all
labels halves the path total. Dropping k labels multiplies that total
by 2ᵏ, so dropping O(log n) is affordable.

When P > 0, for d selected labels [one physical center](Max/Hypotheses/PolyMax/ComplexDegree/Spherical/Split.lean)
captures the physical count P up to the factor 8³(4d+1)³(d+1). The
[sharp pointwise comparison](Max/Hypotheses/PolyMax/ComplexDegree/Spherical/Star.lean)
bounds evaluation at any direction by d+1 times the spherical mean.
It uses d+1 equally spaced rotations on each latitude. The remaining
factor counts the possible joint direction labels on a star of edges.
No root separation enters.

The [converse](Max/Hypotheses/PolyMax/ComplexDegree/Spherical/Upper.lean)
uses one evaluation direction for all real-position lifts. Rounding
each projection to a sign with common thresholds gives at most
(8³(2n+1)³+1)·2ⁿ⁻ᵈ signings whose physical counts cover the real mass.
The extra pattern allows observations at the center.

Write U(s,y) for the sum of real parts over **all** nonreal positions
with tested set s. Lean proves [both equivalences](Max/Hypotheses/PolyMax/Challenge/Sheets/Spherical.lean)
with Polynomial Maxwell, for n ≥ 4 on full simple fibers in general
position with every strength nonzero. In each condition B = C nᵉ for
one choice of natural constants across all inputs.

* For all real strengths, all off-site centers and every s, require
  U(s,y) ≥ −2ⁿ⁻ᵈ B, where d is the size of s.
* On integer arrays with no bounded relation, for each physical center
  y require **some** s with 2ⁿ⁻ᵈ ≤ B and U(s,y) ≥ −B. The relation
  cutoff can grow arbitrarily fast. The choice of s may depend on y.

Indeed [one center works against every deletion](Max/Hypotheses/PolyMax/ComplexDegree/Spherical/Deletion.lean).
Dropping factors increases real mass. At a fixed center it can improve
the nonreal sum by at most the increase in the full trace. Either lower
bound above remains open.

A [paper example](../docs/maxwell-spherical-contacts.typ) rules out
one shortcut. Even with positive comparable strengths and well
separated sites at polynomial scales, the sum over nonreal positions
below a fixed inverse-power distance cutoff can be ≤ −nⁿ for every
physical center and every list omitting at most n/48 labels. Adding
4n/3 lifts at the next cutoff reverses its sign. Both criteria concern
the full sum.

A [paper estimate](../docs/maxwell-angular-packets.typ) controls
complete groups of branches near isolated weak-charge limits. A
[separate example](../docs/maxwell-angular-contacts.typ) shows why
a uniform lower bound restricted to the nearest distance singularities
can fail for paths. Neither argument bounds the full nonreal sum.

### Choosing the tree after the center

The [forest identity](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Trace.lean)
allows arbitrary linear forms on the edges of any forest. For a
nonempty product, fewer edges than incident vertices suffice for
vanishing. The proof [charges each repeated denominator to its own
site](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Rule.lean) before
testing the total degree. A forest passes the test on every nonempty
subfamily. With n−1 factors the total is D(n)/2ⁿ⁻¹.

For P > 0, [one physical center](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Complete.lean)
captures P up to a factor 8³(4n²+1)³ for **all** rooted forests.
The comparison uses a product over all ordered pairs only at real
positions. Cycles in this comparison product pose no problem there.
On a rooted forest, edge parity and one sign at each root determine
every sign. Hence a [spanning tree](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Mass.lean)
needs at most 2·8³(2n+1)³ signings to cover its real mass.

The [detector](Max/Hypotheses/PolyMax/ComplexDegree/Forest/Real.lean)
uses the angular form on every edge. On the same full integer family,
require at each physical center y **one** spanning tree whose sum of
real parts over all nonreal
positions is ≥ −Cnᵈ. The tree can depend on y and all lifts.
[Lean proves](Max/Hypotheses/PolyMax/Challenge/Sheets/Branching.lean)
that this gives M(n) ≤ 64000(C+4)n^(max(d,3)+6) for n ≥ 4.
Conversely a polynomial bound gives one polynomial budget for all
spanning trees on full real inputs in general position, even with
an independent off-site center on each edge.

The [spinor construction](../docs/maxwell-forests.typ) gives a
matrix identity for stars and interpolation of simple lifts from
features involving at most three extra sites at a time. Its obstruction
concerns principal submatrices of a class of filters. It leaves
cancellation over the entire fiber open.

A [paper obstruction](../docs/maxwell-spherical-trace.typ) preserves
all these moment identities and two transverse force equations, yet
places unit mass on exponentially many positive positions. One
strength varies in a small complex disk across the support. The
points need not solve the remaining equation for the same strength.
This relaxation cannot prove the required cancellation.

## Where growth is controlled

The following results count isolated roots, including singular ones.
For the grid rows, fix A, use distinct integer sites with coordinates
of absolute value at most nᴬ and require no four coplanar. Each
asymptotic statement has a threshold that can depend on the displayed
fixed parameters. The sign of a nonzero strength is arbitrary.

| Additional condition | Upper bound |
| --- | --- |
| Core of m sites with the power gap below, including an anchor of maximum magnitude | [Linear at fixed m](Max/Hypotheses/PolyMax/Challenge/Annulus/WeakCore.lean), polynomial for m = O(log n), subexponential for m = o(n). Arbitrary grid height H ≥ n is allowed in this row. |
| At least one strength is nonzero | [Strictly below base two](Max/Hypotheses/PolyMax/Challenge/Annulus/Survival.lean), exp((log 2−δ)n) for some δ > 0 depending on A |
| For any ε > 0, at most δn labels have magnitude smaller than the maximum times exp(−δn log n), all nonzero | [At most exp(εn)](Max/Hypotheses/PolyMax/Challenge/Annulus/Fractional.lean) for a suitable δ = δ(A,ε) > 0 |
| For any ε > 0 and fixed D, protect at most B(A,D,ε) labels chosen from the positions before the strengths. Each must be active and within a factor nᴰ of the maximum. All others may even vanish. | [At most exp(εn)](Max/Hypotheses/PolyMax/Challenge/Annulus/Sample.lean) |
| Sites on a fixed number of rational curves of bounded degree, all magnitudes nonzero and within a polynomial factor | [Polynomial](Max/Hypotheses/PolyMax/Challenge/Annulus/Carriers.lean), including [the integer twisted cubic](Max/Hypotheses/PolyMax/Challenge/Annulus/Twisted.lean) |

The [annulus method](Max/Hypotheses/PolyMax/Annulus.lean) controls
nonnegative weights by averaging over independent signs. The geometric
hypotheses supply quantitative lower bounds on the complex distances
used in denominators. [Fractional powers](Max/Hypotheses/PolyMax/Annulus/Fractional.lean)
reduce the price of a strength gap. [Sampling](Max/Hypotheses/PolyMax/Annulus/Sample.lean)
chooses denominators whose distance distributions control those of the
whole array. The choice is made for a requested rate. A single fixed
sample is not asserted to give all rates simultaneously.

For a [regular k-gon](../docs/maxwell-ring-axis.typ) of equal charges
with m arbitrary nonzero axial charges, the number of real components
is at most (k+m)^C min(2^(Cm), 2^(m+⌊k/2⌋+1)). Adding a second
regular k-gon rotated by π/k, with its own common charge of opposite
sign, replaces ⌊k/2⌋ by k. No strength or spacing margin is needed.

A [limitation of positive tests](../docs/maxwell-sign-exchange.typ)
applies with inverse polynomial four-column margins. Let U be
nonnegative and plurisubharmonic on the simple lifts with **all**
complex strengths varying by factors of modulus between 1/2 and 2.
If its generic trace is at most one, for each fixed ε > 0 sufficiently
small there are positive arrays with a simple physical lift where
U ≤ 2^(−(1−ε)n) for every such test. Just four charges differ from
one and the log strength ratio is Θ_ε(n log n). For affinely
spanning sites the [matching estimate](../docs/maxwell-cantor.typ)
at log ratios o(n log n) gives weight at least exp(−o(n)) on all
physical lifts. The estimates below can freeze strengths during
one of the two sign averages.

**What removes the exponential factor for a weak tail?** Write D(k) for
the exact complex degree. Let T be a core of m sites including a nonzero
largest charge o. Assume a [scale](Max/Hypotheses/PolyMax/Annulus/WeakCore/Scale.lean)
M ≥ max(8,n) bounding the site norms and the inverse four-column margins
through o. For a general-position integer grid of coordinate height H ≥ n
one can use M = H⁵⁰ when n ≥ 4. Require

    |qᵢ| (2M)^(17 + 128 D(m+13)) ≤ |qₒ|   for i outside T.

There is no lower bound on any other magnitude. Across the 2ᵐ signings
of T, give every outside site the same sign multiplier as o. The
[aggregate](Max/Hypotheses/PolyMax/Annulus/WeakCore/Count.lean)
of their isolated counts is at most (n−m+1) D(m+14). Thus twice the
original count fits this budget. It includes isolated singular roots.

In fact [every root is isolated](Max/Hypotheses/PolyMax/Annulus/Probe/Finite.lean)
under the marked maximum assumption alone. For any finite sample enlarge
M until all roots in the sample fit and are separated by at least 1/(2M).
The small-field estimate below bounds the sample size by D(n+10) for
every such M. This also gives a [polynomial bound for the whole set](Max/Hypotheses/PolyMax/Challenge/Annulus/WeakTail.lean)
under the displayed gap if 2ᵐ ≤ nᵈ.

The same count bounds the angular sums of the earlier section. Under
the displayed gap with 2ᵐ ≤ nᵈ, for nonzero strengths, general sites,
n ≥ 4 and a full fiber,
[U(y) ≥ −27648 · 55296000 n^(d+7)](Max/Hypotheses/PolyMax/Challenge/Sheets/Group.lean)
for every path, omitted edge and off-site center. This is the uniform
hypothesis of the angular equivalence restricted to one strong group.
It follows from the count, through the rounding, and gives no new count.

The [proof](../docs/maxwell-core-signs.typ) first finds cuts valid on
all simple branches. Thirteen fixed sites then suffice to absorb a
vanishing perturbation while keeping the retained lift simple. Deleting
the other sheets costs one class per possible exceptional site and one
ordinary class. The exponent in the charge gap still grows exponentially
in m. Comparable strengths do not satisfy the gap for a small core.

**How many places can have tiny field?** Normalize |qₒ| = 1 on the
m-site core and use the same marked scale M. Let F be the field of
the core alone. Put K = M¹⁴⁰⁰⁰. For
0 < η ≤ 1, [one cover](Max/Hypotheses/PolyMax/Annulus/Probe/Cover.lean)
by at most D(m+10) balls of radius η suffices for every off-site point
in the radius-2M ball with

    ‖F(x)‖ ≤ K⁻¹⁶ (η/K¹²⁰)^D(m+10).

The [ten probes](../docs/maxwell-probes.typ) turn each such point into
a simple lift at the same position using small auxiliary charges that
can vary with the point. [Joint matching](Max/Hypotheses/PolyMax/ComplexRoots/Joint.lean)
then transfers all ten ratios to a single root of a common reference fiber.
This needs no derivative threshold. Both the degree and the required
precision can still grow exponentially in m.

**How many roots does the tail add?** Strengthen the gap by replacing
the base 2M by (2M)³³⁶⁰⁰⁰. Let N count the nonzero charges outside T.
Lean gives the [two-sided estimate](Max/Hypotheses/PolyMax/Annulus/WeakTail.lean)

    N − D(m+10) ≤ #regular ≤ #all ≤ N + (D(m+10)+1) D(m+14) / 2.

The [argument](../docs/maxwell-active-tail.typ) uses the small-field
bound once on the core. All but D(m+10) tail balls have a uniformly
nonzero background. Each such ball with an active charge contains one
regular equilibrium. The remaining degree cost depends only on m.
This gives leading coefficient one for fixed m. It leaves both the
gap exponent and the additive error exponential in m.

The effective height bound is much larger than any polynomial grid.
A grid result therefore needs either a transfer to its range or a proof
with weaker hypotheses before it settles the challenge.

### Two groups of strengths

Normalize the sites to the unit ball and the maximum strength
magnitude to one. Assume each four-column matrix from (1,pᵢ,‖pᵢ‖²)
and (0,0,1) has least singular value at least exp(−L). Use
H ≥ L ≥ ℓ = log(n+2) and B = m^(2/3)L + H. Require magnitudes
at least exp(−H) on m strong labels. Both groups may have positive
density. The following are paper bounds.

| Remaining strengths and root test | Upper bound |
| --- | --- |
| [Deep gap](../docs/maxwell-deep-gap.typ) of magnitude at most exp(−n^C (H+L)), including zero, all isolated roots | exp(O((B+L√(nℓB))ℓ²)) |
| [Derivative test](../docs/maxwell-deep-rank.typ) with nonzero tail of magnitude at most exp(−C T), T = nL+H+J and ‖DF‖ ≥ exp(−J), J ≥ L | exp(O((B′+L√(nB′))ℓ)), B′ = B+log T |

The first row gives exp(O(n^(5/6) log⁴ n)) at L = O(log n) and
H ≤ n^(2/3) log n. It has no hypothesis on jets at the equilibria.
The second row can use a smaller gap. Its derivative is measured by
operator norm, with no lower bound on the least singular value.

At L = O(ℓ), fix 0 < β ≤ 1 and max(5/6, 1−β/2) < ρ ≤ 1.
The [normal equation proof](../docs/maxwell-normal-suppression.typ)
gives a δ > 0 such that for all sufficiently large n,

    #{i ∣ Dᵢ < n^β} ≤ n^δ    ⇒    #all ≤ exp(n^ρ).

All strengths must be nonzero. They may be complex when counting
real solutions. There is no further gap assumption. For instance
at β = 1/4 one may take ρ = 0.90. The proof combines the
suppression estimate below with the [signed core theorem](../docs/maxwell-signed-core.typ)
from page eight, treating one small retained distance separately
at a real start. The original estimate required β > 5/6.

The [sparse gap estimate](../docs/maxwell-sparse-gap.typ) allows b
additional charges of depths Dᵢ = −log |qᵢ| ≤ R, R ≥ H, if the rest
have Dᵢ ≥ n^C R. Include a largest charge in the first m labels.
The first row then holds with B = m^(2/3)L + H + b + log R.
It keeps up to three small distance radicals exact when estimating
projected area. At L = O(ℓ) and H = n^(2/3)ℓ, an array with at least
exp(εn) isolated roots for fixed ε > 0 must have, for every
1 ≤ r ≤ c(ε)n/ℓ⁸, at least r labels with H < Dᵢ < H n^(Cr).
This holds for large n with c(ε) also depending on the margin constant.

**Local clearance.** The [packing theorem](../docs/maxwell-local-packing.typ)
and its [ambient extension](../docs/maxwell-ambient-packing.typ)
apply to sublists containing the normalized anchor after dropping
all zero-strength terms. Nonzero exceptional strengths ensure the
ambient graph stays closed inside bounded charts. For h ≥ L
on a holomorphic graph over a complex two-ball of radius exp(−h)
with ‖z‖ ≤ exp(h) and nonvanishing distance squares,

    sup ‖H‖ ≥ exp(−C n h).

In local charts include up to three exceptional vᵢ and Wᵢ alongside z.
Take h large enough for the chart bounds on these coordinates and
ordinary reciprocal squares. There is no reciprocal bound on
exceptional squares. For one choice of two unit rows working over
all charts, a center with residual ≤ exp(−C n h) for the pair has
an exact pair zero within exp(−h) in ambient distance. The local
scalar and pair maps have degrees O(n) and O(n²). Their auxiliary
coordinates can vary, and a pair zero need not be an equilibrium.

The [uniform projection theorem](../docs/maxwell-uniform-fibers.typ)
uses one complex parameter t across a coarse chart. At all centers
and all log scales h ≥ h₀ above the chart cost, it gives components
of diameter ≤ exp(−7bh) over parameter disks of radius 4 exp(−Bh)
and pair targets of radius 4 exp(−C₁nh). Here b, B and C₁ are the
successive constants there. For each chart this holds except with
probability exp(−κh₀) at most, for any fixed κ ≥ 1. The sum of log
degree increases of the clusters in (14) over any sequence of
coarsenings as in (15) is O(log n). Returning to finer scales is
a separate issue. The projection uses individual roots and field
contributions. A triple contact on pages 27 to 29 rules out the
same conclusion for the pair with position alone.

The [successive row theorem](../docs/maxwell-scalar-fibers.typ)
uses three projections of degree at most three in the ambient
variables, common to all scales in a good chart. In the nested
windows (6) and (7), replacing one projection by a field row
costs at most Cnd solutions with multiplicity when the previous
component has degree d. This applies to adding the first or second
row. The difference of Green functions in (19) allocates the
inner multiplicities with cost Cn per central lift on a fixed
normalized slice, before the weights for ramification and slice
multiplicity. Compatibility as the slices move is open.

**How to use the estimates.** The [jet argument](../docs/maxwell-weighted-jets.typ)
gives one large minor in a transverse Taylor matrix at each real
start, allowing one exceptionally close weak pole. A [single pair](../docs/maxwell-transverse-pair.typ)
of combinations works on all tested charts for each frame and list.
The [projection disks](../docs/maxwell-projection-disks.typ) separate
the total degree cost of this model from the area on its selected
sheets. The [root mass](../docs/maxwell-root-mass.typ) counts close
transverse roots with multiplicity. A [majority](../docs/maxwell-majority-transfer.typ)
defines a surface on which the last coordinate is a local parameter,
even as individual roots meet. The [surface estimates](../docs/maxwell-packet-surface.typ)
descend the mass and apply the [Green level construction](../docs/maxwell-green-levels.typ)
to a smooth approximation of the squared distance ratios on that surface.
The resulting test passes to actual solutions in O(log n) comparisons.
The final count uses the two sign averages separately.

### Arbitrary strengths and a jet threshold

With the same four-column margin and maximum strength magnitude one,
the [jet estimate](../docs/maxwell-jet-tiers.typ) allows **arbitrary**
strengths, including zeros. For J ≥ L, set B = n^(2/3)L + J. It gives

    #{isolated roots with ‖DF‖ ≥ exp(−J)} ≤ exp(O(B + √(n L B))).

This is subexponential when L = O(log n) and J = o(n/log n).
The bound also holds with constants depending on k if some field
Taylor coefficient of order j from 1 through k has norm at least
exp(−J)/d^(j−1), for d the nearest-site distance capped at one.
The constants cost at most exp((k+2)^C). At L = O(log n) and
J ≤ n^(2/3) log n this allows k ≤ (log n)^c for some absolute c > 0.

The [harmonic jet test](../docs/maxwell-jet-invariant.typ) protects
every possible single contact with one polynomial vector. The
[product argument](../docs/maxwell-jet-product.typ) transfers transverse
minors between planes and through changes of coordinates.
[Clearing up to three radicals](../docs/maxwell-jet-clearance.typ)
preserves a transverse estimate even when some added terms have
extremely small denominators. Keeping a weighted sum of logarithms
for several nested sets of charges allows the [tier argument](../docs/maxwell-tiers.typ)
to restart at complex points. The real test is needed only at launch.

The [interval estimate](../docs/maxwell-ordered-reentry.typ) gives
polynomial costs in k with an additional test on the strengths.
Take J ≤ H ≤ U < R. For an absolute polynomial P, assume R ≥ P(k)U.
One sufficient condition is U ≥ H + hL · #{i : H < Dᵢ ≤ R} with h
a sufficiently large absolute constant. Weighted comparisons of
truncated distance sums can replace this condition. The jet count is
then at most exp(P(k)(B + √(n L B))) with B = m^(2/3)L + R and
m = #{i : Dᵢ ≤ P(k)R}. The tail beyond R can resume immediately.
With L = O(log n) and R ≤ n^(2/3) log n this permits k ≤ nᶜ for
some absolute c > 0, subject to the stated tests.

The [null line test](../docs/maxwell-null-restoration.typ) gives
a transverse minor for a complex harmonic gradient with a sufficiently
large coefficient along every null direction. Testing the cross
product with the direction protects single contacts as well. Two
poles at sufficiently different depths can enforce the stronger test
under the local hypotheses there.

The [quadratic test](../docs/maxwell-balanced-jets.typ) concerns
orders between 0.96μ and 1.04μ with μ ≥ 10 and μ, b, |H| polynomially
bounded. Let M_f be the supremum
of the field norm on the complex ball of radius exp(−f) at a center.
At log radius b ≥ log⁴(n+2) assume M_b ≥ exp(−H) and

    log M_(xb) ≤ −H − μb log x + 10⁻⁷ μb,    x = 0.99, 1, 1.01.

At a real harmonic launch some plane on a polynomial list has a
large quadratic contraction. Wherever that contraction remains
large with the three upper bounds, a second center with those
bounds in the same transverse fiber has −log(distance) outside
[(1−10⁻⁴)b, (1+10⁻⁴)b]. A local algebraic curve of polynomial
degree approximates the centers under the chart bounds there.
The [sign transfer](../docs/maxwell-jet-windows.typ) uses the
bounds on a whole closed component above a regular Green level a,
or on the original component at a = 0. Write

    ℓ = log(n+2),   ℓ ≤ K ≤ n,   X = K+n^(2/3)ℓ,
    E = C(X+√(nX)ℓ)ℓ,   b ≥ Kℓ⁴.

At most (1+a) exp(12E) physical marks can pass this test for a
real partial field with every retained square of modulus ≥ exp(−K)
on the component, under the inverse polynomial site margins.
Use one fixed K and fixed polynomial bounds on the parameters.
The retained terms and their real coefficients of modulus at most
one can vary between marks.
The test counts all the signs, including those omitted from the
field. For K = O(n^(2/3)ℓ) and log(1+a) = o(n) the bound is
subexponential. At any other mark P with M_b(P) > 0 and
|log M_b(P)| ≤ n^C, inequality (15) there forces growth on some
complex ball, which need not give a large quadratic contraction
at its center.

The [flat cluster examples](../docs/maxwell-flat-clusters.typ)
satisfy the four-column margin n⁻³⁵. At ⌊n/64⌋ simple roots, every
derivative through order ⌊n/32⌋ can be arbitrarily small simultaneously.
The field Jacobians can be prescribed up to a common positive factor
among symmetric, trace-free invertible matrices.

For arrays with these margins, an exponential population would have
to survive below the displayed jet thresholds and avoid the strength
cuts giving unconditional counts. Arbitrary site geometry is an
additional open case.

## What would suffice for subexponential growth

Write f for the field norm divided by the nearest-site distance times
the sum of the absolute inverse-cube weights. At level j retain every
component of {f < τⱼ} that meets {f ≤ τⱼ/16}, with τⱼ = 2^(−2^j).
[Lean bounds](Max/Hypotheses/PolyMax/Conditioned/Components.lean)
the initial list by O(n) and gives finiteness at every level.

**Paper.** The [precision argument](../docs/maxwell-resolution.typ)
uses only the globally regular, nonneutral integer family with the
[effective cutoff](Max/Hypotheses/PolyMax/Challenge/Height.lean).
By J = 500n² + 4n + 25, every root is in a separate component. The
maximum number of components containing a zero at that level is M(n).
Let bⱼ(x) count retained children of the level-j component through x.
Dividing one unit equally among children at each step gives

    B(x) = Σ_{0 ≤ j < J} log bⱼ(x)
    Σ over roots x of exp(−B(x)) ≤ C n.

A uniform B(x) = o(n) would imply subexponential growth. The
[branching construction](../docs/maxwell-branching.typ) rules this
out even if one counts only children containing roots. Restricted
collinear inputs with N sites and N−1 roots realize N−2 successive
binary splits along one chain. Even the mean of B over their roots
grows at least linearly. The [linear precision estimate](../docs/maxwell-linear-precision.typ)
still pays for 2^j at level j.

**Paper.** At level J every component is star-shaped about a unique
root. Let D(N,j) be the largest number of occupied children of one
component on restricted N-site inputs. For n ≥ 2 and
J(n)+15 ≤ j ≤ 500(n+1)²−21, the same construction gives

    M(n)+1 ≤ D(n+1,j) ≤ M(n+1).

Splitting one charge of a maximizer into two nearly cancelling
charges puts all M(n)+1 resulting roots in one connected sublevel
set at j and separates them all at j+1. A polynomial or subexponential
bound on this one split is already equivalent to the corresponding
bound on M. A different allocation of shares would have to account
for such a split as well as long chains, or use a smaller family
that still captures the maximum.

Even with [positive charges on one rational curve](../docs/maxwell-positive-trees.typ),
2m+4 fixed sites can realize any ordered rooted tree with m leaves
and no single-child internal nodes, for large m and split levels as
in (1). Use all retained descendants of one component through the last
scheduled split, then contract single-child edges. The whole array
satisfies the margins for a polynomial count. Rules seeing only the
ordered tree up to n levels past each allocation can still incur
linear cost on a branch.

**Perturbing along a line.** For every array at least three quarters
of a [fixed list](../docs/maxwell-strength-lines.typ) of O(n) dyadic
directions u give mean count O(n(1+log(n/ℓ))³) on *every* interval
of length ℓ in [−1,1], for the strengths qᵢ(1+s uᵢ). The paper
also controls the number and length of exceptional intervals at
each count threshold. Even one such interval can contain s = 0.

A [different list](../docs/maxwell-moving-list.typ) of O(n) dyadic
directions u in [0,1]ⁿ gives a pointwise bound for three quarters
of its entries on each array. For strengths qᵢ(1+s uᵢ) it gives

    Z(s) ≤ n^C (1+log(1/|s|))⁸    for every 0 < |s| ≤ 1.

No other times are excluded. This includes singular isolated roots.
Retaining a fixed fraction of a maximum somewhere on a successful
line with |s| ≥ exp(−exp(o(n))) would give subexponential growth.
The [trajectory count](../docs/maxwell-moving-arrays.typ) also treats
polynomial motion of the sites and strengths and controls the total
variation and singular events. It gives no lower bound on |s| for
retaining the original count.

**Only two charges need vary at given spacing.** Take n sites in the
unit ball with gaps ≥ exp(−L), L ≥ log(n+2), and strengths in [−1,1].
Sample any two strengths in a square of side exp(−H) as in the
[two-charge estimate](../docs/maxwell-two-strengths.typ). With
B = L+H+s, H,s ≥ 0, the isolated count exceeds n^C B³ with
probability at most exp(−s). If a fixed site off their line has
nonzero charge the [neighborhood estimate](../docs/maxwell-robust-pair.typ)
also handles small adversarial changes after sampling. Removing
spacing from even the mean bound at H = 0 would settle the problem.
Shrink a regular maximizer near the origin and add two distant
sites. Every old root then persists throughout the square.

For [one varying strength](../docs/maxwell-one-probe.typ), fix
a radical expression independently of the sample. It must be
nonidentically zero on the physical branch. On its zero set the
cost is 2^(a+k) times a polynomial in the term count, degrees,
absolute exponents, n and the log scales.
Here a is the rank of the parity differences and k bounds the
additional rank of large terms after a projection at each root.
At the given spacing one may take k ≤ 1. This includes a polynomial
bound in the plane of planar sites. Exceptional parameters remain.

### One sampled charge in space

The next estimates are on paper. Put a probe t at zero and use n
fixed sites. The angular equation x × F(x) = 0 for the fixed field
F is independent of t. An equilibrium also requires
t = −‖x‖ x · F(x). Remove zero strengths from the active list.

* The [surface classification](../docs/maxwell-angular-surfaces.typ)
  has no margin assumptions. Off a common line through the probe,
  a surface requires pairing the entire active list by inversion
  at one squared radius s, with pⱼ = λpᵢ, λ = s/‖pᵢ‖² and
  qⱼ = −√λ qᵢ in every pair. Then a whole sphere is angular
  and an open interval of t gives infinitely many equilibria.
  Without pairing at most 3 · 2^(n+1) (3n)² strengths can give
  infinite counts. On a common line, write pᵢ = bᵢ e for a unit
  vector e. With at least one active label, a surface occurs
  exactly when both signs occur among qᵢ bᵢ.
* On a nondegenerate conic through the probe the
  [angular jet theorem](../docs/maxwell-conic-probe.typ) and
  [robust count](../docs/maxwell-robust-probe.typ) give n^C B
  at the site and conic margins there. On
  [two coplanar lines](../docs/maxwell-two-line-probe.typ) the
  isolated count costs n^C (1+B)⁴ with just the gap bound. These
  are tail bounds as above, allowing arbitrary fixed strengths
  in [−1,1]. The two-line estimate keeps the other data fixed.

For the following spatial bounds use N = n+2, L ≥ log N,
B = L+H+s. Sample uniformly in any interval of length exp(−H)
in [−1,1]. Use sites of norm at most two with gaps at least
exp(−L). The active fixed sites have triangle double areas at
least exp(−L), also allowing the probe as a vertex. Write
z = c ± i R v for each active fixed triangle of circumcenter c,
radius R and real unit normal v. The table gives a cost A with
the following consequences under each paper's hypotheses.

* Except with probability at most exp(−s), all equilibria are
  finite in number and the count is at most exp(C A). The same
  holds simultaneously under the indicated perturbations in
  each paper, including at singular zeros.
* The expected count before changes is at most exp(C A)
  evaluated at s = 0.

| Paper and additional hypotheses | A |
| --- | --- |
| [Spatial probe](../docs/maxwell-spatial-probe.typ), active magnitudes ≥ exp(−L), b as below | κL + b + log B |
| [Very weak charges](../docs/maxwell-weak-probe.typ), dist(z · z, [0,∞)) ≥ exp(−L) | (κ + √N + log⁸ N)L + L² log N log(N(B+Λ)) |
| [Arbitrary strengths](../docs/maxwell-spatial-strengths.typ), same contact distance requirement | N^(5/6) L² log N log²(N+B) |

Here κ is the cyclic threshold crossing bound of the paper,
also for the inverted list in the second row. It can be O(n^(2/3)).
In the first row b is the maximum number of active sites with
absolute bilinear squared distance ≤ exp(−L) to one z, or one
if there is no triangle. In the second, Λ is the log ratio
of largest to smallest active magnitude, zero with no active
sites. Inverse polynomial tetrahedron volumes through the probe
suffice for the contact distance test at L = O(log N).
In the last row L = O(log N) and polynomial H+s give
exp(O(n^(5/6) log⁵ n)) with no strength ratios in the estimate.

**The angular step.** A [projection estimate](../docs/maxwell-sphere-collars.typ)
charges a logarithmic loss for approaching an exceptional squared
radius when all active magnitudes have margins. For weak charges
the [winding proof](../docs/maxwell-critical-windings.typ) tests
sign changes against nearly stationary values of the potential
on a ruling. [Using both projections](../docs/maxwell-uniform-radii.typ)
keeps the cost polynomial in the log inverse gap to repeated
site radii for fixed geometry. The
[charge-independent proof](../docs/maxwell-weak-collars.typ)
combines this type of sign control with Green levels on an
auxiliary curve. The last row of the table separates the analytic
precision from the geometric cost in that construction. All three
rows still exclude some probe values.

### Complex packets and exit laws

Specify one open half-plane through zero per
radical. On a compact curve of genus g, the [curve bound](../docs/maxwell-packet-curves.typ)
for a sum of M meromorphic coefficients times products of radicals
gives total isolated multiplicity at most 200(M+1)³ A(A+g) in one
packet. After reducing powers modulo two, A is one plus the sum of
the degrees of the radicands and the degree of the pointwise maximum
of the coefficient pole divisors. For a square system in fixed
dimension with polynomially many terms of polynomial degree, the
bound is 4ˢ times a polynomial in n if the parity differences within
all but one row together span dimension s over the two-element field.

On an algebraic surface a single radical equation in one packet
has [angular area](../docs/maxwell-packet-area.typ) bounded by a
polynomial in the degree of the surface and the sizes and degrees of
the data. This is the integral of |d arg U ∧ d arg V| for two rational
functions U,V. Both arguments can instead be log moduli. Replacing
only one can give infinite area.

For [two equations in x,y](../docs/maxwell-nested-packets.typ) take
the first to be B(y)x = A(y) where A and B use m radicals in y.
In the second equation allow those radicals and k further radicals
in both variables. For bounded x degrees of the new radicands and
polynomial input degrees and term counts, the isolated complex
multiplicity costs 2ᵐ times a polynomial in m+k. This counts all
choices of the first m signs and one packet for the k others.

**Exit from a physical start.** Normalize nonzero strengths by
|q₁| = maxᵢ |qᵢ| = 1. With four-column margin exp(−L) including
infinity as above, two fixed linear
combinations of the six components of the inverted field H give
a [curve through all equilibria](../docs/maxwell-polar-area.typ).
Each packet has area at most exp(O(L)) in ‖H‖ ≤ 2. On the normalized
curve take any regular level 1 < r < 2. The sum of harmonic measures
from physical starts in ‖H‖ < r assigns mass at most exp(O(L)) to each
packet on ‖H‖ = r. With L = O(log n), a common list of exp(o(n))
packets capturing mean exit probability exp(−o(n)) would give a
subexponential count. For [positive examples](../docs/maxwell-polar-entropy.typ)
at this margin, from one simple physical start and with probability
at least 1−ε over the rows, every list of N packets has mass at most
C(ε)(1/log n + log(N+1)/n). Some single packet still has mass at
least c(ε)/log n. This rules out a uniform fixed share for one start.

**Positive charges with arbitrary ratios.** At L = O(log n)
take Dᵢ = −log qᵢ with maximum charge one. At a real equilibrium x
let h be the distance to a nearest charge of size at least n^(−B),
capped at one. For fixed ε > 0 and B ≥ 1 count the sites with

    Dᵢ ≥ ε n log(n+2),    ‖x−pᵢ‖ < n^(−ε) h.

If this number is at most b, the [local estimate](../docs/maxwell-positive-dispersion.typ)
counts all such x, including singular solutions, at cost

    n^O(1) 2ᵇ ∑_{j ≤ 100ε n} binom(n,j).

In particular, o(n) sites per ball of radius n^(−ε) for every
fixed ε > 0 gives exp(o(n)), even if all sites approach a line.
The [moment argument](../docs/maxwell-positive-moments.typ) uses
small fixed-order derivatives at each remaining real start after
the jet exceptions below. It chooses weights anew for each start
while keeping the output list common to all the starts.

The [grouping argument](../docs/maxwell-clouds.typ) partitions
labels by the site columns and monitors squared distances at successive
scales. At L = O(log n) a positive fraction of the labels lie in
groups with common exit half-planes with probability bounded below.
The number of groups is O(√n log n). For subexponential growth by
this argument one would like all but o(n) labels covered on an event
of probability exp(−o(n)).

**Concentration in one chart.** For N real equilibria mark one
normalized branch per start and let g be the sum of their positive
Green functions in ‖H‖ < r. The [Green domain estimate](../docs/maxwell-green-charts.typ)
gives at most (1+F) exp(O(L)) occupied components at a regular level
of g > F or ‖H‖ < r exp(−F). If N > (1+F) exp(C L), a single piece
near a real position has at least N exp(−O(L)) starts at Green value
≥ exp(−O(L)) from one point, using the Green function on the piece
itself. The projection in one coordinate covers area ≥ exp(−O(L)).
All but possibly one radical stay near their positive real directions.
These are complex curve domains, distinct from the real precision tree.

The [sweeping estimate](../docs/maxwell-exit-exceptions.typ)
works at individual launches. Choose the lower domain V at F as
above and take g ≥ F′ > F. For a holomorphic map of norm at most
one on V the images of all points where *some* exit packet has
harmonic measure ≥ p lie in balls with total radii at most

    C 2ⁿ exp(−p(F′−F) / ((1+F) exp(C L))).

The packet and even its defining half-planes may vary with the point.
One choice of centers on the surface works for all such maps.

At L = O(log n) suppose (F′−F)/(1+F) ≥ exp(c n) for fixed c > 0.
Off balls with sum of projected radii ≤ exp(−exp(c n/4)), put
fᵢ = Gᵢ/Gᵢ(Q) at launch Q. For [at least δn² pairs](../docs/maxwell-pair-rank.typ)
and every |λ|+|μ| = 1 the chance of |λfᵢ+μfⱼ| ≥ n^δ at exit is
at least δ. Two independent exits simultaneously give determinants
of modulus ≥ n^(2δ) on Ω(n²) pairs with probability bounded below.
The proof also allows multiplying exit values of the fᵢ by
exp(h(Q)−h) for h real harmonic on the lower component, continuous
on its closure with h(Q)−min h ≤ B log n for fixed B.
The supremum version uses
boundedly many pairs to cover all launches on a connected upper
set of diameter ≥ exp(−n^m), for fixed m ≥ 1.

In inversion coordinates center at a physical mark and let R be
the supremum of distances from it in the lower component, with R at
least inverse polynomial. If the upper component reaches R n^(−γ)
for a sufficiently small fixed γ > 0, it must [cross a shell](../docs/maxwell-shell-axes.typ)
spanning a polynomial factor. Each connected passage follows one
of boundedly many complex null lines to inverse polynomial relative
error. A positive fraction of all inverse site chords must be
within inverse polynomial angle of its real normal. For positive
charges at an exponential count the same alternative holds at
a selected equilibrium along a subsequence in ordinary coordinates,
with R set by the distance exponents of polynomially strong sites.

The [Green jet test](../docs/maxwell-green-jets.typ) uses the
same two polar rows. At L = O(log n) take J = n^(2/3)L, jet order
up to (log n)ᶜ with sufficiently small c, and a regular level
F between exp(n^(9/10)) and twice that value. One success anywhere
on the closure of a component forces diameter in z smaller than
exp(−nᴬ) for every fixed A at large n. The smaller level in (27)
there leaves at most exp(n^(5/6+o(1))) exceptional starts. For
real charges all remaining starts have small real jets as in
(24) and (25), with a separate rule for the nearest site.
The real conclusion need not follow from a failed test at a
nonreal position.

**At much smaller field levels.** Put Dᵢ = −log |qᵢ|. The
[transfer test](../docs/maxwell-contact-transfers.typ) builds a
directed graph on labels with Dᵢ ≥ 10T. Edges require the field
from stronger sites to approach a specified span at two or three
exact contacts, with a restriction on signs. At L = O(log n),
C₀L ≤ T = o(n), one may delete o(n) weak labels. If the remaining
depths are polynomially bounded and each vertex reaches o(n)
vertices the count is subexponential. The
[version for arbitrary depths](../docs/maxwell-transfer-depth.typ)
changes the sign test. It suffices there to take C₀L ≤ T ≤ n^(2/3) log n
with both the deletion count and largest reachable set of size
o(n^(1/6)/log⁵ n). The graph hypothesis can fail even for
[positive arrays](../docs/maxwell-transfer-graphs.typ) with
polynomial site margins. Some reachable set can retain linear size
after every sublinear deletion.

The [fixed marker estimate](../docs/maxwell-fixed-marker.typ)
replaces reachability by outdegree. For L = O(log n), T = n^(2/3)
log(n+2) and polynomially bounded Dᵢ, o(n²) edges suffice. With
arbitrary depths choose R₀ = 100T. It suffices for each source below
n^c R₀ to have at most b = o(n/log¹⁰ n) outgoing neighbors below
R₀ n^(c(b+3)), for an absolute c and the switch allowance of
Theorem 2 there. The [polynomial windows](../docs/maxwell-polynomial-window.typ)
instead take both cutoffs to be fixed powers of n. With
n^(2/3) log(n+2) ≤ T ≤ n and the extra potential test, the
logarithm of the count is O(B log³ n + √(n B) log^(9/2) n)
when deletion of f vertices leaves maximum outdegree r,
where B = n^(2/3)L + T + 1 + f + r. The choice of deletion can
depend on the start.

For polynomial depths the [pair winding estimate](../docs/maxwell-pair-windings.typ)
controls the exits while two specified distances stay small.
An [exponential count](../docs/maxwell-pair-escape.typ) at L = O(log n)
would require Ω(n²) trapped transfers accessible from a **single
physical start**. For 0 < α < 1/8 take T = n^β with
max(2/3,8α) < β < 1. At a field level as small as exp(−exp(c n)),
the chance from a selected transfer of reaching the field boundary
before either log distance depth falls to T/2 must be ≤ exp(−n^α).
The two log gradients must nearly oppose each other on sets of
positive logarithmic projection area. A single
[trapped annulus](../docs/maxwell-trapped-pair.typ) occurs on actual
polar curves with inverse polynomial margins and zero field exit
probability at level exp(−n^(6/5)). It supplies no physical start.

The [boundary comparison](../docs/maxwell-pair-jensen.typ) works
at L = O(log n) without a strength margin. Put ℓ = log(n+2),
K = C₀ℓ⁹, B = ⌈exp(n^θ)⌉ and Xᵢ = max(K+1, 2Dᵢ/3 + C₁ℓ).
Take 0 < θ < 1/4 and 3/4 + θ < ρ < 1. On any connected set
of spatial diameter ≥ exp(−B²) with the sum of the marked Green
functions at least exp(5n^ρ), at every point

    ∑_{Dᵢ ≤ B} (min(sᵢ,Xᵢ) − K)₊ / (Xᵢ − K) ≤ 1 + 20/B.

Here sᵢ = −log |Gᵢ|. If two terms are positive no truncation
is needed. For a label j with 3K ≤ Dⱼ ≤ B, sⱼ > K and field
contribution of norm ≥ exp(−a), a ≥ 0, every other sᵢ with
Dᵢ ≤ Dⱼ is at most K + O(a+ℓ). The proof compares many
polynomial tests to a single measure at the loss of a contact.

**Suppression of weak terms.** At the same site margins, use
0 < d < β ≤ 1 and max(5/6, 1−(β−d)/2) < α < 1. On any connected
set of spatial diameter ≥ exp(−n^p) at g ≥ exp(n^α), with g the
marked Green sum and p ≥ 1 fixed, for all sufficiently large n,

    Dⱼ ≥ n^β    ⇒    ‖qⱼ Cⱼ/vⱼ³‖ < exp(−1.5 n^d),
    ‖∑_{Dᵢ < n^β} qᵢ Cᵢ/vᵢ³‖ < exp(−n^d).

There is no restriction on how many stronger terms remain.
The [radial continuation argument](../docs/maxwell-radial-suppression.typ)
allows d arbitrarily close to β by taking α sufficiently close to one.
For example β = 1, d = 0.80 and α = 0.92 work. This is an improvement
in the field error. The count above still needs a small retained set.
The [normal equation proof](../docs/maxwell-normal-suppression.typ)
for d < β/2 and α > max(5/6, 1−β/2+d) keeps the true square at j.
It can solve for two additional pole
coefficients and recover them by the scalar identity (43).
This improves the range of the [active pole proof](../docs/maxwell-active-minors.typ)
and the [earlier exponents](../docs/maxwell-signed-core.typ).
Solving one row near an active pole gives a [Taylor coefficient](../docs/maxwell-null-graph.typ)
of the restricted field through order O(n) of magnitude at least
exp(−C n t) at radius exp(−t), under (1) and (2) there with
t ≥ C A. The cost is independent of the depth of the pole.
On the exact cone, the [exterior field modulo the contact column](../docs/maxwell-active-height.typ)
has the same lower bound in supremum norm under exterior
clearance, even at the vertex.

The [thin contact test](../docs/maxwell-thin-height.typ) applies
at sⱼ ≥ n^0.995 and field norm ≤ exp(−n^1.01), with no lower
bound on the term at j. Under the chart and normalization
hypotheses (1) and (3) there, a holomorphic scalar on the cone
graph with the exterior roots has log modulus ≤ −n^1.0088 at the projections, with circular
mean ≥ −n^1.0077 at the launch. Its sign consequence requires
the model to separate the launch from the walls in (24).
A wall defined only by sⱼ does not automatically survive projection.

**Reading a depth from the projected field.** Keep the site
margins and the diameter lower bound exp(−n^p) above. Take
ℓ¹⁰⁰ ≤ r ≤ n^(1/250), Y = n/r⁴ and g ≥ exp(Y). The
[near-linear cutoff](../docs/maxwell-deep-suppression.typ) gives

    Dⱼ ≥ n r²⁰    ⇒    ‖qⱼ Cⱼ/vⱼ³‖ < exp(−1.5 n r),
    ‖∑_{Dᵢ < n r²⁰} qᵢ Cᵢ/vᵢ³‖ ≤ exp(−n r).

For each r this also holds at all but exp(2Y) marks. The proof
projects a cap at sⱼ ≥ 2Dⱼ/3 − n r^1.25 onto Gⱼ = 0. On the cone
write z = yⱼ + y ν(t), Cⱼ = y Bⱼ and use the bounded row L on page three
of the [radial estimate](../docs/maxwell-ruling-data.typ) with L Bⱼ = 1.
For the remaining list I with Dᵢ ≤ n r⁵ put F = H_I ∧ Bⱼ and λ = L H_I/y,
where H_I denotes the sum over I. In the chart of (11) of the
[near-linear cutoff](../docs/maxwell-deep-suppression.typ),
|y| > exp(−ℓ⁴) and λ recovers −qⱼ/vⱼ³ up to relative error ≤ exp(−n r⁵/2).

The [differential tests](../docs/maxwell-euler-probes.typ) permit
up to two other poles to be removed as the center varies. The
[sign estimate](../docs/maxwell-folded-priority.typ) compares the
tests on overlapping charts by deleting low Taylor coefficients.
On [each ruling](../docs/maxwell-ruling-data.typ) use only the
differentiation operators on F, deleting zero, one or two labels
with sᵢ ≥ n^0.002/5 at each deletion and keeping all remaining
squares nonzero at the center. In the polynomial chart each such
test has a coefficient of magnitude ≥ exp(−C n ℓ) through order
O(n). F and its first angular derivative
control y ∂ᵧλ + 3λ/2. This permits [varying a weight](../docs/maxwell-convex-bands.typ)
with log |λ| and log |y| in the [normal coefficient test](../docs/maxwell-visible-activity.typ).
At the [scales used here](../docs/maxwell-activity-scales.typ),
the exit list has size at most exp(n/r^4.5) and carries mass
at least exp(−n/r^4.5) under the launch and chart conditions there.

**Keeping the actual depth.** On a compact family with retained
list I containing the anchor take R ≥ n, sᵢ ≤ R on I and
‖H_I‖ ≤ exp(−n^c R) for the fixed large c in the
[normal wall theorem](../docs/maxwell-normal-wall.typ).
If sⱼ ≤ m for j in I and sᵢ ≤ T ≤ n for all other retained
labels, a launch at sⱼ ≥ m − 10⁻⁶τ admits a sign test supported
at sⱼ ≥ m − τ/10. Use the size and width bounds there. The log
cost is O((X + ℓ√(n ℓ X))ℓ²) for X = T + n^(2/3)ℓ + log R.
No omitted root needs a depth bound. There is also a two-contact
version. On nested polar components with inverse polynomial
diameter and the exponential level ratios on pages 22 and 23
some sⱼ must exceed n/ℓ⁸ with Dⱼ polynomially bounded.
A lower bound on activity is unnecessary for this conclusion.

With the same site margins and polynomially bounded Dᵢ one can
[omit both charges](../docs/maxwell-pair-omission.typ) in a
test at the exact contact. An exponential count requires Ω(n²)
pairs at one common squared physical potential. Only a possible
third contact column is free. With T = n^β, 2/3 < β < 1, the test
requires potential error ≤ exp(−T/500) and field error modulo
that column ≤ exp(−n^ρ/2), for fixed 0 < ρ < β, with the signs
and depth cuts in (2) and (3) there.

At 5β/6 < ρ < β the [transverse jet test](../docs/maxwell-contact-jets.typ)
adds simultaneous failures of minors through growing orders. Use
the Taylor matrices for each possible distinguished label in the
contact. At third distance depth d ≤ T^(2/3) the pair tests must
fail. At d ≥ T^(1/3) the triple tests must fail. Exponential growth
forces Ω(n²) witnesses of one kind at mutual distances ≥ n^(−C)
for all but an exponentially small fraction of starts. The exterior
signs may differ between witnesses.

**Two omissions at arbitrary depths.** With the same site margins,
one can [test windings](../docs/maxwell-cone-clearance.typ) to
depth D while two distances have depth at least K = C log⁹(n+2).
Use field norm ≤ exp(−D−20K) and exterior depths either ≤ D
or ≥ D+20K. The [ascent argument](../docs/maxwell-pair-ascent.typ)
uses this to control also the signs beyond the cutoff.
For fixed 2/3 < β < 1 and 0 < ρ < β, put T = n^β and S = {ℓ ∣ Dℓ < 10T}.
At a count ≥ exp(εn), the [promotion theorem](../docs/maxwell-marker-promotion.typ)
forces more than δ²n²/(2 log¹⁸(n+2)) pairs for all but
exp(εn/2) solutions, with some fixed δ > 0. Deleting at most
⌊δn/log⁹(n+2)⌋ vertices still leaves a larger degree. Endpoints
satisfy 10T ≤ Dᵢ ≤ n^B for fixed B. Each pair admits a path
from this solution with both field and squared potential error
at most exp(−exp(εn/100)). Neither label contributes to the
static fit above. For ρ > 5β/6 one obtains Ω(n²/log¹⁸ n)
separated jet failures. For a third label of depth > n^B use
the entire exterior field norm and require the jet tests only
with a pair member distinguished.

The [relative tests](../docs/maxwell-relative-contacts.typ) give
the same deletion and degree conclusion with different static
tests. Keep the exterior charges through depth n¹⁰⁰²,
with O(T) sign switches on S and O(T+n/log⁹ n) on the remaining
exterior list. Set M = T for a pair and M = T^(1/3) for a triple.
Take Λ to be the maximum norm of this exterior field on the ball
of radius exp(−10 M^(1/3)) about the contact. The sum of the
field error modulo the contact columns and the squared potential
error must be at most Λ exp(−M/2). Each omitted contact strength
has modulus at most Λ exp(−4M/3). Use the normalized Taylor tests
(4) and (5) there with **every** contact label distinguished.
At a triple at most one coefficient in the contact basis can
have modulus ≥ Λ exp(−M^(2/5)). Different edges may use different
signs.

With O(T+n/log⁸ n) switches allowed on the second list, the
[matching test](../docs/maxwell-matched-contacts.typ) permits
linear deletions and degrees under a discrepancy condition. At all
but exp(εn/2) solutions, each deletion leaves the following
obstruction. For some polynomial depth cutoff, take the deleted
labels or add the surviving neighbors of one remaining label.
A subset of these exceptional labels within the cutoff can each
reach depth > n^γ for fixed β < γ < 1 by paths as in (1) there.
Their collective drop of the clipped depths between one launch
and a common average of at most n+1 reachable points dominates
the changes on the rest of the prefix as in (2) there. Bounded
reuse of nearby matches as on pages six and seven rules this
out. Excluding the obstruction for one deletion of size ≤ δn
leaving maximum degree ≤ δn whenever such a deletion exists,
with fixed δ > 0, forces Ω(n²) relative contacts at each of
these solutions.

For [angular continuation](../docs/maxwell-angular-degree.typ),
invert about a strongest site and add one auxiliary charge
given by the negative of the physical potential, omitting it
at zero. For a weak label ℓ use the exterior angular equations
on complex spheres centered at its image. Let dℓ be the largest
degree of a connected normalized component over the squared
radius disk (2) there. For an integer 1 ≤ b ≤ n and Δ ≥ 1, if fewer
than b weak labels have dℓ > Δ, the count of such solutions is at most

    Δ exp(O(n^(2/3) log⁴ n)) ∑_{j ≤ ⌈C(T+b)⌉} binom(n,j).

Thus an exponential population would require exponential degree
at a linear number of centers, each with exponentially many
different sign words in a generic fiber on one component. This
uses polynomial logarithmic depths for the original charges.
The auxiliary charge may be arbitrarily small.

The [angular area argument](../docs/maxwell-angular-area.typ)
uses the same margins, depth bounds and centers. For a linear
number of the weak centers, a mixture over starting radii would
require Shannon entropy Ω(n) in the signs at the first exit through
the radial field threshold. This success has at least inverse
polynomial probability. The conditional probability of any common
list of exp(o(n)) words is exponentially small. These claims
use the starts and mixture of (5)–(8) there. They leave exits
through the outer radius uncontrolled and give no such entropy
bound at each separate launch.

In a near-null chart the [angular tests](../docs/maxwell-angular-blocks.typ)
bound the number of distinct visits and the list of possible
stopped packets outside probability n^(−M). The [normalization](../docs/maxwell-angular-normalization.typ)
uses lifted site margins. For the [moving zeros](../docs/maxwell-angular-clusters.typ)
write the inverse sites as p+εaᵢ in the fixed cap and use the
bounds on the strengths, chart and field in (1) there and the
preceding data. Let αᵢ and Aᵢ be the original and corrected zeros.
Suppose throughout the motion

    |Aᵢ−Aⱼ| ≥ c n^(−δ)(|αᵢ−αⱼ|+ε‖aᵢ−aⱼ‖),    0 ≤ δ < 1/2.

For 0 < β < (1−2δ)/10 the visit bound is n^(2δ+10β) and the list
bound its exponential, uniformly over the stops on page four.
The launch can be arbitrarily close to a moving zero. On the
other hand the four-column margin alone allows linearly many
simultaneous corrected collisions at a complex zero of the field.
In this chart [two distinct pairs](../docs/maxwell-angular-rigidity.typ)
within exp(−Q) in corrected position along a continuous path with
‖H‖ ≤ exp(−F) force angular diameter ≤ exp(−c T/n²), where
T = min(Q,F) ≥ C n^(5/2). The pairs can change on the path and
there is no strength floor.

The [harmonic constraint example](../docs/maxwell-reserve-obstruction.typ)
realizes exponentially small mass per packet on successful exits
in an auxiliary model. It imposes a proper projection, the radial
differential, positive distance signs at launch and real sites
satisfying the four-column margin. The launches are complex. For
every normalized exterior strength list, somewhere on the launch
interval the angular residual has norm at least exp(−n^C).
Consequently the construction does not realize a stationary
Coulomb curve.

A [disk example](../docs/maxwell-disk-exchange.typ) gives actual
squared distance ratios at polynomial site margins on a single
analytic disk starting at a real position. With no polar or field
condition, every packet can have exit probability at most
2^(−(1−ε)n), for arbitrarily small fixed ε > 0, with at most
three small labels at a time. Conversely take nonvanishing
holomorphic fᵢ with prescribed holomorphic square roots on a
compact bordered Riemann surface. Normalize functions and roots
to start at one. Use polynomial upper bounds, fixed linear rank and
boundedly many labels smaller than an inverse polynomial at exit.
If the expected maximum of log⁺(1/|fᵢ|) at exit is o(n log n),
exp(o(n)) packets capture probability 1−o(1). The examples have
maximum depth O(n log n).

Even a harmonic condition on a lift can change the answer.
In a [sparse example](../docs/maxwell-sparse-exchange.typ)
with genuine cone squares and polynomial base area, h starts at
least 1−n^(−a) and remains positive at exit with at least that
probability. Yet each packet has probability ≤ exp(−cn) of any
visit with h positive and radius ≥ √n. The additional marker
realizing h by a log distance uses an unramified cover of
uncontrolled degree. The probes obey the abstract sign test
hypotheses without the Coulomb equations or a real launch.

The [nested example](../docs/maxwell-nested-exchange.typ) has
n = 4m+2 and exponentially many distinct real marks with positive
roots. It meets the packet area and exit bounds at all regular
Green levels. For 0 < α < 1/40 some launch in a higher component
has wall value ≥ 1−O(n^(−α)), yet each packet has probability
≤ exp(−c n^(1−α)) at the lower exit. The projected probe is
artificial. At most 8m marks have first field block of norm
≤ exp(−20 n J) for any one normalized strength list, where
J = m n² log(n+2)/50. The construction replaces the polar rows
by a product equation.

The [hyperbolic estimate](../docs/maxwell-hyperbolic-visits.typ)
on a disk requires degree at least exp(c n log log log n) for
exponentially small probability of every packet and rational fᵢ.
Here the same polynomial bounds and small-label restriction hold
throughout the disk. On the actual polar component at L = O(log n)
let g_Q be the Green function from the single mark Q. For any fixed ε > 0,
at all but exp(εn) marks we must have

    ∑_p m_p min(C log n, g_Q(p)) ≥ c_ε n log log log n

for fixed large C, summing over the critical points of g_Q with
multiplicities m_p. In particular, genus plus boundary count
o(n log log log n / log n) on every marked component would suffice
for subexponential growth. No such topology bound is known here.

The [projection formula](../docs/maxwell-green-tangent.typ)
gives the same order of lower bound on the expected sum of
g_Q(p) over critical points p ≠ Q of a random unit complex row
applied to H, with multiplicities and no truncation. Use the
component of ‖H‖ < r exp(−F) at Q. The bound holds simultaneously
at any list of at most exp(εn/8) regular field levels 0 ≤ F ≤
exp(εn/8), subject to the level conventions there, outside a
single set of at most exp(εn) marks.

Even at a regular physical equilibrium a [flat field](../docs/maxwell-flat-exchange.typ)
allows this disk phenomenon with field and potential errors
≤ exp(−b n log n), including derivatives through a small linear
order, for arbitrary fixed b > 0. At the same potential every
weak pair and triple passes the earlier static tests on the
specified branches. The relative tests reject all the displayed
contacts with the indicated strong signs, independently of the
remaining weak signs. The disk construction imposes no polar
equations. A [ramified example](../docs/maxwell-ramified-exchange.typ)
also has degree exp(O(n)), polynomial area per packet,
exponentially small mass per packet and linearly many visits
to small distances except with exponentially small probability.
The auxiliary curve fails the polar equations even locally.
Its weighted Green critical count meets the lower bound above.

**Following one direction.** Suppose the squared distance ratios
along the closed component of a regular Green or field level F
are approximated by degree k homogeneous forms of one holomorphic
projective coordinate, up to a common factor. For fixed k use
the upper scale exp(O(L)) and the corresponding error in (11) of
the [directional estimate](../docs/maxwell-directional-ratios.typ).
For L = o(n) all starts on qualifying components together cost

    (1+F) exp(O(√(n L log(2+n/L)))).

This includes a sufficiently accurate rational parametrization of
the spatial coordinates as in (14) there. Other versions allow
separate cyclic control of moderate charges or use a single
complex launch. Even for a prescribed list of zeros the small
endpoint margin enters logarithmically in the **logarithm** of
the packet bound, at fixed h, m and D.

**Active weak charges.** At L = O(log n) take two labels with
Dᵢ/log n tending to infinity. In the inverted coordinates on
‖H‖ ≤ 3 require −log |Gᵢ| ≥ 2Dᵢ/3 − o(Dᵢ) for both at launch.
The [two-contact estimate](../docs/maxwell-active-shells.typ)
gives, for any fixed ε > 0, a common list of at most exp(εn)
exit packets from one input packet with probability at least
p(ε) > 0, also depending on the margin constant. No upper bound
on Dᵢ is needed for this launch estimate.

For [one active label](../docs/maxwell-active-pivot.typ) take
‖Aⱼ‖ ≥ exp(−a) and stop at exit or ‖Aⱼ‖ = exp(−b) with
a + log n = o(b), b = o(Dⱼ). For example in inverted coordinates
let the stopped positions stay in a ball of radius R n^o(1),
with R and 1/R polynomially bounded. If a growing number of
launches have separation ≥ R n^(−o(1)), one of them admits
an exp(εn) list of positive probability bounded below at exit.
The general scale test (5)–(7) there permits a harmonic weight.

Count real off-site equilibria x of polynomially bounded norm.
Take an exterior list at distances at least nR and let all
omitted charges have depths at least E, with E/log n → ∞ and
E, 1/R polynomially bounded. Under the two exterior tests
(6)–(11) of the [active shell argument](../docs/maxwell-active-shells.typ),
with uniform rates over these starts, the count is exp(o(n)). On the large Green component in the proof,
pages 21–24 exclude two simultaneous omitted contributions
in (15) of norm at least exp(−100J). Here J = √(E M₀) uses
the order, amplitude and tolerance costs M₀ on page 22.
The inner test excludes escape across a shell using the potential
and the bilinear square of its gradient. The outer one gives
transverse degree m₀(2m₀−2) for the polynomial approximation,
where m₀² log n = o(E). The tests allow arbitrary concentrations
of omitted sites within the margin constraint.

**Concentrated weak charges.** A [global count](../docs/maxwell-weak-interior.typ)
at four-column margin n^(−A) gives exp(o(n)) for all real equilibria,
including singular ones. In the unit ball take strong charges
in [n^(−A),1] with maximum one and weak charges of either sign
with Dᵢ ≥ E. For each fixed ε > 0 require o(n²) weak pairs with
chord direction in any cap of radius n^(−ε), uniformly in the axis.
Write ℓ = log(n+2). Either of two hypotheses suffices.

- There are m = n^o(1) strong charges with m³ℓ⁴ = o(E).
- They form b = n^o(1) groups with b³ℓ¹⁰ = o(E). Each group has
  diameter at most n^(−δ) times the lesser of one and its distance
  to the weak sites, for fixed δ > 0.

The second test can use linearly many strong charges. Both permit
linearly many weak sites in a ball of radius 1/n about an equilibrium.
An ingredient is a [positive residue estimate](../docs/maxwell-grouped-poles.typ)
for at most n complex points of maximum modulus 1/4 in b = n^o(1) disks of
radius n^(−δ). For n^(−A) ≤ Re cᵢ ≤ |cᵢ| ≤ nᴬ, some power sum
∑ cᵢ aᵢ^k has modulus at least exp(−d) for 1 ≤ k ≤ d = ⌈C bℓ²⌉.

**A sign test near an algebraic curve.** In fixed dimension
write Y = (y,t) and use the maximum norm. For a model finite over t with polynomial degree
and fiber size, roots aᵢ(t) counted with multiplicity and harmonic β,
put

    D_f = β(t) + ∑ᵢ log max(‖y−aᵢ(t)‖, exp(−f)).

Use B/2 ≤ D₀ ≤ 2B in the enlarged chart and D_f ≤ 0 at f = 4B
on the actual motion. If M bounds the count within distance one
in each fiber, the [distance priority theorem](../docs/maxwell-distance-priority.typ)
needs C M log(n+2) ≤ B ≤ nᴬ. Use its sector and size conditions
and continuous data on a compact bordered Riemann surface with Y
holomorphic in the interior. Here packets use angular radius π/5,
allowing up to three designated exceptions and no test at zero.
For each input packet a common list of at most
exp(O(√n (log n)^(7/2))) output packets has harmonic measure
at least exp(−O(√n (log n)^(5/2))) from every matching interior
point. The theorem allows approximate squares and at most three
small labels at a time. Half-plane inputs also require polynomially
many refined sector words for the actual squares as on page five.

The [area test](../docs/maxwell-model-area.typ) instead uses
a holomorphic approximation on the whole component of V, allowing
a finite branched cover. Require error ≤ exp(−C L) in z through
the boundary. Use a compact Riemann surface with meromorphic
coordinates of degree at most d, with no coefficient or genus
bound. For L = O(log n) and log(1+d) = o(n/log³ n), the marks
on such components number at most (1+F) exp(o(n)). The existence
of a holomorphic map to the model is part of the hypothesis.

For holomorphic harmonic f bounded by one on the complex ball of
radius four put J = ∇f·∇f with the bilinear product. For all
centers of norm ≤ 1 and all unit null directions suppose the
maximum of |f| on the corresponding complex line disk of radius
K^(−b) is at least exp(−K), with the absolute b and K ≥ K₀ of
the [null line test](../docs/maxwell-null-lines.typ). Then (f,J)
has a local finite projection of degree O(K³) over a target of
radius exp(−C K³ log K). The sign application uses K³ log n = o(E)
and the size, domain and radical hypotheses in (20) there.
For a [normalized real homogeneous harmonic polynomial](../docs/maxwell-null-gradient.typ)
of degree d ≥ 2 the log cost on a suitable plane is O(d² log d)
at unit norm. For a [series of real homogeneous harmonic polynomials](../docs/maxwell-harmonic-levels.typ)
with leading degree d and coefficient bound (1) there, the degree is O(d⁴ log D)
at every complex level of modulus ≤ D^(−bd)/4, with D = 10+d+H
and b as in that paper.

For a [scalar potential level](../docs/maxwell-scalar-levels.typ)
take a chart of radius R n^(−δ) about pⱼ with exterior charges
at distances at least R, with n^(−A) ≤ R ≤ 1. Require the positive
distance branches for those charges, their potential within
exp(−10E) of a fixed value and the central squared distance at
most exp(−10E) in modulus, with the size and exception conditions
on pages two and three. One exterior null moment of positive
order o(E/log n) and modulus at least exp(−o(E)) after the scaling
in (1) there suffices for the sign test. For E = ε n log(n+2)
and positive exterior charges the packing test (10) supplies the
moment if the total mass in (1) is at least exp(−o(E)). This
requires a fixed annular share and bounded occupancy on the
inverse sites at radius n^(−1/2). The chart assumptions must
hold throughout the motion.

For positive exterior charges normalize the weights to sum to one
and write aᵢ for the inverse sites in the unit ball. The
[pressure estimates](../docs/maxwell-moment-pressure.typ) give
a null moment of order o(n) and magnitude at least exp(−o(n))
when the second radial moment stays bounded below and every
limiting unweighted counting measure has support of Lebesgue
measure zero with connected complement. This covers a planar
limit with o(n) arbitrary outliers. A second version removes
the lower radial mass condition under scale and accumulation
hypotheses and gives magnitude at least exp(−o(n log n)) at
some positive order o(n).

The [axial tube estimate](../docs/maxwell-axial-tube.typ) couples
axial derivatives to transverse moments. For a tube of radius C/n
about a line through zero, the [contact theorem](../docs/maxwell-axial-contact.typ)
needs no count restriction. It gives an order o(n) and magnitude
≥ exp(−o(n log n)) if some axial coordinate has modulus ≥ c > 0
with weight ≥ exp(−C′n). Extras within n^(−γ) of finitely many
moving centers on the axis or of weight ≤ exp(−γ n log n)
are allowed for fixed γ > 0.

Under the same one-label and exception assumptions the
[logarithmic width estimate](../docs/maxwell-log-tubes.typ)
permits 1 ≤ nh with (log(nh))³ = o(log n). The
[shear argument](../docs/maxwell-shear-entropy.typ) extends this
to log(nh) = o(log n), still without a count restriction on the
chosen tube. Page 37 permits complex coefficients on other lists
under either full set of hypotheses on page two of the
[jet separation proof](../docs/maxwell-axial-jets.typ), including
the axis count, relative widths, separation and total absolute
weight. With boundedly many other axes the latter can be
exp(o(n log n)). The growing case requires exp(O(n)) and the
stated bound on the number of axes.

For fixed 0 < η ≤ 1 the [fixed power argument](../docs/maxwell-shear-transfer.typ)
gives κ = η/(512J), α > 0 and H depending on the data in Theorem 1.
It allows radius C n^(−1+α), with a moment of order between κn
and ηn and magnitude ≥ exp(−Hn). Use normalized positive weights
and the same lower bounds at one label. Each extra label must have
weight ≤ exp(−Hn) or be within exp(−H) of one of J axial centers,
including zero. For scalar transport at precision E ≥ c′ nℓ
take η small in terms of the chart and c′. Page 30 requires
log⁺(1/Z) + B_* ≤ TE/2 for positive mass Z, rival cost B_* and
the chart constant T there, as well as the rival axis hypotheses
when present. The proof does not give order o(n) at fixed α.

Under a row condition the [moving Turán estimate](../docs/maxwell-moving-turan.typ)
gives order o(n) and magnitude ≥ exp(−o(n log n)) for every fixed
0 ≤ α < 1/2 at radius C n^(−1+α). Use positive weights of sum one
and the extra labels of the logarithmic width estimate, with zero
among the finitely many moving centers. Require some label with
axial modulus ≥ n^(−o(1)) and weight ≥ exp(−o(n log n)). Partition
all nonexceptional labels into o(n) rows of sizes qⱼ. For fixed
ζ ≥ 0 and ε > 0 with α+ζ+ε < 1/2, allow axial errors C n^(−1−ζ−ε)
from row centers spaced by at least max(qⱼ,qₖ) n^(−1−ζ) for each
pair j,k. The estimate (1) there for a sum of q exponentials
with positive coefficients and complex frequencies loses at most
C(δ) q log(2+|c|/R) relative to the largest log magnitude outside
a fraction δ of a disk of center c and radius R.

[Averaging over scales](../docs/maxwell-turan-scales.typ) gives
more for the same positive exponential sums. For a uniform angle
and independent log radius uniform on an interval of length L,
the mean positive part of the deficit from the largest log
magnitude is o(q) as L tends to infinity, uniformly in q, the
frequencies, the coefficients and the location of the interval.
One can apply this to fixed sublists. Choosing a sublist after
seeing the test point needs another argument.

For radius h = o(1/√n), h ≥ 1/n, the [transverse count estimate](../docs/maxwell-transverse-width.typ)
requires |tᵢ| ≥ c > 0 and wᵢ ≥ exp(−C′n) at one label in either
list for fixed c,C′. Each extra label must lie within n^(−γ)
of one of finitely many moving axial centers
including zero, or have weight ≤ exp(−γ n log n), for fixed γ > 0.
It suffices that every cylinder of axial half-length u and transverse radius
rh contain at most C n u r^α + o(n/log n) tube labels, uniformly
for 0 < u,r ≤ 1 and some fixed α > 0. The logarithmic condition
(5) and (6) there also allows exceptional axial positions.

The [tilted test](../docs/maxwell-tilted-tubes.typ) works for
any h → 0 with nh → ∞ if the counts in balls of radius √(h/n)
away from axial coordinate zero are bounded, or under the
cylinder and weight test (6) and (7) there. No counts are needed
if transverse differences between tube labels away from axial
coordinate zero are o(1) times (axial distance + 1/n) as
in (5) there. Allow other labels tending to zero or of weight
exp(−ω(n)). Require a tube label with |tᵢ| ≥ c > 0 and
wᵢ ≥ exp(−C′n) for fixed c,C′. Each fixed 0 < β ≤ 1 gives κ,B > 0
and some moment of order in [κn,βn] of size at least exp(−Bn).

For [rescaled sections](../docs/maxwell-sheared-tubes.typ) at
widths 1/n ≤ h ≤ n^(−1/2−ε), require |tᵢ| ≥ c > 0 and
wᵢ ≥ exp(−C′n) at one label in either list for fixed c,C′.
Allow extra labels of weight ≤ n^(−γn) or within n^(−γ)
of finitely many axial centers for fixed γ > 0. Take weak limits
of tube counts divided by n in axial position, transverse position
divided by h and nth root of weight. Suppose for each such limit,
at Lebesgue almost every axial position, the transverse and weight
measure (5) there has no atom at positive weight level. Then some
moment of order o(n) has size at least exp(−o(n log n)).

In fact failure requires a set of axial contacts of positive
length. At each one the [supporting circle argument](../docs/maxwell-screw-tubes.typ)
forces the entire transverse set at the specified weight and
log potential to be finite. Each point with this weight must have
an atom, with a common positive mass bound at that contact.
Alternatively for 1/n ≤ h = o(1/√n), put N = nh and
Λ = log(n/(N²+log n)). The [finite scale estimate](../docs/maxwell-axial-entropy.typ)
gives the moment if the tube labels lie on o(n/log(2N)) lines
parallel to the axis, or within n^(−1−τ) of o((log n)Λ²/log(2N))
such lines for fixed τ > 0.

The [jet separation estimate](../docs/maxwell-axial-jets.typ)
permits finitely many rival axes with sines of angles θⱼ ≥ n^(−A)
to the chosen one, with complex weights of total variation
exp(o(n log n)). Require widths ≤ n^(−ζ) θⱼ for fixed ζ > 0
and the corresponding minimum width bound on the chosen list.
Without rivals an alternative is a slab of any width tending to
zero through the origin. Project in a direction in the slab plane
with the same lower bounds on a projected coordinate and weight.
If all subsequential limits of the projected counts divided by n
are singular, the moment conclusion holds. Failure even forces
count mass on the graph of the maximal limiting nth root of weight
as in (22) there.

The [surface test](../docs/maxwell-surface-pressure.typ) allows
separating supports, for example finite unions of closed Lipschitz
surfaces, under the second radial moment bound. More generally
adjoin (0,1) to the lifted data (aᵢ,wᵢ^(1/n)). In a Hausdorff
limit write K for the positions at height one. Under exponential
cancellation through a linear range the following nonzero points b
of K must form a set of σ-finite Hausdorff length. Require a
ball B(c,R) in the unbounded component of the complement of K,
touching b and satisfying −log d ≥ δ max(0,R−‖a−c‖) for every
limiting pair (a,d) and some δ > 0. The [exterior ball test](../docs/maxwell-tilted-pressure.typ)
gives unweighted limiting count mass ≥ cᵦ s on B(b,s) for all
small s. It does not require the second radial moment bound.

The [radial test](../docs/maxwell-radial-pressure.typ) detects a
positive-order null moment of order o(n) and size at least
exp(−o(n log n)) for normalized positive weights in the unit
ball. For example assume all radii are at least n^(−A) and that
each dyadic bin [r,2r) with N labels has at most C N s^d of them
in any cube of side sr, for some fixed d > 3/2. Only meshes
1/log log(n+2) ≤ s ≤ 1 are needed. This conclusion uses a
weaker size threshold than exp(−o(n)).

For [mixed limiting counts](../docs/maxwell-thin-pressure.typ)
assume radii in [n^(−A),1] and for every ε > 0 cover all but εn
of them by boundedly many moving bands [b,2b]. Rescale by any
radius in that interval and take subsequential limits of the
count divided by n on 1/3 < ‖y‖ < 3, testing against compactly
supported continuous functions. The same moment conclusion
holds if each such limit is the sum of a part locally satisfying
a ball bound C s^d with d > 3/2 and a part carried by countably
many sets of Hausdorff dimension < 1/2 or of dimension < 1 on
regular C¹ curves. This includes a purely atomic limit.
The [trace estimate](../docs/maxwell-trace-pressure.typ) allows
any countable union of Borel sets of dimension below one in the
second part. At [dimension one](../docs/maxwell-trace-endpoint.typ)
the entire limiting count in the planar argument can survive
as negative Laplacian mass, even on a set of length zero.
That construction uses a single projection.

More generally put Hₙ(x) = maxᵢ (x·aᵢ + log(wᵢ)/n). Exponentially
small null moments through a linear range of positive orders
force every locally uniform limit of Hₙ to have
[Hessian rank at most one](../docs/maxwell-pressure-rank.typ)
almost everywhere where the limit is positive sufficiently
near zero. Singular curvature remains possible. For signed
charges a [single exterior list](../docs/maxwell-signed-centers.typ)
of comparable magnitudes gives null moments bounded by
exp(−Ω(n log n)) through a linear range at linearly many
weak sites and nearby simple equilibria, omitting the nearest
charge. The same array has a separate high-order equilibrium
at the origin with all charges present.

The [connected transfers](../docs/maxwell-connected-transfers.typ)
go further. For n = 8m+1 and P = A n log n with fixed A > 0,
a single connected set on the smooth polar curve can have
‖H‖ < exp(−P) throughout and meet two simple full zeros on
each of 2^(4m) sign choices, including the physical one. This
gives no lower bound on harmonic measure. On the exact cone
of a single marker the [capacity estimate](../docs/maxwell-cone-capacity.typ)
confines motion at accuracy exp(−P) for P above
E = exp(C(n^(2/3)L+h)), with retained log strength depths
at most h. The diameter bound exp(−P/E) requires precision
that need not survive passing from a near contact to the cone.

For L = O(log n), the [near-cone theorem](../docs/maxwell-deep-cone.typ)
takes E = exp(C(n+2)^(5/6) log^C(n+2)) with no strength margin.
On any path with |Gⱼ| and ‖H_S ∧ Cⱼ‖ at most exp(−P) for P ≥ E,
the diameter in z is at most exp(−P/E). Retain a strongest label
1 and omit j ≠ 1 in S. The exact cone system has at most E zeros
per packet. On a component of g > F₁ of inverse polynomial diameter,
with regular levels F₁ ≥ exp(c n) F₀ and F₀ ≥ exp(c n), the full
field contribution of any label with Dⱼ ≥ 10E has norm below
exp(−min(Dⱼ/5, exp(c n/2))). This bounds the contribution even
when the corresponding squared distance is very small.

On the same component the [distance bound](../docs/maxwell-dormant-distances.typ)
gives −log |Gⱼ| ≤ E(1+exp(−c n/3)) whenever Dⱼ ≤ B = exp(c n/2).
Keeping just Dⱼ ≤ X leaves a field of norm ≤ exp(−X/6) for
10E ≤ X ≤ B. Restoring any further depth interval (X,Y] up
to B changes Taylor coefficients through order X/(20E) by at
most exp(−X/2) in norm. For fixed a,m ≥ 1 the
[active contact test](../docs/maxwell-active-cone.typ) needs
only connectedness and diameter ≥ exp(−n^m) at these levels.
Dⱼ ≥ exp(C log⁸(n+2)) suffices there to make the contribution
smaller than exp(−n^a). The [stationary witness argument](../docs/maxwell-active-witnesses.typ)
lowers the sufficient depth to n^C under the same hypotheses,
without a restriction on intervening strength scales. This
controls the field term, leaving the distance estimate separate.

For a [second label](../docs/maxwell-dormant-witnesses.typ)
i distinct from 1,j, take K = C₀√(n+2) log(n+2) and
P ≥ (1+Dᵢ) exp(C√(n+2) log⁸(n+2)). In the near-cone test at j
with i retained, the set of |vᵢ| for 2K ≤ −log |Gᵢ| ≤ 3K has
length ≤ exp(−n^m) for any fixed m ≥ 1, with C depending on m.
This holds for the union over all signs and all retained sets S
containing 1,i and omitting j. Hence a single missing radius
works for all of them.

For [polynomial depths](../docs/maxwell-polynomial-radii.typ)
put m equal to two plus the number of labels other than 1,i,j
with Dℓ < 3P and W = m² log(n+2) + m^(5/2) √log(n+2).
For T ≥ C W and P ≥ C W(1+Dᵢ), the possible depths
−log |Gᵢ| ≥ T in the same near-cone test have total length
at most exp(−T). This allows T = o(n) for m = o(n^(2/5)/log^(1/5) n).
At smaller T, Theorem 2 there requires smallness on an angular
disk outside a short set of radii, under its depth hypotheses.
The estimate with m = n−1 still needs too large a T to control
the sign count by this argument alone.

The [radial conductor estimate](../docs/maxwell-radial-conductor.typ)
allows T ≥ Cℓ⁹, ℓ = log(n+2), with P ≥ (1+D) exp(Cℓ³) and
D bounding the depths on the retained list, excluding j. The
set of log radii ≥ T has length ≤ exp(−exp(ℓ³)) even after
taking the union over pairs, signs and such lists.

At the same T the [interval criterion](../docs/maxwell-radial-gaps.typ)
gives the same length if 1+Dᵢ ≤ a < b ≤ P and log(b/a) ≥ C(ℓ³+m),
where m counts retained depths in [a,b) outside 1,i. The interval
may vary with the pair and list. With all other strengths arbitrary,
P ≥ (1+Dᵢ) exp(C √n ℓ^(7/2)) gives length ≤ exp(−n^p) for each
fixed p ≥ 1, with C allowed to depend on p.

The [radial quantile estimate](../docs/maxwell-radial-quantiles.typ)
uses no strength margin. In inversion coordinates center at the
start p. Let r be the mth smallest distance to the n−1 inverse
sites and put A = ‖z−p‖ and B = √|(z−p)·(z−p)|. For 2 ≤ m < n
and small fixed δ > 0, take k = min(n,⌈2m + Cδn⌉). Except for
at most exp(C/δ)(1+F)n^C ∑_{j=0}^k binom(n,j) starts, the chance
of reaching A ≥ n^(3δ) r and B ≤ n^(−δ) A before leaving g > F,
with at most k adjacent sign disagreements in the prescribed cyclic
order at every point along the way, is at least exp(−C/δ).
At an exponential count one can take m a small positive fraction
of n. Controlling motion near the null cone remains necessary.

For affinely spanning sites with nonzero strengths and P ≥ 1,
[complex coarea](../docs/maxwell-complex-coarea.typ) gives an expected
count at most (nP)^C in one packet at each fixed e^(−P) ≤ |λ| ≤ 1.
Use strengths qᵢ(1+λcᵢ) with cᵢ independent uniform in the complex
disk of radius 1/2. It also bounds expected projected areas with
multiplicity for log distance ratios in bands over the whole annulus. On
[actual solution annuli](../docs/maxwell-contact-annuli.typ), two log
distances can change by opposite amounts of order n log n while
their sum changes by o(1). This can happen even on simple branches
with inverse polynomial geometric margins.

The [precision version of the largest minor estimate](../docs/maxwell-pivot-precision.typ)
allows a bounded number of radicals per column. It requires full
row rank, independent complex disk inputs with bounded rescaled
densities, and a nonnegative Borel weight. For fixed dimension
and bounded degrees the expected weighted count costs a polynomial
in the input size and log relative inverse disk radius, times the
sum over signs of the separate weight suprema. There is no radial
cutoff in the area estimate. The transfer to fixed strengths is a
separate step.

**Prescribed strengths in three dimensions.** The
[spatial collar estimate](../docs/maxwell-spatial-collars.typ)
applies to n ≥ 3 sites in the unit ball with H ≥ L ≥ log(n+2).
Normalize the maximum absolute strength to one. Require every
strength magnitude and site gap ≥ exp(−L), every triangle double
area and every least singular value of four lifted columns
≥ exp(−H). The number of all equilibria is at most
2ᵇ H exp(C κ L). Here b uses the normalized projective triple
contacts in (2) there. In particular b + log H = o(n) suffices
at L = O(log n), even with very small positive defects from
collinearity or concyclicity. This argument does require those
defects to be nonzero.

**With margins.** The [potential cuts](../docs/maxwell-tilted-cuts.typ)
and [small-Hessian estimates](../docs/maxwell-small-hessian.typ)
on paper localize any exponential population under their site and
strength assumptions. Bounding the number of roots inside one small
ball and counting the exceptional implicit graphs in the
[rational tube argument](../docs/maxwell-rational-tubes.typ) remain open.
The height cutoff by itself does not pay for these margins.

The [contact corrections](../docs/maxwell-quartic-crossings.typ)
give a paper bound n^O(n^(2/3)+K) in space under the margins and
variation tests of Theorem 2. Separately, Theorem 3 gives
exp(O(n (log log n)²/log n)) for aligned equilateral triangles with
the stated margins and a common sign within each triangle. The signs
can differ between levels. This allows arbitrary individual site
displacements up to n^(−D₀n) with no lower bound on the resulting
four-site defects.

### Planar sites and circle contacts

The following estimates are on paper except for the indicated
symmetry plane bound. Use the logarithmic margin H ≥ log(n+2)
of the respective theorem, including lower bounds exp(−H) on
normalized strength magnitudes and site gaps or triangle areas.
For the distance thresholds in each paper the crossing number κ
can be O(√n), or bounded on a bounded number of bounded-degree
rational carriers.

* The [site plane](../docs/maxwell-plane-chart.typ) costs exp(C κ H)
  including planar multiplicities. Collinearity is allowed.
* Off the plane, the [inverse-distance chart](../docs/maxwell-infinity-chart.typ)
  and [Green function estimate](../docs/maxwell-green-poles.typ)
  give exp(O(κ d² H² (L+H))) at heights at least s in absolute value
  with normalized potential max(1,maxᵢ rᵢ³)|V| ≥ exp(−L). Here
  d = max(1,⌈2M/√(m²+s²)⌉) for radii in [m,M] of the tested
  triangles, with m²+s² > 0. [Varying any one strength](../docs/maxwell-potential-descent.typ)
  by a factor in [3/4,5/4] gives T exp(O(κ d² H³)) without the
  potential threshold outside a set of length C exp(−T), T ≥ 1.
* At fixed strengths, [one protected site](../docs/maxwell-single-anchor.typ)
  gives exp(C κ d H²) at all nonzero heights. The four-site
  determinants through that site must have modulus at least exp(−H).
  Here d = ⌈2M/m⌉ uses the tested radii *after inversion*. A separate
  endpoint estimate gives exp(O(√n (log n)^(3/2))) for the parabolic
  meshes with both endpoint tests in that paper.

The [cycle criterion](../docs/maxwell-line-blocks.typ) permits
collinearities and treats lines and circles in one incidence
test. For plane-spanning sites with rational data of polynomial
height and inverse polynomial strength margins, no four on a
circle, it gives a polynomial count on two lines. With arbitrary
collinearities the bound in a ball of polynomial radius is
exp(O(√n log n)), also globally under a total charge or dipole
margin. On two lines through zero the
[positive inversion grid](../docs/maxwell-inversion-grid.typ)
allows quadratically many four-site circles of positive power.
Require the quantitative margins there and that one is the only
common product of distinct nonzero coordinates on the two lines.
With either the neighbor condition or the imbalance condition,
the isolated count is polynomial at the prescribed strengths.
This counts all equilibria unless every nonzero level cancels.

For the parabola (t,t²,0) at X = 0 the
[Lean bound](Max/Hypotheses/PolyMax/Parabola/Fold/Count.lean)
for isolated roots off the site plane is m(m−1), where m counts
distinct t², without margins. At inverse polynomial margins the
[distance hull](../docs/maxwell-distance-hull.typ) gives n^O(1/δ)
outside |X| < δ(1+‖x‖²) under its angular mesh condition.

Off the plane and without margins, Lean counts the equilibria
[at each value of M₃](Max/Hypotheses/PolyMax/Parabola/Level.lean)
= Σⱼ cⱼ tⱼ³/rⱼ³: at most 2 binom(⌊(σ+1)/2⌋,2) for σ adjacent sign
changes in parameter order, and none at all when σ ≤ 2. A regular
equilibrium is a [transversal crossing](Max/Hypotheses/PolyMax/Parabola/Arc.lean)
of the cubic coefficient along an arc parametrized by M₃. The number
of values of M₃ that occur is not bounded by these statements.
[Four charges](Max/Hypotheses/PolyMax/Parabola/Four.lean) at distinct
parameters with nonzero strengths have at most two equilibria off the
plane when those are all regular. Without regularity the same bound
holds unless the four parameters sum to zero.
[Five charges](Max/Hypotheses/PolyMax/Parabola/Five.lean) have at most
eight, with no regularity assumption. The argument uses a family of
weights with one parameter up to common scale and does not extend to
six. For n ≥ 5 nonzero charges at distinct parameters the equilibria
off the plane number at most twice the
[dual polynomials](Max/Hypotheses/PolyMax/Parabola/Dual.lean), which
have degree at most n − 4 and satisfy conditions that are necessary
only. Their number is not bounded here. The bounds two and eight also hold
[off the plane of coplanar sites](Max/Hypotheses/PolyMax/Offplane.lean)
in general position: two for four nonzero charges at sites that are not
on one line or one circle, and eight for five at sites with no three on
one line and not all on one circle. An
[explicit array](Max/Hypotheses/PolyMax/Offplane/Sharp.lean) with two
collinear triples has infinitely many equilibria off its plane, so the
condition on triples is needed in some form.

To cross this strip, test quartets with |∑ tᵢ| ≤ n^(−B) for
reflection into two pairs or an angular gap
min |∑ ±√(1−tᵢ²)| ≥ δ. The following are sufficient cases for the
off-plane count. Each linked theorem specifies its tolerance for
reflection, mesh condition and strength hypotheses.

| Case | Bound |
| --- | --- |
| [Angular gap alone](../docs/maxwell-parabolic-strip.typ) | n^O(1/δ) |
| [One sufficiently unbalanced pair per reflected quartet](../docs/maxwell-parabolic-strip.typ), with the logarithmic relative margin | exp(O(n (log log n)²/log n)) |
| [Exact opposite pairs](../docs/maxwell-reflected-strip.typ) throughout | n^O(1/δ) |
| [Inverse polynomial imbalance](../docs/maxwell-pivot-area.typ) per reflected quartet, or the separated directions there | n^O(1/δ) |
| [One protected pair](../docs/maxwell-mixed-strip.typ) with tₐ² ≥ c for fixed c > 0, with N counting nearby squared parameters plus ⌈log(n)/r⌉ at radius r | n^O(N/δ) |
| [Exact reflected positions](../docs/maxwell-pair-profiles.typ) with the profile tests, including one nonzero pair sum at any scale | n^O(1/δ) |

The [loop at two adjacent levels](../docs/maxwell-parabolic-loop.typ)
controls arbitrary sign choices and arbitrarily small departures
from cancellation. Under the margins of Theorem 1, the top two
levels s and s+h in t² are complete with h sufficiently small.
If the other levels are at most (1−r)s the isolated count is at
most exp(O((log n)²/√r)) for (log n)/√r ≤ n. At fixed r, a fixed
number of intervals of relative length n^(−ε) for the other
levels gives a polynomial count. A separate version uses a
single unpaired top level.

**More general pair sums.** For exact reflected parameters ±aₗ,
write the strengths as ±bₗ + σDₗ with max |Dₗ| = 1. Under the
quartet geometry above, [pairing the levels](../docs/maxwell-paired-levels.typ)
and [testing both parities](../docs/maxwell-profile-resonance.typ)
handle additional cancellations. The [folded potential](../docs/maxwell-folded-potential.typ)
gives n^O(1/δ) for *any fixed positive number* of nonzero Dₗ, without
a minimum relative size among them. The exponent depends on that
number. With k nonzero Dₗ the [growing support estimate](../docs/maxwell-folded-amplitudes.typ)
requires k + 2Bₖ ≤ n/100 for Bₖ = 3·2ᵏ(7k)³. It gives
n^O(2ᵏk³/δ) at every 0 < σ ≤ 1, subexponential
if 2ᵏk³ log n = o(nδ). It allows a sufficiently small tail. For
very small σ the [approximation theorem](../docs/maxwell-folded-approximation.typ)
allows o(n) significant levels with (log n)/δ = o(n) and smallness
depending on the support. It gives a polynomial count at O(log n)
significant levels for fixed δ.

For very small σ the [orbit argument](../docs/maxwell-orbit-interpolation.typ)
removes the need for compatible pairings under its coefficient tests.
The [residue tests](../docs/maxwell-folded-residues.typ) give
n^O(K/δ) for 0 < σ ≤ exp(−n^(2000M)) with M sufficiently large and
K−1 omitted levels, K ≤ n/100. Omission affects only the choice
of the two incident levels. All other levels still enter the side
sizes and the sums. In each chart for two remaining levels, either
the interval between them or its exterior may supply
a nonempty side of size d. Sizes one and two suffice on their own.
There is a separate test at d = 3. For d ≤ 2h+3 it also suffices
that the first h moments of H₀ over both sides have modulus at most
exp(−n^(100M)). The coefficient tests there remain alternatives.

For 0 < σ ≤ exp(−n^(2M)), the [cluster estimates](../docs/maxwell-folded-clusters.typ)
give subexponential counts under either of two tests on the pairs
of levels left unresolved by the scalar bound. Both require real w
in every unresolved chart. The first allows up to (5/4−ε)m such
pairs on m levels with the two logarithmic bounds
(3) and (4). The second permits growing groups under (5)–(8).
Theorem 3 uses no test on the unresolved pairs. It gives n^O(1/δ)
simultaneously for all normalized D under (26)–(29) on close pairs
of levels and their odd strengths, allowing a fixed number of extra
levels. The underlying quartet and charge margins still apply.

**Tight triples.** Under the individual charge and quartet margins,
[triples of levels](../docs/maxwell-parabolic-triples.typ) give a
polynomial count for cᵢ + n^(−B){0,1/3,1}, separated centers and
B sufficiently large, with all charge signs. This example uses only
two complete levels in every tested quartet. More generally the
cost is n^O(N/δ) under (2) or (4) there, with N one plus the number
of complete levels outside the triples, N ≤ c_* n, and the stated
angular alternative. The [projective test](../docs/maxwell-reversed-triples.typ)
allows reversed shapes with sufficiently different widths or
a slope mismatch, at the same asymptotic cost. The
[sparse reversal estimate](../docs/maxwell-sparse-reversals.typ)
adds a prefix and interval bound to N under an integer allocation
condition. All three estimates allow arbitrarily small pair sums.

For [dense reversals](../docs/maxwell-dense-reversals.typ) take
n = 6m and inverse levels c + g/m + n^(−B)(1−v), 1 ≤ g ≤ m, with
v = 0, t, 1. Under the size and quartet margins in Theorem 1 there,
the bound is exp(O(n log log n/log n)) in either example.

- Use t = 1/3 in the first half and 2/3 in the second, m even,
  with arbitrary signed strengths in range.
- Use t = 1/2 throughout, prescribing only |bₗ| = uₗ^(5/2) at
  the middle levels, where uₗ is the squared parameter and bₗ
  the odd part of the two strengths.

These bounds count isolated real equilibria when every pair is
exactly opposite and all real equilibria otherwise.

**Single grids with variable even parts.** Use both parameters
±√uₗ at each level, strengths dₗ ± bₗ, and Aₗ = √uₗ bₗ. Retain the
individual size and unintended quartet margins of each paper.
The following permit arbitrary dₗ in range and count isolated
real equilibria at zero even amplitude, all real equilibria otherwise.

- The [cyclic estimate](../docs/maxwell-cyclic-levels.typ) gives
  exp(O(n log log n/log n)) for uₗ = c + 0.001 tan θₗ with
  0.49 ≤ c ≤ 0.51, θₗ = lπ/(40k), |l| ≤ 17k and |Aₗ| = a sec³ θₗ.
  Use the odd signs or the sign test there.
- The [arithmetic estimate](../docs/maxwell-arithmetic-levels.typ)
  gives exp(O(n^(3/4) log n)) for an arithmetic progression of
  inverse levels in [2,3] with |Aₗ| = a uₗ³ and arbitrary signs.
  It allows small errors and fractional linear images. With an
  odd number of levels the exponent becomes O(√n (log n)^(3/2)).
- The [local sign estimate](../docs/maxwell-local-signs.typ)
  gives the shorter exponent for either parity, allowing relative
  errors of 10⁻⁴ in the gaps and the normalized cube roots on
  page two. For example, take uₗ in [1/4,3/4] with gaps within
  that relative tolerance of 1/n and (|Aₗ|/a)^(1/3) within the same
  tolerance of one. This example costs a polynomial when every
  other |dₗ| attains the maximum. In general the second bound
  n^O(1+b) uses the longest run b below the threshold in (2) there.
- The [varying profile estimate](../docs/maxwell-smooth-levels.typ)
  allows polynomial ranges of the gaps gₗ and aₗ = |Aₗ|^(1/3).
  Require the growth tests (2) there and consecutive ratios close
  to one for gₗ and aₗ²/gₗ, with the margins on page two.
  At a level i passing (4) let Mᵢ(r) count other levels within r
  times the full span and let b be the longest run failing (4).
  The count costs n^O(J) for J = min(1+b, Mᵢ(r)+⌈log(n)/r⌉)
  at 0 < r ≤ r₀. The refined count is exp(o(n)) for J = o(n).

The [cube estimate](../docs/maxwell-folded-cubes.typ) tests how
many contact triples fit in a small cube. Its
[extension to all amplitudes](../docs/maxwell-folded-range.typ)
uses an additional test at nonreal cube roots. It requires at
least one strong node per level. If a strong node T is followed
by j_T weak nodes in cyclic order, put r = Σ max(j_T−b,0) and
L′ = (b+1)⌈K log(n)/ρ⌉ for cube occupancy K and side ρ.
Under the tests on pages 2 to 4, L′ = o(nδ) gives 2ʳ exp(o(n))
off-plane roots with multiplicity on the positive lifts. For
the random examples there this gives a subexponential count
at fixed quartet gap with polylogarithmic weak runs, even
when one charge per level vanishes.

[Varying one bₕ](../docs/maxwell-one-strength.typ) gives n^O(1/δ)
outside polynomially many intervals of total length at most exp(−nᴶ)
for any fixed J ≥ 1. The same intervals work for all sufficiently
small σ and every D. With D fixed another set works for every
0 < σ ≤ 1. The individual charge and gap margins remain in force.

[Varying the first two odd strengths](../docs/maxwell-stationary-arcs.typ)
removes a set of area at most exp(−nᴶ) in their plane. Outside that
set the same bound works for all even components at once, with
arbitrary nonzero amplitude in range. The geometric and individual
charge conditions still apply. [Common curves](../docs/maxwell-folded-curves.typ)
of the two folded sums at first order require a line and exact
pairing by a reversing projective involution. There is no exclusion
in the odd strengths in that classification, which assumes all
are nonzero.

**Tests and limitations.** The [pencil and rational disk bounds](../docs/maxwell-pencil-jets.typ)
give a quantitative nonvanishing coefficient away from reflection
under the stated variation hypotheses. At an enabled nonreflected
contact the [radial order](../docs/maxwell-linear-contact.typ) can
nevertheless reach 2⌊cn⌋+5, with inverse polynomial margins. This
example is on complex sheets. For the [Walsh interpolation test](../docs/maxwell-walsh-support.typ)
at folded contacts, fixed evaluation powers and a sufficiently small
denominator degree allowance force every nonzero multiplier passing
the full test to use exponentially many sign characters.
Even with unrestricted support such tests can all vanish at the same
regular physical equilibrium.

**Unit signs without a quartet hypothesis.** Use parameters in
[−1,1] and count isolated roots in all of space. The following
paper results allow arbitrary signs except where specified.

| Parameters and signs | Bound |
| --- | --- |
| [Include zero](../docs/maxwell-symmetric-grid.typ), gaps ≥ c/n and at least ⌈(n² log n)^(1/3)⌉ parameters of each sign | exp(O(n^(2/3) (log n)^(4/3))) |
| [Reflected pairs without zero](../docs/maxwell-symmetric-grid.typ), positive gaps including the gap from zero comparable to 1/n, some pair with equal charges | exp(O(n^(8/9) (log n)^(19/9))) |
| [All pairs opposite](../docs/maxwell-opposite-grid.typ), no zero, positive gaps including the gap from zero ≥ n^(−A) | n^O_A(1) |
| [Opposite endpoints with equal charges](../docs/maxwell-endpoint-resonance.typ), endpoint magnitudes bounded below, gaps comparable to 1/n | exp(O(n^(3/4) (log n)^(9/4))) |

The third row counts only isolated points even on X = 0, where
curves of equilibria can occur. The first three rows cover every
unit signing of the reflected equally spaced grids of step comparable
to 1/n, with or without the central site.

### Splitting near critical curves

**Near singular critical curves.** With no three sites collinear
and no five concyclic, the [angular tests](../docs/maxwell-angular-descent.typ)
give a polynomial bound near a zero of the Hessian that is also a
critical point and passes the tests. The bound covers arbitrary
sufficiently small perturbations. The neighborhood can depend on
the entire original array. The paper also treats a family of failed
edge tests on a mirror. The [mirror obstruction](../docs/maxwell-mirror-obstruction.typ)
excludes a uniform positive lower bound for the cycle corrections
specified there, even at simple spatial equilibria of nearby arrays.
It requires the correction itself to be subharmonic on holomorphic
disks and uniformly bounded away from contacts.

**Flat contacts on a critical circle.** The [continuation argument](../docs/maxwell-resonant-cuts.typ)
counts all isolated roots after arbitrary perturbations of size
exp(−C H) of a fixed inversion of a dominant alternating square
and weaker balanced quartets. With the separations and strength
bounds on page two, the count is at most exp(C H) for concentric
coplanar groups and exp(C √n H) at different heights. Taking
H = O(log n) permits inverse polynomial perturbations even when
the exceptional contact tests fail at every group. Two quantitatively
independent quadratic forms allow arbitrarily small remaining weights and
additional weak groups under the stated geometry.

For a [fixed circle with seven groups](../docs/maxwell-anchor-tubes.typ)
whose nonzero quadratic forms span the traceless plane, a separate
argument allows an arbitrary weak tail at fixed clearance from the
circle. It needs rank two along the circle. The count in a fixed
tube is at most exp(C √n) when the motions and weighted tail mass
are at most n^(−C). It is polynomial for the profile curves on page
three or for general profiles with size at most exp(−n^C). The
tail sites need no mutual separation for the tube estimate. The
global version on page 24 strengthens the hypotheses outside it.

**Opposite pairs in a mirror.** A [Wronskian test](../docs/maxwell-mirror-wronskians.typ)
on the original N pairs bounds the isolated count after sufficiently
small arbitrary motions near any compact rank-two part of the mirror
locus. The paper bound is exp(C κ L)(1+P) for crossing number κ,
logarithmic margin L and jet budget P. It is subexponential at
inverse polynomial margins and polynomial jet budget. The test can
fail even for rational balanced groups. The random versions give
local and global estimates under the respective hypotheses on page
five. A one-parameter change works locally for arbitrary initial
strengths in range. The resulting neighborhood need not contain
the initial array.

**Local mirror counts.** [Sparse motions](../docs/maxwell-mirror-valency.typ)
preserving a common mirror cancellation except on b pairs cost
exp(O(N^(2/3) log N + b)) at inverse polynomial margins near the
rank-two locus, without a jet test. For [pairs on two parallel lines](../docs/maxwell-mirror-line.typ)
with odd N, dense normal motions cost exp(C L). The same holds for
longitudinal motions with the extra separation of the original
strength magnitudes. In both cases the strengths stay opposite
within each pair.

For [sharp splitting](../docs/maxwell-mirror-splitting.typ), use
the base hypotheses on page two there. In particular N ≥ 4, no two
whole pairs lie on a line and no three whole pairs lie on a circle.
At one ordinary point of a rank-two arc of projected degree above
10,000 N, the sharp local counts are 4N−5 for unrestricted motions, 3N−1 with two fixed planes
under the additional projection hypothesis, and N−1 with fixed sites.
Here ordinary excludes the discrete Wronskian set. Each number is
attained by simple real roots or as the multiplicity of one real
root. The examples also show that an arbitrarily small field on
an implicit graph need not give a close low-degree rational arc.

**Tight groups of sites.** For m [clouds](../docs/maxwell-coherent-clouds.typ)
obeying the center, moment and direction tests on page two, the
outer region costs at most min(2ᵐ(m+1)^C, exp(C m^(2/3) L)) on
paper. Here L controls the margins on the centers and the first
two moments. Individual strengths may be arbitrarily large. For
singletons and pairs centered at a member, add one root per inactive
pair for a global bound. In particular n = 2m sites in pairs give
base √2 up to polynomial factors, or a subexponential bound for
L = o(m^(1/3)). The required cloud radii depend on L. A single
larger cloud can carry the full maximum inside its cutoff.

## Other exact checkpoints

- [Neutral counts](Max/Hypotheses/PolyMax/Challenge/Neutral/Maximum.lean)
  obey M(n−1) ≤ M₀(n) < M(n) for n ≥ 2. A count k occurs under the
  regularity hypotheses exactly when k ≤ M(n) and either k ≤ M₀(n)
  or k+1 ≡ n (mod 2). [Integer witnesses](Max/Hypotheses/PolyMax/Challenge/Attainment.lean)
  realize this entire spectrum.
- [Gluing](Max/Hypotheses/PolyMax/Challenge/Gluing/Maximum.lean)
  gives M(n)+M(m) ≤ M(n+m−1) for positive sizes. In particular a
  five-site example can be repeated at a cost of four new sites.
- [Finite decision](Max/Hypotheses/PolyMax/Challenge/Decision.lean)
  specifies an executable M(n). This is an exact finite search with
  impractical worst-case sizes. A finite table cannot certify the
  universal asymptotic bound.
- [Adaptive stress](Max/Hypotheses/PolyMax/Challenge/Record/Adaptive.lean)
  retains the full difficulty even when all roots meet very severe
  small-field and directional tests on suitable records.
  Conditioning arguments must control the cost of transferring to a
  different array.

## What would change the assessment

1. Show that the share of one signing is polynomial on the full
   integer family, or construct a sequence violating every power.
   Either would settle the question.
2. Obtain a uniform exponential saving on *all* those inputs. In the
   current estimates one must pay either for geometry, for missing
   strong labels or for an exceptional set of perturbations.
3. Bound the negative part of U(y) for an explicit family reaching
   beyond the current geometric or strength conditions. Check that
   the argument retains cancellation between nonreal positions.
   Improving the degree bound alone cannot change the order of D(n).

See the [PolyMax guide](POLYMAX.md) for the physical definitions and
[the December handoff](POLYMAX_HANDOFF.md) for the research priorities,
worked examples and limits of the current arguments.
