#set document(title: "Polynomial Maxwell. Distances, splitting and stability")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Polynomial Maxwell

Fix $N>=1$ distinct sites $p_i in RR^3$ with nonzero real strengths
$q_i$. Count isolated zeros of
$
  F(x)=sum_i q_i (x-p_i)/(norm(x-p_i)^3)
$
away from the sites. Does a uniform polynomial in $N$ bound this count?
#link("https://arxiv.org/abs/2607.27197")[Arathoon, Ball and Kvalheim]
disprove the proposed $(N-1)^2$ bound with five positive charges.
#link("https://arxiv.org/abs/2609.03965")[Enciso and Peralta-Salas]
give finiteness and an exponential bound where the signed inverse-cube
sum is nonzero. Mixed signs permit equilibrium curves. The worst-case
polynomial question remains open in this work.

== Three ways to constrain a large example

*Distances.* Count only the isolated equilibria that see at most $K$
distinct distances to the sites. Lean gives $(K+1)^6 8^(K+3)$.
For $N>2K$ it also gives $O(K^6)$ independently of $N$.
Pages two and three sharpen this on paper to $O(K^4)$, or $O(K^3)$
if $N>=3K$ or if no four distances at a counted root agree.
In particular, for $N>=5$ there are at most 30 such centers with one
or two distances. These counts allow arbitrary signs.

*Splitting.* The argument in #raw("maxwell-splitting.typ") moves just
one site with all strengths fixed. One of two opposite displacements
retains at least the original isolated count, with every zero regular.
For positive charges, page five combines the local estimate there with
the represented two-radius theorem. Across all the one- and two-distance
centers together, at most $O(N)$ nearby roots can emerge under this
generic displacement. Linear growth here is attainable.

*Stability.* Independent relative increases of the strengths, uniform
in $[0,epsilon]$ with $0<epsilon<=1$, give an expected isolated count
$
  O(N(1+log(N/epsilon))^3).
$
The constants are independent of site geometry, signs and strength
ratios. A large count must be sensitive even with sites fixed.
Page six describes the remaining obstruction.

*Evidence.* These notes give mathematical arguments. The Lean results
on counting are in #raw("proofs/Max/Hypotheses/PolyMax"). The
two-radius and nested jet results are in the sibling #raw("Electrostatics") directory.
Lean proves the one-site count comparison. The local upper bound and
probability estimates are on paper.
The absolute Lean bound $8^(N+3)$ supplies a fallback for all signs,
including fields with nonisolated zeros.

#pagebreak()
= Counting by the distances seen at a root

For a fixed set of centers, assign the same label to sites with the
same distance function on that set. With $K$ labels, one inverse
distance variable per used label suffices. Retain every site's radial
equation, even for sites sharing a label. The sum of squares of the
radial and field residuals has degree at most eight in at most $K+3$
variables. A physical isolated equilibrium lifts to an isolated zero,
since nearby inverse distances stay positive.
In #raw("Lift.lean"), #raw("labeled_equilibrium_bound") gives $8^(K+3)$ by the polynomial counting argument.

*Changing labels.* Suppose each root sees at most $K$ distances.
If more than $K$ functions remain distinct on a finite set of roots,
choose $K+1$ of them. Each root belongs to a pairwise bisector.
The difference of squared distances is affine and nonzero somewhere
on the set for each chosen pair. Each nonempty cut lowers affine
dimension. Three stages with at most $(K+1)^2$ children each suffice.
Lean checks the resulting $(K+1)^6 8^(K+3)$ in #raw("Bisectors.lean").

== The polynomial regime

Assume $K>=1$ and $N>=2K+1$. Fix any $2K+1$ sites. At each counted
point some triple among them is equidistant. Their common
bisector must be a line since no three distinct collinear points
lie on a sphere. On a line parametrized by arclength, squared distances
are $R_i (t)=(t-a_i)^2+b_i^2$ with $b_i>=0$. Two distinct profiles
agree at most once since their difference is affine. If there are
more than $K$ profiles, every counted point forces an agreement
among any fixed $K+1$. Otherwise combine the projected field numerators
over each profile before applying the oscillation argument. Lean checks
the resulting $(2K+1)^3 dot 2(K+1)(12(K+1)^2+1)$ in
#raw("RadialCount.lean").

*Sharper line count on paper.* Fix an integer $s>K$. With at least $s$
profiles select any $s$. At each counted point there are at least
$s-K$ equal pairs since a class of size $m$ supplies at least $m-1$.
With fewer than $s$ profiles, each field component is a linear combination
of $R_i^(-3/2)$ and $(t-a_i) R_i^(-3/2)$ from at most $s-1$ profiles.
By #link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira, Theorem 2],
a nonzero combination has at most $2s-3$ zeros off the poles, including
when some $b_i=0$. If all three vanish identically, no root on the
line is isolated. Thus any line contributes at most
$
  L_K = min_(K<s<=2K) max(floor(binom(s,2)/(s-K)), 2s-3) <= 4K-3,
$
using $s=2K$ for the inequality. The whole count is bounded by
$binom(2K+1,3)L_K$. At $K=2$, taking $s=3$ gives $10 dot 3=30$.
#pagebreak()
= When the count drops to cubic

*More sites.* Count incidences with triples from all $N$ sites. Each
root supplies at least $N-2K$ triples, since $binom(m,3)>=m-2$ for
every class size $m$. More precisely write $N=u K+v$ with $0<=v<K$.
Moving a site from a larger class to a smaller one until sizes differ
by at most one can only decrease the triple count, by Pascal's identity.
Allowing empty classes, we obtain the upper bound
$
  frac(binom(N,3)L_K,(K-v)binom(u,3)+v binom(u+1,3)).
$
For $N>=(2+c)K$ at fixed $c>0$ this is $O_c (K^3)$. Indeed one can
already use $min(N,3K)$ sites and the simpler triple estimate above.
For $K=2$ the bound tends to 12 as $N$ grows.

== Fewer ties at a root

Restrict to roots at which no four sites are equidistant. Select
$2K+1$ sites. Each counted root lies on at least $K+1$ pair bisectors
with multiplicity. Call a plane rich if it is the bisector of at least
$K/2$ selected pairs. There are $O(K)$ rich planes. Away from them
each incident pair has at least $K/2$ other incident pairs on different
planes. Thus each root lies on $Omega(K^2)$ indexed intersections.
Among $O(K^4)$ pairs of bisectors each intersecting pair of distinct
planes gives a line with at most $L_K$ roots. This gives $O(K^3)$.

On a rich plane the reflected pairs are disjoint. Let $h>=1$ be
the number of unmatched sites. There are $K+(h+1)/2$ distance profiles
on the plane, so at least $(h+1)/2$ mergers are required. Two paired
profiles cannot merge without a four-way tie. In each class of $m$
profiles choose $m-1$ pairs joining different profiles. Each pair
involves an unmatched site and its bisector cuts the plane in a line.
There are at most $h(2K+1)$ indexed pairs available. Double counting
gives $O(K^2)$ roots per rich plane, hence $O(K^3)$ in total.

In fact only ties of four concyclic sites need be excluded here. Two
reflected pairs lie in a common plane through their parallel segments.
If all four are equidistant from a point, that plane cuts its sphere
in a circle. If the selected sites have $C$ concyclic quadruples,
each such quadruple can tie only on its perpendicular axis. Applying
$L_K$ on each axis gives the unconditional estimate $O(K^3+K C)$.

#pagebreak()
= Reflection planes and the limit of a line cover

*Bounded circle and line occupancy.* Suppose at most $B$ selected
sites lie on any circle or line, for fixed $B>=3$. Then the cubic
bound holds even with four-way ties. Assume $K>=B$ since smaller
$K$ are covered by the quartic estimate. Retain the argument away
from rich planes on page three.

On a rich plane with $h>=K/(4B)$ unmatched sites, count all pairs of
distinct profiles. There are $O(K^2)$ possible pairs and at least
$(h+1)/2$ agreements at each counted root. Each agreement occurs on a
line with at most $L_K$ roots. Thus the total on this plane is $O_B (K^2)$.

Only $O_B (1)$ planes have fewer unmatched sites. Indeed, for two
such distinct planes, let $T$ be the composition of their reflections.
Each reflection carries every matched site to another selected site.
By injectivity, at most $h+h'$ selected sites fail to map back into
the selected set under $T$, where $h,h'$ are the two unmatched counts.
At least $2K+1-B(h+h')>B$ sites therefore remain in the set through
their first $B$ iterates. Parallel planes would give a nonzero translation
and $B+1$ distinct collinear sites. For intersecting planes choose a
surviving site off their axis. Its iterates lie on a circle, so the
rotation has order at most $B$. The acute or right angle between the
two planes is at least $pi/B$, since the rotation angle is twice the
angle between the planes up to sign. Packing disjoint spherical caps
of radius $pi/(2B)$ about chosen unit normals proves the claim.
Each remaining plane costs at most $O(K^3)$ by counting all pairs of
distinct profiles, since at least one pair agrees at any counted root.

== A family with cubically many candidate lines

For odd $m>=3$, take two regular unit
$m$-gons at height zero rotated by $plus.minus theta$ and an aligned
regular $m$-gon of radius $r>0$ at height one. Here $3m=2K+1$.
Each of the $m$ vertical mirror planes has $K+1$ profiles. In one
such plane their horizontal projections are $cos(theta+2pi i/m)$
for $0<=i<m$ and $r cos(2pi j/m)$ for $0<=j<=(m-1)/2$.
Equating a lower and an upper profile gives a line of slope equal to
the difference of these projections up to sign. For generic $theta,r$
all these slopes within a plane are distinct, since no two expressions
agree identically. No such line is vertical. Thus $Theta(K^3)$ distinct
entire lines consist of points with at most $K$ distances. This obstructs
a quadratic cover by lines based on distances alone. It says nothing
about how many of these points are equilibria.

#pagebreak()
= Two distances allow only linear splitting

*Corollary on paper.* Assume positive strengths and $N>=5$. Select all
isolated equilibria seeing at most two site distances. Around each choose
a disjoint small closed ball free of sites and containing no other zero.
Fix any one site. For almost every direction $e$, move just this site
by $+t e$ and $-t e$ in two trials. For all sufficiently small $t>0$,
the average of the two counts in the union of balls is at most
$30 dot 2^37 N$. Either trial alone therefore has at most twice this
bound there. Roots away from these balls are outside the assertion.

== Turning a flat potential into a positive rule

At one selected center $a$ let $d$ be the degree of the first nonconstant
Taylor term of $sum_i q_i / norm(x-p_i)$. Put
$
  R_i=norm(p_i-a), quad R=min_i R_i, quad u_i=(p_i-a)/R_i, quad
  w_i=frac(q_i/R_i,sum_j q_j/R_j).
$
For unit $v$, the coefficient of $s^ell$ in the potential at $a+s R v$
divided by its value at $a$ equals
$
  sum_i w_i (R/R_i)^ell P_ell (u_i dot v).
$
This follows from the Legendre generating series. For $1<=ell<d$ it
vanishes for every $v$. By the spherical harmonic addition formula,
the zonal functions span each layer. Thus the positive rule has radii
$R/R_i$ and exactness through $d-1$. Inversion exchanges the nearer
physical shell with the outer shell of the rule.

Set $m=floor((d-1)/2)$. With two radii the inner mass is positive.
#raw("TwoRadius.rank_bound") in #raw("KernelTwoRadius.lean") gives
$(m+1)^2 < 2^35 N$, since the outer Gram rank is at most its site count.
With a single radius exactness on squares makes evaluation injective
on spherical polynomials through $m$, giving $(m+1)^2<=N$.
Consequently $(d-1)^2<2^37 N$ in both cases. The splitting estimate
bounds the local average by $(d-1)^2$. Summing over the at most 30
centers proves the corollary.

== Why the order in N cannot improve

The positive example in #raw("maxwell-splitting.typ") attains
$(d-1)^2$ at a single center on at most $(d+1)^2$ sites for every
$d>=2$. The one-radius rank bound forces these site counts to grow.
This gives linear growth along a sequence. Prescribing many lower-order
Taylor coefficients simultaneously, as in #raw("NestedJet.lean"), is
a different perturbation. The one-site estimate imposes no such bound
on a carefully tuned perturbation of all strengths.

#pagebreak()
= What a worst-case example would have to do

*Independent distances (Lean).* Fix any countable set $S$ of constants,
for example the real algebraic numbers. For $N>=3$, moving any one
chosen site suffices to preserve or increase the isolated count, with
all new zeros regular and *no* two distinct monomials in the distances
at any zero having ratio in $S$. Thus even for prescribed strengths,
ties can be excluded by taking $1 in S$. For two sites balance itself
fixes the ratio.

Indeed write $G$ for the stationary field, $r_i$ for its site distances,
$d$ for the moving distance and $q$ for its strength. At a root,
$norm(G)^2 d^4=q^2$. Eliminate $d$ by taking fourth powers. The factor
$R=norm(G)^2 product_i r_i^4$ has a finite nonzero limit at every pole,
so an identity of the form $R^m product_i r_i^(a_i)=C product_i r_i^(b_i)$
forces $a_i=b_i$ at every pole. Also $R$ is nonconstant. At a farthest
site its own cleared factor has zero derivative, while the remaining
product increases strictly outwards. Thus $m=0$. Every nontrivial
relation holds only on a null set by analyticity. At a root the
displacement is a smooth function of position, so these null sets
remain null in displacement space. The selection in
#raw("Genericity.lean") avoids them all at once.

*Fragile under strength changes.* By #raw("maxwell-graph.typ"), if the
isolated count is $M$ with $M/N$ sufficiently large, it can be cut below
$M/2$ by independent relative increases bounded by
$N exp(-c(M/N)^(1/3))$ for a small absolute $c>0$ whenever this width
is at most one. Indeed the probability bound with failure probability
$1/2$ already suffices. By #raw("maxwell-signed-grid.typ") even a finite
grid can witness this drop.

== Counting in one component is equally hard

Put $S(x)=sum_i abs(q_i)/(norm(x-p_i)^3)$ and let $r(x)$ be the nearest
distance. The argument in #raw("maxwell-conditioning.typ") gives
polynomially many components of $norm(F)<tau r S$ meeting the zero
set even at $tau=exp(-N^k)$ for any fixed positive $k$.

Lean proves #raw("polynomial_iff_occupancy") in #raw("Reduction.lean").
For *every* positive threshold schedule $tau(N)$, counting regular
roots in one component has the same polynomial difficulty as counting
all isolated roots. Add four positive charges at the vertices of a
distant regular tetrahedron. With strengths proportional to the cube
of its radius they contribute a large prescribed inverse-cube mass
but arbitrarily little field and derivative on a fixed compact set.
Connect the selected roots by compact paths avoiding the sites.
Choose the mass first for $tau(N+4)$, then the radius. The roots
persist nearby, all in one component. First moving one site as on
page one incurs no loss. Thus any component bound $B(N)$ gives a
global bound $B(N+4)$, preserving a polynomial exponent.

Even bounded distance ratios allow linear occupancy. Lean places $m>=1$
prescribed regular roots on one open radius using at most $4m+2$
positive sites on the unit circle. If their radii are below
$R<=1/2$ with $512R<tau$, the entire closed ball of radius $R$ is in
one component and all distances on it lie in $[1/2,3/2]$.
