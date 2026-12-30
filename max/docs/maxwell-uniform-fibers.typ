#set document(title: "Uniform fibers on Coulomb charts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let ap = link("maxwell-ambient-packing.typ")[ambient packing theorem]
#let pa = link("maxwell-polar-area.typ")[polar area proof]
#let ds = link("maxwell-deep-suppression.typ")[suppression theorem]
#let ne = link("maxwell-nested-exchange.typ")[nested example]
#let ii = math.upright("i")
#let diam = math.op("diam")
#let card = math.op("card")
#let grad = math.nabla
#let pp = math.bb("P")
#let ee = math.bb("E")

= Uniform fibers on Coulomb charts

The #ap gives finite maps near the small values
of two rows of the field. The projection of
the curve to one complex parameter may depend
on the center and the precision. Here we can
use the same parameter for *all* centers and
all sufficiently fine scales on a chart.

The parameter is a linear combination of the
position, the roots and the individual field
contributions. We use the same coefficients
even where the list of exceptional roots
changes. The terms beyond position can have
arbitrarily small weight at a corresponding
cost in precision. For the full small field
we also obtain a covering result with position
alone. A triple contact shows why this
distinction matters for the finite maps.

Our argument uses a curve of bounded degree
relative to the log precision. A random
projection can have critical points anywhere
on the curve. We bound the total diameter of
the parts with small differential. This
allows clearance simultaneously over every
parameter value, without a union bound over
a fine net of centers.

We give applications to weighted visits and
to high Green levels. These are paper results.
They do not yet give a sign count along all
the connected pieces at such levels.

#pagebreak()
= Data

Use pages two through six of the #ap.
Let $L>=ell=log(n+2)$ for large $n$, and use
real sites $p_i$ in the unit ball of dimension
three with least singular value at least
$e^(-L)$ on every four distinct columns among
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1)
$
with zero middle block at infinity. Use
$0<abs(q_i)<=e^L$, $abs(q_1)>=e^(-L)$ and
a list $I$ of sites including the anchor $1$.
With bilinear products and Hermitian norms put
$
  z in CC^3, quad b_i=p_i-p_1, quad k_i=norm(b_i)^2, \
  u=z dot z, quad G_i=1-2 b_i dot z+k_i u=v_i^2!=0, \
  C_i=(z-u b_i,z times b_i), quad W_i=q_i C_i / v_i^3, \
         H=sum_(i in I) W_i, quad P=A H .
$
The two unit rows of $A$ are chosen on the
simultaneous event of the #ap, of probability
at least $1-e^(-n)$ for independent uniform
complex unit rows. Everything below is
conditional on this choice.

Allow both signs of each root. Write
$
  V=((v_i,W_i))_(i in I), quad Xi=(z,V).
$
For $J subset.eq I without {1}$ of size at most
three let $xi$ denote the subtuple consisting
of $z$ and the blocks indexed by $J$. The
open graph is smooth, with local coordinates
$z$. We exclude every root zero, including
when clearing denominators.

#pagebreak()
= Coarse charts and one parameter

Take $X>=L$ and a center $xi_0$ on the
open graph, requiring
$
  norm(xi_0)<=e^X, quad
  abs(G_i (z_0))>=e^(-X) quad(i in I without J).
$
Use $R=e^(-B_0 X)$ for sufficiently large
absolute $B_0$ as in the #ap. A chart
$cal(C)$ uses $norm(xi-xi_0)<=R$ with one
ordinary determination of each remaining
root, fixed on $norm(z-z_0)<=100R$. Use
$a cal(C)$ for the enlargement by factor
$a<=10$ in $xi$. There is no further sign
restriction on $J$. A center in $cal(C)$
below may be *any* point of that chart.

On this enlarged chart
$
    H=H^0 (z)+sum_(i in J) W_i
$
with the ordinary sum $H^0$ holomorphic.
The ordinary blocks, the sum and their first
derivatives cost $e^(C X)$ also on the larger
position ball. The same bound holds for
$norm(Xi)$ on $10 cal(C)$.

Fix $h_0>=X$ and $e^(-h_0)<=eta<=1$. Take
independent uniform complex linear unit rows
$U$ and $U'$ in the two blocks and write
$
        t_0=U z, quad t=(U z+eta U' V)/2 .                    quad (1)
$
The formula uses every block of $I$, even at
ordinary roots. In particular when using
several charts we draw the rows only once.
Both $t$ and $t_0$ have operator norm at most
one in the full space.

#pagebreak()
= A uniform choice

Fix a sufficiently large absolute $b>B_0$
and a constant $kappa>=1$. Choose constants
$B$ large in terms of $b,kappa$ and $C_1$ large
in terms of $B,b,kappa$. Use
$
  h>=h_0, quad Delta=e^(-B h), quad a=e^(-C_1 n h).
$
Other constants $C$ may change and may
depend on $b,kappa$.

*Theorem 1.* For each coarse chart, with
probability at least $1-e^(-kappa h_0)$, the
following hold for every real $h>=h_0$ and
every $tau in CC$ simultaneously.

Each of the following sets on $2 cal(C)$ is
covered in $Xi$ by at most $(n h)^C$ balls of
radius $e^(-8 b h)$,
$
 norm(P)<=10a, quad abs(t-tau)<=10 Delta,                      quad (2) \
 norm(H)<=10a, quad abs(t_0-tau)<=10 Delta .                   quad (3)
$
There is no dependence on the smallest
nonzero $abs(G_i)$ in these bounds.

For any center $Q in cal(C)$ there is a radius
$rho in [e^(-b h), 2e^(-b h)]$ such that the
shell
$
       abs(norm(Xi-Xi(Q))-rho)<=e^(-2 b h)                     quad (4)
$
in $2 cal(C)$ misses (2) and (3). One may use
different $tau$ for the two tests. In
particular take $t(Q)$ and $t_(0)(Q)$.
The radius can depend on the center, scale
and the parameter values.

#pagebreak()
= Finite maps

Use (4) for (2) with $tau=t(Q)$. Inside
$2 cal(C)$ take the open ball
$norm(Xi-Xi(Q))<rho$ on the graph. On the
inverse image of
$
              abs(t-tau)<Delta, quad norm(P)<a                quad (5)
$
the map $(t,P)$ is finite proper of constant
degree at most $C n^2$. The degree can be
zero. It is positive if $norm(P(Q))<a$.

This holds with unchanged degree on replacing
$(t,P)$ throughout (5) and the map by any
holomorphic $(t',P')$ with
$
        abs(t'-t)<=Delta, quad norm(P'-P)<=a                  quad (6)
$
on the closed ball, defined on a neighborhood
in the open graph. In particular every
$abs(mu-t(Q))<Delta$ has a nearby solution
$t'=mu$, $P'=0$ if $norm(P(Q))<a$.

More precisely, for fixed $tau$ there are
disjoint open groups covering (2) on
$cal(C)$, inside $2 cal(C)$, of diameters in
$Xi$ at most $e^(-7 b h)$. Each gives the
same finite map conclusion including (6)
on its closure, with target centered at
$(tau,0)$. The sum of the degrees is at most
$
                       C n^2 (h/X)^3.                        quad (7)
$
Thus throughout the target one can match
fibers in these groups, counting multiplicity,
even between two perturbations. There is
no required order of the points in this
matching.

#pagebreak()
= A projection estimate for curves

Here is the geometric input. Work on a finite
union of compact connected Riemann surfaces
with a meromorphic vector $Z$ into $CC^N$,
nonconstant on each. Omit its poles. Use
$D>=1$ bounding the sum of the common polar
degrees and of the genera, plus the number
of components. The common divisor of allowed
poles takes the maximum order among all the
entries at each point.

Use a random complex row $T$ of norm at most
one, with
$
       pp {abs(T w)<=r} <= K r^2 quad (norm(w)=1,r>0)          quad (8)
$
for some $K>=1$. Write $R_0>=1$ and let
$0<r<1/4$, $0<sigma<1/4$. With probability
at least $1-sigma$ we obtain the following
bound simultaneously for *all* $tau in CC$
and $0<delta<r/4$. Where
$
                norm(Z)<=R_0, quad abs(T Z-tau)<=delta ,
$
the values of $Z$ are covered by $C D$ balls of
radius
$
                  C (N D R_0)^C K r /sigma + 2delta/r .       quad (9)
$
The constants in this estimate are absolute.

For (1) the bound (8) holds with
$K=C n e^(2 h_0)$, or $C$ for position alone
in its own space. Indeed one block of a unit
vector has norm at least $1/sqrt(2)$. Condition
on the other row. The projection of a uniform
complex unit row in dimension $m>=2$ onto a
fixed unit column has planar density at most
$m/pi$ by the sphere slice formula. Translation
and the scaling in (1) give the claim.

#pagebreak()
= Area of the directions

Write $gamma=[d Z]$ for the projective tangent
direction. In a local coordinate divide the
components of the derivative by their common
zero or pole factor to define it everywhere.
On each surface with pole divisor $E$, the
components before division are sections of
the canonical bundle with allowed poles $2E$.
Its degree is $2g-2+2 deg E$ at genus $g$.
After common zeros are removed the degree can
only decrease. In particular
$
         integral gamma^* omega_("FS") <= C D,
$
summing over the surfaces. Here the projective
area form gives constant area on a line, and
the integral counts the degree against a
hyperplane with that normalization. This
also follows by integrating the logarithm
of the norm of a generic linear section,
counting its zeros. The set of affine points
where $d Z=0$ has at most $C D$ members.

Use on the affine part the metric pulled
back by $Z$, ignoring the finitely many
zeros of $d Z$. Its area on $norm(Z)<=4R_0$
is at most $C N D R_0^2$ by summing the planar
areas in the coordinates with multiplicities.
Each nonconstant meromorphic coordinate
contributes at most its pole degree times
the area of the disk of radius $4R_0$.
Conformal invariance and Cauchy–Schwarz give
on the same part
$
   integral norm(grad gamma)^2 <= C D, quad
   integral norm(grad gamma) <= C sqrt(N) D R_0 .
$
A regular truncation $norm(Z)<=R'$ with
$2 R_0<R'<3 R_0$ has boundary length at most
$C N D R_0$ for some choice of $R'$, by coarea
for $norm(Z)$. Avoid zeros of $d Z$ there.

#pagebreak()
= Thin parts

Almost surely $T Z$ is nonconstant on every
surface, by (8) applied to one tangent per
surface. Put
$
                f=abs(T d Z)/norm(d Z)
$
using the extended direction. It is Lipschitz
in that direction with absolute constant,
smooth for $f>0$. Use an independent uniform
$s$ in $[r,2r]$. Almost surely $s$ is a regular
value both inside the truncation and on its
boundary and avoids all values at the finite
set $d Z=0$.

For $E_s={f<=s}$ on the truncation, the mean
length of its boundary is at most
$
  4 K r^2 C N D R_0 +
  1/r integral ee(1_(r<=f<=2r) norm(grad f))
                 <= C N D R_0 K r .
$
The first term uses (8) along the outer
boundary. The second uses coarea and then
(8) at the fixed direction at each point,
with $norm(grad f)<=C norm(grad gamma)$.
By Markov's inequality on the conditional
mean given $T$, outside probability $sigma$
we can choose regular $s$ with boundary
length at most $C N D R_0 K r/sigma$.

We may suppose this bound is less than
$R_0/2$. Otherwise (9) with increased
constant is trivial. Each component of
$E_s$ has image diameter at most its boundary
length. To see this, project by a unit complex
linear functional realizing the distance
between any two images as a difference of
real parts. For this scalar map, the real
projection of the image is covered by that
of its boundary. At any fixed real part the
maximum imaginary part must occur on the
boundary by openness, with constant maps
immediate. The projected interval therefore
has length at most the total boundary length.

#pagebreak()
= Lifting a short segment

Every component of $E_s$ meeting
$norm(Z)<=R_0+1/4$ misses the truncation
boundary. Each such component contains a
zero of $f$. Indeed away from these zeros
$log f$ is superharmonic, a harmonic function
minus the log norm of a nonvanishing local
representative of $gamma$. The boundary value
is $log s$, and the component has points
with $f<s$ by regularity. A compact component
with no boundary here is impossible since
$Z$ is nonconstant. Thus the minimum principle
gives the assertion. There are at most $C D$
zeros, using $d(T Z)$ with its allowed poles
as on page seven.

Start with any of the points in the claim
outside $E_s$ and the zeros of $d Z$. Lift
the straight segment from $T Z$ to $tau$,
stopping on reaching either of those sets.
The length in the pulled back metric is at
most $delta/r$, so the lift misses the outer
boundary. Continuation up to a stopping point
or the target follows by compactness and
local inversion. More explicitly, the cluster
set at any end of continuation is connected
and lies in a finite fiber of $T Z$, hence
is a singleton.

All images in question therefore lie within
$delta/r$ of one of the components just
bounded, a zero of $d Z$, or a point over
$tau$. There are at most $D$ points of the
last kind. The boundary length estimate
proves (9). The choice of good row only
used the thin parts, independently of the
target and of $delta$.

#pagebreak()
= One algebraic curve on the chart

To prove Theorem 1, first use an integer
$m>=floor(h_0)$ in place of $h$, with
$m>=X/2$. Use a precision parameter $d$
large compared with $b,kappa$, to be chosen
below. We claim that all points of $2 cal(C)$
with
$
                   norm(P)<=e^(-C_2 d n m)                   quad (10)
$
are within $e^(-d m)$ in $Xi$ of a common
meromorphic vector as in (9), on a union
of surfaces with
$
                  D<=(n m)^C, quad N<=C n .                  quad (11)
$
Here $C_2$ is sufficiently large absolute.
Constants in polynomial bounds may depend
on the fixed parameters. We can use the
same surfaces for $z$ alone. If the set is
empty we need no estimate.

Replace every ordinary block and $H^0$ by
its Taylor polynomial at $z_0$ of degree
$
                      d_0=ceil(C d n m/X).
$
On $4 cal(C)$ the errors can be made at most
$e^(-3 C_2 d n m)$ by increasing $C$. In fact
the tail is bounded by $e^(C X)$ times a
geometric factor to the power $d_0$.
For the displayed degree we require ratio
$e^(-c X)$, which is available since the
ordinary squares at $z_0$ have modulus at
least $e^(-X)$, their derivatives cost
$e^(C X)$, and the branches and sums have
the asserted bounds on a ball of radius
$e^(-C X)$ with $C$ independent of $B_0$.
Choose $B_0$ sufficiently large throughout.
Taylor estimates along complex lines suffice.

#pagebreak()
= Proximity without a degree loss

In $xi$ retain the exact equations for the
exceptional blocks,
$
             v_i^2=G_i, quad v_i^3 W_i=q_i C_i
                            quad (i in J).                    quad (12)
$
These give a smooth affine open graph on the
nonzero set, of complex dimension three.
Form $tilde(P)$ from the Taylor sum and the
exact exceptional blocks, subtracting a
constant vector smaller than the Taylor
error allowance. Choose it as a regular
value for the polynomial pair on that open
graph by Sard's theorem. Thus genuine zeros
form a smooth curve if nonempty.

For a point of (10) apply Theorem 3 and
page six of the #ap with *that point* as
center, with $2X$ for the chart parameter
and $h'=4d m$. It is a valid center by the
ordinary lower bounds and the norm bound
on $2 cal(C)$. Use the given ordinary branches
there. The resulting small cylinder stays
in $4 cal(C)$. If $C_2$ was sufficiently
large, (10) is within half the target
radius and the perturbation to $tilde(P)$
costs less than that radius.
We obtain a zero of $tilde(P)$ within
$e^(-4d m)$ in $xi$.

Insert all the Taylor blocks of the ordinary
labels at that zero. Their error and the
$e^(C X)$ Lipschitz bound on the true blocks
give distance at most $e^(-d m)$ in $Xi$ for
large $d$. The polynomial pair and all the
inserted blocks were fixed on the chart
before choosing any of these centers.

#pagebreak()
= Complexity and simultaneous scales

The closures of the curve components just
used have total degree at most $C d_0^2$ in
$xi$, by Bézout with (12) and the two rows.
Only components meeting the smooth open
graph are used. On their projective
normalizations, the common polar degree of
$xi$ is bounded by this degree, by the
hyperplane at infinity. The inserted Taylor
blocks increase the polar bound by at most
a factor $d_0$. The sum of genera is at most
$C d_0^4$ by the plane genus bound. Indeed a
generic projection of an irreducible curve
to the plane is birational onto its image of
at most the same degree. For a curve spanning
more than a plane this follows by counting
pairs of distinct points, since equality
of the projected images costs two conditions
on the projection for each pair. The generic
projection has only finitely many such pairs
and no base point on the curve. The genus
is bounded by the arithmetic genus of the
plane image. This proves (11). On every
component $z$ is nonconstant by local
invertibility of the graph projection.

Use (9) for the full vector and for its
position part separately, with
$
 R_0=e^(C X), quad sigma=e^(-(2 kappa+4)m), quad
           K=C n e^(4m).
$
Take $r=e^(-c_1 m)$ with $c_1$ sufficiently
large, then $delta=e^(-c_2 m)$ with
$c_2$ sufficiently large, then $d>2c_2$.
We may arrange radius $e^(-100 b m)$ in (9).
The polynomial factors in $d_0$ do not
affect this choice. Their powers are
absolute and the fixed constants are
absorbed for large $n$.

#pagebreak()
= Position near the full zero set

Use $m=floor(h)$ for $h>=h_0$. Sum the
failure bounds over all $m$ and both uses
of the projection estimate, at cost at most
$e^(-kappa h_0)$. Take $B>2c_2$ and $C_1$ large
after $d$. Then both sublevels in (2) and
(3) meet (10), since $norm(A)<=sqrt(2)$.
The changes in the projection from the
approximation are at most $e^(-d m)$.
Consequently (2) has the asserted cover
with room to spare. For (3) we have a cover
in $z$ by $(n h)^C$ balls of radius at most
$e^(-40 b h)$.

Here is why this last cover lifts. For each
nonempty ball fix one point of (3) as
reference. Take all labels with
$abs(G_i)<=e^(-c X)$ at this point for a
sufficiently large fixed $c$. There are at
most three. If there are at least two, their
$C_i$ have least singular value at least
$e^(-C X)$. These are the finite contact
bounds on page six of the #pa, valid for
$norm(z)<=e^(C X)$ by the same proof using
$X$ in place of $L$. All these labels belong
to $J$ by the ordinary lower bounds.

For labels outside this short list the
squares stay bounded below by $e^(-c X)/2$
in the ball, so the ordinary determination
there gives Lipschitz constant $e^(C X)$
for the roots and contributions. Split the
remaining choices outside the list at
members of $J$ in at most eight ways.
The contributions on the short list are
now determined to high precision by $H$
and the position, as follows.

#pagebreak()
= Lifting through a vertex

Compare two points of (3) in the same ball
and the same exterior choices. On the short
list the difference of the *sums* of the
$W_i$ has norm at most
$
                     20a+e^(C X) e^(-40 b h).
$
For a singleton this already gives the
individual estimate, even at a very close
approach to the vertex $z=b_i/k_i$. No
division by $norm(C_i)$ is used there.

For two or three labels the column estimate
persists throughout the ball. The coefficients
$q_i/v_i^3$ are bounded by $e^(C X)$ at the
points by inversion on the image, since
$norm(Xi)<=e^(C X)$. Apply the same inverse
to the difference of the sums, moving the
columns to the same position at cost
$e^(C X)e^(-40 b h)$. This bounds every
individual difference in $W_i$ by
$
                       e^(C X) (a+e^(-40 b h)).
$
For each remaining root use
$
   min(abs(v-v'),abs(v+v'))<=sqrt(abs(v^2-(v')^2)).
$
Relative to one reference in the ball
per exterior choice, at most eight further
subdivisions therefore suffice. This proves
the cover for (3), with $b$ sufficiently
large compared with the absolute contact
and Lipschitz constants. It also covers
the empty short list.

The distance to any center is one-Lipschitz.
Excluding the indicated balls and the
thickness in (4) removes at most
$(n h)^C (e^(-8 b h)+e^(-2 b h))$ from the
interval of radii. The powers here can
be chosen absolute by (11), so that a large
absolute $b$ suffices.

#pagebreak()
= Counting on a ball

On the specified graph in $2 cal(C)$, the
closed ball $norm(Xi-Xi(Q))<=rho$ stays away
from the chart edge. It is compact for fixed data.
In fact approach to a zero of an exceptional
square would force $norm(W_i)$ to diverge
by page six of the #pa. The ordinary roots
remain on fixed branches.

In the ball, any solution over (5), including
under a straight homotopy to (6), satisfies
the inequalities of (2). This excludes the
boundary. Thus the maps are proper over the
specified target, with finite fibers since
compact complex analytic subsets of affine
space are finite. Local degrees are positive
and the degree is invariant under the
homotopy and throughout the connected target.
This proves the positivity assertion by
using the original map at $Q$.

To count, replace $H^0$ and the ordinary part
of $t$ by Taylor polynomials at $z(Q)$.
The ratio of the ball radius to an available
radius of convergence with bounds $e^(C X)$
is at most $e^(-b h/2)$ by the choice of $b$.
Thus degrees $C n$ and $C$, respectively,
give errors within (6). The exceptional
blocks remain exact linear terms in $P,t$
as functions of $xi$. At each solution (12)
has invertible triangular derivative in
the added variables, with diagonal entries
$2v_i$ and $v_i^3$. Hence the solution is
isolated with the same local multiplicity in
the enlarged polynomial system. Bézout for
isolated solutions gives total degree at most
$C n^2$, even if denominator clearing has
introduced other components on the axes.

#pagebreak()
= Matching on a chart

For fixed $tau$, enlarge the balls covering
(2) to open balls of twice their radius in
the full space. Take the connected components
of their union meeting (2) on $cal(C)$.
Restrict each of these open sets to the
graph on $2 cal(C)$, keeping the ordinary
branches. Such a group need not be connected
after restriction. The sum of the diameters
before restriction is at most
$
                   4(n h)^C e^(-8 b h)<=e^(-7 b h).
$
All closures thus stay inside the chart
enlargement, away from its outer boundary.
Any point of (2) there is interior to the
union, hence none are on the boundary of a
group relative to the graph.

This gives the same properness and degree
invariance argument. Count on one group
by Taylor expansion at a point of that group
as on the preceding page. To count over
all the groups at once, instead approximate
at $z_0$ to degrees
$
                      ceil(C n h/X), quad ceil(C h/X)
$
for $H^0$ and the ordinary part of $t$.
These give (6) throughout the enlarged chart
as on page ten. The same polynomial system
now counts all the groups, proving (7).

In particular each group containing a point
with $abs(t-tau)<Delta$ and $norm(P)<a$
contains a solution at every target in (5)
for all the allowed perturbations. Matching
uses equal counts within each group. Compared
to a point there with $abs(v_i)>=e^(-2 b h)$,
the relative change in that root anywhere
in the group costs at most $e^(-5 b h)$.
At most three roots can miss this estimate.
This completes Theorem 1.

#pagebreak()
= Components independent of charts

We record a more intrinsic consequence.
Write $a_h=a$, $Delta_h=Delta$ at scale $h$.
On the *full* nonzero graph of the fixed list,
with all signs, consider
$
 cal(U)_h (tau)=
     {abs(t-tau)<4 Delta_h, quad norm(P)<4 a_h}.               quad (13)
$
Call a chart good if Theorem 1 holds there.
Any connected component of (13) meeting a good
chart $cal(C)$ stays in one of the groups for
(2). Indeed a path starting there cannot
leave the group on the graph. The group stays
away from the edge of $2 cal(C)$, with all
ordinary signs continued from the starting
point and (2) throughout any proposed exit.

The closure of this component is compact.
Over the product target in (13) the map
$(t,P)$ is finite proper on the component,
since any boundary point inside the inverse
image would be in the same component.
The degree is positive, bounded by $C n^2$.
The diameter bound $e^(-7 b h)$ applies to
the closure. A fixed perturbation (6) has
that same degree over (5). In particular
the groups can be split along the components
for motions in the smaller target.

This construction uses only (1) and (13)
to define the open sets. On meeting another
good chart no change of parameter or
reconciliation of choices of local branches
is needed. Components are taken before
restricting to a chart. The same argument
holds with $4$ in (13) replaced by any
constant from $2$ through $9$.

#pagebreak()
= Clusters with a tolerance for recentering

For the rest of the estimates we use centers
in $cal(C)$ and may also reach points within
$e^(-b h/2)$ of such a center in $Xi$.
For clarity, all the preceding covering
and counting arguments for components
meeting $cal(C)$ apply also to those meeting
$(3/2) cal(C)$, using the same cover on
$2 cal(C)$. A point of the open graph within
$2e^(-b h/2)$ of a point in $cal(C)$ belongs
to $(3/2) cal(C)$, since its ordinary roots
are too close to have the opposite signs.

Chain the components of (13) at distance
less than $r_h=e^(-b h)$ in $Xi$. Use all
finite chains, allowing either order.
A cluster is the union for one equivalence
class. Any cluster meeting $cal(C)$ satisfies
$
   diam <= C n^2 e^(-b h), quad
           1<= "total degree" <= C n^2 .                     quad (14)
$
Here and below diameter means diameter of
the union in the full coordinates. Its
degree sums the component degrees.

To prove this, the components meeting the
enlargement $(3/2) cal(C)$ have total degree
at most (7), by the proof there with the
target (13). Each of them has diameter at
most $e^(-7 b h)$. Thus a chain out of
$cal(C)$ cannot reach distance $e^(-b h/2)$
from a starting member in that chart. Up
to a first crossing, discard repetitions,
use (7) and add the length of each jump
and the diameters. The resulting bound
$C n^2 (h/X)^3 (r_h+e^(-7 b h))$ is smaller
than $e^(-b h/2)$ with room for a last jump.

#pagebreak()
= Comparing three scales

Thus all members of the cluster can be
counted using one Taylor expansion at its
starting point with degrees $C n$ and $C$,
as on page fifteen. Count at $(tau,0)$ and
use homotopy on each component. This proves
the degree in (14) and the chain estimate
with the improved count proves the diameter.

At $Q$ with $norm(P(Q))<a_h$ write $D_(h)(Q)$
for the degree of the cluster of $Q$ in
$cal(U)_h (t(Q))$, assuming a good chart at
$Q$. Suppose $h_0<=h_1<h_2<h_3$, with both
successive differences at least one. Take
centers $Q,Q'$ in good charts with
$
 max(norm(P(Q)),norm(P(Q')))<a_(h_3), \
 norm(Xi(Q')-Xi(Q))<r_(h_2)/2, \
                 abs(t(Q')-t(Q))<=Delta_(h_2).
$
Then
$
             D_(h_3)(Q) <= D_(h_2)(Q') <= D_(h_1)(Q).        quad (15)
$
For one step from a finer to a coarser
scale it suffices that both centers meet
their respective field tests, the position
in $Xi$ changes by less than half the
*coarser* tolerance and $t$ changes by at
most the coarser $Delta$. The target of the
finer component lies in that of the coarser
one with the indicated change of center.
Every fine component therefore lies in a
coarse component, and every fine connection
is allowed there too. The two centers belong
to the same coarse cluster. Counting at one
common fine target shows that the degree of
the entire fine cluster is at most that of
this coarse cluster. This proves both steps
in (15).

#pagebreak()
= Accumulated increases

For any finite sequence of such coarsenings,
allowing a new center at each step, the sum
of logarithmic degree increases is at most
$log(C n^2)$. At most $C ell/epsilon$ of the
ratios can exceed $1+epsilon$ for
$0<epsilon<1$. In particular on an interval of
integer scales with a fixed center satisfying
the strongest field test, all but
$C ell/epsilon$ of the triples of successive
scales have extreme degrees within factor
$1+epsilon$. At those triples the same endpoints
control *every* recentering in (15).

One can read this as a comparison of
multiplicities in a single fiber. In the
coarse cluster count at the finest center
and any sufficiently small target in the
fine slab. All the points from the middle
cluster are included, and their number is
its degree. Those in the fine cluster have
at least the fraction $1/(1+epsilon)$ of
the entire count for the good triples.
The same holds with one perturbation on the
coarse closure satisfying (6) at the finest
scale, for targets in the fine version of (5).
Indeed homotopy applies on all three unions
at such targets. The gaps between scales
leave the needed target margins after the
changes of center.

This controls monotone use of different
scales. It does not bound how often the
degree changes on repeatedly enlarging
and shrinking the slab, or give constancy
on recentering at exactly the same scale.
In (15) a large ratio of radii is allowed,
including between the two extreme scales.

#pagebreak()
= Weighted visits

Suppose a finite or countable collection of
coarse charts uses the same list $I$, $X$ and
$h_0$. Give the charts nonnegative weights
$w_j$ of finite sum. The expected total weight
on failed charts is at most
$
                        e^(-kappa h_0) sum_j w_j .
$
Equivalently, for a random sequence of visits
independent of (1), the probability of ever
seeing a failed chart is at most this bound
with $w_j$ equal to the expected number of
visits to chart $j$. Neither independence
between different charts nor a Markov
assumption on the visits is needed.

There is a finite version allowing the visit
law to be chosen after a menu of projections
has been fixed. To specify the charts, consider
any subset of the graph on which
$
   norm(Xi)<=e^(X/2), quad
      card {i in I: abs(G_i)<e^(-X/2)}<=3 .                    quad (16)
$
Here $card$ denotes cardinality. At a point
of (16) use those small labels for $J$ and
choose the ordinary signs there. This gives
a chart containing all graph points within
distance $4 lambda$ in $Xi$, for
$lambda=e^(-C_3 X)$ with $C_3$ large absolute.
Indeed the roots outside $J$ cost at most
$e^(C X)$ in derivative locally and their
magnitudes are at least $e^(-X/4)$ at the
center.

Take a maximal $lambda$-separated set there
and the corresponding charts. By disjoint
balls in real dimension $O(n)$ the number
is at most $exp(C n X)$. Each point of (16)
can be assigned to a chart containing its
$2 lambda$ neighborhood, measurably by the
first applicable net center within $lambda$.

#pagebreak()
= A common finite menu

Fix $k>=1$, choosing $kappa>=4k+10$.
There is a menu of
$
                     M=ceil(n^2 e^(k X))
$
choices in (1) with at most the fraction
$e^(-k X)$ failing any specified chart of
this net, simultaneously for all the charts.
Indeed draw the menu independently. For a
single chart put $m=ceil(M e^(-k X))$. The
probability of at least $m$ failures is bounded
by
$
   binom(M,m) e^(-kappa h_0 m)
               <= exp((1+k X-kappa h_0) m).
$
Since $h_0>=X$ and $m>=n^2$, sum over the net
to obtain a positive probability of the
stated property. In particular for any one
sequence of $N$ visits the fraction failing
somewhere is at most $N e^(-k X)$. This holds
even for sequences selected after the whole
menu is known.

For an arbitrary common law of visits with
finite expected length $overline(N)$, there is a
member whose probability of any failure is
at most $overline(N) e^(-k X)$, by averaging.
If instead the joint law of menu index and
visits has relative entropy $D$ against the
product of uniform index and that common
law, the failing probability is at most
$
                 frac(D+log 2,k X-log overline(N))                  quad (17)
$
when $0<overline(N)<e^(k X)$. Indeed reducing to
a two-point experiment gives relative entropy
at least $p log(1/q)-log 2$ for event
probabilities $p,q$, by convexity of
$x log x$. Take $q<=overline(N)e^(-k X)$.

#pagebreak()
= Bounded holomorphic motions

Suppose $Xi$ evolves as a bounded continuous
martingale on the graph, satisfying (16) up
to the desired stop. Start the visit sequence
with a chart assigned at the initial point,
and renew at the first displacement of
$lambda$ in $Xi$ from the latest assignment
point. The entire trajectory through the
stop lies in the visited charts. In expectation
the number of visits is at most
$
                      1+ e^X / lambda^2 .                    quad (18)
$
Indeed each completed displacement contributes
$lambda^2$ to the sum of squared increments.
By optional sampling and orthogonality this
sum up to any bounded number of renewals
has expectation at most $e^X$. Use the
martingale limit for any infinite terminal
time and pass to increasing numbers of
renewals. Thus the menu of page twenty-two
with $k$ sufficiently large gives an
arbitrarily small fixed exponential in $X$
for the probability of failure with some
one projection.

This applies in particular to the holomorphic
coordinates on the normalization of a fixed
model curve, or on the actual polar curve,
under Brownian motion before leaving the
specified region. Stops may include any
earlier boundary. Even stops chosen separately
for different projections are covered if
all paths up to these stops are initial
pieces of a common sampled path with the
bounds above. One may also mix starting
points with any fixed probability law, with
the conclusion then for the mixture.

These statements charge visits. They give
no such bound for an arbitrary different
trajectory law per projection. The entropy
allowance in (17) need not cover a change
of measure depending on the index with cost
a positive power of $n$ at logarithmic $X$.

#pagebreak()
= At high Green levels

Use the #ds, with $L=A_0 ell$ for fixed
$A_0>=1$, largest charge normalized to one
at the anchor, and the fixed counting curve
and Green function $g$ there. Fix $m_0>=1$,
take $ell^100<=r<=n^(1/250)$ and let $S$ be
a connected set with
$
     g>=exp(n/r^4), quad diam z(S)>=exp(-n^(m_0)).
$
Use the list $I$ of labels with
$-log abs(q_i)<n r^20$. The #ds on page
three gives
$
                         norm(H)<=e^(-n r)                    quad (19)
$
on $S$, where here $H$ is the sum on $I$.
The bounds on pages four through six of
the #pa give (16) for $X=C L$ with large
absolute $C$, using the *full* field bound
on the counting curve. All these bounds
hold up to closure. The rows $A$ for our
model may be chosen separately from those
defining the counting curve.

Take $h_0=X$, for example, in Theorem 1.
For $h_0<=h<=r/(2 C_1)$ both field tests
are met with strict slack at all points
of $S$. On every good chart the resulting
clusters of (13) around points of $S$ give
finite models with (14) and (15). At each
center one may match to the fiber at $t=t(Q)$ on the
exact zero curve $P=0$,
using the groups of page sixteen. The
constants allow $eta=e^(-X)$. We can also
use larger $h_0$ and smaller $eta$ within
the indicated precision range.

#pagebreak()
= What a visit bound preserves

For example let $S$ be the closure of a
component above a regular level satisfying
the hypotheses on page twenty-four. From
any specified launch there, consider Brownian
motion to that level. For any fixed $k_1>0$,
one menu of polynomial size works for all the
launches. For each launch some member is
good on the entire sequence of visited
charts except with probability at most
$n^(-k_1)$, by (18). This holds at every
scale of page twenty-four on the successful
paths, including for recenterings at any
points of the trajectory. For one launch
law a fresh random projection can instead
use the weighted estimate on page twenty-one
to give failure at most
$
                   (1+e^X/lambda^2)e^(-kappa h_0)
$
in the joint law, with no menu size factor.

These estimates allow rejection of a small
part of a common law *before* a further
argument on the surviving paths. They do
not imply that an event already of probability
$exp(-n^(1/2))$, for example, retains positive
mass after rejection for a prescribed member.
The next page gives a stronger result when
one can select the member after specifying
the conditioning event.

The #ne illustrates the risk of imposing
extra walls on actual paths after a change
to model paths. It does not use the small
polar rows in this proof. Here the model
uses those equations, with matching on
the open graph. Our result does not show
that projecting a motion to a nearby model
preserves harmonic measure, or that the
exceptional chart visits on the model
are dominated by visits on the original
motion.

#pagebreak()
= Conditioning and the choice of member

In fact a *common* change of law with
polynomial relative entropy costs only a
polynomial factor in the visit estimate.
For the martingale of page twenty-three
write $N$ for the number of visits and
$K=ceil(1+e^X/lambda^2)$. The same proof
gives at each visit a conditional bound of
$K$ on the expected number of further visits.
Consequently
$
                   pp {N>=1+2 j K}<=2^(-j)
$
for integers $j>=0$. Condition at visit
$1+2 j K$ when it occurs and use Markov's
inequality for the next $2K$ visits. This
argument needs only the martingale property.

Thus $ee exp(c N/K)<=C$ for small absolute
$c>0$. Under any new common law of relative
entropy $D'$ against the original trajectory
law, the expectation of $N$ is at most
$C K(1+D')$. Indeed for density $f$ apply
Jensen under the new law to
$log(exp(c N/K)/f)$, first truncating $N$
then passing to the limit.

In the setting of page twenty-five, taking
$k$ large enough for any fixed $k_2$, one
menu therefore allows $D'<=n^(k_2)$ with
the same $n^(-k_1)$ failure bound, selecting
a member after the law is specified. For
instance one may condition on any event
of probability at least $exp(-n^(k_2))$.
One can also use the tail bound directly.
Except on paths of probability at most
$exp(-n^(k_2))$, the fraction of the menu
failing anywhere on each path is at most
$n^(-k_1)$, by taking $j=ceil(2 n^(k_2))$
and using page twenty-two. This still
leaves open which member is appropriate
for a law depending on that member.

#pagebreak()
= Why keep the ambient terms?

We finish with a failure of the position
version of (2) even at a center where
$H=0$. For arbitrarily large $n$ one can
use $L=C ell$, all labels, and positive
charges with no lower bound except at the
anchor. There are rows $A$ on the required
event for which *every* unit position
projection fails clearance for the pair
$P$. The center is on a complex sheet.

Fix $a_0=1/2$ and take $p_1=0$ and
$p_2,p_3,p_4$ the three coordinate vectors
times $a_0$. Complete the sites in the unit
ball so every four finite sites are affinely
independent. For example, sequentially avoid
all planes through triples on a cubic rational
grid in $[0,1/4]^3$ with $n^4$ equally spaced
points per edge. Each plane excludes at
most $n^8$ points and there are fewer than
$n^3$ planes. This also preserves independence
of every three sites in affine coordinates
by induction. Nonzero minors of the site
columns, including the column at infinity,
now have inverse polynomial lower bounds by
the common denominator. This gives the
asserted margin.

Write $bold(1)$ for the all-ones vector and
put
$
 w=(1+ii sqrt(2))/3, quad z_*=(w/a_0) bold(1).
$
Then $3 w^2-2w+1=0$. The three squares at
$J={2,3,4}$ vanish at $z_*$, with derivative
matrix
$
                  2a_(0)(w bold(1) bold(1)^top - I_3)
$
having nonzero eigenvalues $2a_(0)(3w-1)$
and $-2a_0$ twice. No further square vanishes
by the contact bound.

#pagebreak()
= A varying contribution at nearly fixed position

At $z_*$ the three columns $C_i$, $i in J$,
have invertible first block as a matrix.
Indeed its columns are $z_*-3 w^2 e_j/a_0$
for the corresponding coordinate vectors
$e_j$, so the eigenvalues are
$3w(1-w)/a_0$ and $-3 w^2/a_0$ twice.
We have
$
         sum_(i in J) C_i=3(1-w) C_1 .
$
The second blocks sum to zero. Use
$q_1=v_1=1$ and $q_i=epsilon^3$ for $i!=1$
with $epsilon>0$ small. Set
$
    lambda_*=-1/(3(1-w)), quad
    v_i=epsilon lambda_i^(-1/3) quad (i in J)
$
with branches near $lambda_i=lambda_*$.
Solve $G_(i)(z)=v_i^2$ there for $z$ near $z_*$
by the implicit function theorem. Uniformly
on a fixed small ball in $lambda$ we have
$z=z_*+O(epsilon^2)$. All other signs can
be fixed on this ball, for the fixed sites
and sufficiently small $epsilon$.

In these variables $H$ extends holomorphically
through $epsilon=0$. Its value there is
$C_1+sum_(i in J) lambda_i C_i$ evaluated at
$z_*$. The first three entries vanish at
the specified center with invertible
$lambda$ derivative. Thus their common zero
continues for $epsilon$ small, giving a
center $Q_epsilon$. It has $H=0$ exactly,
since $u!=0$ and the second block equals
$-z times H_("first") / u$ by the field formula.
On the chosen ball the map to the three
blocks $W_i=lambda_i C_i$, $i in J$, is
uniformly bi-Lipschitz after shrinking,
by convergence in first derivatives to
an injective linear map.

#pagebreak()
= No clearance for position alone

Use a fixed positive probability set of
$A$ near the projection onto the first two
entries of the field. The derivative in
$lambda$ of $P$ at $epsilon=0$ has rank
two there with one fixed minor bounded
below, by the invertible matrix on page
twenty-eight. The implicit function theorem
gives an arc through $Q_epsilon$ with $P=0$,
varying one free coordinate over a fixed
small real interval about its value at
$Q_epsilon$. One may take the same interval
length on a compact neighborhood of the
indicated rows. For each $n$ take $epsilon$
sufficiently small. The extra ordinary terms
converge to zero with their derivatives,
so the interval can be fixed independently
of $n$.

The displacement in $Xi$ reaches an absolute
positive constant while the displacement
in $z$ stays $O(epsilon^2)$. Take $X=C L$
large enough and the chart at $Q_epsilon$
with the indicated $J$. Fix $h=h_0>=X$.
By taking $epsilon$ still smaller the whole
arc stays within $e^(-B h)$ in position.
Its initial segment crosses every sphere
about the center of radius in
$[e^(-b h),2 e^(-b h)]$ before leaving the
chart. The fixed positive probability set
of rows intersects the event of the #ap
for these data, since the latter has
failure probability at most $e^(-n)$.

This contradicts the proposed replacement
of $t$ by $t_0$ in (2) and (4). It also
precludes covering the projected pair test
in that version of (2) by the stated small
balls in $Xi$, by the interval of attained
distances. The arc need only have two field
rows zero away from the center. The example
leaves the full-field cover (3) intact.
