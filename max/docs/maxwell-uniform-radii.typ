#set document(title: "Angular windings near the radius of a weak charge")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let cw = link("maxwell-critical-windings.typ")[stationary value argument]
#let surf = link("maxwell-angular-surfaces.typ")[localization lemma]
#let sp = link("maxwell-spatial-probe.typ")[spatial probe]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let dc = $dif dif^c$
#let pr = math.op("Pr")
#let dist = math.op("dist")
#let calP = math.cal("P")

= Angular windings near a site radius

Consider the angular equations for a probe at zero
and fixed sites $p_i$. On a positive sphere of squared
radius $s$ a squared distance becomes singular as
a divisor when
$
                          s=norm(p_i)^2 .
$
At that value its zero conic on the complex projective
sphere breaks into two lines. Even very close to this
value, the signs of the other distance roots can change
by motion along either line.

We give a winding and concentration estimate with
polynomial cost in the *logarithm* of the inverse
gap to these radii at fixed geometry. There is no
restriction on the number of almost equal radii.
We keep the dependence on very small charges of
the #cw up to logarithmic factors in the exponent.
We still need a margin at triple contacts.

== Why the distinction matters

To construct an angular jet for the #sp we can choose
a sphere, but may have to do so in a very short
interval. For example if the probe and any three
active sites form a tetrahedron of inverse polynomial
volume, the triple contacts stay away from positive
spheres by inverse polynomial distances. Still, every
available sphere might be exponentially close to a
site radius.

Our proof on paper uses both projections of the
complex sphere to a projective line. A path can
alternate between the two regions where these
projections detect the windings. We estimate both
the number of alternations and the *total* number
of choices they generate.

#pagebreak()
= The estimate

Use pages two and three of the #cw with the following
radius conditions, for $H>=L>=log N$, $N=n+2$.

+ Use real $e^(-L)<=s<=e^L$.
+ For every triple with circumcenter $c$, radius
  $R_0$ and unit normal $v$, require
  $
    abs(s-(c plus.minus ii R_0 v) dot (c plus.minus ii R_0 v))
                                                  >=e^(-L) .
  $
  Use both signs, the same in the two factors.
+ Take $abs(s-norm(p_i)^2)>=e^(-H)$ at each site.

Thus $0<abs(q_i)<=1$ with $abs(q_m)>=e^(-L)$ at one
site. Gaps and triangle double areas, also with zero,
are at least $e^(-L)$ and $norm(p_i)<=2$. Keep the
cyclic crossing bound $kappa$ there. Put
$
 D=C_0 N^2 (L+H)+max_i log frac(1,abs(q_i)), \
 K=C_1 (sqrt(N)+log^8 N)L, quad B=C_2 D, \
 E=exp(C(kappa L+K+L^2 log N log(N D))) .
$
Take sufficiently large absolute constants, with
$C_0$ chosen after $C_1$ to give $D>=100K$.

*Theorem.* In the notation of that argument, on
every packet,
$
    integral_(calP inter {f<=0}) ((1-f) beta+T) S <= U E .     quad (1)
$
In particular the number of zeros of the complex
angular sum there is at most $E$ after increasing $C$.

With $L=O(log N)$ this still gives subexponential growth
for $log D=o(n/(log^3 N))$ even with the general bound
$kappa=O(n^(2/3))$. The assumption on $H$ enters
the estimate through $D$ alone.

#pagebreak()
= The local version

Use $x_0 in RR^3$, $norm(x_0)^2=s$ with
$
                norm(x_0-p_i)^2>=e^(-L) max(1,s)
$
at every site. In a real orthonormal frame with
$x_0=sqrt(s) e_3$ put
$
 x(z)=z_1 e_1+z_2 e_2+sqrt(s-z_1^2-z_2^2) e_3, \
 Q_i (x)=(x-p_i) dot (x-p_i), quad
 h(x)=sum_i frac(q_i x times p_i,Q_i (x)^(3/2)).
$
Use the positive axial root at zero and any coherent
choices of the other roots on the chart.

*Projection estimate.* For $R>=C L$, $r=e^(-R)$
and $P>=E R$, every interval in the projection of
$
       norm(z)<=r/10, quad norm(h(x(z)))<=e^(-P)
$
onto $Re z_1$ has length at most
$
                         r exp(-P/(E R)).                    quad (2)
$
It holds also for the second coordinate and for
imaginary parts. The lower bound on $R$ has no $H$.

Both the count and (2) follow verbatim from (1) by
pages thirty-seven to thirty-nine of the #cw,
with its $E$ replaced throughout. In particular
the regularization there uses no inverse charge.

We prove (1). In geometric estimates call an upper
bound $e^(C L)$ *bounded*, and a lower bound
$e^(-C L)$ *separated from zero*. All constants in
these conventions are absolute and fixed before
$C_1$. A bound $e^(C H)$ will always be explicit.

#pagebreak()
= Where we use the strong site

Write again $Y=(X,tau)$,
$
 X dot X=s tau^2, quad
 G_j=(s+norm(p_j)^2) tau-2p_j dot X, quad C_j=X times p_j, \
 G_m=1, quad w_j^2=G_j!=0, quad w_m=1, quad
                          d_j=-log abs(G_j).
$
On $f<=2$, page four of the #cw gives compactness
of the sublevel and
$
                   -C H<=d_j<=D, quad norm(Y)<=e^(C H).
$
Always $norm(Y)>=e^(-C L)$ by $G_m=1$. On the unit
representative $Y'=Y/norm(Y)$, the norm of the
angular sum with the scaled roots is at most $e^2$,
by (1) there.

No three forms at $Y'$ can be small together below
a fixed threshold $e^(-C_3 L)$, by page thirteen
of the #surf. For any two below that threshold the
columns $C_j (Y')$ are quantitatively independent
with least singular value at least $e^(-C L)$.
Use just the positive pair calculation on page
twelve there. Neither statement needs the single
radius gaps.

Consequently there is an absolute $C_4$ such that
on this sublevel
$
 norm(Y)>e^(C_4 L) quad ==>
        quad abs(G_j (Y'))>=e^(-C_3 L) quad (j!=m).           quad (3)
$
Indeed otherwise both $m$ and $j$ are small.
All other terms are bounded. Inverting on the
two columns shows $abs(q_m) norm(Y)^(3/2)$ is bounded.
In particular in every tube $d_i>=K$ with $i!=m$
we have $norm(Y)<=e^(C_4 L)$. In these tubes even
the lower bound on $norm(X)$ costs only $e^(-C L)$
by the sphere equation.

#pagebreak()
= The two projections

First prove the exit lemma of page five of the #cw
with $K,B,D$ as here and a list of size
$
                      exp(C L^2 log N log(N D)).             quad (4)
$
Fix $i!=m$ and work in $d_i>=K$, $f<=-B$. Write
the rank-one matrix of its equation (8) as
$
 mat(sqrt(s) tau+X_3, X_1+ii X_2;
     X_1-ii X_2, sqrt(s) tau-X_3)=lambda z y^top,
                quad norm(z)=norm(y)=1 .                     quad (5)
$
Use the lines of $z$ and $y$ as holomorphic coordinates.
No unit normalization is used for differentiation.
By page four $abs(lambda)$ is bounded and separated
from zero. Real rotations of the axes can be used
in (5), acting by unitary changes on both factors.
Indeed rotations about the third and second axes
come from conjugation by a diagonal unitary matrix
and a real plane rotation respectively, using half
angles. These generate all rotations.

With the column factor fixed let $g_j (z)$ be the row
for $G_j$ on the other factor, as on page six there.
Include $G_*=tau$. For any distinct $j,l$, even
with the small single gaps here, the homogeneous
quadratic
$
                  D_(j l)=det(g_j (z),g_l (z))
$
has coefficient norm bounded and separated from
zero. This holds for the swapped projection too.

Indeed turn $p_j$ onto the positive third axis,
taking $j$ a site. Its row is
$
  (a_j^- z_1,a_j^+ z_2), quad
      a_j^plus.minus=frac((sqrt(s) plus.minus norm(p_j))^2,2sqrt(s)).
$
For another site the coefficient of $z_2^2$ in the
determinant is $a_j^+ ((p_l)_1+ii(p_l)_2)$ in these
axes, of the required size by the triangle with zero.
For $*$ use the coefficient of $z_1 z_2$, of modulus
$norm(p_j)/sqrt(s)$. Swapping conjugates the coefficients.

#pagebreak()
= An ordinary contact at the tracked label

Fix a large absolute constant $C_5$ to be specified
below. If
$
                  abs(s-norm(p_i)^2)>=e^(-C_5 L) ,
$
we can follow the #cw with $L$ replacing its $J$
throughout the exit proof. We check the points
where small radius gaps at *other* sites might
interfere.

The row map for $i$ has bounded inverse. The
parametrization of its conic by the column line
therefore has both speed bounds of page seven
there. Its intersections with every other form,
including $tau$, are transverse at bounded cost,
by the pair and infinity calculations on that
page. The pair estimate uses only the real
positive radius. The different intersections have
pairwise separations at least $e^(-C L)$ by the
triple margin or the argument there with $tau$.
Thus all roots of the quadratics $D_(i j)$ are
separated. Only the first row map, for $i$, had
to be inverted.

In particular choosing a root of $D_(i m)$ at
infinity gives a bounded planar coordinate $t$
throughout the tube, with $D_(i m)$ separated from
zero on the normalized column. Use $G_m=1$,
page four and the argument on page eight there.
We obtain the same affine pencil
$
 G_j=a_j (t)+b_j (t) u, quad u=G_i=w_i^2,
               quad a_j=frac(D_(i j),D_(i m)) .              quad (6)
$
The coefficients here are fresh notation.

On the trial circles, gaps between the slopes of
this pencil need lower bounds on $D_(j l)$ also for
$j,l!=i$. Page five suffices. Off disks about its
two projective roots the modulus of a quadratic
on a unit column is bounded below by $e^(-C L)$
times the product of distances to the roots.
Factor into unit linear forms. The roots need
no separation for this step.

#pagebreak()
= When the zero conic almost splits

Suppose now $abs(s-norm(p_i)^2)<e^(-C_5 L)$.
Turn $p_i$ onto the positive third axis in (5).
Write
$
                  Z=abs(z_2), quad W=abs(y_2).
$
Since $a_i^+$ is separated from zero and $a_i^-$
is small, the tube satisfies
$
            Z W<=e^(C L)(e^(-K)+e^(-2C_5 L)).                quad (7)
$
We describe the geometry for the $z$ projection.
Interchange the factors for the other one.

On $y=(1,0)$ put
$
         l_j (z)=g_j (z)(1,0)^top quad (j!=i),
$
including $*$. These are linear forms. At the
vertex $z=(1,0)$ each is real positive, bounded
and separated from zero, since for a site its value is
$
        frac(norm(sqrt(s)e_3-p_j)^2,2sqrt(s)) .
$
Use the site gaps and $abs(sqrt(s)-norm(p_i))$
small. The roots of the $l_j$ on the projective
line are separated from the vertex and from one
another by $e^(-C L)$, with constants independent
of $C_5$ once it is large enough.

Indeed two small $l_j$ at a unit $z$ would give
three small forms in (5) with $lambda=1$ and
$y=(1,0)$, including $G_i$. Normalization costs
a bounded factor. Use the triple margin on page
four. With one of them $*$ use $tau$ small and
$X$ nearly orthogonal to two independent real
site vectors. Then $X$ is close to the complex
span of their real cross product. As in the
#cw this is impossible by the sphere equation,
normalization and the triangle with zero.

#pagebreak()
= A passage along one line

Choose
$
           h=e^(-C_6 L), quad h'=e^(-C_7 L), quad h'<h/10
$
with $C_6$ large after page seven and $C_7$ large
after $C_6$. We take $C_5$ large after both, then
$C_1$ sufficiently large for all preceding estimates.
In particular $Z W< (h')^4$ in (7).

In the middle $max(Z,W)<=h$ all $G_j$, $j!=i$,
are within a small relative error, say $1/1000$,
of the positive constants $l_j (1,0)/l_m (1,0)$.
Indeed in the two vertex charts take the ratios
to $G_m$, using page seven and increasing $C_6$.
Their roots can have no winding on a path in the
middle. The sign at $i$ will be free.

In a passage with $Z>=h'$ we have $W< (h')^3$.
Use an affine coordinate $t$ on the column line
with the root of $l_m$ at infinity and vertex at
zero. One may use
$
                        t=z_2/l_m (z).
$
On this passage $abs(l_m (z))>=e^(-C L)$ on unit
columns by $G_m=1$, bounded $abs(lambda)$ and small
$W$. Thus
$
                  e^(-C L) Z<=abs(t)<=e^(C L) Z.             quad (8)
$
Here the constants, including the upper bound on
$abs(t)$, are independent of $C_7,C_5$.
The coordinate and its projective inverse have
bounded linear representatives with bounded
inverses by the lower bound at the vertex.

Use the identical construction with the factors
swapped when $W>=h'$. The two descriptions of the
middle give the same vertex constants.

#pagebreak()
= A separated set of trial points

In the $z$ passage, up to sign and a bounded
nonzero factor with bounded inverse, the quadratics
$D_(i j)$ have the form
$
                      z_2 l_j (z)+O(e^(-(2C_5-C)L))
$
in coefficient norm, by page five. Thus each has
one root near the vertex and a second near the
root of $l_j$. The errors in these roots are less
than $(h')^4$ in projective distance by increasing
$C_5$. Use the product lower bound on small circles
about the separated simple roots, then Rouché.
The second roots are separated from one another
and from the vertex. Only the first roots may
be crowded.

On $Z>=h'$ in the tube $D_(i m)$ on the unit
column is separated from zero by page eight and
this factorization. Therefore (6) with bounded
coefficients applies here too. For each $j!=i,m,*$
use just the *second* root of $D_(i j)$ as a marked
trial point. All these points are in a bounded
$t$ disk by separation from the root of $l_m$.
The other roots near the vertex stay at distance
at least $e^(-C L)$ from the passage by (8),
using $C_5$ large enough.

Take disks of common radius $r=e^(-C_8 L)$ at
the marked points. Choose $C_8$ sufficiently large
before $C_1$, as on page eight of the #cw, also
keeping the enlargements by a factor one hundred
away from the vertex cluster. All coefficients in
(6) remain bounded on these disks, and all the
$a_j$ except $a_i$ are separated from zero on
the circles of radius $2r$, including $a_*$.
For these assertions use the bounds on coefficients
of the homogeneous quadratics after the coordinate
change, and the lower bounds on distances to the
corresponding roots.

#pagebreak()
= Typical endpoints of a trial

We verify page nine of the #cw with $L$ in place
of $J$ on each of the circles just specified.
Remove tiny disks about all quadratic roots
as there. The argument of page six here with
the slope determinant identity works unchanged.
It remains to verify (10) there for $k=ceil(C_9 log N)$
trial labels or fewer, with $C_9$ a sufficiently
large absolute constant fixed before $C_1$.

For the inverse square root sum after factoring out
$sqrt(D_(i m))$, all numerator quadratics $D_(i j)$
have bounded leading coefficients with bounded
inverses. Indeed both roots are away from infinity.
Each has one simple separated root, precisely its
trial point. This suffices for nonconstancy,
and for dominance near that root when the term
has maximal coefficient magnitude. The valence
and growth bounds on page ten there use no root
gaps. To apply the lower bound on page eleven
we need a path from a test disk center to the
dominance point with
$
               integral frac(abs(dif t),dist(t,A))<=C k L ,
$
where $A$ consists of the roots being used.
Here $dist$ denotes ordinary planar distance.

To obtain it, surround the vertex cluster by
one disk centered at zero containing the cluster
in its inner quarter, of radius $e^(-C L)$ and
disjoint from the separated points and test disks.
This is possible by taking $C_5$ large compared
with the separation constants on page seven.
Surround the separated points by disjoint much
smaller disks as on page eleven there, stopping
just outside one such disk. Follow the segment
with detours along these circles. Each detour
costs $O(1)$ by the distance to $A$, and the
retained segment costs $O(L)$ per root by the
hole radii. This proves the path bound.

#pagebreak()
= Stopping at the end of a passage

The Blaschke and Harnack steps on pages eleven
and twelve of the #cw now prove its (10).
Thus the critical value bound of its pages
twelve to seventeen applies with $L$ in place
of $J$. It uses (6) only at a typical endpoint,
where we have all the slope and coefficient
estimates. The marked strength at $m$ is still
present there. All other strength lower bounds
needed in the comparison of values are at least
$e^(-D)$.

Run Brownian motion as in its exit lemma. A
$z$ passage starts at $Z>=h$ and ends when
$Z=h'$ or upon the original exit, whichever
comes first. Use the analogous rule for a $y$
passage. If starting with both coordinates below
$h$ wait until one reaches $h$ or the original
exit. After each return to $h'$ do the same.
By (7) these rules cover the path by passages
and portions in the middle. In the ordinary case
on page six use one passage until the original exit.

During each passage the proof on pages eighteen
to twenty-three there gives the following tail,
conditional on the starting point, for all $u_0>=1$.
Except with probability $C exp(-u_0)$ the projected
path meets the radius-$r$ disks of at most
$
                        C(log N+u_0)                         quad (9)
$
marked points. Here and below we use fresh trial
records at each passage.

In detail, on the cover for $sqrt(tau)$ the
expected quadratic variation of the potential
during this stopped motion is at most $e^(-2B+C L)$
by (18) there and page four here. Localize or use
the normalized cover as there. The same inequality
holds after any restart. The stopped $t$ motion
extends to planar Brownian motion in a bounded
disk unless constant. Trial parities are estimated
on the extended motion *before* imposing survival
to the trial endpoint.

#pagebreak()
= The records for a passage

The conditional probability of completing a batch
of $k$ distinct trials is at most $e^(-c k)$.
Indeed use its test (11) on page twelve, the
maximal inequality at the start of the batch,
and pages twenty to twenty-three of the #cw.
For the passage case just one root per label
is tried. The unused numerator root stays at
distance at least $e^(-C L)$ during the passage.
The small moving perturbation in (6) therefore
has the same relative bound $O(e^(-K/3))$ outside
the radius-$e^(-K/2)$ disks about trial points.
All other factors at a trial, including the
denominator of (6), have no monodromy in its
disk. On the exterior pieces their continuations
are fixed by the projected path. As in that proof
one can discard exterior records incompatible with
survival, even though the terminal condition here
also involves the other projection. If there are
few labels the batch bound is automatic. Restarting
at most $ceil(C u_0/k)$ times gives (9).

Apply the adaptive subdivision of its pages
twenty-four and twenty-five to the marked points.
At each of $O(L)$ scales use $ceil(C L(log N+u_0))$
attempts. The annulus probability is at least
$c/L$, so by the same exponential moment calculation
and (9), the total number of visited occupied
squares on these scales is at most
$
                    C L^2 (log N+u_0)                       quad (10)
$
except with probability $C e^(-u_0)$.
For the union over scales one can allocate an
additional $C log(2+L)$ in the parentheses.
Equivalently one can sum the excesses over scales
using convexity, as follows.

For scale $a$ write $X_a$ for its number of visited
occupied squares divided by $C L$, set to zero on
failure of (9). We have
$pr[X_a>log N+v]<=C e^(-v)$ for $v>=u_0$, with
a suitable absolute constant in the divisor.

#pagebreak()
= Summing the records

In fact for the last estimate use the attempt bound
with $v$ instead of $u_0$. On (9) the success count
is already bounded at this larger threshold.
Thus the positive part of $X_a-log N-u_0$ has
exponential moment of order $1/2$ at most
$1+C e^(-u_0)$. The same holds for the average
of these positive parts by convexity. The probability
this average exceeds one is at most $C' e^(-u_0)$
by subtracting one before applying Markov.
This proves (10) as stated, with no independence
between scales.

Conditional on (10), meaning just restricting to
this set of paths, the possible output sectors
from any input packet are covered by
$
                 exp(C L^2 (log N+u_0))                     quad (11)
$
packets as on pages twenty-five and twenty-six
there. In the passage case the roots near the
vertex can all be treated as one unvisited group.
Indeed they lie within a quarter of the distance
from zero to the path, by (8) and the choice of
$C_5$. Factor out $t$ and use one bit for its
square root. The denominator in (6) uses one
common bit. Endpoint rounding needs only a grid
of mesh $e^(-C L)$, since every factor at which
a continuation is inferred is separated from zero.
As there, leave free the sign at $i$ and all
labels at visited terminal squares. For a path
in the middle only $N^C$ packets are needed by
page eight and the same initial sector subdivision.
In all cases we cover within angular radius $pi/8$
of each packet's central directions.

Finally the probability of returning to $h'$
in any passage is at most $1/2$. In the $z$ case
use (8) and the annulus probability about $t=0$.
Starting at distance at least $e^(-C L) h$ the
motion must reach distance at most $e^(C L) h'$
before leaving a disk of radius $e^(C L)$.

#pagebreak()
= Total cost at a deep label

The logarithmic ratio giving this probability is
at most $1/2$ by taking $C_7$ sufficiently large
after $C_6$ in page eight. The bound also holds
for constant projected motion, and for $y$.
Thus with probability at least $1-1/(1000D)$
there are at most $M=ceil(C log(1000 D))$ passages,
by the strong Markov property. All stopping
rules here use continuous coordinates and closed
thresholds. Ties with the original exit need no
additional passage.

For each of the first $M$ passages take the
smallest integer $u_0>=1$ for which (10) holds.
Use zero for passages never started. Conditional
on starting, the exponential moment of order $1/2$
of this integer is at most an absolute constant,
by the tail just proved. Hence the corresponding
moment for the sum is at most $C^M$ by successive
conditioning. Except with probability $1/(1000D)$,
the sum is at most $C' M$.

There are only $exp(O(M))$ choices of these
integer records with this sum bound, of passage
types and of the number of middle portions.
At each step the list in (11) is common to all
starts in the input packet. Use its output packets
as the next input choices. Multiplying (11) and
the middle counts and summing over records gives
(4). This proves the modified exit lemma with
failure probability at most $1/(100 D)$.

The moment estimate matters for very small charges.
Allowing each passage the full cost for one event
of probability $1/D$ would introduce another
factor of $log D$ in the exponent. No lower
bound on the time spent on either side of a
trial is used.

#pagebreak()
= The moderate precision mass

For (23) of the #cw and its variant with
$dif dif^c (d_i^2)$, we claim a bound of
$
                              e^(C L) D^C                    quad (12)
$
on each packet. When a form approaches tangency,
coordinates using that form may have large inverse
derivative. We work on a graph instead.

Use a largest coordinate of $Y$ to pass to a bounded
projective chart of the quadric, dividing $Y$ by
that coordinate. Denote the new representative
by $Y_0$. All $abs(G_j (Y_0))$ on the range $f<=1$
lie between $e^(-C D)$ and $e^(C L)$ by page four,
including at $m$. Use balls of radius $e^(-C L)$
in this chart with the following property on their
fourfold enlargements. At most two labels have
to be set aside. Every other form stays within
a tenth of its central value, with modulus at
least $e^(-C L)$. Use the triple bound and the
linear coefficients. By packing in bounded
dimension at most $e^(C L)$ balls suffice.

Write $I$ for the labels set aside. Introduce
variables
$
         v_j^2=G_j (Y_0), quad v_j z_j=e^(-C_10 D)
                                     quad (j in I).
$
For $C_10$ large the relevant points have $abs(z_j)<=1$
and $abs(v_j)<=e^(C L)$. Use slightly larger cutoffs
in these variables. The graph is smooth on the
chart, of dimension two and bounded algebraic
degree by its equations. All forms indexed by
$I$ are nonzero there. For the remaining labels
use holomorphic roots $v_j$ on the enlarged base
ball, chosen by the central value. Interpret all
packet conditions as conditions on $w_j=v_j/v_m$.

#pagebreak()
= Integration on the graph

At most $N^C$ choices of the exterior signs meet
a given packet, up to simultaneous reversal.
Fix the choice at $m$ if it is exterior. Otherwise
use its graph coordinate. The membership test for
each reference sign is semialgebraic of bounded
complexity in the real chart and graph coordinates,
using at most two roots with specified half-planes.
A sign condition count in fixed dimension gives
the bound as on page twenty-eight there.

On the enlarged support, every $abs(d_j)$ is at
most $C D$ using $G_j (Y_0)/G_m (Y_0)$ and the graph
equations. Also $f<=C D$ by computing it in this
section with the $v_j$. Use homogeneity as on page
three there. The forms $dif dif^c (d_j^2)$ have
bounded potentials of size $C D^2$, since the
$d_j$ are pluriharmonic on the graph. Truncate
$f$ below $-4B$ as in the proof on page twenty-nine
there to bound the other potentials and the term
in $dif f dif^c f$ on $-4B<=f<=1$.

Transfer derivatives one factor at a time to nested
smooth cutoffs in the ambient balls and graph
variables. Each transfer costs at most (12) and
one Euclidean form restricted to the graph.
The cutoffs have compact support by the equations
for $v_j z_j$ and the exterior lower bounds.
All mixed masses of two Euclidean or projective
forms are at most $e^(C L)$ here, independently
of $A$. Use pairs of general affine coordinate
levels or projective hyperplanes in $Y_0$, with
the appropriate averages as on page twenty-nine.
The isolated intersections are bounded in number
by the graph degree and the coordinate ranges
are bounded. Empty or lower rank projections
contribute zero in the corresponding integral.
This proves (12).

#pagebreak()
= From passages to the integral

Apply pages thirty to thirty-three of the #cw.
The test with two slopes on each sliced curve
uses just the exit lemma, the upper bound $d_i<=D$
and compactness. Its right side after averaging
is covered by (12) summed over (4). Thus for every
packet and label,
$
 integral_(calP inter {d_i>=2K, f<=1})
       (2-f) dif dif^c (d_i^2) S <= exp(C L^2 log N log(N D)).
$
For $i=m$ the integral vanishes.

In the cyclic product (28) there make two changes.
Always delete $m$, allowing in addition the usual
two deletions. If the list is empty use one as
the product. Use $U+H$ as the divisor in the
extra metric factor for $Z_0$. Its size and inverse
are bounded absolutely by page four and the
hypotheses on $A$.

The sum of packet suprema in (30) there is at most
$
                          exp(C(kappa L+K)).
$
Indeed when $norm(Y)<=e^(C_4 L)$, all depths are at
least $-C L$ and at most two exceed $C L$ for large
$C$, by the triple bound. Clipping these two costs
$O(K)$ in the log variation. Otherwise by (3) all
retained depths belong to
$
                 -log norm(Y)+[-C L,C L].
$
Integrate the crossing counts on that translated
interval at the given point. Clipping cannot increase
the variation. This is why we omit $m$ even if its
charge is the only large one. The grid argument
for the signs costs $N^C$ as before, with at most
three omitted signs. The lower bound by a polynomial
family of weights holds with the same deletions.

#pagebreak()
= Consequences

Finally use (31) there with $U+H$ in place of
$U+J$. The moderate mass, the deep integral and
the sum of packet suprema give (1), absorbing
$1+H$ into $E$. This completes the proof.

== A sufficient site condition

For $n>=3$ suppose
$
                    abs(det(p_i,p_j,p_l))>=e^(-L)
$
for every fixed triple. Then for all positive
$s$ the triple margin on page two holds after
increasing $L$ by a fixed factor. Indeed the
distance of the triple plane from zero is the
absolute determinant divided by the triangle
double area, hence at least $e^(-L)/16$. Also
$R_0>=e^(-L)/2$ by a side length. The imaginary
part of the corresponding contact square has
modulus twice the product of these two quantities.

In particular inside any interval of length
$e^(-J)$ in $[e^(-L),e^L]$, $J>=L$, we can choose
a squared radius with $H<=C J$ for the theorem.
Delete intervals of radius $e^(-J)/(4 N)$ about
the site radii squared. This selection works
even for coincident radii.

With inverse polynomial site conditions and
$J$ polynomial in $n$, both the count and (2)
therefore use a subexponential $E$ for strengths
down to $exp(-exp(n^alpha))$ with fixed
$0<alpha<1$. More generally the exponent in
$E$ increases by only $O(L^2 log N log J)$
on allowing this additional precision. This
does not yet control a triple contact at the
same precision. It also retains a dependence on
the smallest nonzero charge.
