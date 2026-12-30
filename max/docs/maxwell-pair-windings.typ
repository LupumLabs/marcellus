#set document(title: "Windings near a pair of small Coulomb distances")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let cw = link("maxwell-critical-windings.typ")[sphere winding estimate]
#let pc = link("maxwell-packet-curves.typ")[one-variable packet theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let grad = math.nabla
#let card = math.op("card")
#let disk = math.bb("D")
#let pr = math.op("Pr")

= Windings near two small distances

On the complex distance graph of a Coulomb field,
suppose two specified squared distances stay very
small relative to one marked distance. The other
square roots can still change signs by winding
around zeros of their squares.

*Result.* Where the field is sufficiently small,
Brownian paths on complex curves have a short
common list of likely exit signs. We allow
adaptive sequences of analytic disks as well.
At inverse polynomial site margins and polynomial
logarithmic depths of the charges the list has
size $exp(O(log^3 n))$. We can make the exceptional
probability smaller than any fixed inverse power
of the number $n$ of sites.

We use the random windings in the #cw.
On a sphere with one small distance there was
one complex variable left after prescribing an
endpoint in the plane. Here there are *two*.
In particular a component on which the gradient
of a function is small can run to the boundary
without containing any critical point.

We give a count that handles such components.
It uses sampled complex lines, then points on
those lines. Sampling once at each dimension
suffices for a whole hierarchy of sign choices.
This is important since their number before
imposing stationarity can be exponential in
the number of windings.

These are paper proofs. The estimate applies
while both distances stay small. It does not
describe repeated returns after either distance
leaves this range.

#pagebreak()
= Sites and signs

Use the inversion coordinates of the #pa.
Take $n>=4$ real sites $p_i$ of norm at most two
and $L>=log(n+2)$. Every four distinct columns
among
$
                    (1,p_i,norm(p_i)^2), quad (0,0,1)
$
must have least singular value at least $e^(-L)$.
Use complex charges with
$
       abs(q_1)=1, quad e^(-D)<=abs(q_i)<=1, quad D>=1 .
$
The dot and cross products are bilinear. Norms
are Hermitian unless stated otherwise.

Write $b_i=p_i-p_1$ and, for $z in CC^3$, use
$
 u=z dot z, quad G_i=1-2 b_i dot z+norm(b_i)^2 u, \
 C_i=(z-u b_i,z times b_i).
$
Work on the smooth threefold
$
           w_i^2=G_i!=0, quad w_1=1 .
$
Set
$
             H=sum_i frac(q_i C_i,w_i^3),
                  quad d_i=-log abs(G_i).
$
A packet specifies one open half-plane through
zero for each $w_i$. We also allow half-open
half-planes, including just the ray at the
counterclockwise start of the interval of angles.

On $norm(H)<=3$ we will use
$
      norm(z)+max_i abs(G_i)<=e^(C L), quad d_i<=D+C L .      quad (1)
$
These are consequences of (4) of the #pa.
Rescaling the sites to the unit ball merely
rescales the inversion coordinates and the
field by fixed factors. Equivalently its proof
uses only an absolute bound on the sites.

#pagebreak()
= Pair winding theorem

Fix $A>=1$ and any parameter $M>=n+D+L$. Use
$
              k=ceil(C_0 log M), quad K=C_1 k^8 L ,           quad (2)
$
with sufficiently large constants depending only
on $A$, choosing $C_1$ after $C_0$. Take distinct
$i,j$ other than the marked label one. Impose
$
       d_i,d_j>=K, quad norm(H)<=exp(-D-20 K) .               quad (3)
$
Start in any one packet. Take the exit by harmonic
measure from a compact bordered Riemann surface
with piecewise smooth boundary mapped holomorphically
into the graph on a neighborhood of its closure.
Require (3) throughout.

*Theorem.* Except for probability at most $M^(-A)$,
the endpoint is in one of at most
$
                       exp(C L^2 log M)                       quad (4)
$
packets, within angular radius $pi/8$ of its central
directions. The list is common to all the starts
in the specified packet and all these surfaces,
at fixed data. Here and in (4) the final bounds
may depend on $A$.

The same conclusion holds for finite chains of
analytic disks satisfying (3) on the closed disks.
An analytic disk here is a holomorphic map on
a neighborhood of the closed unit disk. Each step
takes the image of a Brownian motion from the center
to the unit circle. At its endpoint one may stop
or choose the next disk centered there. The choices
may depend measurably on the past. The estimate is
uniform in any finite upper bound for the number
of steps.

One can take $M=n+D+L$. Allowing a larger parameter
gives additional latitude in the exceptional probability.

#pagebreak()
= Strategy

On the exact pair of contacts there is a conic
parameter $t$. On the region (3) this coordinate
is still available. The other two coordinates are
$w_i,w_j$ and the remaining squared distances are
small perturbations of rational functions of $t$.

Brownian motion in $t$ has repeated chances to
change signs. The Coulomb potential hardly changes
because of the field bound. At a typical endpoint
in $t$, changing some signs gives a family of
functions of two small variables. Each possible
final sign list must give nearly the starting
potential *and* nearly zero gradient somewhere.
We prove that only polynomially many lists pass
this test.

First we give the needed count in a general form.
The functions have poles but the *differences*
vary little on the bidisk. They approximately
translate one another by well-separated constants
at certain scales. We can therefore separate
groups of successful lists by components on which
the gradient is small. Within each component we
can make a finer division, using the gradient
of a new representative.

The degree of the rational functions in the count
will be polynomial in $M$, with an absolute exponent.
It is essential to avoid raising that degree to
the number of divisions. For example, using just
a polynomial count for one representative at
each division would not justify our probability
estimate.

We write $C,c$ for positive absolute constants that
can change from line to line, indicating additional
dependence where needed. In the algebraic estimates
a polynomial bound means $C d^C$ in a size $d>=2$.
All dimensions in those estimates are fixed.

#pagebreak()
= Some elementary degree bounds

Use the open complex bidisk $B=disk^2$. Write
$B_a=a B$ and use the maximum norm in this part.
Let $P=(P_1,P_2)$ be a rational map with numerator
and denominator degrees at most $d$. We will
work away from the coordinate axes, allowing
denominators which are products of their powers.
Assume
$
       norm(P) -> infinity quad "on approach to the axes"
$
in the closed bidisk. Both entries are nonconstant
and $P=0$ is finite there off the axes. Write
$
                   U(P,s)={x in B:norm(P(x))<s},              quad (5)
$
omitting the axes. The same convention holds
on a coordinate line with one coordinate fixed
at a nonzero value.

Here are degree facts we use. All the sets (5)
have at most polynomially many components. Each
component has paths of length at most polynomial
between any two of its points. On a coordinate
line the directions $[P_1:P_2]$ over
$norm(P)=s>0$ form a set of length at most
polynomial in the projective line metric,
with at most polynomially many connected pieces,
provided that level has real dimension at most
one. One can choose $s$ in any open interval
to have this property for a finite list of lines.
Indeed one need only avoid levels of a component
of $P$ constant on a line.

For the degree facts use real cylindrical algebraic
decomposition in fixed dimension. With a fixed
number of variables the numbers of cells and
the degrees and numbers of tests describing them
are polynomial. Projection and quantification
over a fixed number of additional variables still
have polynomial cost.

#pagebreak()
= Length and zero counts

For clarity, inside a cylindrical cell use paths
by lifting paths from the preceding coordinates,
along a graph or the middle of an interval,
with vertical segments at the ends. Intersect
with a bounded box in forming the cells, so only
bounded intervals occur. The descriptions cost
polynomially many tests of polynomial degree,
since the dimension is fixed. Paths can be
chosen in the open set (5). To connect cells,
join nearby points by a short segment whenever
the closures meet in the open set. Such chains
suffice since the equivalence classes of cells
so obtained are relatively closed, and there
are only finitely many cells.

Each coordinate on each path piece has polynomially
many intervals of monotonicity by the same
decomposition or the one-variable sign bound.
This proves the length assertion. For directions
use the two bounded affine charts of the projective
line and apply this argument to the image cells
of dimension at most one. These facts also show
that a neighborhood of radius $h<1$ of the
directions has area at most $C d^C h$, by covering
the arcs by disks.

Every relatively compact component of (5) contains
a zero of $P$. Indeed $P$ is proper from that
component to $B_s$ by the boundary values.
The fibers are finite since a compact analytic
set in an affine space is finite. The map is
therefore open and onto, also seen from the
positive local degrees at isolated fiber points.
Its total zero count with multiplicities is
at most $d^2$ by Bézout, counting only isolated
zeros off the axes. On this component the count
does not change on replacing $P$ by another
holomorphic pair differing by less than $s$
on the boundary, when both pairs are defined
on a neighborhood of the closure. Use the straight
homotopy and invariance of degree.

#pagebreak()
= A projection estimate for long components

Let a component of $U(P,s)$ meet $B_(1/8)$
and fail to be relatively compact in $B$.
It approaches the outer boundary. In the
component of $U(P,5s)$ containing it, take
the part in $B_(1/2)$. For at least one coordinate
the projection of that part has planar area
at least $c d^(-C)$.

We give the proof. Choose a point $a$ in the
original component of norm between $1/5$ and
$1/4$, at distance at least
$
                         r=c/(d+1)^2
$
from all the zeros of $P$. Indeed the component
meets all these radii, and there are at most
$d^2$ zero radii to avoid. Take $c$ small
absolutely. We will find an arc on an algebraic
curve of degree at most $d$, in $U(P,2s)$
within distance $2r$ of $a$, with diameter
at least $r/4$. It will lie in the component
of this larger open set containing $a$.

First take an irreducible curve through $a$ on
which $P_1=P_1 (a)$, and use its normalization.
On the connected piece through a chosen lift
of $a$ in
$
                    norm(x-a)<r, quad abs(P_2)<2s
$
either one reaches distance $r/4$ or there is
a point with $P_2=0$. In the first case use
a path to that distance. In the second assertion
the piece, if it stays at distance below $r/4$,
is relatively compact away from the axes and
has boundary $abs(P_2)=2s$. The conclusion follows
from the minimum principle for the modulus.
A constant $P_2$ in that disk cannot have such
a piece, since the curve has no compact component
there.

#pagebreak()
= From an arc to area

In the second case take an irreducible curve
$P_2=0$ through the point found, within distance
$r/4$ of $a$. On its normalization use the piece
$norm(x-a)<r$, $abs(P_1)<2s$ through that point.
This time the same alternative forces a path
to distance $r/4$ from the point, since there
is no joint zero in the ball. This proves the
assertion about an arc. The curves are obtained
by clearing denominators and taking components
meeting the open region off the axes.

On the smooth normalization of the curve containing
the arc, use a cutoff $u_0$ equal to one on the arc,
with compact support over the indicated component
of $U(P,5s)$ in $B_(1/2)$. Take a spatial cutoff,
one in $B_(1/3)$ and zero outside $B_(2/5)$,
and multiply by cutoffs in $P_l/s$, one up to
modulus two and zero above four. Restrict to
the component and extend by zero. This is smooth
since the cutoffs vanish near its boundary.
For any smooth conformal metric,
$
                         integral norm(grad u_0)^2<=C d^2 .
$
Indeed a nonconstant coordinate on the curve
has degree at most $d$, and an entry $P_l$
has degree at most $d^2$ by intersecting
with a generic fiber after clearing denominators.
Use the area formula on each coordinate or entry
where the cutoff varies. The factor $s^(-2)$
is canceled by the area of the disk of radius
$4s$. Constants have zero energy.

Choose a coordinate $v$ whose projection of the
arc has diameter at least $r/4$. Rotate it so
the real part covers an interval of that length.

#pagebreak()
= The level calculation

For almost every value in the interval there
is a regular level of $Re v$ through a point
with $u_0=1$. Along this level one can continue
until $u_0$ vanishes. Indeed $Im v$ is strictly
monotone in an orientation of the regular level,
and a whole component cannot stay in a compact
set of regular points. Equivalently, on that
compact set its speed in arc length is bounded
below. Thus the integral of $norm(grad u_0)$
on that level is at least one. By coarea
and Cauchy–Schwarz,
$
 r/4 &<= integral norm(grad u_0) norm(grad Re v) \
 &<= C d lr(( integral_(u_0>0) norm(grad Re v)^2 ))^(1/2).
$
The integral in parentheses is at most $d$ times
the area of the required projection, by the
degree of $v$. This proves the projection estimate.

We use the following version in one variable
too. On a coordinate line, any component of
$U(P,s)$ meeting $B_(1/2)$ and approaching the
outer boundary has, in its component at level
$5s$ inside $B_(9/10)$, planar area at least
$c d^(-C)$. Use a path in the original component
from the inner disk to modulus $3/4$ in the free
coordinate. Use a cutoff equal to one on this
path, tapering in the spatial variable between
$3/4$ and $7/8$, and in the values as on page
eight. Apply the same level calculation with
the free coordinate for $v$.

These arguments require no lower bound on the
thickness of an entire component. We only need
some of its points to meet one of our sections.

#pagebreak()
= A nested count

Here is the form used below. Take a finite forest
of depth at most $k+1$ counting the first level,
with at most $2^(k+1)$ vertices. Give each vertex
a pair $P$ as above, a threshold $a>0$ and one
component $U$ of $U(P,a)$ meeting $B_(1/8)$.
Use a common degree bound $d>=2$. Suppose

+ The root components are distinct components
  for one common pair and threshold.
+ All children of a given vertex use one common
  new pair and threshold. Their components are
  distinct and lie in the parent's component.
+ For the new pair $P'$ and threshold $a'$,
  throughout the bidisk off the axes,
  $
     a'+norm(P'-P)<a/H_0^6, quad
               H_0>=exp(C_2 (k+log d)) .                   quad (6)
  $
  Here $C_2$ is sufficiently large and absolute.

*Nested count.* The whole forest has at most
$
                         C (k+d)^C                            quad (7)
$
vertices, with absolute constants independent
of $H_0$ and of the thresholds.

The proof allows all the coefficients and scales
to depend on the forest. Our samplings are only
used to prove existence of sections with stated
properties. The power in (7) will be independent
of the constant in front of the logarithm in (2).

Use as *cores* of a vertex the components of
$
                         U(P,a/H_0^4)
$
in $U$ that meet $B_(1/8)$. Every child component
is contained in one such core. There are polynomially
many cores at any one vertex.

#pagebreak()
= Sampling lines

For each core approaching the outer boundary,
apply the projection estimate on pages seven to
nine. We can choose at most $C(k+d)^C$ coordinate
lines so that in each such case some line meets
$
             U inter B_(1/2) inter {norm(P)<5a/H_0^4}.       quad (8)
$
Indeed use independent coordinate values uniform
in the unit disk for each direction, avoiding zero.
A trial in the appropriate direction has success
probability at least $c d^(-C)$. There are at most
$2^(k+1) C d^C$ cases, so the union bound gives
the assertion with polynomially many trials.

On these lines, for each vertex choose an intermediate
level
$
                     a/H_0^2<s<2a/H_0^2
$
avoiding the constant-level exceptions on page five.
Use one complex unit linear form $b$ on $CC^2$ with
$
            abs(b P)>s/H_0
                quad "where" quad norm(P)=s                 quad (9)
$
on every sampled line in the bidisk, at every
vertex. To do this choose the kernel as a random
projective point with unitary invariant law.
The forbidden directions for each level curve
are in a neighborhood of radius $C/H_0$ of its
projective image. By page six the probability
of failure on one line and vertex is at most
$C d^C/H_0$. Use the union bound again with (6).
We can also avoid making $b P$ identically zero
on a line, since $P$ tends to infinity at the
axis. Varying the intermediate levels with the
vertices is harmless.

#pagebreak()
= Components in one line

Fix a sampled line. At a vertex retain every
line component of $U(P,s)$ in $U$ that contains
a point of (8). By (6) every retained line
component at a child lies in a retained line
component at the parent. In fact the child's
whole outer component is in the parent's region
$norm(P)<a/H_0^6$, and the point witnessing
retention lies in $B_(1/2)$.

Count first the retained components approaching
the boundary of the line disk. By page nine, each
supplies an area at least $c d^(-C)$ inside $U$
on this line, since $5s<a$. At any one depth the
different vertices have disjoint $U$, and in a
single vertex there are at most polynomially many
line components. Thus the total number of such
boundary cases on this line over all levels is
at most $C (k+1)d^C$.

A relatively compact retained line component
contains a zero of $b P$. At a point of (8)
its modulus is at most $10a/H_0^4$, smaller than
the boundary lower bound (9), so use the minimum
principle. Count these zeros with multiplicities.
They number at most $2d$ on a line for one pair,
by clearing the two denominators. On a relatively
compact retained component their number is unchanged
when using the children's pair, by (6), (9)
and Rouché, or the degree argument on page six.

Consequently the sum of these counts passed to
the retained line components of *all* the children
inside this component is at most its own count.
Indeed the new pair is common to the children,
the relevant subsets are disjoint, and their
closures stay inside the parent line component
by (6).

#pagebreak()
= Finishing the nested count

At the roots the total number of line components
is polynomial since the pair and threshold are
common there and there are polynomially many roots.
Each vertex also has polynomially many children
by the same observation for the new pair.

Thus relatively compact retained line components
whose parent component is missing or reaches the
boundary number at most $C(k+d)^C$, by the preceding
boundary count. From each, all descendants in
the line count are relatively compact. They cost
at most $2d$ at any subsequent depth by the zero
count on page twelve. This bounds the total number
of retained line components by $C(k+d)^C$.

Summing over the sampled lines and using (8),
we have bounded the number of vertices with even
one core approaching the bidisk boundary. At each
such vertex we may charge all its immediate children
at a polynomial cost.

It remains to count descent through relatively
compact cores. A vertex whose cores are all
relatively compact has at least one zero of $P$
in each core, and at most $d^2$ in their union.
Here one needs a core only if there is a child.
For each core the count is unchanged on passing
to the children's pair by page six and (6).
The zeros in all the child components inside the
core therefore cost at most its original count.

More explicitly, each child inside a compact core
has itself a relatively compact outer component.
It carries at least one zero, and the same argument
on its outer component bounds the sum passed to the
next generation. Thus from a vertex with only compact
cores at most $d^2$ descendants are possible at any
one later depth. Starting at the roots and the
immediate children already charged proves (7).

#pagebreak()
= The inverted sites

Return to (3). For convenience call a quantity
bounded if its modulus is at most $exp(C L)$
in the geometric estimates. When applied to a
vector use the same bound in norm. We indicate
when reciprocals are bounded as well.

Put
$
    h_l=frac(b_l,norm(b_l)^2), quad c_l=norm(b_l)^2
                               quad (l!=1).
$
Include a further label $*$ with $h_*=0,c_*=1$,
$G_*=u$, so for every $l!=1$ we have
$
                   G_l=c_l (z-h_l) dot (z-h_l).
$
All $h_l,c_l,1/c_l$ are bounded.
For the nonzero sites this uses the lower bound
on gaps from the column assumption, by taking
differences.

The new finite sites also have the four-column
bound with $C L$ instead of $L$, including their
column at infinity. Indeed translation by $-p_1$
acts on the five coordinates by a bounded invertible
linear map with bounded inverse. Exchange the first
and last coordinates and rescale the other finite
site columns by $1/c_l$. The old marked site
becomes the column at infinity and the old infinity
becomes the new site zero. In particular gaps and
triangle double areas of the new finite sites
have bounded inverses. For a triangle, append
the column at infinity and subtract multiples
of it in the other columns. The resulting three
affine columns are quantitatively independent,
which gives the area bound by subtracting the
first column from the other two and taking
the exterior product.

#pagebreak()
= Coordinates near the conic

Use the midpoint $h=(h_i+h_j)/2$, the distance
$2a=norm(h_i-h_j)$ and a real orthonormal frame
$e_1,e_2,e_3$ with $h_i=h+a e_3$.
Write
$
  z=h+x_1 e_1+x_2 e_2+x_3 e_3, quad
                  t=x_1+ii x_2, quad t'=x_1-ii x_2 .
$
With $s_l=G_l/c_l$,
$
       x_3=frac(s_j-s_i,4a), quad
                   t t'=frac(s_i+s_j,2)-a^2-x_3^2 .         quad (10)
$
By (1) and (3), $t,t'$ and their reciprocals
are bounded. The same solution formula for
$z$ works at fixed such $t$ and small independent
$w_i,w_j$ by setting $s_i=w_i^2/c_i$, $s_j=w_j^2/c_j$.
All coefficients are bounded. In particular
$
 G_l=A_l (t)+O(e^(C L)(abs(w_i)^2+abs(w_j)^2))
                                           quad (l!=i,j) .   quad (11)
$
This follows by substituting in the formula on
page fourteen. The error is a polynomial in
$w_i^2,w_j^2$ with bounded coefficients and
bounded degree. For the marked site $A_1=1$.

For each other $l$ including $*$, write
$h_l-h=y_1 e_1+y_2 e_2+y_3 e_3$ and $b=y_1+ii y_2$.
Using $t t'=-a^2$ on the conic gives
$
   frac(A_l (t),c_l)=norm(h_l-h)^2-a^2-overline(b)t
                                      +frac(a^2 b,t).         quad (12)
$
Here $abs(b)$ has bounded inverse by the triangle
bound.

#pagebreak()
= The marked points

The two roots of $t A_l (t)$ in (12) are nonzero
and distinct. The discriminant after dividing
by $c_l$ is
$
        (norm(h_l-h)^2-a^2)^2+4a^2 abs(b)^2 .
$
It has bounded inverse, and so do the leading
and constant coefficients. Thus roots, inverse
roots and inverse root gaps within this pair
are bounded.

There is also separation at least $e^(-C L)$
between the roots for different labels. Indeed
four simultaneous small contacts are excluded
by the columns. To see this directly use the
form
$
 cal(B)((r,x,s),(r',x',s'))=r s'+r' s-2 x dot x'.
$
On the span of the four real columns this
form has a positive vector, their first two
columns added together, with positive square
bounded below by $e^(-C L)$ by the gap. It has
signature $(1,4)$ in the ambient space. A real
unit vector orthogonal to all four in this form
therefore has negative square bounded away from
zero by $e^(-C L)$. For the quantitative assertion
diagonalize the form once to $"diag"(1,-1,-1,-1,-1)$.
Orthogonality to a positive vector $(u_0,u')$
bounds the first coordinate of the orthogonal
vector by $norm(u')/abs(u_0)$ times the norm
of its spatial part. The ratio squared is at
most $1-e^(-C L)$.

If four pairings with $(1,z,z dot z)$ were
smaller than $e^(-C' L)$, this bounded null
vector of norm at least one would lie within
$e^(-(C'-C)L)$ of the complex orthogonal line,
by the column bound. This contradicts the square
estimate for $C'$ large. Apply this to (12)
at one root using the bounded derivatives there
of the other Laurent polynomial.

#pagebreak()
= A typical trial endpoint

Call the roots for sites other than $1,i,j$
the marked points, two per label. The roots for
$*$ will be used separately. Choose $r=e^(-C_3 L)$
so small that all marked points have mutual gaps
at least $100r$ and are at least $100r$ from zero
and both roots for $*$.

On any circle of radius $2r$ about a marked
point, every $A_l$ for $l!=i,j$, including $*$,
and every reciprocal is bounded. Fix any list
of at most $k$ distinct marked labels. Except on a subset
of normalized arc measure at most $exp(-c k)$,
for every nonempty sublist $I$ and every choice
of signs and roots,
$
    abs(sum_(l in I) frac(plus.minus q_l,sqrt(A_l (t))))
           >=exp(-C k^6 L) max_(l in I) abs(q_l).             quad (13)
$
This uses the argument on pages ten to twelve
of the #cw. To specify the inputs, factor out
$sqrt(t)$ and use the quadratics $t A_l (t)$
of (12). They have just the root and coefficient
bounds there, with $L$ replacing the sum of the
geometric parameters.

Indeed after division by the largest charge the
sum without the common factor has valence at most
$C k^5$ on disks of radius a small fraction of
the nearest root distance, by the #pc. Near a
root of a largest term, at distance $e^(-C L)$
with sufficiently large constant, that term
dominates. A chain of $O(k L)$ overlapping disks
gives a lower bound $e^(-C k^6 L)$ for the supremum
on each test disk about the circle, by the growth
estimate from Jensen's formula there.

#pagebreak()
= The potential on a small bidisk

As in that argument the test disks can be taken
of radii comparable to $r$, using their inner
eighths for the cover. Remove the at most $C k^5$
zeros in each three-quarter disk by Blaschke
factors and apply Harnack to the remaining log
modulus after normalization. Outside disks of
relative radius $e^(-C k)$ about the zeros the
loss in the logarithm is at most $C k^6 L$.
The union over at most $3^k$ choices of coefficients
and a bounded number of test disks gives (13).
Call a point satisfying the estimates typical.

Fix such a $t$. Keep signs fixed for the other
exterior roots, where exterior excludes $i,j$.
Also keep fixed a choice of $sqrt(u)$ at zero
in the pair of small variables. For each sign
list $sigma$ on the chosen labels put
$
   V_sigma = sqrt(u) lr((
      frac(q_i,w_i)+frac(q_j,w_j)
                    +sum_(l!=i,j) frac(q_l,w_l) )) .         quad (14)
$
By (11) all the roots used here except $w_i,w_j$
are holomorphic units in their two squares near
zero, with bounds $e^(C L)$ on a bidisk of radius
$e^(-C L)$. This includes $sqrt(u)$.

Use coordinates
$
           X=(w_i/R,w_j/R), quad R=e^(-K/4)
$
and take gradients in $X$ with $t$ fixed. For
any prescribed $v_0 in CC$ we claim that at
most $C M^C$ sign lists admit a witness
$
 e^(-D-C L)<=abs(w_i),abs(w_j)<=e^(-K/2), \
 abs(V_sigma-v_0)+norm(grad V_sigma)<= e^(-D-8K).              quad (15)
$
The exponent in the count is absolute. Take the
constant in the lower distance bound large enough
for (1).

#pagebreak()
= Rational approximations

We prove the claim. In a nonempty test $K<=2D+C L$
by the distance bounds. Approximate (14) in $B$
by rational functions $U_sigma$ as follows. Write
the common pole part as
$
        T(X) lr(( frac(q_i,R X_1)+frac(q_j,R X_2) )) ,
                      quad T=sqrt(u).
$
Replace $T$ and each holomorphic summand including
its $T$ factor in (14) by Taylor polynomials through
degree $d_0=ceil(C_4 (D+K+1))$ in $X$.
We can take the errors in values and first derivatives
of (14) below $e^(-2D-12K)$ at every prospective
witness. Indeed the analytic terms before division
are bounded by $e^(C L)$ on $B_2$, and Cauchy gives
errors at most $e^(C L-c d_0)$ through one derivative
in $B$. Division at a witness costs at most
$e^(2D+C L)$ using (15). Take $C_4$ large absolutely.

We allow a further common linear perturbation
of all the functions smaller than $e^(-2D-12K)$
in value and derivative, chosen generically.
The maps
$
                         P_sigma=grad U_sigma
$
then have finite zero sets in the closed bidisk
off the axes. Indeed a common gradient translation
can be chosen to make every zero regular, by Sard's
theorem for finitely many maps. Bézout bounds
the resulting counts. Their degrees after clearing
the axes are at most $d=C(d_0+1)<=C M$.
Each entry is nonconstant by its pole. No lower
bound on the size of the perturbation is needed.

#pagebreak()
= Behavior of the approximations

The gradient tends to infinity on approach to
the axes, even near their intersection. To see
this let $T_0$ be the truncated $T$ and put
$
     M_1=max_(l=1,2) frac(abs(q_(i_l)),R abs(X_l)^2),
                           quad (i_1,i_2)=(i,j).
$
In the gradient of the pole part the derivatives
of the two fractions give maximum norm
$abs(T_0) M_1$. The derivative of $T_0$ contributes
at most $2 norm(grad T_0) M_1$.
But $abs(T_0)>=e^(-C L)$ and
$norm(grad T_0)<=e^(C L) R^2$ throughout $B$.
Use the dependence on the two squares and
Cauchy's estimates before rescaling. This
argument works on the closure too. The remaining
gradient stays bounded for fixed data.

For lists differing only at moduli at most
$delta$, the poles cancel and
$
 U_sigma-U_(sigma')=c_(sigma sigma')+E_(sigma sigma') (X), \
      abs(E_(sigma sigma'))+norm(grad E_(sigma sigma'))
                                <=delta e^(C L) R^2           quad (16)
$
in the bidisk. Again use the square dependence,
including for the truncations. The constant here
is the difference of the regular parts at zero.
For different lists with largest differing
modulus $delta$, (13) gives
$
       abs(c_(sigma sigma'))>=delta exp(-C k^6 L),            quad (17)
$
allowing for the common root of $u$ and the
factor two. There is no tolerance from the
Taylor approximations in this constant.

#pagebreak()
= Splitting the sign lists

Take one witness for each successful list in
(15). Begin with the group of all these lists.
A group with at least two members has a largest
modulus $delta$ on which its lists differ.
Divide it into smaller groups by choosing
$
 delta e^(-K/30)<=l_0<l_1<=delta, quad
       frac(l_1,l_0)>=exp(frac(K,30(k+1)))
$
with no differing modulus strictly between
$l_0,l_1$. Use the gaps on a logarithmic scale
between at most $k$ moduli. Fix the bits with
moduli at least $l_1$ to make the division.
There are at least two parts, and every
new largest differing modulus is at most $l_0$.

Use one representative from the group and
write $U,P$ for its approximation and gradient.
At every witness in the group,
$
                         norm(P)<=delta e^(-2K/5).            quad (18)
$
This follows from (15), (16), $delta>=e^(-D)$
and the approximation errors. At two witnesses
from different parts the values of $U$ differ
by at least
$
                          delta e^(-K/20).                    quad (19)
$
Indeed the representative's values are $v_0$
plus translations from (16) up to errors at most
$delta e^(-2K/5)$. The difference of these
translations has modulus at least
$l_1 exp(-C k^6 L)$ by (17). Use (2), with
$C_1$ sufficiently large.

Now take the components of $U(P,a)$ for
$
                         a=delta e^(-K/6)
$
that contain witnesses. Here $U(P,a)$ denotes
the open set (5), distinct from the function $U$.

#pagebreak()
= The polynomial bound

On each component the oscillation of $U$ is
at most $C d^C a$ by the path length estimate
on page five, integrating the gradient. This
is smaller than (19) by (2). Hence every
occupied component contains lists from a single
part. Use those lists as one new group, even
if other lists from the same part occur elsewhere.

Take the occupied components in this first step
as roots of the forest on page ten. Whenever
the lists in a vertex number at least two,
repeat the construction with that group.
The children of one vertex use a single new
representative and threshold. They are distinct,
and each lies in the predecessor component
by (6), verified next, and the common witness
point in the two components. Every witness
has norm at most $e^(-K/4)$ in the normalized
coordinates and hence lies in $B_(1/8)$.

In (6) we can take
$
                  H_0=exp(frac(K,1000(k+1))).
$
Indeed the threshold decreases by at least
the factor $exp(K/(30(k+1)))$, and the gradient
change is bounded by (16) with the old $delta$.
Also $K/(1000(k+1))>=C_2 (k+log d)$ by taking
$C_1$ large. The depth is at most $k$, since
at least one further bit is fixed at every split.
There are at most $2^k$ lists and each internal
vertex has at least two children. Thus the size
condition before (6) holds.

Each successful list gives one leaf. For at
most one successful list the claim is immediate.
Otherwise (7) gives the polynomial bound asserted
in (15), with absolute exponent since $k<=n$
when trials with $k$ distinct labels are possible.
More generally take the actual list length
as depth bound in (7) if it is smaller.

#pagebreak()
= Motion of the potential

Work first along one curve in (3). Adjoin
$sqrt(u)$, using the normalized cover and a choice
over the start. Run Brownian motion on this
surface up to exit. Its projection gives the
original Brownian motion up to a change of clock,
and the original exit law by the Dirichlet problem.
One can exhaust by smooth boundaries avoiding
branch values. If $u$ is identically zero use
zero for the additional root.

Write
$
 T=sqrt(u), quad Q=sum_l frac(q_l,w_l), quad
       a_0=sum_l frac(q_l,w_l^3), quad Z=sum_l frac(q_l b_l,w_l^3).
$
Use the holomorphic potential $V=T Q$, consistent
with (14) for the local choices of signs.
Differentiating $G_l$ and using $w_l^2=G_l$ gives
$
      dif V=(a_0-2 z dot Z) dif T + T Z dot dif z .           quad (20)
$
In this formula we may replace $(a_0,Z)$ by
$(a_0-alpha u,Z-alpha z)$ for any scalar $alpha$
since $z dot dif z=T dif T$.

By (3) and the formula for $G_i$, $norm(z)>=e^(-C L)$.
We may choose $alpha$ so that both remainders
have norm at most $e^(C L) norm(H)$. Indeed
$
                      H=(a_0 z-u Z,z times Z).
$
Use a largest coordinate of $z$ to match the
corresponding coordinate of $Z$, then use the
cross product and the first triple. Consequently
the coefficients in (20) after subtraction are
at most $e^(C L) norm(H)$ even when $z$ is null.
There is no division by $T$ in this estimate.

#pagebreak()
= The random motion in the plane

For a disk chain do this on each disk, continuing
the choice of $T$ at the joins. At a zero one
can use the symmetric choice of lifts. Equivalently
follow the projected Brownian path with its
continuous square root, choosing the initial sign
by a fair bit at a zero. Outside the initial
point isolated zeros are polar, and this gives
the lifted law by the symmetry of the cover. A Brownian
motion on a Riemann surface uses a smooth conformal
metric. Its holomorphic coordinates are continuous
local martingales, with quadratic variations given
by squared derivative norms using the same clock.

The expected total variations in this quadratic
sense of the bounded coordinates $z,T$ are
at most $e^(C L)$, also over a whole chain by
telescoping the martingale square identities.
By (20), (3) and the maximal inequality,
$
 pr[ sup abs(V-V("start"))>e^(-D-8K)/2 ]<=e^(-c K).          quad (21)
$
Indeed the expected quadratic variation of $V$
is at most $e^(-2D-40K+C L)$. One may first stop
on interior compact sets. These estimates also
hold conditionally starting at any stopping
point of the motion.

Over the whole motion $t$ in (10) is a planar
Brownian motion up to a change of clock and
stopping. This follows from the continuous
martingale time change since its two coordinates
have equal quadratic variations and zero cross
variation. Constant segments use zero planar
time. We may continue by independent Brownian
motion. As in the #cw it suffices to put necessary
conditions on the continued motion for survival
on the original graph. We never assume a free
planar law conditional on survival.

Take a disk of radius $e^(C L)$ containing the
range of $t$ in (3) and the marked points with
all the disks of radius $10r$ around them well
inside. Continue in the plane to the large
disk exit.

#pagebreak()
= One batch of trials

Use the trial construction on pages nineteen
to twenty-three of the #cw. We specify the
bounds and the changes. Omit the label of any
marked disk of radius $r$ containing the start.
At first entry to the closed disk of radius $r$
at a new marked label, use a trial from there
to first exit at radius $2r$ around the same
point. Use each label once in a batch, whichever
of its two points was encountered first.
A batch consists of $k$ completed trials.

For the continued motion, conditional on the
path pieces outside these trials including the
entrance and exit points but excluding durations
of trials, the parities of continuation of
$sqrt(t-a)$ for the respective centers $a$ are
independent. Each bit has both probabilities at
least an absolute $c_0>0$. Indeed the joint
transitions factor by the strong Markov property.
Disintegrate each trial over its exit location.
After lifting to the square root disk the two
lifts have weights given by the Poisson kernel
at relative starting radius $1/sqrt(2)$.
No other label can be tried inside one trial,
and the exterior data suffice to select the
trials in the large disk. As on page twenty
of the #cw we do not record trial durations.

Mark as affected a label approached at either
point to within
$
                              r_*=e^(-K/2)
$
before batch completion. During a trial, even
conditional on its exit location, the probability
of such an approach to its center is at most
$C/K$. Use the annulus probability
$frac(log 2, log(2r/r_*))$ and the Poisson kernel
as on page twenty there. Condition also on the
individual approach indicators. The affected
list is now determined, and the unaffected
bits still have independent probabilities
bounded below by $c_0/2$.

#pagebreak()
= Successful parities

The event of completing a batch with at least
$eta k$ affected trial labels before the large
disk exit has probability at most $e^(-c k)$
for any fixed small $eta>0$, taking $C_1$ large.
As on page twenty-one of the #cw, from distance
at least $r$ the probability of reaching $r_*$
at one center is at most $C L/K$. After reaching
a new affected label, use this bound for earlier
trials and at future entrances, at most $2k$
labels in total. The same bound on the first
acquisition holds with the initial label omitted.
Thus one may iterate a bound $C k L/K$ for the
conditional probability of one more affected
trial label. No conditioning on completion is
used here.

The last exit is typical for the list of trial
labels except with probability at most $C e^(-c k)$,
by (13) and the Poisson kernel at the last
entrance. At a typical endpoint while still on
the graph, (21) gives the value test in (15)
with half the tolerance off its exceptional event.
The gradient takes at most the other half.
Indeed use (20) on the bidisk at that endpoint,
where $z,T$ have first derivatives bounded by
$e^(C L)$ by (10), (11) and page seventeen.
The small field is needed only at the point
for this derivative calculation. The bounds
on $w_i,w_j$ follow from (1) and (3).

For each unaffected label along the path we have
$
                  G_l=A_l (t)(1+O(e^(-K/3)))
$
by (11), the lower bound on $abs(t)$ and the
two separated roots in (12). The omitted initial
label may always be treated as affected. Thus
the small correction has a single root near one.

#pagebreak()
= Probability of surviving a batch

The exterior data determine continuation of each
unaffected exterior root up to exactly its trial
parity if it was tried. Indeed the other trial
disks miss its zeros and pole. A label neither
tried nor initially omitted stays outside its
two disks. In using the exterior data for this
statement only paths compatible with survival
matter. In particular $t$ stays away from zero.

Allow arbitrary signs at the affected trial
labels and the omitted initial label, and either
sign for $T$ at the endpoint. The variables
$w_i,w_j$ are free in (15). With fewer than
$eta k$ affected trial labels, the conditional
probability of a list passing this necessary
test is bounded by
$
            2^(eta k+2) C M^C (1-c_0/2)^((1-eta)k) .
$
Indeed apply the polynomial bound on page
twenty-two at the fixed final $t$, with the
other signs fixed, to the unaffected trial
labels. The subset test in (13) already allows
all sublists. The initial value of $V$ is fixed.

Choose $eta$ small in terms of $c_0$, then $C_0$
large in (2). The last display is at most
$e^(-c k)$. Combining with the exceptional
estimates by a union bound, the probability of
completing the batch before the actual stop
is at most $e^(-c' k)$. This also holds if too
few labels are available or $t$ is constant,
when completion is impossible.

We can take $C_0$ large enough depending on
$A$ that this bound is below $M^(-A)/2$.
Before completing one batch the number of
distinct marked disks of radius $r$ met is
at most $2(k+2)$, including an unfinished
trial and the initial label.

#pagebreak()
= Recording the windings

For completeness we give the resulting packet
count. Use the subdivision on pages twenty-four
to twenty-six of the #cw in the $t$ plane.
Start with a square containing the large disk,
of side $e^(C L)$, and subdivide into quarters
down to side between $r/10$ and $r/5$. Assign
each marked point to one child at each split.
A square is occupied if assigned a point and
visited if its concentric enlargement by a
factor ten meets the path. There are $O(L)$
scales.

On the event that at most $2(k+2)$ marked disks
are met, except with additional probability
at most $M^(-A)/2$, at most
$
                            C L^2 log M                       quad (22)
$
visited occupied squares occur in total. Indeed
at each scale of side $a$ start an attempt on
a new such visit and continue to distance $100a$
from that square's center before starting the
next attempt at a further new visit. Only a
bounded number of squares are encountered in
one attempt. For the estimate continue the
planar motion beyond any stop if necessary.
In one attempt the chance of meeting the
$r$-disk of a point assigned to that square
is at least $c/L$, by the annulus formula up
to radius $50a$ about the point. The points
for successive attempts are distinct.

The probability of fewer than $c b/(2L)$ successes
in $b$ attempts is at most $e^(-c' b/L)$ by
conditional exponential moments. Use independent
extra trials if necessary, and allow one unfinished
attempt at the actual stop. Taking $b=ceil(C L log M)$
and summing over the scales proves (22), since
$L<=M$.

#pagebreak()
= The common output list

Keep only the subdivision tree obtained by splitting
visited occupied squares. The number of possibilities
is at most exponential in (22), recording the child
slots and visit indicators. Allow arbitrary final
sectors of width $pi/8$ at any label with a point
in a visited last-level leaf, and also at $i,j$.

For each unvisited occupied leaf with center $a$
one parity bit suffices for all assigned points
$a'$. Indeed on the path
$
                 t-a'=(t-a) lr((1+frac(a-a',t-a)))
$
and the fraction has modulus below $1/4$.
This gives one root near one of the last factor.
Use another bit for the common denominator $t$
in (12). For labels with both points in unvisited
leaves the correction in (11) is single valued
after taking the root near one, since all distances
to these points stay at least $c r$.

Record both $t$ endpoints on a grid of mesh
$e^(-C L)$. With sufficiently large constant,
their records determine every needed factor
angle up to the indicated bits and an error
below $1/100$, by the lower distance bounds.
For the initial packet, subdivide each half-plane
into sectors of width at most $pi/4$. There are
only $n^C$ initial sector lists, since ray tests
on the squares are linear sign tests in the real
and imaginary parts of $(1,z,u)$, with consistent
endpoint conventions. Each initial sector resolves
the ambiguity between opposite approximate roots.

Thus (22) gives a common list of the size (4)
at the claimed angular tolerance. This proves
the pair winding theorem. The same argument
applies to constant projected paths, with only
boundedly many visits per scale.

#pagebreak()
= A plurisubharmonic version

Use any open part of the graph satisfying (3).
For each input packet there is a plurisubharmonic
function $h$ on this part with
$
 0<=h<=1, quad h>=1-M^(-A) quad "on the input packet",
$
vanishing outside the list (4) with angles allowed
up to $pi/6$. This is a consequence of the disk
chain formulation.

Take a continuous $h_0$ between zero and one,
equal to one on the stated inner sectors of
the output list and zero outside the enlarged
sectors. Recursively set $h_(a+1)$ equal to
the infimum of averages of $h_a$ on boundaries
of analytic disks centered at the point, with
images of the closed disks in the open part.
Use normalized arc length on the parameter circle.
The constant disk is admissible.

The functions decrease and are upper semicontinuous.
Indeed each disk can be moved with the center by
small translations in $z$, continuing its roots by
the near-one square roots of ratios. Compactness
keeps the disks admissible. Upper semicontinuity
then follows inductively by reverse Fatou and
taking the infimum.

The infima can be attained to any positive error
by measurable choices. For each rational threshold,
the set admitting a disk with average below that
threshold is covered by open neighborhoods with
one such moving disk. Use a countable subcover.
Take a fine finite rational mesh and use the
first available disk for the least applicable
threshold, including a threshold above one.
This gives Borel choices. Iterating backwards
with errors summing to the desired tolerance
shows that each $h_a$ is bounded below on the
input packet by $1-M^(-A)$, by the theorem.

#pagebreak()
= Omitting one of the two charges

The limit $h$ is upper semicontinuous and
satisfies the disk submean inequality by bounded
convergence, which proves the plurisubharmonic
assertion.

There is a useful variant where one of the two
sites, say $j$, carries *no* charge. Keep it
in the column condition but omit its root, term
and sign. The other sites retain the strength
bounds on page two. Work on
$
                 G_j=0, quad d_i>=K
$
and suppose
$
   norm(z)<=e^(C_5 L), quad
   d_l<=D+C_5 L quad (l!=j), \
   dist(H,CC C_j)<=exp(-D-20K) .                             quad (23)
$
Here $C_5$ is any fixed absolute constant, and
$dist$ uses the Hermitian norm. The theorem
and the plurisubharmonic assertion on relative
open subsets hold with constants allowed to
depend also on $C_5$.

Indeed (10) and (11) work with $s_j=0$, and
the conic geometry is unchanged. The pair region
is smooth there with local coordinates $t,w_i$.
For the disk recursion one may move the disks
by small translations in these two coordinates
using (10), again lifting the roots by small
relative changes. The trial endpoint calculation
now has only one variable in (14), namely $w_i$.

For (20), at any given point subtract a multiple
of $C_j$ from $H$ giving the residual in (23).
Equivalently subtract that multiple of $(1,b_j)$
from $(a_0,Z)$. This does not change (20) on
tangent vectors to the surface, since
$
 (1-2 b_j dot z) dif T+ T b_j dot dif z
                  =G_j dif T-frac(T,2) dif G_j=0 .
$

#pagebreak()
= The single remaining variable

For the stationary value calculation keep the
rational approximations in $X_1=w_i/R$. Add to
all of them the same term
$
                         e^(-4D-30K)/X_2
$
in an auxiliary second variable. Give all
witnesses $X_2=1/100$. The changes in values and
derivatives there are smaller than $e^(-2D-12K)$.
The poles in the two separate variables now
ensure divergence of the gradient at the axes,
and the common linear perturbation and the
degree estimates apply as before. Differences
are unchanged. This proves the claim by the
same count. An exterior coefficient at the
missing site was never used in (13).

One can also use this variant close to the cone.
Take the conditions in (23) with $20K$ replaced
by $40K$, take $d_i>=K$ and replace the exact
cone condition by
$
                   abs(G_j)<=e^(-C_6 (D+K))
$
with $C_6$ sufficiently large. Project to
$G_j=0$ keeping $t,w_i$ fixed in (10). The changes
in $z$ and the exterior squares are bounded by
$e^(C L) abs(G_j)$. Continue the roots by small
ratios. The bounds of (23) hold on the image,
increasing $C_5$ by a fixed amount. For detail,
$H$ and all changes per unit perturbation cost
at most $e^(C(D+L))$ by the depth bounds,
and $norm(C_j)>=e^(-C L)$ in this pair region.
The last inequality follows on page thirty-three.

The projection is holomorphic, so disks and curves
project with their original parameter laws.
The projected signs change by less than $1/100$
in angle, taking $C_6$ large.

#pagebreak()
= Checks on the projection

To see the asserted column bound, suppose
$norm(C_j)$ very small. Then $z=u b_j+O(norm(C_j))$.
Since $G_j$ is small, its defining equation
implies
$
          abs(1-u norm(b_j)^2)<=abs(G_j)+e^(C L) norm(C_j).
$
It follows that $z$ is close to $h_j$, with
error at most $e^(C L)(abs(G_j)+norm(C_j))$.
But $G_i$ at $h_j$ equals $c_i norm(h_i-h_j)^2$,
whose reciprocal is bounded. This proves the
lower bound using the distance test on $i$.
The change in distance to the column line
is therefore also at most $e^(C(D+L)) abs(G_j)$
by the bound on $H$ and the formula for
orthogonal projection.

For the near-cone assertion subdivide the input
packet into sectors of width at most $pi/4$,
at polynomial cost as on page twenty-nine.
Each projects inside one packet. The output
angles after returning from the projection may
be enlarged to $pi/7$ for the probability
statement and $pi/5$ for the plurisubharmonic
statement. In the latter take the maximum of
the pullbacks for the input subdivision.
All constants in choosing the depth (2) may be
fixed with slack to allow the indicated increase
of $C_5$.

These conclusions control the signs where two
specified distances remain small. On a domain
cut out by two depth inequalities, either shallow
wall is a possible exit. In particular the sign
estimate alone gives no lower bound on the
probability of leaving instead by a prescribed
field level.
