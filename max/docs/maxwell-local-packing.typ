#set document(title: "Local packing at linear logarithmic precision on Coulomb sheets")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.9pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let cp = link("maxwell-complex-planes.typ")[complex plane argument]
#let nl = link("maxwell-null-lines.typ")[null line estimate]
#let rm = link("maxwell-root-mass.typ")[root mass estimate]
#let tp = link("maxwell-transverse-pair.typ")[transverse pair theorem]
#let pw = link("maxwell-pair-windings.typ")[pair winding argument]
#let grad = math.nabla
#let lap = math.op("Δ")
#let dist = math.op("dist")
#let card = math.op("card")
#let vol = math.op("vol")
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")

= Packing at linear logarithmic precision

If the Coulomb field on a complex branch
is very small throughout a graph of two
complex variables, its harmonic equations
control the derivatives normal to the graph.
Each differentiation may lose an inverse
power of the bilinear square of the normal.
When this is expensive there is a straight
null line extremely close to the graph. The
cost per derivative then matches the gain
per power of the Taylor variable.

We obtain a logarithmic cost linear in both
the number of sites and the log inverse chart
size. We give the graph estimate, a packing
bound for the small values, and transverse
boundary estimates using just two constant
linear combinations of the field. The two
rows work simultaneously on all local
branches, even on all sublists containing
the anchor.

The argument uses quantitative geometry
of the sites, with only one lower bound on
a charge. It does not require regularity of
the common zeros or the absence of complex
critical curves. These are paper proofs.

#pagebreak()
= Setup

Take $n$ real sites $p_l$ in the ball of
radius two in three dimensions, with
$
                   L>=ell=log(n+2).
$
Assume pair distances at least $e^(-L)$
and least singular value at least $e^(-L)$
for every four distinct columns among
$
                    (1,p_l,norm(p_l)^2), quad (0,0,1)
$
including the first site. The middle block
in the last column is zero. Use complex
strengths $abs(q_l)<=e^L$, $abs(q_1)>=e^(-L)$.
Fix these data. All assertions are for
sufficiently large $n$ with absolute bounds.
Constants $C$ may increase.

Use any sublist $I$ containing one.
Write $z in CC^3$, using bilinear products
and Hermitian norms. Put
$
 b_l=p_l-p_1, quad u=z dot z, \
              G_l=1-2 b_l dot z+norm(b_l)^2 u, \
 H=(f,g)=sum_(l in I) frac(q_l,v_l^3)
                   (z-u b_l,z times b_l), quad v_l^2=G_l .
$
Use arbitrary local signs at nonzero
squares. Take $X>=L$ and a center with
$
         norm(z_0)<=e^X, quad min_(l in I) abs(G_l (z_0))>=e^(-X).
                                                                  quad (1)
$
For a fixed sufficiently large $B_0$ the
branch is defined on the ball of radius
$100 e^(-B_0 X)$ about $z_0$. There
$norm(H)<=e^(C X)$, by the polynomial
formulas and small relative changes in
the squares. We call the concentric closed
ball of radius $e^(-B_0 X)$ the chart.

#pagebreak()
= The graph and packing estimates

*Theorem 1.* In real orthonormal coordinates,
complexified and with no translation of
the origin, write $z=(x,w)$, $w in CC^2$.
Let $x=lambda(w)$ be a holomorphic graph
over a complex ball of radius $e^(-Y)$,
$Y>=X$. On it suppose
$
             norm(z)<=e^X, quad abs(G_l)>=e^(-X) quad(l in I).
$
Use continuous roots on this graph. Then
$
                      sup norm(H)>=e^(-C n Y).                quad (2)
$
There is no assumption on the orientation
of the normal or on $abs(u)$. For example
a graph radius $n^(-A)$ and polynomial
bounds on coordinates and reciprocal
squares cost $O(n ell)$ in the logarithm
when $L=O(ell)$.

*Theorem 2.* On any chart of page two
and for every $h>=X$, the set
$
                   {norm(H)<=e^(-C_0 n h)}                  quad (3)
$
can be covered by at most
$
                 (n h)^C e^(2h)
$
balls of radius $e^(-h)$. Also its image
under any orthogonal projection onto a
*real* three-plane has three-dimensional
volume at most $e^(-12h)$.

Here $C_0$ is a sufficiently large absolute
constant. Both conclusions hold with the
same constants for the set given
by the two-row test on the next page.

#pagebreak()
= A universal pair

Take two independent uniform complex
unit rows on $CC^6$ and write $A$ for
the matrix with these rows. Put $P=A H$.

*Theorem 3.* With probability at least
$1-e^(-n)$, Theorem 2 applies to
$
                       norm(P)<=e^(-C_0 n h)
$
simultaneously for all the choices of
$I,X,z_0$, signs and $h$ in that theorem.
The following also holds on the same event.

For each such choice there is a unitary
frame with coordinates $(y_1,y_2,t)$
centered at $z_0$ and a cylinder
$
       abs(y_1)<=r_1, quad abs(y_2)<=r_2, quad abs(t)<=r_3 ,
$
where for fixed absolute $B_3>B_2>B_1>B_0$
$
           e^(-B_l h)<=r_l<=2e^(-B_l h) quad(1<=l<=3).
$
With $a=e^(-C_1 n h)$ for an absolute
$C_1$ we have
$
      abs(P_1)>=10a quad "when" abs(y_1)=r_1, \
      norm(P)>=10a quad "when" abs(y_2)=r_2                  quad (4)
$
in the cylinder. All constants are uniform.
The frame and radii can depend on the
individual chart, branch and scale.
In particular for $h=X=L=O(ell)$ the
radii can all be inverse polynomial, with
log clearance cost $O(n ell)$.

#pagebreak()
= Local degree and scope

The cylinder of Theorem 3 has the following
additional properties. For any holomorphic
perturbation of $P$ on a neighborhood of
the cylinder of supremum norm at most $a$,
use the perturbed pair $P'$.

+ For each fixed $(y_2,t)$ in the indicated
  disks the equation $P'_1=lambda_1$ in the
  first disk has at most $C n$ roots for
  $abs(lambda_1)<=a$.
+ For each fixed $t$ the equations
  $P'=lambda$ in the transverse bidisk
  have at most $C n^2$ solutions for
  $norm(lambda)<=a$.

These numbers are constant in the stated
ranges including the perturbations, counting
multiplicities. A count of zero is allowed.
The map to each open target ball, on its
inverse image in the open disk or bidisk,
is finite proper. One may use Taylor models
of degree $C n$ about the center.

*Proximity at the center.* If
$norm(P(z_0))<=a$ the two-variable count
is positive. Indeed the center solves the
problem with target $P(z_0)$ and $t=0$.
Thus every allowed perturbation has a
zero on every indicated $t$ slice within
distance $e^(-h)$ of $z_0$. This uses
the frame at that center.

These are local inputs of the type on page
two of the #rm. Constructing a precise
mass function, or measuring proximity in
prescribed fibers, can require further
losses. We do not assert clearance
in one common frame at every center.
The pair of rows is common to the whole
construction.

The proof begins with (2). It uses the
null directions and inversion identities
of the #cp, and a derivative estimate
that keeps track of the loss when a
normal becomes almost null.

#pagebreak()
= Information on straight lines

Recall (7) on page eight of the #cp. At
any center $z$ satisfying (1), for every
unit vector $v in CC^3$ with $v dot v=0$,
$
        max_(0<=k<2n) norm([t^k] H(z+t v))>=e^(-C n X).
                                                                  quad (5)
$
The statement there uses the list size
instead of $n$ and the margin parameter
$X$. Its assumptions hold on each sublist.
Translation of site columns is uniformly
conditioned, and that argument needs
the four-column margin only on sublists
including the anchor. It uses at most
three slopes close to the anchor slope
and detects that class by both blocks
of the vector and their linear terms.
Thus (5) applies also at $u=0$.

In particular, given any fixed sufficiently
large absolute $B$, on the straight line
segment with complex parameter $abs(t)<=e^(-B Y)$,
$Y>=X$, we have
$
               sup norm(H(z+t v))>=e^(-C_B n Y) .           quad (6)
$
Use Cauchy's coefficient bound. Here the
branch is continued from $z$.

On page four of the same argument each
component of $H$ is harmonic for the
complex Laplacian. With $T=u I_3-2z z^top$,
where $I_3$ is the identity matrix, one has
$
      z times f=-u g, quad T^top T=u^2 I_3, \
        (u dif f+ f z^top) T " is symmetric of trace zero". quad (7)
$
We write $dif f$ for the Jacobian matrix.
The last formula is obtained by clearing
powers of $u$ in (5) there. It extends
through $u=0$ by holomorphy.

#pagebreak()
= Data on a graph

We prove Theorem 1. Let $B_*$ denote a
large absolute constant to be chosen later.
Assume on the graph
$
                    norm(H)<=epsilon=e^(-B_* n Y).
$
The parameter ball of $w$ is denoted by
$D$. Inside its concentric three-quarter
ball the derivatives of $lambda$ through
any fixed order are bounded by $e^(C Y)$,
using Cauchy on $D$. We work on smaller
balls below. Local continuations of the
roots at a graph point agree along the
graph near that point by continuity.

Take the frame orientation positive, changing
one coordinate sign if necessary. Use the
following functions of $w$ on $D$,
$
  z=(lambda,w), quad U=z dot z, quad
  d=(1,-grad lambda), quad delta=d dot d, \
   H_k=(partial_x^k H)(lambda,w), quad k>=0 .
$
They are holomorphic, including at zeros
of $U$ or $delta$. We use derivatives in
the indicated real orthonormal frame,
and rotate the vector blocks accordingly.
For every graph point $H$ has the chart
of page two about that point in ambient
coordinates. In particular for a fixed
$C_2$ we may use
$
                 norm(H_k/k!)<=e^(C_2 (k+1)Y) .              quad (8)
$

We will bound higher derivatives by the
small value on the graph, paying separately
for the sizes of $U$ and $delta$. Only
an upper bound is required for the graph
derivatives. The lower bounds for these
two functions will be needed at just one
point on a small patch.

#pagebreak()
= The first normal derivative

On the concentric two-thirds ball of $D$,
$
                    norm(U^4 delta H_1)<=epsilon e^(C Y).
                                                                  quad (9)
$
Indeed the derivatives of $H_0$ there are
bounded by $epsilon e^(C Y)$. Write
$F=(partial_x f)(lambda,w)$. By tangential
differentiation on the graph,
$
                     dif f=F d^top+O(epsilon e^(C Y)).
$
Use the last identity of (7), evaluated
on the graph. With $v=T d$ it says that
$U F v^top$ is within $epsilon e^(C Y)$
of a symmetric trace-free matrix. Its
trace and skew part thus satisfy
$
       abs(U F dot v)+norm(U (F v^top-v F^top))
                                        <=epsilon e^(C Y) .
$
Apply the skew part to $v$ and use the
trace bound. Since $v dot v=U^2 delta$,
$
                     norm(U^3 delta F)<=epsilon e^(C Y) .
$
Differentiate $z times f=-u g$ in $x$
and multiply by $U^3 delta$. The terms
from differentiating $z$ and $u$ have
the factors $f,g$ themselves and cost
at most $epsilon e^(C Y)$. The preceding
estimate handles $z times F$. This gives
(9), without any lower bound on $U$ or
on a field derivative.

Here and below each use of the notation
$epsilon e^(C Y)$ allows an increase of the
absolute constant in the exponent. We keep
a uniform bound on the cost *per order*
in the next calculation.

#pagebreak()
= Cauchy data through many orders

Set
$
                    J_k=U^(2k+2) delta^(2k) H_k .
$
For $0<=k<=n^2$ on the concentric half
ball of $D$,
$
                 norm(J_k)<=epsilon e^(C(k+1) Y) .            quad (10)
$
The starting estimates are the assumption
on $H_0$ and (9), using upper bounds on
$U$ and $delta$. The recurrence is
$
 delta H_(k+2) = 2 grad lambda dot grad H_(k+1)
                +(lap lambda) H_(k+1)-lap H_k ,                quad (11)
$
with derivatives in $w$ and componentwise
interpretation. Indeed use the chain rule
in $(x-lambda(w),w)$ and the ambient
Laplacian of $partial_x^k H$.

Multiply (11) by $U^(2k+6) delta^(2k+3)$.
On replacing $H_l$ by
$U^(-2l-2) delta^(-2l) J_l$, each derivative
can cost one extra inverse of each factor.
The right side therefore has only bounded
nonnegative powers of $U,delta$, their
derivatives through order two, derivatives
of $lambda$ and coefficients polynomial
in $k$. It is linear in the $J_l$ and their
derivatives through order two. The identities
hold wherever $U delta!=0$ and hence by
continuation if this product is not identically
zero. If it is, (10) is immediate.

Shrink the radius at each step by
$e^(-Y)/(10 n^2)$, starting on the two-thirds
ball. All derivative and coefficient losses
per step are then $e^(C Y)$ by Cauchy,
$Y>=ell$ and $k<=n^2$. This proves (10).

#pagebreak()
= Nearly straight directions

Here is the geometric observation used
with (10). Take a parameter ball inside
the half ball of $D$, of radius at least
$e^(-Y)/(1000n)$. Assume $abs(delta)<=e^(-s)$
throughout this ball, with $s>=C_3 Y$ for
a sufficiently large fixed $C_3$.
Through the central graph point there
is a unit null direction with the following
property. Along the line in this direction
for complex times $abs(t)<=e^(-B Y)$ the
$w$ coordinates stay in the concentric
quarter ball and
$
                       abs(x-lambda(w))<=e^(-s/2) .           quad (12)
$
Here $B$ is a sufficiently large absolute
constant. The parameter radius can also
be decreased by any fixed numerical factor,
increasing $C_3,B$.

To prove this, with center $w_0$ solve
$
          w'(t)=-grad lambda(w(t)), quad w(0)=w_0 .
$
The solution stays in an eighth of the
ball for $abs(t)<=e^(-C Y)$, by the bounds
on the first two graph derivatives. For
instance use contraction on bounded
holomorphic paths by integrating along
segments, choosing this time radius small
enough. On the path
$
   frac(d,d t) lambda(w(t))=1-delta(w(t)), \
   frac(d,d t) grad lambda(w(t))=-frac(1,2)grad delta(w(t)) .
$
By Cauchy on the parameter ball,
$norm(grad delta)<=e^(-s+C Y)$ on its
inner half. Integration gives graph points
within $e^(-s+C Y)$ of the corresponding
points on the line with velocity $d(w_0)$.

#pagebreak()
= A unit null direction

The Hermitian length of $d(w_0)$ is at
least one. On dividing by this length
we obtain a unit vector $a_0$ with
$abs(a_0 dot a_0)<=e^(-s)$. Add a multiple
$theta overline(a_0)$ to make it null.
Indeed
$
       a_0 dot a_0+2 theta+
               theta^2 overline(a_0 dot a_0)=0
$
has a solution of modulus at most
$2e^(-s)$ by Rouché. Renormalize to
unit length. Dividing time by the
original length and making this change
costs at most $C e^(-s)$ in the line
comparison. The Lipschitz bound for
$lambda$ now gives (12), by taking
$C_3$ sufficiently large. The entire
comparison stays in one ambient chart
about the initial point if $B$ is large.
In particular the graph roots used at
the displaced $w$ agree there with
continuation from the initial point.
To see this use the graph over the
straight segment between these parameter
values and bound its displacement by
$e^(C Y)$ times the parameter displacement.

For later use take $Y<=s<=C_3 Y$ as well.
Then one may use *any* unit null line,
decreasing the time radius to $e^(-B Y)$
with $B$ sufficiently large after $C_3$.
No upper bound on $delta$ is required
in this range. The Lipschitz bound gives
(12) immediately. Increase $C_3$ in the
large range and then $B$ in both ranges
so in every case
$
    abs(x-lambda(w)) e^(C_2 Y)<=e^(-s/4)                     quad (13)
$
and the displacement is within half the
ambient convergence radius of (8).

#pagebreak()
= Choosing the scale of the defect

Take $B$ also large enough for (6).
Fix a large absolute $A_1$ after $B$,
and take $B_*$ on page seven last.
Use $n>=A_1$ sufficiently large. Let
$D_l$ be concentric balls about the
center of $D$ of radii
$
      r_l=lr((1/8+l/(8n))) e^(-Y), quad 0<=l<=n ,
$
writing $D_l$ only in this argument.
If $sup_(D_0) abs(delta)<=e^(-A_1 n Y)$
use (13) with $s=A_1 n Y$. The graph
bound on $H_0$ and the Taylor tail from
(8) give on the line segment
$
             norm(H)<=epsilon+2 e^(C_2 Y-A_1 n Y/4) .
$
This contradicts (6) when $A_1$ is large.

Otherwise set
$
              s_l=max(Y,-log sup_(D_l) abs(delta)).
$
These values decrease from at most
$A_1 n Y$ to at least $Y$. Thus for some
$l<n$ one has $s_l<=2s_(l+1)$. Put
$s=s_(l+1)$. In $D_l$ choose $p$ with
$
                      abs(delta(p))>=e^(-3s).
$
On $D_(l+1)$ the upper bound
$abs(delta)<=e^(-s)$ holds if $s>Y$.
There is room around $p$ for a ball of
radius $r=e^(-Y)/(100n)$ with several
fixed enlargements in $D_(l+1)$.

To use the derivative estimate we will
also need control of the cost of dividing
by $U$, even if it vanishes at $p$.

#pagebreak()
= The inversion factor

There is a $p_*$ within $r/10$ of $p$
with
$
            min(abs(U(p_*)),abs(delta(p_*)))>=e^(-C s).
                                                                  quad (14)
$
Indeed choose $d_0=e^(-C_4 s)<r/100$,
$C_4$ sufficiently large. By the derivative
bounds and $s>=Y$, $abs(delta)>=e^(-4s)$
on the ball of radius $2d_0$ at $p$.

Write $x=lambda(w)$ on this ball.
Some point within $d_0$ of $p$ has
$norm(w)>=d_0/2$. Suppose
$abs(U)<=e^(-C_5 s)$ on the larger ball,
where $C_5$ is sufficiently large after
$C_4$ and the fixed chart bounds.
At our point
$
    norm(x grad lambda+w)=norm(grad U)/2
                             <= C e^(-C_5 s)/d_0
$
by Cauchy. Since $norm(grad lambda)<=e^(C Y)$,
we get $abs(x)>=c d_0 e^(-C Y)$ for an
absolute $c>0$. But
$
 x^2 delta = U+(x grad lambda-w) dot (x grad lambda+w).
$
Its left side has modulus at least
$c^2 d_0^2 e^(-2C Y-4s)$, while the
right side has modulus at most
$e^(-C_5 s+C Y)/d_0$, with the possible
increase of $C$ independent of $C_5$.
This contradiction proves (14).

The uncentered coordinates in this
calculation are important. They allow
the same argument if the graph passes
through the vertex of $u=0$.

#pagebreak()
= Averaging the divisions

Use the ball $D_*$ at $p_*$ of radius $r$,
still inside $D_(l+1)$. By (14), submean
and the upper bounds $e^(C Y)$, the averages
on $D_*$ of
$
                   log^- abs(U), quad log^- abs(delta)
$
are at most $C s$, using $log^- t=max(0,-log t)$.
These nonnegative functions also have
averages at most $C' s$ on every ball of
radius $r/2$ centered in the quarter ball
of $D_*$, by the fixed volume ratio.
The zero sets have measure zero by (14).

Take logs in (10) and use the submean
inequality for $log norm(H_k)$ on these
smaller balls. We obtain throughout the
quarter ball
$
             norm(H_k)<=epsilon e^(C (k+1) s)
                             quad (0<=k<=n^2).              quad (15)
$
A vanishing function simply satisfies
the estimate. There is no need for
$U delta$ to be bounded away from zero
along a chosen path.

Apply (13) at the center of $D_*$. Use
the Taylor series in $x$ at the graph
point with the same $w$ as the point
of the null line. Set
$
                       m=ceil(A_1 n Y/s).
$
Then $1<=m<=n^2$ for large $n$ and
$m s<=2 A_1 n Y$. Use (15) for terms
through $m-1$ and (8), (13) for the tail.
It follows on the segment that
$
           norm(H)<=m epsilon e^(C m s)
                            +2 e^(C_2 Y-A_1 n Y/4) .
$
This contradicts (6) by first taking
$A_1$ and then $B_*$ large enough.
Theorem 1 follows, allowing an increase
of the constant in (2).

#pagebreak()
= Geometry with fixed real dimension

We record the elementary complexity facts
needed in passing from graphs to packing.
Use bounded ambient dimensions, at most
an absolute constant throughout. For
semialgebraic sets given by $d>=2$ or
fewer polynomial tests of degrees at most
$d$, a polynomial cost means $d^C$. Allow
a fixed number of additional quantified
real variables, with the same convention.

We use real cylindrical algebraic
decomposition in fixed dimension as
on pages five and six of the #pw. In
particular projection, Boolean operations
with polynomially many tests, taking a
description of the boundary, and counting
connected components have polynomial
cost. We use that a semialgebraic image
cannot increase real dimension and that
a semialgebraic set of smaller dimension
than the ambient one has measure zero.
Both facts follow from the cell decomposition,
using also the graph of a map.

Here are details of the covering estimate
we need. For a bounded such set $S$ in
$RR^k$, take a regular cubical grid of
mesh $r$, with independent shifts uniform
modulo $r$. The expected number of closed
cubes touching $S$ is at most
$
              d^C sum_(J subset.eq {1,...,k})
                    r^(-card(J)) vol_(card(J))(pi_J S) ,     quad (16)
$
where $pi_J$ is coordinate projection to
the indicated coordinates. Use one for
the zero-dimensional volume of a point.

#pagebreak()
= Cubes touching a set

Indeed a cube meeting the set away from
its faces and with no part of the set on
its boundary contains an entire connected
component. Otherwise count a meeting on
one of its faces. Apply the same argument
on each grid hyperplane to the section
of the set there, and continue. A lower
dimensional face costs at most a fixed
number of incident higher dimensional
faces at each step. The component bound
on every section is polynomial in $d$,
including special sections. Thus it
suffices to count, for each $J$, those
grid values of the indicated coordinates
that lie in $pi_J S$. The expected count
is exactly the corresponding volume in
(16) divided by $r^(card(J))$.

In particular if $S$ in a bounded box
of fixed size has real dimension at most
$j$, it has a cover by $d^C r^(-j)$ balls
of radius $r$ for $0<r<=1$, by decreasing
the mesh by a constant factor. Its
$r$-neighborhood has volume at most
$d^C r^(k-j)$. In applying (16) itself we
can use the actual projected volumes
even when all the projections have interior.

We next convert a large three-dimensional
projection of a compact set into a
holomorphic parametrization on which to
use (2). The original section need only be
real semialgebraic. We will continue its
real coordinate functions as holomorphic
functions of three independent complex
variables.

#pagebreak()
= A real section

Use $RR^6=CC^3$. Let $S$ be compact,
of the complexity just described, inside
the real unit ball. Suppose an orthogonal
projection $pi$ onto a real three-plane
satisfies
$
                   vol_3 (pi S)>=eta, quad 0<eta<=1 .
$
Use orthonormal coordinates on this plane.
There is a real ball in it of radius
$(eta/d)^C$ over which we have a section
$Z(s) in S$ extending holomorphically to
the corresponding complex ball, bounded
there in norm by an absolute constant.
The extension is for the map into $CC^3$.
The projection $pi$ is only real linear.

Choose in each fiber the lexicographically
first point of $S$, using its six real
coordinates. Its graph is semialgebraic
of polynomial cost, since the fibers are
compact and one may quantify over a
competing point. Write $x_j (s)$ for its
real coordinate functions. Each satisfies
a nonzero real polynomial equation
$
                         Q_j (s,x_j (s))=0
$
of polynomial degree. Indeed a description
of the graph of $x_j$ uses polynomially
many tests. Their product, after deleting
zero and constant polynomials, vanishes
everywhere on the graph since it has
empty interior.

Factor each polynomial, retaining the
product $P_j$ of the distinct irreducible
factors depending on the last variable.
Away from the zeros of the other factors
we have $P_j (s,x_j (s))=0$. In particular
each product has positive degree in the
last variable because $pi S$ has positive
volume.

#pagebreak()
= A complex ball for the section

Exclude from the real base the boundary
of $pi S$ and the cells of dimension below
three in a decomposition on which the
section is continuous on each full cell.
Include their boundaries and any exceptional
factors independent of the last variable
from page seventeen. This costs only a
lower-dimensional set of polynomial
complexity. For each $P_j$ include also the
zeros of its leading coefficient and
discriminant in the last variable. Both
are nonzero polynomials by squarefreeness
over the rational function field.

Include $P_j (s,2)$ and $P_j (s,-2)$ in
these tests, first discarding any factors
corresponding to constant roots $2,-2$.
Those factors cannot contain a section
value. The new polynomial tests are then
nonzero. All together the exclusions have
a neighborhood of radius $(eta/d)^C$ of
volume less than $eta/2$, by page sixteen.
An entire real cube of side $(eta/d)^C$,
increasing $C$, remains inside $pi S$ in
one continuity region.

To ensure complex clearance, take the
product of the nonzero polynomial tests
for the leading coefficients, discriminants
and excluded values. It has degree at most
$d^C$. On the middle half of this real cube
choose a maximizer of its absolute value.
There is a complex ball at this point of
radius $(eta/d)^C$ free of its zeros. Indeed
on rescaling the half cube to the unit cube,
Markov's inequality in each real variable
bounds any partial derivative of order $m$
by $(C d^C)^m$ times the maximum. Taylor's
formula gives the required neighborhood,
which on the real part stays inside the
original cube.

#pagebreak()
= Continuing without a height loss

On this simply connected complex ball each
chosen real coordinate continues as a
holomorphic root, since the leading
coefficient and discriminant do not vanish.
It gives the selected coordinate on the
real ball by continuity and separation of
the roots. Its complex values omit both
$2$ and $-2$. As its value at the center
is in $[-1,1]$, it stays bounded by two
on a sufficiently small fixed concentric
fraction, independently of all coefficients.
This follows by Montel on lines through
the center, with infinity the third omitted
value on the Riemann sphere. Otherwise on
unit disks a sequence would reach modulus
two at arguments tending to zero, contrary
to spherical convergence on a subsequence
and the central bound. Recombine real and
imaginary parts using these holomorphic
extensions. This proves the section claim.

At the real center the derivative $D$ of
$Z$ as a complex matrix obeys
$
                      norm(D v)>=norm(v) quad (v in RR^3)
$
because $pi Z(s)=s$ on the real ball.
Its second complex singular value is at
least one. In fact the complex orthogonal
complement of a first right singular vector
has real dimension four and intersects
$RR^3$ nontrivially in $CC^3$.
Consequently some two by two minor has
modulus at least $1/3$ by the exterior
square. Use those two input coordinates,
fixing the other coordinate at its central
value. The image contains a holomorphic
graph over the two indicated *complex*
output coordinates, on a ball of radius
$(eta/d)^C$. This holds even after further
shrinking the parameter ball by a fixed
factor, as we detail next.

#pagebreak()
= A holomorphic graph of small values

Write $r=(eta/d)^C$ for a radius on which
the section is holomorphic and bounded.
On a fixed smaller ball, Cauchy bounds its
first two derivatives by $C/r$ and $C/r^2$.
The minor on page nineteen gives an inverse
bound $C/r$ for the corresponding two by
two derivative. Multiplying by this inverse
makes the derivative stay within $1/4$ of
the identity on a ball of radius $c r^3$
in these two input variables, $c>0$ small.
By contraction the projected image contains
a ball of radius $c' r^4$ where the inverse
is holomorphic. This proves the graph claim.

Here is the small-value estimate we use on
the complex parameter ball. A holomorphic
function $F$ bounded by one there and by
$e^(-T)$ on the corresponding real ball,
for large $T$, satisfies
$
             abs(F)<=e^(-c T)
$
on a fixed smaller complex ball, with
$c>0$ absolute. Indeed rescale the ball to
unit size. A polynomial of degree $m$ on
a complex ball has supremum at most
$e^(C(m+1))$ times the supremum on the
real ball, by Lagrange interpolation on
a real cube inside it as on page eight of
the #cp. On a fixed sufficiently small
concentric ball the degree $m$ Taylor error
is at most $e^(-3C(m+1))$ for $m>=1$, taking
$C$ from interpolation. Use interpolation
on that ball with $m=floor(T/(2C))$, and
reduce $c$ to absorb fixed factors. The
same reasoning applies componentwise to
a vector of fixed length.

#pagebreak()
= Shadows on one chart

For this step take $b>=ell$ with $b>=L$.
Use coordinates $z=z_*+r Y$, $Y in CC^3$,
where
$
                       e^(-B_0 b)<=r<=1 .
$
Assume the branch is defined on $norm(Y)<20$
with $norm(z)<=e^(3 b)$ and
$abs(G_l)>=e^(-3 b)$ on $I$. Then
$norm(H)<=e^(C b)$ there. Fix a compact
semialgebraic set $S$ inside $norm(Y)<=1$
described by at most $(n b)^10$ tests of
degrees at most $(n b)^10$.

For an absolute $K$ sufficiently large,
$
     norm(H)<=e^(-K n b) quad "on" S
       ==> vol_3 (pi S)<e^(-100 b)                          quad (17)
$
for every real orthogonal projection
to three dimensions. Indeed otherwise
apply pages seventeen through twenty with
$eta=e^(-100 b)$ and $d=ceil((n b)^10)$.
Since $log(n b)<=C b$, the section radius
is at least $e^(-C b)$. By shrinking its
complex domain by a fixed factor we can
ensure $norm(Z(s))<=2$ there, by the
uniform bound on the section, Cauchy and
the central bound one.

Apply the real-to-complex estimate on
page twenty to $H(z_*+r Z(s))$ after
dividing by $e^(C b)$. Throughout a smaller
complex ball it is bounded in original
units by $e^(-c K n b)$ for large $n$.
Its image points in the spatial chart
include a graph over two original complex
coordinates, on a ball of radius at least
$e^(-C b)$ after scaling back by $r$.

#pagebreak()
= Using the graph theorem

The graph just obtained meets Theorem 1
with $X=3 b$, $Y=C b$ after ordering the
coordinates. The graph radius and the
ambient bounds used here are independent
of $K$. Choosing $K$ large gives the
contradiction in (17).

Take a vector polynomial $Q(Y)$ of degree
at most $C_4 n b$ approximating
$H(z_*+r Y)$ on the closed unit ball
to within $e^(-K' n b)$, for a fixed
$K'>K+10$ to be enlarged. This follows by
Taylor truncation in the ball of radius
twenty, with $C_4$ depending only on $K'$
and the other fixed constants. All sets
below defined by a fixed number of norm
tests on this polynomial are inside the
complexity allowed in (17) for sufficiently
large $n$. In particular
$
       S_0={norm(Y)<=1, norm(Q)<=e^(-(K+1)n b)}
$
has every real three-dimensional projection
of volume at most $e^(-100 b)$.

We next estimate projections of
$
       S_A={norm(Y)<=1, norm(A Q)<=3e^(-K' n b)}
$
with $A$ as in Theorem 3. This set contains
the part of the unit ball where
$norm(P)<=e^(-K' n b)$, since the operator
norm of $A$ is at most $sqrt(2)$. It also
contains the part where
$norm(H)<=e^(-K' n b)$, by the triangle
inequality. The next step will be needed
only for $S_A without S_0$.

#pagebreak()
= Random rows and real fibers

Fix a projection $pi$ onto any three real
coordinate axes. In one fiber consider
$
                 Q(Y)/norm(Q(Y))
       quad "for" norm(Y)<=1, quad Y in CC^3 without S_0 .
$
The image has
real dimension at most three since this
is a real three-dimensional fiber.
It has polynomial complexity in $n b$ by
page fifteen. We may therefore cover it
by $(n b)^C delta^(-3)$ balls of radius
$delta$, with
$
                  delta=3 e^(-(K'-K-1)n b) .
$
By changing the constant in the radius
take centers on the unit sphere, whenever
the image is nonempty.

If the fiber meets $S_A without S_0$ then
at some center $v$ we have $norm(A v)<=C delta$.
For a fixed complex unit vector $v$ this
costs probability at most $C' delta^4$.
Indeed each independent row gives a scalar
with bounded planar density, by unitary
invariance and the first-coordinate law
on the unit sphere in $CC^6$. Thus the
probability of a meeting is at most
$(n b)^C delta$ on each fixed fiber.
The events in the rows and base coordinates
are semialgebraic.

Integration and Markov's inequality now give
$
  "Pr"(vol_3 (pi(S_A without S_0))>e^(-100 b))
                           <=(n b)^C delta e^(100 b) .        quad (18)
$
The exponent four in the row probability
is strictly larger than the dimension of
the fibers. A single complex row would
not give this argument.

#pagebreak()
= Simultaneity

Use integers $k=ceil(X)$ and $b=ceil(h)$.
For each $k$ put $r=e^(-B_0 (k-1))$.
For each $I$, among the centers satisfying
$norm(z_*)<=e^k$ and
$min_(l in I) abs(G_l (z_*))>=e^(-k)$ take
a maximal $r$-separated set. Its size is
at most $e^(C k)$ by volume. For every
such center use the ball in $z$ of radius
$2r$ and every choice of the signs.
Every chart on page two lies inside one
of these balls with the corresponding
branch, since $e^(-B_0 X)<=r$. The signs
chosen to agree at $z_0$ agree throughout
by local uniqueness.

The hypotheses of page twenty-one apply
with scaling $2r$ for each $b>=k$. Indeed
$2r>=e^(-B_0 b)$, and on the ball enlarged
by twenty the squares have small relative
change by the derivative bounds with
$B_0$ sufficiently large. This uses
$k-1>=k/2$ and $k>=ell$.
The powers and constants from page
twenty-one now apply to all such balls.

Take the union bound in (18) over coordinate
triples, these balls, lists and signs,
at most $e^(C(k+n))$ choices for each
$k,b$. Summing over all $b>=k>=ceil(L)$
costs at most $e^(-2n)$ in failure
probability, with $K'$ sufficiently large.
Indeed the negative term in the log of (18)
is $-(K'-K-1)n b$, which dominates both
$C(n+b)$ and the logarithm of the polynomial
factor. Fix rows outside this failure set.

#pagebreak()
= Counting balls

For each of the chosen charts and integer
scales, every three-coordinate projection
of $S_A$ has volume at most $2e^(-100 b)$.
By containment in the unit ball, every
higher-dimensional coordinate projection
has volume at most $C e^(-100 b)$ as well.

Apply (16) at mesh $r'$ between $e^(-16 b)$
and one in the scaled $Y$ coordinates.
The terms with three or more coordinates
cost a bounded amount before the polynomial
factor, since $6 dot 16<100$. All others
cost at most $C(r')^(-2)$. Hence at most
$(n b)^C (r')^(-2)$ cubes suffice. At mesh
$e^(-b)/4$ these give the asserted cover
of radius $e^(-h)$ back in $z$, including
the polynomial factor in Theorem 2, since
$b<=h+1$ and $2r<=1$. At mesh $e^(-15 b)$
they give, under *every* real orthogonal
projection to three dimensions, total
volume at most
$
                    (n b)^C e^(-15 b).
$
To get the stated bound $e^(-12h)$ even
when $b$ is close to $log n$, increase the
precision scale as follows.

Use the estimate for this same ball with
$b'=ceil(C_5 h)$ in place of $b$, for
$C_5$ a sufficiently large fixed constant.
Then $(n b')^C e^(-15 b')<=e^(-12 h)$.
For the covering assertion still use mesh
$e^(-h)/4$, giving the same polynomial
factor and $e^(2h)$ as before. Choosing
$C_0=2 C_5 K'$ ensures every small-value
condition in Theorems 2 and 3 implies
the one on page twenty-two at scale $b'$.

#pagebreak()
= A first row at every center

This proves Theorem 2 and the packing part
of Theorem 3. For the boundary assertion
impose also that the first three entries of
the first row, denoted by $a_0$, have norm
at least $e^(-n)$. This fails with probability
at most $C e^(-6n)$ by the bounded density
of those coordinates. The joint event thus
has probability at least $1-e^(-n)$.

We claim at every center (1) there is a
unit null vector $v$ with
$
           max_(0<=k<2n) abs([t^k]P_1 (z_0+t v))
                                             >=e^(-C n X).   quad (19)
$
Only the scalar row $P_1$ occurs here.
For each $l!=1$ write $k_l=norm(b_l)^2$.
We have
$
            norm(k_l z_0-b_l)>=e^(-C X).
$
Indeed $G_l=k_l (z-b_l/k_l) dot (z-b_l/k_l)$,
and $k_l>=e^(-2L)$. Choose a unit null
vector with
$
 abs(a_0 v)>=e^(-n-C ell), quad
      abs((k_l z_0-b_l) dot v)>=e^(-C X) quad(l in I, l!=1).
$
To see this, use the vector
$
                  (1-t^2,ii (1+t^2),2t)
$
normalized in Hermitian norm for real
$0<=t<=1$. Its pairing before normalization
with any fixed vector has coefficient norm
at least a constant times the norm of that
vector by invertibility. For the corresponding
unit vectors, the sets of moduli below
$n^(-6)$ have length $O(n^(-3))$.

#pagebreak()
= Isolating the anchor

Indeed three interpolation points spaced
by a fixed fraction of the set length bound
the coefficients by $C n^(-6)$ divided
by the square of that length. This proves
the last assertion and a union bound gives
the choice of direction.

On the resulting line put
$
 c_l=frac(2(k_l z_0-b_l) dot v,G_l (z_0)), quad c_1=0
$
using the fraction for $l!=1$. All slopes
other than the anchor have moduli between
$e^(-C X)$ and $e^(C X)$. Write the projection
of the column $(z-u b_l,z times b_l)$ in
the first row along the line as $A_l+t B'_l$.
In particular $B'_1=a_0 v$. Put
$lambda_l=frac(q_l,v_l (z_0)^3)$. As on page
seven of the #cp the univariate generating
function is
$
 sum_(k>=0) frac([t^k] P_1 (z_0+t v),binom(-1/2,k) w^(k+1))
    =sum_(l in I) lambda_l
       lr((frac(A_l,w-c_l)+frac(2(c_l A_l-B'_l),(w-c_l)^2))) .
$
This follows by expanding
$(A_l+t B'_l)(1+c_l t)^(-3/2)$ on the chosen
branch.

On a circle of radius $e^(-C_6 X)$ enclosing
only the anchor, with the other slopes at
least twice as far from zero, the product
of all $(w-c_l)^2$ has modulus at least
$e^(-C n X)$ and coefficient sum at most
$e^(C n X)$. After clearing, the numerator
is the polynomial part at infinity computed
from the first $2n$ coefficients.

#pagebreak()
= Choosing the first radius

If the maximum in (19) were smaller than
$e^(-C_7 n X)$ with $C_7$ sufficiently large,
the generating function on this circle
would have modulus at most $e^(-C_7 n X/2)$.
Here $abs(binom(-1/2,k))>=2^(-k)$.
Integration after multiplying by $w$ bounds
the absolute value of the double-pole
coefficient $-2 lambda_1 B'_1$. This
contradicts $abs(lambda_1 B'_1)>=e^(-X-n-C ell)$,
proving (19).

Fix the chart, $h>=X$ and branch. Put
$
                  r=e^(-B_1 h), quad B_1>B_0+10
$
with $B_1$ fixed, returning to the notation
of Theorem 3. By (19) and Cauchy there is
a point $p$ within $r/8$ of $z_0$ with
$
                      abs(P_1 (p))>=e^(-C n h).              quad (20)
$
Choose a random unitary frame at $z_0$
with Haar law and an independent radius
$r_1$ uniform in $[r,2r]$. With probability
at least $9/10$ the circle in this first
coordinate line of radius $r_1$ avoids
all zeros of $P_1$ by distance at least
$
                    d=frac(c r,n h)                          quad (21)
$
for a sufficiently small absolute $c>0$.

This is the zero-set estimate of pages three
through five of the #nl. We include the
argument to distinguish the cost of missing
the zeros from the cost of the lower bound
on the whole boundary.

#pagebreak()
= Near a random circle

Rescale by $r$ about $z_0$. On the ball
of radius ten the function
$
                  U=log abs(P_1)-C X
$
is nonpositive and subharmonic, using (1)
and a large enough constant. Its value at
the rescaled $p$ is at least $-C n h$.
The real Laplacian measure has mass at
most $C n h$ on the ball of radius four.
Indeed submean bounds the integral of
$-U$ on the ball of radius six by using
a slightly larger ball about the chosen
point. Then test with a smooth cutoff.

For a ball of radius $s<=1/4$ at a zero
in the ball of radius three the mass is
at least $c' s^4$. The spherical means
of the logarithm about a zero increase
at least as fast as log radius by Jensen
on almost all complex lines through that
point. Apply the radial derivative formula
for spherical means, for example integrating
from $s/2$ to $s$. This gives the stated
power in real dimension six. Consequently
$C n h s^(-4)$ balls of radius $s$ suffice
to cover all these zeros by packing.

A fixed ball of radius $2s$ is met by the
rescaled random circle with probability
at most $C s^5$. Indeed sample $O(1/s)$
angles forming an $s$-net on the circle.
At each angle the position has bounded
six-dimensional density by the independent
radius in $[1,2]$ and the uniform first
unit vector. Enlarge the ball by $C s$
and use the union bound. Taking
$s=c/(n h)$ proves (21).

#pagebreak()
= The scalar lower bound

Take $B_2>B_1$ sufficiently large that
$4 e^(-B_2 h)<d/2$, for $d$ in (21).
For $r_2<=2e^(-B_2 h)$ and $r_3<=r_2$
the first face in (4) is then separated
from the zeros by $d/2$. We claim there
$
                         abs(P_1)>=e^(-C n h) .               quad (22)
$
Take the complex line from $p$ in (20)
through a point of this face. On a disk
at $p$ of radius $R=e^(-B_0 h)/2$ we have
$abs(P_1)<=e^(C X)$. Choose a circle at $p$
of radius $R'$ between $sqrt(r R)$ and
$2 sqrt(r R)$ avoiding the zeros. By Jensen
on the larger disk the number of zeros
inside the chosen circle is at most
$
                 frac(C n h,log(R/R'))<=C' n ,
$
since $B_1>B_0+10$. This use of widely
separated radii eliminates an extra log
loss in the degree.

Factor the zeros on the $R'$ disk by
Blaschke factors. The remaining nonvanishing
factor is bounded above by $e^(C X)$ by
the maximum principle and below at $p$ by
(20). By Harnack on its logarithmic deficit
it is bounded below by $e^(-C n h)$ on the
half disk containing the point on the face.
Each Blaschke factor there at that point
has modulus at least $d/(4R')>=e^(-C h)$
by the zero separation. This proves (22)
uniformly over the face.

#pagebreak()
= Clearing the second face

Choose $r_2$ independently and uniformly
between $s=e^(-B_2 h)$ and $2s$. Use
$r_3=e^(-B_3 h)$, writing $h'=B_3 h$ and
$rho=e^(-h')$. Choose $B_3$ sufficiently
large after $B_2$. All cylinders are inside
the original chart. By the packing already
proved, the set in the chart with
$
                      norm(P)<=e^(-C_0 n h')
$
has a cover by $(n h')^C rho^(-2)$ balls
of radius $rho$.

For a fixed such ball to touch the face
$abs(y_2)=r_2$ with $abs(t)<=rho$, its center
relative to $z_0$ must have norm at least
$s/2$ and $t$ coordinate of modulus at most
$2rho$. The latter event costs probability
at most $C(rho/s)^2$ under the random
frame, by the bounded planar density of
one coordinate of a unit vector. Given
the frame, the radius condition costs
at most $2 rho/s$. Hence the probability
that this face meets any of the balls
is at most
$
                         C(n h')^C rho/s^3 .
$
This is less than $1/10$ for sufficiently
large fixed $B_3$, since $h>=log(n+2)$.
We used unconditional estimates for both
faces. By the union bound they work
together for some choice of frame and
radii. Take $C_1$ sufficiently large
after $C_0 B_3$ and the constant of (22).
This proves (4).

#pagebreak()
= Degree on the cylinder

Let $a=e^(-C_1 n h)$. With the indicated
perturbations and targets of page five,
the boundaries in (4) stay clear under
straight homotopies. The zero sets over
these targets are compact in the open
disk and bidisk and are therefore finite.
Here we use that a compact analytic subset
of affine space has dimension zero.
The boundary estimates also give properness
over the open target balls by compactness
on closed subballs. By degree invariance
the counts with complex multiplicity are
constant as asserted, including changes
of the free variables in their closed disks.

For an upper bound approximate $P$ at the
chart center by a Taylor polynomial of
degree $ceil(C n)$ in all three coordinates,
using a sufficiently large absolute $C$.
The neighborhood of radius $e^(-B_0 h)$
has bound $e^(C' X)$ and the cylinder is
inside the ball of radius $4 e^(-B_1 h)$.
The geometric tail is thus below $a$ by
$B_1>B_0+10$. The Taylor model has the
same counts by homotopy. Its first equation
has at most $C n$ roots on a slice up to
an increase in $C$. Bézout in the two
transverse variables gives at most $C n^2$
isolated solutions counted with multiplicity.
Possible components elsewhere are immaterial.

This finishes Theorem 3. It is a boundary
and degree estimate for a linear pair.
The #tp also addresses prescribed frames
with a quantitative Taylor minor, and
has a distance estimate for perturbed
roots. Here a frame is chosen locally
from the geometry of the small set.
No global projection of all these local
models is asserted.
