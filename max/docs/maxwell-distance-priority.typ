#set document(title: "Choosing transverse precision by logarithmic distance")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[packet surface argument]
#let gl = link("maxwell-green-levels.typ")[Green level argument]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let card = math.op("card")
#let intt = math.op("int")
#let db = $partial_(overline(t))$
#let re = math.op("Re")

= Choosing precision by logarithmic distance

Consider a holomorphic motion following an
algebraic curve to high precision. We want to
predict the signs of $n$ square roots along the
motion. A single branch of the curve might
describe it only for a short time. Several
branches can almost coincide and the closest
one can keep changing.

We give a sign test using a *sum* of logarithmic
distances to branches. In a fiber with at most
$M$ nearby roots, precision $C M log(n+2)$ in
that sum suffices. The loss is linear in $M$.
There is no separation condition on the roots,
even within one fiber. The degree of the whole
curve can be a much larger polynomial.

Our change to the #mt is to maximize the
product of the working precision and the amount
of a logarithmic budget left at that precision.
Comparison on the two sides of the maximum
identifies a tight group of roots. The budget
itself gives a subharmonic function for testing
escape with constant probability.

We prove this for algebraic models in fixed
dimension. Approximate equations for the signs
are enough. All assertions are on paper.

#pagebreak()
= The model

Let $n>=2$, $ell=log(n+2)$ and fix $A>=1$ and
a positive integer $d$. Use maximum norm and
write $Y=(y,t) in CC^d times CC$.
The model gives a multiset
$
                    a_1 (t),...,a_N (t) in CC^d
$
for $abs(t)<=3$, where $1<=N<=n^A$. Take
algebraic curves in $(y,t)$ of total degree
at most $n^A$, with $t$ nonconstant on each
component. On their normalizations use finite
covers over a neighborhood of the closed disk,
meaning unions of components above that
neighborhood on which $y$ is finite and the map
is proper. Take the $y$ values with local degrees
and allow fixed positive integer weights on
these covers. Thus at a branch value the multiset
is taken by continuity.

We need no uniform upper bound on the $a_i$.
Let $beta$ be real harmonic on a neighborhood
of the disk. Put
$
 D_f (Y)=beta(t)+sum_(i=1)^N
                log max(norm(y-a_i (t)), e^(-f)), quad f>=0 .
$
For $norm(Y)<=3$ require
$
 B/2<=D_0 (Y)<=2B, quad
 card {i:norm(y-a_i (t))<=1}<=M,                          quad (1) \
                 C_0 M ell<=B<=n^A , quad 1<=M<=N .
$
Here $C_0$ is sufficiently large depending only
on $A,d$, as are all constants $C$ unless indicated.
Throughout we may increase $C_0$. Polynomial
bounds mean $n^C$ independent of $C_0$.

Every $D_f$ is continuous and plurisubharmonic.
This follows from the maximum of logarithms and
a constant on ordinary sheets, then continuity
and removability across the exceptional fibers.
On lines contained in them one can also use the
fixed fiber formula directly.

#pagebreak()
= Actual motions

Use at most $n$ holomorphic functions $G_j$ on a
neighborhood of $norm(Y)<=3$ with absolute value
at most $n^A$. We require only polynomially many
sector words on $norm(Y)<=5/2$. Specifically,
dividing the circle into 32 equal half-open sectors
from zero, suppose the simultaneous sectors of
the $G_j$ give at most $n^A$ words, assigning
sector zero at zero.

This holds after increasing $A$ for polynomials
of polynomial degree, also for rational functions
of such degrees regular there. Use the signs of
the real ray tests, clearing denominators by
their squared moduli, and the polynomial sign
condition bound in fixed real dimension.

Take a metrizable space with continuous data
$Y=(y,t)$ and $v_j in CC$ satisfying
$
       norm(Y)<=1, quad D_(4B)(Y)<=0,                        quad (2) \
       abs(v_j^2-G_j (Y))<=10^(-6) n^(-A), \
             card {j:abs(v_j)^2<n^(-A)}<=3 .                quad (3)
$
A test disk is any continuous map from the open
unit disk to this space with $Y$ holomorphic.
No derivative bounds are assumed. In particular
the $v_j$ themselves need only be continuous.

A packet specifies a unit complex direction at
each tested label. Require the $v_j$ to be within
$pi/5$ of those directions in angle, with no
condition at zero. One may designate up to three
labels in each packet with no condition at all.
This convention is used for both input and output.

#pagebreak()
= The sign test

*Theorem.* For every input packet there is a
continuous function $0<=h<=1$ on the actual
space, subharmonic on all test disks, with
$
 h>=exp(-C sqrt(n) ell^(5/2))
                    quad "on the input packet".             quad (4)
$
Its positive set is covered by at most
$
                   exp(C sqrt(n) ell^(7/2))                 quad (5)
$
output packets. The list can be common for all
actual spaces with the same model and tests.

In particular, on a compact bordered Riemann
surface carrying such data with $Y$ holomorphic
inside, harmonic measure from any matching
interior point gives at least (4) to the common
list at exit. This follows by the submean
inequality or harmonic extension from the boundary.
It need only hold on the part of a motion where
(2) and (3) are available.

If signs vary over fixed nonzero squares in
a fiber, simply summing the weight over signs
costs at most eight times (5). To pass from
an input specified by open half-planes to packets
one can use the sector words from page three,
provided the *actual* squares also have a polynomial
list for the refined sector tests on page five. Subdivide the allowed half-planes by
the corresponding sectors for the roots, recording
both choices at a cut if necessary by using the
exact rays of the half-plane tests downstairs
as additional cuts. We detail this point below.

The factors of $ell$ come from the sign test on a
single surface, the number of changes of priority
and the cost of recording sector words. In (4)
we use maxima in the iteration to avoid paying
for the size of those lists.

#pagebreak()
= Conventions on sectors

For clarity, the open half-plane observation
uses a polynomial list for the refined tests.
For one fixed half-plane per label add at each
label the squared ray of its bounding line,
with equality distinguished. Within one refined
sector downstairs there is at most one choice
of sector upstairs meeting the open half-plane.
Indeed the allowed open semicircle maps bijectively
to the circle with that ray removed. The inverse
on the remaining open arc halves its angular
width. A zero square admits no open half-plane
choice. Thus a polynomial number of refined words
gives a polynomial number of input packets. This
also works with one included endpoint of each
semicircle if the equality test is used.
For polynomials and rational functions as on page
three the extra cuts preserve the bound. Output
packets give open half-planes for all nonzero
roots by allowing boundedly many choices on
the exceptional labels.

We prove the theorem in four steps.

+ Select one scale and group the roots without
  marking any particular one.
+ Construct holomorphic representatives on
  overlapping disks of controlled number and
  radii. This step includes arbitrarily large
  roots outside the chart.
+ Give a subharmonic test on the resulting
  Riemann surface, allowing zeros of the smoothed
  squared values.
+ Pull back to the actual space and iterate over
  the priority. A change of scale at comparable
  priority needs no iteration.

#pagebreak()
= A finite choice of precisions

Write $m_s (Y)$ for the number of roots at
distance at most $e^(-s)$ from $y$ in its fiber.
Then for $g>=f>=0$
$
            D_f-D_g=integral_f^g m_s dif s .                quad (6)
$
Use the grid starting at $B/(100M)$ with ratio
$r=51/50$, ending at the first point above $2B$.
On the actual space use the continuous priority
$
                 Phi=max_(f " on grid") f D_f .
$
We have
$
             0.05 B^2/M<=Phi<=4B^2.                        quad (7)
$
Indeed the first grid point at or above $B/(4M)$
gives the lower bound by (1) and (6). At any
scale with $D_f>0$ there must still be at least
one root within $e^(-f)$ by (2) and (6). Then
$D_f<=2B-f$. The last grid point has nonpositive
budget. The first gives at most $0.02 B^2/M$.
Thus only interior scales can maximize.

Set
$
         tau=10^(-5), quad kappa=10^(-5) .
$
Take successive priority bands $[P,(1+tau)P)$
starting at the lower bound in (7), through its
upper bound inclusive. There are $O(1+log M)$
bands and as many grid scales up to a constant.
For a fixed band and interior scale $f$ put
$
        h_f=frac(f D_f,P), quad a=frac(P,f^2), quad
                      R_j=e^(-(1+j kappa)f) .
$
A *launch* is a point in the band maximizing
at that scale, with any tie allowed.

#pagebreak()
= Two comparisons at a launch or a return

We use the following pair of hypotheses on an
actual point, with no requirement that $f$ be
a maximizing scale there.
$
       Phi< (1+2tau) P, quad h_f>=1-11tau .                  quad (8)
$
Every launch qualifies. Then
$
    m_((1-10kappa)f)<1.04 a, quad
    m_((1+10kappa)f)>0.97 a .                               quad (9)
$
Indeed use (6) between $f/r$ and $f$ with
$D_(f/r)<(1+2tau)r P/f$. The first count
in (9) divided by $a$ is bounded by
$
          frac((1+2tau)r-(1-11tau),1-1/r-10kappa)<1.04 .
$
On $[f,r f]$ the first $10kappa f$ of length
costs at most $1.04 a$ per unit. Use
$D_(r f)<(1+2tau)P/(r f)$. This bounds the
second count divided by $a$ from below by
$
    frac(1-11tau-(1+2tau)/r-1.04 dot 10kappa,
          r-1-10kappa)>0.97 .
$
The two neighboring scales suffice even if
a very large mass sits just outside the larger
ball.

In what follows any fixed polynomial times
$e^(-kappa f)$ can be made smaller than any
required inverse polynomial by the choice of
$C_0$ in (1). We only use finitely many such
requirements, with exponents depending on $A,d$.
For example, in a fixed fiber
$
 abs(h_f (Y)-h_f (Y'))<=frac(f N,P) e^f norm(y-y')           quad (10)
$
by the truncated logarithm. The right side is
much smaller than $tau$ at distances $2R_2$.

#pagebreak()
= A surface for one band and scale

Use the fourth smallest $abs(G_j (Y))$, denoted
by $g_4 (Y)$, or $+infinity$ for fewer than four
tests. Put $delta=n^(-A)/4$. In the full coordinate
space take the open set of *witnesses*
$
 norm(Y)<2, quad g_4>2delta, quad
                   1-10tau<h_f<1.5, \
 card {i:norm(y-a_i (t))<R_6}>0.80 a, \
 card {i:norm(y-a_i (t))<=R_(-6)}<1.35 a .                 quad (11)
$
Here the strict radius in the lower count and
closed radius in the upper count give openness
by continuity of the multiset.

Identify witnesses in the same fiber at distance
at most $R_(-3)$. Even distance $5R_(-3)$
in that fiber implies distance below $2R_6$.
Indeed the two inner lists would otherwise be
disjoint and contribute more than $1.60 a$ to
one outer list. This proves transitivity.

As on pages seven and eight of the #mt the
quotient is a Riemann surface with local coordinate
$t$. For completeness, the saturation of an
open set is open by moving an equivalent witness
with $y$ fixed for small changes of $t$, using
the strict margin in distance. Small polydisks
therefore project to coordinate disks and the
surface is second countable. Two classes over
one $t$ have disjoint small neighborhoods since
a limiting pair of equivalent witnesses has
distance at most $2R_6$. This gives the Hausdorff
property. Each class uses at least one model
root in the inner list and different classes
cannot use the same one. The number of surface
points above any one $t$ is at most $N$.

#pagebreak()
= Compact parts of the surface

Define two compact sets of witnesses by replacing
the tests in (11) as follows.
$
 norm(Y)<=u, quad g_4>=v delta, quad
                       l<=h_f<=h, \
 card {i:norm(y-a_i (t))<=R_j}>=b a, \
 card {i:norm(y-a_i (t))<R_(-j)}<=c a .
$
Use the two rows
$
 mat(delim: #none,
   u,v,l,h,j,b,c;
   1.8,2.5,1-9tau,1.4,7,0.82,1.30;
   1.5,3,1-8tau,1.3,8,0.84,1.25
 ) .
$
The tests are closed, again using both types of
radii. Denote the images by $K_0,K_1$ respectively.
The second set is in the interior of the first
by strict slack and openness of the quotient map.
By (2), (3) and (9) every launch gives a point of
$K_1$. Take a smooth relatively compact domain
$Omega$, possibly disconnected, with
$
          K_1 subset Omega, quad
               overline(Omega) subset intt K_0 .            quad (12)
$
One can use a smooth cutoff and a regular value.
As on page nine of the #mt, analytic boundary can
be arranged by approximating the boundary loops
in $t$ by trigonometric polynomials in $C^1$
and lifting in their coordinate neighborhoods.
An empty $K_1$ needs no construction.

The next step gives coordinate disks of uniform
minimum size at every point of $K_0$, measured
in the logarithm of the radius. It will also
give representatives on a much smaller number
of overlapping disks than one would get by
taking this minimum size everywhere.

#pagebreak()
= Projective control of all roots

There exists $V=n^C>=1000B$ such that for
$abs(t_0)<=9/4$ and $abs(t-t_0)<=e^(-V)$ the
following hold.

+ The multisets admit a matching moving every
  root of norm at most three at either end by
  at most $e^(-100B)$ in affine distance.
+ For all $norm(y)<=2$ and $0<=f<=4B$ the
  change in $D_f$ is at most $e^(-50B)$.

Here and below the estimates hold uniformly in
the choice of center. To prove them use homogeneous
coordinates $u_i=(1,a_i)$ and Euclidean unit
representatives $w_i=u_i/norm(u_i)_2$ in this
paragraph and the next two pages. Use projective
distance given by the minimum Euclidean distance
over unit phase choices. Let $b$ be holomorphic
with $re b=beta$ on the disk and consider for a
complex unit row $lambda$
$
         F_lambda (t)=e^(b(t)) product_i (lambda u_i (t)).
$
This is holomorphic by the symmetric product
on the finite covers. By (1) at $y=0$,
$
 B/2<= H=beta+sum_i log norm(u_i)_2<=2B+C N .
$
Thus $abs(F_lambda)<=e^(2B+C N)$ uniformly and
Cauchy's inequality gives
$
  abs(F_lambda (t)-F_lambda (t_0))<=e^(-V/2)                 quad (13)
$
on the stated range, with $V$ sufficiently large.

We use the following elementary choice of a row.
For at most $N$ nonzero vectors in a fixed complex
Euclidean space there is a unit row taking modulus
at least $c/N$ times the norm on every vector.
For a uniform row the probability of violating one
test is at most $C(c/N)^2$ by the spherical cap
formula, or zero in dimension one.

#pagebreak()
= Matching with multiplicities

Put $epsilon=e^(-200B)$. Suppose a projective
point in the fiber at $t$ has distance at least
$epsilon$ from all the points at $t_0$. Project
the central unit vectors orthogonally to the
complement of this point. Their projected norms
are at least $epsilon/sqrt(2)$ by the distance
formula for unit vectors. Choose a row there as
on page ten and extend it by zero on the point.
Then $F_lambda (t)=0$ but
$
       abs(F_lambda (t_0))>=e^(B/2)(c epsilon/N)^N .
$
This contradicts (13) upon taking
$V>=C N(B+ell)$ sufficiently large.

Take the connected components of the union of
the open $2epsilon$ balls about the central
projective points. Every moving multiset stays
in the union on the disk of radius $e^(-V)$.
The counts in each component are constant by
continuity, including multiplicities. Each
component has diameter at most $4 N epsilon$.
This gives a projective matching. On bounded
affine subsets projective closeness gives affine
closeness with a fixed factor by dividing by the
first coordinate. This proves the first claim and
also bounds the diameter of the groups near
bounded roots throughout the disk.

To estimate the budget, choose a single unit row
by page ten for all the central $w_i$. Then
$abs(lambda w_i)>=c/(2N)$ throughout the small
disk by the matching. We have
$
       H=log abs(F_lambda)-sum_i log abs(lambda w_i) .
$
The first term changes by at most $e^(-V/3)$
by (13) and the central lower bound. The sum
changes by at most $C N^3 epsilon$ by the matching.
No affine control on distant roots was needed.

#pagebreak()
= The budget on a small disk

Write $w=(w_0,w')$ for a Euclidean unit vector
in homogeneous coordinates. Then
$
    D_f=H+sum_i log L_f (w_i), \
    L_f (w)=max(norm(y w_0-w'),e^(-f) abs(w_0)).
$
For $norm(y)<=2$, the function $L_f$ is Lipschitz
with constant $C$ in projective distance and is
at least $c e^(-f)$. Indeed small $abs(w_0)$
forces some other coordinate to be appreciable.
The sum of logarithms therefore changes by at
most $C N^2 e^f epsilon$. With page eleven this
proves the second claim of page ten.

Consequently every point in $K_0$ has a section
through it in the witness surface above the open
disk of radius $e^(-V)$ in $t$. Use a witness
from the first row on page nine, keep $y$ fixed
and vary $t$. The two root counts in (11) hold
by the distance slack and the matching. The
condition on $h_f$ persists by page ten, and
that on $g_4$ by the Cauchy bound for the $G_j$.
The section is unique since coincidence is open
and closed.

We next cover $abs(t)<=2$ by the concentric
thirds of at most $n^C$ disks $I$ of radii $r_I$
with
$
         e^(-2V)<=r_I<=1/100, quad
               4 I subset {abs(t)<9/4}.                    quad (14)
$
The double disks have bounded overlap and radii
within a factor two whenever they meet.
A disk will be either regular, with controlled
variation of differences of roots, or terminal,
with radius at most $e^(-V)/100$. The construction
follows pages eleven to fourteen of the #pd.

#pagebreak()
= Disks and differences

Mark the critical values of $t$ on the compact
normalizations. Their number is polynomial by
Riemann–Hurwitz and the genus bound from generic
plane projection. Mark also the finite projections
of points at infinity, using the hyperplane
degree. Off the marks our covers split on disks.

For each transverse coordinate mark values of $t$
where that coordinate takes one of the fixed grid
values of page twelve of the #pd with range four
and tolerance $1/10$. Only mark nonconstant maps.
Make the same tests with range one and tolerance
$1/2$ on the difference of each coordinate of
two roots in the same fiber divided by $R_j$,
for $j=3,4,5,6$. This still costs at most $n^C$
marks. Indeed the pairs over $t$ away from the
initial marks lie on the fiber product curves.
Their degrees are polynomial by Bézout on the
product with the linear equality of $t$, in
fixed dimension. Intersect with the linear test
on each component where it is nonconstant.
Alternatively use pole degrees of the two
coordinates pulled back to the normalization of
the fiber product. Fixed multiplicities cost
no additional marks.

If $4 I$ misses all marks, any root branch over
$4 I$ of norm at most three somewhere in $2 I$
has oscillation at most $1/10$ there. A pair of
distance at most $R_j$ somewhere in $2 I$ stays
at distance at most $2R_j$ there. These are the
grid conclusions cited above. They follow by
omission of two nearby grid values after rescaling,
using Montel and integration along segments.

Use the stopped square subdivision of page
fourteen there with initial side $10^(-4)$
and stopping side the first dyadic subdivision
below $e^(-V)/1000$. Subdivide within 200 side
lengths of a mark and use radius four times
the side. Only polynomially many squares split
per level. This gives (14) and the overlap bounds,
with the near-mark final squares terminal.

#pagebreak()
= Representatives of the groups

For each disk $I$ join roots at its center by
edges at distance at most $R_5$. Call a connected
component a block. For any witness above $t in I$
take one of the roots from its inner list (11).
On a regular disk follow the branch to the center.
On a terminal disk use the groups on page eleven
at the disk center. This assigns a block.

It is independent of all choices. The inner roots
from two equivalent witnesses have distance below
$4R_6$. Hence on a regular disk they have distance
at most $R_5$ at the center. Indeed the scaled
coordinate differences at scale $R_5$ start below
$1/10$ in modulus and have oscillation at most
$1/2$.
On a terminal disk all matching displacements for
these roots are at most $e^(-100B)$. The assignment
is locally constant on the surface over $I$.
Indeed one can move a witness keeping $y$ fixed
for a short time and use a nearby member of
the moving inner list by its strict inequality.
The terminal groups stay disjoint throughout.

Choose one root at the center per used block.
On a regular disk use its branch $z_I (t)$ and
on a terminal disk use its constant value, both
defined over $2 I$. At every assigned point,
for *any* witness in the class,
$
                         norm(z_I (t)-y)<=R_4 .              quad (15)
$
On a regular disk each edge still has length at
most $2R_5$ so the cost along a chain is at most
$2N R_5$. The terminal case follows by the
matching. In particular a used representative is
bounded by $9/4$ throughout $2 I$, by the regular
oscillation bound or constancy.

#pagebreak()
= A subharmonic budget on the surface

Over each disk on $intt K_0$ put
$
           h_I (q)=h_f (z_I (t),t), quad t=t(q).
$
Here and below the assigned block is understood.
These functions are continuous subharmonic and
by (10) and (15) differ from the value at each
witness by at most $e^(-3 kappa f)$.

Use smooth bumps $zeta_I$ between zero and one
equal to one on $I/3$ and supported in $2I/3$,
rescaled from one fixed bump. Write
$
 Lambda_I=log(abs(t-t_I)^2+r_I^2), quad
                      mu=e^(-2 kappa f)
$
with $t_I$ the center. The corrected maximum
$
 U=max_(I:t in I) (h_I+mu zeta_I)+C mu sum_I Lambda_I       quad (16)
$
is continuous subharmonic. Indeed terms with
vanishing bump cannot win, by the approximation
and the cover by thirds. On $I$ the Laplacian of
$Lambda_I$ is at least $1/r_I^2$, enough to cover
the bump error with fixed $C$. The other logarithms
are subharmonic. This proves the assertion locally
by the finite maximum rule.

There are polynomially many disks and every
$abs(Lambda_I)$ is polynomially bounded by (14).
Thus $abs(U-h_f)<tau/10$ at every witness.
In particular $U<=1.5$ on $overline(Omega)$
by the first row on page nine. Take continuous
boundary data $0<=F<=1$ equal to one where
$U>=1-3tau$ and zero where $U<=1-5tau$.
At a launch $U>=1-tau/10$. By subharmonicity,
$
                  integral F dif omega_q >= tau              quad (17)
$
for harmonic measure on $Omega$ from the launch,
since otherwise the boundary average of $U$
would be at most $1-3tau+tau(0.5+3tau)$.

#pagebreak()
= One list of approximate squares

Normalize the bumps to a partition of unity
$psi_I=frac(zeta_I,sum_H zeta_H)$ in the base and put
$
            z_* = sum_I psi_I z_I, quad
             hat(G)_j=G_j (z_*,t) .
$
Use the assigned blocks in these formulas on
$intt K_0$. By (15) and the Cauchy bounds, for
every witness of a surface point,
$
     abs(hat(G)_j-G_j (Y))<=n^C R_4 .                        quad (18)
$
These smooth functions still have the polynomial
sector list of page three. Moreover at most three
have modulus below $delta$, by (11).

We give the estimates needed for the #gl.
In the coordinate $t$ take
$
     R=sum_I xi_I / r_I^2
$
where $xi_I$ is a smooth cutoff between zero
and one supported in $I$ and one on $2I/3$.
The first two derivatives of $psi_I$ are bounded
by $C/r_I$ and $C/r_I^2$ by bounded overlap and
comparability of radii. On the support of any
two bumps, with $r$ the smaller radius,
$
     norm(z_I-z_H)<=2 R_4, quad
          norm(z'_I-z'_H)<=C R_3/r .                         quad (19)
$
Indeed over the disk of radius $r/4$ about $t$
the two regular branches stay within $2R_3$ by
page thirteen applied in the smaller disk.
One can continue both over its fourfold
enlargement since the latter misses the marks.
If one disk is terminal the regular branch
stays in a group of diameter below $e^(-100B)$
there by pages ten and eleven, applied at the
overlap point. Two terminal representatives have
zero derivatives. This proves (19) by Cauchy's
formula, without requiring any witness at other
points of the small disk.

#pagebreak()
= Green and area bounds

For $G=hat(G)_j$, with real gradient and Laplacian
in $t$, we have
$
    abs(db G)^2+abs(Delta G)<=eta=e^(-f/2)R, \
                   norm(nabla G)^2<=n^C R .                 quad (20)
$
For $z_*$ subtract any contributing representative
in terms with derivatives on the partition. Use
(19) for the mixed terms and then the bounds for
the first two derivatives of $G_j$. In the
Laplacian chain rule the second derivatives of
the holomorphic map are multiplied by products
containing a derivative in $overline(t)$. The
ordinary first derivative estimate uses the
boundedness on the double disk and Cauchy's
formula.

On $Omega$ the area integral of $R$ is polynomial,
by scaling on each disk, the disk count and the
fiber bound $N$. For the positive Green function
$g$ of any interior point in its component,
normalized with singularity $-log abs(t-t_0)$,
$
                          integral g R<=n^C .                quad (21)
$
Apply Green's formula to each $Lambda_I$ of page
fifteen, using (14) and the Laplacian lower
bound there. This estimate uses no inverse of
the distance to the boundary.

In particular
$
     integral_(abs(G)>=delta/5) g
                  frac(norm(nabla G)^2,abs(G)^2)<=C ell^2 . quad (22)
$
This is the estimate on page eleven of the #ps
with cutoff $delta$. For clarity we give its
application even where $G$ can have zeros.

#pagebreak()
= A penalty independent of small signs

Write $L=log(1/delta)$ and $x=log abs(G)$ where
$G!=0$. By (20)
$
 abs(Delta x)<=C (frac(eta,abs(G))+
                    frac(norm(nabla G) sqrt(eta),abs(G)^2)), \
 frac(norm(nabla G),abs(G))<=C (norm(nabla x)+frac(sqrt(eta),abs(G))) .
$
Take $chi_0$ the convolution of $(x+L+3)_+^2$
with a smooth probability density supported
in $[-1/4,1/4]$. Extend $chi_0 (x)$ by zero
near zeros of $G$. Its second scalar derivative
is two where $abs(G)>=delta/5$ and
$abs(chi'_0)^2<=C ell^2 chi''_0$ on the range,
by Cauchy–Schwarz. Where derivatives contribute
$abs(G)>=e^(-4)delta$. Thus
$
 Delta chi_0 (x)>=frac(1,2)chi''_0 (x) norm(nabla x)^2-n^C eta .
$
Green's formula, (21) and $0<=chi_0<=C ell^2$
give (22).

At a surface point allow all choices of
$w_j^2=hat(G)_j$. Use the cutoffs $phi,chi$ of
page six of the #gl and set
$
       Z_j=phi(w_j/sqrt(delta)), quad
               K_c=sum_j abs(Z_j-c_j)^2
$
for $abs(c_j)<=1$. Thus $Z_j$ is zero below
$abs(hat(G)_j)<=delta/4$, and gives direction
above $abs(hat(G)_j)>=delta$. For local continuous
choices of the roots away from zero we have
$abs(Delta K_c)<=F_0$ with
$
 F_0=C sum_j frac(chi(abs(hat(G)_j)/delta)
                   norm(nabla hat(G)_j)^2,(abs(hat(G)_j)+delta)^2)
                                      + C n eta/delta .
$
The bound holds across zeros since the
corresponding summands are locally constant.

#pagebreak()
= Green levels with local choices of roots

Indeed the first two derivatives of a summand
as a function of the square are bounded by
$C/abs(G)$ and $C/abs(G)^2$ above the cutoff.
Use (20) and the chain rule. By (20) through
(22) we have
$
        integral_Omega F_0 <=n^C, quad
                    integral g F_0<=C n ell^2 .              quad (23)
$
We use the compact space over $overline(Omega)$
of all the choices $w$. Near each point the
labels with nonzero squares admit independent
smooth choices, and all labels with zero squares
at the point are below the cutoff nearby. Thus
an expression invariant under changes of signs
for $abs(hat(G)_j)<=delta/4$ can be evaluated
locally by choosing only the former roots.
Subharmonicity here means ordinary subharmonicity
in such local evaluations. This convention
requires no structure on the zero sets.

The argument of pages eight to fourteen of the
#gl now gives a continuous function $0<=H<=1$
on this space with the indicated invariance,
locally subharmonic inside and at most $F$ on
the boundary. It has the following estimates.
$
  H>=exp(-C sqrt(n) ell^(3/2))                               quad (24)
$
at launches with $w$ in the input directions up
to $pi/4$, allowing three input exceptions and
ignoring labels of $abs(hat(G)_j)<delta$.
Its positive set lies in
$
                   exp(C sqrt(n) ell^(5/2))                 quad (25)
$
packets at tolerance $pi/8$ away from the latter
small labels. We verify the changes in detail.

#pagebreak()
= Starting the descent

For an interior pole $q_0$ with (17), compare
$g$ with $log(5/abs(t-t_0))$ by the maximum
principle, with $t_0=t(q_0)$. The poles there
cancel and any extra poles of the comparison
are positive. Choose the first regular height
$S$ in $[2V,2V+1]$ avoiding critical levels also
in the finite construction below.

The closed upper region $g>=S$ is connected,
since each open upper component must contain
the pole, and the boundary level is regular.
It lies in the coordinate section of page twelve
through the pole. Indeed $abs(t-t_0)<e^(-V)$,
and coincidence with this section is open and
closed. The section uses fixed $y$, so (18)
and the Cauchy bounds give throughout this region
$
           abs(hat(G)_j-hat(G)_j (q_0))<=delta/100 .
$
For each label initially of modulus at least
$delta$ the corresponding root can be kept
in the disk of directions about its starting
direction of angular radius $1/50$. Require
these choices on the upper region and take
*all* choices on the other labels. This gives
a relatively open and closed part above that
region, unchanged by all small sign flips.
Its directions have tolerance $pi/3$ with at
most six exceptions.

Above any level a record consists of the 64
equal sectors of the roots, starting at zero.
At a zero take sector zero. Modulo 32 this is
the sector word of the squares. Thus only
polynomially many upper records are possible.
The same bound works with all allowed starts.
The record estimate for one jump on page nine
of the #gl applies unchanged, allowing six
errors for labels small at either end, including
zeros, and four times the sum of squared changes
of the $Z_j$ for the other errors.

#pagebreak()
= Cost and pasting for the descent

Use $b=ceil(sqrt(n ell))$ and successive regular
heights $s_i=S(1-1/b)^i$ down to the first
$s_m<=n^(-C)$ with $C$ large enough for (23).
Jump last to the boundary. This takes $O(b ell)$
jumps by the polynomial bound on $V$. In the
centered bands of half-width $s_i/b$, with full
half-width $s_m$ at the last step, solve
$-Delta P_i=F_0$ with zero boundary. Formula (6)
of the #gl and bounded overlap before the last
jump give
$
         sum_i nu_(s_i)(P_i)<=C(1+n ell^2/b)
$
for the Green flux probabilities there. The
tent functions in that identity are bounded
by $2g/b$ before the last jump and by $s_m$
at the last. This uses both estimates in (23).

Use budget $M'=C(1+n ell^2/b)/tau$. The base
recursion (12) there starting at $F$ gives
$nu_S (a_0)>=tau/2$ by (17). On each band take
the maximum in (14) there with $M'$ for its
budget, over all histories of root choices,
starting at level $S$ in the part on page twenty.
The histories form a compact set. At an evaluation
point, only the squared change term $K_c$ depends
on the current signs. Each function is continuous,
invariant below cutoff, and subharmonic in the
local evaluations, since $K_c+P_i$ is superharmonic.
The maximum is continuous by joint continuity
and locally subharmonic by the submean inequality.
At the next interface append the current point
with *any* of its current small choices. Its
cost is the previous cost plus $K_c$. This proves
the same pasting inequality as on page eleven
there. All boundary values at height zero are
at most $F$.

#pagebreak()
= One choice for all launches

On the chosen part above $g>=S$ paste in the
base harmonic extension of $2^(-m-1) a_0$ from
level $S$ by taking a maximum. Each interface
point is itself an allowed first point in the
histories, so the first band dominates these
values there. This pasting is local in the
choices of roots, including at zeros, by the
invariance on page twenty. The value at the
chosen starting lift is at least $2^(-m-1) tau/2$.

Whenever a band gives a positive value the cost
of the history including the last change is at
most $M'$. This follows immediately from (14)
of the #gl since the harmonic term is at most
the lower exit probability there. Hence one
can record the initial word, the successive
sector words downstairs and at most
$6(m+1)+4 M'$ sign errors. This gives at most
$
             exp(C (1+b ell+M') ell)
$
possible final records, even specifying errors
by step and label since the number of steps is
polynomial. Intermediate points and upper records
are included. This proves (25) using sector
midpoints. No angle is imposed at zero.

For a common choice, work over the compact set
$K_1$ with harmonic extension of $F$ at least
$tau$, taking all choices satisfying the input
directions within $pi/4$ except at the designated
exceptions and at $abs(hat(G)_j)<=delta$.
This is a compact set of starts. The same argument
works at equality in the last test by allowing
all such choices on page twenty, since at most
three labels have modulus this small by (11)
and (18). Each function retains half its lower
bound near its own start. Take a finite subcover
and a maximum. The record list is common, and
the value estimate yields (24).

#pagebreak()
= Attaching an actual point

For this band and scale work on the open part
of the actual space with $Phi<(1+2tau)P$. Attach
an actual point $X=(x,t)$ to $q in overline(Omega)$
over the same $t$ if some witness of $q$ has
$
                         norm(x-y)<=R_2 .
$
Even with twice this radius the attachment has
a strict margin. By (10) and (11) the actual
point satisfies (8), so (9) applies. The inner
list of the witness must meet the list of
model roots within $R_(10)$ of $x$.
Indeed both are in the outer ball of (11)
and the sum of their counts exceeds $1.35 a$.
Thus $norm(x-y)<2R_6$. This holds also for
every other witness of the class by applying
the test again. An attachment is unique since
two possible witnesses would be equivalent.

The relation is closed in the stated open part
times $overline(Omega)$. Take a convergent
subsequence of first-row witnesses from page
nine and use the strict margin. An interior
attachment persists locally, by keeping a witness
coordinate $y$ fixed for small changes of $t$.
On test disks the map to the attachment is
holomorphic there since $t$ is the chart.

At an attachment to the boundary necessarily
$F=0$. Otherwise (16) gives $h_f (X)>1-6tau$
by (10) and the comparison with $U$. Also
$h_f (X)<1+2tau$. By (2), (3), (9) the actual
point itself then qualifies in the second row
of page nine. It is equivalent to the witness
and gives a point of $K_1 subset Omega$, which
is impossible.

#pagebreak()
= Pullback of the signs

At any attachment we have
$
          abs(v_j^2-hat(G)_j (q))<=delta/1000
$
by (3), (18) and Cauchy's inequality. Whenever
$abs(hat(G)_j)>=delta/4$ choose the root $w_j$
with direction nearest that of $v_j$. The
difference in angles is less than $1/100$.
This identification extends continuously to a
neighborhood of the indicated range, for instance
down to $delta/5$ by taking the square root near
one of the ratio of the squares. Below $delta/4$
any sign gives the same value of $H$.

Pull back $H$ using these choices on interior
attachments. Elsewhere in $Phi<(1+2tau)P$
use zero. This gives a continuous function,
subharmonic along the test disks. Indeed on
an interior attachment all relevant choices
are locally continuous and the attachment is
holomorphic along the disks. At every other
point continuity follows from the closed relation,
compactness and the zero boundary values on
attached points. Nonnegativity gives the local
submean inequality at zero.

The result is at least (24) on every launch in
the input packet by the angular slack. Its
positive set is covered by (25) output packets
with tolerance now $pi/5$ on the actual values,
specifying the at most three small labels as
exceptions. Their identities can be recorded
at polynomial cost. The same holds after taking
the maximum over the interior grid scales,
absorbing that number into (25). Denote this
last function by $U_P$ and the common lower
bound (24) by $lambda<=1$. Thus $U_P>=lambda$
throughout the input packet in this band.

#pagebreak()
= Iterating from higher priority

Process bands from the largest $P$ downwards,
for arbitrary input packets. After $k$ bands
suppose global functions between zero and one
have been obtained, with lower bound $lambda^k$
on their input packets in those bands and with
at most $L_k$ output packets per function.
Start with zero functions and $L_0=0$.

For a new band and input packet let $W$ be the
maximum of the preceding global functions for
that input and all the output packets of $U_P$.
Take the function
$
 cases(
   max(W,lambda^k U_P) & "where" Phi<(1+2tau)P,
   W & "elsewhere".)
$
On $(1+tau)P<=Phi<(1+2tau)P$ the old functions
give $W>=lambda^k$ whenever $U_P>0$. Thus the
pasting is continuous and subharmonic on the
disks. The lower bound on the processed bands
is at least $lambda^(k+1)$. If $L$ bounds (25)
with the polynomial factors on page twenty-four,
$
                         L_(k+1)<=L+(1+L)L_k .
$
Only a finite tree of input packets is required
for any final function. All its choices can use
the full space of tuples satisfying (2) and (3)
and then restrict to the given space.

There are $O(1+log M)$ bands by (7). The value
and list bounds give (4) and (5) respectively.
Together they prove the theorem. The argument
allows every label to pass through the small
region at some time. The bound on the number
there is needed simultaneously at one point.

#pagebreak()
= A scalar example of the hypothesis

For a polynomial $P(y,t)$ in scalar $y$ with
nonvanishing leading coefficient $c(t)$ in a
neighborhood of $abs(t)<=3$, use all its roots
over that disk and $beta=B+log abs(c(t))$.
Then Jensen's formula gives
$
     D_f (Y)=B+integral_0^(2pi)
       log abs(P(y+e^(-f) e^(upright("i") theta),t)) frac(dif theta,2pi).
$
The same formula holds with a zero on the circle
by integrability or direct factorization.

For instance take total degree at most $n^A$,
positive $y$ degree at most $B/100$, and bounds
$
  abs(P)<=e^(B/4) quad "on" abs(y)<=6, abs(t)<=3, \
          max_(abs(y)<=6) abs(P(y,t))>=e^(-B/4)
                          quad "for each" abs(t)<=3 .
$
For $norm(Y)<=3$ the upper bound in (1) follows
immediately. For the lower one use the point
of large value in the fiber. Each distance there
is at most ten times the corresponding maximum
of one and the distance at $y$. This gives
$D_0>=B-B/4-(B/100)log 10>=B/2$.
On actual points it suffices that
$abs(P(y,t))<=e^(-2B)$ by Cauchy's estimate on
the circle of radius $e^(-4B)$. Thus one needs
only the local bound $M$ in (1) in the comparison
of $B$ with $M ell$.

The input can also be checked directly for vector
roots. We next give an example without reducing
the distance to one coordinate.

#pagebreak()
= A finite system in a bounded chart

Suppose all model roots have norm at most three
on $abs(t)<=3$ and take $M=N$, $beta=B$. Then
(1) holds for $B>=C_0 N ell$. In a fiber of an
actual point suppose a holomorphic system in the
transverse variables gives a finite proper map
to the open unit polydisk of dimension $d$, of
degree $N$, with the model multiset over zero.
Use an open domain in $norm(y)<3$ containing
the actual point, and suppose its image $xi$
has norm at most $e^(-2B)$.

Then (2) holds at that point if $norm(Y)<=1$.
Indeed take a Euclidean unit row $lambda$ as on
page ten for all nonzero vectors $a_i-y$. If
any distance is below $e^(-4B)$, (2) follows
directly by bounding every other factor by four.
Otherwise consider on the target the function
$
            product_(z " in fiber")
                      frac(lambda (z-y),6 sqrt(d)) .
$
This is holomorphic by the symmetric product
off the branch locus and bounded extension,
with the prescribed multiplicities by continuity.
It is bounded by one and vanishes at $xi$.
Its value at zero therefore has modulus at most
$e^(-2B)$ by Schwarz on a radial disk. Hence
$
              sum_i log norm(a_i-y)<=-2B+N log(C N)<=-B .
$
This gives (2). No single inverse branch or
lower bound on the Jacobian was used.

For applications the main additional tasks are
to build such models for the duration of a motion
and to pay for leaving the charts. The sign test
alone gives no control after (2) fails.
