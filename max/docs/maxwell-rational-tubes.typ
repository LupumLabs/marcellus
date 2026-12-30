#set document(title: "Very small Coulomb fields on rational tubes")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.71in), numbering: "1")
#set text(size: 13.35pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let cl = link("maxwell-contact-classification.typ")[the contact classification]
#let mc = link("maxwell-mirror-circles.typ")[the circle normal form]
#let lp = link("maxwell-linear-precision.typ")[linear precision]
#let ms = link("maxwell-multiscale.typ")[the multiscale argument]
#let pl = link("maxwell-planar.typ")[planar finiteness]
#let PP = math.bb("P")
#let grad = math.nabla
#let deg = math.op("deg")
#let osc = math.op("osc")
#let rank = math.op("rank")
#let ii = math.upright("i")
#let re = math.op("Re")
#let im = math.op("Im")
#let ord = math.op("ord")
#let dist = math.op("dist")
#let poly = math.op("poly")

= Very small fields on rational tubes

Take $n>=1$ distinct real sites $p_i$ in three dimensions,
nonzero signed strengths $q_i$, and
$
 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3),
 quad X_i=(1,p_i,p_i dot p_i).
$
Fix $L>=1$ and assume
$
 norm(p_i),abs(q_i),abs(q_i)^(-1)<=e^L .
$
Require separation, noncollinearity and a circle exclusion,
each at margin $e^(-L)$.

+ All pair distances and all triangle double areas are
  at least the margin.
+ In any five lifted columns $X_i$ some four-row,
  four-column minor has absolute value at least the margin.

The incidence requirements are vacuous on lists too short
to check them. The second bullet excludes five sites on
a circle. Consider isolated real zeros $x$ of $F$ with
$
 norm(x)<=e^L, quad min_i norm(x-p_i)>=e^(-L),
 quad sigma_2 (D F(x))>=e^(-L),                        quad (1)
$
where the singular values are in decreasing order.

For an integer $d>=1$ put
$
  B=(1+L)(n+d+2)^(1+frac(log(d+1),log(n+2))).
$
A rational arc of degree at most $d$ is the image of
a compact real interval by three real rational functions
of degrees at most $d$, with no poles on the interval.
It need not be regular or injective.

*Tube theorem.* There is an absolute $C$ such that at most
$B^C$ of the above zeros admit a rational arc $A$ of degree
at most $d$ satisfying
$
 dist(x,A)<=tau, quad "diam" A>=e^(-L),
 quad sup_A norm(F)<=tau, quad tau=exp(-B^C).           quad (2)
$
The arc must avoid the sites. It can be chosen *separately
for every zero*. There is no bound on the number of arcs
available or on any of their coefficients.

#pagebreak()
= Scope of the estimate

The logarithmic precision and count are polynomial in
$n,L$ whenever $d<=n^a$ for a fixed $a$. Both are
$exp(o(n))$ for
$
 log(1+L)=o(n), quad log(d+1)=o(sqrt(n log n)).
$
In particular the theorem imposes no arithmetic height
condition and no lower bound on the smallest singular
value at a counted point. There can be many scales of
approach to an exact critical circle, and no precision
parameter for those scales occurs in the bound.

The rational functions can have arbitrarily close complex
zeros and poles, even at hierarchically separated scales.
A degree loss in $B$ pays for seeing through such
degeneracies. The diameter and field hypotheses concern
only the real image.

The argument has four parts.

+ Recover a useful subarc even from a parametrization
  with arbitrarily large real speed variations.
+ Continue the small field to complex values, and find
  one loop isolating four signs by comparing projective
  derivative orders at two different resolutions.
+ Recover a nearby exact circle configuration. A uniform
  version of #mc controls even motions preserving a mirror
  to much higher precision than they preserve a circle.
+ Apply #lp to identify the remaining approximation
  problem on one-variable implicit graphs.

The conclusion for isolated points includes rank-two
singular zeros. Critical arcs are allowed in the array.
We do not count points on them. Zero strengths can be
deleted, with (1) and all data hypotheses imposed after
deletion. Isolation off the deleted punctures is unchanged.
If all strengths vanish there are no isolated zeros.

This is a paper argument. It uses #cl for geometric
motivation but does not pass from an almost critical
arc of unbounded complexity to an exact algebraic
equilibrium curve by compactness.

#pagebreak()
= Uniform estimates by contradiction

Suppose (2) fails for exponents tending to infinity.
Use those examples, with more than $B^j$ counted points
at precision $exp(-B^j)$ for the $j$th example. We can take
$n$ tending to infinity. For bounded $n$ the number of
isolated zeros is bounded by real semialgebraic cell
decomposition in fixed dimension, applied with the sites
and strengths as parameters.

Use any nonprincipal ultrafilter on this sequence to make
simultaneous choices of alternatives. Assertions henceforth
hold on sets belonging to the ultrafilter. Say that a
quantity is

+ *moderate* if bounded in norm by $exp(B^C)$ for some
  fixed $C$,
+ *visible* in size if at least $exp(-B^C)$ for some
  fixed $C$,
+ *negligible* if smaller than $exp(-B^C)$ for every
  fixed $C$.

Bounds on variable finite families are uniform. One can
choose worst indices at every step. There is no countable
intersection of large sets in this convention. A product
of a polynomial in $B$ many moderately bounded numbers is
moderate. The same power allowance applies to losses by
differentiation through polynomial order on disks of
visible radius with moderate supremum, by Cauchy's estimate.

We use the ordered field $K$ of moderate real sequences
modulo negligible ones. A nonzero class has a moderate
inverse. The field is real closed, since positive elements
have square roots and every odd polynomial, made monic,
has a real root of moderate size by the elementary root
bound. Thus fixed finite semialgebraic facts hold over $K$
by real closed field transfer. Complex calculations can use
$K[ii]$. All sums with *variable* numbers of labels are
estimated before passage to this field.

#pagebreak()
= Two uses of fixed dimension

If a fixed tuple satisfies polynomial equations in $K$
and finitely many strict inequalities, it can be moved
negligibly to an exact solution of that fixed system
over the reals. For strict
conditions add inverse variables of moderate size, using
$a u^2=1$ for $a>0$. We use the following fact.

On a compact semialgebraic set a continuous semialgebraic
nonnegative function is bounded below, when the zero set is nonempty, by a positive
power of the distance to its zero set, up to a positive
constant. This follows by taking minima outside distance
$r$ and using the one-variable semialgebraic growth theorem
at zero. Compactify unbounded variables by homogeneous
coordinates, normalizing with $sqrt(1+norm(x)^2)$. The
homogenizing coordinate is visible. Apply the compact
fact to the squared residual of the homogenized equations
on the hemisphere, then undo normalization. This proves
the lifting assertion without requiring equality of signs
at infinitesimal inputs. We use this argument only on
fixed-size systems.

The same compact estimate will be used quantitatively.
Data with sizes and inverse margins bounded by $exp(H)$
in a fixed semialgebraic test incur factors at most
$exp(O(H+1))$ whenever a continuous quantity has no zero
on the indicated compact sets. One can minimize in the
single parameter $exp(-H)$. We keep $H$ distinct from
the much deeper contact scales below.

#pagebreak()
= Find a well-parametrized portion

Take one of the counted zeros. Throughout a ball about
that root of visible radius, all distances and their
inverses are moderate, and two of the field equations
solve for two of the spatial variables as functions of
the third. Indeed (1) gives a visible two-row, two-column
minor. The holomorphic field and its first few derivatives
are moderate on a complex ball of visible radius by the
distance formula. The inverse function theorem therefore
applies on smaller visible boxes, uniformly even for
negligible perturbations of the sites and charges. For
instance, freeze the inverse of the two by two matrix at
the root and contract on a closed transverse disk with
derivative norm at most $1/2$. The longitudinal radius can
be taken visibly smaller to ensure the required displacement
at the center. Graphs for negligibly different arrays
differ negligibly there.

Restrict the given parametrization to a compact interval
in the interior of this box, with visible image diameter.
Start at the point within $tau$ of the root and stop at a
small visible distance from it, using the diameter in (2).
The subarc need not contain the counted zero.

Choose a coordinate $f$ of visible oscillation. Write
the three coordinates over a common real denominator $H$
of degree at most $3d$, with numerators of the same degree
bound. Split the interval at the real projections of all
complex zeros and poles of $f'$ and all zeros of $H$, then
bisect each resulting interval. In a half interval let $u$
be distance from its original split endpoint $c$. Every
listed complex point $b$ satisfies
$
 abs(t-b) >= u, quad
 abs(t-b) asymp max(u,abs(c-b))
$
with absolute constants, by the split and triangle
inequality.

#pagebreak()
= The missing logarithm

Further split the $u$-ranges at the positive numbers
$abs(c-b)$. On each band $a<u<b'$ we have
$
     abs(f') = M u^k exp(O(d))
$
in the sense of two-sided bounds, by factoring numerator
and denominator. If $k!=-1$ the integral of $abs(f')$ on
the band is at most
$exp(O(d)) sup u abs(f')$, integrating the single power.
At $a=0$ the derivative has no pole at the endpoint and
$k>=0$.

When $k=-1$ the same bound holds. Indeed the ratio $b'/a$
cannot exceed $(C(d+1))^2$ with a sufficiently large absolute
$C$. Otherwise on the complex circle of radius $sqrt(a b')$
about $c$, each linear factor can be replaced by its central
constant or its leading monomial in $t-c$, with relative
error at most $1/(C(d+1))$. This approximates $f'$ by a
nonzero multiple of $1/(t-c)$ with relative error less
than $1/2$, contradicting zero integral for a derivative.
We can therefore absorb the logarithm from integrating
this power.

Only polynomially many bands occur. At some interior point
$u abs(f')$ is visible. On the interval of radius $u/4$
about this point every listed factor varies within constant
ratios, and $f'$ keeps its real sign. The image has visible
diameter there. Rescale this interval to $[-1,1]$ and
normalize the maximum of $abs(H)$ to one. Its minimum is
visible by the same comparison.

All numerator and denominator coefficients in this
coordinate are moderate by polynomial interpolation,
using the moderate spatial bound. These conclusions do
not require a bound for the size of any coefficient in
the original parameter.

#pagebreak()
= The continued equations

Write the real rational arc in homogeneous form
$
 X=(h,y,w)=(H^2,H P,P dot P), quad x=P/H, \
 Q={ [h:y:w] in PP^4 : h w=y dot y },
 quad g_i=w-2p_i dot y+h norm(p_i)^2.
$
Homogenize the five coordinates to their common maximum
degree $D<=6d$. Common factors are allowed. All $g_i$ are
visibly positive on $[-1,1]$ by the distance lower bound,
as is $h$. Use the exterior product in four coordinates
$
     (h,y) ∧ sum_i frac(q_i (1,p_i),g_i^(3/2)).             quad (3)
$
It is negligible on the interval, since its components are
moderate linear combinations of the components of the
field. Initially all square roots are positive. Changes
of projective frame only give a common scalar, using a
single square root for the change.

Here is the continuation rule we need, also used later on
a conic. Consider a sum of polynomially many terms in one
complex variable, each a rational function times a product
of square roots of polynomials. Throughout this rule
polynomial means polynomial in $B$, including for the
degrees and the number of factors. Start with a negligible
sum on a visible real interval and a moderate holomorphic
bound on a complex disk about a subinterval of visible
radius. Then the continued sum stays negligible along
paths of moderate length in moderate coordinates with
visible clearance from a polynomial list of points.
The list contains all singularities of the summands, and
some auxiliary points. For (3) the starting disk follows
from the coefficient and distance bounds. We give details
of the rule since no lower singular value for a list of
radical terms is available.

#pagebreak()
= Wronskians with very small pivots

First the sum is negligible on a smaller concentric
complex disk, choosing the original disk so its real
diameter lies in the interval. For instance truncate at
degree $j$ on the disk of $1/32$ the radius. The error
is bounded by $C 32^(-j)$ times the moderate bound.
Real interpolation at $j+1$ equispaced nodes on the small
diameter costs at most $(2e)^j$ on the small disk by the
Lagrange formula. Take $j$ a sufficiently large polynomial
in $B$ for any requested logarithmic precision.

Use the flag on pages seven and eight of #ms. Select an
ordered basis from the terms over the complex constants,
of length $m$, and form the initial Wronskians
$W_1,...,W_m$, with $W_0=1$. They do not vanish identically,
as one sees by arranging distinct Taylor orders by column
operations at a regular point. Factoring the radical
products out of the columns leaves rational determinants
of polynomial degree. Indeed successive logarithmic
derivatives of the radical factors use powers of the
original polynomials in the denominator. Clearing by
column uses polynomial degree through order $m$.

Use the pivots
$
 v_1=W_1, quad
 v_j=frac(W_j W_(j-2),W_(j-1)^2) quad (j>=2).
$
Starting with the sum $b_0$, put
$b_j=(b_(j-1)/v_j)'$. Then $b_m=0$. Division by the first
basis function followed by differentiation changes an
initial Wronskian of size $j$ to one of size $j-1$ given
by $W_j/W_1^j$, by the triangular product rule. Iteration
gives the stated pivots. The zero-span case is immediate.

#pagebreak()
= Propagation and loops

Add the zeros and poles of the pivots to the excluded list.
Choose a starting point and disk of visible radius in the
smaller disk with visible clearance from this list.
Divide every pivot by its initial value, which only
rescales the successive $b_j$. The normalized pivots
and their inverses are moderate along the paths and in
the starting disk. Indeed their squares are rational
of polynomial degree and the ratios of distances to
every zero or pole are moderate in both directions,
even for remote zeros.

Cauchy estimates on $m$ nested starting disks give
negligible initial values for every $b_j$. Integrate
backwards from $b_m=0$ along the path. Each step costs
a moderate factor and there are polynomially many. This
proves the rule. Negligibility is retained even for
arbitrary coefficients or exact dependencies among
the original terms.

One can thus join the initial point to test circles of
visible radii, moving the radii by any prescribed visible
fraction when necessary to avoid the auxiliary list.
Use straight paths detouring around disjoint unions of
small disks, or choose two segments through a generic
intermediate point, excluding small angular intervals
at the ends. The excluded list has polynomial size and
the ends have visible clearance. The paths can be kept
of moderate length. Return by the reverse path after a
circle traversal to measure just its monodromy.

We will use a complex affine chart on the parameter sphere
with its point at infinity a bounded distance from the real
interval and separated by at least an inverse polynomial
from the zeros of our initial homogeneous polynomials.
One can choose the point in a fixed disk disjoint from
the interval and use $z=1/(t-a)$ for that point $a$.
The rule applies in this chart as well, beginning with
the complex starting disk just obtained and incorporating
the homogeneous frame change.

#pagebreak()
= Root clusters at a common resolution

In the chosen affine chart take the roots of all nonzero
coordinates of $X$, all $g_i$, and all nonzero coordinates
of
$
                      W=X ∧ X' .
$
For $W$ use homogeneous degree $2D-2$, by the product rule
for a change of frame. Choose infinity avoiding these roots
as above. All roots are at polynomial distances from the
origin. Their number is polynomial in $n+d$. Every $g_i$
and $h$ has leading coefficient of visible size, by its
visible value on the initial interval and the root bound.
The same holds for at least one coordinate of $W$, by
visible oscillation of a coordinate of $y/h$, the mean
value theorem and visible $h$.

Choose $K_0=B^(C_0)$ with a fixed exponent large enough
that all initial moderate bounds and reciprocals just
used, including real speeds on the rescaled interval,
are $exp(o(K_0))$. Include here the visibility bounds for
the image diameter and the data margins. We will use
resolutions $s>=K_0$ with $s$ bounded by a fixed power
of $B$, and radius $r=exp(-s)$.

Avoid a polynomial number in $n+d$ of intervals of length
$O(K_0)$ on the $s$ axis, as detailed below. The roots
then separate into clusters $C$ of diameter at most
$r exp(-3K_0)$, mutually separated by at least
$r exp(3K_0)$. Indeed exclude a band of width $8K_0$
around every negative logarithm of a nonzero pair distance.
Being closer than $r$ is then an equivalence relation.
Choose a root $b_C$ in each cluster. We use circles in
the coordinate $u=(z-b_C)/r$ with $1<=abs(u)<=2$.

#pagebreak()
= Comparing monomials

For each listed polynomial $P$, write $k(P,C)$ for
its number of roots in $C$ with multiplicity. On the
test annulus, with $k=k(P,C)$,
$
        P(b_C+r u)=c_P r^k u^k (1+O(exp(-2K_0))).            quad (3a)
$
Here $c_P$ is its leading coefficient times the central
factors from the external roots. This follows by replacing
the inner factors by $r u$ and outer ones by their values
at $b_C$. The relative error has the same derivative bound
in $u$, by using a slightly wider annulus.

For different orders among the coordinates and $g_i$, we
can require that the central magnitudes $abs(c_P) r^k$
have ratios outside $[exp(-2K_0),exp(2K_0)]$. Between
successive breakpoints of the clusters, the coefficients
and orders in (3a) are fixed. For any one comparison
the logarithmic difference is affine in $s$ with nonzero
integer slope. This excludes at most one further interval
of length $4K_0$ in that range. Thus all exclusions have
the claimed cost, also if one includes every possible
choice of cluster center.

In each cluster choose the coordinate $X_mu$ of greatest
central magnitude and put
$
         m_C=k(X_mu,C), quad k_i=k(g_i,C), quad
         Z=X/X_mu .
$
The $k_i$ are local to this cluster. The frame $Z$ has
bounded norm and varies by $O(e^(-K_0))$ there. Indeed
coordinates of the same order as $X_mu$ have nearly
constant ratio and the others are exponentially smaller.
In particular
$
   k_i!=m_C quad ==> quad abs(g_(i)(Z))<=exp(-K_0) .           quad (4)
$
We use $g_(i)(Z)$ for the linear distance form in the
new frame. It cannot be exponentially larger than one,
by the data bounds.

#pagebreak()
= Two accuracies at a contact

All annular values of $X_mu$ and $g_i$ have visible
size in our original convention. For $g_i$ and $h$ use
the visible leading coefficients and the visible distances
from all the roots. For $X_mu$ use dominance over $h$.
Thus (3) is negligible on a test circle by continuation,
also in the new frame, choosing a radius avoiding the
pivots. The signs are those obtained along the chosen
path and around the circle.

Temporarily reduce at *coarser* accuracy, using the field
formed by sizes $exp(o(K_0))$ modulo errors at most
$exp(-c K_0)$ for some positive constant $c$. It is again
a real closed field by the same proof. Our initial data
are bounded and their margins are nonzero in this sense.
A term negligible in the original convention is zero
in this field. We shall call a label incident if
$g_(i)(Z)$ vanishes in this coarser reduction. This is
independent of the point on the annulus because $Z$ is
constant after reduction. All labels of (4) are incident.

Here is the contact argument from #cl with the parallelism
retained by (3). If some label is incident, divide the
coefficients $frac(q_i,g_(i)(Z)^(3/2))$ by the maximum of their
moduli on this tuple at the test point, meaning the maximum
over all labels at that point. The maximum is exponentially
large in $K_0$. Nonincident terms disappear, uniformly
even after summing, since $n=exp(o(K_0))$. This use of
uniformity is justified once the incident set is bounded,
as established on the next page. Take indices minimizing
the modulus of the distance form outside that set.

#pagebreak()
= The quartet rule

In the coarser field the coordinates of $Z$ will again
be denoted by $(h,y,w)$. At $h=0$ incidence implies
$y!=0$ and $y dot y=0$. The incident sites lie on
$2p dot y=w$, a real line since the real and imaginary
parts of $y$ are independent. Thus at most two occur.
By (3) the surviving coefficients have sum zero and
their combination of the sites is parallel to $y$.
This is impossible for a nonzero real site difference
and a null vector.

At $h!=0$ put $x=y/h$. A real $x$ would be one site.
This case must be excluded *before* dividing the force
by its largest coefficient. In the frame $h=1$ its one
singular term has norm at least $abs(q_i)/abs(g_i)$,
using $norm(x-p_i)>=sqrt(abs(g_i))$, while all the other
terms together have size at most $exp(o(K_0))$.

For nonreal $x$ the incident sites lie on the circle
centered at $re x$ of radius $norm(im x)$ normal to $im x$.
There are at most four by the lifted minor condition,
since squared norm is affine on a circle. These
cardinality arguments apply to any fixed forbidden tuple
chosen from the varying list. Any three vectors $x-p_i$
are independent, as $x$ is outside their plane. Thus
(3) requires exactly four labels and all four normalized
coefficients are nonzero. Their distance forms must have
magnitudes comparable within factors $exp(o(K_0))$. The
monomial separation now proves that in each cluster with
some $k_i!=m_C$, exactly four labels have a common excess
$
                 k_i-m_C=ell_C!=0.                           quad (5)
$
For all others $k_i=m_C$. To make the assertion uniform
one can select a violating cluster and labels if it ever
fails on a large set of indices.

#pagebreak()
= Winding of the projective derivative

Let $omega_C$ be the zero count inside the cluster
circle of a generic scalar component $Lambda W$, for a
complex linear functional $Lambda$. We will fix one
functional simultaneously for all clusters. For
$ell_C>0$ the required count is
$
                 omega_C=2m_C+ell_C-1 .                      quad (6)
$
To see this use any three incident forms on the quadric
in the frame $Z$. They are local coordinates in the
coarser field because their affine derivatives are the
independent vectors $2(x-p_i)$, up to a nonzero common
factor. Hence on the annulus the inverse tangent matrix
has size at most $exp(o(K_0))$, and varies by at most
$exp(-K_0+o(K_0))$. These are ordinary matrix estimates
in a fixed chart, using the linear constraint $Z_mu=1$
and the differential of the quadric equation.

The three form values are a constant vector times $u^(ell_C)$
up to the relative errors in (3a). Their derivatives
have the corresponding relative estimate since $ell_C>0$.
Consequently
$
         Z ∧ partial_u Z = u^(ell_C-1) (v+E(u)), \
         v!=0, quad norm(E)<=exp(-K_0/2) norm(v).
$
Indeed evaluate the inverse tangent matrix and $Z$
at one fixed test point in the linear expression for
this wedge. The resulting map on the three derivatives
has a left inverse of size at most $exp(o(K_0))$, since
wedging with $Z$ is injective on increments with coordinate
$mu$ zero.

We can arrange $abs(Lambda v)>=norm(v)/poly(n+d)$ for every
such vector and $norm(Lambda)<=1$. A random unit functional
misses each forbidden thin band with probability arbitrarily
close to one, with linear or better cost in the band width.
Since $W=X_mu^2 frac(Z ∧ partial_u Z,r)$, the winding gives
(6), even if $X$ has common factors inside the circle.

#pagebreak()
= The degree seen at resolution $s$

Choose also a functional $A$ with
$abs(A Z)>=1/poly(n+d)$ on every cluster circle, by the
same argument and the near constancy of $Z$. We may
take it to avoid the value zero on $X$ at infinity and
on two prescribed parameter points from the real arc.
Write
$
                      D_s=D-sum_C m_C.
$
By winding, $A X$ has $m_C$ zeros inside each circle,
so $D_s>=0$. By summing all the $k_i$, including the roots
originally at complex parameter infinity in any other chart,
$
                 4 sum_C ell_C=n D_s,                       quad (7)
$
where $ell_C=0$ if there is no excess. The sum is signed.

In fact $D_s>=1$. Choose two points from the initial
rescaled interval with visible image separation, at
distances at least $exp(-o(K_0))$ from the cluster
centers. This is possible by the speed and diameter
bounds and the polynomial number of centers, using the
bounded chart change. If $D_s=0$, all poles of
$
                          V=X/(A X)
$
are inside the circles. On their boundaries $V$ is
polynomially bounded. Outside the circles $V$ is a
constant plus the sum of the principal parts from the
interiors. Each contribution at the two test points is
at most $r exp(o(K_0))$ by the Cauchy integral on its
circle. Thus the two values differ by an exponentially
small amount in $K_0$. Projecting to $y/h$ costs
$exp(o(K_0))$ there by our initial bounds and
$norm(A)<=1$. This contradicts the chosen separation.

A difficulty is that on a cluster without positive excess,
$omega_C$ can be much smaller than $2m_C$. The polynomial
coordinates can be very close to having a common factor
without sharing it exactly.

#pagebreak()
= Accounting for hidden factors

Choose a second permitted resolution $T$ with
$
        T> (n+d+2)^(10) s, quad R=exp(-T).
$
Every small circle at $T$ belongs to one of the clusters
at $s$ by inclusion. Use the same $A$ for both sets of
circles, imposing the preceding generic bounds at both
resolutions. Then
$
    Delta_C=m_C-sum_(C' subset C) m_(C') >= 0,
          quad sum_C Delta_C=D_T-D_s,                        quad (8)
$
where the inner sum refers to the clusters at $T$.
This just counts the zeros of $A X$ between the circles.

We claim
$
                     omega_C>=2m_C-2 Delta_C .                quad (9)
$
In the choice of $Lambda$ for (6), also require a projection
at least inverse polynomial times the largest coefficient
norm of $W$ on a corresponding coefficient vector.
Thus $Lambda W$ has a coefficient of size at least
$exp(-o(K_0))$. To get
a boundary bound, move each radius within $[r,2r]$ to avoid
the roots of $Lambda W$ by $r/poly(n+d)$, as well as the
auxiliary flag points if needed. The coefficient bound
then gives
$
                  abs(Lambda W)>= exp(-C D s).
$
Indeed compare to a point on the unit circle where the
modulus is at least the selected coefficient. The ratio
of distances to each root is at least $exp(-C s)$,
also for roots far outside the unit disk.

#pagebreak()
= Removing the principal parts

Subtract from $V=X/(A X)$ all principal parts of its poles
inside the finer circles, obtaining $V_0$. On the coarser
circles the change to $V$ and $V'$ is at most
$
                    poly(n+d) R/r^2 .
$
The boundary values at the fine circles are polynomially
bounded, and the more precise bounds per fine circle are
$O(poly(n+d) R/r)$ and $O(poly(n+d) R/r^2)$ by Cauchy
integration. On a coarse circle $V$ and $V'$ have size
at most $exp(C D s)$ by the coefficient bounds and the
lower bound for $abs(A X)$, using $abs(X_mu)$ at least
a constant times $abs(h)$ and factorization of $h$.

Now
$
             Lambda (V ∧ V')=frac(Lambda W,(A X)^2)
$
has modulus at least $exp(-C D s)$ on each coarse circle.
Thus replacing $V$ by $V_0$ in this scalar expression
does not change its winding. Inside that circle $V_0$
has poles with total common-denominator order at most
$Delta_C$. Wedging with its derivative costs at most
twice the denominator order, by cancellation of the
derivative of a scalar factor. Hence the winding is at
least $-2 Delta_C$. This proves (9).

This reasoning does not attempt to estimate individual
residues at nearly coincident poles. Only the sum of
principal parts inside a given circle is subtracted.
All counts in (6) and (9) concern the same functional
and final radii. Moving a coarse radius within the test
annulus has no effect on $m_C$, $k_i$, (5), or the
containments of the finer circles.

#pagebreak()
= A loop with exactly four relative sign changes

Construct a list of successive permitted resolutions,
each more than $(n+d+2)^10$ times its predecessor. The
first and each growth factor can be taken at most
$K_0 (n+d+2)^C$ and $(n+d+2)^C$ respectively, by the
interval exclusion bounds. Take
$
          O(1+frac(log(d+1),log(n+2)))
$
steps with a sufficiently large absolute constant.
They all have size polynomial in $B$. By $1<=D_s<=6d$
some consecutive pair satisfies
$
                       D_T < n D_s/16 .
$
Indeed otherwise the degrees grow by at least $n/16$
at each step, and $n$ tends to infinity.

Sum (6) on the positive excess clusters, and (9) on
the rest. Since $Lambda W$ has degree at most $2D-2$,
$
      sum_(ell_C>0) (ell_C-1)
        <= 2 D_s-2 + 2(D_T-D_s) = 2D_T-2 .
$
If every positive excess were at least two, the left
side would be at least $n D_s/8$ by (7), impossible.
Thus one excess is one.

Continue (3) from the initial interval around that circle
and back. By (5), the signs of precisely four radicals
change relative to the common factor $(-1)^(m_C)$.
The flag estimate makes the continued expression negligible
on a starting disk of visible radius. After subtracting
the two versions of (3), the field of those four labels
is negligible on a real subinterval of visible length.
Indeed the starting point and disk can be chosen centered
on the real parameter interval before changing charts,
avoiding all finitely many auxiliary points with visible
clearance. No sum over signs has been used.

#pagebreak()
= From four signs to a conic

Return to the field $K$ from page three. The subinterval
just obtained still has visible image diameter. Otherwise
the polynomial vector $y-x_0 h$ for one of its images $x_0$
would be negligible there. Lagrange interpolation to the
full interval costs a moderate factor, contradicting
visible diameter and visible $h$. Thus we have arbitrarily
many distinct equilibrium points in $K$ for the four
selected labels alone, by choosing any fixed number of
visibly separated images.

Use two fixed-size facts. With noncollinear triples, four
sites without a common circle give only finitely many
equilibria, by the
#link("../proofs/Max/Hypotheses/PolyMax/MarkedSite.lean")[marked site theorem].
For a coplanar quartet the number in its plane is finite
by #pl. Both finite bounds are uniform for four labels
by semialgebraic cell decomposition in families. They
hold over $K$ by transfer of the resulting fixed cardinality
statements.

Consequently the four lie on a circle over $K$, and there
are at least two distinct equilibrium images outside their
plane. At such a point $x$, orthogonal projection of the
field onto the normal gives
$
             sum_i frac(q_i,norm(x-p_i)^3)=0.
$
The four coefficients therefore give an affine dependence.
Since squared norm is affine on their circle, this is
a relation of the four $X_i$. It is unique up to scale.
There are thus positive $lambda_i$ fixed up to simultaneous
scaling for which, at all these off-plane points,
$
                  frac(norm(x-p_i)^2,lambda_i)
$
is independent of $i$. One can use the squared distances
at the first point as the $lambda_i$.

#pagebreak()
= A common frame

Use the bilinear form
$
 cal(B)((h,y,w),(h',y',w'))=h w'+h'w-2y dot y'
$
of signature $(1,4)$. Thus the $g_i$ are pairings with
$X_i$. In $K$ the differences of $X_i/lambda_i$ span a
two-plane $E$. Indeed the four scaled vectors have
rank three, and their differences are killed by pairing
with the first equilibrium vector, which takes the same
nonzero value on all four. The two distinct equilibrium
vectors are future null with positive mutual pairing.
The plane $E$ is orthogonal to both, hence negative.
With $U=E^perp$ the candidate conic is
$
                         Q ∩ PP(U).
$
It includes ordinary circles and lines in the affine
chart. The uniqueness of $E$ from these four labels
will be important.

Choose a moderate real Lorentz orthonormal frame lifting
this decomposition, with timelike vector future, by
orthogonalization or the fixed-system argument on page
four. The actual frame is exactly orthonormal. In $U$
we can parametrize the actual conic by
$
              Y(u,v)=(u^2+v^2,u^2-v^2,2u v) .
$
On the two standard bounded real parameter charts these
representatives have moderate norm and visible size.
At affine points with moderate position their $h$ is
visible, by writing $Y=h X(x)$.

Along a visible subinterval around one off-plane image
the rational arc stays visibly outside the quartet plane
and is negligibly close to this conic, by the preceding
identities over $K$. Indeed its real speed is moderate.
In the chosen frame the two normal coordinates vanish
after reduction, and radial projection onto the real
conic costs only moderate factors locally.

#pagebreak()
= All groups are recovered

The projected subarc has visible diameter by the same
interpolation argument. It therefore covers a real conic
interval of visible parameter length, staying in the
interior of the implicit box on page five. One may restrict
to one of the two parameter charts, or slightly enlarge
them. The full field is negligible there, by moderate
first derivatives on the spatial box.

On this *actual* conic use (3) again, now with binary
quadratics $g_(i)(Y)$. Regard these also over $K$. They
are nonzero since $X_i$ cannot lie in the negative
plane $E$. Choose a root of one of them over $K[ii]$.
We claim the contact analysis on page thirteen applies,
with incidence now meaning actual vanishing over $K$.

Here are the details of scales for this claim. Choose
a parameter chart about the indicated root, take an
actual representative, and consider circles about it
of radius $rho=exp(-B^a)$ for arbitrarily large *fixed*
$a$. The incident quadratics have the indicated root
modulo negligible errors. Their nonzero coefficients in
the expansion about it in $K$ have visible size. All
nonincident evaluations have visible size at the center.
Uniformity follows by choosing labels in order of the
moduli at the center. There are at most four incident
labels by geometry as on page thirteen, and even the
smallest remaining modulus is visible. Choose $a$
after these bounds.

The continued wedge is negligible on such a circle with
the usual radius adjustment. All data and all reciprocals
used above for nonzero quantities have bounds $exp(B^b)$
for a fixed $b$ independent of $a$. Terms for incident
labels have denominator magnitudes of order $rho$ or
$rho^2$ for the squared distance, within these factors.
Thus after normalizing by the largest coefficient, all
nonincident terms together are $O(exp(B^(b+1)) rho)$,
increasing $b$ if necessary.

#pagebreak()
= No exceptional group at infinity

Any nonzero minors needed for independence of incident
columns in $K[ii]$ have visible size as well. Take $a$
sufficiently large in the preceding paragraph. If the
columns at the center in (3) were independent, the
normalized equation would now be impossible by the
minor lower bound, also on the test circle. The real
vertex case is excluded before normalization by divergence
of its single term exactly as on page thirteen. This
justifies the claim, including when the center is at
$h=0$. Thus every contact over $K[ii]$ is finite nonreal
and has exactly four incident labels.

The four quadratics have a common conjugate pair of
roots, hence are proportional over $K$ with positive
ratios. Distinct groups have distinct pairs of roots,
also disjoint from those of $h$. As always these
assertions are uniform, by selection of worst labels.
In particular all the relevant separations between
groups are visible. A small circle as above contains
one simple root of each of the four actual forms
and no others. Sign reversal and subtraction in (3)
give their separate zero field over $K$ on the real
subinterval, using the flag on the conic. It suffices
to obtain this at two distinct real points for each
given quartet.

Decompose in $K$ as on page seven of #mc,
$
   X_i=lambda_i (P_s+e_i), quad i in s,
    quad cal(B)(P_s,P_s)=1, quad
    norm(e_i)=1, quad a_i=q_i/sqrt(lambda_i).
$
Here $s$ indexes a group, $P_s in U$ is future and
$e_i in E$ with the negative metric reversed. Indeed the
projection of $X_i$ to $U$ is future timelike since its
quadratic has no real zero. The proportionalities fix
its unit direction. This convention fixes the common
scale of the $lambda_i$ in each group.

#pagebreak()
= Exact comparison arrays

For a group the field relation says the constant vector
$sum_(i in s) frac(q_i (1,p_i),lambda_i^(3/2))$ is proportional
to the homogeneous position $(h,y)$ at the two points.
Thus it vanishes. The four sites lie on a circle over
$K$ by the contact description. Adjoining the last
coordinate preserves the dependence, giving
$
                 sum_(i in s) a_i=0, quad
                 sum_(i in s) a_i e_i=0 .                   quad (10)
$
We obtain an actual array negligibly close to the given
one with these equations holding exactly and the same
conic for every group. Keep the actual orthonormal frame.
Use its coordinates to lift the units $P_s,e_i$, and
project the four weights onto the kernel in (10).
The matrix has rank three over $K$ by distinctness of
the unit directions, so these changes are negligible.
Normalize $P_s+e_i$ to $h=1$ and set
$q_i=a_i sqrt(lambda_i)$. All denominator bounds are
uniform by selecting worst groups and labels. The resulting
array has the whole conic in equilibrium off infinity,
by (10) and differentiation of its potential.

The counted root is negligibly close to the conic too,
even though we restricted to a subarc. Indeed near the
projected subarc the exact conic consists of points of
the implicit graph for the comparison array in the box
of page five. Its free coordinate covers an interval,
since each fiber of the graph is a point. The linear
equations defining the conic on $Q$ therefore hold on
the entire graph in the box by the real analytic identity
theorem. At the free coordinate of the counted root the
graphs differ negligibly, as claimed.

#pagebreak()
= One comparison for many roots

We explain the selection of the counted root on page
five. For every quartet containing label one, construct
*one* candidate negative plane from the actual array as
follows. Order the labels, take the barycentric coordinates
of the orthogonal projection of the last site onto the
plane of the first three, and use these three coefficients
and $-1$ as $c_i$. Set
$
           lambda_i=abs(q_i/c_i)^(2/3).
$
Take two differences of $X_i/lambda_i$, from the first
label to the second and third. Use their span if defined
and negative definite, discarding failed constructions.
For a resonant quartet over $K$ this formula gives exactly
$E$ after reduction by (10) and uniqueness of the affine
relation. The first three lifted columns are independent.
Hence in that case the actual candidate is defined and
negligibly close to $E$ in our moderate frame.

For every such candidate sort the counted zeros by
distance to its real affine conic, breaking ties arbitrarily.
Choose a zero outside the first $floor(B^(j/2))$ places for
*every* candidate. This is possible by the count on page
three. Apply the preceding argument to that zero. The
quartet containing label one in its recovered partition
provides an actual candidate. Its distance to the chosen
zero is negligible by the graph argument and continuity
of the conic parametrization in moderate frames.

Thus at least $floor(B^(j/2))$ counted zeros are negligibly
close to this one candidate, and also to the one comparison
conic. All are bounded by (1), so the change from projective
to affine points costs moderate factors. This sorting step
does not require simultaneous selection of limiting arrays
for an unbounded number of rational arcs. We now forget
the arcs entirely.

#pagebreak()
= Uniformity of the transverse normal form

We give the remaining argument in detail. Pages ten to
twenty-three of #mc treat a *fixed* limiting array. Our
arrays and the number of terms can vary. In particular,
nonconstancy at a fixed limit would not imply any uniform
estimate needed here.

Use the actual comparison of page twenty-three as the
reference configuration. In its Lorentz frame write
$
 g_s=g_(s)(Y)=cal(B)(P_s,Y)
$
for the binary quadratic of a group. These forms are
visibly positive on the bounded real parameter charts.
Their simple nonreal roots have visible separation from
one another and from the zeros of $h(Y)$ on the projective
parameter line. These claims follow over $K$ from pages
twenty-one and twenty-two, selecting worst labels. We
keep the same claims under negligible motions.

Write $V$ for the physical potential, the sum of charges
divided by the positive distances. In a null frame $X$,
each resonant quartet contributes, after division by
$sqrt(h(X))$,
$
 sum_(i in s) frac(a_i,sqrt(D_s-e_i dot u_s))
 =D_s^(-5/2) Q_s (u_s)+ D_s^(-7/2) J_s (u_s)
                     + O_(M)(norm(u_s)^4),                    quad (11)
$
where $D_s=cal(B)(P_s,X)$, $u_s$ is the component in its
negative plane, and
$
   Q_s (u)=frac(3,8) sum_(i in s) a_i (e_i dot u)^2,
  quad J_s (u)=frac(5,16) sum_(i in s) a_i (e_i dot u)^3 .
$
The subscript $M$ in an error bound allows a moderate
factor. We only use Taylor series in neighborhoods with
visible denominator bounds. The first two terms of the
binomial series are absent by (10).

#pagebreak()
= Sixteen parameters per group

Each $Q_s$ is traceless by (10) and visibly nonsingular.
Over $K$ the form cannot vanish, since otherwise the four
weights annihilate all polynomials of degree at most two
on the four distinct unit vectors. A product of two lines
can separate any one of the vectors from the other three.
A nonzero real traceless quadratic in two variables is
nonsingular. In particular each separate comparison quartet
has spatial Hessian of rank two along the conic.

Use the following coordinates for perturbing one quartet.

+ Move the negative plane, six parameters, and use a
  local orthonormal frame for it and its complement.
+ Move the common unit timelike center, two parameters,
  the four unit directions on the negative plane, four
  parameters, and the overall scale of (10), one parameter.
+ For one member only, change its center and weight
  separately, three extra parameters.

The first thirteen velocities are independent. Indeed a
zero array velocity forces the critical conic velocity
to be tangent to the conic by differentiating the zero
gradient, since the kernel of the Hessian is the tangent.
Thus the graph velocity of its three-space vanishes on
the conic, hence identically. At fixed splitting the
remaining data are recovered smoothly by the decomposition
on page twenty-two.

The first thirteen give zero first variation of potential
on the original conic. The last three, after removing
$sqrt(h)$, give a general linear form divided by $g_s^(3/2)$,
with numerator
$
             dot(a) g_s - frac(a,2) cal(B)(dot(P),Y).
$
Here $dot(P)$ runs through the tangent two-plane of the
unit surface. This proves invertibility.

#pagebreak()
= Moderate coordinate changes

These fixed-size maps use just arithmetic and square roots
in appropriate local charts. One can normalize the unit
vectors after adding tangent increments, and obtain the
weight relation by solving three linear equations with
one weight fixed. All pivots and denominators are visible
by the properties over $K$. The preceding velocity check
holds there as well, by transfer or by differentiating
the same algebraic identities. The inverses therefore
have moderate derivative bounds. As on page five the
analytic inverse function theorem applies on visible
neighborhoods. This applies uniformly to all the groups.

Express the given array in these coordinates. The maximum
norm $eta$ of the extra parameters is negligible. Call
the arrays without those parameters the moving comparisons.
Use a negligibly changed Lorentz frame making the first
moving comparison splitting exactly $U ⊕ E$. The complementary
three-space of signature $(1,2)$ for each comparison is
the graph of
$
       B_s : U -> E, quad B_1=0, quad delta=max_s norm(B_s).
$
Here $delta$ is negligible. Use the moving comparison
forms $Q_s,J_s$ in their own frames. In $g_s$ use the
moving timelike center evaluated on $Y in U$, so any
change from the reference forms is negligible. We keep
the frame conventions on page twenty throughout, with
the actual physical $h$ in the moving frame.

If a positive scale $T$ is at least $eta$, let $A_s$
be the first variation numerator of the three extra
parameters, evaluated at the comparison and divided by
$T$, using $Y$ in the common frame. Projecting $Y$ to
the group's complementary space or transporting by the
nearby frame gives the same formula up to negligible
errors. If all $A_s$ are negligible then $eta/T$ is
negligible by the inverse bounds.

#pagebreak()
= A common spatial chart

For an affine conic parameter $t$ use
$
 X=Y(t)+phi(t,w) T_0+w,
 quad phi=O_(M)(norm(w)^2), quad w in E,
$
where $T_0$ is the first timelike basis vector of $U$.
Solve the null equation for $phi$ by the implicit function
theorem. Since $cal(B)(Y,T_0)>0$, these are three local
projective coordinates. All derivatives through fixed
order and inverse derivatives are moderate on visible
neighborhoods of interest. The bounded real parameter
charts can be taken as $abs(t)<=2$, using the two
dehomogenizations of $Y$. We may cover the roots by taking
their longitudinal coordinates with $abs(t)<=3/2$ in one
of these charts.

In (11) the negative component of a comparison quartet is
$
        u_s=(I-B_s B_s^*)^(-1/2)(w-B_s (Y+phi T_0)).
                                                               quad (12)
$
The adjoint uses $cal(B)$ on $U$ and the positive Euclidean
metric on $E$. Indeed its negative plane is the graph
$v mapsto B_s^* v+v$ with negative metric $I-B_s B_s^*$
after sign reversal. This gives the orthonormal coordinate
formula (12).

Near the many roots of page twenty-four the matrix
$
        M=sum_s f_s Q_s, quad f_s=g_s^(-5/2)
$
has visibly nonzero determinant. We also regard $Q_s$
as a symmetric matrix. This is because at a reference
conic point the only Hessian block is the transverse one,
twice this matrix times $sqrt(h)$ up to negligible changes.
Chart changes and inverses are moderate, gradient zero
removes any second-derivative correction, and (1) gives
two visible singular values at negligibly close points.
In particular no lower bound for the full determinant
of the spatial derivative is used.

#pagebreak()
= The reduced potential

On the real charts retain points where $h(Y)$ and
$abs(det M)$ exceed a common small visible threshold,
taking it small enough to include all the required
parameters in the open set. At all retained points
we can solve
$
        partial_w V(t,w)=0, quad w=w_(star)(t), quad
        w_(star)=O_(M)(delta+eta)
$
on complex disks of a common visible radius. Indeed the
gradient at $w=0$ obeys this bound, and the transverse
derivative has moderate inverse. The analytic solutions
agree on overlaps along the real line by uniqueness in a
common transverse ball. They contain all the selected
zeros in the tube. At those zeros the remaining equation
is $V'_(star)=0$, where
$
                       V_(star)(t)=V(t,w_(star)(t)).
$
All local holomorphic error estimates below hold on
slightly smaller disks of visible radius.

If $delta=eta=0$, a conic of zeros persists and none of
these zeros are isolated. Otherwise take
$
 T=max(eta,delta^2), quad L_s=B_s/sqrt(T),
 quad d_s=L_s Y, quad z=M^(-1) sum_s f_s Q_s d_s .
$
Then, writing $≃$ for negligible difference, we have
$
 frac(V_(star),T) ≃ sqrt(h) sum_s f_s
                  (g_s A_s+Q_s (z-d_s)).                    quad (13)
$
Here and below $h=h(Y)$. To verify (13), substitute
$w=sqrt(T) z'$ for moderate $z'$ in (11) and (12).
The linearized extra parameters give $A_s/g_s^(3/2)$
and all errors divided by $T$ are negligible. These
estimates also hold after differentiation in $z'$.
Since $frac(w_(star),sqrt(T))$ is moderate, stationarity and the
moderate inverse of $M$ give $frac(w_(star),sqrt(T)) ≃ z$.

#pagebreak()
= How to test constancy

Suppose the right side of (13) differs negligibly from
a moderate constant on some visible disk in the chosen
charts. Clear its denominator $(det M)^2$, leaving the
factor $sqrt(h)$ as a radical. The resulting difference
is a negligible sum of polynomially many terms as on
page seven, since only bounded powers of group sums
occur. We continue the *cleared* difference, with no
assumption on the inverse total Hessian along the paths.

In particular we can go to small circles about either
root of any $g_i$ at radii
$
                       rho=exp(-B^a)
$
for every sufficiently large fixed $a$, adjusting by a
factor between one and two. Here and below $i,j$ can
index groups. All roots are finite in the standard
charts since the group quadratics have visible positive
leading coefficients. Independent signs of the $f_s$
can be prescribed while keeping the sign of $sqrt(h)$
by first looping about their simple separated roots.
These loops have visible clearance and only polynomially
many are required. On the test circles $M$ is dominated
by $f_i Q_i$ for all sufficiently large $a$. Therefore
we can divide back, and the continued value still equals
the same constant up to negligible errors, for all these
signs.

In estimates of this test, write $O_0$ for a moderate
factor *independent of* $a$. Such factors include all data
bounds, the reciprocal root separations, the reciprocal
of $abs(h)$ near a tested root, and bounds for all the
regular terms there. The flag losses may depend on $a$,
but only multiply negligible errors. All pole comparisons
will use arbitrarily large fixed $a$, never a circle
of negligible radius.

#pagebreak()
= Quadratic constancy forces a common axis

On the test circles $abs(g_i)$ is comparable to $rho$
within the fixed moderate factors. We have
$z-d_i=O_(0)(1/abs(f_i))$. Thus the quadratic terms in (13)
stay $O_(0)(1)$ and
$
                    abs(A_i)<=O_(0)(rho^(3/2))
$
up to negligible errors. This forces every $A_i$ negligible
in coefficients. Indeed at each of the two roots the
constant and linear Taylor coefficients of the binary
quadratic are negligible by Cauchy and arbitrarily large
$a$. The roots have visible separation, and $Y$ spans $U$
with a moderate right inverse on coefficients. We obtain
$eta/T ≃ 0$, so $T=delta^2>0$.

Now average over the two signs of $f_i$, having removed
$sqrt(h)$ and the negligible $A$ terms. The quadratic
contribution is
$
             sum_(j!=i) f_j Q_j (d_i-d_j)+O_(0)(rho^5).
$
Indeed it is analytic in $1/f_i$ at zero with moderate
bounds on a disk of visible radius independent of $a$,
the term with $f_i$ having a removable zero there.
Averaging removes its linear correction. Subtract the
average obtained by reversing the sign of $f_j$ as well.
We get
$
                     Q_j (d_i-d_j)=O_(0)(rho^5)
$
up to negligible errors. This binary quartic vanishes
over $K$, by the same Taylor argument.

Over $K$ each nonzero difference $L_i-L_j$ therefore
maps into one null line of both quadratics. Indeed one
of the two linear factors of each must vanish identically
on the conic, which spans $U$.

#pagebreak()
= The remaining scales

Since $L_1=0$, every nonzero $L_s$ has image in one of
the two perpendicular null lines of $Q_1$ over $K$.
Both lines cannot occur. A shared null line fixes the
other one by tracelessness, and the difference of two
maps going to different axes could not have image in
either axis. Comparing each zero map to a nonzero map
shows that all quadratics have the same null lines.
A nonzero map exists since $max_s norm(L_s)=1$.

Choose the second axis to be the common image direction,
using the actual null lines of $Q_1$ on the real arrays.
Use these coordinates in (12) for all the groups.
Write
$
 B_s Y=(a_(s)(Y),b_(s)(Y)), quad alpha=max_s norm(a_s),
 quad l_s=b_s/delta ,
$
where now $a_s,b_s$ are linear forms on $U$. We use $l_s$
also for their evaluations $l_(s)(Y)$ after the indicated
division for $b_s$. Thus $alpha/delta ≃ 0$, $l_1=0$,
and the $l_s$ do not all agree over $K$. Write
$
 Q_s (u)=c_s (u_1 u_2+beta_s (u_2^2-u_1^2)), \
 J_s (0,u_2)=c_s gamma_s u_2^3 .
$
All $c_s$ are visible, $beta_1=0$ and
$beta=max_s abs(beta_s) ≃ 0$. Set
$
 gamma=max_s abs(gamma_s), \
 R=max(eta,alpha delta,beta delta^2,gamma delta^3).
                                                               quad (14)
$
Then $R/delta^2 ≃ 0$. One must keep terms involving
$gamma$ even though the cubic scale is smaller than the
original quadratic scale.

#pagebreak()
= Why there is no fourth scale

For the four coefficients $a_i$ of a comparison quartet
in (11), form
$
                     m_j=sum_(i in s) a_i (e_i dot e)^j
$
where $e$ is the second unit axis. By (10) the first two
moments $m_0,m_1$ vanish. Equations (11) and (14) give
$m_2=O_(M)(beta)$ and $m_3=O_(M)(gamma)$. The four coordinates
$e_i dot e$ are roots, counted with repetition, of a monic
quartic with coefficients bounded by the binomial coefficients.
Its recurrence gives
$
                  abs(m_j)<=O_(M)(16^j (beta+gamma))
                      quad (j>=4).
$
No inverse of a possibly small difference between the
second coordinates occurs.

If $R=0$ exactly, $eta=alpha=beta=gamma=0$. On $w_1=0$
we have $u_(s,1)=0$ in (12) because its matrix is diagonal.
The whole potential then vanishes by the recurrence and
the convergent binomial series. Its remaining transverse
equation $partial_(w_1)V=0$ solves for $w_2$, since its
mixed Hessian is visible by the retained determinant
bound. This gives an arc of zeros through each selected
point by uniqueness of the full transverse graph. Thus
no selected point could be isolated.

For $R>0$ the convergent series and the recurrence bound
the pure terms from degree four onwards by
$
                   O_(M)((beta+gamma) abs(u_2)^4)
$
on the small charts. This is essential since $R$ itself
can be arbitrarily small relative to $delta^4$.

#pagebreak()
= A cubic comparison

Now use $A_s$ at scale $R$ in place of $T$. Put
$
 A'_s=frac(delta a_s,R), quad B'_s=frac(delta^2 beta_s,R),
   quad C'_s=frac(delta^3 gamma_s,R), \
 h_s=c_s g_s^(-5/2), quad H=sum_s h_s, quad
 z=frac(sum_s h_s l_s,H), \
 P_s (v)= -A'_s v+B'_s v^2+frac(C'_s,g_s) v^3 .
$
Here $P_s$ denotes a polynomial, separate from the earlier
timelike center, and we evaluate the linear forms at $Y$.
The retained determinant makes $H$ visible since the
$beta_s$ are negligible. Our new approximation is
$
 frac(V_(star),R) ≃ sqrt(h) (sum_s A_s g_s^(-3/2)
                     +sum_s h_s P_s (z-l_s)).               quad (15)
$

First evaluate at $w=(0,delta z')$ for moderate $z'$.
Equation (12) gives
$
 u_(s,1)=-a_(s)(Y)+O_(M)(alpha delta^2), \
 u_(s,2)=delta (z'-l_s)+O_(M)(delta^3)
$
by the matrix series. Its off-diagonal entries cost
$O_(M)(alpha delta)$. After division by $R$ this evaluation
gives (15) with $z'$ in place of $z$. Indeed the errors
from substituting in the mixed term, from the first
coordinate square and from the higher terms containing
that coordinate are respectively bounded by moderate
factors times
$
       frac(alpha delta^3,R), quad frac(beta alpha^2,R),
                      quad frac(alpha delta^2,R).
$
All are negligible. The pure terms of order at least
four cost $O_(M)(frac((beta+gamma) delta^4,R))$, also negligible.
The pure cubic substitution and replacing the denominators
and physical frame by those at $Y$ change the answer
negligibly too, since the leading terms before division
are $O_(M)(R)$.

#pagebreak()
= Return to the implicit graph

On $w_1=0$ solve $partial_(w_1)V=0$ for $w_2=d$.
The mixed Hessian has visible size, and $d=O_(M)(delta)$.
In fact
$
                         d/delta ≃ z .
$
Use the quadratic expansion at scale $delta^2$ and
differentiate in the rescaled first coordinate.
At the given point the equation reduces, up to negligible
terms, to $sum_s h_s (d/delta-l_s)=0$.

On the other hand page thirty-four and Cauchy estimates
in $z'$ give
$
               partial_(w_2)V(t,0,d)=O_(M)(R/delta).
$
The moderate transverse inverse bound therefore gives
$norm(w_(star)-(0,d))=O_(M)(R/delta)$.
Taylor expansion at $w_(star)$ costs
$O_(M)(R^2/delta^2)$ in potential, negligible after division
by $R$. This proves (15). The argument applies
holomorphically on smaller disks of visible radius.

The data
$
               A_s, A'_s, B'_s, C'_s
$
cannot all be negligible in coefficients by (14), including
the inverse estimate for the extra parameters. Moreover
$A'_1=B'_1=0$. We now show that (15) cannot be constant
up to negligible errors on any of the disks under
consideration.

#pagebreak()
= Cubic constancy and two poles

Suppose the right side of (15) differs negligibly from
a moderate constant on a visible disk. Use page thirty
with $H^3$ for denominators. Near either pole of group
$i$, $z-l_i=O_(0)(1/abs(h_i))$, so even the $i$th cubic
contribution stays bounded within the fixed moderate
factors. As on page thirty-one, every $A_i$ must be
negligible.

Put $Delta_j=l_i-l_j$ and $D=sum_(j!=i) h_j Delta_j$,
so that
$
                      z-l_i= -D/H .
$
Average the second sum of (15) over the two signs of
$h_i$. Up to negligible errors and $O_(0)(rho^4)$ the
result is
$
              A'_i D + sum_(j!=i) h_j P_j (Delta_j).
$
For the other groups and the first two terms of group
$i$ the even Taylor remainder in $1/h_i$ costs only
$O_(0)(rho^5)$. For the last cubic term at $i$ there is
a further factor $1/g_i$ giving the stated bound.

Subtract the average with the sign of $h_j$ reversed.
Consequently
$
 Delta_j ((A'_i-A'_j)g_j+B'_j Delta_j g_j+C'_j Delta_j^2)
                        =O_(0)(rho^4)
$
up to negligible errors. This binary sextic vanishes to
order four over $K$ at each of two distinct points, so
is identically zero. For two distinct levels $l_i!=l_j$
over $K$, set $Delta=l_i-l_j$. Dividing and interchanging
the two labels gives
$
 A'_i-A'_j+B'_j Delta+frac(C'_j,g_j) Delta^2=0, \
 B'_j-B'_i+(frac(C'_i,g_i)+frac(C'_j,g_j)) Delta=0.
                                                              quad (16)
$

#pagebreak()
= The exceptional two-level pattern

These are relations over $K$, applying to any choice
of distinct levels. If every $C'_i$ vanishes they force
all $B'_i$ equal and then all $A'_i$ equal by comparison
across at least two different levels. They would be
zero by the first group normalization, impossible.

Choose $i$ with $C'_i!=0$. For each $j$ on another level,
the second identity forces $Delta$ proportional to $g_i$
by the two simple poles, and $C'_j=0$ because the two
quadratics are not proportional. No second index at
level $l_i$ can have a nonzero cubic coefficient either,
by comparing it with a fixed $j$ outside. Moreover the
other indices outside level $l_i$ are all on one level
$l$. Otherwise their $B'_j$ would all agree by comparison
across those other levels, forcing their $l_j$ equal by
the second equation with $i$.

Write $b=B'_j$ for one $j$ outside level $l_i$ and now
$Delta=l_i-l$. By (16) all indices other than $i$ have
$B'_s=b$, also those at level $l_i$. The first equation,
using a comparison from either level to the other, gives
$
           A'_s + b l_s = a, quad a=A'_i+b l_i, \
                       B'_i=b+frac(C'_i Delta,g_i).
$
For every varying index these relations hold in $K$.
Thus their errors on representatives are uniformly
negligible on bounded real charts. For example any label
is negligibly close to one of the two levels, as seen by
selecting a label maximizing the smaller of its two
coefficient distances.

#pagebreak()
= Nonconstancy for all motions

The common rule $A'_s=a-b l_s$, $B'_s=b$, $C'_s=0$
contributes zero to the sum in (15), by
$
                  (b z-a) sum_s h_s (z-l_s)=0 .
$
With the one correction and on any real signing with
visible $H$, this leaves
$
       sum_s h_s P_s (z-l_s) ≃
                 frac(C'_i h_i,g_i) (z-l_i)^2 (z-l).         quad (17)
$
Choose a real point in the original interval with
$abs(l_i-l)$ visible, avoiding the auxiliary list with
visible clearance. This is possible by polynomial
interpolation and deletion of small neighborhoods.
Choose the signs making all $h_s$ positive. The right
side has visible size. Indeed the two levels both have
visibly positive total weight and $z$ is their weighted
average up to negligible errors, with moderate total
weight. Reversing all signs preserves $z$ and negates
(17). These signings both occur for the continued
cleared difference, with $sqrt(h)$ unchanged and $H$
visible. This contradicts constancy up to negligible
errors.

After these comparisons there is one formula, (13)
or (15), valid on all retained real intervals in both
charts and on complex disks of visible radius about
their points. Its right side cannot differ negligibly
from a constant on *any* visible subdisk centered on
the retained real locus. Indeed if this happens for
(13) on even one such disk, the conclusion on page
thirty-two concerns the data alone. We can then use
(15) everywhere, and its nonconstancy was just proved.
The exact persistence cases preclude isolated points
in the selected tube.

#pagebreak()
= Uniform derivatives on the real charts

Write the chosen right side as
$
                    sqrt(h) frac(A(t),D(t))
$
with $D=(det M)^2$ or $D=H^3$, respectively. Thus
$A,D$ are sums of polynomially many rational functions
times radical products, with polynomial degrees, by
expanding bounded powers of group sums. Define
$
                  Z=h' A D + 2h(A' D-A D').                  quad (18)
$
On every retained neighborhood $Z$ is $2sqrt(h) D^2$
times the derivative of the displayed expression, with
a visible multiplier. If $S$ denotes the chosen scale
$T$ or $R$, put
$
                    Z_(star)=2sqrt(h) D^2 frac(V'_(star),S).
$
All these multipliers are also moderate. On the retained
intervals $Z_(star)-Z$ and its derivatives through any fixed
polynomial order in $B$ are negligible by Cauchy, using
the holomorphic estimates on visible disks.

There is an absolute fixed exponent $b$ along the
contradiction sequence such that at every retained point
$
           max_(0<=k<=B^b) abs(Z^((k)) (t)) >= exp(-B^b).
                                                               quad (19)
$
Otherwise we can select points where all the Taylor
coefficients through arbitrarily high polynomial order
are negligible. More precisely choose the largest failing
integer exponent at most the example index, tending to
infinity in the ultrafilter, and a witnessing point.
Use the Taylor series on half the common visible radius,
bounded by one moderate factor on the original disks.
The tail after this order and the sum up to it are
negligible there, reducing the common radius to at most
$1/2$. This makes (18) negligible and, by integration,
gives a negligible difference from a constant, impossible.

#pagebreak()
= Counting without a metric cover

Take polynomially many real-valued radical terms as above,
of polynomial degrees and regular on the open real interval
in question. A nonzero linear combination has polynomially
many distinct zeros. Choose a basis of their real span.
Its initial Wronskians from page eight have polynomially many
zeros by rational factorization. Remove them. On every
remaining interval the same successive divisions and
differentiations, or induction on the basis size using
Rolle's theorem, bound the number by the basis size minus
one. At each induction step stop if the divided function
is constant. The deleted points cost only their number.

In each of the two real charts partition by the visible
thresholds for $h$ and $det M$ and also by
$
           Z^((k)) (t)=plus.minus frac(1,2) exp(-B^b)
                quad (0<=k<=B^b).
$
All functions tested are of the required type, including
after polynomially many differentiations, since the
rational multipliers can use the corresponding powers
of the group quadratics in the denominator. The group
quadratics have no real zeros. Identical equalities do
not require cuts. Hence there are polynomially many
intervals and endpoints. On every retained interval
one derivative in (19) has a fixed sign and exceeds
the half threshold in modulus throughout, by choosing
one witness and using the partition. The same sign
holds for the corresponding derivative of $Z_(star)$.
There are at most $floor(B^b)$ zeros of $Z_(star)$ there
by Rolle. Each endpoint costs at most one.

Every selected point on page twenty-four is counted in
at least one chart and is uniquely determined by its
longitudinal coordinate there. The polynomial bound
contradicts that page. This finishes the tube theorem.

#pagebreak()
= The remaining graph approximation problem

Here is a reduction to a local estimate. Keep the geometric
and strength hypotheses of page one and count all isolated
zeros satisfying (1). There are absolute constants as
follows. Set
$
                   J=L+log(n+2), quad r=e^(-C_1 J)
$
with $C_1$ sufficiently large. At each counted zero choose
a largest two-row, two-column minor in modulus and solve
these two equations for the corresponding two coordinates
$y$ as functions $y(t)$ of the third displacement $t$,
using the zero as origin of coordinates. Put
$
              Gamma(t)=x+(t,y(t)), quad
                    u(t)=F_(k)(Gamma(t)),
$
in this ordering, where $k$ is the remaining equation.

These charts are holomorphic on $abs(t)<=128r$, with
bounds $exp(O(J))$. Indeed the selected minor has size
at least $c exp(-2L)$ by the exterior square, and derivatives
through order two are bounded by $exp(O(J))$ on a complex
ball of radius $exp(-O(J))$ by (1). The contraction on
page five gives a transverse box $norm(y)<=a$ of radius
$a=exp(-O(J))$, with $norm(y(t))<=a/4$, after choosing
$C_1$ sufficiently large. The contraction estimate gives
throughout the real box
$
           norm(y-y(t))<=exp(O(J)) norm(F(x+(t,y))).
                                                               quad (20)
$
All boxes avoid the sites, and the field and its first
derivatives have the same size bounds there. We can
take larger boxes for those derivative estimates by a
fixed factor. This step uses none of the incidence
assumptions.

#pagebreak()
= Paying only for deep scalar flatness

For every $T>=J$ at most
$
                        C n^C T^2                           quad (21)
$
points can satisfy
$
                     sup_([-r,r]) abs(u)>=e^(-T).
$
To prove this suppose the supremum is attained at $t_0$.
Jensen's estimate centered at $t_0$, using radii $4r,8r$
and the holomorphic bound on page forty-one, gives at
most $C T$ scalar zeros on $[-2r,2r]$.

Each of $[r,2r]$ and $[-2r,-r]$ contains a point with
$abs(u)>=e^(-C T)$. For example truncate the Taylor series
at the origin at degree $m=ceil(C_2 T)$. The error through
$2r$ is at most $C exp(O(J)) 64^(-m)$. Interpolation from
$m+1$ equispaced points on either interval to $t_0$
costs at most
$
               frac((6m)^m,m!)<=(6e)^m .
$
Thus the assertion follows for large enough $C_2$.
Between the two points and on the transverse ball the
boundary field has norm at least $e^(-C T)$, by (20).
Indeed on the ends use also the field derivative bound
to compare its last component to $u$. On the lateral
boundary the transverse displacement is at least $3a/4$.

Apply #lp at $tau'=e^(-C_3 T)$ with large absolute $C_3$.
The normalization divisor there is the nearest-site
distance times $sum_i abs(q_i)/norm(x-p_i)^3$, evaluated
at the current point, and is bounded above by $exp(O(J))$
in the box. Thus the component of the normalized small
field containing the zero stays within this box, and has
at most $C T$ zeros. There are at most $C n^C T$ such
components in space. This proves (21), without needing
the various boxes to be disjoint.

#pagebreak()
= A concrete exceptional set

For some absolute $C_4,C_5$ take $T=B^(C_4)$.
Except for at most $B^(C_5)$ isolated zeros satisfying
(1), both of the following must hold.

+ The remaining scalar satisfies
  $sup_([-r,r]) abs(u)<e^(-T)$.
+ The image $Gamma([-r,r])$ has Hausdorff distance
  greater than $e^(-T)$ from *every* degree at most $d$
  rational arc.

Indeed (21) gives the first assertion. If the second
fails at a point satisfying the first, its approximating
arc lies within $e^(-T)$ of the graph and vice versa.
It therefore comes within $e^(-T)$ of the root, has
diameter at least $r$ and has field at most
$exp(O(J)-T)$ by the derivative estimate. Apply (2)
with $L$ increased to $C_1 J$, increasing $C_4$ first
as necessary. This substitution increases the size
parameter $B$ by at most a polynomial factor. The
bound concerns the union over all approximants.

It would suffice in this regime to show that at most
polynomially many of the scalar-flat graphs have the
second property for some polynomial degree budget, with
$L$ polynomial in $n$. A uniform approximation statement
at this precision does not follow from an ordinary Taylor
estimate. The holomorphic disk only guarantees an error
on the scale $exp(O(J)-c d)$ by degree $d$, whereas the
required logarithmic precision can be a much higher
power of $d$. Exact critical curves of nonconic type,
in particular the mirror alternative in #cl, also warn
against assuming rationality from one remaining small
equation.

No estimate here controls those exceptions, points of
very small second singular value, or loss of the basic
site and strength margins. These are distinct from
degeneracies of the rational parametrizations, which
were allowed without restrictions.
