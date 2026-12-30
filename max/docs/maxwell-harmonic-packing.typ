#set document(title: "One-dimensional packing at every scale of a harmonic gradient")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.67em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let grad = math.nabla
#let im = math.op("Im")
#let re = math.op("Re")
#let area = math.cal("H")
#let ind = math.bb("1")
#let HP = link("maxwell-harmonic-planes.typ")[the harmonic plane estimate]
#let old = link("maxwell-critical-packing.typ")[the scale estimate]
#let res = link("maxwell-residue-packing.typ")[the projected moment argument]
#let dbl = link("../proofs/Max/Hypotheses/PolyMax/Angular.lean")[#raw("Angular.field_doubling")]
#let fg = link("https://arxiv.org/pdf/2612.11442#page=3")[Foster, Greilhuber, Jiang and Wang, Theorem 1.2]
#let nv = link("https://arxiv.org/abs/1403.4176")[Naber and Valtorta]

= Packing at every scale of a harmonic gradient

Let $u$ be a nonconstant real harmonic function on
$B_2=B(0,2) subset RR^3$ with bounded gradient $G=grad u$.
Write
$
 M(x,r)=sup_(B(x,r)) norm(G), quad
 K=1+log frac(M(0,2),M(0,1)).
$
*Theorem.* Let $B(x,r_x)$ be any pairwise disjoint open
balls with $x in B_(1/4)$ and $0<r_x<=1/8$. Assume
$
             norm(G(x)) <= exp(-C_0 K^7) M(x,r_x) . quad (1)
$
For sufficiently large absolute $C_0$ we have
$
                      sum_x r_x <= C K^16 . quad (2)
$
In particular this applies at all critical points. The
radii may be very different and there is no factor depending
on their minimum. All constants here are absolute.

*Signed Coulomb consequence.* At $n$ distinct sites $p_i$ in
three dimensions with arbitrary nonzero signed strengths $q_i$
write $d_i=norm(x-p_i)$ and $d=min_i d_i$. For pairwise
disjoint balls about any off-site equilibria with
$0<r_x<=d/2$ we obtain
$
   sum_x r_x sqrt(frac(abs(sum_i q_i/d_i^3),sum_i abs(q_i)/d_i))
                                 <= C n^17 . quad (3)
$
No isolation, separation margin or strength ratio bound
is required. This is the first power of the effective
radius ratio in #res. The quantity under the square root
can be zero.

These are paper proofs. The powers of the frequency and
site count are upper bounds we can give explicitly.

#pagebreak()
= What is being estimated

The distinction between length and packing is important.
A finite set has zero length but its separated points can
occupy many balls. For the critical set, #fg give the sharp
bound of order $K^2$ on its one-dimensional Hausdorff
measure, even weighting by the square of the order of the
gradient. For quantitative neighborhoods see also the
Minkowski estimates of #nv, with exponential dependence
on frequency. Here the scale test is explicitly (1).

For equal radii $r$, #old gives
$
                   C K^2 r^(-1) log^2(2/r)
$
for the number of balls centered at critical points. We
give a different proof which trades powers of $K$ for the
removal of the small-scale logarithm. In fact we bound
the *sum* over all scales in (2), even under the residual
condition (1). The example
$
              u(x,y,z)=exp(m x)(cos(m y)+cos(m z))
$
from that note shows that at least a quadratic dependence
on $K$ is necessary. Here $K$ is comparable to $m$ for
large positive integers $m$. Taking $m y$ and $m z$ to
be integer multiples of $pi$ of opposite parity gives
order $m^2$ disjoint critical lines meeting $B_(1/8)$.
One can fit balls of radii $c/m$ with total sum bounded
below by an absolute positive constant on each such line,
all disjoint.

The method is to put a complex curve close to many of the
centers at once. On that curve we measure projections onto
*real intervals* of three complex coordinate lines. The
next argument pays for balls at every scale from the same
measure. It does not require real arcs of the curve to
pass through the balls.

#pagebreak()
= Projected real intervals

Let $Y$ be a smooth complex curve, possibly disconnected,
relatively closed in an open subset of $CC^3$. Let $a_1,a_2,a_3$
be real unit vectors such that
$
        frac(1,2) norm(y)<=sum_j abs(a_j dot y)<=3 norm(y)
                                  quad (y in RR^3).
$
Use bilinear dot products for complex coordinates and
Hermitian norms for sizes. On $Y$ take the function and
the positive measure
$
     phi(z)=sum_j abs(im(a_j dot z)), quad mu=Delta_Y phi .
$
The Laplacian includes the area element in local conformal
coordinates, with $Delta log abs(zeta)=2 pi delta_0$.

On a sheet where $t=a_j dot z$ is a coordinate, the
contribution to $mu$ is twice length on the real axis
in the $t$-plane, pulled back to that sheet. Indeed
$Delta abs(im t)$ equals twice this length, by integration
by parts. A component with constant $t$ contributes
nothing for that index. The remaining critical points
of $t$ are discrete and give no atoms. This follows
also by using $t=t_0+zeta^k$ near a critical point. The
derivative of the absolute imaginary part stays bounded,
so the boundary error in integrating by parts on a disk
of radius $epsilon$ tends to zero with $epsilon$.

Consequently, suppose for each $j$ almost every real
fiber has at most $V$ points on the nonconstant components.
On any complex ball of radius $s$ we then have
$
                         mu(B)<=12 V s . quad (4)
$
It suffices that the valence bound hold inside that ball.
Indeed the relevant real interval has length at most $2s$
and integration on the local sheets counts the preimages.
One can partition into countably many Borel pieces inside
injective coordinate charts.

#pagebreak()
= A lower bound near a real center

Suppose $x$ is real and the closed complex ball of radius
$r$ about $x$ lies in the open set. If $Y$ comes within
$r/200$ of $x$, then
$
                     mu(B(x,r))>=c r . quad (5)
$
This bound does not use any valence estimate.

Fix $p in Y$ with $norm(p-x)<=r/50$. Put $s=r/2$ and
consider the part of $Y$ inside $B(p,s)$. On this part
use the function
$
 H(z)=phi(z)+frac(1,2pi) integral_(Y ∩ B(x,r))
                    log frac(2r,norm(z-w)) dif mu(w).
$
It is continuous and superharmonic. Indeed
$log norm(z-w)$ is subharmonic in a holomorphic coordinate
of $Y$, with a logarithmic singularity of mass $2pi$ at
$z=w$. Away from that point this follows by Cauchy–Schwarz
after differentiating the log norm. The omitted part of
its Laplacian is nonnegative. Thus in distributions
$Delta_Y H<=mu-mu=0$ on the indicated part.

For details of continuity, on compact subsets of $Y$ the
measure of every sufficiently small ambient ball of radius
$t$ is $O_(Y)(t)$. Cover by finitely many charts as on page
three, using the local finite degrees of nonconstant
coordinates, and apply (4) separately in each. The bound
holds for the restricted measure since $Y$ is relatively
closed and the closed ball lies in the open set. Summing
over dyadic distances gives uniform integrability of the
logarithm at its pole and justifies distributional integration.
The superharmonic comparison follows by ordinary disk
mollification in local coordinates.

We use the potential integral instead of a Green function
to avoid assumptions on the boundary of the curve inside
the ball.

#pagebreak()
= Averaging the pole

On the boundary $norm(z-p)=s$ the logarithmic term is
nonnegative. There
$
 H(z) >= phi(z) >= frac(norm(im(z-p))^2,2s)-r/100
$
by the real frame inequality and $norm(p-x)<=r/50$.
The function
$
 h(z)=frac(1,2s) (norm(im(z-p))^2
                         -frac(1,2)norm(z-p)^2+s^2/2)-r/100
$
is harmonic on $Y$ and equals this lower bound on that
boundary. Indeed the difference of squares involving $z$
is the real part of a holomorphic quadratic. By comparison,
$H(p)>=h(p)=s/4-r/100$, whereas $phi(p)<=3r/50$.
Every component under consideration meets the boundary
in its closure, since a compact complex curve in affine
space is impossible by the maximum principle. We get
$
   integral_(Y ∩ B(x,r)) log frac(2r,norm(p-w)) dif mu(w)
                                  >=c r .
$

A point $p$ as above exists on every sphere about $x$
of radius $t in [r/100,r/50]$. Use the connected component
through the point within $r/200$ and the same maximum
principle. For each such $t$, replace the integrand by the
larger function
$
                        log frac(2r,abs(t-norm(w-x))).
$
This removes the choice of $p$. Its average over $t$ in
the indicated interval is bounded by an absolute constant
for every $w in B(x,r)$, by scaling and integrability of
the logarithm. Tonelli's theorem now proves (5).

In particular disjoint real balls give disjoint complex
balls, and if each is visited to this accuracy, their
radii sum to at most $C$ times the measure of their union.
This last conclusion is what allows different radii.

#pagebreak()
= Growth on interior balls

Normalize $M(0,2)=1$. We recall two estimates for
$x in B_(1/4)$ and $0<R<=1/8$,
$
 M(x,2R) &<= exp(C K) M(x,R), \
 M(x,R) &>= exp(-C K log(2/R)). quad (6)
$
Let $A(s)$ be the root mean square of $G$ on $B(x,s)$.
Its logarithm is convex as a function of $log s$ because
$A(s)^2$ is a sum of nonnegative multiples of $s^(2j)$
by orthogonality of homogeneous harmonic layers. This holds
for $s<7/4$. We have $A(3/2)<=1$ and
$A(11/8)>=c exp(1-K)$, by taking means of $G$ on balls
of radius $1/16$ about points of $B_1$. Thus all earlier
secant slopes are at most $C K$. Use $A(s)<=M(x,s)$ and
$M(x,s)<=C A(2s)$ by the mean value property. This proves
(6), which also gives a comparison on any fixed smaller
ratio of radii.

In variables $y$ at such a center and scale write
$
        T(y)=frac(G(x+R y),M(x,R))=sum_(j>=0) T_(j)(y)
$
for its homogeneous expansion. Each $T_j$ is the gradient
of a real harmonic form of degree $j+1$. It has an entire
polynomial extension and
$
             sup_(norm(y)<=2) norm(T_(j)(y))<=exp(C K+C j)
                                                        quad (7)
$
on the complex ball. Indeed on the real unit ball the
normalized gradient is bounded by one. The Poisson kernel
on its boundary extends holomorphically to a fixed complex
ball about zero with a uniform bound. In the kernel
$(1-y dot y)(1-2y dot w+y dot y)^(-3/2)$ for a unit vector
$w$ use, for instance, $norm(y)<=1/4$. Apply Cauchy along
complex lines. In fact this proves (7) with an absolute
constant in place of $C K$.

#pagebreak()
= One dominant form at a selected scale

All constants in what follows are absolute. Put
$A_j=sup_(norm(y)=1,y in RR^3) norm(T_(j)(y))$.
By (6), $T$ has size at least $exp(-C K)$ somewhere on
the real ball of radius $1/64$. The tail of (7) there
is bounded by a geometric series with ratio $1/16$,
using the explicit Cauchy radius $1/4$. Thus for
$D=ceil(C_1 K)$ with $C_1$ sufficiently large,
$
                 max_(0<=j<=D) A_j >= exp(-C K) .
$
Suppose $norm(T(0))<=exp(-C_0 K^7)$. We take $C_0$ large
enough that the maximum can be taken over $1<=j<=D$.

Let $B=C_2 K^5$ with $C_2$ to be chosen large. There are
$4B<=t<=C_3 K B$ and $1<=k<=D$ with
$
 lambda=exp(-t), quad W=A_k lambda^k >= exp(-C_4 K^7), \
        A_j lambda^j <= exp(-2B) W
                   quad (1<=j<=D, j!=k).
$
Indeed take the upper envelope of $log A_j-j t$ for nonzero
entries with $1<=j<=D$. At most $D$ intervals are needed.
One of length at least $4B$ exists for $C_3$ sufficiently
large. At its midpoint every other line is lower by at
least $2B$, since the slopes are distinct integers.
The lower bound for $W$ follows by retaining a largest
$A_j$ in the envelope comparison.

It follows on the complex ball of radius two that
$
     norm(T(lambda y)/W-P(y))<=exp(-B), quad
                       P=T_k/A_k . quad (8)
$
For terms through $D$ use
$norm(T_(j)(y))<=exp(C(j+1))A_j$ by real cube interpolation
as on page three of #HP. For the tail divide (7) by
$W>=exp(-C K) lambda^D$ after scaling. Sum the geometric
series. The constant term is negligible by taking $C_0$
last.

#pagebreak()
= Random real projections

The form $P$ in (8) is a homogeneous gradient of degree
$k$, normalized to maximum norm one on the real sphere.
Use a random real matrix $B_0$ with two rows and three
columns, entries independently uniform on $[-1,1]$.
Independently take three pairs $l_j,m_j$ of real vectors
in $RR^3$. For pair $j$ choose them uniformly in small
fixed coordinate cubes about the two different standard
basis vectors perpendicular to the $j$th axis. Let $a_j$
be a real unit normal to this pair, close to that axis.
Take cubes so small that the frame inequality on page
three always holds, and that the maps
$(u,v) mapsto u l_j+v m_j$ have both singular values
between $1/2$ and two.

With probability at least $9/10$, for each $j$ we have
$
   norm(B_0 P(y))>=exp(-C_5 K^5)
       quad (norm(y)=1, y in CC^3, a_j dot y=0). quad (9)
$
To see this, form the binary resultant of the two
components of $B_0 P(u l+v m)$ for one pair. This is a
real polynomial in twelve parameters of degree $O(k^2)$
by the Sylvester determinant. At some $l,m$ and rows of
$B_0$ in $[-1,1]^3$ it has modulus at least
$exp(-C(k+1)^5)$. Indeed, take the plane and the two
directions on page nine of #HP, and the same two directions
as rows. The potential form normalized to maximum absolute
value one has gradient of size at most $exp(C(k+1))$
on the sphere. Dividing the gradient by that maximum
therefore costs at most $exp(C(k+1)^2)$ on the resultant.
The size of the resultant in that argument is exactly
the bound needed here.

#pagebreak()
= From one frame to most frames

For a polynomial of degree $d$ on a fixed rectangular box,
its maximum over any fixed larger box is bounded by
$exp(C(d+1))$ times its supremum on a measurable set of
fixed positive relative measure in the first box. Here the
dimension is fixed and $C$ may depend on the boxes and
relative measure. Indeed in one variable choose $d+1$ points
of the set with spacing at least $c/(d+1)$ by greedy
deletion. Lagrange interpolation gives the estimate using
the factorials in the product denominators. In several
variables, by Fubini a fixed fraction of slices in the last
variable have a fixed positive relative measure. Apply the
one-variable result on those slices and induct in the
remaining variables.

Apply this argument to the resultant on page eight with
relative measure $1/40$. The probability of a value smaller
than $exp(-C' K^5)$ in modulus is at most $1/40$, taking
$C'$ large enough. The Sylvester matrix now has inverse
entries at most $exp(C K^5)$ by cofactors and the coefficient
bounds for $P$. Thus every binary monomial of degree $2k-1$
can be written with these coefficient bounds as a combination
of the two components. For a unit vector in the plane,
one of the two plane coordinates has modulus at least
$1/3$. Evaluating the corresponding pure power proves
(9), after summing failure probabilities over the three
planes.

Only the constants in (6), the choice of $D$ and the
geometry of the frame enter $C_5$. We may thus take $C_2$
on page seven much larger than $C_5$ and the constants
in the coefficient bounds. Then choose $C_4$ and finally
$C_0$. These choices will be fixed throughout the proof.

#pagebreak()
= A curve with bounded nearby fibers

At a selected center and scale call the frame good if
(9) holds. Take any holomorphic vector $G'$ on the region
under consideration with
$
 sup_(norm(z-x)<=2R lambda) norm(G'(z)-G(z))
                <=exp(-B) W M(x,R) . quad (10)
$
Here $G$ uses the local complex extension. Consider the
curve given by $B_0 G'=0$, assuming zero is a regular value.
We may always arrange regularity by a generic tiny constant
perturbation when $B_0$ has rank two, by Sard's theorem.

For a good frame this curve has a point within $R/200$
of $x$. Moreover put
$
              rho=exp(-C_6 K^6)
$
for a sufficiently large absolute $C_6$. For each $j$ the
transverse intersections in $B(x,10 R rho)$ with any
complex plane
$
                 a_j dot (z-x)=w
$
number at most $k^2$. Indeed write $z=x+R lambda(y+s a_j)$
where $a_j dot y=0$ and $s=w/(R lambda)$. A plane reaching
the ball has $abs(s)<=10 rho/lambda<=exp(-B)$. On
$norm(y)=1$,
$
  frac(B_0 G'(z),W M(x,R))
$
differs from $B_0 P(y)$ by at most $exp(-B+C K)$, using
(8), (10) and the derivative bound for $P$ on $norm(y)<=2$
from its coefficients. By (9) the linear homotopy avoids
zero on this boundary.

On the unit disk of the complex plane of dimension two
this boundary comparison gives degree $k^2$, as detailed
next. It gives existence when $s=0$ and the bound on
transverse intersections since all points in $B(x,10 R rho)$
have $norm(y)<1$.

#pagebreak()
= The degree facts

For two binary homogeneous forms of degree $k>=1$ with no
common projective zero, the Brouwer degree of the pair at
zero on a ball centered at the origin of $CC^2$ is $k^2$.
Indeed their ratio is a map of projective lines of degree
$k$. A general target direction has $k$ distinct simple
preimages, by the fundamental theorem of algebra and the
finite critical values of a nonconstant rational function.
Each yields $k$ distinct simple solutions by radial scaling
for a small nonzero target in that direction. The solutions
are simple in the angular and radial coordinates and lie
in the ball by homogeneity and the positive minimum of the
norm on the sphere. The real local degree at a regular
point is one by complex orientation.

Brouwer degree is invariant under the boundary homotopy
on page ten. A nonzero degree forces a preimage and bounds
the number of regular preimages from above for these
holomorphic maps of equal complex dimensions with positive
degree. Indeed any finite set of regular preimages persists
at nearby regular values, where the degree counts the
whole fiber. Regular values are dense by Sard's theorem.
This suffices even if the central value is singular.
Transversality for the restricted map here is exactly the
projection having nonzero derivative on the smooth curve.

We will also use the bound $D'^2$ on regular affine
intersections of two polynomials in two complex variables
of degrees at most $D'>=1$. It follows from the same argument.
Perturb the leading degree-$D'$ forms slightly to have no
common projective zero, possible by the nonzero resultant
polynomial. Any chosen finite set of regular intersections
persists on perturbation. On sufficiently large spheres
the leading parts dominate the lower terms, so the degree
argument applies on a large ball.

Thus for a smooth curve in $CC^3$ cut out by two polynomials
of degrees at most $D'$ with independent derivatives, we can
use $V=D'^2$ in (4). Critical values on nonconstant curve
components form a countable set, also for page ten.

#pagebreak()
= All radii above a fixed cutoff

We may work with finite collections of balls, then take
the supremum of the sums. Use the cutoff
$
                         r_0=rho/8 .
$
First take $r_x>=r_0$. Use pages six to nine at every
center with $R=r_x$. A single frame including $B_0$ is
good at centers carrying at least half the sum of radii,
by expectation. We take it to have row rank two, an
almost sure condition.

There is one polynomial vector $G'$ of degree at most
$C K^7$ satisfying (10) simultaneously at these centers.
In fact $G$ itself extends with uniformly bounded norm to
the complex ball of radius $1/2$ about zero by the Poisson
kernel on the real sphere of radius $3/2$. The kernel
denominator stays away from zero since $2/3+1/9<1$ in
the relative coordinates. These extensions coincide with
the local ones on the small testing balls by uniqueness.
Taylor truncation about zero at degree $D'$ therefore has
error $O((3/4)^(D'))$ on $norm(z)<=3/8$. This contains
the balls in (10), whose tolerances are at least
$
 exp(-C K^7)
$
by (6), the bound for $W$ and $R>=r_0$.
Use $D'=ceil(C K^7)$ with a sufficiently large constant,
allowing room for a generic constant perturbation of the
polynomial as on page ten.

For $Y={z:B_0 G'(z)=0}$, apply (5) in each good ball.
The sum of the radii of these disjoint balls is at most
$C mu(B_(1/2))$. By page eleven and (4), the total for
the original collection at these scales is therefore
$
                     sum_(r_x>=r_0) r_x <= C K^14 . quad (11)
$
The cutoff keeps the single polynomial affordable in terms
of $K$. Truncating directly at the finest scale could cost
an arbitrarily high degree.

#pagebreak()
= The smaller radii

Among the remaining centers choose a maximal subset
separated by at least $2 r_0$. Its cardinality is at most
$C K^14/r_0$. Indeed apply (11) to the selected centers
with radii *enlarged* to $r_0$. Condition (1) still holds
since the maximum increases. Assign every remaining ball
to one of the selected centers $x_*$ at distance at most
$2r_0$.

In one group require goodness at $x_*$ with $R=1/8$, as
well as at each member with its own $R=r_x$. Here again
the larger scale at $x_*$ meets the smallness assumption.
Each member has probability at least $4/5$ of both its
own and the common test passing, by the union bound.
Thus there is one frame passing the common test and good
for at least half the sum of the group radii. We may
again require the matrix to have rank two.

Use $G'$ equal to $G$ plus a generic constant small enough
to satisfy (10) for the common test and all member tests.
This uses only finitely many positive tolerances. Work on
the complex ball of radius $1/2$ as on page twelve.
All member balls lie in $B(x_*,3 r_0)$.
Page ten for the common test now gives valence at most
$C K^2$ for the three projections on that region, since
$10R rho=10r_0$. For the individual good members there
is a complex curve point as required in (5). Apply
(4) and (5) on the common curve to get
$
                 sum_"group" r_x <= C K^2 r_0 .
$
The number of groups times this cost is at most $C K^16$.
Combining with (11) proves (2).

At no point does the selected plane need to work for
all tests at once. The expectation is taken over the
*paired* events within each group.

#pagebreak()
= Small values and absolute scales

Write $Z_r$ for the points in $B_(1/4)$ satisfying (1)
at radius $r$, with $0<r<=1/8$. By (2) the $r$-neighborhood
of $Z_r$ has volume at most
$
                         C K^16 r^2 . quad (12)
$
Indeed use a maximal disjoint family with radius $r$
and cover by triple radii. This gives the same assertion
for the critical set. By (6), (12) also holds for the
$r$-neighborhood of the sublevel
$
  norm(G(x))<= exp(-C_7 K^7) r^(C_7 K) M(0,2)
$
inside $B_(1/4)$ for sufficiently large $C_7$.
The scale-relative version (1) can include more points.

One can also use (2) for balls about real points $x$ where
the complex extension of $G$ has a zero within
$exp(-C_8 K^7)r_x$ of $x$, with $C_8$ sufficiently large.
Indeed the normalized field at scale $r_x$ is bounded
on the fixed complex ball on page six, so the derivative
bound on a smaller ball gives (1).

For comparison with order-weighted estimates, the
vanishing order of $G$ at any critical point in this
region is at most $C K$ by page seven. Thus (2) immediately
allows weighting each radius at a critical point by the
square of that order at the expense of another $K^2$.
The proof has not optimized this dependence or the power
in the residual threshold. In particular it leaves open
whether the sharp quadratic power from the Hausdorff
measure estimate suffices in (2) at exact critical points.

Next we specialize to the signed electrostatic field,
where a change of spatial scale is needed near each site.

#pagebreak()
= A clearance band for the full field

Let $p_i,q_i,d_i,d$ be as on page one, and let $F$ be
the negative gradient of the potential $sum_i q_i/d_i$.
On a ball of radius $s<=d(z)/4$ the checked estimate #dbl
gives
$
       sup_(B(z,2s)) norm(F)
           <=2^(132n) sup_(B(z,s)) norm(F).
$
The smaller supremum is positive by analyticity on the
connected complement of the sites and blowup at a site.
Consequently (2) applies with $K<= C n$ on rescaling.
In particular, for any ball $B(z,s/4)$ and disjoint selected
balls with centers there and $r_x<=s/8$, it gives
$
                      sum_x r_x <= C n^16 s . quad (13)
$
Here the centers can even satisfy
$
       norm(F(x))<= exp(-C_9 n^7) sup_(B(x,r_x)) norm(F)
$
instead of being equilibria. Choose $C_9$ large enough.

In a clearance band $a<=d(x)<2a$, within any region of
diameter at most $8a$, for radii $r_x<=d(x)/2$ we get
$
                  sum_x frac(r_x,d(x)) <= C n^16 . quad (14)
$
Cover the centers by a bounded number of balls of radius
$a/16$ centered at points of the group by maximal separation
and volume comparison. On each take $s=a/4$ and shrink
radii by a factor $32$. At exact zeros this suffices.
For the stated residual version one can use the field
doubling estimate a bounded number of times to absorb the
shrinkage by increasing $C_9$, since $r_x/2<=d(x)/4$.
This proves (14).

Over a whole band the cost is at most $C n^17$, since
each such center is within $2a$ of some site. There is no
bound here on the number of clearance bands.

#pagebreak()
= An effective length for all signs

We give the summation for (3), recalling the geometric
grouping in (11) of #res. Fix a nearest site $p$ to $x$
and put
$
 B=sum_i abs(q_i)/d_i, quad A=sum_i q_i/d_i^3, quad
 sigma=d sqrt(abs(A)/B)<=1 .
$
At equilibrium
$
                  A(x-p)=sum_i q_i (p_i-p)/d_i^3 .
$
Thus if $sigma>=eta>0$ some other site $v$ has
$
              eta^2 d<=norm(v-p)<=4d/eta^2 . quad (15)
$
Indeed $sigma^2$ is at most a weighted average with weights
$abs(q_i)/(d_i B)$ of $d norm(p_i-p)/d_i^2$.
Use $d_i>=d$ and $2d_i>=norm(p_i-p)$ for the lower and
upper constraints on the chosen distance.

For integer $k$ form nested nets $P_k$ on the site set.
Start with all sites sufficiently far down, and take
a maximal subset of the preceding net with separation
strictly greater than $2^k$. Every site is within strictly
less than $2 dot 2^k$ of the new net by the geometric sum.
In the band $s=2^k<=d<2s$, assign $x$ to a representative
$u in P_k$ within $2s$ of $p$. Each group $(k,u)$ has
diameter at most $8s$.

We will count the nonempty groups for $sigma>=eta$ by
$
                     C n log(2/eta) .
$
All that is needed is the site pair in (15). Hence the
same argument works with $sigma$ replaced by the geometric
quantity
$
     max_(v!=p) min(1,sqrt(norm(v-p)/d),2 sqrt(d/norm(v-p)))
$
over the other sites, using zero for the empty maximum.
This replacement also works at the residual centers of
page fifteen.

#pagebreak()
= Counting groups and summing

For $u in P_k$, let $l(k,u)$ be the smallest site distance
from $u$ strictly greater than $2^k$, ignoring missing
values. For each integer $j>=0$, at most $10(n-1)$ pairs
$(k,u)$ have
$
                      2^(k+j)<=l(k,u)<2^(k+j+1).
$
Indeed put $h=k+j$. Project $u$ and a minimizing site
to $P_(h-2)$ with moves below $2^(h-1)$. The images
are distinct, at distance below $3 dot 2^h$. The first
images at a given scale are all distinct, since any two
originals with the same image would be closer than $2^h$
and hence within $2^k$ by the defining gap. Each image either
disappears by level $h+3$ or has a neighbor that disappears.
Such a neighbor serves at most one survivor by separation.
This costs at most $2 abs(P_(h-2) without P_(h+3))$.
Each disappearance is counted five times in summation.

If either $p$ or $v$ of (15) lies farther than $s$ from
$u$, then $l(k,u)<=10s/eta^2$. The estimate just proved
suffices. Otherwise project these two sites to $P_(k-J)$
with $J=ceil(log_(2)(8/eta^2))$. The images are distinct
and within $2s$ of $u$. At least one disappears by level
$k+3$. Each such image can serve only boundedly many
representatives at that level $k$ by packing. Summing these
disappearances costs $O(n(J+3))$, as required.

Apply (14) separately to these groups in the ranges
$2^(-j-1)<sigma<=2^(-j)$, $j>=0$. The resulting cost in
(3) is bounded by
$
          C n^17 sum_(j>=0) (1+j) 2^(-j)<=C' n^17 .
$
This proves (3). The argument works first for finite
selections, hence for arbitrary disjoint families.

#pagebreak()
= What the weight leaves open

Formula (3) is a first-power estimate in the effective
length $L(x)=sqrt(B/abs(A))$, using infinite length when
$A=0$. In particular it imposes
$
          sharp {x:r_x>=t L(x)} <= C n^17/t
                       quad (t>0)
$
for finite $L(x)$, and controls the sum over arbitrary
smaller positive ratios as well. The stronger dependence
on $n$ for larger powers of the ratio in #res and #old
can be preferable away from very small ratios.

A clearance-only analogue without restricting the scale
is false for general critical sets. Put positive unit charges
at $plus.minus e_1$ and negative unit charges at $plus.minus e_2$.
Every point of the third axis off the origin is an equilibrium
with $A=0$. The points $2^j e_3$ for $j>=1$ and radii
$2^(j-2)$ have ratios $r_x/d(x)$ bounded below and the
balls are disjoint. This example tests nonisolated roots.

In particular a finite selection of at least $2^(alpha n)$
equilibria with positive effective ratios, for fixed
$alpha>0$, must pay for very small radii. For disjoint
balls about such points, at least half the ratios are at
most $2 C n^17 2^(-alpha n)$. On any one clearance band
the corresponding statement holds for ordinary clearance
ratios by page fifteen, including when $A=0$. These are
necessary concentration conditions. They place no lower
bound on the radii available at isolated roots and give
no unconditional subexponential estimate for their number.
