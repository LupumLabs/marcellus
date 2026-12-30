#set document(title: "The dimension one threshold for projected positive residues")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let tp = link("maxwell-thin-pressure.typ")[thin count theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let eps = math.epsilon
#let grad = math.nabla
#let divg = math.op("div")
#let dist = math.op("dist")
#let ii = math.upright("i")

= The dimension one threshold

The #tp uses normalized logarithms of
meromorphic functions of one variable.
Positive residues in a disk prevent the
negative part of the limiting Laplacian
from charging sets of dimension below
one half. On a regular curve the threshold
there is one.

Here we prove the threshold *one* for
arbitrary sets. We use the maximum
principle on simple closed curves, a
bound on the curvature integral for the
levels of a smoothed potential and an
entropy estimate for its Laplacian.
This is a paper argument.

For the application take at most $n$ points
$a_i$ in the real unit ball in dimension
three with positive weights $w_i$ of sum
one. We give a condition ensuring there
are integers $1<=k=o(n)$ with
$
  sup_(z dot z=0,norm(z)=1)
    abs(sum_i w_i (z dot a_i)^k)>=exp(-o(n log n)).          quad (1)
$
The product is complex bilinear and the
norm Hermitian. For example, in a fixed
compact annulus away from zero the
normalized counts may approach arbitrary
distributions on compact sets of Hausdorff
dimension below one, at arbitrary rates.
The points need no separation and the
weights need no individual lower bounds.

#pagebreak()
= The moment theorem

Assume $n^(-A)<=norm(a_i)<=1$ for fixed
$A>=1$. For every $epsilon>0$ suppose a
bounded number of bands $[b,2b]$ cover
the radii of all but $epsilon n$ labels.
The bands can vary with $n$.

*Theorem.* We have (1) under the following
condition. For every choice $n^(-A)<=r_n<=1$
and subsequential limit
$
  nu=lim frac(1,n) sum_i delta_(a_i/r_n)
             quad "on " {y:1/3<norm(y)<3},                  quad (2)
$
require $nu=sigma+tau$ with nonnegative
parts as follows. Use convergence on
continuous compactly supported tests.

+ The measure $tau$ is carried by a
  countable union of Borel sets of
  Hausdorff dimension strictly below one.
+ For the restriction of $sigma$ to each
  compact subannulus and the ordinary
  half-open dyadic cubes $C$ of side
  $h arrow.b 0$, require
  $
         (sum_C sigma(C)^3)^(1/3)=o(h).                     quad (3)
  $

The restrictions and splitting are on
*counts*, independently of the weights.
For instance a ball bound $O(h^d)$ with
$d>3/2$ gives (3), by taking two powers
out of the sum. One can allow $O(h^(3/2))$
if also $sigma(B(x,h))=o(h^(3/2))$ at
$sigma$-almost every center. Integrate
the square of the mass of the cell
containing $x$ against $sigma$ and apply
dominated convergence.

The final page gives the application to
the #sl.

#pagebreak()
= Local planar statement

Work in an open planar disk. Suppose
$
 u(z)=h(z)+integral log abs(z-a) dif(lambda-mu)(a)            quad (4)
$
on every relatively compact subdisk,
where $h$ is harmonic and the
two measures are finite nonnegative
mutually singular measures on a compact
set. Thus $lambda-mu=Delta u/(2 pi)$
locally. Use $L^1$ representatives.

For any smooth simple closed curve $Gamma$
with nonvanishing tangent inside the disk,
consider its parallel curves $Gamma_t$
at signed distances $t$ near zero, using
either orientation for distance. Write
$D_t$ for the bounded interior. Require
$
         "ess sup"_(D_t) u<=max_(Gamma_t) u                  quad (5)
$
for almost every sufficiently small $t$,
separately for each curve. The right side
uses the continuous trace described next.
In particular this gives the circle
condition of the #tp for almost every
radius at each fixed center, by countably
many neighborhoods of radii.

*Planar theorem.* Under (4) and (5), $mu$
gives zero mass to every Borel set of
Hausdorff dimension below one.

The condition (5) is available in the
meromorphic argument, including when
several positive residues coalesce on
projection. We first check the trace
passages. We will then prove an entropy
estimate for the entire superharmonic
functions arising under dilation near
the negative measure in (4).

#pagebreak()
= Curved contours

Take the centers $a$ in (4) and let $d(a)$
denote signed distance to $Gamma$. Smooth
parallel curves exist on a fixed small
interval by the tubular neighborhood of
a compact smooth curve. Signed distance
is Lipschitz with constant one, since a
segment crossing sides must meet $Gamma$.

Truncating the log at distance $delta$
makes an error on $Gamma_t$ at most
$
     integral log^+ frac(delta,abs(t-d(a))) dif(lambda+mu)(a).
$
Its integral in $t$ is at most
$2 delta (lambda+mu)(CC)$. This proves
uniform approximation on almost every
parallel curve by monotone convergence
of the error bound down to zero. It gives
the continuous trace and ensures consistency
of representatives by Fubini in normal
coordinates.

As on page five of the #tp, weak convergence
of the measures with bounded masses and
common compact support, and locally uniform
convergence of the harmonic terms, give
local $L^1$ convergence and uniform
convergence on almost every such curve
along a further subsequence. Indeed for
fixed truncation the convergence is
uniform on compact sets, and the integrated
error bound tends to zero. This applies
also before cancelling common parts of
the two measures. The convergence implies
passage of (5) from approximating functions
when that inequality holds on almost every
parallel curve in the interval. It suffices
to have an error tending to zero on the
right and exceptions of area tending to
zero inside, with a common interval of
offsets.

#pagebreak()
= The positive residues

Consider the meromorphic compactness
argument on pages twenty-three and
twenty-four of the #tp. There,
$u_n=frac(log abs(F_n),n)$ with at most $n+1$
simple poles of $F_n$ in the disk, all
having positive residues. The compactness
argument by factoring out poles and zeros
gives the convergence on page four, on
a smaller disk.

For almost every small $t$ we have
$dist(Gamma_t,a)>=n^(-3)$ for every pole
$a$ in the disk, eventually. Indeed the
length of the excluded offsets is summable.
Write $L$ for an upper bound on contour
length and $M_n=max_(Gamma_t) abs(F_n)$.
The sum of all interior residues is at
most $L M_n/(2 pi)$ by integration around
the contour. Subtract their principal
parts. The remainder is holomorphic on
the closed interior and bounded there by
$(1+L n^3)M_n$, using its boundary values.
Thus $abs(F_n)<=(1+2 L n^3) M_n$ there
outside disks of radius $n^(-3)$ around
the poles.

Passing to the limit gives (5). We need it
for each curve separately, so extraction
of a subsequence for that curve suffices.

For a function satisfying (5) the same
inequality in fact holds for almost every
offset on any interval of regular parallel
curves with a common normal parametrization
inside the disk. Apply the hypothesis to
each curve in that interval and take a
countable subcover of the resulting open
intervals. This observation also applies
after scaling, so interval lengths in the
hypothesis need no uniform lower bound.

#pagebreak()
= Passing to entire potentials

Use the dilation argument on pages six
and seven of the #tp. For clarity we
give the data. At a point $x$ use scales
$r_j arrow.b 0$, masses $m_j>0$, and
$
      mu_j=frac(1,m_j)(a mapsto (a-x)/r_j)_*mu,
$
restricting (4) to a small initial closed
disk around $x$. Suppose for some
$0<alpha<1$
$
 mu_(j)(overline(B)(0,R))&<=C R^alpha quad (R>=1), \
 mu_j&->M!=0, quad r_j/m_j ->0, \
 lambda(overline(B)(x,r))&=o(mu(overline(B)(x,r))) quad (r arrow.b 0).
                                                              quad (6)
$
Convergence here uses continuous compactly
supported tests.

Up to additive constants the negatives
of $frac(u(x+r_j z),m_j)$ then converge to
$
        V(z)=integral log frac(abs(z-a),max(1,abs(a))) dif M(a).  quad (7)
$
Indeed the harmonic term varies by
$O(r_j/m_j)$ on fixed compact sets and
the scaled positive term of (4) tends to
zero in measures. Both scaled measures
obey the growth bound in (6), increasing
the constant. The integral tail beyond
large $R$ on compact sets is $O(R^(alpha-1))$
by dyadic summation. Thus page four applies
after truncation with continuous cutoffs,
and also without them by the tail bound.

Consequently $V$ is subharmonic with
$Delta V=2 pi M$ and satisfies the *minimum*
version of (5) throughout the plane. Use
the subharmonic representative. Its value
at each point is at least the essential
infimum on any open neighborhood by
upper semicontinuity.

#pagebreak()
= The smoothing estimate

For the next steps assume (7),
$M(B(0,R))<=C R^alpha$ for $R>=1$, and
the minimum version of (5). Convolve
with a fixed smooth nonnegative radial
kernel of integral one supported on the
unit disk, scaled to radius $0<eps<1$.
Write
$
        W=V*phi_eps, quad g=norm(grad W), quad
        Delta W=2 pi M*phi_eps .
$
Here and below $*$ in convolutions is the
convolution operation. We have $W>=V$ by
the submean inequality.

For a fixed bounded open axis-parallel
square $Q$, let $Q_t$ be the concentric
square obtained by moving each side
inward by $t$. For any sufficiently small
fixed $b>0$, there is a $t in (b,2b)$
depending on $eps$ with
$
             integral_(Q_t) log(g) Delta W <= C_b .          quad (8)
$
Area measure is understood. This is the
estimate to be proved. We use the value
zero for the integrand on the critical set
up to area zero.

The logarithm comes from a divergence
identity. Where $g>0$ write $N=grad W/g$
and let $T$ be a perpendicular unit vector.
Use subscripts for evaluation of the
Hessian on these vectors. Then
$
  divg ((log(g)-1) grad W)
           = log(g) Delta W - W_(T T).                      quad (9)
$
The second term is controlled by the
turning of level curves. A closed level
curve can result from smoothing, which
need not preserve the minimum principle.
We will locate a small portion of each
such curve where smoothing had a sufficient
effect to account for it.

#pagebreak()
= Derivative bounds at the smoothing scale

Use the positive quantity
$
       A(y)=integral (1+abs(y-a)/eps)^(-3) dif M(a).
$
It is comparable at points within any
fixed multiple of $eps$ of each other,
with constants depending on that multiple.
For centers $y_P$ of grid squares $P$ of
side $eps$ meeting a fixed bounded set,
$
                 sum_P A(y_P)<=C .                          quad (10)
$
Indeed on a larger compact set sum the
kernels over the lattice using exponent
three in dimension two. For faraway $a$
there are $O(eps^(-2))$ terms of size
$O(eps^3 abs(a)^(-3))$ and the tail is
integrable by the growth bound.

We have
$
 eps^2 Delta W(y)+eps^3 norm(D^3 W(y))<=C A(y).             quad (11)
$
The Laplacian bound follows from the
kernel formula. For the third derivative
differentiate the smoothed log. Within
twice the smoothing scale use smoothness
after rescaling to one, with the constant
log term disappearing. Farther away the
log stays unchanged by harmonicity and
the third derivative costs $O(abs(y-a)^(-3))$.
These bounds justify the differentiation
also in the integral tail.

In particular, on $B(y,eps)$ the quadratic
Taylor polynomial of $W$ at $y$ has error
$O(A(y))$, also for the first two derivatives
when measured in coordinates divided by
$eps$. The linear and quadratic coefficients
can individually be much larger.

#pagebreak()
= The local error of smoothing

Put
$
   J(y)=eps g(y)+eps^2 norm(D^2 W(y)).
$
For every fixed $0<delta<1/4$ we have
$
       0<=W(y)-V(y)<=C delta J(y)+C_delta A(y).             quad (12)
$
The constant $C$ is independent of $delta$.
This also shows that $V$ is finite.

Indeed for $z$ within $eps/2$ of $y$ the
smoothing error at $z$ is bounded above by
$
     integral_(abs(z-a)<=eps) log frac(2eps,abs(z-a)) dif M(a).
$
Outside that distance from $a$ the log
is unchanged. On the circle of radius
$r$ around $y$ we may replace $abs(z-a)$
in the denominator by $abs(r-abs(y-a))$
and restrict $a$ only to $B(y,2eps)$,
taking the positive log part. Averaging
over $delta eps<r<2 delta eps$ bounds the
mean of this majorant by $C_delta A(y)$
by integrability of the log.

Take such a radius giving this bound up
to a factor two and the circle minimum
principle. On this circle $W$ differs
from $W(y)$ by at most
$C delta J(y)+ C A(y)$ by (11). The
minimum of $V$ there bounds $V(y)$ from
below. This proves (12).

We use small $delta$ in this argument
to make the coefficient of $J$ arbitrarily
small. The cost on $A$ can then be a large
fixed constant, since (10) sums it over
the grid.

#pagebreak()
= Descent from a closed level

Let $Gamma$ be a smooth simple closed
component of the regular level $W=c$,
and $D$ its bounded interior. We have
$W<c$ throughout $D$ by the strong
maximum principle and regularity of the
level. Put $m=min_(overline(D)) W<c$.

At every $y in Gamma$,
$
             c-m>=c_0 J(y)-C A(y)                           quad (13)
$
for a numerical $c_0>0$. To check this,
write $W(y+eps v)$ with $norm(v)<=1$.
Let $p$ and $H$ be its gradient and Hessian
at zero. The trace of $H$ and all third
derivatives on the unit ball are bounded by
$C A(y)$. If $J(y)<=C' A(y)$ for a large
fixed $C'$ there is nothing to show.

Otherwise if $norm(p)>=2 norm(H)$, move
from zero in the unit direction opposite
$p$. Along the segment to distance one,
Taylor's formula gives a strict decrease
below $c$ and a final drop at least a
constant times $J(y)$. The error to
distance $t$ is $O(A(y)t^3)$. In the
other case $H$ has an eigenvalue at most
$-c_1 J(y)$ by the trace bound, using the
operator norm. Move one unit in that
eigendirection with sign chosen to make
the linear term nonpositive. The quadratic
drop dominates the error throughout.

In either case the open segment lies in
$D$. Indeed it enters the lower side of a
regular level and cannot cross $Gamma$
again. This proves (13).

#pagebreak()
= A point with bounded derivatives

There is at least one $y in Gamma$ with
$
                         J(y)<=C A(y).                     quad (14)
$
For small offsets of $Gamma$ the interiors
still contain a point where $W=m$ and
thus $V<=m$. By the minimum version of
(5) we get points $y_j$ on curves of
offsets tending to zero with $V(y_j)<=m$.
Use (12) at these points and take a
subsequence tending to $y in Gamma$.
Continuity of $W,J,A$ gives
$
          c-m<=C delta J(y)+C_delta A(y).
$
Together with (13) and sufficiently small
fixed $delta$ this proves (14). The
argument uses no continuity of $V$ on
the original level.

Mark a grid square $P$ of side $eps$ if
its closure contains any point satisfying
(14), with the fixed constant just obtained.
Write $P^*$ for the concentric open square
of side $5 eps$. On its closure, for a
marked square,
$
        eps g+eps^2 norm(D^2 W)<=C A(y_P).                  quad (15)
$
This follows by integrating (11) from the
point in (14), using comparability of $A$.
In particular
$
 integral_(partial P^*) g dif s
    + integral_(P^*) norm(D^2 W)<=C A(y_P),
$
where $dif s$ is arc length. Every closed
regular level component in $Q$ meets at
least one such marked square with closure
meeting $Q$. We need only this finite
collection at each $eps$.

#pagebreak()
= Summing the turning

For any fixed $t in (b,2b)$, almost every
level is regular near $overline(Q)$,
meets the sides of $Q_t$ and of all the
relevant $P^*$ transversely if at all,
and misses the corners, by Sard's theorem.
Apply coarea to $W$ in $Q_t$. The integral
of $W_(T T)$ where $g>0$ is the integral
in the level variable of
$
                       integral frac(W_(T T),g) dif s
$
over the level arcs and loops. The integrand
is signed curvature with a consistent
orientation, by twice differentiating
$W=c$ along the level. There are finitely
many components on each such regular
compact level cut by the square.

The absolute value of the signed integral
on a simple closed component is $2 pi$
by the turning theorem. For an open arc
running between two points on the square
boundary it is at most a numerical constant.
Close the arc with one part of the square
boundary and use the same theorem with
the finitely many corner angles, including
the two junctions. The resulting closed
curve is simple since the open arc lies
in the interior. Thus the contribution from
all open arcs is bounded in absolute value by
$
                     C integral_(partial Q_t) g dif s
$
after integrating in the level, using
one-dimensional coarea on the boundary.

For a closed component use a marked $P$
as on page eleven. If the component leaves
$P^*$ we can count it by intersections
with $partial P^*$. Otherwise its absolute
turning integral inside $P^*$ is at least
$2 pi$, where absolute turning means the
integral of absolute curvature.

#pagebreak()
= The curvature bound

Accordingly on each regular level the
total signed integral from the closed
components is bounded in absolute value
by the sum over marked squares of
$
  2 pi "card"(partial P^* ∩ {W=c})
         +integral_(P^* ∩ {W=c}) frac(abs(W_(T T)),g) dif s .
$
This bound counts all components required,
even if several use the same square.
By coarea on the boundary and in the area,
then (15) and (10), its integral over levels
is at most a fixed constant. No measurable
choice of marked square for each curve is
required. We conclude
$
  abs(integral_(Q_t ∩ {g>0}) W_(T T))
                   <=C+C integral_(partial Q_t) g dif s .   quad (16)
$

On $Q$ we have a uniform bound on the
$L^(3/2)$ norm of $g$. Indeed the log
gradient has size $1/abs(z-a)$ with this
local integrability uniformly for bounded
$a$. Use the triangle inequality for
integrals, including the smoothing, and
the growth bound of $M$ for distant $a$.

Choose $t in (b,2b)$ with
$
          integral_(partial Q_t) (1+g^(3/2)) dif s<=C_b,
$
by averaging in $t$. In particular this
bounds the boundary term in (16), and
also the one needed to integrate (9).

Such local bounds will allow the square
to approach $Q$ *after* the limit in
smoothing scale. The constants need not
be uniform as $b$ decreases to zero.

#pagebreak()
= Integrating the logarithm of the gradient

To justify (9) at zeros of the gradient,
use $L_r=log sqrt(g^2+r^2)$ in place
of $log(g)$ for $0<r<1$. We have
$
 L_r Delta W
   = divg ((L_r-1) grad W)
     +Delta W-frac(D^2 W[grad W,grad W],g^2+r^2).
$
The boundary integral of the first term
on $Q_t$ from page thirteen is bounded
in absolute value by $C_b$, since
$g abs(L_r-1)<=C(1+g^(3/2))$.

In the remaining terms pass to the limit
$r arrow.b 0$ at fixed $eps$. Where $g>0$
their sum tends to $W_(T T)$, and they
are bounded by a constant times the
Hessian norm. On the critical set the
Hessian vanishes almost everywhere. For
example a differentiable map constant
on a measurable set has zero derivative
at each density point of that set, applied
to $grad W$. The same boundary bound
allows passage to the limit there.

Consequently by (16) we obtain (8).
The left side converges by monotonicity,
since $Delta W>=0$, subtracting the
bounded upper term for fixed $eps$ if
necessary. The equality of the limits
in particular gives finiteness of the
integral for each such $eps$.

It is important that (8) bounds a signed
quantity. To turn it into an entropy
estimate, we still need control of small
gradients relative to the local mass.

#pagebreak()
= A bound where the gradient is small

Take a grid square $P$ from page eight
with center $y_P$ and put $A_P=A(y_P)$.
Normalize space in units of $eps$ and
the function in units of $A_P$, writing
$
          f(v)=frac(W(y_P+eps v),A_P).
$
On the unit square in $v$, $0<=Delta f<=C$
and $norm(D^3 f)<=C$ by (11).
We claim
$
             integral log^- norm(grad f) Delta f <= C .    quad (17)
$
Here $log^- t=max(0,-log t)$. Use the
same convention on the critical set
as in (8).

In fact, for $0<delta,tau<1$,
$
  integral_({norm(grad f)<=delta}) Delta f
                      <=C(tau+delta/tau^2).
$
The part with $Delta f<=tau$ suffices
for the first term. Else one diagonal
second derivative is at least $tau/2$.
For that coordinate partition every
parallel unit segment into $O(1/tau)$
intervals of length at most a suitably
small multiple of $tau$. On each interval
meeting this condition the same second
derivative is at least $tau/4$ throughout
by the third derivative bound. The first
derivative in the coordinate therefore
stays between $-delta$ and $delta$ on
a set of length at most $8 delta/tau$.
Sum, integrate over parallel lines and
allow both coordinates. This proves
the displayed bound.

With $tau=delta^(1/3)$ we obtain (17)
by integration in $-log delta$. This
argument does not require a bound on
the individual second derivatives.

#pagebreak()
= From gradients to mass in squares

For $z$ in a grid square $P$ of side $eps$
put $a(z)=A_P$. Undoing the normalization
in (17), the error from replacing $log g$
by $log(a(z)/eps)$ in (8), in the direction
needed for an upper bound on the latter,
is at most
$
      C sum_(P ∩ Q != emptyset) A_P<=C .
$
Indeed integrate the negative part of
$log(g eps/a(z))$ against $Delta W$.

Now take $eps=2^(-m)$ in the dyadic grid
and let $P_(m)(x)$ be the half-open square
containing $x$. If $abs(z-x)<=eps$ then
$
                      a(z)>=c M(P_(m)(x))
$
by the kernel defining $A$. Use
$Delta W=2 pi M*phi_eps$ and integrate
first in $z$. This gives
$
  integral theta(x) log frac(M(P_(m)(x)),eps) dif M(x)
                            <= C_b,                        quad (18)
$
where $theta(x)=integral_(Q_t) phi_(eps)(z-x) dif z$ and
$t$ is chosen on page thirteen. Take $eps$
small in terms of $b$. Then $0<=theta<=1$,
it is one on $Q_(3 b)$ and its support is
inside $Q$. All constants in (18) can
depend on the fixed square and the
potential.

This is a local entropy estimate with a
cutoff. When using it for a probability
on an open square we will only need the
coefficient of $m$ in the entropy. In
particular the argument will tolerate
the loss of a thin boundary region.

#pagebreak()
= Entropy of an entire tangent

Take $Q$ to be a unit square with the
dyadic grid based at its lower left corner.
We can translate the grid in all preceding
estimates. Suppose $0<M(Q)<infinity$ and put
$
             rho=frac(M|_Q,M(Q)).
$
Regard $rho$ as a probability on the
closed square with zero boundary mass.
Use information in bits and put
$
   H_(m)(rho)=-sum_P rho(P) log_2 rho(P)
$
for the mesh $2^(-m)$ partition, omitting
zero terms. Then
$
               liminf_(m -> infinity) frac(H_(m)(rho),m)>=1 .      quad (19)
$
Indeed on $Q$ we have
$
 log frac(M(P_(m)(x)),eps)
  >= m log 2 + log M(Q) +log rho(P_(m)(x))
$
almost everywhere for $M|_Q$, allowing
also for possible extra cell mass on the
square boundary. In (18) the last term on
the right is nonpositive, so its integral
with $theta$ is bounded below by the one
with $theta$ replaced by one on $Q$.
It follows that
$
    m M(Q_(3 b)) log 2
           -M(Q) H_(m)(rho) log 2 <= C'_b .
$
Divide by $m$ and then let $b arrow.b 0$.

The estimate so far concerns the entire
measure on the open square. The next
argument uses the fact that we can extract
such a measure from the original negative
term at a positive fraction of dyadic
scales.

#pagebreak()
= Choosing dyadic records

We prove the planar theorem. Suppose the
measure $mu$ in (4) gives positive mass
to a Borel set of dimension $d<1$.
Restrict $mu$ to such a set inside one
small patch and normalize the restriction
to a probability $omega$. For $omega$-almost
every $x$ we have the differentiation
relation of (6) and
$
     mu(overline(B)(x,r))<=C omega(overline(B)(x,r))
$
for sufficiently small $r$, by measure
differentiation. The excluded part of
$mu$ has mass little-oh of the full mass
in these balls.

Take
$
           d<beta<alpha<1, quad beta/alpha<gamma<1 .
$
Use a fixed translated dyadic grid, to be
specified. At a random point $x$ with law
$omega$ let $P_k$ be the half-open square
of side $2^(-k)$ containing it, $k>=0$, and
$
      I_k=-log_2 omega(P_k), quad X_k=I_k-beta k.
$
Ignore zero mass squares. Almost surely,
$
                    liminf_(k -> infinity) I_k/k<=d .       quad (20)
$
Indeed an eventual lower bound $I_k>=d' k$
on a positive mass set with $d'>d$ gives,
after restriction to a fixed starting
level, a ball bound $C r^(d')$ for that
restriction. A ball of radius $r$ meets
only boundedly many squares at comparable
mesh. Cover the original set with balls
of arbitrarily small total $d'$-powers
to contradict positive mass.

#pagebreak()
= A positive fraction of scales

Call $k$ a record if $X_k=min_(0<=j<=k) X_j$.
Call it good if for $H<=h<=k$ the whole
square $P_k$ has distance at least
$2^(gamma h-k)$ from the sides of $P_(k-h)$,
where $H$ is a fixed large integer.
Mark the good records by $A_k=1$, all
other levels by $A_k=0$. These decisions
depend only on the level $k$ square.

Choose $H$ and a translate so that for
$omega$-almost every $x$ the upper density
of levels failing goodness is at most a
prescribed $delta>0$. We can also require
the binary digits of the two coordinates
of $x$ relative to the level zero square
to have the fair joint frequencies of
all finite words. Indeed for each fixed
$x$ uniform independent translates modulo
one give independent fair digits. The
argument of page seventeen of the #tp
applies in each coordinate. In detail,
failure for ancestor distance $h$ costs
at most $8 dot 2^(-(1-gamma)h)$ by counting
positions. Extend digits to negative indices
independently and apply the ergodic theorem
for the two-sided Bernoulli shift to the
union of failure events over $h>=H$ and
to all finite words. Sum the bounds for
failures and use Fubini to fix the grid.
Its boundaries are null for $omega$.

By (20) choose $N -> infinity$ along which
$I_N/N<=d+o(1)$. The total drop of the
running minimum through $N$ is at least
$(beta-d)N-o(N)$ and a single drop costs
at most $beta$. Taking $delta$ small,
we get a positive lower bound on the
fraction of marked levels along this
subsequence.

#pagebreak()
= Conditional measures at marked levels

Write $rho_k$ for the conditional probability
on $P_k$ rescaled onto the closed unit square
from the lower left corner. At a typical
$x$, suppose a sequence of marked levels
$k -> infinity$ gives a weak limit $rho$ of
these probabilities. We claim that if
$rho$ has zero mass on the outer boundary
of the unit square then (19) holds for it.

Take $r=2^(-k)$ and $m=omega(P_k)$ for the
scale and mass in (6). At a record
$
       omega(P_(k-h))<=2^(beta h) m quad (0<=h<=k).
$
Thus $r/m ->0$. For $R>=1$ take
$h=max(H,ceil((log_2 R)/gamma)+1)$.
If $h<=k$ then $overline(B)(x,R r)$ lies
in $P_(k-h)$ by goodness. For small $R r$
this bounds its $mu$-mass by $C R^alpha m$
by differentiation and $beta/gamma<alpha$.
For larger $R r$, or $h>k$, use total
mass and $1/m<=C 2^(beta k)$, since then
$R>=c 2^(gamma k)$ for large $k$.

Take a further subsequence giving convergence
of the full scaled measures in (6) and of
the rescaled position of $x$ in its square.
We have a nonzero limit by the fixed
positive mass coming from $P_k$ in a
fixed closed ball. On bounded balls the
omitted part of $mu$ tends to zero after
scaling by differentiation and the growth
bound. Hence on the *open* unit square,
$rho$ equals the restriction of $M$ up
to translation and a constant factor,
by testing inside that square. With the
boundary condition this is its normalized
restriction. We get (19) by page seventeen.

#pagebreak()
= Why average over scales

We cannot infer high information at
individual points from the entropy of
a conditional probability. We will
average over the marked levels using a
stationary law. The record inequality
bounds information looking into the past.
The conditional probabilities estimate
it looking into the future.

Use
$
       Y_k=I_(k+1)-I_k>=0, quad
       Z_k=(A_k,rho_k,Y_k) .
$
The values of $Z_k$ lie in a compact
metric space, using weak convergence
for probabilities and $[0,infinity]$
for information. Extend the sequence
arbitrarily to negative indices.
For a typical $x$ and the chosen $N$ take
a weak subsequential limit of the empirical
probabilities
$
       frac(1,N) sum_(k=0)^(N-1)
                 delta_((Z_(k+j))_(j in ZZ))
$
on the compact countable product. Denote
the limit by $bb(P)$, with expectation
$bb(E)$, using the same symbols for its
coordinate variables. It is stationary
under the two-sided shift by cancellation
of the end terms, and
$
          bb(P)(A_0=1)>0 .
$
On this event, for every $m>=1$,
$
               sum_(j=-m)^(-1) Y_j <= beta m .             quad (21)
$
Indeed these are closed conditions on
marked levels and hold except for at most
the first $m$ positions in the averages.

We next justify that these limits also
compute the future information by entropy.
All needed probability-one tests on $x$
can be made before choosing a subsequence.

#pagebreak()
= Boundary and tail control

At a visit to level $k$, the conditional
law of the next $m$ pairs of digits given
the square $P_k$ is precisely the list of
mesh $2^(-m)$ probabilities for $rho_k$.
We include the upper endpoints in the last
cells when treating measures on the closed
unit square.

We use repeatedly that the average over
$0<=k<N$ of an observation minus its
conditional expectation at $P_k$ tends
to zero almost surely if the observation
depends on the square at $k+m$ and has
bounded conditional second moments for
fixed $m$. Group indices modulo $m$ to
obtain martingale differences in each
class. For example the $L^2$ martingale
maximal inequality bounds the probability
of a partial sum above $epsilon 2^l$ in
absolute value up to $2^l$ terms by
$C/(epsilon^2 2^l)$. Sum in $l$.

For the indicator of each digit word,
this gives the corresponding fair average
of its $rho_k$-probability by page nineteen.
Thus the average measure $bb(E) rho_0$
is uniform area on the unit square.
Indeed test by continuous functions first
approximated uniformly by constants on
a fine finite grid and pass to the weak
limit for the continuous tests. In
particular almost every $rho_0$ has zero
mass on all dyadic grid lines including
the outer sides.

Conditionally at $P_k$ we have
$
              "Prob"(Y_k>t ∣ P_k)<=4 dot 2^(-t)
$
by counting children. Applying the same
averaging to $Y_k^2$ gives an almost sure
uniform bound on its empirical means by
the fourth moment bound. Thus $bb(E)Y_0^2$
is finite by truncation, and first moments
pass to the limit by uniform integrability.

#pagebreak()
= Forward and backward information

For any fixed $m>=1$ the observation
$
                     A_k sum_(j=0)^(m-1) Y_(k+j)
$
has conditional expectation
$A_k H_(m)(rho_k)$ given $P_k$, by multiplying
the successive conditional probabilities.
Its conditional second moment is bounded
for fixed $m$ by page twenty-two. Passing
the averaging identity to the stationary
limit gives
$
     bb(E) (A_0 sum_(j=0)^(m-1) Y_j)
                       =bb(E) (A_0 H_(m)(rho_0)).             quad (22)
$
Indeed the entropy is bounded and continuous
at measures with zero grid boundary mass,
a condition holding almost surely. On the
left use uniform integrability also at
each of the finitely many shifts.

Almost surely on $A_0=1$, $rho_0$ comes
from a sequence of marked levels tending
to infinity. This follows from the
empirical limit, which gives full mass
to the intersection of the closures of all
tails of the sampled sequences. Hence (19)
holds there by page twenty. Fatou's lemma
shows that the right side of (22) divided
by $m$ has lower limit at least $bb(E) A_0$.

The forward and backward averages of $Y_j$
converge in $L^2 (bb(P))$ to the same limit.
Indeed the shift acts unitarily, so on
invariant functions this holds directly
and on differences of a function and its
shift it follows by telescoping. These
differences span a dense subspace of the
orthogonal complement of invariant functions,
and the averaging operators are contractions.

By (21) the left side of (22) divided by
$m$ therefore has limit at most
$beta bb(E) A_0$. This contradiction proves
the planar theorem since $beta<1$.

#pagebreak()
= Applying the planar theorem

In the proof of the #tp on pages twenty-five
to thirty-two keep the radial interval,
tilts and complex projections as there.
We specify exactly the two changes needed.
The hypotheses through the choice of
projections are unchanged. They use the
inverse polynomial bound, tightness in
radial bands and the assumed failure of
(1), with no dimension bound on (2).

In that proof write $Z_v$ for the smooth
projection map on its compact region $K_s$.
At each fixed scale $s$, pair of tilts and
allowed orientation $v$, we have the
limiting log representation (4) and
$
             mu<=(Z_v)_* (nu|_(K_s)).
$
The property (5) holds by pages four and
five above, so the planar theorem applies.
The image of a set of dimension below one
under $Z_v$ still has dimension below one
by Lipschitz continuity there. We may
take Borel supersets of slightly larger
dimension if needed, using countable
covers of small diameter. Thus
$
             mu<=(Z_v)_* (sigma|_(K_s)).
$
This proves (19) of the #tp with the new
thin sets. No curve tangent or exceptional
set of orientations is required for this
step.

The Poisson and contour bounds on pages
thirty and thirty-one there are unchanged.
In particular they use the full positive
residues for the lower bounds, even when
every maximizing point comes from a label
whose count is discarded in the last
display.

#pagebreak()
= The remaining count

For the second change, use (3) on a fixed
compact subannulus containing all the
regions in the preceding argument for
small $s$. In the notation of page
thirty-two of the #tp we must bound
$
        A_P=integral_(overline(B)(b(P),3s))
                       log frac(C s,norm(y-b(P))) dif sigma(y)
$
where $b(P)$ are selected from distinct
grid cubes $P$ of side a fixed positive
multiple of $s$. We can take $s$ dyadic.
For each $j>=0$ put
$
         M_(P,j)=sigma(overline(B)(b(P),4s 2^(-j))).
$
Each ball meets at most boundedly many
dyadic cubes of side $s 2^(-j)$, and
each such cube meets at most boundedly
many balls for this $j$. The latter follows
from the coarser grid of side comparable
to $s$ with at most one center per cube.
Summing cubes of the masses and using (3)
gives
$
 (sum_P M_(P,j)^3)^(1/3)<=epsilon(s) s 2^(-j),
                              quad epsilon(s) ->0 ,
$
uniformly over $j$. Since
$A_P<=C sum_(j>=0) M_(P,j)$, these integrals
are finite and
$
                    (sum_P A_P^3)^(1/3)=o(s).
$
This contradicts the lower bound (22)
of the #tp obtained by covering a fixed
ball of tilts, completing the proof of (1).

One can even use a subsequence of dyadic
$s$ along which the sum over $j>=0$ of
the cubic norms in (3) at $h=s 2^(-j)$
is $o(s)$, with that subsequence allowed
to depend on the limiting measure and
compact subannulus.

#pagebreak()
= Scope

For a concrete new thin set, use the product
of two copies of the Cantor set constructed
with two end intervals each of relative
length $1/5$, in a plane patch away from
zero inside the unit ball. This product
has dimension $frac(log 4,log 5)$ by its level
covers and the ball bound from giving all
basic squares at each level equal mass.
It has dimension above one half and below
one. Its equal-mass measure gives every
regular $C^1$ curve mass zero. On a graph
of either coordinate over the other this
follows from the nonatomic product measure,
and the planar curve can be covered by
countably many such local graphs. For a
space curve use a nonzero planar coordinate
derivative wherever available. Where only
the normal coordinate has nonzero derivative,
intersections with the plane are locally
isolated.

One can put arbitrary numbers of labels
approaching this compact product, with
arbitrary positive weights. Under the
rescalings (2) their count limits stay on
a dilate of the product or disappear, by
taking a further subsequence of scales.
Also one can combine such counts with
surface counts satisfying (3).

For the #sl with positive exterior charges,
use its inverse locations and normalize
$q_i/d_i$ to sum one. When the original
sum is at least $exp(-o(n log n))$, (1)
gives the moment hypothesis at every fixed
$E=epsilon n log(n+2)$ with $epsilon>0$.
The other chart and branch hypotheses
remain. The test does not settle the
range between dimensions one and three
halves in general, or eliminate the
assumption on radial bands.
