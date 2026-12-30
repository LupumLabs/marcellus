#set document(title: "Thin parts of the count in a harmonic moment test")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let mp = link("maxwell-moment-pressure.typ")[moment pressure estimates]
#let rp = link("maxwell-radial-pressure.typ")[radial pressure theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let grad = math.nabla
#let avg = math.op("avg")
#let eps = math.epsilon

= Discarding thin parts of the count

Take at most $n$ points $a_i$ in the real
unit ball of dimension three with positive
weights $w_i$ summing to one. We seek
integers $1<=k=o(n)$ with
$
  M_k=sup_(z dot z=0,norm(z)=1)
    abs(sum_i w_i (z dot a_i)^k)>=exp(-o(n log n)),         quad (1)
$
using complex bilinear products and
Hermitian norms.

We give a test on the distribution of the
*number* of points in moving annuli. It
allows both diffuse and very concentrated
counts at the same time. For instance a
limiting count can have arbitrary atoms,
a part distributed on smooth surfaces and
a part on a Cantor set of dimension below
one along a smooth curve. The weights need
no individual lower bounds.

The #rp gives a sufficient dispersion test.
Here we show why some small sets can be
ignored in that test even if they take up
a positive fraction of the count.
The proof uses subharmonic functions in
one complex variable, a growth estimate
on circles and an entropy argument on
tangent lines. These are paper results.

#pagebreak()
= The test

Assume $n^(-A)<=norm(a_i)<=1$ for fixed
$A>=1$. Suppose for each $epsilon>0$ all
but $epsilon n$ labels can be covered by a
bounded number of radial bands $[b,2b]$,
uniformly in $n$. Their radii can vary.
For arbitrary $n^(-A)<=r_n<=1$ take limits
$
      nu=lim frac(1,n) sum_i delta_(a_i/r_n)
                quad "on " {y:1/3<norm(y)<3},               quad (2)
$
including along subsequences, testing
against continuous functions of compact
support. All measures are Borel measures.

*Theorem.* Conclusion (1) holds if every
limit in (2) splits as $nu=sigma+tau$
with nonnegative parts as follows.

+ On each compact subannulus $sigma$ has
  a ball bound $C s^d$ at small radii $s$
  for some $d>3/2$.
+ The measure $tau$ is carried by a
  countable union of sets of Hausdorff
  dimension less than $1/2$ and sets of
  Hausdorff dimension less than one lying
  on regular $C^1$ curves.

The supports can overlap. The ball bound
makes the two measures mutually singular.
Parameters can depend on the limit and
the subannulus. Being carried by a set means
the measure gives its complement zero
mass. No assertion about the closure of
the set is required.

The thin part may be the entire count.
The radial tightness hypothesis here is
stronger than what the #rp needs for
diffuse counts with quantitative rates.

#pagebreak()
= Examples and use

One can take a fixed number of radial
groups between inverse polynomial radii
and one. In each group divide positions
by its scale, getting points in a fixed
compact annulus. The following can coexist.

+ Counts tending, after division by $n$,
  to bounded densities on compact smooth
  surface patches.
+ Arbitrary numbers of points approaching
  the image of the middle-thirds Cantor
  set on a regular $C^1$ arc.
+ Arbitrary numbers of points approaching
  a fixed compact set of Hausdorff dimension
  below $1/2$, with no curve required.

Allow $o(n)$ other points. Indeed for each
tested scaling take subsequences on which
the ratios of scales converge in the
extended half-line. Only finite positive
ratios can contribute on the open annulus.
The sets can be rescaled by these limits
without changing the relevant dimensions
or smoothness. For the Cantor set one needs
only the upper bound $frac(log 2,log 3)<1$ from
the construction. The middle-thirds set
has dimension above $1/2$ by the elementary
equal-mass bound on its basic intervals.

For the #sl take positive exterior charges
and the inverse locations there. Normalize
the weights $q_i/d_i$ to sum to one.
If their original sum is at least
$exp(-o(n log n))$, (1) supplies that
theorem's moment hypothesis at any fixed
$E=epsilon n log(n+2)$ with $epsilon>0$.
Its chart and branch hypotheses remain.
This argument concerns the local moment
input and does not count all equilibria.

#pagebreak()
= Why positive residues matter

We first work in a planar disk. The relevant
limits $u$ are normalized logarithms of
meromorphic functions. They have the form
$
 u(z)=h(z)+integral log abs(z-a) dif (lambda-mu)(a),        quad (3)
$
locally, where $h$ is harmonic and the
measures are finite positive measures on
a compact subset of the plane. In using
(3) we take the two measures mutually
singular, so $lambda-mu$ is the distribution
$Delta u/(2pi)$. All equalities of locally
integrable functions can be taken up to
sets of area zero.

The negative measure $mu$ records a possible
failure of subharmonicity. For simple poles
it is bounded by a limit of the normalized
pole counts. However, a contour enclosing
only positive residues also gives an
*unweighted maximum principle* across
the enclosed poles, on the exponential
scale of the logarithms.

We prove that for (3) this maximum principle
excludes negative measure on the two types
of thin sets on page two. A blow-up at
negative mass would give a nonconstant
superharmonic function on the whole plane.
A subharmonic function obtained by reversing
its sign would need at least square root
growth. On a line there is also a constraint
from monotonicity and the boundary values
of a holomorphic derivative.

After proving the planar facts we apply
them to the projected transforms of the
#rp. We keep the positive residues all
the way to the limiting maximum principle.

#pagebreak()
= Circle conventions

For any fixed center $x$, on almost every
circle about $x$ in the region of (3) we
use the continuous representative given by
the potential on the circle. Indeed replacing
$log abs(z-a)$ by
$log max(delta,abs(z-a))$ changes the
integral by at most
$
 integral log^+ frac(delta,abs(r-abs(a-x)))
                            dif(lambda+mu)(a)               quad (4)
$
on $abs(z-x)=r$. This majorant has integral
at most $2 delta (lambda+mu)(CC)$ in $r$.
Thus the approximation is uniform on
almost every circle as $delta$ decreases
to zero. The same argument gives continuity
of operations on these representatives
under almost-everywhere equality in the
plane, by Fubini and continuity on circles.

More generally, if the measures in (3)
converge weakly with bounded masses and
common compact support, and the harmonic
parts converge locally uniformly, then
the functions converge locally in $L^1$.
This follows by truncation and local
integrability of the log. On almost every
circle about a fixed center we have uniform
convergence along a further subsequence.
Indeed truncated potentials converge
uniformly on compacts by continuity, and
(4) gives convergence in mean over radii
of the uniform errors on circles.

The maximum principle required here is
that for each center $x$ and almost every
$r$ with closed ball inside the disk,
$
     "ess sup"_(B(x,r)) u <= max_(abs(z-x)=r) u(z).        quad (5)
$
The exceptional radii may depend on $x$.
This property passes to such limits by
the two convergence statements, taking
subsequences separately for each center.

#pagebreak()
= A tangent with sublinear growth

Fix a point $x$ in the disk. Use (3) on
a neighborhood of it, restricting the
measures to a small closed disk around
$x$ and absorbing the rest in $h$.
Suppose $r_j arrow.b 0$, $m_j>0$ and for
some fixed $0<alpha<1$ the measures
$
       mu_j=frac(1,m_j)(a mapsto (a-x)/r_j)_* mu
$
satisfy
$
 mu_(j)(overline(B)(0,R))<= C R^alpha quad (R>=1), \
 mu_j -> mu_infinity !=0                                   quad (6)
$
on compactly supported continuous tests.
Assume also
$
 r_j/m_j ->0, quad
 lambda(overline(B)(x,t))=o(mu(overline(B)(x,t)))
                             quad (t arrow.b 0).            quad (7)
$
The analogous scaled $lambda_j$ tend
locally to zero and satisfy the same growth
bound, increasing $C$. Here restrict the
initial disk so $lambda<=mu$ on the closed
concentric balls, which is possible by (7).

Write
$
 K(z,a)=log frac(max(1,abs(a)),abs(z-a)), quad
 U(z)=integral K(z,a) dif mu_infinity (a).
$
The function $U$ is superharmonic and
$
            Delta U/(2pi)=-mu_infinity, quad
            U(z)>=-C'(1+abs(z))^alpha.                     quad (8)
$
We give the convergence details next.
In particular $U$ is nonconstant.


#pagebreak()
= Convergence in the blow-up

Up to a real additive constant depending
on $j$, the rescaled function
$u(x+r_j z)/m_j$ equals
$
 frac(h(x+r_j z)-h(x),m_j)
       +integral K(z,a) dif (mu_j-lambda_j)(a).
$
The first term vanishes locally uniformly
in the limit. For $abs(a)>2(1+abs(z))$
we have $abs(K(z,a))<=C abs(z)/abs(a)$.
The tail beyond such a radius $R$ is
therefore bounded by $C' abs(z) R^(alpha-1)$
for all these measures, by dyadic summation.
The same growth bound holds in the limit
by testing on open balls with slightly
enlarged radii.

After a continuous cutoff in $a$ the
convergence on page five applies. The tail
bound gives the same convergence locally
without cutoff, including uniform convergence
along a subsequence on almost every circle
about a fixed center. Hence if $u$ satisfies
(5), so does $U$ on the entire plane.
The potential is the sum locally of a
superharmonic potential and a harmonic
tail, with the Laplacian in (8).

For the remaining lower bound put
$S=1+abs(z)$. On $abs(a)<=2S$ we have
$
             K(z,a)>=-log frac(3 S,max(1,abs(a))).
$
Sum over dyadic radii decreasing from
$2S$ down to one. The growth bound gives
a cost at most $C S^alpha$ since
$sum_(j>=0) (1+j) 2^(-alpha j)$ is finite.
Include the innermost ball and the preceding
tail estimate to get (8).

#pagebreak()
= Why the exponent cannot be below one half

Suppose (6) to (8) hold with (5) for $u$.
Since $U$ is nonconstant, choose $b$ so
both $U<b$ and $U>b$ have positive area
in a fixed disk about zero. Use the
superharmonic representative and put
$
                     V=max(0,b-U).
$
It is subharmonic, nonzero and locally
bounded by (8). By (5) for $U$, $V$ has
a zero somewhere on almost every sufficiently
large circle centered at zero. The value
at that point is the actual representative,
by uniform convergence of the truncated
potential on the circle.

We prove that this forces growth at least
a constant times the square root of the
radius for its circular quadratic mean.
Write on the cylinder
$
       f(t,theta)=V(exp(t+ii theta)), quad
                 B(t)=(integral_0^(2pi) f(t,theta)^2 dif theta)^(1/2).
$
The function $f$ is nonnegative subharmonic
with period $2 pi$ in the second coordinate.
Use smooth nonnegative convolutions
$f_eps$ at radii $eps arrow.b 0$, with
a nonnegative smooth compactly supported
mollifier of integral one. Put
$
          B_eps=(eps^2+integral f_eps^2 dif theta)^(1/2)
$
using one period. Differentiation,
subharmonicity and Cauchy–Schwarz give
$
              B_eps'' >=
           frac(1,B_eps) integral abs(partial_theta f_eps)^2 dif theta .
$
Indeed the term $integral abs(partial_t f_eps)^2 dif theta$
dominates $(B_eps')^2$, and one integrates
by parts in $theta$ for the other term.

#pagebreak()
= The circular growth inequality

The convex $B_eps$ are uniformly bounded
on compact intervals, so along a subsequence
they converge locally uniformly to the
convex representative of $B$, by local
$L^2$ convergence of $f_eps$. This $B$ is
bounded towards $-infinity$ and hence
nondecreasing. It is strictly positive
for sufficiently large $t$.

At a zero of $f(t,dot)$ the corresponding
$f_eps$ tend to zero by upper semicontinuity
and nonnegativity. Subtract their values
there and apply the interval Dirichlet
inequality on the period cut at that zero.
Its first eigenvalue is $1/4$. Thus for
almost every sufficiently large $t$,
$
 liminf_(eps arrow.b 0)
       integral abs(partial_theta f_eps)^2 dif theta
                      >= B(t)^2/4
$
along the chosen subsequence. Fatou's
lemma against nonnegative test functions
therefore gives
$
                         B''>=B/4
$
in distributions on a final interval.
It follows that $B(t)>=c exp(t/2)$ there
after increasing the starting time.
For instance mollify in $t$ and compare
with the solution having the same positive
initial value and zero initial derivative.
Use nonnegative initial derivative and
the positive forward kernel
$2 sinh((t-t_0)/2)$ for the forcing.
Pass to the limit.

This contradicts (8) if $alpha<1/2$.

#pagebreak()
= Excluding the first thin sets

We conclude that under (5) the measure
$mu$ in (3) gives zero mass to every set
of Hausdorff dimension below $1/2$.

Indeed if such a Borel set has positive
mass, take $alpha$ strictly between its
dimension and $1/2$, with $alpha>0$.
For $mu$-almost every point $x$ of the
set,
$
        limsup_(r arrow.b 0)
          frac(mu(overline(B)(x,r)),r^alpha)=infinity .
$
Otherwise the part with bounded upper
ratios at all sufficiently small radii
would have positive mass, contradicting
a cover with arbitrarily small sum of
$alpha$-powers of diameters. Use countably
many fixed bounds and starting radii and
center balls at covered points of this
part. We can also take the differentiation
conclusion in (7), since $lambda$ and $mu$
are mutually singular.

Choose decreasing $r_j$ at which the
displayed ratio tends to infinity and is
at least half of every ratio at larger
radii up to a small fixed initial radius.
This follows by taking approximate maxima
on closed intervals with lower endpoint
tending to zero. Put
$m_j=mu(overline(B)(x,r_j))$ and restrict
the initial measures as on page six.
We have (7) and the growth bound of (6).
Extract a limit by local boundedness.
The closed unit ball has limiting mass
at least one. This gives the impossible
blow-up of page nine.

The same assertion for arbitrary sets of
the indicated dimension follows by taking
Borel supersets of the same dimension, or
of slightly larger dimension still below
the threshold.

#pagebreak()
= When the tangent lies on a line

For this step let $0<alpha<1$. If
$mu_infinity$ in (6) is carried by a
line through zero, we claim that it is
absolutely continuous on that line.
Rotate the line to the real axis.

The trace $T(x)=U(x)$ is locally integrable
in one dimension. This follows from
integrability of the log and the tail
estimate on page seven. On a circle of
center $c in RR$ and radius $r$, for real
$a$ we have
$
 abs(c+r exp(ii theta)-a)^2
       =(c-a)^2+r^2+2r(c-a)cos theta.
$
Thus $K(c+r exp(ii theta),a)$ is convex
as a function of $cos theta$, so the
maximum of $U$ on the circle is reached
at an endpoint of its real diameter
whenever the two endpoint values are finite.

A superharmonic potential at an interior
point here equals the limit of its averages
on shrinking disks by lower semicontinuity
and the mean inequality. Therefore (5) for
$U$ gives, for almost every real pair
$l<r$,
$
                 T(x)<=max(T(l),T(r)) quad (l<x<r).         quad (9)
$
One can apply Fubini in center and radius,
since the essential supremum on a disk
is measurable in these parameters and
the endpoint values are measurable.

The inequality shows that the trace is
essentially monotone on either side of at
most one turning point. We give details
and explain why this rules out singular
measure on the line.

#pagebreak()
= Monotone traces and a quadrant

Use all finite Lebesgue points of the
trace with its actual value equal to
the limiting average. At any two such
endpoints (9) holds for all interior
points, by approximating the endpoints by
good pairs with trace values tending to
the given ones. Such pairs exist by
Lebesgue differentiation and (9).

Take a sequence in this full measure set
with values tending to its infimum, allowing
$-infinity$. Pass to a subsequence on which
the locations converge in the extended real
line. To the left of this limit the trace
on the chosen set is nonincreasing. Indeed
for two such points take the left point
and a point of the sequence far enough
along as endpoints, and pass to the limit.
To the right it is nondecreasing.
There may be only one of these two parts.

There is no atom of $mu_infinity$ even at
a turning point. Its log singularity would
make the trace infinite there, whereas
(9) bounds it above on every compact
interval using suitable finite endpoints.

In the upper half-plane the function
$
      F(z)=U_x-ii U_y=-integral frac(1,z-a) dif mu_infinity (a)
$
is holomorphic and has positive imaginary
part. On each compact interval strictly
inside either monotone part we claim that
one of $Re F$ or $-Re F$ is bounded below
uniformly immediately above the interval.
This is a local consequence of Poisson
extension.


#pagebreak()
= Poisson extension

Write
$
             P_(y)(t)=frac(1,pi) frac(y,t^2+y^2)
$
for $y>0$. Then $U(x+ii y)=(P_y * T)(x)$.
For a single log this follows by putting
$t=x+y tan theta$ in the Poisson integral
of $log abs(t-a)$. The average over a
half period of
$
   log abs((x-a) cos theta+y sin theta)-log abs(cos theta)
$
equals $log abs(x+ii y-a)$ by translation
of the trigonometric argument.

To interchange integrals, for $abs(a)>=2$
we have
$
    integral_RR frac(abs(K(t,a)),1+t^2) dif t
                <= C frac(log(2+abs(a)),abs(a)).
$
For $abs(t)<=abs(a)/2$ use
$C abs(t)/abs(a)$ for the kernel.
On the complement scale $t$ by $abs(a)$
and use integrability of the resulting
absolute log against the inverse square
away from zero. Bounded $a$ need only
local log integrability and the integrable
tail. Thus (6) suffices, and
$T(t)/(1+t^2)$ is absolutely integrable.

On a monotone interval, localize the
trace by a nonnegative smooth cutoff
equal to one around the compact interval
of interest. The derivative of the trace
there is a measure of one sign. In
$U_x$, convolution with the cutoff times
this derivative has that same sign.
All remaining terms are bounded as
$y arrow.b 0$, using separation of the
supports from the compact interval,
the differentiated kernel and the
preceding integrability.

#pagebreak()
= Absolute continuity in the tangent

On a rectangle above a compact subinterval
inside the monotone part, take either $F$
or $-overline(F)$ according to the sign,
and add a real constant so both real and
imaginary parts are positive. Call the
result $G$. The function
$
             W=Re(exp(-3 pi ii/8) G^(3/2))
$
is positive harmonic using arguments in
$(0,pi/2)$, whether $G$ is holomorphic
or antiholomorphic. Moreover
$W>=cos(3 pi/8) abs(G)^(3/2)$.

The integrals of $W$ on horizontal segments
over smaller compact subintervals are
bounded as $y arrow.b 0$. To check this, use
a slightly larger interval $[a,b]$ still
inside the rectangle horizontally. Put
$k=pi/(b-a)$ and
$
       H(y)=integral_a^b W(x+ii y) sin(k(x-a)) dif x .
$
Integration by parts gives
$
  H''=k^2 H-k(W(a+ii y)+W(b+ii y))<=k^2 H.
$
Comparison backwards from any interior
height with the solution of the equality
gives a uniform upper bound down to zero,
by the same positive kernel argument as
on page nine.

Thus $Im F$ has bounded local $L^(3/2)$
norm on these segments. Its limit in
measures is $pi mu_infinity$, by the
Poisson kernel formula for the imaginary
part of $F$ and (6). Hölder's inequality
or weak compactness gives absolute
continuity on the monotone parts.
The possible missing point has no atom.
This proves the claim on page eleven.

#pagebreak()
= Returning to a curved support

We prove that $mu$ in (3) gives mass zero
to any set of dimension below one on a
regular $C^1$ curve. One cannot just assume
a singular measure has singular tangents.
We use the information in a nested sequence
of intervals to justify the passage.

Work in a small coordinate chart inside
the disk, where the curve is a graph
parametrized by one coordinate $t$ on a
bounded interval. Use a compact subarc
away from the ends on which this map $a(t)$
is bi-Lipschitz. We may use countably
many such pieces. Suppose the restriction
of $mu$ to a Borel subset of this arc has
positive mass and its projection is
supported on a Borel set of dimension at
most $d<1$ in the sense of full measure.
Normalize that projected measure to a
probability $omega$. We will contradict
this supposition. There are no atoms by
page ten.

For $omega$-almost every $t$, with $x=a(t)$,
we have the second assertion of (7).
Furthermore for all sufficiently small $r$,
$
       mu(overline(B)(x,r))<=C omega([t-r,t+r]).            quad (10)
$
Indeed by measure differentiation the
chosen subset takes asymptotically the
whole $mu$-mass of these balls, and
projection to the coordinate has norm one.

Choose
$
             d<beta<1, quad beta<alpha<1 .
$
The first exponent will control information
and the second will control tangent growth.

#pagebreak()
= Dyadic information

Use intervals of length $2^(-k)$ for
$k>=0$ in a fixed translate of the dyadic
grid. Let $Q_k$ denote the half-open interval
containing $t$. Write, using logarithms to
base two for information,
$
        I_k=-log_2 omega(Q_k), quad X_k=I_k-beta k .
$
Zero mass intervals can be ignored. At
almost every $t$,
$
                  liminf_(k -> infinity) I_k/k<=d .        quad (11)
$
Indeed if $I_k>=d' k$ eventually on a
positive mass set for some $d'>d$, restrict
to a positive mass subset with common
starting index. Every sufficiently short
interval is covered by at most two grid
intervals of comparable length, and any
of those meeting the subset has mass
bounded by its length to the power $d'$.
This would force positive $d'$-dimensional
measure on a set of dimension at most $d$.

Say $k$ is a record if
$
                    X_k=min_(0<=j<=k) X_j .
$
At a record we have
$
    omega(Q_(k-h))<=2^(beta h) omega(Q_k)
                                   quad (0<=h<=k).         quad (12)
$
We will impose a geometric condition on
these intervals to control nearby mass
also across dyadic boundaries. At most
a small density of all levels will be lost.

#pagebreak()
= Avoiding dyadic boundaries

Fix $beta/alpha<theta<1$. Call level $k$
good if for each $H<=h<=k$ the distance
of $Q_k$ to the ends of $Q_(k-h)$ is at
least
$
                      2^(theta h) 2^(-k) .
$
Here $H$ is a large fixed integer.
The test is determined by $Q_k$ itself.
Given any $delta>0$, choose $H$ and the
grid translate so that for $omega$-almost
every $t$ the upper density of bad levels
is at most $delta$.

To verify this choose the translate
uniformly modulo one. For fixed $t$ the
successive binary digits of its position
in the top interval are independent fair
bits. For each $h$ the relative index
of $Q_k$ in its ancestor is the last
$h$ bits. Failure for that $h$ has
probability at most $4 dot 2^(-(1-theta)h)$.
Extend the bit sequence to both sides by
independent fair bits. The stationary event
of some failure for $h>=H$ has probability
at most the sum of these bounds, which
can be made less than $delta$. The ergodic
theorem for the Bernoulli shift bounds
the upper density of the original failures
by the same quantity almost surely.
Artificial preceding bits can only add
failures. Fubini gives the required translate.

All information estimates below therefore
refer to one fixed nested grid. No choice
of translate depending on a sampled point
will be needed.

#pagebreak()
= Tangents at good records

At almost every $t$ consider any sequence
of good records $k -> infinity$. Use
$
            x=a(t), quad r=2^(-k), quad m=omega(Q_k).
$
By (12), $r/m ->0$, since $omega(Q_0)>0$.
On every such sequence the scaled $mu$
satisfy the growth bound (6) with a common
constant at this $t$.

Indeed for $R>=1$ use an ancestor with
$
             h=max(H,ceil((log_2 R)/theta)+1).
$
If $h<=k$ it contains $[t-R r,t+R r]$,
giving the needed bound by (10) and
(12) for $R r$ sufficiently small.
We used $beta/theta<alpha$.
If $R r$ is larger use finiteness of the
restricted measure and $1/m<=C 2^(beta k)$.
If $h>k$ for $k>=H$, then
$R>=c 2^(theta k)$, so the same total
mass bound suffices.

The scaled measures have nonzero mass in
a fixed closed ball since the arc portion
over $Q_k$ has mass a fixed positive
multiple of $m$ and diameter $O(r)$.
Every subsequential limit lies on the
tangent line through zero. Indeed on
each fixed enlarged ball the contribution
from outside the chosen subset tends to
zero after scaling by differentiation
and the growth bound. The graph on the
subset becomes linear by differentiability.
The tangent result on page fourteen now
applies to every such limit.


#pagebreak()
= A finite choice of block lengths

At a good record take the conditional
probability on $Q_k$ and linearly rescale
the interval onto $[0,1]$ from its left
endpoint. Every weak limit along the
good records at this $t$ is absolutely
continuous on $[0,1]$.

To see this, pass to a further subsequence
with convergence of the scaled planar
measure and of the position of $t$ inside
the rescaled interval. Before projection
and the change of origin, the restricted
scaled measures defining the probabilities
are bounded by a fixed multiple of the
full scaled measures, with support in a
fixed compact ball. Their subsequential
limits are dominated by the same multiple
of the tangent measure. Its line projects
nonsingularly to our graph coordinate.
This proves the assertion, including at
endpoints of the interval.

For a probability on $[0,1]$ let $H_m$
be its base two entropy at mesh $2^(-m)$,
including one in the last interval. Thus
$
        H_m=-sum_j p_j log_2 p_j
$
for the interval probabilities, with zero
terms omitted. For an absolutely continuous
probability, $H_m/m ->1$. Indeed restrict
to a portion of mass arbitrarily close to
one where the density is bounded. After
renormalization its largest interval
probability is $O(2^(-m))$, giving entropy
at least $m-O(1)$. Use concavity of
entropy and the upper bound $m$.

For each fixed $m$ the entropy is continuous
under weak convergence to such a measure,
since the grid boundaries have no atoms.

#pagebreak()
= High entropy prevents a large loss

Fix a small $epsilon>0$ and a large
$m_0$. For almost every $t$ there is
a finite $M>=m_0$ such that every
sufficiently late good record admits
an integer $m in [m_0,M]$ with
$
                  H_m>=(1-epsilon)m                       quad (13)
$
for its conditional probability. Otherwise
take a sequence of such records failing
all the tests up to increasing bounds and
extract a weak limit. Page nineteen
contradicts the failures.

Here is a conditional expectation estimate
inside a grid interval at level $k$ meeting
(13). Put
$
 Y_j=I_(k+j)-I_k, quad
 Z=max_(0<=j<=m)(beta j-Y_j).
$
Thus $Z$ bounds the running record loss
over the block and is between zero and $m$.
In conditional probability,
$
           bb(E) Z <=epsilon m+C log(m+2).                 quad (14)
$
Indeed $bb(E) Y_m=H_m$ and
$
       bb(P)(Y_m-Y_j>m-j+t)<=2^(-t)
$
for each $j$ and $t>=0$. Condition further
on the $j$-th descendant. There are only
$2^(m-j)$ possible final intervals, and
each in the event has conditional mass
less than $2^(-m+j-t)$. Now use
$
 Z<=(m-Y_m)
       +max_(0<=j<=m)(Y_m-Y_j-(m-j)).
$
The expected maximum is $O(log(m+2))$
by summing the tail bounds and integrating.

#pagebreak()
= Summing the record losses

Choose $epsilon,delta$ with
$2epsilon+delta<beta-d$, and then
$m_0$ large so the right side of (14)
is at most $2 epsilon m$ and
$2epsilon+delta+1/m_0<beta-d$. Use the
translate on page seventeen for this
$delta$.

For each fixed integer $M>=m_0$, schedule
successive disjoint blocks starting at
level zero. At a good record with a choice
as in (13), take the first qualifying
length in $[m_0,M]$, and advance that
many levels. Otherwise advance just one
level. The decision is determined by the
current interval and its ancestors.

Use the loss variable $Z$ on a qualifying
block and zero on the other steps.
The sum of the differences from conditional
expectations is almost surely sublinear
in the number of steps. Indeed these are
bounded martingale differences for the
successive visited levels, since each
variable is determined at the next visit.
Their partial sums have second moment at
most $M^2$ times the number of steps by
orthogonality. Use Chebyshev's inequality
and Borel–Cantelli at square indices and
bounded increments in between.
This holds simultaneously for all the
integer bounds $M$.

For a typical $t$ now use one such $M$
as supplied on page twenty. Through level
$N$ the total of the qualifying losses
is at most
$
                  2 epsilon (N+M)+o(N).
$
Counting the entire last block costs at
most the use of $N+M$ in this estimate.

#pagebreak()
= The remaining single steps

On a single step starting at a record the
running minimum of $X_k$ can decrease by
at most $beta$, since $I_k$ is nondecreasing.
The same bound holds on any single step.
If a single step starts off the record and
ends at a new record, it can also cause a
loss. We account for entry into records
using the start of the next step.


If a single step decreases the running
minimum, its endpoint is a record.
Except possibly for the very last one,
the endpoint is the start of another
scheduled step. It is either bad, early,
or starts a qualifying block, since the
choice of $M$ works for all sufficiently
late good records.
There are at most $delta N+o(N)$ bad levels
through $N$, a fixed finite number of early
levels and at most $1+N/m_0$ starts of
qualifying blocks.

We have thus bounded the total decrease of
the running minimum of $X_k$ through $N$ by
$
             (2 epsilon+delta+1/m_0)N+o(N).
$
The block bound really controls this
decrease even when the minimum occurs
strictly inside a qualifying block, by
the maximum over prefixes in (14).
Consequently
$
      liminf_(N -> infinity) I_N/N
                 >=beta-2 epsilon-delta-1/m_0>d .
$
This contradicts (11).

We have now proved both exclusions for
the negative measure in (3), under (5).
They also apply to a countable union by
countable subadditivity. We turn to the
function limits producing these measures.


#pagebreak()
= Taking logarithms of meromorphic functions

Here are details of the compactness step.
Use a complex variable $zeta$ and functions
$F_n$ meromorphic near the closed disk of
radius $1/8$ about zero. All poles in this
disk are simple with positive residues,
with at most $n+1$ of them.
Count coincident locations with their
original multiplicity when convenient.

Suppose $F_n Q_n$ is holomorphic there,
where $Q_n$ is a product of at most $n+1$
factors $(zeta-zeta_i)/8$ with
$abs(zeta_i)<=5$. Suppose
$
    abs(F_n Q_n)<=exp(C n)
                quad (abs(zeta)<=0.12)                     quad (15)
$
and that the residue at zero is at least
$exp(-C n)$. Take a weak limit $pi_0$ of
the normalized factor counts, with each
factor counted with mass $1/n$.

After passing to a subsequence the functions
$
                      u_n=frac(1,n) log abs(F_n)
$
converge locally in $L^1$ on
$abs(zeta)<0.08$. The limit $u$ has the
form (3), with
$
                         mu<=pi_0 .                         quad (16)
$
It satisfies (5). For each fixed center,
convergence is uniform on almost every
circle on another subsequence as on page
five.

Indeed the residue at zero gives a point
of $abs(zeta)<=0.001$ with
$abs(F_n Q_n)>=exp(-C' n)$.
To see this take a circle of radius in
$[0.0005,0.001]$ with
$abs(Q_n)>=exp(-C'' n)$, by the averaging
in (4) or direct integration of log distances.
The contour integral of $F_n$ includes
the residue at zero with no cancellation.

#pagebreak()
= Zeros, poles and the maximum principle

Jensen's formula from this point, using
(15) at radius $0.11$ around it, bounds
the number of zeros of $F_n Q_n$ in the
central disk of radius $0.10$ by $C n$.
Factor out these zeros. The log modulus
of the remaining factor divided by $n$
is harmonic there. It is bounded above
on the central disk of radius $0.09$, by
selecting another circle between $0.09$
and $0.10$ with the log of the zero product
bounded below by $-C n$. It is bounded
below at the initial point. Harnack's
inequality and harmonic interior estimates
give a locally uniformly convergent
subsequence on $abs(zeta)<0.09$.

Extract a weak limit of the normalized
zero counts as well. The convergence and
(16) follow on the smaller disk by page
five, using the zero potential minus the
factor potential and cancelling common
parts of the measures.

To see (5), fix a center and take a further
subsequence giving uniform convergence on
almost every circle. For almost every
radius the circle also avoids all poles
by at least $n^(-3)$ eventually, by summable
lengths. If the maximum of $abs(F_n)$ on
such a circle of radius $r$ is $M$, every
residue inside is at most $r M$ by positivity.
Subtract all interior principal parts.
The remaining function has boundary modulus
at most a polynomial times $M$ and is
holomorphic on the closed disk. Thus the
same bound, increasing the polynomial,
holds for $F_n$ in the disk outside
$n^(-3)$-neighborhoods of its poles.
These have area tending to zero. The $L^1$
limit gives (5), as claimed.

#pagebreak()
= Selecting an interval of radial orders

Return to page two. If (1) fails, for some
fixed $0<eta<=1$ along a subsequence
$
          M_k<=exp(-eta n log n) quad (1<=k<=eta n).
$
For orders $t$ from $alpha n$ to $2 alpha n$
with $alpha>0$ fixed and sufficiently small,
follow a label maximizing
$
                   log w_i+t log norm(a_i).
$
Its radius is nondecreasing with a fixed
tie rule. After passage to a subsequence
one dyadic bin per array accounts for an
interval of orders of length $L>=c n$,
with a fixed $c>0$.

For boundedly many bins this is immediate.
For completeness we specify the use of
tightness here. Use the order-interval
argument of the #mp, pages twenty-six
and twenty-seven, with the stated
inverse polynomial radii, the failure
bound above and $alpha$ sufficiently small
for its power estimates. That argument
uses the tightness of the log radii and
its estimate (20), independent of the
local finiteness hypothesis in its moment
test. Cover all but $epsilon n$ log radii
by boundedly many intervals of length
$log 2$. Orders with winning log radius
farther than a sufficiently large fixed
distance from these intervals cost at most
half the order range. In that argument
short order intervals cost at most a
quarter, and the other distant orders are
charged with bounded overlap to the
$epsilon n$ exceptional labels. Take
$epsilon$ small in terms of $alpha$.
The enlarged intervals meet boundedly
many dyadic bins, proving the assertion.

#pagebreak()
= Data from the radial pressure proof

Take $alpha$ small enough also for page
six of the #rp. Use the chosen interval
of length $L$ in its regularization (7).
That proof only needs the indicated length
bounds, so $L>=c n$ suffices even if shorter
intervals were discarded in its summation.
Write $m$ for the resulting central order.
Here $m,L$ are both comparable to $n$.

Use $r_*$ the winning radius at $m$ and
rescale by it. In the notation of that proof
$
 y_i=a_i/r_*, quad c_i=w_i/w_*, quad
 S(x)=m log norm(x)+kappa L log^2 norm(x)
$
where $w_*$ is the winning weight and
$kappa>0$ is fixed there. Add the label at
zero of coefficient $-1/w_*$. For small
linear tilts $norm(p)<=p_0$ take
$
 H_p &=max_(abs(log norm(y_i))<=1)
             (log c_i+S(y_i)+L p dot y_i), \
 g_(p)(x)&=S(x)+L p dot x-H_p .
$
A maximizing position $b_p$ satisfies
$abs(log norm(b_p))<1/8$. Use pages
seven to eleven of that proof for the
weighted potential bound, including the
truncation for the possibly large $c_i$.
In particular $H_p/n$ are bounded.

Take the count limit (2) at $r_n=r_*$
with the stipulated split. Use a countable
dense list of tilts in the fixed ball.
Pass to a common subsequence on which
$m/n,L/n,H_p/n$ and the chosen maximizing
positions all converge for these tilts.

#pagebreak()
= Projecting near each pair of winners

Fix any two of the listed tilts $p,q$.
Use $D=norm(q-p)$ and write $b_n,b'_n$
for their maximizing positions, $b,b'$
for the limits. Set
$
 h_n=g_(p)(b_n), quad e_n=frac(grad g_(p)(b_n),
                             norm(grad g_(p)(b_n))).
$
Then $h_n/n$ tends to a finite $h$ and
$e_n$ tends to a unit vector $e$ by the
gradient bounds on page ten of the #rp.
For a small fixed $s>0$ suppose
$
                    norm(b-b')<=c_0 s/2,
$
with $c_0$ as on page twelve there. This
ensures its condition (13) for large $n$.
Take a unit vector $v$ perpendicular to
$e$ such that the projection of $q-p$ to
the plane of $e,v$ has norm at least
$3D/4$. This allows at least a fixed
positive fraction of the circle. Use
$v_n$ perpendicular to $e_n$, tending to
$v$, so the corresponding projections
have norm at least $D/2$ eventually.

Set
$
    Y_i=frac(y_i-b_n,s)-e_n, quad d_i=norm(Y_i).
$
Retain $d_i>=1/4$ and write
$
 zeta_i&=1+(e_n+ii v_n) dot frac(Y_i,d_i^2), \
 F_(n)(zeta)&=sum_i frac(c_i,d_(i) (zeta-zeta_i)), \
 Q_(n)(zeta)&=product_(d_i<=2) frac(zeta-zeta_i,8)
$
on that retained list. We have just shifted
the complex variable on page fourteen of
the #rp by one.


#pagebreak()
= What is known on the outer circles

We recall the circle estimates *before*
division by the clearing polynomial.
On $1/16<=abs(zeta)<=1/8$, excluding disks
of radius $n^(-2)$ about all retained
projected locations, pages thirteen to
seventeen of the #rp give
$
                   log abs(F_n)<= -R_n+C log n
$
for continuous rates $R_n$ on the entire
annulus satisfying
$
       abs(R_n-h_n)<=C m s, quad
       avg R_n>=h_n+c L s(s+D) .                           quad (17)
$
Here the averages are on each centered
circle. Indeed these are $R$ of page
sixteen there in the shifted variable,
using the gain on page seventeen. The
gain holds on every indicated circle,
since the missing-coordinate estimate
and the two-plane trace bound used for
the rate do not use pole clearance.
Clearance is needed to bound $F_n$.

The only poles in the disk of radius $1/8$
have positive residues. The negative label
is far away for small $s$ and labels with
$d_i>2$ have $abs(zeta_i)>1/2$. There
is a residue at zero of size at least
$exp(-h_n)$ from the first maximizing label.
The polynomial $Q_n$ clears all poles there
and has modulus at most one, since
$abs(zeta_i)<=5$. Taking a circle of
radius between $0.12$ and $1/8$ with
the required clearance and using the
maximum principle gives (15).

Use pages twenty-three and twenty-four
to obtain $u,mu,pi_0$. We may take further
subsequences separately for each pair,
scale and projection.

#pagebreak()
= Removing the thin measures

In the original rescaled space put
$
   Y=frac(y-b,s)-e, quad
   K_s={y:1/4<=norm(Y)<=2}, \
   Z_(v)(y)=1+(e+ii v) dot frac(Y,norm(Y)^2).
$
Then
$
           mu<=pi_0<=(Z_v)_* (nu|_(K_s)) .                 quad (18)
$
Indeed each retained factor comes from
a label converging into this compact
annulus in the sense that all accumulation
points of such positions lie there. It lies
inside the region of (2) for small $s$.
Take a weak limit of their normalized
counts before projection. It is supported
on $K_s$ and bounded by $nu$. The maps
converge uniformly on a neighborhood of
$K_s$, giving the second inequality.

The pushforward of $tau|_(K_s)$ is carried
by the types of planar sets excluded on
pages ten and twenty-two, for almost every
allowed $v$. Indeed the map is Lipschitz
on $K_s$, so dimension cannot increase.
On each regular curve the inversion and
scaling have nonsingular derivative before
projection. At a fixed point, its transformed
tangent can project to zero for at most two
$v$. Fubini for the thin measure restricted
to each curve now excludes vanishing tangent
almost everywhere for almost every $v$.
Use countably many local graph pieces
and neighborhoods where the projected
tangent does not vanish.

Consequently we can strengthen (18) to
$
                   mu<=(Z_v)_* (sigma|_(K_s)) .            quad (19)
$
Indeed discard from the target plane a
Borel carrier of the thin projection
which has zero $mu$-mass.

#pagebreak()
= Submean with only the remaining cost

Take a further subsequence growing fast
enough that $sum 1/n<infinity$. By page
five and the excluded lengths $O(1/n)$
in (17), we can use a fixed good circle
$abs(zeta)=r$ with $1/16<r<1/14$, on
which $u_n ->u$ uniformly and (17)
applies for all sufficiently large $n$.
Use also continuous log potential traces
for the limiting measures there.

The Poisson integral of the boundary
values of $u$ is bounded above by
$
                 -h-c s(s+D)
                   quad (abs(zeta)<=rho=c_(1)(s+D)).          quad (20)
$
Here $c,c_1>0$ can be fixed uniformly over
the choices, with $rho<=1/32$. Indeed on
the approximating circles use the upper
bound by $-R_n/n+O(log(n)/n)$, with mean
gain at least $c s(s+D)$ and variation
$O(s)$ for the rates divided by $n$, since
$m,L$ are comparable to $n$. The Poisson
kernel varies from its central value by
$O(abs(zeta))$. Take $c_1$ small and pass
to the limit.

Add to $u$ the potential
$
           integral log frac(abs(zeta-a),8) dif mu(a),
$
using the negative measure from (3)
in the disk of radius $0.08$, restricted
there. The sum is subharmonic in that disk,
and its values on the good circle are at
most those of $u$. In fact the potentials
in the construction on page twenty-four
give these representatives with the usual
subharmonic values after cancellation.
Apply the Poisson bound (20) to the sum.

#pagebreak()
= A count using only the diffuse part

For almost every $t in [rho/2,rho]$ we
have
$
                     max_(abs(zeta)=t) u>=-h .
$
This follows from uniform convergence on
almost every circle on a further subsequence
and the positive residue at zero of size
at least $exp(-h_n)$. Integrate $F_n$
around the circle and divide by $2 pi ii$.
In particular the maximum of $abs(F_n)$
there is at least $exp(-h_n)/t$.

Comparing with (20) for the corrected
function and averaging over these radii
therefore gives
$
       c s(s+D)<=integral log frac(C,max(rho,abs(a))) dif mu(a).
$
Indeed one first uses the maximum of
$log(8/abs(zeta-a))$ over each circle and
then averages as in (4), or splits at
$abs(a)=2rho$. Use (19) and average in
the allowed $v$. As on page eighteen of
the #rp,
$
            norm(frac(Y,norm(Y)^2)+e)
                         =frac(norm(y-b),s norm(Y)).
$
The log loss of projection onto the plane
of $e,v$ costs only a constant on average
by integrability of the negative log of
the absolute cosine, even on an allowed
subset of fixed positive fraction. We obtain
$
 c s(s+D) <= integral_(overline(B)(b,3s))
           log frac(C,max(rho,norm(y-b)/s)) dif sigma(y).   quad (21)
$
We enlarged $C$ to make the cost positive.
There is no need to choose the subsequential
limits $u,mu$ measurably. Their elimination
gives a bound in terms of $Z_v$ and $sigma$
alone for almost every allowed $v$.

#pagebreak()
= Covering the tilt ball

Fix small $s>0$ and use a grid of half-open
cubes $P$ of side $c_0 s/8$ in the rescaled
space. In each cube containing a limiting
winner of a listed tilt take one of these
winners $b(P)$ and its tilt. There are
finitely many such cubes. Put
$
 A_P=integral_(overline(B)(b(P),3s))
          log frac(C s,norm(y-b(P))) dif sigma(y).
$
Each integral is finite by the ball bound
on a compact subannulus about the unit sphere.
By (21) all listed tilts with a winner in
$P$ have distance at most $C A_P/s$ from
the selected tilt. Indeed we only increased
the log in (21). The finitely many closed
balls cover a dense subset of the fixed
tilt ball and hence the ball itself. Thus
$
                       c s <= (sum_P A_P^3)^(1/3).          quad (22)
$

For $j>=0$ write $M_(P,j)$ for the
$sigma$-mass of the closed ball of radius
$4s 2^(-j)$ about $b(P)$. Then
$
  A_P<=C sum_(j>=0) M_(P,j), quad
  sum_P M_(P,j)<=C, quad
  max_P M_(P,j)<=C (s 2^(-j))^d .
$
The middle bound uses bounded overlap,
since centers are in different grid cubes.
By the triangle inequality in the cubic norm,
$
       (sum_P A_P^3)^(1/3)
                  <= C sum_(j>=0) (s 2^(-j))^(2d/3)=o(s).
$
This contradicts (22) and proves (1).

#pagebreak()
= Scope of the exclusions

The proof only discards parts that are
null for the negative term in the planar
logarithmic Laplacian. It keeps the full
positive residues when taking contour
integrals. In particular a thin set can
still contain every selected maximizing
position. The count of the remaining
labels alone would then have to meet
(21) around those positions.

The first thin-set exclusion stops at
dimension $1/2$. The circular growth bound
itself cannot have a larger power. For
example $V(z)=abs(Re sqrt(z))$ is
nonnegative subharmonic, zero somewhere
on each circle centered at zero, with
growth of order the square root of the
radius. One can use either square root
in the formula. It is the absolute value
of a harmonic function locally off zero
and has a removable bounded singularity
there.

On smooth curves the entropy argument
needs dimension strictly below one.
It does not discard a count given by
length measure on an arc. In fact the
one-dimensional tangent on page fourteen
was shown absolutely continuous, which
does not force it to vanish.
The diffuse estimate needs $d>3/2$ in
the stated ball condition. Thus the
combined test does not resolve all
intermediate dimensions. It also does
not remove concentration on arbitrarily
many separated radial scales, for which
the quantitative #rp supplies other
sufficient conditions.
