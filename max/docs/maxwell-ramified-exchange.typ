#set document(title: "Exponential sign exchange on a ramified curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let hv = link("maxwell-hyperbolic-visits.typ")[hyperbolic visit estimate]
#let fx = link("maxwell-flat-exchange.typ")[flat field example]
#let ro = link("maxwell-reserve-obstruction.typ")[harmonic reserve example]
#let sc = link("maxwell-signed-centers.typ")[signed moment example]
#let pc = link("maxwell-packet-curves.typ")[one variable estimate]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let de = link("maxwell-disk-exchange.typ")[disk construction]
#let card = math.op("card")
#let grad = math.nabla
#let arg = math.op("arg")
#let pp = math.bb("P")
#let ee = math.bb("E")
#let ii = math.upright("i")

= Sign exchange on a ramified curve

The #hv gives a large cost in
area for spreading the signs of square
roots on a disk. On a general surface it
also charges critical points of the Green
function. We show why this second term
can matter, even with squared Coulomb
distances and a very small field.

Our examples have linear rank three and
polynomial projected area in each packet.
At the start we have a simple real equilibrium.
Yet every packet has exponentially small
exit probability. Except on an event of
exponentially small probability the path
visits a linear number of different small
distances before exiting. We use the full
exit law. No extra condition selects paths.
We can even stop at a level of the field
norm and impose the corresponding packet
flux bound, as on pages thirty-three to
thirty-five.

The idea is to couple two copies of a
one variable example. Growth of one
product forces a small value of the other.
On either side, achieving the necessary
sign changes requires many passages near
pairs of branch points. We estimate the
chance of a prescribed packet even if
the other side decides when to stop.

These are paper examples. The curve is
algebraic. We prescribe its equation in
place of the two exact polar equations.
Thus we do not obtain a large count of
equilibria or rule out a bound using
those equations.

#pagebreak()
= The physical variables

For real sites $p_i$ in the unit ball of
$RR^3$ and nonzero real charges with
$abs(q_i)<=abs(q_1)=1$, use the notation
of the #fx,
$
 T_i=(X-p_i) dot (X-p_i)=r_i^2!=0, \
 V=sum_i q_i/r_i, quad
 F=sum_i frac(q_i (X-p_i),r_i^3), \
 z=frac(X-p_1,T_1), quad v_i=r_i/r_1, quad G_i=T_i/T_1=v_i^2, \
 H=r_1 (F,-(X-p_1) times F), quad cal(B)=V^2 .
$
The products are bilinear, the norms
Hermitian. A packet $Pi$ chooses an open
half-plane through zero for each $v_i$.
We also allow half-open choices, including
just the first bounding ray in the
counterclockwise direction.

Use a connected compact bordered Riemann
surface with analytic boundary and interior
$U$. All holomorphic data extend past
the boundary. Use any smooth conformal
metric, with area element $dif A$. Brownian
motion runs from a specified interior point
$Q$ to first exit. We may use a time
change when projecting it.

Write $L=log n$. All constructions are
for sufficiently large $n$. Fix any $b>0$.
Constants may depend on $b$. Use $C,c$
for varying positive constants. We describe
the result on the next two pages.

#pagebreak()
= A curve of small area in each packet

*Theorem.* There are such data with $n$
sites, a holomorphic position $X$ and
holomorphic roots $r_i$ on the surface.
We have $X(Q)=0$, all $r_i (Q)>0$, and
$
                  F(Q)=0, quad det D_X F(Q)!=0 .
$
Every four distinct columns among
$(1,p_i,norm(p_i)^2)$ and $(0,0,1)$ have
least singular value at least $n^(-C)$.
The last column has zero middle block.
Charge depths $-log abs(q_i)$ are at most
$n^3$. The surface lies on the normalization
of an algebraic curve of degree at most
$exp(C n)$.

On the closed surface the $G_i$ have
complex linear rank three,
$
 n^(-C n)<=abs(G_i)<=n^C, quad
         card{i:abs(G_i)<n^(-C)}<=2 .                         quad (1)
$
Throughout, on the local branches, for
some fixed $gamma>0$,
$
   max_(abs(alpha)<=gamma n)
         norm(partial^alpha (V,F,H,cal(B)))<=n^(-b n) .        quad (2)
$
These are ambient derivatives in $X$ or $z$.

In each packet we have
$
 integral_(U inter Pi)
     (norm(grad X)^2+norm(grad z)^2
        +sum_i (norm(grad G_i)^2+norm(grad v_i)^2)) dif A
                            <=n^C .                          quad (3)
$
Use componentwise Dirichlet energies,
summing over entries. Here and below
$U inter Pi$ tests the roots at the
corresponding points of the surface.

#pagebreak()
= Exit and critical points

At exit from $U$ the law from $Q$ satisfies
$
             sup_(Pi) pp_Q (Pi)<=exp(-c n) .                  quad (4)
$
Moreover for each fixed sufficiently large
$A$ take $N$ to be the number of different
indices reaching $abs(G_i)<=n^(-A-4)$
by exit. Then
$
                     pp_Q (N<c_A n)<=exp(-c_A n)             quad (5)
$
with $c_A>0$. These events include visits
at either endpoint.

For example a path law obtained by selecting
a fraction $exp(-o(n))$ of the probability,
even with randomized selection, still
satisfies exponential bounds in (4), (5).
The same is true under a change of law of
density at most $exp(o(n))$. In particular
a list of $exp(o(n))$ packets cannot capture
a fixed positive probability in such a law.

For the positive Green function $g$ with
pole $Q$ of logarithmic coefficient one
we have
$
 sum_c m_c min((4A+20)L,g(c)) >= c_A n log log L .             quad (6)
$
Sum over its interior critical points with
multiplicities in the differential. Indeed
(3) bounds the log of the total energy
in (2) of the #hv by $O(n)$, using at most
$4^n$ open packets. Take $A$ large in (1)
and use page three there with (4) or (5).
In particular its weighted critical point
term cannot just be discarded, even with
(3). The same conclusion holds for the
$G_i$ divided by their positive initial
values, since those values and their
reciprocals will be polynomially bounded.

#pagebreak()
= Two sets of close pairs

Choose an integer $m=floor(n/6)$, so that
$h=n-4m$ is comparable to $n$. We use
$4m$ weak sites, with $m$ pairs on each
of two sides, and $h$ strong sites.
First use the complex sphere and starting
point
$
          t^2+u^2+w^2=1, quad (t,u,w)=(1,0,0).
$
With $P$ a sufficiently large fixed
positive integer put
$
  lambda=n^(-P), quad X=lambda(t-1,u,w) .
$
For the first side take weak sites
$
           p_i=lambda(x_i-1,y_i,0)
$
with the following planar coordinates.
Put $delta=n^(-20)$ and
$
 x_k^0=1/4+k/(20m), quad 1<=k<=m .
$
The two nominal points of pair $k$ are
$(x_k^0,0)$ and $(x_k^0+delta,0)$.
Allow both coordinates independently to
increase by at most $n^(-120)$. For the
second side exchange the first two planar
coordinates *before* translating and
scaling. The two lists need not use the
same perturbations.

Thus on the first side put
$
 a_i=frac(1+x_i^2+y_i^2,2x_i), quad theta_i=y_i/x_i, \
       f_i=frac(T_i,2x_i lambda^2)=a_i-t-theta_i u .          quad (7)
$
On the second side use the same formulas
in its own order, interchanging $t,u$.
We later choose all perturbations to
ensure the full four-column bound.

#pagebreak()
= Bounds before taking the curve

Write $a_k$ for the center from the first
point of pair $k$ on a given side, and
$a'_k$ for that from the second. Use
primes also on roots and forms within
one pair. For large $n$,
$
  1.7<a_i<2.3, quad 4 delta<=abs(a_k-a'_k)<=9 delta, \
      abs(a_k-a_l)>=c abs(k-l)/n quad(k!=l).
$
Indeed $(1+x^2)/(2x)$ has derivative of
modulus between five and eight on this
range of $x$, up to the endpoint errors.
Throughout $abs(t)^2+abs(u)^2<=9 n^2$
the error $abs(theta_i u)$ in the first
form and its analogue on the second
side are at most $n^(-117)$.

Use roots $b_i^2=f_i$ on the weak sites.
The coupled equation will use the factors
$
       A_k=frac((b_k+b'_k)^4,16 b_k b'_k),
            quad p=product_(k=1)^m A_k .                     quad (8)
$
Use $p_1^*,p_2^*$ for the two products to
distinguish them from the sites. At launch
choose all roots positive and let $M$ be
the product $p_1^* p_2^*$ there. All factors
at launch are between fixed positive
constants, so $abs(log M)<=C n$.

On the entire indicated range any pair
satisfies $abs(f_k-f'_k)>=3 delta$.
Thus $b_k+b'_k$ cannot vanish, even if
one root is zero. In fact
$
        abs(b_k+b'_k)>=c delta/sqrt(n)
$
by factoring the difference of squares.

#pagebreak()
= The coupled curve

On the sphere with the weak roots adjoined
impose
$
                         p_1^* p_2^*=M .                     quad (9)
$
Clear the denominators. In the range of
page six, the product of all $4m$ roots
is bounded below in modulus by $n^(-C n)$
by (8), (9) and the bound there on each
sum. Thus there are no extraneous zeros
from clearing and
$
                        abs(f_i)>=n^(-C n) .                 quad (10)
$
Here use also $abs(f_i)<=C n$ for every
other index.

There is a smooth curve germ at the
chosen point. Before adjoining $w$ the
derivative of the left side of (9) in
$u$ is nonzero there. For the second
side each logarithmic derivative in
$u$ is
$
        4 frac(dot(b)_k+dot(b)'_k,b_k+b'_k)
                   -frac(dot(b)_k,b_k)-frac(dot(b)'_k,b'_k),
$
where dots denote the $u$ derivatives.
It is negative and bounded away from
zero by continuity from equal forms,
where the value is $-1/f_k$. The first
side contributes $O(n^(-100))$ per pair.
The $t$ derivative is likewise nonzero.
Hence $u$ is locally a nonconstant
holomorphic function of $t$. The function
$1-t^2-u^2$ has a simple zero at launch,
giving a smooth branched double cover.
Here $w$ is a local parameter. Both $t$
and $u$ vary on the resulting curve.

#pagebreak()
= A bordered surface

Take the irreducible curve through this
germ, with its normalization, and the
component through the launch of
$
                     abs(t)^2+abs(u)^2<R^2 ,
                quad 2 n<R<3 n .
$
Choose a regular level by Sard's theorem.
The closure is compact since all affine
coordinates are bounded here, by the
sphere equation and the quadratics, and
normalization is finite. The boundary
is analytic and nonempty, the latter
since $t$ varies. This defines $U,Q$.
The degree bound follows by Bézout from
the sphere, $4m$ quadratics and the
cleared equation of degree $O(n)$,
using the component of expected dimension.

On a neighborhood of the closed surface
take $r_i=sqrt(2x_i) lambda b_i$ at weak
sites in their own order. Strong sites
will all be in the plane of the weak sites,
at fixed positive distance from zero.
Their positive roots at launch continue
by the single branches on a fixed ball
about zero in $X$, since
$
                          norm(X)<=C n lambda .
$
Thus no further degree is required for
this surface. Even adjoining these roots
algebraically would cost at most $2^h$.

Every $T_i$ on the sphere is affine in
$t,u$ since $X dot X=2 lambda^2 (1-t)$.
Consequently the linear rank of the ratios
$G_i$ is at most three. We check equality
below. Within either side at most one
weak form can have modulus below $n^(-22)$
by page six. The strong anchor will have
$abs(T_1)$ bounded above and below by
positive constants, so (10) gives (1)
and the asserted bounds at launch.
#pagebreak()
= Checking the rank

The weak coefficient rows in (7) span all
three affine coordinates. For example take
two points on the first side with centers
a fixed distance apart, and any point on
the second side. The errors in the two
slopes are negligible in the determinant.

Moreover $1,t,u$ are linearly independent
on the curve. Otherwise $u=c(t-1)$ by the
launch and nonconstancy of $t$. We would
have $abs(c)<=C$ by the two derivative
estimates on page seven applied also as
upper bounds of order $n$ for logarithmic
derivatives of the entire product.
Continue along this line from $t=1$ to
a zero of a first-side affine form at
bounded $t$. Such a zero exists by (7).
Stay in a fixed bounded region, avoiding
the finitely many zeros of other forms
until the endpoint. None vanishes
identically by the launch values.
Equation (9) would continue along the
line with the chosen roots since it holds
as a germ there. This contradicts (10).
This proves the rank assertion.

We turn to the exit estimate. Its only
requirements on the strong anchor are the
single branch on the indicated small ball
and
$
                  abs(frac(r_1,r_(1)(Q))-1)<=1/100 .               quad (11)
$
They hold with $P$ large for the strong
sites specified below. Use $P>=5$ already.

#pagebreak()
= Many different neighborhoods

On side one say a pair is visited along
a path if $abs(t-a_k)<=100 delta$ somewhere,
and use $u$ in place of $t$ on side two.
Count each pair once. Write $j_1,j_2$ for
the counts at the end of the path.
We claim that any continuous path from
launch to the boundary has
$
                       j_1+j_2>=c n .                        quad (12)
$
In particular this uses no Brownian
estimate.

Indeed for an unvisited pair the ratio
$f'_k/f_k$ stays within $1/8$ of one by
page six. The ratio $b'_k/b_k$ is therefore
the branch near one, from the positive
choices. On side one we have at the end
$
                abs(A_k)>=c abs(t-a_k)
$
for every such pair. For a visited pair
we always have $abs(A_k)>=n^(-C)$ by
the last bound of page six and the
polynomial upper bounds on the roots.

The sum of $log abs(t-a_k)$ over any
unvisited sublist is at least $-C n$.
In order of increasing distance, the
first term is at least $-C L$, and
the $l$-th distance for $l>=2$ is at
least $c(l-1)/n$ by the spacing. Use
$sum_(j=1)^n log(j/n)>=-n$ by integration.
Thus
$
                   log abs(p_1^*)>=-C n-C j_1 L .
$
The same bounds hold on the second side.

#pagebreak()
= The exiting side

At least one of $abs(t),abs(u)$ exceeds
$n$ at exit. If it is $abs(t)$, the bound
on every unvisited pair on side one now
gives $abs(A_k)>=c n$. Thus
$
 log M>=m L-C n-C(j_1+j_2)L
$
by (9). The other case gives the same
inequality. This proves (12).

For either side we can work with a planar
Brownian motion, for example in $t$. Up
to a time change and the stop it is the
projected motion on our surface. Indeed
the real and imaginary parts of $t$ are
continuous local martingales of equal
quadratic variation and zero cross
variation. The clock is strictly increasing
almost surely before exit since the zeros
of the differential are isolated. Equivalently
one can use local conformal invariance
away from these polar points, allowing a
branch point at launch. The clock at exit
is finite on the compact closure with
a smooth metric and finite exit time.

Extend this planar Brownian motion after
the stop by independent increments up to
$abs(t)=4 n$. We use the time changed
filtration including all the original
information up to the current time,
and the independent continuation.
In particular the actual stop is a stopping
time and the planar future from any stopping
time before it has ordinary Brownian law
in this extension. No independence between
the two projections is assumed.

#pagebreak()
= Deeper visits

First prove (5). For side one start trials
on reaching $abs(t-a_k)=100 delta$ for
a new pair. In each trial use its first
form $f_k$ and stop on reaching either
$
              abs(f_k)=n^(-A-6), quad abs(f_k)=n^(-3)
$
or on actual exit, with $A>=30$. Only
reaching the outer circle strictly before
exit is a failure. No new pair can be
visited before the trial ends, by the
spacing and the $n^(-117)$ error in (7).
At entry $abs(f_k)$ is between $99 delta$
and $101 delta$.

At the stop $log abs(f_k)$ is between
$-(A+6)L$ and $-3L$, with the latter
value on failure. It is a bounded
martingale for the trial. Thus the
conditional probability of success is
at least a fixed $p_A>0$, since
$
    pp ("success" bar.v "entry data")>=
               frac(20 L-log 101-3 L,(A+6-3)L) .
$
This argument uses the actual form, even
for tests far below the perturbation error.
At an inner circle $abs(G_i)<=n^(-A-4)$
by (7) and the strong anchor bounds.
Only one success on this side may come
from exit alone.

By (12) at least one side has $k_0=floor(c n)$
entries for a sufficiently small $c>0$.
For each side pad the first $k_0$ trials
by successes if necessary. The probability
of fewer than $p_A k_0/2$ successes is
$e^(-c_A n)$ or smaller, by successive
conditional expectations of the exponential
of minus the number of successes. Indeed
each factor costs at most
$1-(1-e^(-1))p_A$. Sum over the two sides
and use the side needing no padding.
This proves (5).

#pagebreak()
= Excursions for the packet bound

We need more than (5) for (4). The time
of exit may depend on all the preceding
signs. Moreover the actual zeros sought
by the two members of a pair are slightly
displaced by the other coordinate.

Work on side one with the extended motion
of page eleven. Around each $a_k$ take
two disks of radii
$
                      100 delta, quad 200 delta .
$
The outer disks are disjoint for large $n$.
Erase each passage starting at an inner
circle and continuing to the outer circle
of that pair. More precisely take the first
inner hit, then the corresponding outer
exit, then the next inner hit of any pair,
possibly the same, and so on. This uses
only the planar motion, continuing past
actual exit. The passages are almost
surely finite in number by continuity
on the compact time interval.

Retain the exterior pieces and the entry
and exit locations of all the passages,
omitting the time spent in each passage.
Call this information the exterior data.
On these data each passage, given also
the full past up to its start, still has
the planar Brownian law to the prescribed
outer exit, conditional on its endpoint.

To justify the last assertion, at entry
use the strong Markov property of the
extended motion in the full filtration.
At the outer exit the remaining exterior
data have a law determined by this exit
position alone, again by the strong Markov
property. Factoring at these two stops
gives the assertion by disintegration.
The assertion applies to the passage of
any prescribed index if present, hence
also for the indices selected by the
exterior data below.

#pagebreak()
= A conditional sign bound

For a passage in pair $k$, consider the
ideal square root of $a_k-t$. For either
initial sign, both possible final signs
have conditional probability at least
$c_0>0$ *even counting only continuations
that avoid*
$
                     abs(t-a_k)<=n^(-60).                    quad (13)
$
Here and below conditional bounds on
endpoints are needed almost everywhere.

Indeed in the coordinate
$
                  sqrt(frac(a_k-t,200 delta))
$
the exit is on the unit circle and the
starting radius is $1/sqrt(2)$. The Poisson
density has fixed positive lower and upper
bounds, with the same boundary Jacobian
for the two signs. The chance to hit (13)
before exiting is $O(1/L)$ by the logarithm
on the planar annulus. From that small
circle the exit density in $t$, relative
to uniform angular measure, is bounded
by a constant. Thus discarding such paths
subtracts only $O(1/L)$ from each density
before conditioning. This proves the bound.

Away from (13), the quotient
$
                    f_k/(a_k-t)
$
is within $n^(-50)$ of one while the actual
motion runs. Hence the actual root $b_k$
determines an ideal root there, by dividing
by the square root of the quotient near
one. This identification commutes with
continuation. In particular, for any
prescribed sign of the ideal root at outer
exit, the conditional probability of
surviving that passage with the prescription
is at most $1-c_0$. For this upper bound
we may count all passages entering (13)
as successful. If the actual motion has
already stopped, the event of continuing
strictly beyond the passage is empty.

#pagebreak()
= A finite list of opportunities

We give details of the count for a packet
fixed in advance. The bound will be uniform
in this choice. In the exterior pieces
split the trace further, starting at the
first point of a piece and cutting whenever
the displacement from the latest cut
reaches $delta/10$. Restart on each new
exterior piece. The opportunities are
these short pieces and the erased passages
themselves. They are indexed using only
the exterior data. Include all endpoints.

The expected number of opportunities is
at most $n^C$. Indeed the planar motion
has expected time at most $C n^2$ before
reaching the last circle on page eleven,
by the squared radius martingale. Each
erased passage and each completed small
displacement in the exterior starts and
ends at ordinary stopping times. The
squared displacements have sum in expectation
at most $C n^2$ by the same martingale
applied to increments. Use first a finite
number of these intervals and then increase
it to include all of them. Every erased
passage has displacement at least
$100 delta$ and every completed displacement
has size $delta/10$. There is at most one
extra short piece per exterior piece.

Fix one opportunity. If it is a passage,
ignore its current pair. Consider every
other pair for which a passage has been
completed before this opportunity, allowing
equality at its start. Select just its
*last* such passage. For a short piece
starting at an outer exit include that
passage. All choices are determined by
the exterior data.

#pagebreak()
= Continuing the selected signs

For each selected pair the ideal first root
continues from its selected outer exit to
the opportunity by a rule known from the
exterior data. Indeed the path in between
lies outside its inner disk, up to possible
equality at endpoints, since there is no
further passage of this pair before the
opportunity. Inside any intervening erased
passage of another pair, the ideal root is
single-valued on the entire outer disk
there. Only the endpoints matter. Also
the opportunity itself lies in a disk
missing all the selected inner centers,
using radius $delta/10$ for a short piece.
All these continuations are away from the
cores (13).

Here is a bound for the possible prescriptions
on the selected outer exits if the packet
is reached during the opportunity before
or at actual exit. At the start of the
opportunity take either reference sign for
each continued ideal root, for instance
the principal one, and use its continuation
in that disk. Its argument changes by less
than $1/20$ there, by the radius bounds
and spacing. By (11), (13) and the positive
scalings, for the corresponding choice of
sign the direction of $v_i$ stays within
$1/10$ of that initial reference direction.

There are only polynomially many joint
words of 32 equal half-open sectors for
the $G_i$ on the sphere. In fact each has
the form $T_i/T_1$ for two affine functions
of $t,u$. After multiplying by $abs(T_1)^2$
the sectors and the individual packet
boundary directions squared are classified
by $O(n)$ real polynomial sign tests of
bounded degree in four real coordinates.
Use the sign-condition bound, or linearize
in the finitely many monomials and count
faces of a hyperplane arrangement.

#pagebreak()
= Applying the conditional bounds

For a fixed sector word refined by those
tests, the packet specifies each root sign
relative to the half argument in $[0,pi)$,
if possible. Indeed it suffices to cut the
argument of each square at the squared
boundary and the positive ray, retaining
the cuts themselves. The refinement
includes these rays. The resulting root
directions lie in intervals of length at
most $pi/32$. Thus each selected sign in
the disk on page sixteen is specified,
since the two choices have directions
in opposite intervals of radius $1/10$.
The continuation rule now specifies each
selected outer exit sign. In all there
are at most $n^C$ prescriptions per
opportunity.

Given the exterior data with $k$ selected
passages for this opportunity, each one
of these prescriptions has probability at
most $(1-c_0)^k$ together with survival
up to the opportunity. Indeed apply page
fourteen successively in chronological
order, with the prescribed signs fixed by
the exterior data. The incoming sign may
depend arbitrarily on the earlier passages.
Use survival up to and including each
selected outer exit, counting also a stop
there with the specified sign. The same
conditional bound applies, since avoiding
(13) and obtaining the other ideal sign
excludes this event as well.

If $j_1>=c n$ by actual exit, at the
opportunity containing exit at least
$c n-2$ pairs are selected. At a shared
endpoint choose the opportunity starting
there, including the current passage if
just entered. Sum the conditional bounds
over prescriptions and opportunities
and take expectations, using page fifteen.
This costs only a polynomial factor.
Do the same for the other side and apply
(12), reducing $c$. This proves (4).
#pagebreak()
= Projection fibers in one packet

We prove (3). For each of $t,u,w$ and
each weak root $b_i$, almost every fiber
meets a fixed packet in at most $n^C$
points. For a constant coordinate only
the energy statement is needed. We use
the argument on pages eleven to thirteen
of the #ro, with some details for our
different projections.

The direction constraint on $v_i$ for a
weak site is on $b_i/r_1$. The packet
therefore gives at most $n^C$ possible
ordinary half-plane packets for all the
$b_i$. To see this, keep the refined
sector words on pages sixteen and seventeen
for the $G_i$. Also record 32 sectors
for $T_1$ and the choice of sign of $r_1$
relative to the half argument. This is
still a polynomial list. Then each $v_i$
and $r_1$ lie in prescribed angular
intervals of length $pi/32$ each.
Thus $b_i$ lies in a prescribed interval
of length $pi/16$, contained in an open
half-plane. We may now use only the weak
packets.

For a fiber of $t$ or $u$ we have an
affine line in $(t,u)$. For a fiber of
$b_i$ take its square to get another
affine line. Allow both choices of $w$.
For a generic fiber of $w$ use the conic
$
                      t^2+u^2=1-w^2
$
parametrized by $t+ii u$ with $t-ii u$
given by division. In each case the $f_i$
are rational functions of the parameter
of bounded degree.

#pagebreak()
= Orders and argument variation

Work on one such line or conic. We count
the solutions of (9) in an open packet
of the $b_i$. It suffices to bound any
finite sample from a generic fiber.
We may discard the finitely many singular
points of our algebraic curve by avoiding
their projected values. We also avoid the
finitely many values that are constant
on components of the cleared system for
the projection in question. Near any sampled point this
system is a curve. Indeed the weak roots
are nonzero and (9) cuts the sphere by one
nontrivial equation on its local sheet.
Nonidentity on this sheet follows by
continuation back to the germ, or by
the pole at a simple form zero. If the
restriction to the parameter with the
chosen signs were identically satisfied,
the corresponding fiber curve would be
a component projecting to a constant.
Here for $b_i$ use the sign at the sample.
Consequently all zeros to be counted are
isolated on the parameter, with at most
a factor two for the choice of $w$.

We recall the interval estimate from the
#pc. For real analytic arcs use the
functional on complex analytic functions
$
 cal(L)(f)=integral_(f!=0) abs(dif arg f)
                    +pi sum_(f=0) op("ord") f .
$
For nonzero functions this is subadditive
under products. For a nonconstant function,
$cal(L)(f)<=pi+cal(L)(f')$ by real Rolle
on rotated imaginary parts and integration
in the angle. Work on open arcs, exhausting
them by smaller ones if needed.

#pagebreak()
= The argument principle

Cut out a domain about the sample in the
parameter sphere, avoiding all zeros and
poles of the forms and the forbidden rays
for the root packets. Use the contours
on pages five to eight of the #pc.
Explicitly the rays for the $f_i$ are the
squared boundaries of the half-planes.
Cut out narrow wedges and small and large
moduli for each $f_i$. These cuts can
retain the finite sample, with boundaries
avoiding zeros of the equation to count.
Constant nonzero forms use no cuts.
The contours for bounded degree rational
functions need not be circles. Here one
can use the algebraic arc version of the
interval estimate, as explained next.

On an open arc, with dots for derivatives
in an arc parameter, set $p=p_1^* p_2^*$.
Use
$
  cal(L)(p-M)<=pi+cal(L)(p)+cal(L)(dot(p)/p) .
$
If $p$ is constant on a component carrying
no sample we need no count there. The
factors in (8) give polynomial cost for
$cal(L)(p)$, and
$
 frac(dot(p),p)=sum_"pairs" lr((
  4 frac(dot(b)_k+dot(b)'_k,b_k+b'_k)
                   -frac(dot(b)_k,b_k)-frac(dot(b)'_k,b'_k))) .
$
Rationalize $b_k+b'_k$ by multiplying
by $b_k-b'_k$, cutting away any zeros
of $f_k-f'_k$ from the contours first.
No such difference vanishes at a sample.
The resulting sum has $O(n)$ terms, each
a rational coefficient times a bounded
number of roots. The logarithmic derivative
is not identically zero on a component
carrying a sample. We detail the uniform
cost on these arcs.

#pagebreak()
= Bounded degree arcs

In a planar parameter chart the contours
are real algebraic arcs of bounded degree,
since the forms are rational of bounded
degree. Add a large circle and avoid
infinity, changing chart first if needed
to keep the sample. Use generic levels
to avoid all zeros of interest and
singularities on each contour. This is
possible because there are only finitely
many isolated zeros, by algebraicity, and
the cut levels vary independently. The
discriminating cuts for the arguments can
use sectors narrower than $pi$. A real
ray of a rational function uses a line
through zero and a choice of side along
that line. Intersect and subdivide the
contours into polynomially many smooth
arcs, by the bounded degrees and Bézout.
Take connected regions containing the
sample points with the branches determined
by the packets.

On each arc we may use a real linear
coordinate as parameter after a rotation
and bounded further subdivision, using
the critical points on the defining curve.
Work on its irreducible complexification
containing the arc. Differentiation there
is a rational vector field of bounded
degree by implicit differentiation. Hence
a rational function of degree $s$ in the
two coordinates has at most $C s$ zeros
and poles counted with order on the arc
unless identically zero or undefined.
We use expressions defined generically
and apply this bound only to nonzero
functions, by Bézout. The same bound up to
a fixed factor holds for the argument
variation of a bounded degree rational
function, by counting intersections with
rotated real lines and integrating, using
real and imaginary parts on the arc.
Root arguments cost half as much.

#pagebreak()
= The interval cost

For clarity, take a linearly independent
basis from the terms of the sum being
estimated, with terms $g_1,...,g_r$,
$r<=C n$. They are analytic on the arc.
Products of a bounded number of roots
times bounded degree rational functions
have rational logarithmic derivatives
of bounded degree. Thus their successive
Wronskians have the form
$
     W_j=H_j product_(l=1)^j g_l, quad W_0=1 ,
$
with nonzero rational $H_j$ of polynomial
degree on the arc. Indeed after factoring
out $g_l$, each derivative increases the
needed denominator powers by a bounded
amount, using the vector field on page
twenty-one and the logarithmic derivative.
Use a common denominator per column.
The Wronskians are nonzero by analytic
independence, or by making constant column
combinations of distinct orders at one point.

Cut at the polynomially many zeros and
poles of the rational factors and the
terms. Successive division by a pivot
and differentiation use pivots
$g_1$ and $frac(W_j W_(j-2),W_(j-1)^2)$ for $j>=2$
by the Wronskian identity on page twelve
of the #ro. Each pivot and reciprocal
costs polynomial argument variation, by
the same rotated-line argument on page
twenty-one also for polynomial degrees.
Use the interval inequalities for the
divisions and derivatives. At cuts a
nonzero sum has order at most
$op("ord") W_r+r-1$, by using it as one
column. This too is polynomial by the
factorization. Hence all costs on page
twenty are polynomial. The argument
principle gives the stated fiber counts.

#pagebreak()
= The energy

The preceding estimates used only generic
fibers and counted the points on the
normalization. At a nonsingular point
the ambient coordinates, including the
choices of $w$ and of weak roots, already
determine the point. Thus the ordinary
area formula on the surface applies.

All $t,u,w,b_i$ have polynomial range
here. Hence on $U inter Pi$ their Dirichlet
energies are polynomial, by (twice) the
integral of the respective fiber counts.
This controls $X$ by page five. The coordinate
$z$, the strong roots and the coefficients
relating weak $b_i$ to weak $v_i$ are
holomorphic functions of $X$ on a fixed
neighborhood with uniformly bounded
first derivatives, by the construction of
the strong sites. All $G_i$ are also
controlled, either directly or by squaring
the $v_i$. The product rule proves (3).

We now choose the strong sites and charges.
The last part of the construction is a
modification of the #fx. In particular we
need all the roots, including the strong
ones, to be covered by the estimates just
proved. We retain the common plane to keep
the rank at most three. This changes the
argument for mixed four-column margins.
#pagebreak()
= All four-column margins

For the $h$ strong sites take the nodes
of the #sc,
$
 t_j=frac(3+cos(pi j/(h-1)),2), quad 0<=j<h, \
 a(t)=2(t,t^2,0), quad p(t)=frac(a(t),norm(a(t))^2), \
                   p_j=p(t_j), quad d_j=norm(p_j).
$
Use local indices here. We have
$1/10<=d_j<=1/2$. The determinants after
dropping the zero coordinate are bounded
below in modulus by $n^(-C)$ for any four
strong sites or for three strong sites
and infinity. Indeed page three of the
#sc gives the Vandermonde times positive
factors and the gaps are at least $c/n^2$.
These determinant calculations do not
require odd $h$.

For a mixed determinant let the weak sites
vary independently in the boxes of page
five. The result is a polynomial of
bounded degree in at most eight real
variables. In the physical coordinates
of those sites at least one coefficient
has modulus at least $n^(-C)$. Indeed
one can complete the fixed columns by
strong sites to a determinant of this
size, with all the completing coordinates
bounded by one. This includes the case
of no fixed columns.

Map each variable from $[0,1]$ to its
prescribed interval. Some new coefficient
still has size at least $n^(-C')$, since
the inverse affine substitution has
polynomially bounded coefficients. Here
$P$ is any fixed integer, chosen before
the perturbations.

#pagebreak()
= Simultaneous choice of sites

For example take in each unit interval a
uniform independent grid choice from
$N=n^8$ equally spaced points. For any
one of the determinant polynomials there
is a fixed $C''$ such that
$
       pp (abs("determinant")<n^(-C''))<=C/N .
$
In one variable of degree at most $d_0$,
$d_0+1$ bad points give by Lagrange
interpolation a bound
$C N^(d_0) n^(-C'')$ on every coefficient.
This contradicts the lower bound with
a sufficient choice of $C''$. Induct on
the number of variables by taking a
coefficient in the last variable with
a large coefficient in the earlier ones.
First apply the previous step of the
induction to this polynomial in the
earlier variables. Outside its exceptional
event use the one variable argument with
the resulting lower bound. All degrees
and numbers of steps are bounded, giving
the asserted uniform constants.

There are $O(n^4)$ determinants, so some
choice meets all these bounds. All column
norms are bounded. The determinant estimates
give the required least singular values,
including the column at infinity. In
particular the sites are distinct.

All arguments about the surface up to
this point worked for any such choices,
using the actual perturbed linear forms
in (9). This is why a lower bound for a
weak square on the much smaller scale
in (10) suffices.

#pagebreak()
= A flat background

We recall the strong list calculation on
pages seven and eight of the #fx. Initially
set the charges at the strong nodes to
$d_j mu_j$ with $mu_j=(-1)^j$ and both
endpoints halved. On a fixed complex ball
about zero their potential with the positive
branches is bounded by $C n$. Its Taylor
coefficients of degree $k$ vanish if
$2k<h-1$. Indeed the homogeneous part
of degree $k$ uses polynomials of degree
at most $2k$ in $t_j$ from
$
    (1-2a(t_j) dot X+norm(a(t_j))^2 X dot X)^(-1/2).
$
These moments against $mu_j$ vanish by
the cosine sum in the #sc. For either
parity of $h$, one can sum over the full
period $2(h-1)$ and divide by two, using
cosine frequencies below $h-1$.

Put
$
                B=b+10, quad eta=n^(-B n) .
$
Choose $P$ sufficiently large in terms of
$B$, for instance $P>100 B$. On the ball
$norm(X)<=100 n lambda$ the initial strong
potential and field then have norms at
most $eta^3$. Indeed the vanishing extends
through degrees at least $n/7$ for large
$n$ before differentiation, since
$h>=n/3$. Use the Taylor tail on the fixed
ball or the bound $n^C (C' n lambda)^(n/7-1)$.
This fixes $P$ for the margin argument.
In particular the field and its derivative
vanish at zero.

#pagebreak()
= A simple physical zero

Select the two endpoint nodes and one
nearest the midpoint of $[1,2]$. Solve for
bounded real $u_j$ supported there with
$
         m_k=sum_j u_j t_j^k, quad
              m_1=m_2=0, quad m_3=1 .
$
The system is Vandermonde with nonzero
node factors and bounded inverse. We have
$m_4=tau$, the sum of the three nodes,
by reducing the fourth power. Add
$eta d_j u_j$ to the strong charges.
The strong field still vanishes at zero
since $sum_j u_j a(t_j)=0$. Its derivative
there is now
$
 eta sum_j u_j (norm(a(t_j))^2 I-3a(t_j)a(t_j)^"T")
   =4 eta mat(tau,-3,0;-3,-2tau,0;0,0,tau) .
$
The least singular value is at least
$c eta$ as $tau$ is bounded above and
below by positive constants.

Give every weak site charge $n^(-2 n^2)$.
Its distance at launch is at least
$c lambda$ by (7), so all weak terms
in the field and derivative there sum
to at most $n^C n^(-2n^2)$ in norm.
The field at zero is planar. Correct
the charges of two of the selected strong
nodes by $O(n^C n^(-2n^2))$ to restore
the exact field equation, using their
independent site vectors with bounded
inverse in the plane. This preserves a
least singular value of at least $c' eta$.

Divide all charges by the largest magnitude
and choose a maximizing site as anchor.
All strong magnitudes stay bounded above
and below by positive constants. Thus all
depths are at most $n^3$ and (11) holds.

#pagebreak()
= Uniform smallness

On balls of radius $n lambda$ about the
positions on the closed surface, the
strong field and potential are bounded by
$C eta$ after the corrections. Indeed the
positions have norm below $20 n lambda$
by page eight, and all strong branches
continue on a fixed ball. Both changes
between $X$ and $z$ have uniformly bounded
derivatives on fixed small neighborhoods
there since the anchor is a fixed distance
away. The bounds apply also to the strong
terms of $H$ by page two.

For weak terms, (10) gives balls of radius
$n^(-C_2 n)$ on which each square changes
by less than half its initial modulus.
Use $C_2$ sufficiently large for either
coordinate system. On these balls the weak
terms of $V,F,H$ have norms at most
$n^(-2 n^2+C_3 n)$, by their explicit
formulas. These estimates are uniform
in all local sign choices for weak sites.

Cauchy's inequalities give bounds for
derivatives of order $k$ of
$
        C eta k! n^(C_4 k), quad
                   k! n^(-2 n^2+C_3 n+C_4 n k)
$
for the two lists, respectively. Take
$gamma>0$ sufficiently small after all
constants are fixed. For $k<=gamma n$
both bounds are at most $n^(-(b+3)n)$.
The product rule for $cal(B)$ costs at
most $2^k$ in addition to squaring the
bound. This proves (2) and completes
the theorem.

#pagebreak()
= Scope

The #de has no handles, and the #hv
imposes a superexponential degree cost
there at exponential spreading. Here the
coupled equation has only linear degree
in the root coordinates. Total area
can be exponential and area in a single
packet is polynomial. The critical
height sum (6) is necessary even at
this degree and with these area bounds.

The #ro keeps a prescribed harmonic
quantity positive and shows exponential
spreading conditional on success. The
other exits can be favorable for packet
concentration in that problem. Equation
(9) lets either side spend the corresponding
reserve, but the other side must compensate.
The price of doing so is observed on the
full exit law.

In the #pa the surface is cut by two
rows of the Coulomb field. Our construction
does not impose these rows. In
fact the next three pages show that no
single nonzero constant row applied to
$H$ vanishes identically on our germ.
We also quantify this for approximate
vanishing. The bound (2) is for a given
$b$. The polynomial margin power may
depend on $b$. On pages thirty-three to
thirty-five we give the variant with a
field level at exit.

Thus to use the area per packet to improve
the count one would need more information,
for example from the exact polar equations
or from confinement at higher precision.

#pagebreak()
= The limiting germ at launch

For $(t,u)$ in a fixed small polydisk
about $(1,0)$ use the initial branches in
(8). Take the log of each factor real at
launch. Uniformly on a smaller polydisk
$
   frac(log(p_1^* p_2^*),m) -> J(t)+J(u), \
  J(x)=integral_0^1 log(a(s)-x) dif s, \
        a(s)=frac(1+y(s)^2,2y(s)), quad y(s)=1/4+s/20 .
$
Indeed both members of a pair converge
to the same form at the corresponding
$s=k/m$, with uniform errors tending to
zero. For equal roots the factor (8)
is the form itself. Apply Riemann sums
with the fixed branches. This also gives
convergence of derivatives on smaller disks.

Thus locally (9) has a graph $u=u_n (t)$
converging to the germ $u=U(t)$, here using $U$ for a function,
through
$(1,0)$ given by
$
                  J(t)+J(U(t))=J(1)+J(0).
$
Use the logarithmic equation with the
launch value subtracted and no change
by a period. Indeed $J'(0)!=0$.
The implicit graphs exist and converge
on a fixed smaller disk by Rouché on
small circles about the limiting graph.
We have $u_n (1)=U(1)=0$.

On adjoining $w$ there is likewise a
fixed disk about zero in $w$ on which
the graph coordinates
$
                 Z_n=(t-1,u_n (t),w)=X/lambda
$
converge to $Z=(t-1,U(t),w)$ with the
sphere equation imposed, using the simple
zero on page seven. These disks are inside
our surface. We use a smaller closed
disk for the remaining comparisons.

#pagebreak()
= No conic through the germ

No nonzero polynomial of degree at most
two vanishes on $(t,U(t))$. To prove this,
continue along $1<t<a(1)$. There $J(t)$
decreases to a finite limit and
$
                  -J'(t) asymp log(1/(a(1)-t))
                              quad "as" quad t -> a(1) .
$
Indeed $a$ decreases with speed between two
fixed positive constants, so this follows
by integration using $a$ as variable.
The logarithm itself is integrable to
the endpoint. On the negative half-line
$J$ has nonzero derivative and increases
to infinity as its argument decreases.
Thus $U$ continues to a finite negative
limit $U_0$, with derivative negative and
of modulus comparable to the same divergent
logarithm.

Put $h=a(1)-t$ and $k=U(t)-U_0$.
Then $k$ is between positive constant
multiples of $h log(1/h)$ near zero.
In a polynomial relation in $h,k$ take
the terms of lowest total degree and in
those the one with largest power of $k$.
It dominates all the others in modulus
as $h$ decreases to zero. This contradicts
the relation.

Consequently the only polynomials of
degree at most two vanishing on $Z$ are
multiples of
$
                       Z dot Z+2 Z_1 .
$
Indeed reduce the third coordinate to
power at most one using this relation.
The odd and even parts vanish separately
since both signs of $w$ occur. Their
coefficients vanish by the planar assertion.

#pagebreak()
= Separation from the polar equations

Let $D$ be the matrix on page twenty-seven
without $4 eta$, at the limiting
$tau=9/2$. It is invertible with three
distinct eigenvalues, since the two by
two block has distinct nonzero eigenvalues
different from $tau$. The six entries
$
                          D Z, quad Z times D Z
$
are linearly independent over the constants.
In a real orthonormal eigenbasis the three
quadratics are nonzero multiples of the
three mixed products. Their span cannot
contain the quadratic part of the sphere
relation. Use page thirty-one and then
invertibility for the linear part.

Let $c_n$ be the common charge normalization
factor of page twenty-seven, bounded above
and below by positive constants. Uniformly
on the fixed disk of page thirty,
$
            frac(F,4 c_n eta lambda) -> D Z .
$
Indeed the initial strong background costs
$O(eta^3)$, the strong correction has linear
part as on page twenty-seven with remainder
$O(eta lambda^2)$, and the weak terms and
final adjustment are negligible by page
twenty-eight. Thus the normalized pair
of three-vectors
$
             frac((F,X times F/lambda),4 c_n eta lambda)
$
converges to the indicated six functions.

By independence and compactness of the
unit row sphere, every unit complex row
has a combination of these normalized
entries bounded below in supremum norm
by $c>0$. By page two this gives
$
        sup_"disk" abs(R H)>=c' eta lambda^2, quad norm(R)=1.
$
Indeed removing the anchor cross term
is a bounded invertible row operation,
$abs(r_1)$ is bounded below and rescaling
the last block costs only $lambda$.
This proves the claimed separation.

In fact the same lower bound, with a
smaller constant, holds for the maximum
along any path from the launch leaving
the disk. For each limiting unit combination
one can choose an interior centered circle
where its modulus has positive minimum,
by isolated zeros. Finitely many such
choices suffice by continuity and compactness.
Use uniform convergence, and note that
every such circle must be crossed.

#pagebreak()
= Stopping at a field level

*Corollary.* With the same data we can
replace $U$ by the component through $Q$ of
$
                 norm(H)<r, quad c eta lambda n<=r<=C eta lambda n
$
in $U$, for a regular level in this range.
Its closure is interior to $U$. All the
conclusions on pages three and four hold
there, including the exit estimates and
the critical point bound for the new
Green function. We also have the bounds
of the #pa on this domain, as specified
on the next two pages.

Indeed let $D_n$ denote the matrix of
page twenty-seven without $4 eta$. As
in the normalization on page thirty-two,
$
               F=4 c_n eta D_n X+o(eta lambda)
$
uniformly on the entire closed surface.
Use the same remainder estimates with
$norm(X)<=20n lambda$, including the bound
$O(eta n^2 lambda^2)$ for the Taylor remainder
of the strong correction. The matrices
$D_n$ have bounded norms and inverses.
By page two and the anchor bounds we have
$
 c eta norm(X)-o(eta lambda)<=norm(H)
                      <=C eta norm(X)+o(eta lambda) .
$
At the original boundary $norm(X)>=n lambda$.
Choose a sufficiently small fixed $c_1>0$
and a regular level in
$(c_1 eta lambda n,2 c_1 eta lambda n)$.
This proves compact containment. On reaching
that level we have $max(abs(t),abs(u))>=c' n$
by the sphere equation. This suffices on
page eleven and hence for (4), (5). Other
estimates restrict to this component, and
(6) follows as on page four. The fixed
launch disk used on page thirty-two still
belongs to this component for large $n$.

#pagebreak()
= The full area estimate

Write $U_r$ for this component. On the
whole original surface, put
$
 W_i=frac(r_1 q_i,r_i^3)
         (X-p_i,-(X-p_1) times (X-p_i)), \
              Phi=(z,H,H/r,(v_i,G_i,W_i)_i).
$
Then for any packet,
$
         integral_(U inter Pi) norm(grad Phi)^2 dif A<=n^C .   quad (14)
$
Indeed all the $W_i$ have uniformly bounded
derivatives with respect to $X$. For strong
sites this is immediate, and for weak sites
use page twenty-eight. For $H$ the derivative
bound there can be taken to be $n^C eta$
in total. Thus even for $H/r$ it is polynomial
since $1/lambda=n^P$. Now apply (3).

Let $dif s$ be arc length on $partial U_r$.
We claim the measure
$
        dif mu_r=frac(1,2pi) norm(grad log norm(H)) dif s
$
satisfies $mu_r (Pi)<=n^C$ in each packet.
First cover the part of the packet on the
surface by polynomially many products of
closed angular intervals of length $pi/32$,
using the refined sector words of pages
sixteen and seventeen. For each such product
we will cut off in angular intervals with
a fixed extra margin. Tiny moduli require
separate attention.

#pagebreak()
= Boundary flux

Use one of these products. For each $i$
take a smooth angular cutoff in $[0,1]$,
one on its interval and supported strictly
inside the concentric open half-plane.
In the $v_i$ plane replace it smoothly by
one for $abs(v_i)<=n^(-C_0)$, using the
angular cutoff unchanged above $2n^(-C_0)$.
Choose $C_0$ large enough that at most two
entries can be in the modified range by
(1). The product $chi$ of these cutoffs
has gradient bounded by $n^C norm(grad Phi)$.
Its support is covered by a polynomial
list of packets. Use the enlarged
half-planes with
at most two exceptions, for which four
directions each suffice. Take the union
over choices of exceptions.

Put $h=norm(H/r)^2$. On the new boundary,
$partial_nu h=2 norm(grad log norm(H))$
for outward normal $nu$. Green's formula gives
$
  4 pi integral chi dif mu_r=
        integral_(U_r) (chi Delta h+grad chi dot grad h) dif A .
$
Here $abs(Delta h)<=C norm(grad Phi)^2$ by
holomorphy, and $norm(grad h)<=2 norm(grad Phi)$
in $U_r$. Use (14) on the covering list
to bound the right side by a polynomial.
This proves the claim after summing over
the narrower products.

As usual $mu_r$ dominates the sum of exit
laws from zeros of $H$ in $U_r$, weighted
by orders. Indeed integrate the Laplacian
of $log(norm(H)/r)$ against a nonnegative
harmonic extension. Its zero boundary value
leaves the stated flux, and each zero gives
a mass of $2pi$ times its order in addition
to nonnegative interior curvature. This
comparison is on our auxiliary curve at the
small level $r$, with the separation from
exact polar rows proved on page thirty-two.
