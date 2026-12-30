#set document(title: "A harmonic wall on a sparse model of sign exchange")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let am = link("maxwell-active-minors.typ")[active pole proof]
#let fp = link("maxwell-folded-priority.typ")[folded test]
#let re = link("maxwell-ramified-exchange.typ")[ramified example]
#let gl = link("maxwell-green-levels.typ")[Green level theorem]
#let ii = math.upright("i")
#let pp = math.bb("P")
#let ee = math.bb("E")
#let arg = math.op("arg")
#let grad = math.nabla

= A harmonic wall on a sparse model

The #gl gives a way to reach a short list of
square root packets when a desired exit event
has large probability on the base surface.
Can we instead impose a harmonic wall depending
on the lift? Suppose the wall function is between
zero and one and starts within $n^(-10)$ of one.
We only ask to reach exit with the function
strictly positive.

We give a negative answer for the surface step
in isolation. We use a sparse version of the
#re. Few roots are needed to define the base
curve. They force visits near large groups of
additional sites. With high probability the
visits give many chances for signs to change.
A harmonic function on the lift can then
discard *every* likely packet, at little cost
to the total probability.

The squared distances on the base are genuine
Coulomb polynomials on a null cone. We can also
make the wall function affine in the logarithm
of one tiny squared distance off that cone.
The marks and polar equations of a Coulomb
count play no role here. In particular the result
does not assert failure along a stationary field.
We specify the precise connection with the
#fp below. All results are on paper.

#pagebreak()
= Data

Use $n$ large, $ell=log(n+2)$ and
$m=ceil(10^(-4)ell)$. Fix $a>=2$. Constants
$C,c>0$ may vary and may depend on $a$.
Take real sites $p_l$ in the unit ball of
$RR^3$, with $p_1=0$, and use
$
 G_(l)(z)=1-2 p_l dot z+norm(p_l)^2 z dot z, quad
                        z in CC^3 .
$
The dot product is bilinear. Norms are Hermitian.
Choose $j=2$ and write $y_j=p_j/norm(p_j)^2$.

Use a connected compact bordered Riemann
surface with analytic boundary and interior $O$.
Our holomorphic functions extend across the
boundary. At the start $Q$ use Brownian motion
in any smooth conformal metric, to first exit.
The motion lifts to unramified finite covers
and can be stopped earlier.

On the base use two complex spinor coordinates
$Y=(Y_1,Y_2)$ with
$
 z=y_j+(t,u,w), quad
 (t,u,w)=(Y_1^2-Y_2^2,ii(Y_1^2+Y_2^2),2Y_1Y_2), \
              rho=sqrt(abs(t)^2+abs(u)^2).
$
Thus $G_(j)(z)=0$. Use roots $v_l^2=G_(l)(z)$ for
$l!=j$, with $v_1=1$, and a specified lift
of $Q$. Let $V$ be the connected component of
this cover containing the lift. We also write
$Q$ for lifted points. A packet prescribes
one open half-plane through zero for each root.
We allow half-open versions including one
boundary ray. In particular the conclusions
apply to angular windows of tolerance $pi/5$.

#pagebreak()
= The sparse model

*Theorem.* There are data as above satisfying
the following. Any four distinct columns among
$
             (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-C)$,
using the zero middle block in the last column.
On $overline(O)$ we have $rho<=3n$, $rho(Q)=1$.
The $G_(l)(z)$ for $l!=j$ never vanish there,
are polynomially bounded and have at most two
moduli below $n^(-C)$ at once. For a list $I$
of $4m$ indices the roots already exist on $O$
and their squares have moduli at least $n^(-C m)$.
The base area is polynomial, with
$
    integral_O (norm(grad Y)^2+
             sum_(l!=j) norm(grad G_l)^2)<=exp(C m).          quad (1)
$
Integrals of squared gradients use conformal area.

There is a connected open region $W$ in $V$
containing $Q$, compactly contained in $V$.
On $W$ there is a harmonic $0<h<=1$ continuous
up to the boundary, satisfying
$
    h(Q)>=1-n^(-a), quad h=0 quad
                    "on " partial W inter {rho<=n}.           quad (2)
$
For *every* packet $Pi$, with one common $W$,
$
 pp_Q (exists tau<=tau_W : rho(tau)>=sqrt(n),
                   h(tau)>0, v(tau) in Pi)<=e^(-c n).        quad (3)
$
Here $tau_W$ is first exit and the event means
a visit at any time, including exit. Thus even
the freedom to stop at any of these outer radii
does not suffice. Yet the probability of
$h>0$ at exit is at least $1-n^(-a)$.

#pagebreak()
= Strength and scope

We also realize (2), (3) on a finite unramified
cover of $W$, with
$
      s_j=-log abs(G_(j)(z')), quad h=c_1 s_j-c_2, quad
                     c_1>0,                                   \
 e^(-n^C)<=abs(G_(j)(z'))<=e^(-n^(a+4)), quad
                norm(z'-z)<=e^(-n^(a+4)/2).                 quad (4)
$
Here $z'$ is holomorphic with actual holomorphic
square roots, and (3) holds for packets of these
roots too. There is no bound on the auxiliary
cover degree in (4). The slope $c_1$ can have
order one or order $n^(-a-4)$, at choice.
We retain (1) on the *original* base.

At each radius between $sqrt(n)$ and
$n$ the failure of descent occurs on typical
fibers, as made precise below. The start can
also vary over a small disk.

These assertions concern the surface step on
pages twenty-eight through thirty-one of the
#am. We will also realize all the abstract
hypotheses for the band test on pages two
through six of the #fp, with $j$ omitted and
the other roots perturbed as in (4). The probe
is a high power of an elimination polynomial.
It is an auxiliary function and does not
come from a Coulomb field. There is no
real launch condition here and no equation
involving a Coulomb strength. The levels in
(3) are radial. We make no claim about all
intermediate levels of a Green function.

The proof first constructs the surface and a
list of words to exclude. We will obtain an
estimate on the complementary words even
*before* applying any harmonic wall.

#pagebreak()
= Positions of the sites

Put $y_j=(0,0,2)$. Construct the other $n-2$
inverted sites on two sides,
$
  y_l=y_j+2d_l (1,theta_l,0) quad "or" quad
          y_l=y_j+2d_l (theta_l,1,0), \
    p_l=y_l/norm(y_l)^2, quad A_l=d_l (1+theta_l^2).
$
Use $p_j=y_j/norm(y_j)^2$. On the cone,
$
  G_l=frac(4d_l,norm(y_l)^2) f_l, quad
  f_l=A_l-t-theta_l u quad "or" quad A_l-u-theta_l t.          quad (5)
$
Use $Delta_0=n^(-20)$. On
each side choose $m$ nominal centers $a_k$ in
$[1.7,2.3]$ with spacing at least $1/(3m)$.
Use two monitors per center with nominal
$d_l=a_k,a_k+6Delta_0$. These give the list $I$.
Take an integer $A>=10$ fixed sufficiently
large in terms of $a$. At each center use
$A$ groups of remaining sites, called
spectators. Set
$
   lambda=6/A, quad R_h=n^(-12+(h-1)lambda), quad
                                   h=1,...,A .
$
Distribute the spectators as evenly as
possible among all $2m A$ groups. Each has
between $n/(4m A)$ and $n/(m A)$ sites.
In group $h$ take equally spaced nominal
$d_l$ spanning $[a_k+R_h,a_k+2R_h]$.
Distinct spectators on a side are spaced
at least $n^(-14)$ for large $n$.

Perturb $d_l$ and $theta_l$ from these values
and zero respectively by at most $n^(-120)$.
Thus $A_l$ is within $2n^(-120)$ of the nominal
value, and the error in $f_l$ from omitting
the slope is at most $3n^(-119)$ for $rho<=3n$.

#pagebreak()
= The margins

We can choose rational perturbations of
polynomially bounded height so that among
the inverted sites, including $y_j$, no
three are collinear and no four concyclic.
Indeed at each stage exclude the finitely
many lines and circles from earlier choices,
and the earlier points. One can use a planar
rational grid in each allowed box in the
plane at height two. Such a box contains a
square of side $c n^(-120)$ in planar coordinates
by the parametrizations. A grid with $n^5$
points per side suffices since each forbidden
curve occupies at most $O(n^5)$ points and
there are $O(n^3)$ curves.

Swap the first and last coordinates of the
site columns and rescale by bounded factors.
This gives the columns for the inverted sites,
the origin and infinity. Four ordinary sites
in the plane give full rank by nonconcyclicity.
Three in that plane together with the origin
are affinely independent. With infinity the
test is noncollinearity, which also holds for
the origin and two distinct sites in the plane.
Rational height and fixed dimension give the
stated polynomial margin.

For $rho<=n^3$ at most one square on each
side can have modulus below $n^(-30)$ by
the spacings. This verifies the small-square
test also on an enlarged spinor box containing
our range. The square with index one is
constant. At launch use
$
                       t=1, quad u=0, quad w=ii ,
$
with either compatible spinor, and all
positive roots in (5). These positions on
the cone are complex.

#pagebreak()
= Coupling only the monitors

Adjoin the $4m$ monitor roots $b_l^2=f_l$.
For each monitor pair with roots $b,b'$ use
the factor of the #re
$
                 B_k=frac((b+b')^4,16 b b') .
$
Write $P_1,P_2$ for the products of the
$m$ factors on the respective sides. Impose
$
                        P_1 P_2=M,                            quad (6)
$
where $M$ is the value at launch, so
$abs(log M)<=C m$. In $rho<=3n$ the difference
of paired squares has modulus at least
$5Delta_0$. In particular
$
                    abs(b+b')>=c Delta_0/sqrt(n) .
$
After clearing denominators in (6), the product
of all monitor roots has modulus at least
$n^(-C m)$ by this inequality. No monitor
vanishes. The polynomial individual upper bounds
now imply the asserted lower bounds on $I$.

The launch lies on a smooth curve. Indeed
$t,u$ give local coordinates before (6) since
$w!=0$ and the spinor map is locally invertible
on the punctured cone. For differentiation
in $t$ the logarithmic derivative of each
first-side factor is
$
       4 frac(dot(b)+dot(b)',b+b')-
                       frac(dot(b),b)-frac(dot(b)',b') .
$
At launch it is negative and bounded away
from zero by continuity from coincident forms
with zero slopes, where it equals $-1/f_l$.
The other side contributes $O(n^(-120))$
per factor. Interchange sides for $u$.
Both projections vary, and the implicit
graph at launch has a disk of fixed positive
radius in $t$. Indeed the logarithm of
$frac(P_1 P_2,M)$ divided by $m$ has uniformly bounded
second derivatives in a fixed bidisk there.

#pagebreak()
= The base domain

Take the normalization of the irreducible
algebraic curve just specified through the
launch. Its degree in the displayed affine
embedding before normalization is at most
$exp(C m)$ by Bézout, using the monitor
quadratics in spinor coordinates and the
cleared equation of degree $O(m)$. Put
$
 D=(t+ii u) product_(l " spectator") f_l, quad
 N=n^(a+4) .
$
Take for $O$ the component at launch of
$
        frac(rho^2,4n^2)+frac(e^(-2N),abs(D)^2)<r_0 ,
                         quad 5/4<r_0<3/2 .                 quad (7)
$
Choose a regular value. The closure is compact
since all affine coordinates are bounded,
including the spinor by its formula, and
normalization is finite. The boundary is
analytic. The domain contains a fixed smaller
launch disk. Throughout the closure
$
 abs(D)>=e^(-N)/2, quad
 min(abs(t+ii u), min_(l " spectator") abs(f_l))>=e^(-2N) .    quad (8)
$
Take $V$ as on page two. The projection to
$O$ is an unramified finite cover extending
across the boundary, since all squares are
nonzero.

The holomorphic coordinates and squares have
valence at most $exp(C m)$ on $O$ when
nonconstant, by the degree bound. The planar
area formula gives (1). Also for $g$ the
positive Green function from launch and
$delta=n^(-C)$ one has
$
 sum_(l!=j) integral_(abs(G_l)>=delta) g
                    frac(norm(grad G_l)^2,abs(G_l)^2)
                           <=C n ell^2 .
$
Apply Green's formula to the smoothed square
of $(log abs(G_l)-log delta+2)_+$ as on
page twenty-nine of the #am.

#pagebreak()
= The price of large radius

Run Brownian motion on $V$ up to exit. Its
projection onto $O$ has base exit law.
The probability of reaching $abs(D)<=e^(-N/2)$
is at most $C n ell/N$. Indeed $log abs(D)$
is harmonic, bounded above by $C n ell$ and
at least $-C n$ at launch. Stop at first hit
or exit and use this upper bound. This cost
is $o(n^(-a))$.

Now consider *any* continuous path from launch
to $rho>=sqrt(n)$ in the closure. Count a visit
to monitor pair $k$ on side one when
$abs(t-a_k)<=100Delta_0$, and likewise in
$u$ on side two. Let $j_1,j_2$ count distinct
pairs visited up to the given point. We claim
$
                          j_1+j_2>=c m .                      quad (9)
$
For an unvisited first-side pair $f'_l/f_l$
remains within $1/8$ of one, writing $f'_l$
for the partner. Thus $b'/b$ stays near one,
using the launch signs. It follows that
$abs(B_k)>=c abs(t-a_k)$ there. Even a
visited factor has modulus at least $n^(-C)$
by the sum bound on page seven.

The sum of $log abs(t-a_k)$ over unvisited
pairs is at least $-C m-C ell$, since the
first distance in increasing order is at
least $100Delta_0$ and distance number $l>=2$
is at least $c(l-1)/m$. Use
$sum_(r=1)^m log(r/m)>=-m$. Thus
$log abs(P_1)>=-C m-C(1+j_1)ell$ and likewise
on the second side. On the side reaching
modulus at least $sqrt(n/2)$ every unvisited
factor is at least $c sqrt(n)$. Equation (6)
therefore proves (9), with $c$ absolute
independent of $A$ for large $n$.

#pagebreak()
= Trials after penetration

Use the projection in $t$ and extend it as
ordinary planar Brownian motion to $abs(t)=4n$
after the actual stop. This uses the time
change of page eleven of the #re. The two
real coordinates are continuous martingales
with equal quadratic variations and zero
cross variation, and the holomorphic projection
is nonconstant. Its clock is strictly increasing
before exit almost surely since critical points
are isolated. In the changed filtration, with
the independent continuation, the strong Markov
property holds including the whole actual past.
Use $u$ separately without requiring independence.

Run first-side trials up to first reach of
$rho>=sqrt(n)$ or actual exit, whichever is
earlier. Start a trial at the first visit to a
new monitor pair. End on leaving the disk of
radius $n^(-3)$ about $a_k$, or at this stop.
Another pair cannot be newly visited before
the trial ends.

In each trial use $A$ stages. Stage $h$
runs from the preceding end, or trial
start for $h=1$, until reaching radius
$
                      B_h=R_h n^(lambda/2)
$
about $a_k$, with the same stop. The trial
may continue after the last stage. At the
start of a stage the distance from $a_k$
is at most $R_h/4$. For each spectator in
group $h$ use the disk of radius
$r=n^(-16)$ about $A_l$.

First consider the continued projection
until radius $B_h$ without the early stop.
For a given spectator the conditional hit
probability lies between
$
 frac(log(B_h/(6 R_h)),log(B_h/(2r))) quad "and" quad
 frac(log(4B_h/R_h),log(2B_h/r)) .
$
Use concentric annuli at $A_l$ of outer
radii $B_h/2$ and $2 B_h$ respectively.
Both ratios are between $c lambda$ and
$C lambda$ with absolute constants for
all sufficiently large $n$ at fixed $A$.

#pagebreak()
= Amplification in the rings

Write $g$ for the group size in this stage,
and $X$ for the fraction of its spectator
disks visited in the continued projection.
We claim, conditionally on the stage start,
$
          ee X>=c lambda, quad ee X^2<=C lambda^2
$
with absolute constants. The preceding page
gives the first bound. For the second, after
one disk is reached the chance of another
specified hit in the stage is at most
$
    frac(log(4 B_h/abs(A_l-A_(l'))),log(2B_h/r))
       <= C (lambda+frac(log(C g/j'),ell)),
$
where $j'$ is the difference in position
in the equally spaced group, taken positive.
Indeed use the larger annulus as before and
spacing at least $c j' R_h/g$ after perturbation.
Averaging over other disks gives $C lambda$,
by the same log sum as on page nine.
Sum over ordered hits in both possible
orders using the strong Markov property.
The diagonal in the second moment adds
only $C lambda/g$, proving the claim.

By Cauchy–Schwarz there is an absolute $p_0>0$
such that $X>=c lambda/2$ with probability
at least $p_0$. In the actual stage count this
many visits as success, and also count any
early stop in the stage as success. This
retains the lower bound.

The use of the second moment is important.
We want the probability estimate uniform as
we increase the fixed ring count $A$. A bound
only by the mean of the fraction would lose
a factor $A$ in the probability, cancelling
the gain from the number of stages.

#pagebreak()
= A common exceptional event

For each side take the first $k_0=floor(c m)$
trials, with $c$ absolute small enough in (9).
Pad any missing stages by successes, including
all stages of missing trials. The probability
of fewer than $p_0 A k_0/2$ successes is at
most $exp(-c' A m)$ with $c'$ absolute.
Indeed the conditional mean of the exponential
of minus the indicator is at most
$1-(1-e^(-1))p_0$. Iterate and use Markov's
inequality, conditioning at stage start or
padding.

On reaching $rho>=sqrt(n)$ at least one
side needs no padding except possibly in
its very last trial, by (9). Discard that
trial, costing at most $A$ stages.
Thus outside an event $E_0$ of probability
at most $e^(-c A m)$ with $c$ absolute, any
motion reaching that range has visited at
least $c_A n$ *different* spectator disks on
one side by first arrival. Use the group sizes
on page five and allow $c_A>0$ to depend on
$A$. Fix $A$ so large that $e^(-c A m)<=n^(-a-3)$.

We next show that for any prescribed list of
directions, with tolerance $pi/8$ on all
spectator roots, the probability of ever
realizing that list at $rho>=sqrt(n)$ up to
exit from $V$, outside $E_0$, is at most
$
                              e^(-c n).                        quad (10)
$
Here $c$ can depend on $A$. The exceptional
event must be paid just once. Also the desired
times may depend on all signs and on the other
projection. We adapt the passage argument of
pages thirteen through seventeen of the #re.

#pagebreak()
= Erasing spectator passages

Use the extended first projection. Around
each spectator center $A_l$ of this side take
the inner and outer circles of radii $r,2r$.
The closed outer disks are disjoint.
Starting at first hit of any inner circle,
erase the path to first hit of its outer
circle. Resume with the next inner hit,
possibly at the same site, and repeat up to
$abs(t)=4n$. Almost surely there are finitely
many passages, by continuity on a compact time
interval. Keep the exterior pieces, with entry
and exit points, discarding also the durations
of the passages.

Given these exterior data and the entire past
to entry, each erased passage has the planar
Brownian law conditional on its outer exit
point. Indeed at entry the projected future
is planar Brownian motion in the full filtration.
At outer exit the rest of the exterior data have
law determined by the exit position alone.
Factor at the two stopping times and disintegrate.
This applies for each index, so one can also
choose indices using just exterior data.

For the ideal root $sqrt(A_l-t)$ and either
incoming sign, each final sign has conditional
probability at least $c_0>0$, counting only
paths avoiding $abs(A_l-t)<=n^(-60)$.
To see this, lift to $sqrt((A_l-t)/(2r))$.
Its starting radius is $1/sqrt(2)$, and the
Poisson density on the unit circle is bounded
above and below by positive constants. The
two lifts have the same boundary Jacobian.
The chance to hit the small core is $O(1/ell)$
by the annulus formula. From that core the
outer exit density downstairs relative to
uniform angles is bounded. Thus discarding
those paths removes only $O(1/ell)$ density
before conditioning.

#pagebreak()
= Opportunities

While the actual motion runs outside that
core,
$
                 abs(f_l/(A_l-t)-1)<=n^(-50).
$
The positive scaling in (5) and the square
root of this ratio near one identify each
actual root with an ideal root, commuting
with continuation. Thus the conditional
chance of survival to the outer exit with
any prescribed ideal sign is at most $1-c_0$.
Even if the passage enters the core we can
count it as successful. A path avoiding the
core and giving the other ideal sign cannot
satisfy the demand, whether or not the actual
motion survived.

Split each exterior piece at successive
displacements $r/10$, restarting at its
beginning. Take as opportunities all short
pieces and all erased passages, including
endpoints. They are indexed by the exterior
data and their expected number is polynomial.
Indeed each completed displacement and
each erased passage has displacement at
least $r/10$ between stopping times, with
disjoint time interiors. The squared radius
martingale for the extended motion bounds
the expected sum of their squared displacements
by $C n^2$. First take finitely many intervals
and pass to the limit. Each exterior piece
adds at most one incomplete displacement.

For a fixed opportunity select the *last*
previous completed passage of each spectator
having one, including completion at the start
of the opportunity. If the opportunity itself
is a passage ignore that spectator. The
selection uses only exterior data. At any
time by which $c n$ different disks on this
side have been visited, there is a containing
opportunity with at least $c n-2$ selected
passages. At a new inner entry take the
passage starting there.

#pagebreak()
= Transporting the signs

For each selection the continuation rule
of the ideal root from selected outer exit
to the start of the opportunity is known
from the exterior data. There is no further
passage at this spectator in between. The
intervening passages of other spectators are
inside disks on which this ideal root is
single-valued given its initial sign, so
only their endpoints matter. Throughout the
continuation we remain outside the small core.

During the opportunity the ideal root argument
changes by less than $1/10$ from its starting
value for either sign. For a short piece use
displacement at most $r/10$ at distance
initially at least $r$. For an erased passage
use the disjoint centers spaced much farther
than $r$. Thus if a prescribed direction
within $pi/8$ is ever realized by the actual
root there, its ideal sign is specified at
the opportunity start. Consequently the
selected outer exit sign is specified by
the exterior data, if possible.

Given those data and $k$ selections the
probability of surviving all selected passages
with these signs is at most $(1-c_0)^k$.
Apply the conditional bound in chronological
order. A later incoming sign may depend on
all earlier passages. The bound is uniform
over the choice of incoming sign.

Sum over opportunities with $k>=c n-2$ and
take expectation. The polynomial expected
count gives an exponential bound. The same
argument applies in $u$. Outside $E_0$ at
least one of these two estimates applies to
any desired realization in the radial range.
This proves (10), without conditioning
the passage laws on the event $E_0$ or on
the trial successes.

#pagebreak()
= Closed words

Divide the circle into 32 equal half-open
sectors starting at angle zero. Keep the
joint sector patterns attained by the
spectator *squares* on $overline(O)$. There
are at most $n^C$ of them, since the tests
including boundary rays use $O(n)$ real affine
functions of $t,u$ by (5). Count faces of
the corresponding hyperplane arrangement
in four real coordinates.

For each retained pattern take the closed
arcs of length $pi/32$ for the root directions
obtained by halving the sector endpoints.
Choose either that arc or its opposite for
each spectator. Such a closed word defines
a closed set in $overline(V)$. All points are
covered. It is important to close arcs *after*
restricting the square patterns, since many
directions can be exactly on sector boundaries.

The expected number of different closed words
visited by exit is at most $n^C$. To see this,
cut the joint motion in $(t,u)$ at successive
displacements $n^(-40)$. As for the opportunities,
the expected number of intervals is polynomial
by the bounded martingales and squared increments.
Within one such interval at most two spectator
squares started below $n^(-30)$ in modulus.
Every other one remains within relative error
$O(n^(-10))$ from its starting value by (5).
Its root stays in a small angular neighborhood
of its starting direction. Thus for each retained
square pattern at most one of the two opposite
arcs is possible for each such root. The two
exceptional labels cost a factor at most four.
This proves the assertion, including endpoints.

#pagebreak()
= The set to avoid

Call a closed word heavy if its probability of
*ever* being visited at $rho>=sqrt(n)$ by exit
from $V$ is greater than $e^(-c_3 n)$, using a
positive $c_3$ less than half the rate in (10).
There are at most $n^C e^(c_3 n)$ heavy words.
In $overline(V)$ let $E$ consist of
$
   {abs(D)<=e^(-N/2)} quad "and the union of all" \
      "heavy words restricted to " rho>=sqrt(n).
$
It is compact. By (10), summing over heavy
words outside the *common* exception first,
$
 pp_Q ("hit " E " by exit")
   <= C n ell/N + n^(-a-3) + n^C e^(-c_3 n)
                       =o(n^(-a)).                            quad (11)
$
Here each word fits within the tolerance of (10).

Every light word has the opposite probability
bound $e^(-c_3 n)$ in that radial range, without
any exceptional event. Moreover a given packet
at any time on the projected roots can be
covered by only polynomially many words.
For this assertion refine the sector tests
by the squared half-plane boundaries of the
packet. Include equality and the positive
ray cut in taking half arguments in $[0,pi)$.
On each resulting pattern, the required
half-plane specifies a unique sign for
each spectator if possible, by the chosen
boundary convention. Again there are only
$n^C$ patterns. These words therefore suffice
even when the directions vary with time inside
the packet.

It follows that at radial points outside $E$
the probability of ever seeing a given packet
is at most $e^(-c n)$. Indeed any of these
words realized there must be light.

#pagebreak()
= What the base sees

Fix $sqrt(n)<=s<=n$ without a regularity
requirement.
Use the base domain $O_s$ through launch cut
at $rho<s$. The part of its boundary inherited
from (7) belongs to $abs(D)<=e^(-N/2)$.
For using the #gl we may instead use smooth
analytic inner domains as specified below.

Write $V_s$ for the lifted component through
launch above $O_s$. Use its closure in $overline(V)$. Let $A$ be the set of base stop points
having *no* lift in $overline(V_s)$ belonging
to $E$. It is relatively open. We claim that
its harmonic measure from launch is less than
$
                         p= m ell^7/n .                       quad (12)
$
To verify this with analytic boundaries one
must avoid replacing the radial stop by
one just below $s$ in the definition of $E$.
We give the details next.

The parameters for the theorem are $L=C ell$,
$B=C' m$ large enough by (1) and the
small-square bound, and $b=floor(n/(m ell^2))$.
The sector condition was verified above and
applies also to monitors and the constant
root. With boundary mean at least $p/2$,
the value at launch for its prescribed signs
is at least $(p/2)exp(-C b B)=e^(-o(n))$.
The number of output packets is $exp(o(n))$,
since
$
  (1+b B+(1+n L^2/b)/p)ell=o(n).
$
The at most three squares below cutoff in an
output packet can be assigned separately by
a polynomial enlargement of its list.

#pagebreak()
= Passing to the stop

Suppose $A$ has harmonic measure at least $p$.
On $overline(O_s)$ choose continuous
$0<=F<=1$ supported away from the compact
projection of $E inter overline(V_s)$, with
boundary mean at least $3p/4$. This follows
by inner regularity. Exhaust $O_s$ through
launch by compactly contained analytic
bordered domains. Use increasing regular
sublevels of the sum of the reciprocals of
$s^2-rho^2$ and the positive slack in (7).
The exit times converge upward to the original
stop by continuity and compactness of each
earlier path segment. Thus the boundary mean
of $F$ is eventually at least $p/2$.

Apply the theorem on these domains. For
the lifted motion, the expectation of $F$
at exit times the indicator of membership
in the union of the listed closed windows
is at least $e^(-o(n))$, by subharmonicity.
The list can be the same throughout the
exhaustion by the theorem, assigning any
exceptions by a fixed angular grid. One
can also take a convergent subsequence of
the lists at each $n$. By closedness,
continuity and reverse Fatou the bound
passes to the original stop.

But every contribution there has $rho=s$,
outside $E$. The windows are contained in
packets, so page seventeen gives the contradiction
$e^(-o(n))<=e^(-c n)$. This proves (12).
In particular, except on base stop points
of total harmonic measure at most $p+o(n^(-a))$,
there is both a lift in $E$ and one outside,
by (11). The same reasoning will distinguish
positive and killed values for the wall itself.

#pagebreak()
= An analytic domain

We prepare the wall inside $V$. Enlarge $E$
to a relatively open neighborhood $U$ in
$overline(V)$ with
$
                   pp_Q ("hit " U " by exit")<=n^(-a)/100 .
$
Indeed hitting probabilities for shrinking
closed neighborhoods converge by compactness
of the stopped trace and (11). Use neighborhoods
pulled back from the coordinate image including
all signed roots. This is possible since $E$
is saturated over that image, by definition.
Keep $U$ disjoint from a fixed smaller launch
disk.

There is a real polynomial $P$ in real and
imaginary coordinate parts, including the
signed roots, such that $P>=1$ on $E$,
$P>=0$ everywhere on the closure and
$P<=1/100$ off $U$. Approximate a continuous
separator on the compact coordinate image
by Stone–Weierstrass with slack. Choose the
component $W_0$ at launch of
$
                P+rho^2/(4n^2)<c_2', quad
                         0.6<c_2'<0.7 ,
$
using a regular value. The closure misses $E$.
It misses the boundary of $V$ as well, since
there either $rho>=2n$ or (7) forces
$abs(D)<=e^(-N/2)$. Thus $W_0$ is compactly
contained with analytic boundary. Exit at
$rho<=1.4n$ requires hitting $U$.

It remains to give a harmonic function with
suitable boundary values. We arrange the
periods as well so that its harmonic conjugate
can be used in (4).

#pagebreak()
= Conjugate periods

For a connected compact bordered Riemann
surface with nonempty analytic boundary,
harmonic functions smooth up to the boundary
map onto real first cohomology by
$
                         f |-> [star dif f] .
$
Here $star$ is the Hodge star for a smooth
conformal metric, with $star dif f$ the
conjugate differential. To check surjectivity,
use relative de Rham duality. An annihilator
is represented by a smooth closed one-form
$xi$ with zero tangential trace. We can assume
$dif star xi=0$, subtracting the differential
of a function vanishing on the boundary
by solving the scalar Dirichlet Poisson
problem. This does not change its relative
class.

For every such harmonic $f$ we would have
$
     0=integral xi ∧ star dif f
       =integral dif f ∧ star xi
       =integral_(partial) f star xi .
$
Arbitrary smooth boundary data are possible,
so the normal trace also vanishes. In a
straightened boundary chart the closed and
co-closed form is the real part of a holomorphic
differential, with both components zero on
the edge. Reflection and uniqueness give
$xi=0$. This proves surjectivity.

We may take functions extending harmonically
across the analytic boundary. Real analytic
data are uniformly dense on each boundary
circle, for instance by trigonometric
approximation in an analytic length parameter
using an analytic metric there. Harmonic
extensions continue across the arcs by
subtracting a local extension of the data
and reflecting. Periods on fixed interior
cycles converge under uniform approximation
by interior derivative estimates. Thus finitely
many extending functions suffice for a basis.
For the analytic metric on the boundary one
can use any projective embedding of the smooth
completion of our normalized algebraic curve,
with the induced Fubini–Study metric.

#pagebreak()
= The harmonic function

Put $epsilon=n^(-a)/100$. On $partial W_0$ take
continuous data in $[0,1]$ equal to zero for
$rho<=1.1n$ and one for $rho>=1.4n$. Approximate
by analytic data in $[2epsilon,1-2epsilon]$
within $4epsilon$. Vary the harmonic extension by
less than $epsilon$ uniformly, using the preceding
basis, so its conjugate periods on an integral
homology basis are rational multiples of $2pi$.
This is possible by density, without a bound
on denominators. Call the result $f$. We have
$
 epsilon<=f<=1-epsilon, quad f(Q)>=1-6epsilon, \
 f<=5epsilon quad "on " partial W_0 inter {rho<=1.1n} .
$
For the launch bound use the exit estimate
on page twenty. Choose $d$ between $6epsilon$
and $7epsilon$ regular for $f$ and its boundary
restriction. Take for $W$ the component through launch
of $f>d$ inside $W_0$, and on it put
$
                  h=frac(f-d,1-d).
$
The closure lies in $V$ and misses $E$.
Boundary arcs can meet at corners, immaterial
for the stopped motion. We have (2), and (3)
follows from page seventeen. In fact every
projected packet at any point of the stopped
trace in the stated range obeys that bound,
even if $h=0$ there.

On $rho<=n$ extend $h$ by zero outside $W$
in $V$. For each radius of page eighteen,
the probability of a positive lifted value
at first stop is at least $1-n^(-a)$, by
optional stopping in $W$ and (2). Therefore
except on base points of measure at most
$p+n^(-a)$, a positive value and a zero value
occur above the same stop point, by (12).

#pagebreak()
= One actual tiny distance

On a finite unramified cover of $W_0$ all
conjugate periods of $f$ are integral multiples
of $2pi$. Use the kernel of the period map
modulo $2pi$ in the fundamental group. Its
image is finite by the rational choice and
finite generation. This works also on a small
collar enlargement by harmonic continuation
and deformation retraction.

Let $tilde(f)$ be the local conjugate and
choose any integer $1<=r_0'<=ceil(N)$. Set
$
         J=exp(-10N-2 r_0'(f+ii tilde(f))) .
$
Both $J$ and its square root obtained by
halving the exponent are now single-valued.
Use $e=(1,ii,0)$ and put
$
                  z'=z+frac(J e,2 norm(p_j)^2 (t+ii u)).
$
Since $e dot e=0$ and $(z-y_j) dot e=t+ii u$,
$
 G_(j)(z')=norm(p_j)^2 (z'-y_j) dot (z'-y_j)=J .
$
In (8) we have the lower bound $e^(-2N)$
for the denominator up to a constant. Thus
$norm(z'-z)<=e^(-7N)$ and
$
               s_j=10N+2r_0' f, quad
         h=frac(s_j-10N-2r_0' d,2 r_0'(1-d)) .
$
This gives (4) on the lifted region, taking
the component through a chosen lift of launch.
The projection to $W$ preserves Brownian
motion up to time change and carries its
first exit to first exit. In particular (2)
and (3) for projected observations are
unchanged.

All other actual squares have relative error
at most $e^(-4N)$ by (8), page seven and the
polynomial coordinate bounds. Hence we can
multiply each $v_l$ by the square root near
one of the actual to projected square ratio.
This gives holomorphic actual roots throughout.

#pagebreak()
= Actual packets

Fix any packet on the actual roots, ignoring
the additional requirement on the marker.
Use the sector and squared boundary tests
of page seventeen on the actual spectator
squares. They are fixed degree polynomials
of $z'$. The number of possible refinements
is polynomial by linearizing in the finitely
many real monomials in six real variables
and counting faces. Also keep the unrefined
sector pattern of the projected squares.

For each pair of patterns the packet puts each
actual root in an arc of length $pi/32$ by
the half argument rule. Of the two opposite
closed arcs for that projected square pattern,
at most one can come within the perturbation
on page twenty-three of this arc. Thus the
actual packet at any time requires one of
only polynomially many projected closed words.
In the stated radial range they must all be
light whenever realized on the lifted closure.
This proves (3) for the actual roots, uniformly
in the chosen half-planes, including their
boundary conventions.

Finally one may move launch on a smaller
concentric disk of the local graph. There is
a fixed such disk in $W$ by construction and
Harnack for $1-f$, taking the same sheets.
The deficit $1-h$ stays $O(n^(-a))$ there.
The probability of hitting each projected
light word in the radial range before or
at exit from $V$ is harmonic on the launch
disk, by the strong Markov property, as the
target is outside the disk. A second Harnack
comparison preserves its exponential upper
bound. This gives (3) throughout that smaller
disk on the indicated lifts.

Thus high survival against a harmonic wall
on the actual surface alone cannot replace
a base boundary test in this use of Green
levels. Additional input would be needed to
exclude the mechanism on a Coulomb polar
curve.

#pagebreak()
= A probe for the folded test

We finish by checking the abstract band
hypotheses mentioned on page four. Start
with an elimination polynomial for (6).
There are $2m$ pairs in total. For each
choice of signs $xi_k=plus.minus 1$ take
$
 L_xi=product_k (b_k+xi_k b'_k)^4
                 -M product_k (16 xi_k b_k b'_k) ,
$
with $b_k,b'_k$ the monitor roots of that pair.
Form the product over all $2^(2m)$ choices.
Changing either root sign in any pair just
permutes the factors. After square reduction
this is a polynomial $P_(0)(Y)$ which vanishes
everywhere on our model.

At launch exactly the all-positive factor
vanishes. Indeed replacing one pair by the
opposite relative sign multiplies the modulus
of its quotient $B_k$ by
$
            abs((b_k-b'_k)/(b_k+b'_k))^4<=C n^(-80).
$
Thus each of the other factors has modulus
at least $e^(-C m)$ there by (5), (6) and
the launch bounds. The derivative of the
vanishing factor in $Y_1$ has modulus at
least $e^(-C m)$ too. Use page seven and
$
      partial_(Y_1) (t,u)=2Y_1 (1,ii),
$
since both logarithmic derivatives in $t,u$
are real of magnitude at least $c m$ at
launch and $abs(Y_1)=1/sqrt(2)$. In particular
$
           abs(partial_(Y_1) P_(0)(Q))>=exp(-C m 2^(2m)).
$

#pagebreak()
= Size of the probe

On the spinor box $abs(Y_1),abs(Y_2)<=n^2$
each factor has modulus at most $exp(C m ell)$
using any local roots, also at zeros by continuity.
Since $2^(2m)<=n^(0.0002)$ for large $n$, we can
multiply $P_0$ by a positive constant to give
a polynomial $P_*$ bounded by one on the box
with
$
            abs(partial_(Y_1) P_(*)(Q))>=e^(-n^(0.001)).         quad (13)
$
Use the following parameters of the #fp
$
   K=n^(0.002), quad T=n^(1.01), quad
     Lambda=T/(100 ell), quad b=n^(0.97), \
 gamma=10^(-10), quad k=floor(Lambda/b), quad
                          H=k b+gamma Lambda/2 .
$
Take the compact actual space to be the closed
lifted region in (4), on the collar cover from
page twenty-three. Use spinor variables $Y$ so
that the disk variable of the probe is $Y_1$
and the projection variable there is $Y_2$.
The model squares are the polynomials (5)
and the constant one. The actual roots are
those at $z'$ except the marker. Their squares
satisfy the required absolute error for any
fixed inverse polynomial cutoff by page
twenty-three. The enlarged box needed for
the small-square condition can use
$abs(Y_i)<=n$ by page six.

Use $I$ as on page five with all depths zero.
Set both weights equal to zero. Use one recipe
without deletions, with term of index zero
$P_*^k$ and all other terms zero. This term
satisfies the required holomorphic bounds
even on unit neighborhoods of the actual
coordinate range.

#pagebreak()
= Verification of the score

Write $M(d)$ for the supremum of the probe
modulus on a $Y_1$ disk of radius $e^(-d)$
centered at the model point. On this disk
the center value of $P_*$ is zero, so Schwarz
on the unit disk gives $M(d)<=e^(-k d)$. Hence
for $d=b,0.99b,1.01b$ the score satisfies
$
  H+log M(d)<=gamma Lambda/2+k(b-d)
                 <=2gamma Lambda-Lambda log(d/b).
$
Use $1-x<=-log x$ and $b=o(gamma Lambda)$
to absorb rounding. At launch (13) and the
Cauchy bound on the coefficient of order $k$
give
$
              H+log M(b)>=gamma Lambda/2-k n^(0.001)>0.
$
The launch bound likewise holds on a smaller
fixed launch disk. In fact in the chart on
page seven all monitor roots stay bounded
above and away from zero, and the opposite
pair ratio on page twenty-five stays
$O(n^(-80))$ after taking fourth powers.
The logarithmic derivative in $Y_1$ at launch
has modulus at least $c m$ and varies by at
most $C m$ times the disk radius there, by
the uniform derivative bounds. Hence (13)
continues on that disk, using the same
normalization with slack.

All of $I$ is retained and guarded and has
the required clearance since $C m ell=o(K)$.
Any cyclic order works by its size. The only
set in the comparison hypothesis is empty.
At a near point $H+log M(b)>=-40gamma Lambda$
already gives that comparison with no radius
shift. This checks the hypotheses.

Even on a typical base trace the score stays
nonnegative. Stop at the first point where
$log abs(partial_(Y_1) P_*)<=-gamma b/4$ or at
exit from $O$. By (13), the unit disk bound
on the derivative and optional stopping of
its log modulus, the probability of reaching
that threshold is at most $4 n^(0.001)/(gamma b)$.
Off this event the same coefficient test
works throughout. Both lifts on page
twenty-two share this score via the polynomial
formula on the full base. The lift where $h$
vanishes need not lie in the compact family.

#pagebreak()
= What cannot be added

The #fp provides a continuous sign test with
a large enough value at the specified launch,
subharmonic on test disks, with positive set
in a short list of windows. It makes no
requirement to vanish at the boundary where
the extra harmonic function $h$ is zero.

In the example on pages twenty-three through
twenty-seven no such test can also vanish on
that wall. In fact suppose a continuous
function in $[0,1]$ on the closed lifted
region were subharmonic on the actual open
surface, at least $e^(-o(n))$ at launch,
zero where $h=0$ at exit and supported in
$e^(o(n))$ windows in the sense of the folded
test. By the submean inequality stopped at
exit its expected terminal value is at least
$e^(-o(n))$. Every exit on which it is positive
has $rho>n$ by (2). Each allowed window lies
in a packet and satisfies (3), giving instead
at most $e^(-c n+o(n))$ for the expectation.

This argument also applies to a test
subharmonic on all the test disks there,
since local disks on our actual surface
are among them. If the support condition
is given only inside, continuity passes
it to positive exit points using closed
windows.

The obstruction is therefore present even
with a model of polynomial area and a large
probe score. It concerns an additional wall
allowed to vary between the lifts. Whether
the two polar rows and the special form of
a field probe can force a different outcome
remains open here.
