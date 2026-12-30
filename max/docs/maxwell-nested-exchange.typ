#set document(title: "An invisible normal wall at nested Green levels")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let sx = link("maxwell-sparse-exchange.typ")[sparse example]
#let re = link("maxwell-ramified-exchange.typ")[ramified example]
#let gl = link("maxwell-green-levels.typ")[Green level theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain proof]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let fp = link("maxwell-folded-priority.typ")[folded test]
#let ds = link("maxwell-deep-suppression.typ")[suppression argument]
#let nw = link("maxwell-normal-wall.typ")[normal wall theorem]
#let ii = math.upright("i")
#let pp = math.bb("P")
#let grad = math.nabla
#let arg = math.op("arg")

= An invisible normal wall at nested Green levels

Can the exceptional balls at many high Green
levels compensate for losing a harmonic function
in a model of the roots? We give an obstruction
in the setting of the #fp. Unlike the #sx,
we include the Green functions of exponentially
many distinct marks and unweighted packet
estimates at *every* regular Green level.

We use real sites of polynomial margins and
genuine squared distances. Even the marks give
distinct real positions with positive roots.
On a high cap one distance is tiny. Its
logarithm gives a harmonic wall on the actual
curve. We have an accurate projection to the
cone where the distance vanishes. There the
band hypotheses hold and the projected model
can be as simple as a line. Nevertheless
even without imposing the wall a short list
of packets cannot catch enough of the actual
exit law at a lower level.

These are paper examples. The marks are
chosen freely. We impose a high power of a
product equation in place of the two polar
rows. We do not obtain any large count of
Coulomb equilibria.

#pagebreak()
= Sites, positions and marks

Let $n=4m+2$ be sufficiently large and write
$ell=log(n+2)$. Constants $C,c>0$ can change.
Use real sites in the unit ball of $RR^3$ with
$p_1=0$. Set
$
 G_l=1-2p_l dot z+norm(p_l)^2 z dot z=v_l^2!=0, \
            z in CC^3, quad v_1=1, quad s_l=-log abs(G_l) .
$
Use complex bilinear dot products and Hermitian
norms. A packet chooses an open half-plane
through zero for each root. A window gives
angular directions to tolerance $pi/5$.

We use the interior $Omega$ of a connected
compact bordered Riemann surface with analytic
boundary. The holomorphic positions and roots
extend across the boundary. A mark $P$ is
required to have $z(P)$ real nonzero and
$v_(l)(P)>0$ for all $l$. Thus at the real point
$
                x=frac(z(P),norm(z(P))^2)
$
we have $x!=p_l$ and
$v_(l)(P)=norm(x-p_l)/norm(x)$.
Write $g$ for the sum of positive Green
functions in $Omega$ with unit logarithmic
poles at the marks.

For $F>0$ regular write $V_F={g>F}$ and
take $V_0=Omega$. Denote harmonic measure
at first exit from $V_F$ by $omega_Q^F$
for any $Q in V_F$, using the full exit law
in the starting component. Brownian motion
may use any smooth conformal metric.

#pagebreak()
= Global properties of the example

*Theorem.* There are such data with the
following properties. The marks give
$N=2 floor(e^(d n))$ distinct real positions
for an absolute $d>0$. Every four distinct
columns among
$
                (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-C)$,
using the zero middle block in the last column.
The surface lies on the normalization of an
affine algebraic curve of degree at most
$2^n n^C$.

On $overline(Omega)$ we have
$
   norm(z)+max_l abs(G_l)<=n^C, quad
                 max_l s_l<=C n^3 ell .
$
At most three of the $abs(G_l)$ are below
$n^(-C)$ at once. For every packet $Pi$,
$
 integral_(Omega inter Pi)
   (norm(grad z)^2+sum_l norm(grad v_l)^2)<=n^C ,             quad (1)
$
with conformal area measure. At every regular
level as above, including zero,
$
              sum_P omega_P^F (Pi)<=(1+F)n^C .               quad (2)
$
In particular the Green exceptional ball
estimates apply, including for nonphysical
launches.

One component of ${g>exp(d n/2)}$ contains every mark and has $z$
diameter at least a fixed positive constant.
In fact a disk in one projection with only
two sheets suffices for this assertion.

#pagebreak()
= A high cap

Fix $0<alpha<1/40$ and choose any large
$n$ as above, allowing dependence on $alpha$.
There are regular levels
$
   e^(d n/4)<=F<F'<=e^(d n/2), quad
                       log(F'/F)>=c n^(1-alpha).
$
For $j=2$ write $D$ for the component of $V_F$
containing the marks. Put
$
 S=max_(overline(D)) s_j, quad h=2s_j/S-1, quad
                    W=D inter {h>0}.
$
Then $c n^3 ell<=S<=C n^3 ell$.
The harmonic function $h$ lies in $[0,1]$
on $overline(W)$, vanishing on its internal
boundary.

For some $Q in W inter V_(F')$,
$
   h(Q)>=1-C n^(-alpha), quad
       sup_(Pi) omega_Q^F (Pi)<=exp(-c n^(1-alpha)).         quad (3)
$
One can use a whole connected path in the
cap as specified below for the *first* bound,
excluding balls of doubly exponentially small
total radii for the second. We give the
simultaneous version for many levels.
In particular by stopping the harmonic
function one has
$
 pp_Q ("exit from " W " at " partial D " with " h>0)
                             >=1-C n^(-alpha).
$
Thus survival is likely. No list of $exp(o(n^(1-alpha)))$ packets
can carry $exp(-o(n^(1-alpha)))$ mass at
the lower level exit from this launch.

#pagebreak()
= A comparison with sign selection

On $overline(W)$ there are holomorphic model
coordinates and polynomial squares, with
exponentially small error for the actual
squares. The model can use exact restriction
of the squared distances to one null ruling
through the vertex of $G_j=0$.

We realize the hypotheses on pages two
through six of the #fp. Its test gives
a continuous function in $[0,1]$, subharmonic
on the interior, with value at launch at least
$e^(-E)$ and positive set covered by $e^E$
windows, where
$
                   E=O(n^(0.975) ell^2) .
$
We will check the score even at *all* points
of the cap. The test does not have to vanish
on its internal boundary.

No test with those bounds and with the extra
vanishing condition exists. Indeed $E=o(n^(1-alpha))$.
Such a test would give an exit probability
at least $e^(-E)$ for the list of windows
in $V_F$, by optional stopping on the cap.
This contradicts (3), since each window lies
in a packet.

The point of the example is that (1), (2),
the nested levels, the geometric projection
and the band test alone are compatible with
this obstruction. In particular it matters
whether the normal depth is readable in the
probe, as in the #ds, or can be kept as a
variable of a field system, as in the #nw.
Our auxiliary probe does not come from
a field. A quantitative test on the last
pages shows why almost all the marks must
fail even approximate stationarity.

#pagebreak()
= An affine perturbation of the cone

Use the geometry of pages five and six of
the #sx. Set $y_j=(0,0,2)$ and take $4m$
more inverted sites in two lists,
$
 y_l=y_j+2d_l (1,theta_l,0) quad "or" quad
           y_l=y_j+2d_l (theta_l,1,0) , \
       p_l=y_l/norm(y_l)^2 quad(l!=1).
$
Each list consists of $m$ pairs. Take nominal
centers $a_k$ on each side in $[1.7,2.3]$
with spacing at least $1/(3m)$. With
$Delta_0=n^(-20)$ take nominal $d_l$ for
each pair equal to $a_k,a_k+6Delta_0$ and
nominal slopes zero.

Use $theta_l=n^(-125)d_l$. Perturb each
$d_l$ by at most $n^(-120)$ on a rational grid
of polynomial height to ensure no three
inverted sites are collinear and no four
concyclic, including $y_j$. Indeed either
parametrization traces a parabola containing
no line or circle. Each forbidden line or
circle through previous choices excludes at
most four parameter values by substitution.
A grid of $n^5$ choices suffices, including
avoidance of repeated sites.
Swapping first and last column entries and
rescaling gives the inverted site columns,
the origin and infinity. Nonconcyclicity
gives full rank in the plane. Three sites
there and the origin are affinely independent,
and with infinity we need only noncollinearity.
Rational height gives the required margins.

Use $epsilon=n^(-150)$. Write
$
 z=y_j+(t,u,w), quad w^2=-t^2-u^2+epsilon t , \
          G_j=epsilon t/4, quad rho=sqrt(abs(t)^2+abs(u)^2).
$

#pagebreak()
= The two variables

For the remaining sites $l!=1,j$ let
$A_l=d_l (1+theta_l^2)$. Directly,
$
  G_l=frac(4d_l,norm(y_l)^2) f_l , quad
                     f_l=b_l^2 , \
 f_l=A_l-t-theta_l u+frac(epsilon t,4d_l)
            quad "on side one", \
 f_l=A_l-u-theta_l t+frac(epsilon t,4d_l)
            quad "on side two".                             quad (4)
$
Use $v_l$ equal to $b_l$ times the positive
square root of the displayed scaling.
For $rho<=3n$ the forms differ by at most
$n^(-117)$ from the nominal intercepts minus
$t$ or $u$ respectively. Thus at most one
on each side can be below $n^(-30)$
in modulus for large $n$. No two of a pair
agree. The same estimates hold with
$n^(-116)$ error for $rho<=n^3$.

On the surface of the $4m$ roots above the
two variables $t,u$, use for each pair the
factor of the #re
$
             B_k=frac((b+b')^4,16 b b') ,
$
where $b,b'$ are its roots. Let $P_*$ be
the product of all $2m$ factors, indexing
pairs on the two sides separately. In the
range $rho<=3n$,
$
   abs(b+b')>=frac(5Delta_0,C sqrt(n))
$
by factoring the difference of squares.
Consequently wherever defined $abs(B_k)>=n^(-C)$.
These bounds hold on every signing.

#pagebreak()
= The coupling

Put
$
           M=2n^2, quad J=m M ell/100 .
$
At $t=e^(-J)$, $u=0$, take positive $b_l$
and use $P_0$ for the value of $P_*$ there.
Each factor is between positive absolute
constants at this point. Impose
$
                  t=e^(-J) (frac(P_*,P_0))^M .                    quad (5)
$
Clear the denominators and eventually take
the normalization of the curve. In $rho<=3 n$
no $b_l$ can vanish by the sum bounds of
page seven in the cleared equation. Nor
can $t$ vanish. Write
$
     v_j=frac(sqrt(epsilon),2)e^(-J/2)(frac(P_*,P_0))^(M/2) .
$
This is a holomorphic square root of $G_j$.

By (5) we have
$
   -C n ell<=log abs(P_*)<=m ell/100+C n .                  quad (6)
$
The upper bound uses $abs(t)<=3n$, and
the lower one uses the separate factor
bounds. Hence
$
     abs(b_l)>=e^(-C n ell), quad
                  abs(t)>=e^(-C n^3 ell) .
$
Indeed for any single $b_l$ the entire
product is bounded below by $n^(-C n)/abs(b_l)$,
using the pair sums again. This proves all
the modulus restrictions on page three in
the required range of $rho$.

The high power in (5) will have two uses.
The upper bound in (6) forces visits
to many pairs on the way to large radius.
A lower bound on the depth of $t$ will
put us close to a line in projection.

#pagebreak()
= The initial disk

Near $(0,0)$ take the branches of all $b_l$
positive on real arguments. On a fixed
small bidisk they are uniformly bounded
above and away from zero, as are the
pair sums. The right side of (5) is at
most $exp(-J+C M n)<=e^(-J/2)$ there.
For every $abs(u)<r$ with a fixed small
$r>0$ the equation has one simple solution
in the $t$ disk, by Rouché. Call it $t(u)$,
so $t(0)=e^(-J)$. Both coordinates vary.
Indeed at the given point $partial_u log P_*$
is negative of magnitude comparable to $m$.
For each second-side pair the derivative is
$
      4 frac(partial_u b+partial_u b',b+b')
                  -frac(partial_u b,b)-frac(partial_u b',b') ,
$
negative bounded away from zero by continuity
from coincident zero-slope forms. The other
side costs $O(n^(-120))$ per pair. Hence
$t'(0)!=0$.

On a smaller fixed disk we have
$
              abs(frac(t'(u),t(u)))<=C M n                         quad (7)
$
by implicit differentiation with uniform
bounds $C n$ on both log derivatives of
the product and the exponential smallness
of $t$. On real $0<=u<=e^(-J)$ the solution
is real by uniqueness. Throughout that
interval $t(u)=e^(-J)(1+o(1))$ by (7).
Consequently $epsilon t-t^2-u^2$ is
strictly positive there.

#pagebreak()
= Normalization and real marks

Before adjoining $w$ take the irreducible
curve through the disk of page nine.
On its normalization take the component
through that disk of
$
                       rho<R, quad 2n<R<3n ,
$
using a regular level. Call it $U$. The
closure is compact by the affine bounds and
finiteness of normalization. The boundary is
analytic and nonempty since $u$ varies.
Also adjoin $w$ by page six, using normalization
again. Choose $R$ regular for both curves.

The resulting double cover above $U$ is
connected. Indeed it has simple branching on
the initial disk. Rescale $u=sqrt(epsilon)e^(-J/2) x$
there. For $abs(x)<=2$, by (7),
$
 frac(epsilon t(u)-t(u)^2-u^2,epsilon e^(-J))
                                =1-x^2+o(1).
$
Use small fixed circles about the two simple
zeros to obtain simple branch points. Take
this cover as $Omega$. The degree bound follows
by Bézout with $4m$ quadratics, the cleared
equation of degree $O(n^3)$ and one more
quadratic. The component has expected dimension
by page nine. If including $v_j$ as an extra
coordinate, adjoin its quadratic as well.

Choose $floor(e^(d n))$ equally spaced real $u$ spanning
$[0,e^(-J)]$ on the initial disk, taking
both lifts in $w$ as marks. We fix $d>0$
later. By page nine these give real nonzero
positions and all roots are positive,
including $v_j$ by page eight. All positions
are distinct since $u,w$ are recovered
from $z$ and real inversion is injective.

#pagebreak()
= A common high component

On $U$ take the sum of the Green functions
with poles at the selected points there,
each counted once. Its pullback to $Omega$
is $g$. Indeed this is a proper holomorphic
map extending across the boundaries, and
the selected points are regular values with
both lifts marked. The singularities and
boundary values therefore agree.

On a fixed smaller concentric disk on page
nine the Green sum downstairs is at least
$c N$ by comparison with the ordinary disk
Green functions. Its two-sheeted preimage is
connected by the branching just checked.
This proves the last assertion of page three,
with the lower diameter bound already in $u$.
Also
$
       s_j=J+O(ell) quad "at every mark".                     quad (8)
$
This property of the marks comes from placing
them in a very small real cluster near $y_j$.
We will not need real points elsewhere.

= Many visits

We next verify the outer flux bound used
in (2). We claim that from *each* mark, for
the full exit from $Omega$,
$
                  sup_(Pi) omega_P^0 (Pi)<=e^(-c n),          quad (9)
$
with $c$ independent of $d$. The bound will
use only the $4m$ paired roots. The proof
of the #re applies with a changed right side
in the product equation. We give the details
of the changes, including why the auxiliary
branching on page ten has no effect on (9).

#pagebreak()
= A deterministic count of visits

For each side count a pair as visited if on
the path to exit the corresponding coordinate
$t$ or $u$ comes within $100Delta_0$ of $a_k$.
Use $j_1,j_2$ for the numbers of different
pairs visited on the two sides. We have
$
                            j_1+j_2>=c n .                   quad (10)
$
In fact on an unvisited first-side pair the
ratio of the two forms stays within $1/8$
of one by (4). Since the initial roots are
positive, their ratio stays on the branch near
one. Thus at exit
$
                        abs(B_k)>=c abs(t-a_k) .
$
In any unvisited sublist the sum of the
logarithms of the distances is at least
$-C n$. Indeed after the first distance,
bounded below by $100Delta_0$, distance
number $l$ in increasing order is at least
$c(l-1)/n$ by the spacing. Use
$sum_(l=1)^n log(l/n)>=-n$.
The same reasoning works on the second side.

At exit one coordinate has modulus at least
$n$, giving a bound $c n$ per unvisited
factor on that side. Use $n^(-C)$ for every
visited factor by page seven. Hence
$
     log abs(P_*)>=m log n-C n-C(j_1+j_2)ell .
$
The coefficient $1/100$ in (6) now gives
(10). These arguments work on any continuous
path from a mark to the outer boundary, even
if there is repeated passage near one pair.

#pagebreak()
= Erased passages

Use pages eleven and thirteen through
seventeen of the #re with either coordinate
projection. For clarity we give the inputs
for $t$. Extend its motion by independent
planar Brownian increments to the circle
$abs(t)=4n$ after actual exit. By holomorphy
and nonconstancy the projection with this
extension, up to time change, is planar
Brownian motion in the changed filtration
including the whole past upstairs. The
extra cover in $w$ is allowed here.

Erase passages from the circle $abs(t-a_k)=100Delta_0$
to the circle $abs(t-a_k)=200Delta_0$,
continuing the procedure past actual exit.
The outer disks are disjoint. Given exterior
pieces, entry and exit locations, and the
full past up to entry, each erased passage
has the ordinary planar law conditional on
its endpoint. This follows by factoring at
both stops by the strong Markov property.
For the ideal root $sqrt(a_k-t)$ each of
the two outgoing signs has probability at
least an absolute $c_0>0$ even counting only
paths staying outside $abs(t-a_k)<=n^(-60)$.
This is the Poisson estimate on page fourteen
there using initial radius $1/sqrt(2)$ in a
scaled square root disk. Removing the small
core costs $O(1/ell)$ in endpoint density by
the annulus formula.

The first form of the pair divided by $a_k-t$
is within $n^(-50)$ of one off that core
while the actual process runs, by (4).
Thus the conditional chance of surviving
to the end of a passage with a specified
ideal sign there is at most $1-c_0$.
The incoming sign is arbitrary and a stop
at the endpoint with the specified sign
can be counted as survival.

#pagebreak()
= Opportunities at exit

Split the retained pieces at displacements
$Delta_0/10$. The expected number of short
pieces and erased passages is polynomial,
by the squared displacement martingale
up to $abs(t)=4n$. Regard these pieces and
passages as opportunities, including their
endpoints. For each one, select the last
previously completed passage per distinct
pair having one, ignoring the current pair
in an erased passage. All choices depend
only on the exterior data.

For each selection, the ideal sign continues
from its selected outer circle to the
opportunity by a rule fixed by the exterior data.
The intervening erased passages are in disks
where this ideal root has no branching.
Through the opportunity the continued
direction changes by less than $1/10$.
For a given packet, the possible signs of
these selections cost only $n^C$ lists.
Indeed refine 32 sectors of each squared
direction by its squared packet cut and
the positive ray, keeping equality cases.
By (4) the joint patterns are given by
$O(n)$ real affine tests in four real
coordinates, hence polynomially many.
Each pattern and packet put the paired
roots in intervals of length at most $pi/32$
by halving arguments with the required sign.
Thus the needed ideal signs are determined
when possible, using also the small ratio
error on page thirteen.

Apply the conditional bound chronologically.
For $k$ selections each prescribed list and
survival have probability at most $(1-c_0)^k$.
If $j_1>=c n/2$ in (10), exit belongs to an
opportunity with $k>=c n/2-2$. Summing over
lists and opportunities, and likewise in
$u$, gives (9). Take $0<d<c/2$ for its rate.

#pagebreak()
= Valence in a packet

For (1), almost every fiber of each of
$t,u,w,b_l$ and $v_j$ meets one packet
in at most $n^C$ points. For $t,u,b_l$
take the corresponding affine line in
the $(t,u)$ plane, squaring $b_l$ first.
For $v_j$ take the line given by $t$.
At fixed generic $w$ use the conic
$
                (t-epsilon/2)^2+u^2=epsilon^2/4-w^2 ,
$
parametrized by $t-epsilon/2+ii u$. In each
case $t,u$ and the forms (4) are rational
of bounded degree in the parameter. Constant
coordinates require no energy estimate.

On these fibers use the argument principle
of pages eighteen through twenty-three of
the #re. We spell out the change in logarithmic
derivative. Take any finite sample of the
points of the packet on a generic fiber.
The positions of the $4m$ roots in open
half-planes give single branches on domains
cut at the squared boundary rays. Avoid all
form zeros and poles, all zeros of the pair
differences, and the zeros and poles of $t$.
No sample is lost. A nonzero constant needs
no cuts. There are at most two choices of $w$
on a line and the formula for $v_j$ is fixed.

On a branch carrying a sample, solve
$
        p=e^J P_0^M, quad p=P_*^M / t .                     quad (11)
$
The zeros are isolated on a generic fiber.
Indeed avoid the singular points and constant
projections of components as on page nineteen
there. On nonzero sheets (5) gives a genuine
curve near a generic sample, since the
launch component is one dimensional.

#pagebreak()
= The argument variation

Take contours retaining the sample, avoiding
the cuts just specified. They consist of
polynomially many arcs of bounded degree,
by using narrow deleted wedges and modulus
cuts for the bounded-degree rational
functions. Use generic levels as in the
#re. Along each arc use the functional
$
 cal(L)(f)=integral_(f!=0) abs(dif arg f)
                   +pi sum_(f=0) op("ord") f .
$
For a nonconstant $p$ as in (11), with dots
in an arc parameter, we have
$
 cal(L)(p-e^J P_0^M)<=pi+cal(L)(p)+cal(L)(dot(p)/p), \
 frac(dot(p),p)=
   M sum_k lr((4 frac(dot(b)+dot(b)',b+b')
        -frac(dot(b),b)-frac(dot(b)',b')))
                       -frac(dot(t),t).
$
The first inequality uses Rolle on rotated
imaginary parts and subadditivity for products.
The factors cost polynomial variation, even
after the power $M$, by bounded degree before
taking products. The log derivative has
$O(n)$ terms of bounded degree rational
functions times bounded products of roots,
rationalizing each sum by the root difference.
The new last term is rational.

Thus the Wronskian estimate on pages twenty-one
and twenty-two there gives polynomial cost.
Indeed the log derivatives of the terms are
rational of bounded degree on the complexified
arc. Successive Wronskians of independent
terms after column factoring are rational of
polynomial degree, and Rolle after successive
pivot divisions gives the estimate. Constant
products off the desired level need no count.
This proves the fiber bound. All ranges are
polynomial, giving (1) by the area formula
on the normalization.

#pagebreak()
= Unweighted estimates on all levels

Write $mu_F=sum_P omega_P^F$, a positive
measure. Equation (9) gives
$mu_0 (Pi)<=1$ for every packet. For $F>0$
regular we have in the distribution sense
$
        frac(1,2pi) Delta min(g,F)=mu_0-mu_F
$
after extending by zero outside $Omega$.
Indeed $g-F$ is the Green sum in $V_F$
and the identity follows by the jumps in
the normal derivative. The proof on pages
four and five of the #gc now gives (2).

In detail, cover the bounded range of $z$
by polynomially many small balls of fixed
inverse polynomial radius. On their enlargements
at most three labels need be exceptional.
All other roots admit two local determinations
with angular variation below $1/20$ on the
enlarged ball. This uses the polynomial
derivative bounds for the squares and page
seven at the center, choosing centers on
the image. For each list of ordinary local choices
take a smooth nonnegative cutoff $chi<=1$
in $z$ supported in the enlargement and one
on the ball, extended by zero off the list.
Then
$
 abs(Delta chi)<=n^C norm(grad z)^2, quad
 integral chi dif mu_F<=C+C F n^C .
$
Indeed only boundedly many packets cover a
local list with its exceptional signs, so
use (1) and the estimate on $mu_0$. A further
compact cutoff off the closure is harmless.

A given packet meets at most $n^C$ lists
per ball by the joint sector argument of
page fourteen, using also the cut for each
local branch. Summing proves (2). No wall or
loss in the logarithmic depth of the marker
has been used in this estimate.

#pagebreak()
= Exceptional launches at several levels

For $0<alpha<1/40$ set $Y_0=n^(1-alpha)$.
Consider any polynomial number of comparisons
of regular levels $F<F'$ with
$
              (F'-F)/(1+F)>=e^(c_0 Y_0)                    quad (12)
$
for fixed $c_0>0$, allowing also $F=0$.
Simultaneously, except in $z$ balls with sum
of radii at most
$
                         exp(-exp(c_0 Y_0/3)),               quad (13)
$
we have on $g>=F'$
$
             sup_(Pi) omega_Q^F (Pi)<=e^(-c_0 Y_0/2).       quad (14)
$

Indeed these are pages three through eight of
the #ee. The only mark inputs in that argument
are (2) and the Green comparison
$
       sum_P G_(V_F)(P,Q)>=g(Q)-F ,
$
here an equality. Half-open conventions if
needed follow by a common small rotation and
bounded convergence. The polynomial joint
sector count uses the affine tests already
given, or the fixed degree polynomials in
$z$. With probability threshold
$p=e^(-c_0 Y_0/2)$, sweeping to the first
point of large packet probability gives the
radius bound there with parameter at least
$
                   frac(p(F'-F),n^C (1+F)).
$
This absorbs both the $2^n$ factor from the
fixed sign cuts and the polynomial number
of comparisons. The same argument gives
doubly exponential smallness with linear inner
exponent when (12) has $c_0 n$ in place of
$c_0 Y_0$. The estimates concern the actual
surface, before any projected sign argument.

#pagebreak()
= Choosing the wall

Choose $k=ceil(n^alpha)$ successive comparisons,
with $k+1$ regular levels $F_l$ increasing
from near $exp(d n/4)$ to near $exp(d n/2)$
in the stated interval. Use nearly equal
steps in log, so each comparison satisfies
(12) with the same fixed $c_0>0$. Let
$D_l$ be the open component at that level
containing the disk lifts of page eleven, and
$
                    S_l=max_(overline(D_l)) s_j .
$
These numbers are nonincreasing and in
$[J/2,C n^3 ell]$ by (8) and page eight.
Consequently for some $l$,
$
                 S_l-S_(l+1)<=C S_l n^(-alpha).
$
Use $F=F_l$, $F'=F_(l+1)$ and
$D=D_l$, $S=S_l$ as on page four.

Choose an interior point of $D_(l+1)$
with $s_j>S_(l+1)-1$. From there take
a path in that component to displacement
$e^(-n^5)$ in $z$, stopping at the first
such displacement. This is possible by
its diameter. Along this path $s_j$
changes by $o(1)$ by the polynomial
derivative bound on $G_j$ and the lower
bound $e^(-C n^3 ell)$ on its modulus.
Thus the entire path satisfies the first
bound in (3).

The distances from its starting point cover
an interval longer than twice the bound
(13), so there is a point $Q$ also satisfying
(14). This proves (3), including simultaneous
avoidance for all comparisons of page eighteen
applicable there if prescribed along with
the subdivisions. Optional stopping of $h$
in $W$ gives the survival assertion since
it is bounded by one and zero on the
internal boundary.

#pagebreak()
= Projection to a ruling

On $overline(W)$ we have $s_j>=S/2$ and hence
$
                 abs(t)<=4 e^(-S/2)/epsilon<=e^(-J/5)
$
by the range of $S$. In particular the signs
in (3) are those on a surface whose squares
here can be modeled with much smaller error
than the scale of the folded test.

Use model variables $(y,U)$ and the cone map
$
    z_0=y_j+(2 U y,U(1-y^2),ii U(1+y^2)).
$
Take polynomial squares $hat(G)_l$ there by
the formula on page two. At actual points
use $y=0$, $U=u$. All the polynomials except
the marker and anchor are the scaled forms (4)
evaluated with the two cone arguments
$2 U y,U(1-y^2)$ replacing $t,u$ and with
the perturbation $epsilon t/(4d_l)$ removed.
Thus on the entire closed cap
$
               max_l abs(G_l-hat(G)_l)<=e^(-J/6) .          quad (15)
$
Here $hat(G)_j=0$. The change in the last
coordinate does not enter (15), since the
inverted sites all have the same height.
The projected squares at the actual points
factor through a single affine line in
their common argument $U$. On the disk
$abs(U)<=4n$ the total Dirichlet energy of
these affine functions is polynomial.
This is area of the model, separate from
any multiplicity of the actual projection.

On the enlarged model range $abs(y)<=1$,
$abs(U)<=4n$, at most two nonmarker forms
can be simultaneously smaller than $n^(-30)$
in modulus by the same spacings. The zero
marker is a third exception.

#pagebreak()
= All band hypotheses

Use page two of the #fp with
$
 K=n^(0.002), quad T=n^(1.01), quad
  Lambda=T/(100 ell), quad gamma=10^(-10) , \
 b=n^(0.97), quad k_*=floor(Lambda/b), quad
                 H=k_* b+gamma Lambda/2.
$
Use the compact space $overline(W)$ with
the actual roots $v_l$ and model coordinates
just specified, so every local disk in the
interior is a test disk. For example take
the small cutoff $n^(-50)$. Equation (15)
and page twenty give the claimed control
on the enlarged range. Initially use just the anchor for $I$,
with depth zero and projected root one.
It is retained and the guard, clearance
and cyclic order conditions are immediate.

Take one recipe, deleting nothing. Give it
zero weights and use only its index-zero term
$
                            y^(k_*) .
$
This satisfies all upper bounds on small
neighborhoods of our model range $y=0$.
For a disk of radius $e^(-d')$ in $y$ the
log supremum is exactly $-k_* d'$. Thus
for $d'=b,0.99b,1.01b$ we have
$
 H-k_* d'<=2 gamma Lambda-Lambda log(d'/b)
$
by $1-x<=-log x$ and $b=o(gamma Lambda)$.
At $b$ the score is $gamma Lambda/2$
everywhere, so the only comparison, for the
empty deletion, holds without a radius shift.

One may change the displayed cone ruling
by replacing $ii$ by $-ii$ in its third
coordinate. All the square and probe
calculations are unchanged. We discuss
closeness in position next.

#pagebreak()
= Closeness in position

The #fp only needs proximity of squares.
We can also use a genuine holomorphic cone
projection within $e^(-J/20)$ in position on
the *same* cap. Namely put
$
                   y=2ii v_j sqrt(1-t/epsilon), quad U=u,
$
using the square root near one. Then
$
        y^2=t^2-epsilon t, quad y^2+U^2+w^2=0.
$
This uses the actual marker root on page
eight and requires no extra covering. The
holomorphic position
$
                   hat(z)=y_j+(y,U,w)
$
has the claimed closeness because both $y$
and $t$ are exponentially small. The squares
at this position are polynomials in $y,U$
alone, given by the scaled affine forms
(4) in these arguments with the perturbation
removed, together with $hat(G)_1=1$ and
$hat(G)_j=0$.

All band estimates still hold. In particular
the enlarged box condition follows by the
spacings, and the probe $y^(k_*)$ now has
log supremum
$
 k_* log(e^(-d')+abs(y))=-k_* d'+o(1)
$
uniformly. Here the normalized log wall
could be recovered with a sufficiently accurate
measurement of $y$, but its variation takes
place far below the probe radius. In particular
if $h$ changes by a fixed positive amount,
its two $y$ values still have difference at
most $e^(-J/20)$. The first version on page
twenty uses only a single ruling parameter
on the cap.

#pagebreak()
= A longer retained list

We can also include all first-side labels
in $I$, still taking depths zero in the band
data. Indeed at either choice of model
coordinates on the cap, the first-side
squares remain uniformly bounded above and
away from zero by (4) and the small size of
$t$ and the corresponding model argument.
Match the roots by multiplying the actual
ones by the square roots of the ratios near
one. This gives continuous determinations
with the required angular accuracy and
retains guard and clearance.

Use increasing $d_l$ on that side and insert
the anchor anywhere. By page six, at fixed
model coordinates the squares are rational
functions of $d_l$ of fixed degree without real
poles on the interval. Hence a threshold on
their absolute values changes side only a
bounded number of times. Square both sides
and clear denominators, allowing equality or
an identically constant test. This works
even on enlarged coordinate ranges.

For example the single probe can now be
$
        (y/n)^(k_*) (1+n^(-10) sum_(l in I) hat(v)_l) ,
$
where $hat(v)_l$ are the retained roots.
Here the exponent means $k_*$ of page
twenty-one. The index-zero term and each
individual summand meet the same extension
bounds. The factor in parentheses has modulus
between $1/2$ and two on the probe disks
on all sheets, by the polynomial formulas
on pages twenty and twenty-two. The change
in log supremum is therefore
$-k_* log n+O(1)=o(gamma Lambda)$. This
preserves all comparisons. This example of
a probe with many roots is still artificial.

#pagebreak()
= Testing stationarity at the marks

We give a direct separation from the field
condition. For any complex strengths with
$max_l abs(q_l)=1$, use the first vector
of the Coulomb field in the given coordinates,
$
    lambda_l=q_l/v_l^3, quad
    A=sum_l lambda_l, quad B=sum_l lambda_l p_l, \
                  H=A z-(z dot z) B .
$
For at most $8m$ marks can one have
$
                           norm(H)<=e^(-20 n J) .             quad (16)
$
In particular even an error of this size at
all marks is impossible on the example.
Zeros of the physical field at a mark would
give $H=0$ by real inversion.

Indeed, since $z=(t,u,2+w)$ at the marks
with $z dot z$ bounded away from zero,
(16) implies
$
             abs(Phi(u))<=C e^(-20 n J), quad
                     Phi(u)=u B_1-t(u) B_2 .
$
Use $u H_1-t H_2$ to cancel $A$. Neither
the origin nor site $j$ contributes to $Phi$.
For every paired label put
$
      kappa_l=frac(p_(l,2),p_(l,1)), quad
      c_l=p_(l,1) lr((frac(norm(y_l)^2,4d_l A_l)))^(3/2) ,
$
using subscripts after a comma for vector
coordinates. Both $abs(kappa_l)$ and
$c_l^(-1)$ are polynomially bounded by our
choice of slopes. With the positive branches
on page nine,
$
 Phi(u)=sum_(l " paired") q_l c_l L_(l)(u), quad
 L_(l)(u)=(u-kappa_l t(u)) (frac(A_l,f_(l)(t(u),u)))^(3/2) .
$
The two lifts have the same $Phi$.

#pagebreak()
= Divided differences

Write $r_*=4m$. If (16) holds at more than
$8m$ marks, choose $r_*+1$ distinct corresponding
values of $u$. Their gaps are at least
$e^(-J-d n)$ by the choices on page ten.
For $1<=r<=r_*$ use the divided difference
of order $r$ on the first $r+1$ nodes.
Applied to $Phi$ this gives a number of
modulus at most
$
         C(r+1)e^(-20 n J+r(J+d n))<=e^(-18 n J)
$
by Lagrange interpolation.

The same differences applied to $L_l$ give
a square matrix with entries
$
      a_(r-1) beta_l^(r-1)+O(e^(-J/3)), quad
                  a_i=[x^i](1-x)^(-3/2), \
       beta_l=theta_l/A_l quad "or" quad beta_l=1/A_l ,
$
according to side. To see this, in a fixed
small complex disk about zero replace $t(u)$
by zero in $L_l$. The resulting function
$u (1-beta_l u)^(-3/2)$ has error bounded
by $n^C e^(-J/2)$ by page nine. Cauchy's
formula bounds the normalized derivatives
through order $r_*$ of the error on a smaller
disk by $C^n n^C e^(-J/2)$. The derivatives
of the replacement divided by their factorials
change by at most $C^n e^(-J)$ from zero to
any of the real nodes, or between them.
Now use the divided difference mean value
formula for the real functions $L_l$ on
this interval.

#pagebreak()
= A quantitative separation

The $beta_l$ have pairwise gaps at least
$n^(-397)$ for large $n$. On side one
$
              beta_l=frac(n^(-125),1+n^(-250)d_l^2) ,
$
whose derivative in $d_l$ has magnitude
at least $c n^(-375)$. The smallest spacing
in $d_l$ on either side is at least $5n^(-20)$.
On side two the derivative of $1/A_l$ is
bounded away from zero in magnitude, and
the two ranges are separated.

The leading matrix on page twenty-five is
a row-scaled Vandermonde with $a_i>=1$.
Thus the absolute determinant is at least
$exp(-C n^2 ell)$, by its product formula.
The cofactors have upper bounds
$exp(C n^2 ell)$ by the entry bounds and
the determinant expansion. Since
$J$ has order $n^3 ell$, the matrix including
the errors is invertible with inverse bounded
by $exp(C n^2 ell)$, by a geometric series.

Apply this to the bounds for $Phi$. Every
paired strength then satisfies
$abs(q_l)<=e^(-10 J)$. At a mark with (16)
the paired roots are bounded away from zero,
so $B=lambda_j p_j+O(n e^(-10 J))$. Use the
first coordinate of $H$ and $p_(j,1)=0$ to
obtain
$
             abs(t A)<=C n e^(-10 J), quad abs(A)<=e^(-8 J)
$
by page nine. The last coordinate then gives
$abs(lambda_j)<=e^(-7 J)$, since $p_(j,3)=1/2$.
This forces both remaining strengths to be
small, contradicting normalization. This
proves (16) can hold at no more than $8m$
marks.

#pagebreak()
= Scale and limitations

For example choose $alpha=1/100$. The
launch has $1-h(Q)=O(n^(-0.01))$. The sign
test costs $O(n^(0.975) ell^2)$ in the log,
strictly less in order than the available
$n^(0.99)$ in (12). Yet every packet has
mass at most $exp(-c n^(0.99))$ from the
chosen launch at the lower level exit.
These statements include all the actual
signs, whatever happens at the internal
wall. The failure is therefore stronger
than one obtained by simply deleting some
bad exit packets on a single level.

More generally take any number of comparisons
$
           k>=C_0, quad k=o(n^(0.025)/ell^2)
$
with $C_0$ a sufficiently large absolute
constant. Use $Y_0=n/k$ on page eighteen
and this $k$ on page nineteen. The log
ratios are at least $c n/k$ and the same
maximum comparison gives deficit $O(1/k)$.
Thus except for radii of sum at most
$exp(-exp(c n/k))$ the corresponding packet
bound is $exp(-c n/k)$. It still defeats
the sign test cost on page five.

In particular for any fixed launch deficit,
however small, one can take a large constant
$k$ and get an exponential obstruction.
When $k$ grows we do not exclude every
possible $exp(-o(n))$ recovery. The issue
is the rate compared to the available levels.

The comparison uses neither an equation for
the marked real points nor a small field on
the Green domains. The apparent abundance of
marks results from free choice on a real arc.
In a signed Coulomb problem one has much more
information, in particular exact polar rows
and exponential field decay at the high levels.
Determining what that adds to normal wall
transfer remains open in this argument.
