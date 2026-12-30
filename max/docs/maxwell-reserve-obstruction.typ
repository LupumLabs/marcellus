#set document(title: "A positive harmonic reserve can force exponential spreading of the signs")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let dr = link("maxwell-directional-ratios.typ")[directional argument]
#let aa = link("maxwell-angular-area.typ")[angular area argument]
#let pe = link("maxwell-polar-entropy.typ")[polar entropy examples]
#let pc = link("maxwell-packet-curves.typ")[packet estimate on curves]
#let db = $partial_(overline(z))$

= Keeping a harmonic function positive

The #dr controls a list of square root signs
by following a holomorphic map to the projective
line. Could we do this while also keeping a
positive harmonic function above a lower wall?
For instance on the curve of the #aa one would
like to keep a squared radius small while reaching
a prescribed field level.

We give an obstruction even for *exact* linear
models on the projective line. All roots are
positive at launch. A specified part of the
boundary has at least inverse polynomial harmonic
measure. Yet every sign packet captures at most
exponentially small harmonic measure there.

The harmonic reserve is a constant minus
the logarithm of the modulus of a holomorphic
projection $s$, nonvanishing on the stopped
domain. This projection is proper on a larger
surface including the fiber over zero.
A second holomorphic function gives
a field threshold with exponentially large
negative logarithm at launch. We also impose
the exact radial potential differential.

We realize the models up to small relative
errors on a moving quadric. The curve
and the second function are auxiliary. In
particular we impose neither the Coulomb angular
stationarity equations nor the Coulomb formula
for the radial field. These are obstructions to
transport arguments, with no inference of a
large count of equilibria. On pages thirty-one
to thirty-four we exclude even approximate
stationarity at a quantified precision.

#pagebreak()
= The model

Take $n$ sufficiently large and fix
$2/3<beta<1$. Use
$
 T=n^beta, quad r=e^(-T), quad S=e^(-T/2), quad
                 a_i=frac(n+i,n^5) quad (1<=i<=n).
$
On the compact normalized cover of the
$t$ sphere use
$
 G_i=frac(t-a_i,t-2), quad v_i^2=G_i, quad
                   z=frac(1,t-2) .                           quad (1)
$
Thus $G_i=1+(2-a_i)z$. Take indices cyclically.
Write $Q$ for the point over $t=0$ with all
$v_i>0$. Put
$
 sigma=product_(i=1)^n frac((v_i+v_(i+1))^2,4v_i),
       quad p=sqrt(frac(r,8))frac(sigma,sigma(Q)), quad s=p^2 .                       quad (2)
$
We will work over $abs(s)<S$, allowing slightly
larger disks. The projection is $s$ and the
directional variable is $t$. A packet specifies
an open half-plane through zero per root. One
may instead use half-open half-planes including
just the initial ray in counterclockwise order.

For each $u in I=[1/(8e),1/8]$ we will have a
point $Q_u$ on a short real interval containing
$Q$, with all $v_i>0$ and $s=r u$.
Throughout, $C,c>0$ can change and may depend
on $beta$. We use natural logarithms.

#pagebreak()
= The harmonic obstruction

From any $Q_u$ stop Brownian motion at the first
of
$
                abs(t)=1, quad abs(s)=S/2 .                 quad (3)
$
Use any smooth conformal metric. Call the first
event, including ties, a success. During the
motion
$
                x=log frac(S,2 abs(s))
$
is harmonic, with $0<=x<=C n log n$ up to the
stop and $x(Q_u)>=T/2$. The second event in (3)
spends this reserve, meaning $x=0$.

*Theorem 1.* Success has probability at least
$c T/(n log n)$. For every one packet the
probability of success with the endpoint in
that packet is at most $e^(-c n)$. Both
conclusions are uniform in $u$.

Thus conditioning on success still leaves only
exponentially small probability in any common
list of $exp(o(n))$ packets. In the #pe the
unconditioned exit laws on actual polar curves
could have large Shannon entropy, but a single
packet could capture order $1/(log n)$. Here we
bound the *largest* packet probability, with
the extra wall and on the auxiliary curves.
We use the same elementary randomization
mechanism of visits to disjoint disks.

In the #dr the forms in (1) have degree one
after factoring out a common scalar. Their zeros
are real, with inverse polynomial separation.
Both the launch direction and a target $a_l$
have distance at least $n^(-6)$ from the other
zeros. The wall is essential to the comparison.

#pagebreak()
= A holomorphic field level

We also give a version with no prescribed
$t$-boundary. Write
$
             B=exp(3 n^(2/3) log^2(n+2)).
$
*Theorem 2.* There are a positive constant
$lambda$ depending on the array and a holomorphic
function $R$ on a neighborhood of $abs(s)<=S$
such that
$
   e^(-C n log n)<=lambda<=1, quad
       abs(R-lambda)<=abs(s)^2, quad
       k=log frac(8,abs(R)), quad
                      k(Q_u)>=exp(c n) .                     quad (4)
$
There is a holomorphic $V$ with $V,frac(dif V,dif s)$
bounded by one and $R=lambda-2p^3 frac(dif V,dif s)$.
The derivative extends through ramification.

Allow $k=+infinity$ at zeros. Now stop at the
first of
$
                      k=B, quad abs(s)=S/2,                  quad (5)
$
with the first event, including ties, a success.
For each $u$ its probability is at least
$c T/(n log n)$. Sample $u$ uniformly on $I$.
Conditional on success the resulting endpoint
law gives each packet probability at most
$e^(-c n)$. This also holds if conditioning
separately at each $u$ before mixing.

The projection to $s$ is finite and proper over
the disk. In each packet its fiber degree and
the area of the curve in $(z,s/S)$ are polynomial.
The functions $G_i$ are bounded by a polynomial,
with at most one smaller than $n^(-7)$ and with
$
                    abs(G_i)>=e^(-C n log n) .
$
Consequently (4) is compatible with the ordinary
size, center value, packet and area controls in
the #aa. The function $R$ will be constructed
analytically. No bound on its algebraic complexity
is asserted.

#pagebreak()
= The cover and its scales

Each $a_i$ permits flipping just the corresponding
root by monodromy. Thus the cover is connected,
of degree $2^n$ over $t$. It is unramified off
the $a_i$ and $2$, including at infinity. These
claims also follow by taking all choices of
roots there and completing by the local power
coordinates at the punctures.

At a finite $t!=2$ with all roots nonzero
there is no vanishing factor in (2), since
$G_i-G_j=(a_j-a_i)/(t-2)$. Above $a_i$ the
function $sigma$ has a pole. It has a pole
also at $2$, since the leading square root
coefficients there have distinct absolute
values. At infinity the roots are signs and
$sigma$ vanishes exactly on words with a
switch, with order twice the number of switches.
Indeed each opposite pair has a sum vanishing
simply by the difference of the squares. All
other words there give modulus one.
Thus the nonconstant meromorphic $s$ has total
degree at most $4 n 2^n$. Restriction to the
inverse image of any disk gives a proper
finite map.

In the $z$ coordinate each finite zero of
$G_i$ has magnitude comparable to one and
their mutual gaps are at least $c n^(-5)$.
At the launch,
$
                 log sigma(Q)=-2 n log n+O(n).
$
For $abs(s)<=4S$ we therefore have
$
                  abs(sigma)<=exp(-2 n log n+O(n)).          quad (6)
$
Constants in this proof are needed only for
large $n$.

#pagebreak()
= Bounds on the coordinates

For $abs(z)>=10$ all root moduli are comparable
to $abs(z)^(1/2)$ and
$
          abs(v_i+v_(i+1))>=c n^(-5) abs(z)^(1/2)
$
by the difference of the squares. By (6) this
implies $abs(z)<=n^C$ on $abs(s)<=4S$.
All $abs(G_i)$ are therefore polynomially bounded,
and the gap estimate gives the stated exception
count. If $abs(z)>=1/10$ each sum of two consecutive
roots has modulus at least $n^(-C)$, again using
differences of squares. By (2) and (6), keeping
one factor $1/v_i$ unchanged while estimating all
the others from below, we get
$
                     abs(G_i)>=exp(-C n log n).              quad (7)
$
For $abs(z)<1/10$ this is immediate.

Where also $abs(t)<=1$, $abs(z)>=1/3$ and
the same estimates give
$
                    abs(s)>=exp(-C n log n) .
$
In particular $x$ is harmonic and has the stated
bounds through (3). The ratio of any two
$G_i$ has logarithm of absolute value bounded
above by $C n log n$. The exact linear form
description uses any unit homogeneous lift
$(t_1,t_2)$ of $t$, with forms $t_1-a_i t_2$
and common scalar $1/(t_1-2t_2)$. Fixed normalizing
constants per form are harmless.

At $abs(t)=1$ the coordinate $s$ has no pole
or zero. On the launch interval below we take
the roots continued from $Q$.

#pagebreak()
= The launches

On $abs(t)<=n^(-4)/2$ in the branch from $Q$
the roots have modulus comparable to $n^(-2)$,
stay in an acute sector about the positive axis
and have logarithmic derivatives $O(n^4)$.
The logarithmic derivative of $sigma$ is therefore
$O(n^5)$. In particular the disk
$
                         abs(t)<=n^(-9/2)                    quad (8)
$
on this branch has $abs(s)<S/4$, since the
logarithmic change costs $O(sqrt(n))$.

For real $0<=t<=100 n^(-5)$ the derivatives
$(log v_i)'$ are all at most $-n^4/5$ for
sufficiently large $n$. Indeed they equal
$
             frac(1,2)(frac(1,t-a_i)-frac(1,t-2)).
$
In the cyclic expression for $log sigma$
use on an edge the summand
$
      2 log frac(v_i+v_j,2)-frac(log v_i+log v_j,2),
                  quad j=i+1 .
$
Its derivative is a convex combination of the
two logarithmic derivatives. The coefficient
of the first is $2v_i/(v_i+v_j)-1/2$ and the
two moduli have ratio between $1/2$ and $2$.
Hence $s$ decreases from $r/8$ through the
whole required interval of values. This defines
$Q_u$ continuously, and proves the claimed
launch and separation statements since
$100 n^(-5)<n^(-4)/2$ for large $n$.

#pagebreak()
= Sign changes on the circle

At $abs(t)=1$ write
$
               v_i=epsilon_i sqrt(frac(t,t-2))
                              sqrt(1-a_i/t),                quad (9)
$
with any common root for the first factor and
the root near one for the second. The signs
$epsilon_i$ are well defined up to common
negation. At equal signs the corresponding factor
of (2) for $sigma$ has modulus comparable to
one. At unequal signs it has modulus at least
$c n^(-10)$ by the gap. Thus if (6) holds,
the number of cyclic switches is at least $c n$.

Each switch between consecutive labels, apart
from the closing edge, forces the projected
Brownian path to hit $[a_i,a_(i+1)]$. Indeed
$
                     sqrt(frac(t-a_i,t-a_(i+1)))
$
has a branch on the sphere cut along this
interval, equal to one at infinity. Its value
at launch is positive, and in (9) it gives
the ratio without a sign change. Continuation
along a path missing the cut therefore cannot
give that switch.

Project Brownian motion from $Q_u$ to $t$,
ignoring the wall in (3) and continuing up to
the first hit of the unit circle. This is
ordinary planar Brownian motion up to time
change, with the roots continued along it.
The finitely many branch points are polar.
The paths with success in (3) are a subset
of these paths with the high switch count.

#pagebreak()
= Independent local choices

Write $d=n^(-5)$. Each visited interval meets
the union of the two disks of radius $0.6d$
at its endpoints in the entire interval. Thus
at least $c n$ distinct such disks are visited
on a successful path. For at least one parity
of the indices, at least $c n$ are visited in
that parity alone. Its disks of radius $0.9d$
are disjoint. They lie inside the unit circle
and miss the launch.

Fix one parity. For each visited inner disk
erase the passage from first reaching its
boundary to next leaving its outer disk.
Condition on the remaining path pieces with
the times of the erased passages omitted,
retaining their endpoints. The list of disks
visited in this parity is determined. The
passages are conditionally independent and
have the laws of Brownian motions to their outer
circles conditioned on the exit points. This
follows by factoring the law at the successive
entry and exit times by the strong Markov
property, with at most $n$ passages. The outer
disks are disjoint so no first entry is lost.

Each erased passage gives both possible
continuations of the central root with
conditional probabilities bounded below by
an absolute positive constant. In the coordinate
$sqrt((t-a_i)/(0.9d))$ these are the two
preimages on the unit circle, with Poisson
densities from radius $sqrt(2/3)$. The densities
are bounded above and below and the two
boundary Jacobians agree. All other roots have
single-valued branches in this disk, so a change
of continuation flips just this sign at the end.

#pagebreak()
= A density bound

Take any point $Z$ over $abs(t)=1$ with
$abs(s(Z))<=4S$. At its projected angle specify
its exact choice of signs. By the preceding proof
the density there from $Q_u$, relative to normalized
angular measure in $t$, is at most
$
                            e^(-c n) .                       quad (10)
$
More precisely this holds almost everywhere for
the exit without the wall, restricted to those
endpoints satisfying $abs(s)<=4S$. For any such
measurable choice of a word on a set of angles,
the conditional probability of the word on
the retained path is at most $(1-c)^(c n)$
when the chosen parity has enough visits.
Sum over the two parities and use the bounded
density of the projected exit by the ordinary
Poisson kernel near zero. This gives (10) also
as a domination of measures. It persists on
discarding paths that hit any additional wall.

There is at most one lift in one packet at
each projected angle. Thus (10) proves the
upper bound in Theorem 1. The lower bound follows
by optional stopping of $x$. It is at least $T/2$
at launch, zero at the radius wall and bounded
above by $C n log n$. Exit is almost surely
finite by projection to $t$. This proves the
theorem.

The proof controls every predetermined word
on the specified set of angles. It does not
require that a large switch count alone be a
test for high entropy.

#pagebreak()
= Degree in a packet

We will also use the fact that each packet
meets a fiber of $s$ in only $n^C$ points,
counting multiplicity. For $s=0$ this follows
from the description at infinity in $t$. For
other values it suffices to bound the zeros
of $sigma-b$ in a packet, $b!=0$, for each of
two values of $b$.

Recall the interval functional from page three
of the #pc,
$
    L(f)=integral_(f!=0) abs(dif arg f)+pi sum_(f=0) op("ord") f .
$
On an open real interval with complex analytic
functions it is subadditive on products. For a
nonconstant $f$, $L(f)<=pi+L(f')$ by real Rolle
applied to rotated imaginary parts, then
integration in the angle. One may work first
on compact subintervals with the endpoints
omitted.

On an arc parametrized in $z$ by a nonconstant
linear fractional function of a real parameter
$y$, away from the poles and zeros of the
$G_i$, consider any continued roots. A sum of
$O(n)$ terms, each a bounded degree rational
function of $y$ times a product of a bounded
number of the roots, has $L$ at most $n^C$
when all terms are analytic and the sum is
not identically zero.
Here bounded degree and number can use absolute
constants. We recall the reason to clarify
that this bound does not require a lower bound
for coefficients.

#pagebreak()
= The interval estimate

Use a maximal linearly independent sublist
$f_1,...,f_p$ of the terms over the constants.
Write $W_j$ for the Wronskian of the first
$j$ in $y$, with $W_0=1$. It is nonzero as a
germ, for example by taking constant combinations
with distinct orders at a regular point.
Since each logarithmic derivative $f_i'/f_i$
is rational of bounded degree, factoring
the $f_i$ out of its columns gives
$
                   W_j=H_j product_(i=1)^j f_i
$
with $H_j$ rational of polynomial degree.
Indeed one differentiation increases the
denominator power in each column by at most
one after using the rational logarithmic derivative.
A common denominator per column has degree
$O(j)$, as do the cleared entries.

Cut the parameter at all real zeros and poles
of the terms and these rational factors, at
most polynomially many points. On each piece
the successive first-order eliminations divide
by the pivots and differentiate, with pivots
$
       p_1=f_1, quad
       p_j=frac(W_j W_(j-2),W_(j-1)^2) quad (j>=2) .
$
Indeed the Wronskian after removing a first
function $f$ by $u mapsto (u/f)'$ is the old
Wronskian divided by $f$ to the old list length,
by the product rule and expansion at the constant
first column. Iteration gives the formulas.
Each pivot costs polynomial $L$ by factorization
of rational functions into linear factors and
taking roots. Apply the interval inequalities
successively up to the last pivot needed in the
sum. At a cut the order of any nonzero analytic
combination is polynomial as well. With the
terms analytic there, use the combination as one
column of $W_p$ by a constant change of basis.
Its order costs at most $op("ord") W_p+p-1$.
We use only terms analytic along the chosen arcs.

#pagebreak()
= Applying the argument principle

Use the cuts on pages five to eight of the #pc,
here with the linear $G_i$ on the $z$ sphere.
Take inner and outer circles and two rays
bounding a narrow wedge about each forbidden
ray, keeping the complementary region within
the annuli. Generic choices keep all zeros
of interest, avoid every zero on the boundary
and give polynomially many arcs. Indeed the
contours are circles and straight segments
after cutting at intersections. The retained
region has the roots specified by the packet
holomorphic up to the boundary. Use a bounded
number of real linear fractional parametrizations
per circle. A half-open packet may first be
rotated slightly to contain the finite sample
in open half-planes.

Use dots for parameter derivatives.
The factors of $sigma$ give polynomial $L(sigma)$
on each arc by the interval estimate. Also
$
 frac(dot(sigma),sigma)=sum_i
     (2 frac(dot(v)_i+dot(v)_(i+1),v_i+v_(i+1))-frac(dot(v)_i,v_i))
$
has the required sum form since
$dot(v)_i/v_i=dot(G)_i/(2G_i)$ and the denominators
$v_i+v_j$ can be rationalized with $v_i-v_j$.
The retained annuli do not have to exclude
$z=0$. Choose the boundary arcs to avoid that
point as well, by the same generic choices.
The logarithmic derivative cannot vanish
identically since $sigma$ is nonconstant.
Thus
$
        L(sigma-b)<=pi+L(sigma)+L(dot(sigma)/sigma)<=n^C .
$
The argument principle gives the asserted
polynomial bound. The area in $(z,s/S)$ follows
by the two area formulas. In $z$ there is at
most one point per packet and $abs(z)<=n^C$.
In $s/S$ use the degree bound.

#pagebreak()
= A small Green function away from launch

Choose $2S<S'<3S$ with regular outer circle
and put $Omega={abs(s)<S'}$. Use the positive
Green function $g(P)=G_Omega (Q,P)$ with
local singularity $-log abs(z-z(Q))$, taking
zero on other components. We claim
$
          g(P)<=e^(-c n) quad "for" quad abs(t(P))>=5/4 .     quad (11)
$
This includes infinity. To see it, start from
$Q$ and stop at $abs(t)=1$ or exit from $Omega$.
As a function of the starting point the Green
kernel with pole $P$ is harmonic up to this stop
and zero on the outer boundary. Use (10), so
it suffices to bound the sum of
$G_Omega (Z,P)$ over points $Z in Omega$ above
a fixed angle on $abs(t)=1$.

Take a larger surface, the whole inverse image
of
$
         U={abs(t-a_1)>exp(-C_1 n log n)}
$
on the sphere. This contains the closure of
$Omega$ by (7) and (1) for $C_1$ large. The
circle bounding $U$ avoids branch values.
By Green function monotonicity and symmetry the
sum in question is at most
$G_U (t(Z),t(P))$. Indeed pulling back the
base Green function with pole at $t(Z)$ gives
the sum over all its preimages by uniqueness.
This last kernel is $O(n log n)$ uniformly,
by the disk formula in $1/(t-a_1)$ since the
images of the two arguments are bounded and
separated. This proves (11), uniformly also
with any $Q_u$ in place of $Q$ by (10).

#pagebreak()
= Avoiding critical points in the transition

Write primes for derivatives in $z$. This is
a local coordinate on $Omega$, even at infinity
in $t$. On $1.3<=abs(t)<=1.45$ we have for each
choice of roots
$
    z frac(sigma',sigma)
     =frac(n,2)+sum_i (frac(1,2v_i^2)-frac(1,v_i v_(i+1)))
     =2m+frac(n-4m,t)+O(n^(-3)),
$
where $m$ is the number of switches as in (9).
Indeed $2z v'_i=v_i-1/v_i$, and
$v_i v_(i+1)$ equals $t/(t-2)$ times the edge
sign times $1+O(n^(-4))$. This gives both equalities
including the error without dividing by a small
edge sum in the approximation.

Choose a closed interval of radii within this
range, of length $c/n$ and at distance at least
$c/n$ from every
$
               abs(2-frac(n,2m)) quad (1<=m<=n).
$
It exists by total length for sufficiently small
$c$. On this ring the displayed logarithmic
derivative has modulus at least $c/n$, also
for $m=0$. Every root has modulus comparable
to one and each edge sum has modulus bounded
below by $c n^(-5)$, by taking the difference
of squares. Thus (2) gives
$
          abs(s')>=exp(-C n log n) .
$
Choose a smooth cutoff $chi$ depending only on
$abs(t)$, zero up to the inner circle and one
from the outer circle onwards, with derivative
$O(n)$. The lower bound applies throughout
the support of its derivative.

#pagebreak()
= An interpolation on the cover

We construct $f$ holomorphic in $Omega$ with
$
 op("ord")_Q f>=M, quad
        f=1+O(z^(8n)) quad "at each point over" z=0,          quad (12)
$
where $M=floor(exp(c_1 n))$ with $c_1>0$ small.
We require also that $f'/s'$ be holomorphic,
including at critical points of $s$.

Off $Q$, the fiber of $z=0$ and the zeros of
$s'$ use the weight
$
 phi=-2 M g + 8 n log abs(z)^2+ 2 log abs(s')^2
                  + log(1+abs(z)^2).
$
Here $phi_(z overline(z))=(1+abs(z)^2)^(-2)$.
The zeros of $s'$ form a finite set since $s$
is nonconstant meromorphic on the compact
connected cover. We solve $db u_0=db chi$ with
$
 integral abs(u_0)^2 e^(-phi) dif A_z
   &<=integral abs(db chi)^2 (1+abs(z)^2)^2 e^(-phi) dif A_z \
   &<=e^(C n log n) .                                       quad (13)
$
Here $dif A_z$ is the ordinary plane area
element in every chart. On the support of the
right side $abs(z)$ is bounded above and
below by positive constants, $M g<=1$ by
(11), the lower bound for $abs(s')$ holds
and at most $2^n$ sheets occur.

#pagebreak()
= Details of the weighted solution

For a smooth compactly supported scalar $h$
on this punctured surface, the weighted adjoint
of $db$ is $D h=-partial_z h+phi_z h$. With
the weight $e^(-phi)$, integration by parts
gives
$
 norm(D h)^2=norm(db h)^2+
             integral phi_(z overline(z)) abs(h)^2 e^(-phi) dif A_z .
$
Indeed $db D-D db$ is multiplication by the
displayed derivative. The same local coordinate
$z$ is used everywhere. Cauchy–Schwarz now
bounds the functional pairing $h$ with $db chi$
by $norm(D h)$ times the square root of the
middle member of (13). Extend from the range of
$D$ by Hilbert space duality. Its representing
vector $u_0$ solves the equation in distributions
and satisfies (13).

Consequently $f=chi-u_0$ is holomorphic by the
local Cauchy–Riemann equation. At each omitted
point $u_0$ is holomorphic on a punctured disk
because the cutoff is constant nearby. If $s'$
vanishes to order $e$ there, allowing $e=0$,
the Laurent expansion and (13) force $u_0$ to
extend with order at least
$
     2 e + M bold(1)_(Q) + 8 n bold(1)_(z=0)
$
using indicators at that point. Indeed the weight
is locally comparable to the inverse coordinate
distance to that power doubled. This gives (12)
and makes $f'/s'$ holomorphic, since
$2e-1>=e$ when $e>=1$.

#pagebreak()
= Supremum bounds

Since $abs(z)<=n^C$ and $g>=0$, (13) gives
$
        integral_Omega abs(frac(u_0,(s')^2))^2 dif A_z
                                     <=exp(C n log n) .      quad (14)
$
On $Omega$ the function $s$ and its first two
derivatives in $z$ are bounded by $exp(C n log n)$.
In fact at each point of $Omega$, (7) allows the
roots to extend over a $z$ disk of radius
$exp(-C n log n)$, with inverse moduli bounded
by $exp(C n log n)$. All but at most one inverse
modulus are polynomially bounded there by the
separated zeros in $z$, shrinking the disk if
needed. The numerator factors in (2) are
polynomially bounded. This bounds $s$ there by
$exp(C n log n)$ using the size of $sigma(Q)$.
Apply the Cauchy estimates on the half disk.

At $abs(s)<=3S/2$ a disk of that scale lies
in $Omega$, after shrinking by another such
factor, by the derivative bound and $S'>2S$.
The same holds at $abs(s)<=7S/4$. By (14) and
the bound on $s'$ we have
$
                   integral_Omega abs(f)^2 dif A_z
                                     <=exp(C n log n) ,
$
using also $abs(chi)<=1$ and at most $2^n$
sheets. Thus $abs(f)+abs(f')<=exp(C n log n)$
on $abs(s)<=7 S/4$ by the disk submean and
Cauchy inequalities.

#pagebreak()
= The field derivative

We claim $abs(f'/s')<=exp(C n log n)$ on
$abs(s)<=3S/2$. At each such point take a
coordinate disk about it in $Omega$ as above,
shrunk further to radius $exp(-C n log n)$
with constant sufficiently large. If this disk
meets the support of $db chi$, the lower bound
there on $abs(s')$ and upper bound on $abs(s'')$
give $abs(s')>=exp(-C n log n)$ at the center.
Use the bound on $f'$.

Otherwise $chi$ is constant there and
$h_0=u_0/(s')^2$ is holomorphic, also at critical
points by the order estimate on page seventeen.
By (14) both $h_0$ and its derivative are bounded
by $exp(C n log n)$ at the center. Use
$
                frac(f',s')=-2s'' h_0-s' h'_0 .
$
This proves the claim. If desired we may average
$f$ with the conjugate of its pullback by complex
conjugation on the cover. This preserves the
estimates, the orders in (12) and the resulting
holomorphic derivative.

Set
$
         V=lambda frac(f-1,p), quad
               R=lambda (f-2s frac(f',s')) .
$
As $p^2=s$, differentiation gives
$
       dif (V+lambda/p)=-frac(R,2p^3) dif s, quad
                  R=lambda-2p^3 frac(dif V,dif s)
$
off the centers, with the quotients interpreted
by continuation across critical points.

#pagebreak()
= Normalization of the fields

At each center $s$ vanishes to order $b<=4n$
in $z$ by (2). There $p$ has order $b/2$.
By (12), $V$ has order at least $8n-b/2$.
Consequently $frac(dif V,dif s)$ extends with order
at least $8n-3b/2>=0$. Also $s f'/s'$ has
order at least $8n$ since $s/s'$ has a simple
zero. Thus
$
       V, quad frac(dif V,dif s), quad frac(R-lambda,s^2)
$
are all holomorphic on $Omega$. On $abs(s)=3S/2$
they are bounded by $lambda exp(C n log n)$
from the bounds on $f,f'/s'$ and the explicit
size of $S$. The same applies inside by the
maximum principle. Take
$lambda=exp(-C_2 n log n)$ for a sufficiently
large fixed $C_2$, making all these bounds
at most one. In particular $abs(R)<=2$ there.

On (8) the function $R$ vanishes to order at
least $M-1$ at $t=0$, since $s'$ is nonzero
at $Q$ by page seven. The disk Schwarz bound
gives
$
                abs(R(Q_u))<=2 (100/sqrt(n))^(M-1) .
$
This proves the remaining bound in (4).
Even the total potential $V+lambda/p$ has
modulus at most $exp(-exp(c n))$ at these
launches. Use the same disk bound on $f$,
with supremum $exp(C n log n)$ and order $M$,
then $abs(p)=sqrt(r u)$ at the launch.

#pagebreak()
= The probability for the field level

We verify the last probability statements by
specializing the Green comparison on pages
thirteen to eighteen of the #aa. This comparison
requires area in a packet and a bound on $k$
near $s=0$. Here $k>=1$ on $abs(s)<=S$, and
$k<B/2$ when $abs(s)<=lambda/4$ by (4).
Consequently $x$ stays bounded by $C n log n$
before and at (5). Optional stopping gives
the asserted lower bound on success, as in
Theorem 1. Exit is almost surely finite by
the proper projection to $s$, using a regular
disk slightly larger than $S/2$.

For clarity we give the details that make the
area comparison apply to these data. Fix one
packet, and use a regular outer disk of radius
$S_0 in (0.85 S,0.95 S)$ in $s$. Use the
Laplacian measure $cal(L)=Delta/(2pi)$, so
$cal(L) log abs(z)$ is the unit point mass at
zero. Use the positive measure
$
      d A=cal(L) (abs(z)^2+abs(s/S)^2)
$
on the curve, writing $d A$ for a multiple
of the ordinary induced area element.
It has polynomial mass in each packet.

At a point of the given packet we can let $z$
vary continuously by at most $delta=n^(-C_3)$
from its value, $C_3$ large fixed, and still be
in a common enlarged list of $n^C$ packets.
Indeed at all but one label the square changes
relatively by less than $1/100$. Split the
initial half-planes into smaller angular sectors.
The possible lists of these sectors number only
$n^C$, by the arrangement of the real lines
testing the corresponding rays for the affine
$G_i$. Allow every choice at one exception.

#pagebreak()
= A Green potential supported at moderate $k$

On this larger disk let $h$ be the positive
Green potential of $mu$, the restriction of
$d A$ to the enlarged list in
$
                  k<=4 B, quad abs(s)<=3S/4 .
$
Thus $-cal(L) h=mu$ and $integral k dif mu<=B n^C$.
Take $eta(Q_u)$ equal to the probability of
success in (5) with the chosen packet.

We have $h(Q_u)>=c delta^2 eta(Q_u)$.
Indeed from any such successful endpoint use
the coordinates $(z,s/S)$ and run until they
move Euclidean distance $delta$.
The motion stays in the larger list and radius
range. Measure time by the sum of quadratic
variations of their real and imaginary parts.
At any clock time $0<b<=delta^2/8$, the
probability of having reached the distance
boundary is at most $b/delta^2$ by the
martingale square identity. At that time or
the distance stop, whichever is first, the
probability of $k>4 B$ is at most $1/4$, by
superharmonicity and $k=B$ at launch of this
extra motion. One may first truncate $k$ from
above. These stops are finite by properness and
the larger radius.

The expected clock time spent in the source
before that distance stop is thus at least
$c delta^2$. The Green occupation formula makes
$h$ a constant multiple of expected clock time
in the source up to the outer boundary, since
the Laplacian of squared norm is twice the sum
of squared gradients. The strong Markov property
now gives the claim.

#pagebreak()
= The mixture

For a smooth subharmonic $-1<=w<=0$ in a
neighborhood of the outer disk on the curve,
put $H=h^2/(2-w+h)$. The convexity of the
quadratic divided by a positive linear variable
gives
$
 cal(L) H>=frac(h^2,(3+h)^2) cal(L) w-mu .
$
The derivative in $h$ is between zero and one.
Since $H$ and its first derivatives vanish at
the outer boundary, integrating against $k$
and using $cal(L) k<=0$ gives
$
     integral k frac(h^2,(3+h)^2) cal(L) w<=B n^C .           quad (15)
$
As on page seventeen of the #aa one can first
use a smooth nonnegative approximation of $mu$
supported in $k<5 B$, and smooth concave
truncations of $k$. For the fixed surface the
source densities can be kept bounded and the
potentials then converge uniformly by the local
logarithmic Green kernel. Pass to the limit
first at fixed truncation, then increase it.

For $0<epsilon<1/10$ take
$
 w=frac(c,1+T) integral_I
       log frac(sqrt(abs(s/S-r u/S)^2+epsilon^2),2) dif u .
$
This lies between $-1$ and zero for small fixed
$c$ by factoring $r/S$ in the lower bound and
integrating the logarithmic singularity in $u$.
The plane Laplacian measures in $s/S$ converge
on compact subsets to the image of $c dif u/(1+T)$.
Use the area formula in (15), first with $k$
truncated. The fiber sum of the continuous
integrand counting local degrees is continuous
by properness and local power maps. Restrict
to the launch term after taking the limit.

#pagebreak()
= Finishing Theorem 2

It follows on increasing the truncation that
$
                integral_I k(Q_u) eta(Q_u)^2 dif u<=B n^C .
$
Indeed $h/(3+h)>=c delta^2 eta$ at the launch,
and $1+T$ is polynomial. Products of infinity
and zero here mean zero. The probabilities are
measurable, for instance by the path definition
on a smooth compact extension of the stopped
surface.

Since $B=exp(o(n))$, (4) and Cauchy–Schwarz
give $integral_I eta(Q_u) dif u<=e^(-c n)$.
The lower probability bound at every start
pays for either conditioning convention. This
completes the proof of Theorem 2.

== The centers

A related law uses no field threshold. On
$abs(s)<S_0$ the positive harmonic function off
the centers
$
                   log frac(S_0,abs(s))
$
is the Green potential of the points over
$s=0$, with their local degrees. Weight each
such center by its local degree times its
Green function at $Q_u$, dividing by the
displayed logarithm at $Q_u$. This is a
probability measure by the logarithmic pole
formula. Each center is over $t=infinity$,
so (11) and domain monotonicity give weight
at most $4 n e^(-c n)$. There is at most
one such point per packet. Thus even this
inward law has an exponential obstruction at
every one of the launches.

#pagebreak()
= Realizing the squared distances

The linear model also gives the distance signs
on a moving quadric with the same radius
projection. The following computation specifies
the extent of the geometric agreement.

Put $xi=-z$, $xi_i=1/(2-a_i)$, and
$
  A_i=frac(1,1+xi_i^2), quad C_i=sqrt(2(2+xi_i) A_i-A_i^2),
  quad P_i=(A_i,0,C_i).
$
Use the origin as center and $P_b=(0,0,1)$ as
reference. Take
$
   Y_1=2+xi+frac(s,2)(1+xi^2), quad
                Y_2^2=s-Y_1^2, quad Y_3=0 .
$
Use the normalization of this double cover,
allowing both components if it splits, and the
bilinear dot product. We have $Y dot Y=s$.
The actual squared distances $Q_j=(Y-P_j) dot (Y-P_j)$
satisfy
$
  Q_b=1+s, quad Q_i=2A_i xi_i G_i (1+frac(s,2)(xi_i+xi)).
                                                               quad (16)
$
Indeed $G_i=1-xi/xi_i$ and
$Q_i=s+2(2+xi_i)A_i-2A_i Y_1$.

All coordinates are polynomially bounded on
$abs(s)<=S$. With $tau=1/Q_b$ and $X=tau Y$,
$
   X dot X=s tau^2, quad
   (s+norm(P_j)^2)tau-2P_j dot X=tau Q_j .
$
The normalized distance roots $w_i$ are
$v_i$ times positive constants times holomorphic
units within $n^C S$ of one by (16). Use the
near-one square roots, giving positive $w_i$
at launch. The reference root is one.

#pagebreak()
= Checking the four-column margin

Use the columns $(1,P_j,norm(P_j)^2)$, allowing
the center and the column at infinity. Drop the
identically zero middle spatial coordinate.
Divide the ordinary columns by $A_i$ and write
them as rows at $x=xi_i$ of
$
   W(x)=(1+x^2,1,sqrt(2(2+x)(1+x^2)-1),2(2+x)).
$
The fixed rows for the center, infinity and
reference in that order are
$
             (1,0,0,0), quad (0,0,0,1), quad (1,0,1,1).
$
Include any subset of them, followed by $m$
ordinary rows to make four. Divide the determinant
by the Vandermonde in the $m$ parameters.
By divided differences it tends uniformly to
the determinant with those rows replaced by
the first $m$ Taylor rows at $1/2$. The four
available Taylor rows are
$
 mat(
   5/4,1,sqrt(21)/2,5;
   1,0,5sqrt(21)/14,2;
   1,0,121sqrt(21)/588,0;
   0,0,-71sqrt(21)/1372,0
 ) .
$
Indeed the divided differences come from
successive row subtraction and division by
parameter differences. Their limits follow
also by integrating the Taylor series on a
fixed small circle with the product of the
corresponding linear factors in the denominator.

#pagebreak()
= Limiting determinants

For presence or absence of center and infinity
in the order
$
                         00, quad 01, quad 10, quad 11 ,
$
the four limits without the reference row are
$
 frac(71 sqrt(21),686), quad -frac(89 sqrt(21),588), quad
               -frac(121 sqrt(21),294), quad frac(5 sqrt(21),14).
$
With the reference row they are
$
    2-frac(331 sqrt(21),588), quad 1-frac(5 sqrt(21),14), quad
                 -2+frac(5 sqrt(21),14), quad -1 .
$
These follow by expansion in the fixed rows.
All are nonzero. The gaps in $xi_i$ are
at least $c n^(-5)$, and the scalings and
entries are bounded with the scalings bounded
away from zero. Hence all least singular
values are at least $c n^(-30)$ by the product
of the four singular values. An absolute fixed
rescaling puts all the sites in the unit ball
if desired, also rescaling the position and
squared radius. The normalized ratios $Q_i/Q_b$
do not change.

== The additional roots

Take $w_0=p sqrt(tau)$ with the root of $tau$
near one. Then $R=lambda+w_0^3 A$ with
$A=-2tau^(-3/2) frac(dif V,dif s)$ bounded and holomorphic.
One can add the other component with $-w_0$,
keeping $V,A$ and using $2lambda-R$ there.
Use the first component for the launches. There
is no claim that $A$ is the prescribed angular
expression of the #aa.

#pagebreak()
= Transport on the new cover

The conclusions about packets at (3) and (5)
continue to hold for packets of the $w_i$.
Indeed by (16) one such packet projects into
a union of polynomially many packets of the $v_i$.
To see this, subdivide each actual half-plane
into sectors of width $pi/8$ and pull their
squared ray tests back to $(z,s)$. Their signs
and equalities determine the sectors, and each
retained sector then gives an open half-plane
for $v_i$.

The refined lists have polynomial size since
the ray tests on the squares are signs of
bounded degree real polynomials in four real
coordinates after clearing the common denominator
by its squared modulus. One can lift to the
list of monomials of that bounded degree and
count the resulting hyperplane cells including
faces. Extra signs for $Y_2,w_0$ cost at most
four. Brownian projection from either cover
has the same law up to time change. Indeed
the launches are off the branch values there,
and the finitely many branch values are polar.
This proves the packet claims, with the
underlying events unchanged.

#pagebreak()
= Area after the geometric realization

The fiber degrees in a packet still have
polynomial bounds by projection, counting local
degrees of the added roots. We give a check
also of the area in $(X,tau,s/S)$ since simple
pointwise derivative bounds need not hold for
the new roots.

Work on the cover over $abs(s)<3 S/2$.
Use polynomially many balls covering the
bounded $z$ range, of radius $n^(-C_4)$
small enough that on each doubled ball all
but at most one $G_i$ vary relatively by
less than $1/100$. This follows directly
from their separated zeros and bounded slopes.
For each packet needed on page twenty-eight
keep the ordinary signs on the enlarged ball
which meet that packet on the smaller ball,
allowing both choices of the exceptional root.
There are polynomially many lists, by the
same ray tests on $G_i$ relative to the local
ordinary roots. Each list fits in a bounded
number of packets on the enlarged ball,
using two complementary half-open choices
for the exceptional root if necessary.

Use smooth cutoffs supported in the larger
ball and $abs(s)<3S/2$, equal to one over the
smaller ball at $abs(s)<=S$, on those lists.
Other lists have cutoff zero. Take first and
second derivatives of polynomial size in
$(z,s/S)$ before pullback. Their Laplacians
on the normalized cover are bounded in absolute
value by $n^C$ times the pulled back area
in these two coordinates, by holomorphy.
That area on their supports is polynomial by
the packet bound, also on the larger range.

#pagebreak()
= Scope of the obstruction

For each cutoff $chi_0$ and each new bounded
coordinate $F$ use
$
    integral chi_0 cal(L) abs(F)^2
                       =integral abs(F)^2 cal(L) chi_0 .
$
The right side costs a polynomial by the last
page. Summing gives the promised area bound,
including across branch points.

Thus one can impose the moving sphere, real
sites with inverse polynomial margins, a
bounded reference scale, a holomorphic field
test of the indicated size and positive launches
for the ordinary distance roots. The angular
projection itself and the first reserve test
(3) use only algebraic functions. The weighted
solution on pages sixteen and seventeen is needed here for
the much smaller field values in (4).

The launches are at complex positions. Positive
distance signs there do not supply real critical
points, and the motions are not shown to arise
from a Coulomb potential with fixed strengths.
The linear models alone are even exact for the
$v_i$. It is the requirement of success before
the extra wall that forces the loss. Any use of
the angular strategy for an unrestricted count
still has the specific stationarity equations,
the Coulomb formula for the potential and the
origin of the launches available as further inputs.

#pagebreak()
= A test using the angular field

There is a quantitative way to see a limit of
this example. In the realization (16) choose
*any* fixed complex coefficients on the exterior
sites with
$
        max_(j in {1,...,n,b}) abs(q_j)=1 .
$
Using $w_b=1$, set
$
                 Z=sum_j frac(q_j P_j,w_j^3) .
$
For some absolute $C_5$ and all large $n$,
$
                max_(u in I) norm((X times Z)(Q_u))
                                   >=exp(-n^(C_5)) .          quad (17)
$
Either sign of $Y_2$ is allowed at each launch.
The norm is independent of it since $Z_2=0$.
In particular even the launch interval is
incompatible with the actual angular equations.

We will analytically continue in $t$ to points
where a single sign can be changed. Two properties
of this construction matter. There are paths
to each puncture covered by only logarithmically
many disks, with room to continue on each one.
The signed product in (2) keeps the radius
exponentially small on all those disks.

Use $d=n^(-5)$ as before, $a=n d$, so
$a_i=a+i d$. On the real interval of launches
$abs(X_2)>=1$, since $xi$ is near $1/2$ and
$abs(s)<=S$. Also $Z_2=0$. Thus if (17) fails,
both $Z_1$ and $Z_3$ are bounded by
$exp(-n^(C_5))$ on that interval. It contains
$0<=t<=c_0 d$ for an absolute small $c_0>0$
by the logarithmic derivative bound on page seven.

#pagebreak()
= A region for continuation

Use points at distance at least $d/10$ from
all the $a_j$, and within $2 d$ of the region
$
  0<=x<=2a, quad abs(y)<=min(x,2a-x)/3, quad
                             t=x+ "i" y .
$
In the displayed region $abs(t-a_j)<=a_j$,
since $y^2<=x(2a-x)$. On the enlargement,
$abs(t-a_j)<=a_j+2d$. Consequently
$
      product_j abs(v_j)<=C product_j abs(v_(j)(Q)) .
$
Indeed each factor ratio is at most
$1+O(1/n)$ by (1). The list of
$log abs(v_j)$ there is first nonincreasing
then nondecreasing, with full range $O(log n)$.
Hence its cyclic total variation is $O(log n)$.
For *all* the signs, (2) gives
$
 log abs(sigma)<=sum_j log abs(v_j)
           +sum_j abs(log abs(v_j)-log abs(v_(j+1))) .
$
Use the larger root modulus for each average.
At $Q$ the arithmetic and geometric mean
inequality gives $sigma(Q)>= product_j abs(v_(j)(Q))$.

This proves $abs(s)<=n^C r$ throughout the
indicated region. By (16) both $Z_1,Z_3$ have
holomorphic continuations bounded by $n^C$
on every disk there, along any selected
continuation of the roots of (1). The correction
from $sqrt(2A_i xi_i)v_i$ to $w_i$ is a relative
$O(n^C r)$ on all these disks and choices
of signs.

#pagebreak()
= One turn at each label

Starting at zero go in straight segments to
$a+"i" a/8$ and then to $a_i+"i" d/4$.
Make one turn about $a_i$ on the circle of radius
$d/4$. These paths admit chains of $O(log n)$
overlapping disks in the preceding region.
For example use radii $(y+d)/100$ on the first
two segments and $d/80$ on the circle.
Indeed the first segment stays away from
the punctures by order $a$, and on the
second $y>=d/4$ and
$y<=min(x,2a-x)/8+d/4$. On the circle the
other punctures are at distance at least
$3d/4$. These bounds also give room to double
the stated radii. Move the center by at most
a tenth of the current radius, so the radii
change by at most a factor $1.1$. Taking
steps of this size until the end of each piece
gives the count by geometric summation in
$y+d$ on the segments.

The small bound at launch propagates to both
visits to $a_i+"i" d/4$ with upper bound
$exp(-n)$ for sufficiently large $C_5$.
For details, divide by a common polynomial
upper bound. Smallness on the initial real
interval gives the same estimate with an
absolute positive power on the first small
disk. Apply submean to the logarithm in
$abs(t)<d/2$ slit along a fixed inner part
of $[0,c_0 d]$. Its harmonic measure has a
positive lower bound on $abs(t)<=d/100$ by
scaling and the minimum principle, using
continuity up to the slit. From a disk to
the next, the concentric disk of half the new
radius lies in the preceding disk. The three
circles inequality with radii in the ratio
$1:2:4$ takes only a square root of the
previous bound. Thus we lose at most a
polynomial factor in the exponent.

#pagebreak()
= Excluding simultaneous stationarity

The two visits have opposite $v_i$ and the
same $v_j$ for $j!=i$. The radius $s$ can
change as well, but it remains at most
$n^C r$ in modulus. The two values of $Z_1$
therefore differ, up to an absolute error
$O(n^C r)$, by
$
         frac(2 q_i A_i,(sqrt(2A_i xi_i) v_i)^3)
$
using the incoming value for the first term
in the difference. This follows by the relative
error bound on page thirty-two, since each
inverse root has polynomial size there.
The coefficient of $q_i$ is bounded below in
modulus by an absolute constant. We obtain
$abs(q_i)<=n^C r$ for every ordinary label.
Now $Z_3$ at launch gives $abs(q_b)<=n^C r$
as well, contrary to normalization. This proves
(17).

This last test uses the particular continuations
of the constructed curve. On a general angular
curve a prescribed projective coordinate can
have many branch values, and a path to one
of the model zeros need not admit these disks
with the same accuracy. The proof gives no
such continuation theorem in general.
