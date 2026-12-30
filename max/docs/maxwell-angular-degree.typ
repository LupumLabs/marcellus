#set document(title: "Angular degree forced by a large Coulomb count")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let cw = link("maxwell-critical-windings.typ")[stationary value estimate]
#let wr = link("maxwell-uniform-radii.typ")[radius estimate]
#let wp = link("maxwell-weak-probe.typ")[small sphere argument]
#let wc = link("maxwell-weak-collars.typ")[collar estimate]
#let pv = link("maxwell-packet-curves.typ")[packet count on curves]
#let asph = link("maxwell-angular-surfaces.typ")[sphere localization lemma]
#let ct = link("maxwell-contact-transfers.typ")[ordering argument]
#let dc = $dif dif^c$
#let card = math.op("card")

= Angular degree forced by a large count

How could exponentially many signed Coulomb
equilibria occur in three dimensions? Under site
margins and polynomial bounds on logarithmic
strength ratios we give a necessary condition.
At a linear number of weak sites, angular equations
on shrinking complex spheres must have a connected
branched covering of exponential degree. The
squared radii range over a disk of radius
$exp(-n^beta+O(log n))$ including zero. One component must already
see exponentially many choices of distance signs
in a typical fiber.

We use the #po to obtain motions along which both
the field and the change of potential are extremely
small. Invert about a strong site, adding an
auxiliary charge for the potential. After freezing
a radius, use an angular concentration bound to
replace an approximate solution by an exact angular
one. A holomorphic radial equation on the resulting
curve has a known value at every center. Its product
over a component cannot be very small over a long
interval of moduli unless the degree is large.

The auxiliary charge has no lower bound. We give
the details allowing this in the angular step.
Our results are on paper.

#pagebreak()
= Sites and inversion

Let $n$ sites $p_i$ lie in the real unit ball,
with nonzero real or complex charges $q_i$.
Fix $A>=1$ and $2/3<beta<1$. Put
$
 N=n+2, quad L=A log N, quad T=n^beta .
$
Use the assumptions of page two of the #po.
Every four distinct columns from
$
               (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$, and
$
  abs(q_1)=max_i abs(q_i)=1, quad
               D_i=-log abs(q_i)<=N^A .
$
All bounds are for sufficiently large $n$ in terms
of $A,beta$. Constants $C,c>0$ may depend on
these parameters and may change from use to use.

Consider distinct real solutions $x$ off the sites of
$
            sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0 .           quad (1)
$
For each use the value
$
                      v=sum_i frac(q_i,norm(x-p_i)).
$
It suffices throughout to use these values.
The angular problem below has the inverted sites
and charges
$
 b_i=p_i-p_1, quad rho_i=norm(b_i), \
 a_i=b_i/rho_i^2, quad c_i=q_i/rho_i quad (i!=1).
$
Add the auxiliary site $a_*=0$ with $c_*=-v$,
omitting it if $v=0$. For each weak label
$
                         l in W={i:D_i>=10 T}
$
use $a_l$ as the sphere center.

#pagebreak()
= The angular curve

For this $l$ use the other inverted sites including
the auxiliary if present. Call these the exterior
labels, set $P_j=a_j-a_l$, and choose a label $m$
of maximum exterior charge modulus, breaking ties
by a fixed rule. Divide *all* inverted charges by
$abs(c_m)$ to obtain $lambda_j$, including $lambda_l$.
The variable $s$ is a complex squared radius. Work
over the disk
$
              abs(s)<S_l=frac(8e^(1-T),rho_l^2) .                  quad (2)
$
With bilinear products and $Y=(X,tau)$ impose
$
 X dot X=s tau^2, quad
   G'_j=(s+norm(P_j)^2)tau-2 P_j dot X, \
 w_j^2=G'_j!=0, quad w_m=1, quad r^2=s tau, \
 F=X times Z=0, quad Z=sum_j frac(lambda_j P_j,w_j^3).
                                                               quad (3)
$
Here $j$ runs over the exterior labels. All signs
are allowed subject to the equations. Take the
reduced space, keep its one-dimensional components
and normalize, then take connected components over
(2). This gives proper finite maps to (2), as
proved below. Write $d_(l)(v)$ for their maximum
degree, using zero for the empty set.

For a fixed $s$ a packet specifies one half-plane
through zero for each $w_j$, with an initial ray
included and the opposite ray excluded. Fixing
two complementary choices per label partitions
the fiber into sign words. We leave $r$ free.
The size of a packet counts points of (3), with
all the coordinates, including the allowed $r$.

#pagebreak()
= A conditional count

Abbreviate
$
                 E=exp(C n^(2/3) log^4 N).
$
We allow $C$ to increase in this notation.

*Theorem.* In (3) at each $s!=0$ any packet
contains at most $E$ points. In particular on a
connected component of degree $d$ a generic fiber
realizes at least $d/E$ different words, for any
such partition.

Take $1<=b<=n$ integral and $Delta>=1$. The
number of solutions in (1) for which
$
                    card{l in W:d_(l)(v)>Delta}<b              quad (4)
$
is at most
$
             E Delta sum_(k=0)^min(n,ceil(C(T+b))) binom(n,k).
                                                               quad (5)
$
Thus if at every physical value all but $o(n)$
labels in $W$ have $d_(l)(v)<=exp(o(n))$, uniformly
in the value, the whole count is subexponential.
Use $b=o(n)$ just above the exceptional count.
For instance $b=O(T)$ and $Delta<=e^T$ give
$exp(O(T log N))$.

Conversely if the count is at least $e^(epsilon n)$
for fixed $epsilon>0$, take $b=floor(delta n)$ and
$Delta=e^(delta n)$ with $delta>0$ sufficiently
small in terms of $epsilon,A,beta$. Except at
most $e^(epsilon n/2)$ solutions, at least $b$
different centers each have one component over
(2) with degree above $Delta$ and at least
$e^(delta n/2)$ words in a generic fiber. We do
not prove that these large components are absent.
A bound for one packet alone leaves this question
open.

#pagebreak()
= Geometry at zero radius

Call bounds of size $e^(C L)$ geometric. In the
inverted array the four-column condition still
holds with a geometric inverse, including the new
infinity and the site zero. Indeed translation
acts by an invertible linear change on the five
entries, and inversion swaps first and last entries
followed by rescaling the finite columns. The old
infinity and first site give exactly zero and the
new infinity. Site gaps have geometric inverses
already by the difference of two old columns.
All changes and their inverses cost geometric
factors. Translating to any of the new centers
preserves this conclusion.

Consequently all site gaps and triangle double
areas including the center have geometric inverses,
using the column at infinity. For a triple of
exterior labels, the three vectors
$
                       (-2P_j,norm(P_j)^2)
$
have least singular value with geometric inverse
by adjoining the center column before removing
the first entries. Their common perpendicular
line in $CC^4$ has a real unit generator with
spatial part of norm at least $e^(-C L)$ by the
site gaps. Its spatial bilinear square is therefore
bounded below by $e^(-C L)$. Thus on unit
$Y$ with $X dot X=s tau^2$ no three $G'_j$
can be simultaneously smaller than $e^(-C L)$
for $abs(s)<=e^(-C_0 L)$ with sufficiently large
$C_0$. Indeed otherwise $Y$ would be within
a geometric multiple of the errors and $abs(s)$
of that line, contradicting the square estimate.

These facts also apply with center zero, exterior
labels $i!=1$ and no auxiliary site. They hold
on deleting labels. In the next steps we work
with any of these geometries.

#pagebreak()
= Compactness of the graph

For such small $s$, including zero, we have the
following estimates in $G'_m=1$,
$
 norm(F) norm(Y)^(1/2)<=e^2 quad ==> quad
 norm(Y)+max_j (abs(G'_j)+frac(abs(lambda_j),abs(w_j)^3))
                                     <=e^(C L).               quad (6)
$
Here and below the exterior strengths have maximum
modulus one at $m$. The claim follows as on page
five of the #wp. For clarity, on unit $Y$ near
any contact $norm(X)>=e^(-C L)$ since the coefficient
of $tau$ in that form is bounded below in modulus.
The single and double estimates (9) of the #asph
and the independence of the corresponding angular
columns hold there. In the single case use
$abs(s-norm(P_j)^2)>=norm(P_j)^2/2$. For a pair,
the real solution $Y_0$ in their span to
$2P_j dot Y_0=norm(P_j)^2$ has norm at least
$e^(-C L)$. Perturbing the right sides by $s$
preserves separation in (11) there, by the
geometric inverse for the pair. The three-contact
exclusion was just proved. Hence on unit representatives
the individual inverse-cube terms are bounded as
in (10) there, since the field bound in (6) is
homogeneous. The term at $m$ bounds the change
to $G'_m=1$. This proves (6).

Each fiber of (3) is compact for fixed nonzero
charges by (6), hence finite since affine. The
same bounds give properness over compact subdisks.
At $s!=0$, $X!=0$ and two entries of $F$ suffice
locally, using $X dot F=0$. Thus every such point
is on a curve by dimension, also after the finite
root extension for $r$. Finite fibers exclude
vertical curves.

#pagebreak()
= Degree and a radial test

Normalization of these reduced curves is finite.
Each connected component over (2) maps properly
and onto the disk. The sum of degrees is at most
$N^C 2^n$. Indeed on a generic fiber eliminate
$w_m$, impose the linear section, the sphere,
the remaining root quadrics and the equation
for $r$. On each of three charts $X_k!=0$ use
two field entries cleared by $product_j w_j^3$.
Their degrees are $O(N)$. Apply Bézout on each
chart as on page eight of the #asph. For generic
$s$ the normalization is one-to-one over the
points of the reduced fiber, excluding the
images of singular points of the reduced curve.
This also justifies the word conclusion from the
packet estimate to follow.

For the physical values the exterior normalization
gives
$
                  abs(log abs(lambda_l))<=N^C.               quad (7)
$
In fact $abs(v)<=e^(C L)$ by pages five and seven
of the #po, using $v^2=B$ at the start. Ordinary
inverted charges have logarithms of modulus
bounded in absolute value by $N^C$, and there
is at least one exterior ordinary charge. All
normalized exterior labels except possibly $*$
also satisfy (7).

On the curves where $s!=0$ put $Z=alpha X$ and
$
       A_0=sum_j frac(lambda_j,w_j^3), quad
       R=lambda_l+r^3 (A_0-tau alpha) .                       quad (8)
$
This extends holomorphically to each normalization
with value $lambda_l$ above zero. Indeed (6)
bounds $A_0,Z,tau$ geometrically, and
$norm(X)>=abs(s)^(1/2) abs(tau)$ gives
$abs(r^3 tau alpha)<=e^(C L) abs(s)$.
Use removability. This also works on components
in $tau=0$, where $r=0$ and $R=lambda_l$.
Thus $abs(R)<=exp(N^C)$ throughout.

#pagebreak()
= Angular integrals on small spheres

We detail the angular input, including the
precision needed in replacing an approximate
zero. In this part omit $r$ from (3). Use
$0<abs(s)<=e^(-C_0 L)$, with $C_0$ large enough
for the geometry above. Write
$
  J=exp(n^(2/3) log^2 N), quad E_0=exp(C n^(2/3) log N).
$
Thus $E_0<=J^(1/10)$ for large $n$ at any of
our fixed constants.

First suppose all exterior charges have logarithmic
depth at most $J^8$. On the angular surface given
by the first two lines of (3) without $r$, set
$
 f=frac(1,2)log lr((norm(Y)
       (norm(F)^2+e^(-2P) sum_j abs(w_j)^(-2)))), quad
 T_f=dc f, \
 omega=dc log norm(Y)+dc log norm(B Y)
$
for $P>=1$, $norm(B)<=1$, $norm(B^(-1))<=e^U$,
$U>=1$, with the convention for $dif^c$ of the
#cw. On each packet,
$
 integral_(f<=0)
     ((1-f) omega+T_f)(omega+T_f)<=U E .                      quad (9)
$
If the depths are only polynomial, we may replace
$E$ by $E_0$. Here the integral is over the part
in the packet, using exterior products of forms.

We justify (9) from (3) of the #cw and pages
five to seven of the #wp. We may use site norms
up to $e^(C L)$ throughout the geometric estimates.
Equivalently shrink by a common positive factor
$h$ with geometric inverse, sending
$(P_j,s)$ to $(h P_j,h^2 s)$ and
$(X,tau)$ to $(X/h,tau/h^2)$. This preserves
$G'_j,F$. We use the original coordinates in (9).

#pagebreak()
= Uniformity for complex radii

Here are the details needed for this use of those
estimates. Set the geometry parameter called $J$
in the #cw to $C L$, unrelated to our $J$. Its
localization (4) follows from (6), with the lower
bounds on $abs(G'_j)$ supplied by the strengths.
In deep tubes $norm(X)>=e^(-C L)$ uniformly, which
is all that is needed for its identity (18) and
the variation estimates. For the ruling use the
rescaling on pages six and seven of the #wp, with
either complex square root of $s$. In particular
for unit column $z$ the lower bound there becomes
$
   abs(sqrt(s)) norm(g_(i)(z))
          >=frac(abs(s+norm(P_i)^2),2)-e^(C L) abs(sqrt(s))
          >=e^(-C L).
$
The cancellation in the coordinate $tau$ is
algebraic. The projective speed and coefficient
bounds follow as there. The root separations use
only the contacts checked on pages five and six
here, with the extra form $tau$ using the triangles
with the center. The extra form there is distinct
from our site label $*$. Cramer's identity (4) there gives
the affine pencil estimates including separation
from the denominator roots. Thus pages eight to
twenty-six of the #cw apply, using ordinary tubes
only, with a choice of order of crossing bound
$O(n^(2/3))$ from the #ct.

For its moderate precision estimate (23) use the
graph proof on pages fifteen and sixteen of the
#wr. This needs no uniform smoothness at the limit
vertex. The remaining proof of (3) of the #cw
is unchanged. Its depth parameter can be taken
$N^C$ plus the maximum exterior logarithmic depth.
The resulting logarithmic cost is at most
$
 C(n^(2/3) log N + log^2 N log(N^C+J^8)),
$
giving (9) and the stated improvement with polynomial
depths. All these estimates use only geometric
coefficient bounds, with no positivity of $s$.

#pagebreak()
= Multiplicity and local projections

At an isolated zero of $F$ use two independent
entries, meaning two which determine the third by
$X dot F=0$, and call the resulting pair $g$.
The local degree is bounded in sum over a packet
by $C E$ under (9), or $C E_0$ in the polynomial
case. To include multiplicities in the comparison
on page thirty-seven of the #cw, use there
$
                   v_1=frac(1,8) log(norm(g)^2+e^(-6P))-C_1
$
on a small ball about each zero, making $v_1<f$
on the boundary and $v_1<0$. Constants may
depend on the ball and fixed data. On
$norm(g)<=e^(-3P)$ we have $f<=-P+O(1)$ and
$v_1>=-3P/4-C_1$. Compare the squared Hessian
masses as there and change variables by $g$
on this small inverse image. Its mass for
$(dc v_1)^2$ is an absolute positive constant
times the degree, by rescaling in the target.
Here a finite holomorphic map on a neighborhood
of the inverse image is obtained by shrinking
the target past the minimum boundary norm. Use
disjoint balls and rotate half-open choices slightly
for the finite selection, as there. This proves
the claim, including for any invertible holomorphic
change of the two field rows.

We record an interval estimate in complex charts.
Use two coordinates $z$ centered at a point of the
angular surface. For $H>=C L$ assume a base chart
$Y(z)$ on a ball of radius $e^(-H)$, with values
and first two derivatives bounded by $e^H$,
$G'_m=1$, and
$
 sigma_min [Y(0),Y'_1(0),Y'_2(0)]>=e^(-H), quad
              min_j abs(G'_(j)(Y(0)))>=e^(-H).
$

#pagebreak()
= Boxes at prescribed precision

Let $a>=C_2 H$ for a sufficiently large constant
and $h=e^(-a)$. Use the analytic roots on the
chart restricted to $norm(z)<=h$. For $P>=E a$
each interval in the projection of
$
             norm(z)<=h/10, quad norm(F)<=e^(-P)
$
on a real or imaginary coordinate has length at
most
$
                       h exp(-P/(E a)).                     quad (10)
$
Use $E_0$ instead of $E$ for polynomial depths.
In this paragraph and below we enlarge constants
in such estimates before using them.

Indeed apply the argument on pages thirty-eight
and thirty-nine of the #cw. After setting $z=h y$,
use the inverse of the displayed column frame
completed by a unit orthogonal column, followed
by multiplication by $h$ in the first coordinate.
Normalize to operator norm one for $B$. This has
$U<=C a$, and the image of $Y(h y)$ up to a
common scalar is $(1,y,0)+O(h e^(C H))$ in values
and first derivatives. Thus $omega$ dominates
a fixed Euclidean form. All radicands vary by
at most a small fraction and the chart fits in
a packet. The scaled derivatives of $F$ are
$O(h e^(C H))$, so for a nonempty set in (10)
one has $f<=0$ throughout, $f<=-P/2$ on the
set, and $norm(nabla f)<=e^(P+C H)$ in scaled
coordinates by the regularization. Equation (9)
gives (10) by the local capacity argument there.

In particular, for $P>=C E a$ one can surround
the center by a rectangular box with faces at
distances between $h/100$ and $h/50$, on whose
boundary $norm(F)>e^(-P)$. Simply avoid the
projections on the eight candidate intervals.
The box lies in $norm(z)<h/10$.

#pagebreak()
= An arbitrarily small auxiliary charge

From now on only $*$ can have depth larger than
$N^C$. We use the following two consequences.

+ For each $s!=0$ in the small radius range, each
  packet contains at most $E$ angular zeros.
+ Suppose $e^(-C N^C)<=abs(s)$, and in the section
  $G'_m=1$ we have $norm(Y)<=e^(C L)$,
  $min_j abs(G'_j)>=e^(-C J)$ and
  $norm(F)<=e^(-P)$ with $P>=E$.
  There is an exact angular zero at the same $s$
  within
  $
                         exp(-P/E)                           quad (11)
  $
  in $Y$ and the exterior roots. The constants
  in $E$ may depend on the fixed powers and constants
  of the hypotheses.

For (11) use charts of the preceding two pages
with $H=C J$. Indeed $norm(Y)>=e^(-C L)$ by
$G'_m=1$, and $norm(X)>=abs(s)^(1/2) abs(tau)$
bounds the sphere differential from below by
$e^(-N^C)$. It vanishes on $Y$ while $G'_m$
is one there, so the two defining rows have
least singular value at least $e^(-N^C)$ after
adjusting constants. Complete them by coordinate
projections. Inverting the linear part and
contracting the quadratic remainder gives the
required graph chart. The column condition uses
these projections on its derivatives and $G'_m$
on $Y$ itself.

If all depths are at most $J^8$, use the preceding
box with $a=C H$ and boundary test depth
$P_0=C E a$. The factors $a$ are absorbed in
an enlarged $E$. For larger auxiliary depth,
$m!=*$ and we use the box for the field $F^0$
omitting the auxiliary label, at $P_0=J^3$.
This works since $E_0 a$ is much smaller.

#pagebreak()
= Returning to the exact angular equations

In the latter case $norm(F-F^0)<=e^(-J^8+C J)$
on the box. Use two field entries omitting the
coordinate of largest $abs(X_k)$ at the center.
Throughout this small chart these control the
whole field with an absolute factor, by orthogonality
to $X$ and the lower bound on $norm(X)$.
Consequently their pair $g$ for the full field
has boundary norm at least $e^(-2P_0)$, and
its degree over zero equals that for the omitted
field in the latter case by straight homotopy.
Thus in either case the degree is at most $E$
by the multiplicity estimate. The chart uses
a single packet for the field being counted.

For clarity, the restriction over the target ball
of radius $e^(-2P_0)$ is proper with finite fibers
by compactness in the open box. If the center maps
inside that ball, the positive degree $d$ is
constant there, by the local degree theorem.
Assume $P>=4P_0$ by enlarging the threshold in
(11). Choose a unit linear form $l_0$ whose
modulus at every point of the zero fiber is
at least $c d^(-1/2)$ times its norm, by avoiding
$d$ small bands on the complex unit sphere.
The product of $l_0$ on the fibers is holomorphic,
counting multiplicities. Indeed this holds off
the critical values and extends by local boundedness
and the finite mapping theorem. It is bounded
by one and vanishes at the image of the center.
Thus at zero it is at most $2e^(-P+2P_0)$ in
modulus by the Schwarz lemma. Some preimage of
zero lies within
$
                 C sqrt(d) exp((-P+2P_0)/d)
$
of the center. The chart and root derivatives
cost at most $e^(C J)$, proving (11) with an
enlarged $E$. This argument needs no uniform
lower bound on the Jacobian at a zero.

#pagebreak()
= Counting away from the auxiliary pole

We prove the first assertion on page twelve,
allowing arbitrarily small nonzero $s$. Only
$abs(lambda_*)<e^(-J^8)$ needs attention.
In using any packet count below we may enlarge
the given packet to a list of $N^C$ packets to
tolerate rotations of all the roots by at most
$1/50$, leaving the auxiliary root free. Indeed
divide the given half-planes into sectors of
angle at most $pi/8$. The possible lists of
sectors are given by ray tests on the squares,
linear in $Y$, hence number at most $N^C$
by the hyperplane arrangement bound in fixed
dimension. Use the sector midpoints.

First consider full zeros with $abs(G'_*)>=e^(-J)$
and $norm(X)>=e^(-J)$. As before the base charts
are available with $H=C J$ using just this last
lower bound for the sphere differential. The
ordinary radicands have moduli at least $e^(-N^C)$
by (6). Thus $norm(F^0)<=e^(-J^8+C J)$, and
a zero of $F^0$ lies within $e^(-J^5)$, including
its ordinary roots. Indeed apply the preceding
product argument to $F^0$ itself with boundary
depth $J^3$ and degree at most $C E_0$.
Consequently there are at most $N^C E_0$ possible
nearby zeros of $F^0$ by the packet enlargement.
At each such zero we still have the same chart
conditions with enlarged constants. Take one
box there of scale $e^(-C J)$ as before, with
$F^0$ boundary depth $J^3$. This contains all
points assigned to that zero. For either choice
of the auxiliary root, transport the degree from
$F^0$ to $F$ as on page thirteen. This costs
at most $C E_0$ per box and sign.

#pagebreak()
= The limiting vertex

For $norm(X)<=2e^(-J)$ the coordinate $tau$ is
determined by $G'_m=1$, and all the radicands
are close to the nonzero constants
$
             (s+norm(P_j)^2)/(s+norm(P_m)^2)
$
with geometric inverse moduli. Thus the branches
on this range can be specified by their choices
at those constants. The ordinary branches meeting
our packet number at most $N^C$, by the same
sector test. Keep both choices at $*$.

In the shell $e^(-J)<=norm(X)<=2e^(-J)$ any
zero during the homotopy multiplying $lambda_*$
by $t in [0,1]$ is within $e^(-J^5)$ of a zero
of $F^0$. Indeed the charts and the argument of
the preceding page for $F^0$ apply throughout
this shell. The total number of its zeros even
without signs prescribed is at most $N^C 2^n$
by the same Bézout argument as on page seven,
now at this fixed nonzero radius. Thus at some
intermediate norm there are no such homotopy
zeros, since the intervals of radii of length
$2e^(-J^5)$ about the possible norms cannot cover
the shell.

Inside that boundary on each chosen branch,
the sum of local degrees stays constant. For
every homotopy parameter all zeros are isolated,
by (6) and finiteness for the current list,
omitting $*$ at zero parameter. At any parameter
take disjoint small chart neighborhoods of its
zeros, each using two independent entries as
on page ten. For nearby parameters use local
degree invariance and compactness of the remaining
closed region. This proves constancy, without
requiring a common pair of entries through
the whole homotopy. The initial sum costs at
most $C E_0$ on each ordinary branch since all
its roots stay in fixed half-planes. This takes
care of the vertex.

#pagebreak()
= The pole conic

It remains to count full zeros with
$abs(G'_*)<e^(-J)$. Here the inverted exterior
site relative to the center is $P_*!=0$. Use
the affine pencil of page nine with contact
label $*$, writing
$
    u_*=G'_*=w^2, quad w=w_*, quad
    Y=Y(t,u_*), quad G'_j=a_(j)(t)+b_(j)(t)u_* .
$
In these local formulas $a_(j)(t),b_(j)(t)$ denote
the pencil coefficients only. Use the same
affine parameter $t$ throughout, sending one
of the two zeros of the pencil denominator
to infinity. In this range $t$ is geometrically
bounded with denominator geometrically separated
from zero. The coefficients in $Y$ and their
derivatives through order two are geometrically
bounded on disks of geometric inverse radius.
The coordinate derivatives have geometric inverse
bounds too. In fact $u_*$ is linear and the
column line is recovered from a largest column
of the rank-one matrix of the #wp, of norm at
least $e^(-C L)$ here since $norm(X)>=e^(-C L)$.
The map to that matrix has geometric upper bound
even as $s$ tends to zero.

Let
$
        g=P_* dot F^0, quad g_(0)(t)=g(t,0).
$
For each point in question all ordinary
$abs(a_(j)(t))>=e^(-N^C)$ by (6). On a bidisk
of radius $e^(-N^C)$ suitably reduced, the
ordinary roots have relative variation less than
$1/200$, and $g$ and its first derivatives are
bounded by $e^(N^C)$. Hence at its projected
parameter $t$ a full zero satisfies
$
                    abs(g_(0)(t))<=e^(-J+N^C)                  quad (12)
$
since $g=0$ there before projection.
We need uniform control of this scalar function.

#pagebreak()
= A scalar lower bound

On the conic $u_*=0$ the function $g_0$ is
$
       sum_(j!=*) frac(lambda_j det(P_*,X(t,0),P_j),
                                             a_(j)(t)^(3/2)).
$
It has the bounds of the conic calculation on
pages twelve and thirteen of the #wc. We give the details
of the required scales. The rational data here
have bounded degrees. Every branch is nonconstant,
and on one packet each level has at most $N^C$
preimages with multiplicity by the #pv.

Indeed, near the finite zero of the common denominator,
use the homogeneous conic representative before
dividing by $G'_m$. There $det(P_*,X,P_m)$
has geometric inverse modulus by the two-contact
calculation of page six. All other ordinary forms
stay separated from zero. Thus the term at $m$
dominates at distance $e^(-C L)$ from the zero,
for $C$ large. It has a singularity also after
dividing the representative by $G'_m$, since
the whole sum then acquires just a common square
root of $G'_m$. This works for all branches.

At any indicated center $t$ and on an inner
eighth of any sufficiently small regular disk
there with radius $e^(-N^C)$, the supremum of
$abs(g_0)$ is at least $e^(-N^(C'))$ for a fixed
larger power. To see this, use pages ten and
eleven of the #cw. Connect to the dominance
point by disks of radii small fractions of
the nearest branch or pole distance, also
excluding the point at infinity. The starting
distances have inverse at most $e^(N^C)$ by
the bounded degree formulas, geometric coefficient
bounds and lower bounds for the forms. There
are at most $N^C$ disks, including concentric
changes at the ends. Indeed integrate reciprocal
distance along a segment with circular detours at
the separated roots, as there.

#pagebreak()
= Assigning scalar roots

Each disk of the chain fits in one packet because
of the factorizations into boundedly many linear
factors per radical. The log supremum on a half
disk exceeds that on an inner eighth by at most
$N^C$ by the valence estimate and Jensen as on
page ten of the #cw. This proves the asserted
lower bound by propagation back along the chain.

On a regular disk at the point of (12) normalize
by the upper bound $e^(N^C)$, and remove the
Blaschke factors of the at most $N^C$ zeros
in the concentric disk of three quarters the
radius. The quotient has negative log modulus
between zero and $N^C$ on the half disk by
the lower supremum just proved and Harnack.
Thus (12) forces a scalar root within
$e^(-sqrt(J))$. Otherwise the removed factors
at the center together have log modulus at
least $-C N^C sqrt(J)$, insufficient for (12).
The ordinary roots change by less than $1/50$
in angle throughout the projection and this
assignment. Hence at most $N^C$ scalar roots
are used in all, including their ordinary sheets,
by the sector enlargement and the #pv.

At any one such root $t_0$ we retain the same
chart and radicand bounds with larger powers.
Choose a radius scale $h=e^(-N^C)$ small enough
for (10) on the no-auxiliary surface in coordinates
$(t-t_0,u_*)$, with $a=log(1/h)$. The column
condition follows from the chart bounds on page
sixteen and $G'_m=1$. By the same scalar estimate
there is a circle
$
      abs(t-t_0)=h_1, quad h/100<=h_1<=h/50, quad
                        abs(g_(0)(t))>=e^(-N^(C')) .
$
Indeed apply the argument on the disk of radius
$h$, avoiding the zero moduli by $h/N^(C')$.

#pagebreak()
= A product region at the pole

Put $B_*=X times P_*$. Choose a linear coordinate
$l_1$ with $abs(l_(1)(B_*))>=e^(-C L)$ throughout
this chart, shrinking the initial scales if
necessary. Use
$
           a_0=frac(l_(1)(F^0),l_(1)(B_*)).
$
On the space $X^perp$ for the bilinear dot
product the functionals $P_* dot$ and
$frac(l_1,l_(1)(B_*))$ give a frame with geometric inverse.
Indeed the first kills $B_*$ and has norm bounded
below on that plane by the cross product estimate.
This works also for null $X$. Thus $(g,a_0)$
controls $F^0$ and the full equations become
$
               g(t,w^2)=0, quad
               lambda_*+w^3 a_(0)(t,w^2)=0 .                   quad (13)
$

Use (10) for $F^0$ with $P=J^3$ and $E_0$.
Surround zero in the $u_*$ plane by a rectangle
with each edge distance between
$e^(-sqrt(J))$ and $2e^(-sqrt(J))$. It can be
chosen so that on its boundary throughout
$abs(t-t_0)<=h_1$ we have $norm(F^0)>e^(-J^3)$.
Indeed the forbidden projection intervals have
length smaller than $e^(-sqrt(J))$ by (10).
On the $t$ circle and this whole rectangle
$g!=0$ by the previous page and the derivative
bounds. On the rectangle boundary where $g=0$
we have
$
                abs(w^3 a_0)>e^(-2J^3).
$
Thus (13) can be deformed to $lambda_*=0$
without a boundary zero on the product of the
$t$ disk and the inverse image of the rectangle
under $w mapsto w^2$. This product contains all
the full zeros assigned to the scalar root.

#pagebreak()
= The count at the pole

At $lambda_*=0$ the degree of (13) on this
product is the sum of

+ twice the degree of $(g,a_0)$ in the original
  $(t,u_*)$ product,
+ three times the number of zeros of $g_0$ in
  the $t$ disk, counting multiplicities.

Indeed the local intersection with a product
of two functions adds the intersections with
the factors, and pullback by $u_*=w^2$ doubles
the first total. Equivalently take the local
algebra modulo $g(t,w^2)$. Both factors $w^3$
and $a_(0)(t,w^2)$ are nonzero divisors at their
common zeros since both intersections are isolated.
Multiplication by one factor gives the exact
sequence adding the two quotient lengths. For
the first total the square substitution is free
of rank two over the original ring. For the
other use three copies of the intersection with
$w=0$. Isolation follows from finiteness for
$F^0$ and nonconstancy on the conic.

The first degree is at most $C E_0$ by page ten
on the single ordinary branch chart. The second
costs at most $N^C$. Homotopy invariance and
the polynomial list of scalar roots now bound
the full count near this pole by $E$.
This completes the two assertions on page
twelve. Restoring $r$ costs at most two for
the packet count in the theorem.

We have used polynomial logarithmic depths of
the ordinary labels even when the auxiliary
charge is much smaller. In particular the scalar
chart sizes and the precision $J^3$ for the
field without this charge need not work if
many exterior labels are unrestricted.

#pagebreak()
= A motion in the original variables

Return to (1) and the motion of the #po.
Use the variables
$
 z in CC^3, quad u=z dot z, quad
 G_i=1-2 b_i dot z+rho_i^2 u, quad v_i^2=G_i!=0, \
 v_1=1, quad U=sum_i q_i/v_i, quad
 H=sum_i q_i frac((z-u b_i,z times b_i),v_i^3) .
$
Here $b_1=0$, $rho_1=0$. Use a precision $P>=E$.
Consider a continuous path satisfying
$
 norm(z)<=e^(C L), quad min_i abs(G_i)>=e^(-N^C), \
 norm(H)<=2e^(-P), quad abs(u U^2-v^2)<=e^(-P/2).            quad (14)
$
Suppose that on the path $-log abs(G_l)$ crosses
the interval $[T-1,T]$ for one $l in W$. We will
show
$
                        P<= E d_(l)(v) .                     quad (15)
$
All constants in (14) are fixed in advance.
Use only the part with depths in this interval.
There $norm(z)>=e^(-C L)$, by the formula for
$G_l$. The squared radius
$
        s=(z-a_l) dot (z-a_l)=G_l/rho_l^2
$
runs through *moduli* covering
$[S_l/(8e),S_l/8]$. We use (3) for this $l$
and the auxiliary charge of the physical value,
which does not vary on the path. The case where
$u$ is too close to zero for division will be
handled on a separate fixed sphere.

#pagebreak()
= Kelvin inversion of the field

At a point with $abs(u)>=e^(-J)$ take a square
root $delta_*$ of $u$ with
$
                    abs(delta_* U-v)<=e^(-P/4).
$
One sign works by factoring the difference in
(14). Also set $delta_i=v_i/rho_i$ for $i!=1$,
so $delta_i^2=(z-a_i) dot (z-a_i)$.
We claim
$
 H'=sum_(j) lambda_j frac(z-a_j,delta_j^3)
                   +lambda_l frac(z-a_l,delta_l^3),
       quad norm(H')<=e^(-P/5),                              quad (16)
$
with the sum on exterior labels. Indeed the
potential before exterior normalization is
$
           U-q_1-v/delta_* .
$
Its negative gradient is $abs(c_m)H'$. Write
$H=(H_1,H_2)$ in blocks. The identity underlying
(11) of the #po is
$
                  U z+u nabla U=H_1-2 z times H_2.
$
It follows by differentiating the roots, including
at $U=0$ by direct expansion. Thus the gradient
of the potential above is
$
           frac(H_1-2 z times H_2,u)
                         +frac((v-delta_* U) z,delta_*^3).
$
The divisions and normalization cost at most
$e^(C J)$, proving (16). This calculation includes
$v=0$, when the auxiliary summand is absent.

In (3) use
$
 tau=1/delta_m^2, quad X=tau(z-a_l), \
 w_j=delta_j/delta_m, quad r=delta_l/delta_m .
$
All algebraic conditions except angular stationarity
already hold. We have the exact identity
$
        (A_0+lambda_l/r^3) X-tau Z=delta_m H' .               quad (17)
$

#pagebreak()
= Projecting to the angular curve

Here $norm(Y)$ and all exterior roots and their
reciprocals are at most $e^(C J)$. Crossing (17)
with $X$ and dividing by $tau$ shows
$norm(F)<=e^(-P/6)$ for the approximate point.
Hence (6) gives $norm(Y)<=e^(C L)$. The radius
satisfies the size requirement of page twelve
and the exterior radicands have modulus at
least $e^(-C J)$. By (11) there is an exact
angular point at this same $s$, within
$exp(-P/E)$ including the ordinary and any
auxiliary roots. We take $P$ above a sufficiently
large multiple of this $E J$, still of the allowed
form after enlarging the initial precision threshold.

Choose the root $r$ at the exact point close to
the initial one. The initial $abs(tau)$ has a
geometric lower bound since $abs(delta_m)$ is
geometrically bounded. Thus this costs at most a
factor $e^(C J)$ in distance. Use $alpha=Z_k/X_k$
for a largest spatial coordinate at the approximate
point, and the same formula at the exact point.
Indeed $norm(X)>=abs(s)^(1/2) abs(tau)$ gives a
lower bound $e^(-C J)$ for that coordinate.
Using the corresponding coordinate of (17)
gives
$
          abs(lambda_l+r^3(A_0-tau alpha))<=e^(-P/6)
$
before the replacement. The explicit expression
changes by at most $e^(C J)$ times the change in
coordinates, by the denominator bounds. We have
therefore found a point on a normalized component
over $s$ with
$
                           abs(R)<=exp(-P/E) .                quad (18)
$
This argument needs no continuous choice of
angular solutions, of components, or of the sign
of $delta_*$.

#pagebreak()
= Points near the null cone

For $abs(u)<e^(-J)$ we instead show that the possible
$abs(s)$ lie in at most $N^C 2^n$ intervals
of length at most $e^(-sqrt(J))$. Use the
sphere centered at zero with fixed squared radius
$s_0=e^(-J)$. Use all inverted labels $i!=1$,
including $l$, with no auxiliary. Normalize the
exterior strengths by their own maximum, at least
$e^(-N^C)$. The geometry of pages five and six
applies to this array too.

Move $z$ by $O(e^(-J+C L))$ to $z'$ with
$z' dot z'=s_0$, by solving in a largest coordinate
since $norm(z)>=e^(-C L)$. At $z$ the unnormalized
angular sum is just
$
            z times sum_(i!=1) frac(c_i a_i,delta_i^3)=H_2 .
$
The radicand bounds of (14) allow continuation
to $z'$ at cost at most $e^(-J+N^C)$ in the
field. Here use the full squared distances
$(z'-a_i) dot (z'-a_i)$. Set the maximum-charge
root to one by the same homogeneous scaling as
on page twenty-two. The scaled field is at most
$e^(-J/2)$, the ordinary radicands have moduli
at least $e^(-N^C)$ and the spatial component
has norm at least $e^(-C L)$. Also (6) applies.

Use the boxes and product argument on pages
eleven to thirteen directly with $H=N^C$ in the
chart conditions. As on page fourteen, these
follow from the spatial lower bound without a
radius margin. The integral uses $E_0$, since
the depths are polynomial.

#pagebreak()
= Products over the components

Here the boundary depth can be $C E_0 N^C$
and the degree is at most $C E_0$. Thus the
box argument gives an exact angular point within
$exp(-J^(2/3))$, since $E_0<=J^(1/10)$.
Undoing the scale change costs at most $e^(N^C)$
by the lower bound for $abs(tau)$ at the initial
representative. The same holds for the resulting
change of $abs(s)$ computed from $z$. The fixed
sphere has at most $N^C 2^n$ angular zeros by
Bézout as on page fifteen. This proves the
asserted interval cover, whose total length is
$o(S_l)$.

Return to the components of (3) over (2). For
each one of degree $d$, the product
$
                 p(s)=product_(Q "over" s) R(Q)
$
is holomorphic, including branch multiplicities,
with
$
           abs(p)<=exp(N^C d), quad p(0)=lambda_l^d
$
by (8). For a point of (18) on this component,
$
                  abs(p(s))<=exp(-P/E+N^C d).                quad (19)
$
If (15) fails with a sufficiently large constant
in its $E$, this is at most $exp(-P/(2E))$ where
the latter $E$ is the one in (19).

Scale to the unit disk and normalize the product
by the displayed upper bound. Its negative log
modulus at zero is at most $N^C d$ by (7).
Jensen bounds the number of zeros in the
three-quarter disk by $N^C d$. Remove their
Blaschke factors for the unit disk. The quotient
is bounded by one, and on the half disk its
negative log modulus is at most $N^C d$ by
Harnack at zero.

#pagebreak()
= The interval of radii

Consequently if $P$ exceeds $E d$ with a sufficiently
enlarged constant in $E$, the moduli in (19) within
the half disk lie in at most $N^C d$ intervals of
length
$
                      S_l exp(-P/(E d))                     quad (20)
$
after returning to (2). In fact some Blaschke
factor must have modulus below $exp(-P/(N^C E d))$
with $E$ as in (19). Each such condition gives
a disk of at most twice that radius in the unit
coordinates, and then an interval for the modulus.
If there are no factors the small-value set is
empty under the stated inequality.

The total number of intervals is at most $N^C 2^n$
by page seven. For $P>E d_(l)(v)$ with one further
increase of $C$ this makes the sum of the lengths
in (20) less than $S_l/100$, since even a factor
$N^2$ in the threshold is affordable. Together
with the null-cone estimate this cannot cover
the interval on page twenty-one. This proves
(15), including the case of no component.

We finish with the input from the #po. Use
Theorem 2 there with the same $beta$ and fix
any admissible smaller exponents, for example
$rho=beta/2$ and
$alpha=min(beta/16,(beta-2/3)/2)$. Use the
regular level there with its parameter $F$
in the interval
$
                  [E Delta,E Delta+1],
$
where $E$ has a constant large enough to exceed
the threshold in (15) strictly. Use $P=F$ in
(14). In this paragraph $F$ is the level, not
an angular field.

#pagebreak()
= How many labels must qualify

At every physical start use the polar normalization
of pages five and six there, with
$
    z=(x-p_1)/norm(x-p_1)^2, quad
                   v_i=norm(x-p_i)/norm(x-p_1).
$
For any edge of its stopping graph in Theorem 2
there is a continuous motion to a point with
both endpoint depths at least $T$, satisfying
(14) throughout. Indeed (6) there gives the
position and radicand bounds, the chosen domain
gives the field bound, and (12) there bounds
the chance of failure of the potential condition
*at any time* by $e^(-P/2)$. The successful
stopping event has probability at least $n^(-C_3)$
there, so can be intersected with this good event.
Use $B("start")=v^2$.

At the real start at most one label can have
depth above $T-1$. Indeed two such sites would
both be within $e^((1-T)/2) norm(x-p_1)$ of
$x$. Even one such site bounds $norm(x-p_1)$
by a constant by the triangle inequality. Two
would contradict the gap bound. Thus except for
at most one label per start, every endpoint of
every edge must cross the interval on page
twenty-one. By (15) all these endpoints have
$d_(l)(v)>Delta$.

Under (4) this leaves at most $b$ possible
vertices incident to edges, hence fewer than
$b^2$ edges. Theorem 2 of the #po bounds the
number of such starts by (10) there. Absorb the
factor $(1+P)n^C$ in $E Delta$ to obtain (5).
The stated consequences follow from the binomial
sum estimate on page four there.

This is a restriction on connected angular
continuation in addition to the simultaneous
contact conditions in that argument. The proof
does not assign a common signing to different
weak centers.
