#set document(title: "Pressure and the location of small positive harmonic moments")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let pm = link("maxwell-positive-moments.typ")[dispersion argument]
#let ii = math.upright("i")
#let Im = math.op("Im")
#let card = math.op("card")
#let supp = math.op("supp")
#let dist = math.op("dist")

= Where small moments need many sites

Can at most $n$ positive masses in the unit
ball of $RR^3$ imitate a mass at zero through
a linear number of harmonic moments? We give
necessary conditions on the *locations* of
the masses, allowing arbitrary positive weights.
The locations can move with $n$ and can repeat.

One consequence concerns the limiting support
of the unweighted counts. Suppose this is a
compact null set with connected complement.
If a fixed positive share of the mass stays
away from zero, we find a harmonic moment of
order $o(n)$ and size at least $exp(-o(n))$.
For example, any compact planar support or a
finite union of compact smooth curves works.
There can be $o(n)$ arbitrary exceptions,
even carrying nearly all the mass.

A second result works with no lower bound
on the share away from zero. On polynomial
scales, under a tightness condition on the
number of occupied scales, failure at precision
$exp(-epsilon n log n)$ forces accumulation
at a power-weighted maximum. In particular
we can allow arbitrary clusters shrinking to
finitely many points on each relative annulus.

The proofs combine a local count, continuation
from infinity and an interpolation argument.
The local count also gives a test with tangent
lines. These are paper results.

#pagebreak()
= The scalar test

Use at most $n$ points $a_i$ of norm at most
one with positive masses $w_i$ summing to one.
Use bilinear products and Hermitian norms.
Write
$
 M_k=sup_(z dot z=0, norm(z)=1)
             abs(sum_i w_i (z dot a_i)^k), quad
 nu_n=frac(1,n) sum_i delta_(a_i).
$
We give two sufficient conditions. All limit
conditions include passage to subsequences.

+ Suppose every weak limit of $nu_n$ has
  support of Lebesgue measure zero with
  connected complement. If
  $sum_i w_i norm(a_i)^2$ is bounded below
  by a positive constant, then
  $
     M_k>=exp(-o(n)) quad "for some" quad 1<=k=o(n).    quad (1)
  $
+ Suppose $n^(-A)<=norm(a_i)$ with fixed $A>0$.
  For each fixed $epsilon>0$, all but
  $epsilon n$ labels must fit in boundedly
  many dyadic radial bands, uniformly in $n$.
  For every choice $n^(-A)<=b_n<=1$ suppose
  every limit of
  $
     frac(1,n) sum_i delta_(a_i/b_n)
     quad "on" quad {y:1/3<norm(y)<3}
  $
  has locally finite support. Here convergence
  is against continuous functions of compact
  support. Then
  $
    M_k>=exp(-o(n log n)) quad "for some" quad 1<=k=o(n). quad (2)
  $

The second condition means finitely many
support points in each compact subset of
the open annulus. We prove more precise
obstructions than these two statements.

#pagebreak()
= Inverse sites and examples

For the #sl use its page two variables
$
 a_i=frac(R(p_i-p_j),d_i^2), quad
 c_i=frac(q_i,d_i), quad d_i=norm(p_i-p_j), quad
 w_i=frac(c_i,sum_(l in S) c_l)
$
on a positive exterior list $S$. With
$n^(-A)<=R<=d_i<=2$, the lower radius
hypothesis in the second test holds with
an enlarged exponent. If $sum_(i in S)c_i>=exp(-o(n log n))$,
either conclusion gives the moment hypothesis
there for $E=epsilon n log(n+2)$ at fixed
$epsilon>0$. The mass bound holds if $S$
contains a strongest site. The chart and branch
hypotheses are separate.

With the lower second moment in the first
test one can have $n-o(n)$
inverse sites tending uniformly to a fixed
plane, with the other sites anywhere.
The plane can miss zero. The limiting
support lies in its compact intersection
with the closed ball. The complement of this support is
connected since one can leave the plane
and join opposite sides around the ball.
For a finite union of smooth compact curves
one can join any two points of the complement
by two segments. The rays from either point
through the curves sweep zero volume, by
parametrizing on bounded pieces.

For the second test take boundedly many
dyadic radial scales in $[n^(-A),1]$. At each
scale $b$ take at most a fixed number of balls
of radius $o(b)$, uniformly, with centers at
distance between $b$ and $2b$ from zero.
Allow arbitrary populations, masses and
$o(n)$ additional points in the radial range.
Any tested annulus meets only boundedly many
of the balls for large $n$. Mass can tend to
zero at every fixed positive radius.

#pagebreak()
= A finite local count

We first work with real signed coefficients $c_i$
at $y_i in RR^3$, with at most $N$ labels.
Let $P_k$ be the Legendre polynomial normalized
by $P_(k)(1)=1$. For real unit $e$ put
$
 Z_(k)(e,y)=norm(y)^k P_(k)(frac(e dot y,norm(y)))
$
with its polynomial value at zero. Take an
integer $m>=1$ and assume
$
 abs(c_i) norm(y_i)^m <=1, quad
 sup_e abs(sum_i c_i Z_(k)(e,y_i))<=e^(-m)
              quad (0<=k<=m).                             quad (3)
$
This first inequality is the pressure bound.
In applications a largest weighted power
sets the units.

Fix $0<kappa<=1/100$. Take a real unit vector
$u$ and define
$
 x=u+h d, quad norm(d-u)<=1/8, quad
 I={i:norm(y_i)<1+h/2}.
$
Project using $L=e+ii v$ with $e,v$ orthonormal
real vectors. Write
$
 b_i=frac(h(y_i-x),norm(y_i-x)^2), quad
 z_i=L dot b_i quad (i in I).                             quad (4)
$
In particular $norm(y_i-x)>=frac(3h,8)$ on $I$.

*Local theorem.* There are $c>0$, $C>=1$ depending
only on $kappa$, valid when $max_i abs(c_i)<=exp(c m h)$ and
$
    0<h<=1/C, quad m h>= C log(N+m+2).
$
Suppose some $j in I$ has
$c_j>=exp(-c m h)$ and $Im z_j>=6kappa$.
Suppose all $i in I$ with $Im z_i>=kappa$
have $c_i>=0$.

#pagebreak()
= The necessary population

Then, writing $H=m h$, we have
$
 card {i in I: Im z_i>=kappa, c_i>=e^(-H)}
                                        >= c H.            quad (5)
$
All labels counted here satisfy
$
 norm(y_i-u)<=C h, quad
 e^(-H)<=c_i<=exp(C H), quad
 abs(log(c_i norm(y_i)^m))<= C H .
$
Indeed $norm(y_i-x)<=h/kappa$ by (4), so
these bounds follow from (3).

For example let $y_j=u$ with $c_j=1$. If
all negative labels are at distance at least
$C h$ from $u$, take $d=u$, $v=-u$ and any
perpendicular $e$. Then $Im z_j=1$ and (5)
requires at least $c m h$ labels within $C h$
of $u$. Only the signs close to $u$ matter.
The theorem has no lower bound on individual
spacings or on the other coefficients. The coefficient ceiling matters in the
continuation below. The later tests on a
range of orders will dispense with it.

== Extracting zonal moments

We recall two identities used below.
For each unit $e$, let $v$ run with uniform
probability over the perpendicular unit
circle. Then
$
      Z_(k)(e,y)=integral ((e+ii v) dot y)^k dif v.         quad (6)
$
Indeed the average is homogeneous harmonic
and zonal, with value one at $y=e$.
Thus the null moment bound at order $k$
implies the zonal bound with factor $2^(k/2)$.

#pagebreak()
= A Cauchy transform from a real field

Conversely by the spherical harmonic addition
formula, using uniform probability on $S^2$,
$
 (L dot b)^k=(2k+1) integral_(S^2)
                   (L dot e)^k Z_(k)(e,b) dif e .
$
Both harmonic facts follow as well by the
Legendre expansion about the polar axis.

For any $J subset.eq I$ consider
$
 U_(J)(X)=sum_(i in J) frac(c_i,norm(X-y_i)), quad
 G_(J)(z)=sum_(i in J) frac(c_i h,norm(x-y_i)) frac(1,z-z_i).
$
Suppose the closed real ball about $x$ of
radius $D h$ misses all $y_i$ in $J$ and
$abs(h U_J)<=B$ there. Then
$
            abs(G_(J)(z))<=C_0 B/abs(z)
                 quad (abs(z)>=2/D).                     quad (7)
$
Here $C_0$ is absolute. Indeed expand
$h U_(J)(x+D h e)$ by the Legendre generating
function. Its part of degree $k$ in $e$ is
$
  D^k sum_(i in J) frac(c_i h,norm(x-y_i)) Z_(k)(e,b_i).
$
Its supremum is at most $(2k+1) B$ by the
addition formula and $abs(P_k)<=1$ on
$[-1,1]$. The last integral identity and
$abs(L dot e)<=1$ give a bound
$(2k+1)^2 B D^(-k)$ for the coefficient of
$z^(-k-1)$ in $G_J$. Sum the geometric series
with these polynomial factors.

#pagebreak()
= Truncation at the pressure order

For real $X!=0$ put
$
 T_(i)(X)=sum_(k=0)^m frac(c_i Z_(k)(X/norm(X),y_i),norm(X)^(k+1)).
$
We claim for some absolute $c_0>0$
$
     abs(h U_(I)(X))<=exp(-c_0 H)
                 quad (norm(X-x)<=h/16).                  quad (8)
$
In this ball $norm(X)>=1+frac(13h,16)$. The total
$sum_i T_i$ is bounded by $(m+1)e^(-m)$ by (3).
For $i in.not I$ each term of $T_i$ is bounded
using
$
 frac(abs(c_i) norm(y_i)^k,norm(X)^k)
 <=norm(y_i)^(k-m) norm(X)^(-k)
 <=(1+h/2)^(-m).
$
For $i in I$ the expansion converges, and
its tail after degree $m$ is at most
$
 frac(norm(X)^(-m),norm(X)-norm(y_i)).
$
This uses the pressure bound also when
$c_i$ is large. Summing, multiplying by $h$
and taking $C$ sufficiently large proves (8).
In particular (7) gives
$
       abs(G_(I)(z))<=exp(-c_0 H/2) quad (abs(z)>=32).
$
Discard the terms of $G_I$ with
$abs(c_i)<e^(-H)$, writing $G$ for the
result. On $abs(z)>=32$ its bound is still
$exp(-c_1 H)$ with absolute $c_1>0$.

#pagebreak()
= Continuing to a circle

Let $S$ be the labels counted in (5),
$s=card S$ and
$
        Q(z)=product_(i in S) frac(z-z_i,100).
$
On $Im z>2kappa$, $abs(z)<80$, the product
$Q G$ is holomorphic and bounded by
$(3N/kappa)exp(c H)$. Indeed $abs(z_i)<3$
and each retained pole either cancels a
factor or has denominator of modulus at
least $kappa$ there. On the unit disk about
$40 ii$ the bound is $exp(-c_1 H)$.

Therefore on $abs(z-z_j)<=2 kappa$ we have
$
             abs(Q(z) G(z))<=exp(-c_2 H)
$
for some $c_2>0$ depending only on $kappa$.
To see this, follow a straight segment from
$40 ii$ to any point of this disk in steps
at most $kappa/4$. On disks of radii $kappa/4$,
$kappa/2$, $kappa$ use three circles for the
logarithms of the maxima. At each step at
least half the previous coefficient of the
small bound remains. The number of steps is
bounded in terms of $kappa$. Thus we may
first choose $c$ sufficiently small and then
$C$ sufficiently large in the local theorem.
This explains why a general upper bound
$exp(O(H))$ with a large constant would be
inadequate in this step.

For some $kappa<=rho<=2 kappa$,
$
 min_(abs(z-z_j)=rho) abs(Q(z))>=exp(-C_2 s)
$
with $C_2$ depending only on $kappa$.
Indeed bound each distance below by
$abs(rho-abs(z_i-z_j))$ and average logarithms
in $rho$, using integrability at zero.

#pagebreak()
= Positive residues and a tangent test

Every retained term inside that circle has
a positive residue, counted also at coincident
poles. The term at $j$ has residue at least
$6 kappa exp(-c H)$, by (4). Integrating $G$
gives
$
  6 kappa exp(-c H)<=2 kappa exp(C_2 s-c_2 H).
$
Decreasing $c$ further proves (5).

Here is a limiting version. Suppose (3) holds,
$m/n$ is bounded above and below by positive
constants, $N<=n+1$, $max_i abs(c_i)<=e^(o(n))$,
and the negative labels stay a fixed distance
from $u$. Suppose there is a positive label
at $u$ of size at least $e^(-o(n))$. We may rotate
each array to make $u$ fixed. Use
$
   nu=lim frac(1,n) sum_i delta_(y_i)
$
along any subsequence with convergence on
compactly supported continuous functions.
Let $K$ contain the limits of the positions of
positive labels of size at least $e^(-o(n))$,
allowing further subsequences, and no other
points. By (5), for all sufficiently small $r$,
$
                nu(B(u,r))>=c_3 r.                        quad (9)
$
Indeed choose $h=r/(2C)$ in the example on
page five and pass to the limit in a closed
ball. The constant can depend on the lower
bound for $m/n$.

Suppose along $r arrow.b 0$ the images of
$nu/r$ by $y mapsto (y-u)/r$ converge on
compactly supported continuous functions to
a measure carried by a line $T$ through zero.

#pagebreak()
= Passing from the counts to the masses

Then along those same radii, in each bounded
ball the rescaled sets $(K-u)/r$ have distance
to $T$ tending uniformly to zero.

Indeed suppose $(y-u)/r -> Y in.not T$ with
$y in K$ varying. Every point of $K$ has
norm at most one by (3). Choose $d$ near $u$
with $Y in.not "span"(T,d)$, and a unit normal
$v$ to that plane with $v dot Y>0$. Use
$L=e+ii v$ with any perpendicular unit $e$.
For $h=r$ the imaginary part in (4) at $y$
tends to
$
                  frac(v dot Y,norm(Y-d)^2)>0.
$
Choose $kappa$ fixed small enough for a
strict margin above $6 kappa$.

For each such small fixed $r$, realize $y$ by
a subsequence of labels and apply (5).
The conditions on strength and membership
in $I$ hold eventually. All counted labels
satisfy
$
 norm(y_i-u)<=C r, quad
 v dot (y_i-u)>=kappa (3/8)^2 r
$
by (4). Thus $nu$ assigns at least a fixed
multiple of $r$ to this closed set. This
contradicts the specified tangent measure
by testing on a compact set off $T$.

The order of limits matters. When the local
theorem is used with a shrinking $h$ in
the original array one must check its
strength ceiling and $m h$ bound at that
scale. This argument gives no contradiction
when both sets already follow the same line.

#pagebreak()
= A support test from the exterior

We now prove (1). Suppose along a subsequence,
for some fixed $eta>0$,
$
               M_k<=exp(-eta n) quad (1<=k<=eta n).       quad (10)
$
This suffices by diagonal selection, since
otherwise for each fixed $eta>0$ a test
succeeding at that threshold is eventually
available. We will only use sufficiently
small fixed $eta$.

Take weak limits $nu$ of $nu_n$ and $mu$ of
$sum_i w_i delta_(a_i)$. Adjoin a label at zero
of signed mass $-1$. Write $w_i$ also for
this signed coefficient when the zero label
is included. Pass to a Hausdorff limit of
the finite sets
$
     {(a_i, abs(w_i)^(1/n))} subset.eq
                overline(B)(0,1) times [0,1].
$
This uses compactness, for instance by
successive finite nets. Let $K$ consist of
the positions paired with one in that limit.
Thus $0 in K$, $supp mu subset.eq K$, and
every closed set away from $K$ has all its
individual masses exponentially small,
uniformly with some positive rate depending
on the closed set.

For the unbounded component $Omega$ of
$RR^3 without K$ we claim
$
           partial Omega subset.eq supp nu union {0}.     quad (11)
$
There is no assumption on $nu$ in this claim.
The distinction between $K$ and $supp mu$
allows locations carrying only a vanishing
share of the total mass.

#pagebreak()
= Removing exterior outliers

Take $x in Omega$ with unique closest point
$b$ of $K$, and suppose $b!=0$. Join $x$ by
a compact path in $Omega$ to a point of norm
three, extending the path if necessary.
Keep only labels in a fixed sufficiently
small open neighborhood of $K$ whose closure
misses the path. Include the negative label.
For their Newton potential $U$ we have
$
          abs(U)<=exp(-c_x n) quad "on" quad B(x,r_x)     quad (12)
$
for some fixed $c_x,r_x>0$, with the closed
ball disjoint from the kept sites.

First, on real positions of norm at least two
the original potential is exponentially small.
Use (6), (10) and the Legendre expansion,
truncating at $floor(eta n)$ and using total
absolute mass two for the geometric tail.
The constant cancels. Dropping the other
labels costs exponentially little there.
Along the path $U$ stays harmonic and bounded
on balls of a common fixed radius. Propagate
smallness on a finite chain of smaller balls.
For clarity, the spherical $L^2$ norm about
each center is log convex in log radius,
since its square is a sum of nonnegative
multiples of even powers by orthogonality.
Smallness on a ball of radius $s$ and a
uniform bound through $4s$ therefore give
exponential smallness on radius $2s$, using
the sphere at $3s$ and the bounded Poisson
kernel inside it. Take steps shorter than
$s$ and $s$ sufficiently small throughout.

It is important here to remove the outliers
before continuing. A single very small
point charge on the path can destroy the
uniform bound.

#pagebreak()
= Power maxima seen from the path

Invert the retained labels at $x$, putting
$
 A_i=frac(a_i-x,norm(a_i-x)^2), quad
 W_i=frac(w_i,norm(a_i-x)).
$
Their norms $norm(A_i)$ lie in a fixed compact
subinterval of $(0,infinity)$ and $abs(W_i)$
are bounded. By (12) and the spherical
projection used for (7),
$
 sup_e abs(sum_i W_i Z_(k)(e,A_i))
             <=(2k+1) r_x^(-k) exp(-c_x n),              quad (13)
$
decreasing $r_x$ if necessary.

For $m=floor(t n)$ with $t>0$ sufficiently
small and fixed, maximize
$abs(W_i) norm(A_i)^m$ at label $j$. Write
$R=norm(A_j)$, $R_*=1/norm(x-b)$.
As $t$ decreases to zero, in the order of limits
$n -> infinity$ first,
$
    a_j -> b, quad R -> R_*, quad
                 frac(log abs(W_j),m) -> 0.               quad (14)
$
Precisely, each desired tolerance holds for
all sufficiently small fixed $t$ and all
sufficiently large $n$ depending on $t$.
Indeed the competitor tending to $b$ has log
absolute mass $o(n)$ by construction of $K$.
For each fixed $t$ this gives
$
 log R>=log R_* -o(1), quad
 frac(log abs(W_j),m)>=log R_*-log R-o(1).
$
The bounded range of $R$ then forces every
successive limit of the maximizing positions
as $t -> 0$ to lie in $K$. Uniqueness of
the nearest point gives (14).

#pagebreak()
= Recovering the boundary

Fix any neighborhood of $b$ missing zero.
Apply the local theorem with $y_i=A_i/R$,
$c_i=W_i/abs(W_j)$, $u=y_j$, $kappa=1/100$.
For $t$ small and $n$ large, $j$ is positive
and (13) gives (3) since $R^(-k)$ costs at
most $exp(O_(x)(m))$ and $1/abs(W_j)$ obeys (14).

Choose a small fixed $h>0$ so all labels
within $C h$ of $u$ in these coordinates
come from a closed ball inside the chosen
neighborhood, for $a_j$ sufficiently near
$b$. This uses the uniform continuity of
the inverse coordinate change on compact
annuli. Now take $t$ small enough for this
closeness, the preceding estimates and
$max_i abs(c_i)<=exp(c m h)$ by (14).
The example after (5) gives at least
$c h floor(t n)$ labels there. The closed
ball thus has positive $nu$ measure. Since
the neighborhood was arbitrary, $b in supp nu$.

Every boundary point can be approached by
such nearest points, allowing zero. Indeed
take $x$ in $Omega$ near that point, choose
a closest point $b$ of $K$ and move $x$ part
way along the segment towards $b$. The open
segment is in $Omega$ and $b$ becomes uniquely
closest by the strict triangle inequality
off the ray. This proves (11).

The exponent from the path, the order
parameter $t$ and the positive count fraction
may all depend on the neighborhood. No uniform
rate in its radius is claimed in (11).

#pagebreak()
= Why the limiting mass is restricted

Put $F=supp nu union {0}$. Under the first
test, $RR^3 without F$ is connected. Deleting
one point from a connected open subset of
three-space preserves path connectivity,
by detouring inside a ball. By (11) the
unbounded component $Omega$ contains all
of $RR^3 without F$, since its intersection
with that set is both open and closed there.
Thus $K subset.eq F$.

The Newton potential of $mu-delta_0$ vanishes
on $Omega$. Use (12) at any fixed point there,
with the same path argument regardless of
the nearest point. The retained measures have
the same weak limit and the kernel is bounded
and continuous on their common compact support
away from that point.
The potential is locally integrable and $F$
has measure zero. It therefore vanishes as a
distribution. Applying the Laplacian gives
$mu=delta_0$, since the fundamental solution
$1/norm(x)$ has Laplacian $-4pi delta_0$.
This contradicts the lower second moment
and proves (1).

There is also a conclusion for very small
individual masses. If $K subset.eq F$ and
$RR^3 without K$ is connected, $K$ itself
must be connected. Otherwise one compact
part could be separated from zero and the
rest by a smooth closed surface in $Omega$.
For example take a regular level of a smooth
cutoff equal to one near that part and zero
near the rest. By (12) and interior derivative
bounds the flux of the retained field across
this surface is exponentially small. Use
finitely many balls and delete all labels
outside a sufficiently small neighborhood
of $K$, which preserves the estimates.
Positivity inside contradicts a label of size
$e^(-o(n))$ there.

#pagebreak()
= Very small labels and changing scales

In particular if $F$ is totally disconnected
with connected complement, then $K={0}$.
Indeed $K subset.eq F$ by (11) and
$RR^3 without K$ contains the dense connected
complement of $F$. A totally disconnected
compact set has empty interior.
This excludes even one mass $e^(-o(n))$ staying
away from zero.

For another way to use (1), suppose (2)
fails at some fixed threshold, so
$
 M_k<=exp(-eta n log n)
              quad (1<=k<=eta n)                          quad (15)
$
on a subsequence. Continue to require the
polynomial lower radius in the second test.
Take $m=floor(t n)$ with $0<t<eta/(10A+10)$
and a winner $j$ of $w_i norm(a_i)^m$.
Let $R=norm(a_j)$. Delete all $norm(a_i)>2R$
and divide the remaining positions by $2R$.
For $0<=k<=m/2$ the total absolute contribution
of the deleted labels at the new scale is
at most
$
 sum_(norm(a_i)>2R) w_j
       (R/norm(a_i))^(m-k) 2^(-k) <= n 2^(-m).
$
Thus the remaining total mass tends to one.
For positive orders through $m/2$, (15) costs
at most $n^(A m)$ to rescale. After normalizing
the remaining mass to one we have (10) with
some smaller constant. So the obstructions
(11) and the preceding consequences apply at
this moving scale as well.

In the next argument we need no lower bound
on the mass share at a winning scale.

#pagebreak()
= A range of orders

We prove (2) using (15). The pressure at a
positive real order $p$ is the convex function
$
  F(p)=max_i (log w_i+p log norm(a_i)).
$
Consider some integer $m$, a label $j$ attaining
the maximum, $R=norm(a_j)$, $u=a_j/R$ and
$
   y_i=a_i/R, quad r_i=norm(y_i), quad
   c_i=w_i/w_j, quad z_i=(u+ii v) dot y_i
$
for any perpendicular unit $v$. Thus
$z_j=r_j=c_j=1$. We will use
$
  abs(sum_i c_i z_i^k)<=e^(-m)
                  quad (m<=k<=m+d),                      quad (16)
$
where $1<=d<=m$. On any range
$alpha n<=m<=2 alpha n$ with sufficiently
small fixed $alpha>0$ depending on $A,eta$,
(15) gives (16) even with $d=m$.
Indeed $1/w_j<= n n^(A m)$ by comparison
to a largest mass. The remaining cost is at
most $(sqrt(2) n^A)^(2m)$. We can and do
require (16) with upper bound $e^(-10m)$
on this range.

We first give two finite counts valid under
(16) alone with its displayed bound. The
estimates
$
  c_i r_i^(m plus.minus d)<=e^B                            quad (17)
$
hold whenever $F(m plus.minus d)$ lie at
most $B$ above the winning affine function.
In particular
$
     c_i r_i^m<=exp(B-d abs(log r_i)).
$
Only these inequalities, positivity and
$abs(z_i)<=r_i$ will be needed.

#pagebreak()
= Interpolation without a spacing bound

Take a list $S$ of $s>=1$ labels including $j$.
Let $0<rho<=1/16$. We use $D(z)=1$ or a
polynomial factor to be specified, nonzero
on $abs(z-1)<=2 rho$. Put
$
 A_(S)(z)=product_(i in S) frac(z-z_i,max(1,abs(z_i))).
$
On some circle about one of radius
$rho<=r<=2 rho$ we have
$
                abs(A_S)>=exp(-C s log(2/rho)).
$
For $abs(z_i)>4$ the normalized distance is
bounded below by $1/2$. For the rest average
the logarithm as on page eight, scaling the
interval of radii to $[1,2]$.

Use the polynomial of degree at most $s-1$
$
 P(z)=frac(1,2pi ii) integral_(abs(xi-1)=r)
 frac(A_(S)(xi)-A_(S)(z),(xi-z) A_(S)(xi))
                frac(dif xi,xi^m D(xi)).                  quad (18)
$
By the Cauchy formula $z_i^m D(z_i) P(z_i)$
is one inside the circle and zero outside
for every $i in S$, including repetitions.
If $max abs(1/D)<=e^L$ on the circle, the
sum of the absolute coefficients satisfies
$
    norm(P)_1<=exp(C m rho+L+C s log(2/rho)).              quad (19)
$
Indeed $norm(A_S)_1<=2^s$. The divided
difference of each monomial through degree
$s$ has coefficient sum at most $s 2^s$
as a polynomial in $z$ for $abs(xi)<=2$.
Also $abs(xi)^(-m)<=exp(4m rho)$.

#pagebreak()
= The count in a broad annulus

Suppose $D_0>=1$, $B<=d D_0/16$ in (17)
and $d>=C log(n+m+2)$, for a sufficiently
large absolute $C$. Then for some absolute
$c>0$
$
 card {i:abs(log r_i)<=D_0}
 >= c min(d, frac(min(m,d D_0),
              log(2+m/(d D_0)))).                         quad (20)
$
In particular the right side can be replaced
by $c' d$ if $D_0>=log(2+m/d)$, since then
$min(m/d,D_0)$ dominates $log(2+m/(d D_0))$
up to an absolute factor.

Use (18) on this set with $D(z)=1$ and
$
          rho=c_0 min(1,d D_0/m)
$
for a sufficiently small absolute $c_0$.
If (20) fails with $c$ small, then $s<=d/4$
and
$
     log norm(P)_1<=min(m,d D_0)/16 .
$
Indeed $log(2/rho)<=C_(c_0) log(2+m/(d D_0))$,
so (19) applies. Outside the selected set
the triangle inequality and (17) give
$
 c_i abs(z_i^m P(z_i))
 &<= norm(P)_1 exp(B-(d-s) abs(log r_i)) \
 &<= exp(-frac(d D_0,2)).
$
The total outside contribution has modulus
less than $1/4$. Inside it is real and at
least one. But (16) bounds the whole sum
by $e^(-m) norm(P)_1<1/4$. This proves (20).

A large radial gap here pays for the
interpolation even when the available range
$d$ is a small fraction of $m$.

#pagebreak()
= A smaller projected cap

Suppose $0<h<=1/10$ and
$
     B<=c_0 d h, quad d h>=C log(n+m+2)
$
in (17), with sufficiently small and large
absolute constants respectively.
Let
$
  S={i:abs(log r_i)<=h, abs(z_i-1)<=h}.
$
Then
$
              s=card S>=frac(c d h,log(frac(2m,d h))).       quad (21)
$
These labels have $norm(y_i-u)<=3 sqrt(h)$
by expanding the square, and
$abs(v dot y_i)<=h$.

Take $l=ceil(16/h)$, $q=floor(d/(4 l))$ and
$
       D(z)=((1+z+dots+z^(l-1))/l)^q .
$
It has degree at most $d/4$ and coefficient
sum one. Always
$abs(D(z))<=max(1,abs(z)^(l q))$. For
$abs(z-1)>h$ the finite geometric sum
improves this to
$
  abs(D(z))<=8^(-q) max(1,abs(z)^(l q)).
$
Here $q>=c_1 d h$ for an absolute $c_1>0$.

Use $rho=c_2 frac(d h,m)$ in (18). On the disk
$abs(z-1)<=2rho$ the polynomial inside the
power differs from one by at most $C_2 l rho$,
by the factored differences $z^k-1$.
For sufficiently small $c_2$ this is at
most $1/2$, and the inverse power costs
at most $exp(C_3 d rho)$.

#pagebreak()
= Proof of the cap count

Assume (21) fails. For any sufficiently
small fixed $gamma>0$ we can take $c_2$ and
then $c$ sufficiently small in terms of
$gamma$ to ensure
$
       log norm(P)_1<=gamma d h, quad s<=d/4
$
by (19). The degree of $D P$ is at most
$d/2$. For every $i$ outside $S$,
$
 c_i abs(z_i^m D(z_i) P(z_i)) <=
 exp((gamma+c_0)d h-d/2 abs(log r_i))
$
with the extra factor $8^(-q)$ when
$abs(z_i-1)>h$. Thus we get an exponential
saving in $d h$ throughout the complement,
choosing $gamma+c_0<min(1/4,c_1/2)$.
The sum of these absolute values is less
than $1/4$ for $C$ large. As before the
selected labels contribute at least one
and (16) gives a contradiction.

There is a useful refinement when the
directional count concentrates very close
to the winning point. In (21) we can count
only the labels with
$
                rho/2<=abs(z_i-1)<=h,
                                                      quad (22)
$
still imposing $abs(log r_i)<=h$. Indeed use
(18) with $S$ restricted to this list and
add repeated interpolation at the center
as described next. For this refinement
we decrease the radius parameter to
$
     rho=c_2 frac(d h,m log(frac(2m,d h))) .
$

#pagebreak()
= Keeping an entire central cluster

Here and in (22) we can decrease $c$ and
increase $C$. Put $b=frac(d h,log(frac(2m,d h)))$.
Suppose the list in (22) has size $s<c b$.
Add $p=ceil(c_3 b)$ copies of the number one
to the interpolation nodes, where $c_3>0$
is sufficiently small compared with the
chosen $gamma$. We can assume $b$ as large
as needed by increasing $C$ in the hypothesis.
Use
$
        A(z)=(z-1)^p A_(S)(z)
$
in (18). The proof does not require the
original list to contain $j$ after this change.

Choose $c_2$ small enough compared to $c_3$.
The new estimate (19) has the cost
$
 C m rho+C_3 d rho+
 C s log(2/rho)+ C p log(2/rho).
$
Here $log(2/rho)<=C(1+abs(log c_2))log(frac(2m,d h))$.
Take for instance $c_2=c_3^2$ and then $c<=c_3^2$
after taking $c_3$ small. The last display
is at most $gamma d h$, and $s+p<=d/4$.

For $abs(z-1)<rho/2$, (18) has error from one
after multiplication by $z^m D(z)$ given by
$
 frac(z^m D(z),2pi ii) integral_(abs(xi-1)=r)
         frac(A(z) dif xi,(xi-z) A(xi) xi^m D(xi)).
$
Here the error is one minus the value.

#pagebreak()
= The circle for the central error

On the same circle as in (19) we may require
$
      abs(A(z)/A(xi))<=2^(-p)exp(C s)
                 quad (abs(z-1)<rho/2).
$
To see this, nodes at distance at least $4rho$
from one cost at most three each in the ratio
and at most $C log(2/rho)$ each in the inverse
product estimate. For closer nodes the
numerator distance is at most $5rho$. Bound
the denominator below as before by
$abs(r-abs(z_i-1))$, choosing $r$ by averaging
the sum of the nonnegative quantities
$
          log frac(6rho,abs(r-abs(z_i-1)))
$
for these nodes. Their total is $O(s)$ for
some radius. The copies at one directly give
the factor $2^(-p)$.

The error is therefore bounded by
$
          4 exp(C m rho+C s) 2^(-p)<1/4,
$
by the choices of constants and sufficiently
large $b$. Every central label with
$abs(log r_i)<=h$ now contributes at least
$frac(3c_i,4)$ in real part. In particular the
winner contributes one. The other selected
labels contribute nonnegatively by exact
interpolation. The previous outside estimates
are unchanged, proving the refinement.

Thus even an arbitrarily large population
collapsing very close to one cannot by itself
supply the required counts.

#pagebreak()
= Returning to moving arrays

Here is the obstruction we will use. Choose
$alpha>0$ as on page seventeen and consider
winning radii $R(p)$ on
$alpha n<=p<=2alpha n$. Fix a tie rule,
for example the larger radius. These radii
are nondecreasing, by comparison of the two
winning affine functions at two different
orders.

Suppose along a subsequence all winning
radii on some fixed interval of $p/n$ of
positive length are comparable to $b_n$,
with fixed comparison constants. Under (15)
some further subsequence then has a winning
point
$
            u=lim a_j / R(m)
$
which is an *accumulation point* of the
limiting counting support at this scale.
Here the winning label $j$ and the order
$m$ can vary, and the scale in the count
is exactly $R(m)$.

Indeed subtract the affine function
$n t log b_n$ from $F(n t)$ and divide by
$n$. After subtracting a constant to fix
one value, the resulting convex functions
have a common Lipschitz bound on this
interval, since every active slope is
$log(R(n t)/b_n)$. Take a uniformly convergent
subsequence on a closed subinterval. Choose
an interior differentiability point $t$
of the limit and $m=floor(n t)$.
The active slopes at $m/n$ converge to
that derivative by bounding them between
secants.

#pagebreak()
= Linear populations approaching the winner

Choose any perpendicular unit $v$ for each
array. For each sufficiently small fixed
$h>0$, there is a fixed $tau>0$ such that
$d=floor(tau n)$ satisfies the assumptions
of (21) eventually. Indeed the two deviations
in (17) divided by $n$ converge to the errors
in the tangent line of the limiting convex
function at $t plus.minus tau$, which are
$o(tau)$. This allows $B<=c_0 d h$.

Pass once more to a subsequence so $u$ exists
as a limit and the counting measures at scale
$R(m)$ converge on the open annulus in the
second test. For each fixed small $h$, (22)
gives a positive fraction of all $n$ labels
in a closed annulus about $u$ with outer
radius $4 sqrt(h)$ and positive inner radius
depending on $h$. Indeed $rho$ is bounded
below for this fixed $h$, and
$
       abs(z_i-1)<=norm(y_i-a_j/R(m)).
$
Take $h$ small enough that these closed
annuli lie inside the tested region.
Consequently $u$ is an accumulation point,
as claimed.

It remains to find a stable interval of
scales. The tightness condition on page
two allows exceptional labels of arbitrary
strength. In particular we cannot simply
discard them before finding the winners.
We use (20) to charge the orders on which
the winning radii avoid the main scales.

#pagebreak()
= Paying for a change of scale

Fix a small $epsilon>0$ to be chosen in terms
of $alpha$ only. Cover all but $epsilon n$
labels in log radius by $K$ intervals of
length $log 2$, with $K$ bounded independently
of $n$. Call their closed union $E$.

Take a sufficiently large fixed dyadic
number $L_0$ depending on $K,alpha$. In each
gap of $E$ split at the midpoint so that on
each half the distance to $E$ is measured
from one endpoint. Use the whole gap on
an unbounded side. For $L=L_0,2L_0,dots$,
consider the part where that distance
belongs to $[L,2L)$. Divide this range of
distances into 128 equal subintervals and
intersect with the half gap. Assign boundaries
consistently.

For each resulting bin the orders $p$ for
which $log R(p)$ is there form an interval
of some length $lambda$, by monotonicity.
Only $O_(A)(K log(n+2))$ bins need be used,
since we can center the covering intervals
within bounded distance of $[-A log n,0]$
and all winning log radii are in that range.

Ignore intervals with
$
       lambda < C' log(n+2)+ n exp(-L/8).
$
Their total length is at most $alpha n/4$
eventually. Indeed the logarithmic term costs
$o(n)$, and for the other term use at most
$256(K+1)$ bins per dyadic $L$ and take
$L_0$ sufficiently large.

#pagebreak()
= Charging only the exceptional labels

On each remaining interval take an integer
$m$ nearest its midpoint and $d=floor(lambda/4)$.
The whole range from $m-d$ to $m+d$ is inside.
The winning slopes differ by at most $L/128$.
Thus (17) holds with $B=d L/128$.
For $D_0=L/4$ the hypotheses of (20) hold
by increasing $C'$ and $L_0$. In particular
$
          log(2+m/d)<=log(2+10 alpha e^(L/8))<=L/4.
$
Each such interval therefore needs at least
$c lambda$ labels within $L/4$ in log radius
of its chosen winner, with absolute $c>0$.

All these labels lie outside $E$. Each is used
only boundedly often, independently of $K$.
It stays in the same gap as the bin since
the distance of the bin to $E$ is at least
$L$. Its own distance to $E$ must lie between
$3L/4$ and $9L/4$, allowing boundedly many
dyadic $L$ and at most 256 bins per gap and
$L$. Hence these intervals cost a total
length at most $C'' epsilon n$ with absolute
$C''$. Choose $epsilon$ so this is less than
$alpha n/4$.

At least half the order interval now has
winning log radii within $L_0$ of $E$.
One of the $K$ enlarged intervals accounts
for a length at least $alpha n/(2K)$ and
its preimage is an interval. Extracting
a subsequence of its normalized endpoints
gives a fixed interior interval of positive
length. This supplies the comparable scales
on page twenty-four. The resulting accumulation
contradicts local finiteness and proves (2).

#pagebreak()
= An alternative with many scales

There is a quantitative variant requiring
no tightness. Continue to assume
$n^(-A)<=norm(a_i)<=1$. Write $ell=log(n+2)$.
Suppose that outside a single exceptional
list of
$
                     o(n/(ell log ell))
$
labels the following holds for every $b$ in
the radial range. On the annulus
$1/3<norm(a_i)/b<3$ the points $a_i/b$
are in clusters of diameter
$o(1/(ell log ell))$, with distinct clusters
separated by a fixed positive distance.
All small quantities are uniform in $b$.
Then (2) still holds.

Assume (15). As before choose $alpha>0$.
Fix $h>0$ small in (21), with $6 sqrt(h)$
less than the cluster separation and
$h<=1/10$. Divide the log radius range into
intervals of length at most $c_0 h/2$,
using $O_(A,h)(ell)$ intervals. By monotonicity
one accounts for an order interval of length
at least $c_(A,h,alpha) n/ell$ within
$[alpha n,2 alpha n]$. Take $m,d$ as on the
preceding page. Then (17) holds with
$B<=c_0 d h$.

One detail is that the winner itself could
be exceptional. If the main cluster projects away from one,
we will instead impose an approximate zero at
that entire cluster. We choose $c_0$ small
enough also for this step.

#pagebreak()
= A cluster missing the winner

Use the notation of (21) and (22), and
$B_1=frac(d h,log(frac(2m,d h)))$. Here $B_1$ is at
least a fixed positive multiple of
$n/(ell log ell)$. Set $rho=c_2 B_1/m$ as on
page twenty-two. Constants for the interpolation
are fixed first, before $c_0$ in (17) and
before the binning on page twenty-eight.
The set $S$ of (21) contains $o(B_1)$
exceptions. Its other labels are in one
cluster by the diameter bound for $S$.
There must be some by (21), and their
projected diameter is $o(rho)$.

Choose a projected point $z_*$ of this cluster
in $S$, and write $a=abs(z_*-1)$. If
$a<rho/4$, (22) is impossible, so suppose
$a>=rho/4$. Use (18) with circle radius
between $rho/64$ and $rho/32$ and with the
nodes consisting of all exceptions in $S$
and $p=ceil(c_3 B_1)$ copies of $z_*$.
The winner is an exception. Use the same
$D$ as in (21). Bounds (19) and the proof
of (22), with this fixed change of the
radius, again give
$
       log norm(P)_1<=gamma d h, quad deg(D P)<=d/2.
$
Thus the contribution outside $S$ has modulus
less than $1/4$, and the exceptions in $S$
contribute at least one by interpolation.

For a point $z_i$ of the cluster in $S$
we have, with $lambda_n -> 0$,
$
  abs(A(z_i)/A(xi))<=
   exp(C s) (C a/rho)^s (lambda_n rho/a)^p,               quad (23)
$
where $s=o(B_1)$ counts the exceptional nodes.

#pagebreak()
= Absorbing the variation of the power

Indeed $abs(xi-z_*)>=a/2$. For the exceptional
nodes within $rho/8$ of one use the same
averaging of distance logarithms as on page
twenty-three. Their numerator distances are
$O(a)$. For more distant nodes each ratio
is $O(a/rho)$ by the triangle inequality.
This proves (23) with the same circle choice.

As $z_i$ is outside the circle, only the
error integral from page twenty-two occurs.
On the circle the reciprocal factors cost
$exp(O(m rho))$, and its length divided by the
distance to $z_i$ is bounded. Moreover
$
     c_i abs(z_i^m D(z_i))<=exp(min(B,C d a)).
$
Indeed use (17) for the first bound, and
$c_i r_i^m<=1$, $abs(z_i)<=1+2a$ for the second.
Consequently the log absolute contribution
of a cluster label is at most
$
 O(B_1)+min(B,C d a)+
            p log lambda_n -(p-s)log(a/rho).              quad (24)
$

If $rho$ stays bounded below then $B=O(B_1)$
and (24) divided by $B_1$ tends to $-infinity$.
If $rho ->0$ and $a<=sqrt(rho)$, then
$d a=o(B_1)$ since $h$ is fixed and
$sqrt(rho)log(frac(2m,d h)) ->0$. Otherwise with
$rho ->0$ and $a>sqrt(rho)$,
$
   (p-s)log(a/rho)>= c_3 d h/8
$
eventually, by the formula for $rho$. Take
$c_0<c_3/8$ so this pays for $B$.
These alternatives on subsequences show
that the whole cluster contributes $o(1)$,
since $B_1/(log n) -> infinity$. This contradicts
(16), proving the many-scale variant.

#pagebreak()
= What the tests leave open

The local estimate (5) uses a bound on the
other strengths relative to the tested one.
The support test obtains this at each fixed
neighborhood by choosing a sufficiently
small pressure order proportional to $n$.
It does not yield one order giving (9) at
all scales for an arbitrary weighted winner.

The tests (20) and (22) use a range of orders
instead. The many-scale argument allows
arbitrary strength ratios. For instance take
one ball of radius $b/(log(n+2))^2$ about a
point at radius $b$ for each dyadic $b$ in
the polynomial range. In each tested annulus
the distinct groups have a fixed relative
separation for large $n$. All groups can
grow, even if none has a positive share of
the labels. The estimate permits the indicated
number of arbitrary outliers.

Positive data on a three-dimensional region
can have limiting counting support with
interior and no isolated points. Even a
sphere separates space. In those cases (11)
and accumulation at a winning point can
both hold. The tests also allow a tangent
line shared by both the counting support
and the locations of the larger masses.
No unrestricted positive moment bound or
global equilibrium count is deduced here.

The #pm addresses a different question,
constructing dispersed weights from small
fixed-order moments relative to radial
moments. The present estimates concern
the existence of one detectable harmonic
moment at a growing order.
