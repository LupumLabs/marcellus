#set document(title: "Positive harmonic moments on limiting surfaces")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.75pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let mp = link("maxwell-moment-pressure.typ")[moment pressure estimates]
#let pr = link("maxwell-pressure-rank.typ")[pressure rank theorem]
#let ii = math.upright("i")
#let supp = math.op("supp")
#let area = math.cal("H")

= Positive moments on limiting surfaces

Take at most $n$ points $a_i$ of the closed
real unit ball of dimension three, with
positive masses $w_i$ summing to one. Write
$
 mu_n=sum_i w_i delta_(a_i), quad
 nu_n=frac(1,n) sum_i delta_(a_i).
$
Suppose the second radial moment
$sum_i w_i norm(a_i)^2$ is bounded below by
a fixed positive constant. If every weak
limit of $nu_n$ is supported on a finite
union of closed Lipschitz surfaces, then
there are integers $1<=k=o(n)$ such that
$
  M_k=sup_(z dot z=0,norm(z)=1)
         abs(sum_i w_i (z dot a_i)^k)
                       >=exp(-o(n)).                       quad (1)
$
Use complex bilinear products and Hermitian
norms. Repeated points are allowed.

In particular $n-o(n)$ points can approach
a fixed sphere, with no assumption on the
angular distribution or rate of approach.
The remaining points can be anywhere and
can carry almost all the mass. The surfaces
can separate space, a case left open by the
exterior test of the #mp.

We prove a more general condition and a
local obstruction on the number of labels
at an exterior contact. The proof is on paper.

#pagebreak()
= Hypotheses and use

Here and below a weak limit allows passage
to any subsequence. The precise sufficient
hypothesis on $F=supp nu union {0}$ for each
limit $nu$ is as follows.

+ Outside a closed set $Z$ of zero $area^2$
  measure, $F$ is locally contained in a
  finite union of surfaces. Each surface
  in the cover is relatively closed in the
  chosen neighborhood.
+ Each surface is locally a graph of a
  continuous function on an open plane
  domain in suitable orthonormal coordinates.
  On every nonempty open subdomain it is
  differentiable on a set of positive planar
  measure.

This includes the first page by Rademacher's
theorem, adding zero to $Z$. The exceptional
set can contain edges of pieces of surfaces.
For example finite unions of compact smooth
surface patches with smooth boundary work.

For positive exterior labels in the #sl
use its inverse sites $a_i$ and normalize
$c_i=q_i/d_i$ to sum to one. A fixed share
of that mass on $R<=d_i<=C R$ gives the
required radial moment. If the original
sum of the $c_i$ is at least $exp(-o(n log n))$,
(1) supplies the moment hypothesis there
at precision $E=epsilon n log(n+2)$ for any
fixed $epsilon>0$. The chart, scalar level
and branch requirements on the complex
motion are separate.

In particular no bound on the local counts
at scale $1/sqrt(n)$ is needed here.

#pagebreak()
= The small moment alternative

Suppose (1) fails. Along a subsequence for
some fixed $eta>0$ we then have
$
            M_k<=e^(-eta n) quad (1<=k<=eta n).            quad (2)
$
Indeed if every fixed threshold eventually
allows a strict reverse inequality for some
order, choose thresholds tending to zero slowly.
Take weak limits $mu,nu$ of $mu_n,nu_n$ and
adjoin a label of weight $-1$ at zero. Use
$w_i$ also for this signed weight. Take a
Hausdorff limit of the compact sets
$
           {(a_i,abs(w_i)^(1/n))}
          subset.eq overline(B)(0,1) times [0,1].
$
Put $K$ equal to the set of positions paired
with one in this limit, and let $Omega$ be
the unbounded component of $RR^3 without K$.
Thus $0 in K$, $supp mu subset.eq K$, and
each $b in K$ has labels approaching it with
absolute weight $exp(-o(n))$. On closed sets
disjoint from $K$ all weights are exponentially
small with some fixed rate.

We will see that
$
                   partial Omega subset.eq F.              quad (3)
$
The #mp proves (3) using weighted maxima.
We include another proof to explain how
to continue the exponential rate on balls
which can contain a small number of poles.
The resulting estimate needs neither rank
regularity of a limiting pressure nor a
lower bound on the individual weights.

#pagebreak()
= The local obstruction

Let $b in partial Omega$, $b!=0$. Take a real
unit vector $u$ and $0<tau<1$ such that for
all sufficiently small $s>0$
$
   x_s=b+s u, quad
   B(x_s,tau s) subset.eq Omega without F.                 quad (4)
$
Choose $0<sigma<tau$ and $0<a<1$ with
$d=1-a+a sigma<tau$. For any $p>0$ with
$
                a^p < frac(log(tau/d),log(tau/sigma)),     quad (5)
$
there is $c>0$ such that
$
               nu(B(b,s))>=c s^p                          quad (6)
$
for every sufficiently small $s>0$.
The constant may depend on the contact, its
fixed parameters and the limiting sequence.
This is a consequence of (2), with no surface
hypothesis.

For $tau$ sufficiently close to one we can
get any fixed $p>1$. Indeed fix $a=1/2$.
At $tau=1$ the ratio in (5) tends to $a$ as
$sigma$ increases to one. First fix $sigma$
and then take $tau<1$ sufficiently large.
We will use $1<p<2$, contradicting a quadratic
upper bound at typical points of a graph.

The issue with a count hypothesis is that
(4) does not exclude finite-array poles in
these balls. Deleting them on the basis of
their limiting depths alone might leave an
arbitrarily small rate. We need to retain the
specific ratio in (5).

#pagebreak()
= Cauchy transforms on a real ball

Work first with a center at zero, real
positions $y_i$ with $D_i=norm(y_i)>=r>0$
and signed real weights of total absolute
mass at most two. Write
$
 U(X)=sum_i frac(w_i,norm(X-y_i)), quad
 b_i=frac(y_i,D_i^2).
$
For $L=e+ii v$, $e,v$ orthonormal real
vectors, put
$
       z_i=L dot b_i, quad
       G_(L)(z)=sum_i frac(w_i,D_i) frac(1,z-z_i).           quad (7)
$
Two elementary comparisons will be used.

+ If $abs(U)<=B$ on the open ball of radius
  $r$, then for every $0<r'<r$
  $
        abs(G_(L)(z))<= C_(r,r') B quad (abs(z)>=1/r')       quad (8)
  $
  uniformly in $L$.
+ Conversely, if for each $L$ we have a circle
  about zero of radius $R_L$ strictly enclosing
  all poles and on it $abs(G_L)<=B$, then for
  $R_L<=1/r_1$ and $0<r_2<r_1<=r$,
  $
         abs(U(X))<= C_(r_1,r_2) B
                           quad (norm(X)<=r_2).             quad (9)
  $

Here by enclosing poles we mean that all
the projected locations, including any that
cancel, are strictly inside. These statements
use a margin in the radii but can make it
arbitrarily small before taking $n$ large.

#pagebreak()
= Comparing coefficients

Use the Legendre generating function with
$P_(k)(1)=1$ and write
$
   Z_(k)(e,b)=norm(b)^k P_(k)(frac(e dot b,norm(b))).
$
The degree $k$ coefficient in $U(t e)$ is
$
                  sum_i frac(w_i,D_i) Z_(k)(e,b_i).
$
The zonal harmonic $Z_k$ is the average of
$((e+ii v) dot b)^k$ over the perpendicular
unit circle. This follows also from axial
symmetry, harmonicity and the value one at
$b=e$. The addition formula for spherical
harmonics on the unit sphere with uniform
probability gives
$
 (L dot b)^k=(2k+1) integral (L dot e')^k Z_(k)(e',b) dif e'.
$
Consequently a bound $B$ at radius $t<r$
gives
$
 abs(sum_i frac(w_i,D_i) z_i^k)
                     <=(2k+1)^2 t^(-k) B.
$
Indeed projection to degree $k$ on the sphere
costs at most $2k+1$ by the addition formula
and $abs(P_k)<=1$ on the real interval.
Take $r'<t<r$ and sum at $abs(z)>=1/r'$
to prove (8).

Conversely integration of $z^k G_(L)(z)$ on
the given circle bounds the last sum by
$B R_L^(k+1)$. Average over $v$ and sum the
series on $norm(X)<=r_2$ to obtain (9).


#pagebreak()
= Passing through extra poles

*Ball lemma.* Fix $0<r<d<R$ and
$
                  0<theta<frac(log(R/d),log(R/r)).
$
In the setup of (7), suppose that $m$ labels
have $D_i<R$, all of positive weight, and
$abs(U)<=e^(-L_0)$ in the open ball of radius
$r$, with $L_0>=0$.
For some $d<d_*<R$ and $C>1$ depending
only on the fixed parameters, delete the
labels with $D_i<=d_*$. Then both their total
weight and the supremum of the remaining
absolute potential on the closed ball of
radius $d$ are bounded by
$
                        C^(m+1) exp(-theta L_0).           quad (10)
$
There is no spacing condition on the poles.

Choose radii in the order
$
   0<r'<r<d<d_2<d_1<d_*<d_0<R'<R
$
such that
$
          theta<frac(log(R'/d_0),log(R'/r')) .
$
This is possible by the strict inequality in
the hypothesis. For each projection in (7)
multiply $G_L$ by
$
                Q(z)=product_(D_i<R)(z-z_i).
$
The product $Q G_L$ is holomorphic on the
closed annulus $1/R'<=abs(z)<=1/r'$.
On the inner circle its modulus is bounded
by $C^(m+1)$, increasing fixed constants as
needed. Indeed poles in the product cancel
and the other projected locations have
modulus at most $1/R$. Use the absolute
mass bound and $1/D_i<=1/r$.

#pagebreak()
= Extracting the individual masses

The outer circle bound by (8) is
$C^(m+1) exp(-L_0)$. Three circles gives
$
 abs(Q G_L)<=C^(m+1) exp(-theta L_0)
           quad (1/d_0<=abs(z)<=1/r').                    quad (11)
$

For each label $j$ with $D_j<=d_*$ choose
$L$ with $abs(z_j)=1/D_j$. Its location is
then in the subannulus of (11) with fixed
clearance from both boundaries.
On a circle about $z_j$ in that subannulus
we can ensure
$
                        abs(Q)>=exp(-C m).
$
Indeed use radii in a fixed small closed
positive interval. For each $i$ in the
product, the log of the distance is bounded
below on the circle of radius $s$ by
$log abs(s-abs(z_i-z_j))$. Its average over
radii is bounded below by a fixed constant
by integrability of the logarithm. Sum and
select one radius. Take the whole closed
disk inside the subannulus.

By the residue theorem the integral of
$G_L$ divided by $2pi ii$ on this circle
is at least $w_j/D_j$. All terms enclosed
have positive residues, including any at
coincident positions, because labels outside
the large ball project strictly farther in
towards zero. The upper bound in (11)
therefore gives (10) for $w_j$ and then for
the total weight, absorbing $m$ in the
constant power.

#pagebreak()
= Recovering the enlarged real ball

At each $L$, choose a circle about zero
of radius in $[1/d_1,1/d_2]$ with the same
product lower bound, by the same averaging.
Every factor of $Q$ then has modulus at least
$exp(-C m)$ after changing $C$, since each
other factor has a common upper bound.
By (11) and the mass estimate we have the
bound in (10) there also for the transform
of the remaining labels. Indeed subtract the
deleted terms using the individual factor
bounds. All remaining projected locations
are strictly inside that circle.

Now (9) applies with $r_1=d_2$, $r_2=d$ and
the new nearest radius at least $d_*$.
This proves the ball lemma. In the case
$m=0$ use the empty product and omit the
deletion.

== Scale convention

At center $x$ and scale $s>0$ use
$
       y_i=frac(a_i-x,s), quad
       U(X)=s sum_i frac(w_i,norm(x+s X-a_i)).
$
The constants in (10) are unchanged.
An input bound with rate $gamma$ means an
upper bound $exp(-gamma n)$ on the scaled
potential in absolute value. For fixed $s$
a constant factor can always be absorbed by
an arbitrarily small decrease in rate.

In particular when $m=o(n)$ the output rate
can be any fixed number strictly smaller
than $theta gamma$. When $m$ has a positive
fraction of $n$ we will instead use (10)
as a lower bound on this fraction.

#pagebreak()
= Starting from infinity

Return to (2). On every compact subset of
$Omega$ the following holds. We can retain
the labels in a sufficiently small fixed
neighborhood of $K$, dropping only a total
absolute mass exponentially small in $n$,
so that the retained potential is exponentially
small there. The closed neighborhood of $K$
can be taken disjoint from the compact set.

Indeed start at real positions of norm at least
two. The term of degree zero of the exterior
expansion cancels. For degrees one through
$floor(eta n)$ the zonal coefficients have
modulus at most $2^(k/2)e^(-eta n)$ by (2)
and the perpendicular circle average. The
remaining tail uses absolute mass two.
The expansion therefore gives the assertion
there, also after the indicated deletions.

For any compact subset of $Omega$ cover it
by finitely many balls joined by finite ball
chains in $Omega$ to an initial ball outside
radius two. Use closures and, for each step,
larger concentric balls still disjoint from
$K$. For example follow a compact path with
a common small radius $s$, enlarging to $2s$
inside $3s$ and taking steps less than $s$.
Use a neighborhood of $K$ whose closure
misses all enlarged balls used. The case
$m=0$ of the ball lemma propagates a fixed
positive rate through any such finite chain.
A common neighborhood works for the whole
finite cover.

The constants at this stage can depend on
the compact set. They will only initialize
the iteration at one fixed distance.

#pagebreak()
= The boundary from unweighted counts

To prove (3), suppose $b in partial Omega$
is outside $F$. A fixed ball about $b$ missing
$F$ contains $o(n)$ labels, if we take the
closed ball disjoint from $F$. It contains
no negative label. Take a center of $Omega$
sufficiently near $b$ and a small closed inner
ball there to start the preceding estimate.
Use the ball lemma from this center with a
large ball still inside the ball missing $F$,
and an intermediate ball containing $b$ in
its interior.

Since $m=o(n)$, all retained masses in
the intermediate ball are exponentially small.
But $b in K$ and $b!=0$. There are positive
labels approaching $b$ with weights
$exp(-o(n))$ and they survive the initial
deletion. This contradiction proves (3).

We record the accompanying limiting identity.
The potential of $mu-delta_0$ is zero in
$Omega$, by the estimate from infinity at
each fixed point. Indeed the retained measures
have the same weak limit and the Newton
kernel there is continuous and bounded on
the common closed set of retained positions.

This potential is locally integrable, since
$1/norm(X)$ is locally integrable. If the
complement of $Omega$ has measure zero,
applying the distributional Laplacian to the
vanishing potential gives $mu=delta_0$.
This is impossible by the lower bound on
the second radial moment. In particular
when $F$ is null, $RR^3 without overline(Omega)$
must be nonempty by (3).


#pagebreak()
= Moving centers and the exact rate

Assume (4) and (5). We may slightly reduce
$tau$, maintaining the strict inequalities,
so the corresponding closed balls miss
$F$. Fix
$
       a^p<theta<frac(log(tau/d),log(tau/sigma)).
$
Choose $s_0>0$ small so all these statements
hold through $s_0$ and $6s_0<norm(b)$.
Start at $x_(s_0)$ with scaled exponential
rate $gamma>0$ on the closed ball of radius
$sigma s_0$, retaining labels as on page ten.
For each fixed integer $k>=0$ let
$
                  s_k=a^k s_0, quad gamma_k=a^(k p) gamma .
$
We claim that at $x_(s_k)$ there is a retained
list with no poles in the open ball of radius
$sigma s_k$ and scaled bound
$exp(-gamma_k n)$ there for large enough $n$
depending on $k$. All deletions together
have exponentially small total mass with
a rate allowed to depend on $k$.

Indeed at this step use (10) with
$r=sigma$, $R=tau$ and the chosen $d,theta$.
There are $o(n)$ poles in the large ball for
this fixed $k$ by the closed ball choice and
weak convergence. The new inner ball at
$x_(s_(k+1))$ lies inside the enlarged ball,
since
$
 (1-a)s_k+sigma s_(k+1)=d s_k .
$
The scale factor on the potential is now
multiplied by $a$. The strict inequality
$theta gamma_k>gamma_(k+1)$ pays for all
losses as $n$ tends to infinity. This proves
the induction, retaining the same negative
label throughout.

#pagebreak()
= How many labels must be near the contact?

At this fixed step use the ball lemma once
more with different parameters
$
       r=sigma, quad d=2, quad R=4, quad
       theta_1=frac(log 2,2 log(4/sigma)).
$
There is no negative pole in the large ball.
The labels approaching $b$ with mass
$exp(-o(n))$ still survive and their scaled
distances from $x_(s_k)$ tend to one. Thus
the deletion asserted by (10) includes such
a label. If there are $m_(k,n)$ retained
poles in that large ball, then
$
    exp(-o(n))<= C^(m_(k,n)+1) exp(-theta_1 gamma_k n)
$
with $C>1$ independent of $k$. Therefore
$
 nu(overline(B)(b,5s_k))>=
         limsup_n frac(m_(k,n),n)>=frac(theta_1 gamma_k,log C).
$
We used the closed-set inequality for weak
limits on the original list. Since
$gamma_k=gamma(s_k/s_0)^p$, comparison to
geometric scales proves (6), using a strictly
smaller closed ball in each open ball.

Only after taking the limit in $n$ at *each
fixed step* do we use the estimate for
arbitrarily small $s$. No quantitative
convergence of the arrays to their limiting
sets is required.

== Finding such a contact

We now show that the surface hypothesis
forces a point contradicting (6). This needs
some care when different surfaces meet, or
when only part of a surface carries counts.

#pagebreak()
= A patch with two sides

By the surface hypothesis $F$ has volume
zero. Indeed use countably many local covers,
the graph property and the assumption on
$Z$. Put
$
      V=RR^3 without overline(Omega), quad B=partial V .
$
Then $V$ is nonempty by page eleven, and
$B subset.eq partial Omega subset.eq F$.
Every neighborhood of each point of $B$
meets both $V$ and $Omega$ in open sets,
since every such point is in $overline(Omega)$.
In particular $B$ is nonempty and has
positive $area^2$ measure locally there.
In a ball take a small ball in each open set
and consider segments joining corresponding
points of two parallel disks of the same
positive radius inside the small balls.
They can be chosen as translates along
their common normal. Each segment meets
$B$, so projection of $B$ covers a disk.

Thus we can work in a neighborhood meeting
$B$ and disjoint from $Z union {0}$, with a
finite cover of $F$ by relatively closed
surfaces. Intersect each of those surfaces
with $B$ in the neighborhood. The relative
boundaries of these closed subsets in $B$
are nowhere dense there. Choose a point of
$B$ off their finite union. On a smaller
neighborhood every present surface contains
the local part of $B$, and no other surfaces
of the cover occur.

Take any one of these surfaces. A small
graph neighborhood splits into two connected
open halves off the graph, each missing $B$.
For instance use vertical distance from a
continuous graph over a disk.

#pagebreak()
= One graph suffices

Each half must be in $V$ or in the exterior
of its closure, since it is connected and
misses $partial V$. Both possibilities must
occur. The graph has empty interior and the
neighborhood meets the two open sets $V$
and $Omega$. Thus the whole graph in this
neighborhood lies in $partial V=B$.
Repeating with the finitely many present
surfaces and shrinking again gives locally
$
                 F=B="one continuous graph".
$
The half outside $overline(V)$ is then in
$Omega$, since it meets $Omega$ and misses
$partial Omega$ by (3).

On this graph choose a differentiability
point $b$ with
$
                     nu(B(b,s))=O(s^2).
$
Here $B(b,s)$ denotes a ball. Indeed, project
the finite measure $nu$ to the plane of the
graph. By Lebesgue differentiation the
measure of a disk of radius $s$ is $O(s^2)$
at almost every planar center. The projected
ball lies in that disk. The differentiability
hypothesis allows the simultaneous choice.

Choose $u$ the unit normal at $b$ towards
$Omega$. For each fixed $tau<1$ sufficiently
near one, (4) holds for all sufficiently
small $s$. In the graph coordinates each
point of the ball is above the tangent plane
in the chosen orientation by at least
$(1-tau)s$ in normal distance. The deviation
of the graph at the relevant planar coordinates
is uniformly $o(s)$ by differentiability.

Now take $1<p<2$ in (5) as on page four.
The upper bound at $b$ contradicts (6).
This proves (1).

#pagebreak()
= Scope of the result

The first page permits fixed surfaces in any
position relative to zero. A round sphere
can be replaced by the boundary of any compact
convex body with nonempty interior. Such a
boundary is locally a Lipschitz graph. For
instance take the vertical direction from
an interior ball center to the boundary
point. On nearby parallel lines the upper
end of the body is a concave function on an
open disk, hence locally Lipschitz, and the
lower ends stay away. Compactness supplies
a finite patch cover.

The centers and scales in the Coulomb
application can vary arbitrarily with $n$.
For instance if all but $o(n)$ of the
ratios $d_i/R$ have distance tending
uniformly to zero from a fixed finite
subset of $[1,infinity)$, every limiting
count support is in the corresponding
union of spheres. One can allow the finite
sets to vary in a fixed compact interval
with uniformly bounded cardinality by
subsequence extraction. The radial moment
condition is still needed if exceptional
labels carry most of the mass.

The surface criterion is independent of how
fast the weights decrease. The lower second
moment, however, cannot be dropped from the
proof. If the normalized mass tends to the
point mass at zero, the step producing the
open set $V$ need not apply. The tests of
the #mp on relative scales and the #pr give
other sufficient conditions, each with its
own hypotheses.

The argument does not cover every possible
limiting counting support. In particular
if $F$ fills the ball there is no clear
exterior cone in the sense of (4) at an
interior point. The present result supplies
a local harmonic moment needed to control a
scalar level. It does not by itself count all
real equilibria or remove the unrestricted
exponent gap.
