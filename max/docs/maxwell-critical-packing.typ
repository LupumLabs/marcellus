#set document(title: "A scale estimate for all critical points of harmonic functions")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.5pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.98em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let area = math.cal("H")
#let residue = link("maxwell-residue-packing.typ")[Near-linear packing by projected Coulomb moments]
#let positive = link("maxwell-positive-packing.typ")[Linear packing for comparable positive charges]
#let bezout = "https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page=13"

= A scale estimate for all harmonic critical points

Let $u$ be nonconstant and real harmonic on $B_2=B(0,2)$ in
three dimensions with bounded gradient $G=nabla u$. Write
$
   K=1+log frac(sup_(B_2) norm(G),sup_(B_1) norm(G)),
       quad Z={x in B_(1/4) : G(x)=0}.
$
*Theorem (paper proof).* For $0<r<1/8$, any disjoint collection
of open balls of radius $r$ centered in $Z$ has cardinality at most
$
               frac(C K^2,r) log^2(2/r). quad (1)
$
Consequently the $r$-neighborhood of $Z$ has volume at most
$C' K^2 r^2 log^2(2/r)$, by taking a maximal collection and tripling
the radii. In particular this sees isolated critical points as well
as curves. The constant is absolute.

The proof covers $Z$ to accuracy $r$ by three real algebraic curves.
Each is given by two equations of degrees $O(K log(2/r))$.
To construct them, approximate $G$ by a polynomial map $P$ to
high precision. A regular small level of $norm(P)^2$ passes near
every critical point. This level cannot contain a graph of bounded
slope over a disk of radius comparable to $r$. Otherwise quantitative
uniqueness from the gradient on the graph would make $G$ too small
in a ball. Hence near each relevant point of the level, the normal
has to reach a prescribed angle with one of the coordinate axes.
That angle condition is the second polynomial equation.

The application to Coulomb fields uses no sign restriction locally.
For site charges with bounded positive ratios, the final pages give
linear packing for every power strictly greater than one of the
ratio of a selected radius to the clearance from the sites.

#pagebreak()
= Relation to other estimates

For a harmonic function in dimension $n>=3$, the preprint of
#link("https://arxiv.org/pdf/2612.11442#page=3")[Foster, Greilhuber,
Jiang and Wang, Theorem 1.2] bounds the $(n-2)$-dimensional
Hausdorff measure of the critical set in $B_1$, weighted by the
square of the gradient order, by $C_n (K-1)^2$ with the same
doubling convention. See also the earlier preprint of
#link("https://arxiv.org/pdf/2611.29500#page=1")[Shen and Zhuge,
Theorem 1.1] with the first power of the order and a squared
logarithmic loss in frequency.

A Hausdorff measure bound in positive dimension allows arbitrarily
large finite sets. Here (1) concerns the entire neighborhood at a
given scale in dimension three and has a logarithmic loss at small
scales. We draw no Hausdorff measure estimate by sending $r$ to
zero in (1). For comparison, the elementary energy estimate (5)
of #residue costs $C K^3 r^(-1) log^3(2/r)$ for the same packing problem.

The preprint of #link("https://arxiv.org/pdf/2508.21214#page=2")[Foster
and Gallegos, Theorem 1] propagates smallness of a harmonic
gradient from sets of positive $(n-2+delta)$-dimensional Hausdorff
content. We need only a graph of fixed relative radius and bounded
slope. Pages three and four give the argument using Green's formula.

== The power of the doubling parameter

For a positive integer $m$ take
$
           u(x,y,z)=exp(m x)(cos(m y)+cos(m z)).
$
It is harmonic, with $K$ comparable to $m$. This follows by the
upper bound $C m exp(m x)$ on the gradient norm and evaluation
on the first axis. Every pair $m y,m z$ of integer multiples of
$pi$ with opposite parity of the integers gives an entire critical
line in the $x$ direction. For large $m$ there are at least $c m^2$
such lines meeting $B_(1/8)$, mutually separated by at least $pi/m$.
They give at least $c' m^2/r$ disjoint balls of radius $r$ centered
in $B_(1/4)$ for $0<r<c''/m$. This leaves the logarithms open.

#pagebreak()
= A lower bound on every small ball

Normalize $sup_(B_2) norm(G)=1$. If $norm(x)<=3/8$ and $0<t<1/2$,
then
$
       sup_(B(x,t)) norm(G) >= exp(-C K log(2/t)). quad (2)
$
Indeed write $a(s)$ for the root mean square of $G$ on $B(x,s)$.
Orthogonality of homogeneous harmonic terms in the expansion at $x$
gives $a(s)^2=sum_(j>=0) c_j s^(2j)$ with $c_j>=0$ for $s<2-norm(x)$.
Hence $log a(s)$ is convex in $log s$ by Hölder's inequality.

Ball means of radius $1/16$ at points of $B_1$ are contained in
$B(x,23/16)$. By Cauchy–Schwarz this gives
$a(23/16)>=c exp(-K)$, while $a(25/16)<=1$. Convexity gives (2).
The same interpolation of two radii with a third between them
will be used for a scalar harmonic function.

== Smallness on a graph

Suppose $U$ is real harmonic on $B_8$, $norm(nabla U)<=1$ there.
Let $h$ be smooth on the closed unit disk in $RR^2$, with
$h(0)=0$ and $norm(nabla h)<=4$. If $0<epsilon<1$ and
$
         norm(nabla U(x',h(x'))) <= epsilon
               quad #text("for") quad norm(x')<=1,
$
then with $a=(0,0,1/8)$ we have, for absolute $C<oo$ and $c>0$,
$
         sup_(B(a,1/256)) norm(nabla U)<=C epsilon^c . quad (3)
$
In particular no bound on the second derivatives of $h$ is needed.
After subtracting $U(0)$ we have $abs(U)<=8$ in the ball and
$abs(U)<=5 epsilon$ on the graph, by integrating along lifts of
radial segments. We prove (3) next.

#pagebreak()
= Propagation by Green's formula

Consider the domain
$
      Omega={ (x',z): norm(x')<1, quad h(x')<z<6}.
$
Its closure lies inside $B_8$. Let $L(x,y)=1/(4 pi norm(x-y))$.
Using outward normal derivatives in $y$, set
$
    H(x)=integral_(Sigma) (L(x,y) partial_n U(y)-
                   U(y) partial_n L(x,y)) dif area^2(y),
$
where $Sigma$ consists of the top and vertical sides. Then $H$ is
harmonic and bounded by an absolute constant on $B_(3/4)$, since
$Sigma$ has bounded area and stays at distance at least $1/4$.

By #link("https://www.math.mcgill.ca/gantumur/math580f18/harmonicnotes.pdf#page=11")[Green's representation formula],
adding the same integral over the bottom graph gives $U(x)$ in the
interior and zero outside the closure. This follows by integrating
Green's second identity on the piecewise smooth domain, excising a
small ball about $x$ in the interior case. Both balls
$B(plus.minus a,1/128)$ stay at a fixed positive distance from the
graph, by its slope bound. The graph contribution is at most
$C epsilon$ there, using its bounded area and both of the small
boundary data. Hence
$
       abs(H)<= C epsilon quad #text("on") B(-a,1/128), \
       abs(H-U)<=C epsilon quad #text("on") B(a,1/128).
$

Apply logarithmic convexity of the root mean square for $H$ at
$-a$ with radii $1/128,3/8,1/2$. This bounds the middle root mean
square by $C epsilon^c$ for an absolute $c in (0,1)$. Ball means
give the same bound up to constants for $abs(H)$ on $B(a,1/128)$.
There $abs(U)<=C' epsilon^c$, so the harmonic interior derivative
estimate proves (3).


#pagebreak()
= An algebraic surface near every root

Put $rho=r/16$ and
$
       epsilon=exp(-D K log(2/r))
$
for a large absolute $D$. By (2), every ball of radius $rho/256$
centered in $B_(3/8)$ has supremum of $norm(G)$ strictly greater
than both $8 epsilon$ and $C (4 epsilon)^c$ with the constants
in (3). Indeed $log(512/rho)<=C' log(2/r)$ and $K>=1$.
Fix $D$ accordingly.

There exists a real polynomial map $P$ of degree at most
$k=ceil(C_0 K log(2/r))$ with $norm(G-P)<=epsilon$ on $B_(1/2)$.
Truncate the harmonic expansions at zero. On the unit sphere the
term of degree $j$ has supremum norm at most $2j+1$, using the
#link("https://dlmf.nist.gov/14.30.E9")[addition formula] and
orthogonal projection, as in #residue. Sum $(2j+1) 2^(-j)$ for
$j>k$ and choose $C_0$ sufficiently large in terms of $D$.

Choose a regular value $b$ of $norm(P)^2$ between $4 epsilon^2$
and $9 epsilon^2$ by Sard's theorem and put
$
       Q=norm(P)^2-b, quad S={y in RR^3: Q(y)=0}.
$
For each $x in Z$ we have $Q(x)<0$ and a point in $B(x,rho)$
where $Q>0$, by the lower bound just obtained. There is therefore
$z in S$ with $norm(z-x)<rho$, so $norm(z)<5/16$.

Every point of $S$ within $B_(1/2)$ satisfies $norm(G)<4 epsilon$.
This rules out a graph in $S$ through $z$ with slope at most four
over a coordinate disk of radius $rho$ centered at its projection.
Indeed in scaled coordinates the potential
$U(y)=u(z+rho y)/rho$ on $B_8$ satisfies the hypotheses of (3)
with $4 epsilon$, after rotating the axes. The resulting small ball
has center in $B_(3/8)$ and radius $rho/256$, a contradiction.

#pagebreak()
= Three algebraic curves

On $S$ use the unit normal $nu=frac(nabla Q,norm(nabla Q))$. For
$j=1,2,3$ choose $1/4<tau_j<1/3$ so that $tau_j^2$ is a regular
value of $nu_j^2$ on $S$, again by Sard. Define
$
        T_j=(partial_j Q)^2-tau_j^2 norm(nabla Q)^2,
       quad Gamma_j={Q=T_j=0}.
$
Each nonempty $Gamma_j$ is a smooth closed subset of $RR^3$ of
dimension one, since the two real gradients there are independent.
The degrees of the equations are at most $2k,4k$.

At $z$ from the previous page choose $j$ with
$abs(nu_j)>=1/sqrt(3)$. If there is no point of $Gamma_j$ within
$r/2$ of $z$, we can produce the prohibited graph. Start from
$z$ and lift every line segment of the projected disk radially
using the hypersurface equation. While $abs(nu_j)>tau_j$ the
slope is at most $sqrt(1-tau_j^2)/tau_j<4$ and the length
of the lift is at most $rho/tau_j<r/4$. It cannot reach the
threshold or leave the prescribed neighborhood.

Explicitly, using $j$ as vertical coordinate and $z$ as origin,
write $Q$ in these coordinates. For a horizontal increment $w$
of length at most $rho$, solve
$
       h'(t)=-frac(nabla' Q(t w,h(t)) dot w,partial_j Q(t w,h(t))),
                   quad h(0)=0 .
$
The lifts stay in a compact part of the smooth chart domain
$partial_j Q!=0$ by the preceding bounds and regularity.
Thus the solutions exist through time one and depend smoothly
on $w$. Their endpoints give a graph over the closed disk with
slope at most four by implicit differentiation. This contradiction
proves that each $x in Z$ lies at distance below $frac(9r,16)$ from one
of the three curves.

#pagebreak()
= Bounding length and counting components

Write $Gamma=Gamma_j$ and $T=T_j$ for a nonempty curve.
The following bounds suffice.
$
  area^1(Gamma ∩ B_1)<= C k^2, quad
  #text("number of compact components of ") Gamma <= C k^3 .
$
For length, intersect with coordinate planes of constant height.
Almost every height is regular for the restriction of that coordinate
to the curve. Each intersection point is then a simple solution of
the two equations in the plane, and there are at most $8k^2$ by the
#link(bezout)[affine Bézout inequality]. This use of Bézout only counts
isolated complex points. A nonsingular real solution is also
nonsingular over the complex numbers, so additional components
elsewhere cause no difficulty. Integrate over heights from $-1$ to
one for each coordinate. The #link("https://lwmath.github.io/files/Simon_GMT.pdf#page=71")[area formula]
gives the length bound since the absolute coordinate components of
a unit tangent sum to at least one.

For compact components take a generic linear height $y mapsto v dot y$
with unit direction $v$. Its critical points on the curve are simple
zeros there of $v dot (nabla Q times nabla T)$. Indeed the function
$(y,v) mapsto v dot (nabla Q(y) times nabla T(y))$ on the curve times
the unit sphere has surjective derivative in $v$ at all its zeros.
Apply Sard to projection of its smooth zero set onto the sphere.
At a regular value the derivative along the curve cannot vanish,
by the tangent equation. The critical points are therefore simple
solutions of three polynomial equations in space of degrees at
most $2k,4k,6k$. Bézout gives at most $48 k^3$. Every compact
component has a maximum of this height.

For each ball of radius $r$ in (1) choose the nearby curve point
just obtained. Its component either stays inside the ball and is
compact by closedness, or gives length at least $frac(7r,16)$ in the
ball by connectedness. All balls lie in $B_1$, so disjointness gives
at most $C(k^3+k^2/r)$ balls. This proves (1) for $k r<=1$.
For $k r>1$ use the volume bound $C/r^3<=C k^2/r$.


#pagebreak()
= Local Coulomb packing with all signs

At $N>=2$ distinct sites $p_i$ in three dimensions take nonzero
real charges $q_i$. Put $V(x)=sum_i frac(q_i,d_(i)(x))$ with
$d_(i)(x)=norm(x-p_i)$, $d=min_i d_i$, and $F=-nabla V$.
At a finite selection of zeros of $F$ off the sites take disjoint
open balls of radii $0<r_x<=d(x)/2$.

The formal theorem #link("../proofs/Max/Hypotheses/PolyMax/Angular.lean")[#raw("Angular.field_doubling")]
gives for any center $z$ and $0<s<=d(z)/4$
$
       sup_(B(z,2s)) norm(F) <= 2^(132 N) sup_(B(z,s)) norm(F).
$
The smaller supremum is positive by analyticity and the singularity
at any site. Consequently the parameter $K$ for these two balls
is at most $C N$. Write
$
              P(t)=t^(-1) log^2(2/t), quad 0<t<=1.
$
Within $B(z,s/4)$ there are at most $C N^2 P(t)$ selected centers
with $r_x>=t s$. Indeed shrink the balls at these centers to common
radius $t s/16$ and rescale (1).

== From one patch to a clearance band

Fix a dyadic $a$ and group centers with $a<=d(x)<2a$. The number
in this band with $r_x/d(x)>=t$ is at most
$
                         C N^3 P(t). quad (4)
$
Every center in the band lies within $2a$ of some site. In each
such ball cover the relevant centers by boundedly many balls of
radius $a/32$ centered at those points, by maximal separation and
volume comparison. Apply the preceding result to each patch with
$s=a/4$. This needs no assumptions on charge ratios or site
separation. The same argument costs $C N^2 P(t)$ for centers of
one band confined to *one* spatial region of diameter $O(a)$.

#pagebreak()
= A global signed version

Use the effective length of #residue,
$
   B=sum_i abs(q_i)/d_i, quad A=sum_i q_i/d_i^3, quad
   L=sqrt(B/abs(A)), quad sigma=d/L .
$
Take $L=oo$ when $A=0$, so $0<=sigma<=1$. For the whole
selection and $0<t<=1$ we have
$
    abs({x : r_x/L(x)>=t}) <= C N^3 P(t). quad (5)
$
Indeed for $0<eta<=1$ and $sigma>=eta$, group by dyadic
clearance band as on the preceding page. The geometric grouping
estimate (11) of #residue covers these roots by at most
$C N log(2/eta)$ regions, each in one band $[a,2a)$ and of
diameter at most $8a$. Thus
$
   abs({x : r_x/d(x)>=t, sigma(x)>=eta})
           <= C N^3 log(2/eta) P(t).
$
Apply this separately to $2^(-j-1)<sigma<=2^(-j)$, $j>=0$,
with $eta=2^(-j-1)$ and threshold $2^j t$ on $r_x/d$. Terms with
$2^j t>1$ are empty. The factors $(j+2) 2^(-j)$ sum to a constant,
giving (5).

One cannot simply sum (4) for every clearance band, even with four
fixed charges. Take the two unit positive charges at $plus.minus e_1$
and two negative unit charges at $plus.minus e_2$. The third axis
consists of zeros with $A=0$. At $2^j e_3$, $j>=1$, the radii $2^(j-2)$
give disjoint balls with $r_x/d$ bounded below. This obstruction
uses nonisolated zeros.

#pagebreak()
= Combining estimates for signed charges

Set $u_x=r_x/L(x)$. For each $1<alpha<=2$, (5) and the squared
packing estimate (1) of #residue give
$
          sum_x u_x^alpha <= C_alpha N^(5-2 alpha) log^3(2N).
          quad (6)
$
For $u_x>=N^(-2)$ use
$u_x^alpha<=N^(4-2alpha) u_x^2$ and sum. For $0<u_x<N^(-2)$
use dyadic intervals with lower endpoint $t=2^(-j-1) N^(-2)$,
$j>=0$. By (5) the cost of each is at most
$C N^3 t^(alpha-1) log^2(2/t)$. Summation gives at most
$C_alpha N^(5-2alpha) log^2(2N)$ for this part.

== Another form with no global geometric input

Suppose the selected roots lie in a fixed region $E$ with distance
at least $a>0$ from every site. Put $D="diam"(E)<oo$. Then
$
   abs({x : r_x>=t a})
       <= C (1+D/a)^3 N^2 P(t).
$
Cover by balls of radius $a/32$ centered at the selected roots as
in (4) and take $s=a/4$. This version uses (1) and the formal
doubling theorem alone. In a bounded region with uniform clearance,
separation polynomially small in $N$ therefore suffices for a
polynomial count. The power of the inverse separation is one, up
to the squared logarithm, as opposed to three from volume packing.

The proof of (5) uses in addition the occupied scale bound from
the companion note. The stronger small-value summation (6) uses
its general squared packing theorem. These are estimates for selected
balls. Neither gives a global bound for isolated roots without a
size parameter.


#pagebreak()
= Clearance packing for positive charges

Suppose now all charges are positive, and normalize $min_i q_i=1$.
For all $0<t<=1$ we obtain the stronger estimate
$
      abs({x : r_x/d(x)>=t})
            <= C t^(-1) log^3(2/t) sum_i q_i. quad (7)
$
Thus for equal charges the right side is linear in $N$ with no
lower bound on the clearance and no effective-length correction.
For every $1<alpha<=2$ we also get
$
    sum_x (r_x/d(x))^alpha <= C_(alpha,b) sum_i q_i^b, quad (8)
$
where $b=3/4$ works for $alpha>3/2$ and any
$(3-alpha)/2<b<1$ works otherwise. Undo normalization by dividing
all strengths on the right by the original minimum. For bounded
ratios this proves a linear estimate for every $alpha>1$, by
monotonicity also for $alpha>2$.

== Inputs from the positive packing argument

Use the clearance groups on page nine of #positive. In each band
$a<=d<2a$ the representative roots are separated by more than
$a/256$. Every root is assigned to one representative $x$ within
$a/256$. Put $M=sum_i q_i (d/d_i)^4>=1$ at $x$.
Formula (13) there shows that the harmonic doubling parameter
$K$ at $x$ for radii $d/8,d/4$ is bounded by $C sqrt(M)$.

For the estimates below we also use the active radii of pages
fifteen to eighteen of that note. These two inputs use the positive
test polynomial on the sphere and the approximate balance of a
monopole with an affine field. They are independent of the harmonic
packing estimate (1) here, and neither uses the harmonic nodal
area lower bound.

#pagebreak()
= Summation over the groups

At the representative $x$, shrink the selected balls with ratio at
least $t$ to radius $t d/128$. This is possible since $d(y)>=d/2$
at every assigned root $y$. Use (1) at scale $d/8$ and also volume.
The number in this group is at most
$
          C min(M P(t),t^(-3)) <= C P(t) min(M,t^(-2)). quad (9)
$
For any fixed $i$ write
$
    A_(i)(R)=sum_l q_l min(1,(R/norm(p_l-p_i))^4)
$
with kernel one at zero distance. Recall the properties from the
companion argument. There is an absolute $lambda>0$ such that
at most a constant number of active dyadic $R$ occur per bin
$
          (1+lambda)^k<=A_(i)(R)<(1+lambda)^(k+1).
$
At least half of $M$ comes from sites $i$ with the dyadic radius
$R<=d_i<2R$ active at $i$.

Consequently $min(M,t^(-2))$ is bounded by twice the sum over
those sites of
$
            q_i (d/d_i)^4 min(1,t^(-2)/M).
$
For fixed $i,R$ and $j>=0$, at clearance scale $a=2^(-j) R$ we
have $M>=3^(-4) 2^(-4j) A_(i)(R)$ by the triangle inequality,
and at most $C 2^(3j)$ representatives by volume. Hence the sum
at fixed $i,R$ over all groups is bounded by
$
   C q_i sum_(j>=0) 2^(-j) min(1,frac(2^(4j) t^(-2),A_(i)(R))) \
          <= C' q_i min(1,(frac(t^(-2),A_(i)(R)))^(1/4)).
$
For the last step split at $2^j=(t^2 A_(i)(R))^(1/4)$. Below it
the ratio of consecutive terms is eight, above it one half.

#pagebreak()
= The endpoint distribution

Since $A_(i)(R)>=q_i>=1$, at most $C log(2/t)$ bins below
$t^(-2)$ occur. Above this threshold the last estimate on page
twelve sums geometrically. Thus the total charge to site $i$ in
(9) costs at most
$
     C P(t) q_i log(2/t) min(1,(t^(-2)/q_i)^(1/4)).
$
Indeed if $q_i>t^(-2)$ the geometric sum starts already with the
second factor in the minimum. This proves (7).

For (8) use $min(1,z^(1/4))<=z^theta$ for $0<=theta<=1/4$.
The estimate for site $i$ on the interval $[t,2t)$ of radius ratios,
after multiplication by $(2t)^alpha$, is at most
$
        C q_i^(1-theta) t^(alpha-1-2theta) log^3(2/t).
$
Take $theta=1-b$. In both ranges of (8) the exponent on $t$ is
positive, so the dyadic series converges. This proves (8).

== Scope

The signed estimates (4) to (6) and the positive estimates (7)
and (8) are all paper consequences of the harmonic theorem.
The referenced physical doubling estimate on page eight is checked
in Lean. The argument gives no uniform minimum scale for separated
zeros and no count of isolated equilibria at zero radius. In (8)
the endpoint $alpha=1$ remains outside the geometric summation.
For general harmonic potentials the example on page two attains
the order $K^2/r$ in (1) without the logarithms. Whether that
upper bound holds at all radii is left open here.
