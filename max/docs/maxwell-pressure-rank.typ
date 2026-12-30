#set document(title: "Rank at most one for pressure with small null exponential sums")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let mp = link("maxwell-moment-pressure.typ")[moment pressure estimates]
#let ii = math.upright("i")
#let re = math.op("Re")
#let im = math.op("Im")
#let grad = math.nabla
#let rank = math.op("rank")
#let card = math.op("card")

= Rank at most one

For at most $n$ points of the real unit ball
of dimension three with arbitrary positive
masses, form
$
 H_(n)(x) &= max_i (x dot a_i+frac(log w_i,n)), \
 F_(n)(z) &= sum_i w_i exp(n z dot a_i).
$
Here $x$ is real and $z$ is complex. Use
bilinear products and Hermitian norms. The
points and masses can change with $n$.
At real $x$, $n^(-1) log F_(n)(x)$ differs
from the pressure $H_(n)(x)$ by at most
$(log n)/n$.

*Theorem.* Suppose along a sequence tending
to infinity the pressures converge locally
uniformly to a finite function $H$. Let $U$
be open in $RR^3 without {0}$. Suppose on
each compact subset of $U$ there is a fixed
$gamma>0$ such that eventually
$
   abs(F_(n)(z))<=exp(n(H(x)-gamma))
             quad (z dot z=0, re z=x).                    quad (1)
$
Then the Hessian of $H$ has rank at most
one almost everywhere in $U$.

We mean the quadratic form in the second
order expansion of a convex function. There
is no conclusion that the singular part of
the distributional Hessian vanishes.
This is a paper proof.

#pagebreak()
= Consequence for harmonic moments

Suppose the masses sum to one. Put
$
  M_k=sup_(z dot z=0,norm(z)=1)
                  abs(sum_i w_i (z dot a_i)^k).
$
If for some $eta>0$ the estimates
$
       M_k<=exp(-eta n) quad (1<=k<=eta n)                 quad (2)
$
hold along a subsequence, take any limit of
the pressures there. Such limits exist after
further passage since $H_n$ are convex and
one-Lipschitz with $H_(n)(0) -> 0$.

For some $r=r(eta)>0$ this limit must have
Hessian rank at most one almost everywhere on
$
        {x:0<norm(x)<r, H(x)>0}.                           quad (3)
$
Indeed assume $eta<=1$ by decreasing it. For
a null vector $z$ with $re z=x$ the norm is
$sqrt(2) norm(x)$. Choose $r$ small enough that
$sqrt(2) r<=eta/4$ and $e sqrt(2) r/eta<=1/4$.
The exponential series and $k! >=(k/e)^k$ give
$
       abs(F_(n)(z)-1)
       <=exp(-eta n+n sqrt(2) r)+sum_(k>eta n) 4^(-k).
$
This gives (1) on compact subsets of (3).

Consequently if every pressure limit violates
the rank condition on (3) for every sufficiently
small $r$, there are integers $1<=k=o(n)$ with
$
                         M_k>=exp(-o(n)).                  quad (4)
$
Otherwise (2) would hold on some subsequence
by diagonal selection.

#pagebreak()
= Two examples with arbitrary spacings

These tests allow nearly all the mass to
approach zero. Suppose a compact set $K$ in
the unit ball contains zero. Take finite
subsets tending to $K$ in Hausdorff distance,
with weights proportional to
$
               exp(-n D(a_i)+o(n)),
$
the error uniform, $D$ continuous, nonnegative
and zero at zero. Then
$
              H(x)=max_(a in K) (x dot a-D(a)).
$
Indeed normalization costs $o(n)$ in the log
and approximation is uniform on bounded sets.

+ For the full ball and $D(a)=norm(a)^2$,
  $H(x)=norm(x)^2/4$ near zero, with Hessian
  rank three.
+ For $a=(t_1,t_2,norm(t)^2)$, $norm(t)<=1/2$,
  use $D(a)=norm(t)^2$. Near zero
  $
            H(x)=frac(x_1^2+x_2^2,4(1-x_3)).
  $
  The transverse two by two Hessian block
  is positive definite. The rank is two,
  since the function is homogeneous of degree
  one in $(x_1,x_2,1-x_3)$.

Both give (4). Additional labels are allowed
if their contribution to the maximum does not
change the limiting pressure near zero, still
with at most $n$ labels in all. For instance
one can take arbitrary sites with extra
unnormalized weights at most $e^(-c n)$
for any fixed $c>0$.

#pagebreak()
= Relation to the scalar test

The examples do not require a site exactly
at zero. In the setting on page two of the
#sl use the inverse sites and the exterior
weights normalized to sum to one for
positive charges. For $E=epsilon n log(n+2)$
with $epsilon>0$ fixed, (4) gives the moment
input there if the original total exterior
weight is at least $exp(-o(n log n))$. The
other hypotheses, in particular the branch
conditions and scalar potential estimate on
the motion, remain necessary for that use.

The proof below works with no geometric
margins or lower bounds on individual masses.
We treat the borderline case of a
two-dimensional family of competing maxima
by using a direction of zero curvature.
We give the details of the selection, since
the direction can move very irregularly.

== Plan of the proof

At a point with a quadratic expansion of $H$
the significant labels under an exponential
tilt lie near $b=grad H(x)$. If $b$ varies
in three independent directions, most small
balls of radius $R$ about such points contain
few labels compared with $n R^2$.
For two independent directions we must
also restrict to a thin strip. We will
need a bound on a logarithmic sum, since
nearby projections can coincide exactly.

We first give a quantitative inequality
at a single tilt.

#pagebreak()
= A tilt and a complex direction

Take a compact $P subset U$. Suppose at $x in P$
we have
$
  H(x+t)=H(x)+b dot t+frac(1,2)t dot B t+o(norm(t)^2)
$
with $B$ symmetric positive semidefinite.
Below we use patches where $norm(B)$ is
bounded and for a common $C_0>=1$
$
  0<=H(x+t)-H(x)-b dot t <= C_0 norm(t)^2                quad (5)
$
for every real $t$. We may take $norm(B)<=2C_0$.
A common small-scale remainder estimate on
the patch will be specified when needed.

Choose orthonormal $k,p$ whose plane
contains $x$. Set
$
    L=k+ii p, quad lambda=x dot k-ii x dot p .
$
Thus $re(lambda L)=x$. Fix a number $A>0$,
and require
$
                    A^2 k dot B k <= 10^(-4).             quad (6)
$
For rank three we can use small fixed $A$.
For rank two we will want arbitrarily large
fixed $A$.

Let $R>0$ be sufficiently small, depending
also on $A$. Take $j$ maximizing at $x$ in
$H_n$, and put
$
   d_i=a_i-a_j, quad z_i=L dot d_i, quad
   c_i=w_i/w_j, quad
   W_i=c_i exp(n x dot d_i).
$
In particular $z_j=0$, $W_j=1$. As $n$ grows,
$a_j -> b$ since every limit gives a supporting
slope for $H$ at $x$ by convergence of $H_n$.

#pagebreak()
= Cost of moving the tilt

For some $c>0$ depending only on $C_0$ and
all sufficiently large $n$,
$
    W_i exp(n A R abs(re z_i))
        <=exp(n(R^2/50-c norm(d_i)^2)).                   quad (7)
$
Here and below the threshold in $n$ may
depend on the selected point and $R$.

Indeed for either sign choose
$t=plus.minus A R k+theta d_i$ with
$theta=1/(100 C_0)$. The maximum defining
$H_(n)(x+t)$ gives
$
 frac(log W_i,n)+t dot d_i
       <=H_(n)(x+t)-H_(n)(x)-t dot a_j.
$
On the right we may use $H,b$ with error
uniformly $o(1)$ for bounded $t$.
Choose $r_0>0$ so the remainder in the
expansion is at most
$
           frac(10^(-4),1+A^2) norm(t)^2
                      quad (norm(t)<=r_0).
$
For these $t$, the quadratic term is at
most
$
  A^2 R^2 k dot B k+theta^2 d_i dot B d_i
$
by positivity. Hence the right side is
bounded by
$
           R^2/100+4 C_0 theta^2 norm(d_i)^2+o(1).
$
For larger $t$ take $A R<r_0/2$, so
$norm(t)<=2 theta norm(d_i)$ and (5)
gives the same bound. Both signs together
give (7) with $c=theta/2$. For fixed $A$
the restriction on $R$ is common if $r_0$
is common.

#pagebreak()
= Small transforms and a filter

For some $tau,gamma_1>0$ depending only on
$P,U$ and (1), eventually
$
   abs(sum_i c_i exp(n(lambda+t) z_i))
                      <=exp(-gamma_1 n)
                          quad (t in CC, abs(t)<=2 tau).  quad (8)
$
Indeed $(lambda+t)L$ is null. Its real part
stays in a fixed compact neighborhood of $P$
inside $U$ for small $tau$. We divide by the
winning exponential at the shifted argument,
including its weight. By (1) we pay at
most $2 abs(t)$ in the growth rate for moving
the argument and the winning exponential,
by the unit bounds on slopes and
$norm(a_j)$. Decrease $tau$ in terms of the
fixed gap and use uniform convergence.

Choose
$
 h=R/A, quad q=floor(n R^2), quad
 D(z)=((sinh(z/h))/(z/h))^q, quad
               T(z)=e^(n lambda z) D(z)
$
with the removable value at zero. The quotient
inside the power is the average of $e^(s z/h)$
for real $-1<=s<=1$. Since $q/h<=n A R$,
take $A R<tau$. For $0<=l<=n tau$ integral,
$
     abs(sum_i c_i T(z_i) z_i^l)<=exp(-gamma_1 n).         quad (9)
$
Indeed average the exponentials using
independent $s$ and take the $l$-th derivative
in (8) at the resulting real shift. Divide
by $n^l$. The extra Cauchy cost at radius
$tau$ is $l!/(n tau)^l<=1$.

#pagebreak()
= A local logarithmic count

The elementary bounds
$
 abs(D(z))<=exp(n A R abs(re z))
                 min(1,(h/abs(z))^q)
$
follow from the average and the numerator
of the quotient. At zero use one in the
minimum. Let $K>=10$ be sufficiently large
in terms of $c$ in (7), with $c K^2>=10$.
Define
$
 S={i:norm(d_i)<=K R, abs(z_i)<=2h}.
$
It contains $j$. There exist constants
$beta,epsilon>0$ depending only on the
compact data of (8) and $C_0$, independent
of $A$, such that for small enough $R$ and
large enough $n$,
$
 sum_(i in S) log frac(100 K R,max(beta R^2, abs(z_i)))
                              >=epsilon n R^2.            quad (10)
$
In particular we do not need a lower bound
on nonzero projection gaps. The radius
threshold may depend on $A$, on $r_0$ in the
cost estimate, and on the fixed constants.

Suppose (10) fails. Set $rho=beta R^2$,
$s=card S$ and
$
                 Q(z)=product_(i in S) (z-z_i).
$
Take $beta<1$ sufficiently small as specified
below and $R$ small with $2rho<h/4$.
Since $s<=epsilon n R^2$, a polynomial of
degree at most $s$ can be used in (9) by
taking $R$ small enough.

#pagebreak()
= Interpolating the central labels

Use the interpolation of the #mp with a
circle centered at zero and
$
 P_(*)(z)=frac(1,2pi ii) integral_(abs(xi)=r)
 frac(Q(xi)-Q(z),(xi-z) Q(xi)) frac(dif xi,T(xi)),
                quad rho<=r<=2rho .                       quad (11)
$
There is no zero of $T$ in the closed disk.
For a circle avoiding the nodes this is a
polynomial of degree at most $s-1$.
For $i in S$, $T(z_i)P_(*)(z_i)$ is one
inside and zero outside by Cauchy's formula.

Choose $r$ with
$
  min_(abs(xi)=r) abs(Q(xi))>=
        e^(-C s) product_(i in S) max(rho,abs(z_i)).       quad (12)
$
Nodes outside $4 rho$ cost at most two
each. For the others average the logarithms
of the lower bounds $abs(r-abs(z_i))$
over the interval of radii. Upon dividing
distances by $rho$ the log loss per node
is absolutely bounded, by integrability at
zero.

On this circle
$
          abs(1/T(xi))<=exp(C_1 beta n R^2).
$
Indeed $abs(lambda)<=max_(x in P) norm(x)$
and the quotient inside $D$ differs from one
by $O((rho/h)^2)$. For fixed $beta$ take $R$
so small that $(rho/h)^2<=beta$. The constant
$C_1$ can be taken independent of $A$.


#pagebreak()
= Cost off the circle

Writing $D_z=max(K R,abs(z))$, expand the
divided difference in (11) by a telescoping
product. Its modulus is at most
$s (2D_z)^(s-1)$. Thus by (12), the failure of
(10), and $rho<=D_z$,
$
  abs(P_(*)(z))<=
   exp((C_1 beta+C_2 epsilon)n R^2)
              max(1,(abs(z)/(K R))^s).                   quad (13)
$
Here we have absorbed $s$ by $e^s$ and $C_2$
is absolute. Take $beta,epsilon$ so small that
$C_1 beta+C_2 epsilon<=1/100$ and $epsilon<=1$.

Outside $S$, (7) and (13) imply
$
 abs(c_i T(z_i)P_(*)(z_i))<=exp(-n R^2/4)
$
for large $n$. Indeed if $norm(d_i)>K R$,
the growth factor from (13) costs in the log
at most
$
       s norm(d_i)^2/(K R)^2<=n norm(d_i)^2/K^2,
$
absorbed by (7). Otherwise we have a saving
$2^(-q)$ from $D$. The total from outside
$S$ thus tends to zero. Inside, all terms are
nonnegative and the one at $j$ is one.

On the other hand (13) on the unit circle
bounds the sum of the absolute coefficients
of $P_*$ by
$
    s exp(n R^2/100+s log(1/(K R)))
                     <=exp(gamma_1 n/2)
$
for small fixed $R$ and large $n$. This
contradicts (9) and proves (10).

#pagebreak()
= Transferring the count to a fixed patch

For fixed $x,k,p,A,R$ we may replace $a_j$
by $b$ and enlarge the sets a little.
More precisely put
$
 J(x)={i:norm(a_i-b)<=2K R, abs(p dot (a_i-b))<=3h},
$
$
 I_(n)(x)=frac(1,n) sum_(i in J(x))
      log frac(200 K R,max(beta R^2,abs(p dot (a_i-b)))) .
$
Then
$
                 liminf_n I_(n)(x)>=epsilon R^2.             quad (14)
$
Indeed $norm(a_j-b)<beta R^2$ eventually
and $beta R^2<h$. Thus $S subset.eq J(x)$
and the denominator for those terms grows
by at most a factor two. All terms are
nonnegative.

We use (14) on a measurable set of parameters,
with $k,p$ allowed to depend measurably on
$x$. Fatou's lemma will suffice, since (14)
holds at each selected $x$ for the same $R$.
It is important that each summand involves
a *logarithm of the actual distance* with
a cutoff. Using $O(log(1/R))$ for every term
would not give the required contradiction
in two dimensions.

== The necessary regularity

We recall the elementary consequences of
convexity needed for the patches. We also
indicate why the second order expansion is
available almost everywhere.

#pagebreak()
= Second order expansion

One can apply Alexandrov's theorem directly.
Here is an argument for the present finite
convex function $H$ on all of $RR^3$,
using the usual differentiability and area
theorems for Lipschitz maps.

Let $J(y)$ minimize
$
                     H(x)+norm(x-y)^2/2.
$
The minimizer exists and is unique by
coercivity and strict convexity. Equivalently
$y-x$ is a supporting slope at $x=J(y)$.
By monotonicity of supporting slopes $J$ is
one-Lipschitz. It maps onto all of space,
since $H$ has a supporting slope everywhere.

By Rademacher's theorem and the area formula,
the image under $J$ of its nondifferentiability
set and of its singular derivative set has
measure zero. Restrict to bounded balls and
take their union. At almost every $x$ we can
therefore take $y=x+b$ with $b=grad H(x)$,
$J(y)=x$ and $J$ differentiable at $y$ with
invertible derivative $D$.

For $x' -> x$ and any supporting slope $b'$
there, $b' -> b$ by boundedness and uniqueness
at $x$. Thus $y'=x'+b' -> y$ and
$
            x'-x=D(y'-y)+o(norm(y'-y)).
$
Inverting gives
$
 b'=b+(D^(-1)-I)(x'-x)+o(norm(x'-x)).
$
Integration along the segment gives the
quadratic expansion with symmetric part
$B$ of $D^(-1)-I$. Convexity gives $B>=0$.

#pagebreak()
= Choosing a regular piece

At every point of quadratic expansion all
supporting slopes satisfy
$
          b'=b+B(x'-x)+o(norm(x'-x)).                    quad (15)
$
Indeed bound the coordinate of $b'$ in any
coordinate direction using the two secants
from $x'$ of length $delta norm(x'-x)$.
For fixed $delta>0$ the quadratic term yields
error at most $delta norm(B) norm(x'-x)$
and the remainders are $o(norm(x'-x))$.
Let $delta$ decrease to zero.

Assume the rank in the theorem fails on a
set of positive measure. Take a compact
positive-measure subset in $U$ where the
rank is fixed, two or three. We can assume
(5) with a common constant and the remainder
in the quadratic expansion uniform. Indeed
$b,B$ are measurable by difference quotients,
and remainder suprema on shrinking balls
can use rational increments. Use Egorov's
theorem and inner regularity. For (5)
outside the common small radius use that
$H$ is one-Lipschitz. We can further assume
continuity of $B$ on this piece by Lusin's
theorem. The secant argument gives a uniform
remainder also in (15).

Choose a density point $x_0$ on the piece,
and put $B_0=B(x_0)$. Shrinking to a small
neighborhood, for any prescribed $epsilon_0>0$
we therefore have for every pair there
$
 norm(b(x')-b(x)-B_0 (x'-x))<=
                  epsilon_0 norm(x'-x).                  quad (16)
$
These selections are made before any choice
of $A$ or $R$ in (14).

#pagebreak()
= Ruling out rank three

If $B_0$ has rank three, take $epsilon_0$
smaller than half its least eigenvalue.
Then on a compact piece $P$ of positive
volume the map $x mapsto b(x)$ is bounded
below in distance by a fixed multiple of
distance in $x$. Use $k=x/norm(x)$ and a
smooth perpendicular unit $p$ locally.
Take $A>0$ so small that (6) holds throughout.
For all small fixed $R$, (14) applies on $P$.

Each fixed label can contribute to $I_(n)(x)$
only on a set of diameter $O(R)$ in $x$,
hence of volume $O(R^3)$. Its logarithm is
at most $log(frac(200 K,beta R))$. Integrating
and using the label bound $n$ gives
$
               integral_P I_(n)(x) dif x
                              <= C R^3 log(1/R).
$
This contradicts (14) by Fatou's lemma for
small enough $R$.

== The borderline

When $B_0$ has rank two we use a plane
of parameters. The volume bound then gives
only area $O(R^2)$ and cannot suffice. We
choose the direction $p$ for the strip so
that on this plane it sees a nonzero first
derivative of $b$. At the same time $k$ must
have a very small quadratic cost in (6).
The next step ensures these two requirements
without any prescribed modulus of continuity
of the Hessian.

#pagebreak()
= Choosing the strip directions

For rank two denote by $k_(*)(x)$ a unit vector
in the kernel. We may use a continuous choice
locally on the compact piece, for example by
projecting a fixed vector onto this line and
normalizing. For the selections in (16)
first restrict to one of the following cases
on a positive-measure compact set.
+ The vectors $x$ and $k_(*)(x)$ are parallel.
+ Their angle stays away from zero and $pi$.

For the second case choose an orientation
of $k_*$ continuous near $x_0$ and let $p_0$
be the normalized projection of $x_0$ onto
$E="range" B_0$. For the first case let $p_0$
be any unit vector in $E$. In both,
$
                         p_0 dot B_0 p_0>0 .
$
Use (16) with sufficiently small $epsilon_0$
compared with the two positive eigenvalues.

By Fubini choose an affine plane parallel
to $E$ on which the compact piece has
positive area, and call the resulting compact
planar set $P$. The map $b$ on it satisfies
$
      norm(b(x')-b(x))>=c_4 norm(x'-x)                     quad (17)
$
with fixed $c_4>0$. Our first planar coordinate
direction will be $p_0$.

In the parallel case take $k=x/norm(x)$,
$p$ the normalized projection of $p_0$ onto
its perpendicular plane. These choices are
smooth locally and $p$ is close to $p_0$.
In the other case we use the following
finite subdivision for each large fixed $A$.

#pagebreak()
= Controlling the cost of subdivision

Choose finitely many disjoint compact subsets
$P_j$ of $P$ covering at least half its area
so that on each, the kernel direction varies
by at most $c_5/A$ for small fixed $c_5>0$.
Use a finite measurable partition followed by
inner regularity. On $P_j$ fix $k$ equal to
a kernel choice from this piece. Then (6)
holds by the bound on $B$. Choose $p=p(x)$
to be the normalized projection of $x$ onto
the perpendicular plane of this fixed $k$.

Thus in both cases $x$ is in the required
plane. The $p$ on each piece is Lipschitz
with constant $C_4$ independent of $A$ and
of the number of pieces, since the denominators
are bounded below. Also $p$ is as close
to $p_0$ as needed by the initial neighborhood
choice and then a sufficiently large $A$.
In the parallel case use just $P$ itself.

Use the constants of (14) for the original
fixed compact $P$. For this fixed $A$ choose
$R$ small enough for (14), and so small that
no ball of radius $2 K R$ can meet the images
under $b$ of two different pieces. This follows
from (17) and the finite disjoint compact
selection. Denote their union by $P'$.

For a label at $a$, consider only $x in P'$
with $norm(a-b(x))<=2 K R$. They are in a
single piece and in a set of diameter
$O(R)$ by (17).


#pagebreak()
= Averaging the logarithmic cost

For the same label and parameters put
$
                    f(x)=p(x) dot (a-b(x)).
$
Whenever $x'=x+t p_0$ is another such
parameter, we have
$
               abs(f(x')-f(x))>=c_6 abs(t)
$
with $c_6>0$ independent of $A,R$ and the
label. Indeed the leading difference is
$-t p_0 dot B_0 p_0$. The errors are bounded
in units of $abs(t)$ by
$
     epsilon_0 +norm(B_0) norm(p(x)-p_0)+2 C_4 K R
$
by (16) and the Lipschitz estimate. Choose
the constants and neighborhood as indicated
and decrease $R$ if necessary.

On each line in direction $p_0$ the length
over which $abs(f(x))<=s$ is thus at most
$frac(2s,c_6)$, with no need for an interval of
admissible parameters. For $0<s<=3h$ the
area bound is $C_5 R s$, by the diameter
estimate and Fubini. We obtain
$
 integral_(P') I_(n)(x) dif x
 &<= C_5 R (3h log frac(200 K R,3h)
           +integral_0^(3h) s frac(dif s,s)) \
 &<= C_6 R^2 frac(1+log A,A)
$
for all $n$. Here we integrated the logarithm
for $abs(f)<=3h$ by layers, bounding it above
by the same logarithm without the cutoff and
using at most $n$ labels. No factor for the
number of pieces appears.

#pagebreak()
= The rank obstruction

On the other hand (14) and Fatou's lemma
give a lower bound for the lower limit of
the last integrals of
$
             frac(1,2) "area"(P) epsilon R^2 .
$
The area, $epsilon$ and $C_6$ are independent
of $A$. Taking $A$ sufficiently large and
only then $R$ sufficiently small gives the
contradiction. This finishes the theorem.

== What remains possible

The result concerns the real pressure and
the exponential cancellation in (1).
Large values of the pressure away from zero
are not alone a contradiction. A pressure
that is locally the maximum of a fixed finite
list of affine functions has Hessian zero
almost everywhere. A smooth piece with a
gradient ranging along a curve can have
rank one.

The argument gives no estimate excluding
all such limiting pressures. In particular
a lower-dimensional family of maximizing
locations can account for all the counting
mass in a projected strip. The additional
strip width used for rank two no longer
suffices to force (10) to fail by averaging
in only one parameter.

Even when (4) follows, this is a test at a
given center. No global bound on the number
of equilibria is proved here.
