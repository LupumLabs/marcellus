#set document(title: "Axial contact without a count condition")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let avg = math.op("avg")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let deg = math.op("deg")

= Contact on the axis

Consider at most $n$ positions $a_i$ in the
real three-dimensional unit ball and
positive weights $w_i$ of sum one. Write
$
 M_k=sup_(z dot z=0,norm(z)=1)
          abs(sum_i w_i (z dot a_i)^k)
$
using the bilinear product and Hermitian
norm. The conclusion we seek is a choice of
integers
$
          1<=k=o(n), quad M_k>=exp(-o(n log n)).            quad (1)
$

The #at gives this conclusion for points
in a tube of radius $C/n$ under a condition
on the distribution of their axial
coordinates. Its proof tests a polynomial
in the axial variable and propagates
smallness in the transverse plane.
A necessary concentration at each
maximizing axial position follows.

Here we remove the count condition.
We first find a modified weight whose
maximizers fill a set of positive length.
It comes from a logarithmic potential,
which may have very little smoothness.
We will need a family of polynomials
that keep the desired maximum to small
error, with enough control of their
derivatives to use the transverse
equation. This gives a paper proof.

#pagebreak()
= The result

Fix $C>=1$, $0<gamma<=1$ and a finite
number of centers $c_l in [-1,1]$ with
$c_0=0$. The centers and an orthonormal
coordinate system may vary with $n$.
Write $a_i=(t_i,X_i)$ in these coordinates,
with $X_i in RR^2$.

Use a tube list on which
$
                    X_i=Y_i/n, quad norm(Y_i)<=C.           quad (2)
$
For each remaining label require
$
   min_l norm(a_i-(c_l,0))<=n^(-gamma) quad "or" quad
                          w_i<=exp(-gamma n log n).
$
Assume for fixed $c>0$ and $C'<infinity$
there is a label on either list with
$
                    abs(t_i)>=c, quad w_i>=exp(-C' n)       quad (3)
$
for each large $n$.

*Theorem.* Under these assumptions (1)
holds. There are no restrictions on the
axial count, separation or ratios of
weights. In particular the axial count
can have singular limits with dense
atoms. The constants in (2) and (3) can
be arbitrarily large and fixed.

For the #sl apply this to the inverse
positions and normalize the positive
weights $q_i/d_i$ to sum to one. If the
initial sum is at least $exp(-o(n log n))$,
(1) gives the moment hypothesis at each
$E=epsilon n log(n+2)$ with fixed
$epsilon>0$. Its other hypotheses are
unchanged. This gives a local test and
leaves the unrestricted physical count open.

#pagebreak()
= Proof strategy

Failure of (1) gives a subsequence with
some fixed $0<eta<=1$ and
$
     M_k<=exp(-eta n log n) quad (1<=k<=eta n) .             quad (4)
$
Indeed success above this threshold for
each fixed $eta$ eventually would give
(1) by decreasing $eta$ in steps. We
assume (4) throughout the proof.

+ We use one null projection and a
  polynomial multiplier. A rectangle
  enclosing a piece of the axis gives
  control by the two endpoints. Choosing
  multipliers by a logarithmic energy
  problem forces an auxiliary measure to
  have a potential with no wells along
  the axis between the centers.
+ Local monotonicity and an analytic
  integral bound now imply absolute
  continuity of this measure, with a
  logarithmic integrability gain. Its
  contact with the weight profile gives
  a set of positive length. We choose
  a point $b$ there with a finite upper
  density of the original count.
+ Smoothing the potential on scale $D$
  introduces errors, even far from $b$.
  We control the supremum errors summed
  over distance scales and pay for them
  with extra factors of small total degree.
  A final narrower localization to
  $delta=o(D)$ will leave $O(n delta)$
  relevant labels.
+ We carry the estimates through the
  harmonic polynomial lift of the #at.
  Its exterior continuation and pole
  argument give the contradiction.

All asymptotic constants can depend on
fixed data and on choices made after
taking limits. They will be independent
of the final decreasing scales where
uniformity is needed.

#pagebreak()
= The upper profile

Pass to limits $c_l->d_l$ and to a
Hausdorff limit $K$ of the tube lists
$
                         (t_i,Y_i,w_i^(1/n))
$
in their compact parameter space. Use
$K=emptyset$ if the lists are empty on
the subsequence. Also take a weak limit
$
                      xi=lim frac(1,n) sum_("tube" i) delta_(t_i).
$
Define on $[-1,1]$
$
             H(t)=max{log s:(t,Y,s) in K}
$
using $log 0=max emptyset=-infinity$ for
these conventions. This is upper
semicontinuous and nonpositive.

We can assume some $H(t)>-infinity$ off
the finite set of $d_l$. Otherwise page
six of the #at already contradicts (4).
Indeed all tube labels of finite limiting
exponential depth approach these centers
and the same holds for extra labels.
The argument there uses the projection
$
                     z_i=t_i+ii (X_i)_1
$
and high powers of $product_(l)(z-d_l)$.
The Cauchy transform with the mass at
zero subtracted is then smaller than
every fixed exponential on a suitable
circle enclosing a nonzero center from
(3). The positive residues contradict
this. The proof includes a label from
either list in (3) and repeated centers.

Fix $alpha>0$ and $beta_l>0$ with
$
                    alpha+sum_l beta_l<eta/16
$
and put $beta_*=min_l beta_l$. Write
$
                     L(z)=sum_l beta_l log abs(z-d_l).
$
The factors for $L$ suppress extra labels near the centers.

#pagebreak()
= A truncated energy

Let $0<tau<1$. For real $x,y$ in $[-1,1]$
use
$
                K_(tau)(x,y)=log max(tau,abs(x-y)).
$
Put $G=H+L$ on this interval. Choose
a probability measure $nu_tau$ there
maximizing
$
        2 integral G dif nu
          + alpha integral.double K_(tau)(x,y) dif nu(x) dif nu(y).
$
The maximum exists by compactness and
upper semicontinuity, using truncation
from below for $G$. It is finite since
$G$ is bounded above and is finite
somewhere. Write
$
   U_(tau)(t)&=integral K_(tau)(t,x) dif nu_(tau)(x), \
   A_tau&=integral (G+alpha U_tau) dif nu_tau.
$
By varying the measure towards a unit
mass at any $t$ of finite $G$, we have
$
                   G(t)+alpha U_(tau)(t)<=A_tau               quad (5)
$
everywhere. Indeed twice the difference
of the two sides is the one-sided
derivative of the objective.

For a finite positive measure $sigma$
of compact support on the real line write
$
          P_(sigma)(z)=integral log abs(z-x) dif sigma(x).
$
We will distinguish the function
$
                v_tau=L+alpha P_(nu_tau)
$
from the potential using $U_tau$ in
(5). These logarithmic potentials are
upper semicontinuous and locally integrable
even on the real line. The latter follows
by integration of the absolute log kernel
on compact intervals.

#pagebreak()
= A scalar multiplier

Fix $tau$. Use the projection $z_i$ on
page four and the function
$
           F(z)=sum_i frac(w_i,z-z_i)-frac(1,z).
$
For each $n$ take a real monic polynomial
$Q$ with the following roots.

+ Use $k_l$ copies of $c_l$, where $k_l$
  is an even integer nearest to $beta_l n$.
+ Use $floor(alpha n)$ more roots in
  $[-1,1]$ with empirical probability
  tending weakly to $nu_tau$. For instance
  use evenly spaced quantiles.

We have
$
          limsup_n frac(1,n) log max_i (w_i abs(Q(z_i)))<=A_tau.
$
Indeed the extras of tiny weight have
negligible product even allowing $exp(O(n))$
for $Q$. Those near $c_l$ have a factor at
most $n^(-gamma k_l)$. For tube labels take
any limit $(t,Y,s) in K$ of the triples.
Their projected positions tend to $t$.
The fixed factors give at most $L(t)$ on
the limiting normalized log scale. For
the other roots truncate the log from
below at $log tau$, obtaining an upper
bound $alpha U_(tau)(t)$ by weak convergence.
Use $log s<=H(t)$ and (5).

It follows uniformly for $abs(z)<=6$ at
distance at least $n^(-3)$ from all $z_i$
and zero that
$
                    abs(Q(z) F(z))<=exp(n A_tau+o(n)).       quad (6)
$
To see this, replace $Q(z)$ by $Q(z_i)$
or $Q(0)$ in each term. The divided
difference is polynomial in the projected
position of degree below $eta n$, with
coefficients at most $exp(O(n))$ by expansion.
The constant term cancels. By (4) the
error is at most $exp(-eta n log n+O(n))$,
allowing the projection norm $sqrt(2)$.

#pagebreak()
= The two sides of a rectangle

For almost every $-2<a<b<2$ with
$0 in.not [a,b]$ we claim
$
           H(t)<=A_tau-min(v_(tau)(a),v_(tau)(b))                 quad (7)
$
for *all* $a<t<b$ in $[-1,1]$.

First, $frac(1,n) log abs(Q)$ converges to
$v_tau$ in $L^(1)([-2,2])$. For logarithmic
potentials of weakly converging finite
positive measures of uniformly bounded
mass and common compact support, this
follows by truncation. Replacing the log
by $log max(epsilon,abs(x-y))$ costs at
most $2 epsilon$ in the integral over $x$
per unit mass, and the truncated kernels
give uniform convergence there.

Pass to a subsequence with convergence
almost everywhere. Almost every vertical
side also avoids all the disks of radius
$n^(-3)$ about the poles eventually, since
the excluded lengths are summable.
Use such sides at $a,b$ on the rectangle
with heights $± 4$. Everywhere on
the boundary,
$
                       abs(Q(z))>=min(abs(Q(a)),abs(Q(b))).
$
Indeed all roots are real and on a vertical
line each distance is smallest on the
axis. On the horizontal sides all distances
are at least four, larger than those from
the real endpoints.

Integrating $F$ around this rectangle
counts the sum of the interior weights
after division by $2 pi ii$. Each interior
$t$ with $H(t)$ finite has tube labels
approaching it with normalized log weight
tending to $H(t)$, by the Hausdorff limit.
Thus positivity, (6) and the lower bound
for $abs(Q)$ prove (7).

#pagebreak()
= The limit at contact

Let $tau$ decrease to zero on a sequence
with $nu_tau->nu$ weakly and $A_tau->A$,
initially allowing $A=-infinity$. The upper
bound on $A_tau$ is fixed. Set
$
   sigma=alpha nu+sum_l beta_l delta_(d_l), quad
                 v=P_sigma=L+alpha P_nu .
$
As on the preceding page, pass to a further
subsequence with $v_tau->v$ almost everywhere
on $[-2,2]$. For endpoints outside a single
null set the estimate (7) gives
$
                  H(t)<=A-min(v(a),v(b))                    quad (8)
$
whenever $a<t<b$ in the stated range.
We take endpoints where $v$ is finite.
Testing at the position of finite $G$ on
page four shows $A>-infinity$.

On the other hand
$
                   A<=integral (H+v) dif nu.                quad (9)
$
Indeed use upper semicontinuity for $G$
and bound the double integral in $A_tau$
by using the kernel $K_(tau')$ at any
fixed $tau'>0$ for all small $tau$. Pass
to the limit by weak convergence of the
product measures and then take $tau'$
to zero by monotone convergence.
In particular $H,v$ are finite almost
everywhere for $nu$, and $nu$ has no atoms.

We will see that (9) is an equality with
$
              H+v<=A, quad H+v=A quad nu"-almost everywhere".  quad (10)
$
Here the inequality is pointwise on
$[-1,1]$. This way of obtaining contact
will also give local monotonicity of $v$.

#pagebreak()
= Real values of a log potential

At any $x$ with $v(x)$ finite, the averages
of $v$ on $[x,x+r]$ and $[x-r,x]$ tend to
$v(x)$ as $r$ decreases to zero. For a
single log kernel the difference between
either average and $log abs(x-y)$ tends
to zero when $y!=x$, and is bounded below
by a constant uniformly in $x,y,r$. Indeed
scale by $r$ and use log integrability
at bounded distance, and compare distances
directly at large distance. Since $sigma$
has no atom at such an $x$, Fatou gives the
lower bound and upper semicontinuity the
other direction.

Thus we can approach $x$ on either side by
good endpoints with values tending to
$v(x)$. This proves the inequality of (10)
from (8), since at a center $v=-infinity$.
Integrating and using (9) gives the
equality in (10).

Consider a component of
$(-2,2) without {d_l:l}$. For good
endpoints $a<b$ in this component,
(8) and (10) show
$
             v(t)>=min(v(a),v(b)) quad (a<t<b)              quad (11)
$
first for $nu$-almost every $t$. This extends by upper semicontinuity to
every point in $(a,b)$ belonging to the
support of $nu$. On each remaining gap
the inequality follows by concavity.
In fact each $log abs(t-y)$ with $y$ outside
the open gap satisfies the concavity
inequality including the endpoints in
the extended sense. Integrate against
$sigma$, which gives no mass to the gap.

Consequently $v$ is finite on this
component. Approximating the endpoints
as above gives (11) for arbitrary endpoints.

#pagebreak()
= Monotonicity and a Cauchy integral

On each component from the preceding page,
$v$ is continuous. For the lower bound at
a point take nearby endpoints on the two
sides with values approaching its value
and apply (11). The upper bound is upper
semicontinuity. On any compact subinterval
$v$ is nondecreasing to a maximum and
nonincreasing afterwards, by (11).

For later use $v$ is also continuous upon
approach from the upper half-plane at
each such point. Indeed
$
                  v(x+ii y)>=v(x) quad (y>0)
$
and $v$ is upper semicontinuous in the
plane.

We need a little more than bounded variation.
Work on any open interval $I$ of monotonicity
inside one component. We claim that both
$sigma$ and the distributional derivative
$v'$ have densities there locally satisfying
$
                     integral abs(f) log(2+abs(f))<infinity . quad (12)
$
Here and below this integral is with
respect to Lebesgue measure on compact
subintervals.

For $y>0$, set
$
         Phi(x+ii y)=integral frac(ii,x+ii y-t) dif sigma(t).
$
Its real part is positive, the Poisson
integral of $pi sigma$. Its imaginary part
is $partial_x v(x+ii y)$. We will show that
this imaginary part also has a one-sided
bound near each compact subinterval.
This permits a logarithmic integrability
argument for both parts.

#pagebreak()
= Boundary control

The function $v(x+ii y)$ is the Poisson
integral of $v$ on the line with kernel
$
                   P_(y)(x)=frac(y,pi (x^2+y^2)).
$
For the individual log kernel this follows
from the elementary formula
$
           integral_RR frac(log abs(a-u),pi (1+u^2)) dif u
                                      =log abs(a+ii)
$
for real $a$. Substitute $u=tan theta$.
In the resulting log difference the mean
of the log of the absolute cosine cancels
that of a translated absolute sine.
Fubini applies by local log integrability
and logarithmic growth at infinity.

On a compact subinterval of $I$, for
$0<y<=1$, write
$
      Im Phi(x+ii y)=integral P_(y)(x-t) chi(t) dif v'(t)+O(y).
$
Here $chi$ is a smooth nonnegative cutoff
in $I$ equal to one on a neighborhood of
the compact interval. Differentiate the
Poisson integral in $x$, integrating by
parts on the cutoff. All remaining kernels
are $O(y/(1+t^2))$ away from this interval.
The log growth of $v$ allows this bound.
Since $v'$ has one sign on $I$, the formula
gives the one-sided bound as well as a
uniform integral bound on $abs(Im Phi)$.

Thus on a rectangle over any compact
subinterval and up to height one we can
take a constant $B$ such that
$
                 Psi=B+epsilon ii Phi
$
has real part at least one, for the
appropriate $epsilon in {-1,1}$. Both $Phi$
and $Psi$ have uniformly bounded integrals
of their moduli on horizontal sections.

#pagebreak()
= A logarithmic gain

Write $Z$ for either of $Phi,Psi$ on
this rectangle. The analytic function
$Z log Z$ with the right half-plane
branch has integrable modulus in area.
Indeed $abs(Z)<=C'/y$ follows from the
measure formula. Thus its log costs at
most $O(1+log(1/y))$ when $abs(Z)>=1$,
and the product stays bounded otherwise.
Use the uniform horizontal bounds.

Choose two vertical sides where the
absolute integral up to height one is
finite, enclosing a smaller interval.
By the contour identity with top at
height one the integrals of $Re(Z log Z)$
between these sides are bounded uniformly
for $0<y<1$. Writing $Z=p+ii q$ gives
$
         p log p<=Re(Z log Z)+frac(pi,2) abs(q).
$
Hence $integral p log(2+p)$ is bounded
uniformly on the smaller interval.

The real parts converge weakly on compactly
supported continuous tests, to $pi sigma$
in the first case and $B dif x-epsilon v'$
in the second, by the Poisson formulas.
The limit measures are absolutely
continuous since the mass on a set of
length $s$ for the approximants is at
most $M s+C'/log(2+M)$ for every $M>0$.
Use open supersets and then let $M$ grow.
The densities satisfy the same integral
bound locally by Jensen's inequality
on interval partitions and differentiation.
Indeed the masses of the cells converge
on a compact subinterval, and Fatou applies
to cell averages as the mesh tends to
zero. This proves (12).

The intervals of local monotonicity cover
the components except possibly countably
many points, by taking compact exhaustions
and deleting one maximizer per compact
interval as necessary. The measure $nu$
has no atoms. Thus $nu$ is absolutely
continuous and some such interval carries
positive $nu$ mass.

#pagebreak()
= Smoothing costs at many distances

Fix an interval of monotonicity with
positive $nu$ mass. Work on a smaller
compact interval $I_0$ in its interior
still carrying positive mass. We can
take $I_0$ inside $(-1,1)$ and disjoint
from the centers. Use larger compact
intervals still inside the same open
interval as needed.

Let $D>0$ be a dyadic number tending to
zero. For real $x$ put
$
        E_(D)(x)=sup_(abs(u)<=2D) abs(v(x+u+2 ii D)-v(x))
$
where $u$ is real. Fix a sufficiently
small $r_*>0$. For dyadic $M>=4$ define
$
 B_(M,D)(b)=sum_(M D<=r<=r_*)
            frac(1,r) sup_(abs(x-b)<=2r) E_(D)(x)             quad (13)
$
over dyadic $r$. We claim
$
             lim_(M->infinity) sup_D integral_(I_0)
                     B_(M,D)(b) dif b=0 .                  quad (14)
$
Only $D<=r_* / M$ need be considered.
Continuity gives measurability here.

The point of the supremum is that the
labels of interest may occur at the worst
locations on each shell. In (13) we pay
for the largest error on a shell in units
of its radius. This will be exactly the
degree cost when we suppress that shell
by an analytic factor.

We first prove the bound for real
increments of the two measures in (12),
then control the shift to imaginary
height $2D$.

#pagebreak()
= A bound by the tail integral

For a nonnegative integrable $f$ of
compact support satisfying (12) globally
write
$
              m_(h)(x)=integral_(x-h)^(x+h) f(t) dif t.
$
For $h>0$, $r=2^k h$ with $k>=0$,
$
  integral_(I_0) frac(1,r) sup_(abs(x-b)<=2r) m_(h)(x) dif b
  <= C' ( 2^(-k/2)+integral_(f>2^(k/2)) f ).                 quad (15)
$
Indeed the part where $f<=2^(k/2)$ costs
at most $2 h 2^(k/2)/r$ pointwise.
For the rest take the full interval of
radius $3r$ around $b$ and integrate
in $b$. The right sides are summable
over $k$ by (12). If $r<h$ use instead
$
                         C' h/r
$
by integrating the mass of the interval
of radius $3 h$ around $b$.

Take $f$ to be the sum of the density of
$sigma$ and the absolute density of $v'$
on a larger compact interval, extended
by zero elsewhere. For the arguments
$x$ in (13) the difference
$
                          abs(v(x+u)-v(x))
$
is bounded by $m_(2D)(x)$ when $abs(u)<=2D$.
Indeed continuity and the distributional
derivative formula give the fundamental
theorem of calculus there. Formula (15)
with $h=2D$ controls these differences
in (14).

#pagebreak()
= The vertical increment

For real $t$ in the neighborhood in use,
the difference $v(t+ii h)-v(t)$ is
nonnegative. It is bounded above by
$
  m_(h)(t)+C' integral min(1,frac(h^2,(t-y)^2)) dif sigma(y) ,   quad (16)
$
when $h$ is small enough. To see this,
first replace $v(t)$ by its average over
$[t-h,t+h]$ at cost at most $m_(h)(t)$.
For each log kernel compare the value
at $t+ii h$ with the average. At
$abs(t-y)<=2h$ the difference is bounded
by scaling and log integrability. Further
away the real average differs from the
value at $t$ by $O(h^2/(t-y)^2)$ by Taylor
expansion with the linear term cancelling.
The vertical change satisfies the same
bound directly.

Thus for $abs(u)<=2D$, applying (16) at
$t=x+u$ with $h=2D$ gives
$
           E_(D)(x)<=C' D^2+
                 C' sum_(j>=0) 4^(-j) m_(2^(j+3) D)(x).
$
Here the constant times $D^2$ allows
$sigma$ outside the larger compact
interval, at fixed positive distance.

In (13) the constant term costs $O(D/M)$.
For each fixed $j$, summing (15) for
$h=2^(j+3) D$ over $r>=max(h,M D)$ costs
$o(1)$ as $M$ grows, uniformly in $D$,
and is bounded independently of $j$.
The smaller $r$ contribute at most
$C' 2^(j+3)/M$ by the other bound on page
fourteen. Sum with the weights $4^(-j)$.
This proves (14).

#pagebreak()
= Choosing a point of contact

Choose $b$ in the interior of $I_0$ with
all of the following properties.

+ Equality $H(b)+v(b)=A$ holds, with
  $H(b)$ finite.
+ The upper linear density of $xi$ at
  $b$ is finite.
+ The measure $sigma$ has density with
  Lebesgue value $rho$ at $b$, and $v'$
  has density with Lebesgue value $p$ there.
+ As dyadic $M$ tends to infinity,
  $
        lim_(M->infinity) liminf_(D arrow.b 0) B_(M,D)(b)=0   quad (17)
  $
  using dyadic $D$.

Indeed (17) holds almost everywhere in
$I_0$ by Fatou, (14) and monotonicity
in $M$. The middle two conditions hold
almost everywhere by differentiation of
finite measures. The first then follows
for a suitable such $b$ by (10), since
$nu$ is absolutely continuous and gives
$I_0$ positive mass.

At this point $v$ is differentiable along
the real line with derivative $p$. Also,
as $D$ tends to zero,
$
       v(x+ii D)-v(x)=pi rho D+o(D)                         quad (18)
$
uniformly for $abs(x-b)<=M D$ with each
fixed $M$. In addition
$
            norm(nabla v(x+ii y))<=C'                      quad (19)
$
for $abs(x-b)<=(M+2)D$ and $D/2<=y<=2D$,
with a fixed $C'$ independent of $M$ once
$D$ is sufficiently small for that $M$.

The uniform derivative bound is important
since the transverse equation must remain
controlled as $M$ grows.

#pagebreak()
= Tangent estimates

For a finite measure with density near
$b$ having a Lebesgue value at $b$, its
Poisson integral tends to that value as
$x+ii y$ approaches $b$ with
$abs(x-b)<=C' y$, for any fixed $C'$.
Indeed split at a large fixed multiple
of $y$ and then into dyadic intervals.
On the central interval the Poisson
kernel is $O(1/y)$, while at distance
$r$ much larger than $y$ it is $O(y/r^2)$.
Use the vanishing mean error of the
density on small intervals and a direct
tail estimate elsewhere.

By page eleven this gives
$
     partial_x v(x+ii y)->p, quad partial_y v(x+ii y)->pi rho
$
in each such region. The second identity
uses $partial_y v=Re Phi$. This proves
(19), and integrating vertically at $b$
using continuity gives
$
                  v(b+ii D)-v(b)=pi rho D+o(D).
$
Integrate horizontally at height $D$ and
use differentiability on the real line to
obtain (18).

Choose dyadic $M->infinity$ and dyadic
$D->0$ successively so that
$
  M D->0, quad B_(M,D)(b)->0, quad delta=D/M->0 .             quad (20)
$
Arrange (19) and error $o(delta)$ in
(18) throughout $abs(x-b)<=M D$.
Indeed (17) lets us take $D$ arbitrarily
small for each selected $M$, and the
error divided by $D$ in (18) can be made
less than $M^(-2)$.

All further choices of $n$ will be made
after each such choice of $M,D$.

#pagebreak()
= A polynomial for the smoothed measure

For fixed $D,M$ use the real monic polynomial
$
 p_(n)(z)=product_l (z-c_l)^(k_l)
       product_(a=1)^m ((z-y_a)^2+D^2),                    quad (21)
$
where $m=floor(alpha n/2)$ and the $y_a$
in $[-1,1]$ have empirical probability
approaching $nu$. Use the even exponents
of page six. Its normalized log away from
all roots approximates
$
 V_(D)(z)=L(z)+frac(alpha,2)
          (P_(nu)(z+ii D)+P_(nu)(z-ii D)).
$
In particular on
$
    abs(Re z)<=2, quad abs(Im z)<=D/4, quad
                      min_l abs(z-d_l)>=d
$
for fixed small $d>0$, we can ensure error
$o(delta)$ uniformly. The gradients there
can also approximate those of $V_D$ to
$o(1)$, by taking $n$ sufficiently large
for each $D,M$. Indeed the kernels and
their derivatives are continuous and
bounded there at each fixed scale. The
same statements hold for any smaller fixed
$d$ as needed below.

Uniformly in $abs(t-b)<=M D$,
$
                 V_(D)(t)=v(t)+pi rho D+o(delta),             quad (22)
$
since the change of the fixed factors $L$
from height zero to height $D$ costs $O(D^2)$
there and $D^2=o(delta)$. On $abs(z-t)<=D/4$
the gradient of $V_D$ is bounded by a fixed
constant by (19) and smoothness of $L$.
Choose $d$ small enough for these disks
to be in the indicated region.

For any real $t$ and $abs(z-t)<=D/4$,
$
                       V_(D)(z)<=v(Re z+2 ii D).              quad (23)
$
Every log distance to a real position
in the definition increases with the
absolute height.

#pagebreak()
= Bounding the weighted errors

For tube labels, uniformly along the
sequence after making $n$ large enough,
$
                 frac(log w_i,n)+v(t_i)<=A+o(delta).         quad (24)
$
Indeed before specifying the scales the
limsup of the maximum is at most $A$ by
compactness, upper semicontinuity and
(10). At a zero value of the last limit
coordinate $s$ on page four, the log
weight tends to $-infinity$ on this
scale and $v$ is bounded above. Select
$n$ so that the upper error is $o(delta)$.

We call a label near if it is a tube
label with $abs(t_i-b)<=M D$. For these
labels (21), (22) and (24) give
$
              frac(1,n) log (w_i p_(n)(t_i))<=A+pi rho D+o(delta).
$
For a tube label with
$min_l abs(t_i-d_l)>=2d$ and
$abs(z-t_i)<=D/4$ we instead have
$
        frac(1,n) log (w_i abs(p_(n)(z)))<=A+E_(D)(t_i)+o(delta)
$
by (23) and (24).

For the other tube labels close to a
center we use
$
                frac(1,n) log (w_i abs(p_(n)(z)))<=A-1
                        quad (abs(z-t_i)<=D/4).             quad (25)
$
Indeed $w_i<=1$, at least one of the
factors has modulus at most $(4d)^(k_l)$
and all others together cost at most
$exp(O(n))$ independently of small $d$.
Choose $d$ sufficiently small once and
then take small $D$ and large $n$. Decrease
$r_*$ if necessary, preserving (20), so
$abs(t-b)<=2r_*$ stays away from these
center neighborhoods.

#pagebreak()
= Factors on the remote shells

Use all dyadic radii $r$ from $M D$ up
to the largest dyadic $r_0<=r_*$. For
$r<r_0$ put
$
            e_r=sup_(abs(t-b)<=2r) E_(D)(t).
$
For $r=r_0$ instead take the supremum
over $t in [-1,1]$ with
$min_l abs(t-d_l)>=2d$. This last
quantity tends to zero by continuity
on the corresponding compact set,
including approach from positive heights
as on page ten. By (13) and (20),
$
                    sum_r frac(e_r+D,r)=o(1) .              quad (26)
$
Here $sum_r D/r<=2/M$.

Use the positive entire factor on page
eight of the #at, writing
$
    cal(D)(z)=frac(sin(z+ii) sin(z-ii),(1+z^2) sinh(1)^2)
$
with removable singularities. For real
$x$ and complex $z$ we have there
$
   frac(1,1+x^2)<=cal(D)(x)
       <=min(1,frac(C_1,1+x^2)), \
     abs(cal(D)(x+z))<=cal(D)(x) exp(C_2 abs(z)) .
$
Also $cal(D)(x)<=exp(-kappa)$ on $abs(x)>=1$
for some $kappa>0$, since on the real line
$cal(D)(x)<=(1+sinh(1)^(-2))/(1+x^2)$
and $sinh(1)>1$.

Take
$
      q_r=ceil(K_1 n (e_r+D)), quad
                    f_(0)(t)=product_r cal(D)((t-b)/r)^(q_r)
$
with fixed $K_1>0$ large. By taking $n$
large enough we have $sum_r q_r/r=o(n)$
from (26), including the rounding cost.

#pagebreak()
= The last localization

Set
$
    R=n delta, quad q=floor(a R), quad
             f(t)=f_(0)(t) cal(D)((t-b)/delta)^q
$
with a small fixed $a>0$. Then for
$abs(t)<=1$ real and all complex $z$,
$
          1>=f(t)>=exp(-o(n)), \
          abs(f(t+z))<=f(t) exp((C_2 a+o(1)) n abs(z)).      quad (27)
$
Indeed for the first bound use the
boundedness of $r log(1+4/r^2)$ at small
$r$, the sum of $q_r/r$ and
$delta log(1+4/delta^2)->0$. The second
bound follows from the complex estimate
for each factor.

Take $P$ to be the Taylor polynomial at
zero of $f$ through degree $floor(eta n/8)$.
For $abs(z)<=3$ we have
$
                     abs(P(z)-f(z))<=exp(-c' n)
$
with $c'>0$, by Cauchy's estimate at
radius six from (27), choosing $a$
sufficiently small for $eta$. In
particular $P(t)=(1+o(1)) f(t)>0$
on the real interval. We will use
$
            g=p_n P, quad m_0=deg(g)<=eta n/3
$
for large $n$. Its sum of absolute
coefficients is at most $exp(O(n))$
independently of the scales, by (21),
(27) and Cauchy's estimate.

We choose $K_1$ on page twenty with
$kappa K_1>10+C_2$ and use $0<a<1$. Thus
the growth allowed in (27) at distances
below $D/4$ will cost only a fraction
of the available suppression.

#pagebreak()
= Suppression away from the contact

For any tube label outside the near list
and $abs(z-t_i)<=D/4$,
$
          frac(1,n) log(w_i abs(g(z)))<=A-2D.                quad (28)
$
Indeed (25) takes care of the labels
close to centers, since (27) and the
approximation by $P$ cost at most $O(D)$
on this scale.

For the other labels use the radius $r$
with
$
                       r<=abs(t_i-b)<2r
$
or use $r=r_0$ if $abs(t_i-b)>=r_0$.
The estimate involving $E_D$ on page
nineteen has error at most $e_r+o(delta)$.
But on the real axis
$
                    f(t_i)<=exp(-kappa K_1 n(e_r+D)).
$
At $z$ the growth in (27) costs at most
$(C_2+1)n D/4$ in the log. The error
$exp(-c' n)$ from $P$ is smaller than
$f(t_i)$ by (27). Combining the bounds
proves (28).

For a near label we have
$
           abs(g(t_i+z))<=2 g(t_i) exp(C' n abs(z))
                             quad (abs(z)<=D/4),            quad (29)
$
with fixed $C'$. This follows for $p_n$
from the gradient control on page
eighteen, integrating the log modulus
on the segment. For $P$ it follows from
(27) and the same approximation.

All the bounds above are valid no matter
how many extra labels there are, since
only tube labels have been used at this
stage. The extra labels will be suppressed
in the harmonic lift by the factors at
$c_l$ in (21).

#pagebreak()
= The surviving labels

Set
$
 cal(K)={Y:(b,Y,exp(H(b))) in K}, quad
                      W=max_("tube" i) w_i g(t_i).
$
The first set is nonempty and compact.
We claim
$
                  frac(log W,n)=A+pi rho D+o(delta) .        quad (30)
$
The upper bound follows from page
nineteen for the near labels, using
$P(t)<=2$ there, and from (28) otherwise.

For each $Y in cal(K)$ we can take labels
with $Y_i->Y$ and
$
             abs(t_i-b)=o(delta), quad
                  frac(log w_i,n)=H(b)+o(delta).
$
Indeed make the Hausdorff error on page
four $o(delta)$, using $exp(H(b))>0$.
Then $v(t_i)=v(b)+o(delta)$ by
differentiability, so (22) and (10) give
the desired lower bound before including
$P$. These labels satisfy
$
                        P(t_i)>=exp(-o(R)).
$
For $f_0$ this uses
$sum_r q_r/r=o(n)$ and
$log(1+x^2)<=2 abs(x)$, and for the
last factor use $abs(t_i-b)/delta->0$.
This proves (30), and each such sequence
of labels has
$
                        frac(w_i g(t_i),W)>=exp(-o(R)).      quad (31)
$

Here we take $n$ sufficiently large at
each stage so that in particular $R/log n$
and $D log n$ tend to infinity. All errors
specified by taking $n$ large after $M,D$
can be met simultaneously on the original
subsequence with the limits on page four.

#pagebreak()
= The count on the final scale

For each fixed $A'>=1$ retain the near
labels with
$
                   frac(w_i g(t_i),W)>=exp(-A' R).           quad (32)
$
For large $n$ they satisfy
$
                          abs(t_i-b)<=L_(A') delta
$
for fixed $L_(A')$. Indeed page nineteen
and (30) bound the ratio before including
$P$ by $exp(o(R))$ for the near labels.
The final factor of $f$ in $P$ is at
most
$
                       (frac(C_1,1+L_(A')^2))^q
$
outside this interval. Take $L_(A')$
large enough depending on $a$ and $A'$.
By (22), (30), continuity at $b$ and
$P<=2$, any limit of retained triples
has $t=b$ and $log s>=H(b)$. Thus their
transverse positions approach $cal(K)$,
in the sense that the maximum distance
to this set tends to zero.

At threshold $A'=1$ the count of retained
labels is at most
$
                              C' R .                        quad (33)
$
Indeed $xi$ has finite upper linear density
at $b$. For the fixed $delta$ at each stage,
weak convergence on the closed interval
$[b-L_1 delta,b+L_1 delta]$ gives (33) as
soon as $n$ is large enough. We add this
single requirement to the selection on
page twenty-three. We need no count bound
for any larger threshold.

Conversely (31) supplies labels retained
at threshold one near every point of
$cal(K)$, with no exponential loss on
the scale $R$. This uses the full Hausdorff
limit, independently of the weak count
limit.

#pagebreak()
= Cutting the derivative list

There is one more scale in transferring
these estimates to the #at. Put
$
                 J=floor(n D/8), quad
            v_(i,j)=frac(w_i g^((j))(t_i),W (B n)^j)
$
for tube labels and $0<=j<=m_0$, where
$B$ is a sufficiently large fixed constant.
Use zero for larger indices.
Write $v_i$ for the vector with indices
$0,...,J$. We use Euclidean norms and
the corresponding matrix norm.

Through $j<=2J$ we have
$
   abs(v_(i,j))&<=2^(-j) v_(i,0) quad "on near labels", \
   abs(v_(i,j))&<=2^(-j) exp(-D n) quad "otherwise".           quad (34)
$
Use (28) to (30) and Cauchy's derivative
estimate at radius $j/n<=D/4$ for
$j>0$, with $j!<=j^j$. For the entire
extended list the crude coefficient
bound of page twenty-one gives
$
                          abs(v_(i,j))<=exp(C' n)
$
with fixed $C'$ by (30).

In particular the $v_i$ are uniformly
bounded and
$
                   norm(v_i)<=2 v_(i,0)
$
on the near list. At each threshold
$A'$ in (32), discarded vectors have norm
$O(exp(-A' R))$ since $D/delta->infinity$.
These are the bounds needed in the
planar pole argument.

We next establish the corresponding
transverse moment bound. This will
require both ranges of the derivative
estimates, as $J=o(n)$.

#pagebreak()
= The varying angular cutoff

Use the shift matrix $S$ of the #at on
$0,...,J$, so that $(S v)_j=v_(j+1)$
with zero at the end, and let $T=B^2 S^2$.
Write $Y_±=Y_1±ii Y_2$ and
$
 U_(l)^±(Y)=Y_±^l sum_(h>=0)
           frac(l! (-T/4)^h norm(Y)^(2h),h! (l+h)!).
$
We claim for some fixed $c_*,c_1>0$
$
  norm(sum_("tube" i) U_(l)^±(Y_i) v_i)<=exp(-c_1 n D)
                             quad (0<=l<=c_* n D).          quad (35)
$
We include the details of the cutoff.

For $0<=j<=J$ use the harmonic polynomial
from page fourteen of the #at,
$
 H_(j,l)(t,X)=frac((n X_±)^l,(B n)^j)
    sum_(h>=0) frac(l! (-1/4)^h norm(X)^(2h),h! (l+h)!)
                     g^((j+2h))(t).
$
It is harmonic because applying the
transverse Laplacian to the summand of
index $h>=1$ cancels the second axial
derivative in index $h-1$.

The degree is at most $m_0-j+l<=eta n$.
Its minimum degree in each shifted system
$(t-c_a,X)$ is at least
$k_a-j+l>=beta_* n/2$ for large $n$,
using (21) and $J=o(n)$. These systems
include the unshifted one. The coefficient
sum in each is at most $n^l exp(O(n))$,
as in that proof. Indeed the bounded
translations preserve an exponential
bound for $g$, the derivatives cost at
most $m_0$ apiece and the extra powers
$m_0^(2h)$ are summed against
$O(1)^h/(h!)^2$.

#pagebreak()
= Testing before truncation

Estimate (9) of the #at bounds the
weighted sum of each homogeneous harmonic
part of positive degree $k$ by
$
                    (2 k+1) 2^(k/2) M_k
$
times its supremum on the unit sphere.
Thus by (4) and $l=o(n)$,
$
            abs(sum_i w_i H_(j,l)(a_i))<=exp(-c' n log n)
$
with $c'>0$ fixed. The extras may be
removed at the same type of cost by the
shifted minimum degrees for labels close
to the corresponding centers, and by the
tiny weight for the others. We may also
divide by $W$ by (30).

On tube labels use $X_i=Y_i/n$ to get
$
  frac(w_i H_(j,l)(a_i),W)
    =(Y_i)_±^l sum_(h>=0)
       frac(l! (-B^2/4)^h norm(Y_i)^(2h),h! (l+h)!)
                                      v_(i,j+2h).
$
Keeping $j+2h<=J$ gives coordinate $j$
in (35). For $J<j+2h<=2J$ bound the
discarded part per label by
$
        C^l 2^(-J) sum_(h>=0) frac((B C/2)^(2h),(h!)^2)
$
using (34). This is at most $exp(-c' n D)$
for small enough fixed $c_*>0$.

Finally $j+2h>2J$ implies $h>J/2$. The
factorial tail against the crude bound
on page twenty-five costs at most
$
                  exp(O(n)-c' n D log(n D)).
$
This is smaller than $exp(-n)$ eventually
by $D log n->infinity$. The labels and
vector coordinates only cost polynomial
factors. We have proved (35).

#pagebreak()
= Return to the transverse plane

We detail how to use pages sixteen through
twenty-five of the #at with (35). On the
complex plane use its matrix fundamental
solution for $Delta+T$,
$
   G(z)=frac(1,2 pi) sum_(h>=0)
     frac((-T/4)^h abs(z)^(2 h),(h!)^2)
                 (log abs(z)-sum_(j=1)^h 1/j).
$
Let $U(z)=sum_("tube" i) G(z-Y_i)v_i$
and $F=(U,partial_z U)$, identifying
$Y_i$ also with its complex position.
These are new uses of $G,F$.

For $4C<=abs(z)<=5C$, the expansions
on pages sixteen and seventeen there
are uniform since $norm(T)<=B^2$ and
$B$ is fixed. They express the field by
the angular sums in (35) with matrix
coefficients of norm at most $C'(2C)^(-l)$.
The tail for $l>c_* n D$ costs at most
$exp(-c' n D)$ since each angular term
before this coefficient has norm at most
$C' n C^l$ by the factorials and bounded
vectors. Thus (35) gives
$
                 norm(F)<=exp(-c' n D)
                     quad (4C<=abs(z)<=5C).
$
In particular it gives rate exceeding
every fixed multiple of $R$ since
$D/delta->infinity$.

Keep just the labels of (32) in $F_(A')$.
On the annulus their field has norm at
most $exp(-A' R+o(R))$ by (34) and
$log n=o(R)$. On compact subsets of the
unbounded component of $CC without cal(K)$
their locations stay a fixed distance away.
The bounds there are $exp(o(R))$ for
$F_(A')$ and $exp(-R+o(R))$ for
$F_(A')-F_1$, as in (14) of that proof.

#pagebreak()
= A pole at contact

Pages nineteen through twenty-one of the
#at now apply literally to these fields.
On sufficiently small fixed disks a
continuous matrix within $1/10$ of the
identity makes each field meromorphic.
The bounds depend on $B$ but are uniform
in $J$. Continuing along a chain of disks
from the annulus to an exterior compact
set gives rate $c A'$ on scale $R$, with
$c>0$ depending on the compact set but
independent of $A'$. Choosing $A'$ large
therefore yields
$
                    norm(F_1)<=exp(-R+o(R))
$
on every such compact set.

Choose $Z$ in $cal(K)$ of maximal real
part. On a fixed small disk centered
there we have the scalar meromorphic
function of page twenty there for $F_1$.
Every pole has residue with real part
at least $4/5$ times the sum of the
$v_(i,0)$ there, by (34). A pole approaches
$Z$ with this real part at least $exp(-o(R))$
by (31). There are $O(R)$ poles by (33).
The function has modulus at most $exp(o(R))$
off disks of radius $n^(-3)$ around the
retained positions by the kernel bound
and $log n=o(R)$. On compact subsets of
the right half of the disk it has modulus
at most $exp(-R+o(R))$.

These are exactly the contradictory
hypotheses on pages twenty-two through
twenty-five of the #at. The logarithm
divided by $R$ has nonnegative maximum
in the limit on almost every centered
circle by integration of the residues.
The right half-disk bound would then
force an uncancelled atom of the negative
Laplacian at the center, impossible for
a limit bounded above.

This contradiction proves (1).

#pagebreak()
= Range of the argument

A direct example uses arbitrary axial
positions in $[-1,1]$ with transverse
coordinates bounded by $C/n$, keeping
the unit ball condition. Take one label
with $abs(t_i)>=1/4$ and $w_i>=exp(-n)$.
The remaining positive weights can be
chosen freely subject to normalization.
They can concentrate to arbitrary precision
and the axial positions may approach a
singular set at arbitrary rates. Any
number of these remaining labels can
also be replaced by the extra population
on page two.

The proof uses positivity twice. First
the integral over a rectangle bounds the
weight at every interior location. This
gives the regularity of the auxiliary
measure. Later the planar change of basis
preserves a common sector for residues
of the retained vectors.

The contact argument does not make the
original count regular. Instead it finds
a point of finite count density for a
modified weight, and polynomials realizing
that weight to sufficient accuracy on
the scales used in the pole estimate.
The existence of these scales gives
the little-oh estimates in (1), without
an explicit rate.

The proof still uses the transverse
width $C/n$ and the finite exponential
depth in (3). The extra population uses
fixed positive $gamma$ and only a bounded
number of centers. The result does not
cover arbitrary three-dimensional inverse
positions or signed weights.