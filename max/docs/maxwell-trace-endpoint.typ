#set document(title: "The endpoint for positive residues and planar logarithms")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let tr = link("maxwell-trace-pressure.typ")[trace estimate]
#let tp = link("maxwell-thin-pressure.typ")[thin count theorem]
#let eps = math.epsilon
#let ii = math.upright("i")
#let Re = math.op("Re")
#let arg = math.op("arg")
#let dist = math.op("dist")

= The dimension one endpoint

The #tr excludes negative Laplacian mass
on planar sets of Hausdorff dimension
below one. The functions there arise as
limits of normalized logarithms of
meromorphic functions with positive
residues in the observation disk.

Here we show that the threshold is sharp
for that planar step. The whole local
limiting pole count can survive as negative
mass, be carried by a set of dimension
one and length zero, and give no mass to
any rectifiable curve. Its upper linear
density can be infinite and its lower
linear density zero almost everywhere.

The example also separates two entropy
estimates. The signed sum of the mass
times the log of the linear density stays
bounded on small meshes. The positive
terms alone have unbounded sum.

We prove a quadrature result along the
way. For every analytic Jordan curve
around zero, small displacements of
$n$ nodes permit *positive* weights
matching the analytic moments at zero
through degree $n-1$. This works for
all sufficiently large $n$ on the given
curve.

These are paper results for the planar
model. Moment cancellation in one complex
coordinate does not give the simultaneous
null moment cancellation in three real
dimensions needed to obstruct the full
application.

#pagebreak()
= The example

We use the hypotheses on page twenty-three
of the #tp. There are functions $F_n$ with
simple poles of positive residue near the
closed disk $abs(z)<=1/8$, including a pole
at zero. A further negative residue is
outside the disk. There is a clearing
polynomial $Q_n$ of the prescribed form,
and
$
 abs(F_n Q_n)<=exp(C n) quad (abs(z)<=0.12).
$
The residue at zero is at least $exp(-C n)$.

*Theorem.* One can arrange that $n^(-1)
log abs(F_n)$ converge locally in $L^1$ on
$abs(z)<0.08$ to a function $u$ with
$
           -frac(Delta u,2 pi)=mu!=0 ,
$
where $mu$ is also the limit there of the
pole counts divided by $n$. For $mu$-almost
every $x$, as $r arrow.b 0$,
$
 frac(log mu(B(x,r)),log r) &-> 1, \
 limsup frac(mu(B(x,r)),r)&=infinity, quad
 liminf frac(mu(B(x,r)),r)=0.                               quad (1)
$
We obtain the length and rectifiability
conclusions of page one. For dyadic
squares $P$ of side $eps arrow.b 0$ we have
$
 abs(sum_P mu(P) log frac(mu(P),eps))&<=C, \
 sum_P mu(P) log^+ frac(mu(P),eps)&>=c sqrt(log(1/eps)).    quad (2)
$
Use half-open squares and omit zero terms.

The positive residues are $n^(-1+o(1))$
and all pole separations are at least
$n^(-1-o(1))$, uniformly.

#pagebreak()
= Positive quadrature on an analytic curve

Let $Gamma$ be an analytic Jordan curve
with nonvanishing tangent, bounding a
domain $D$ containing zero. Let $Phi$
map the exterior conformally onto the
exterior of the unit circle, preserving
infinity. The parametrization
$
                gamma(theta)=Phi^(-1)(exp(ii theta))
$
runs counterclockwise. Use any fixed
normalization for the rotation.

*Quadrature lemma.* For all sufficiently
large integers $n$ there are nodes $a_j$
and real weights $w_j$ with
$
 sum_j w_j p(a_j)=p(0) quad ("degree " p<=n-1),             quad (3)
$
for complex polynomials $p$. We have
$c/n<=w_j<=C/n$ and $abs(a_i-a_j)>=c/n$
for $i!=j$. The $n$ nodes are each within
$C exp(-c n)$ of $gamma(theta_j)$ where
$
           theta_j=2 pi j/n+O(1/n), quad 0<=j<n .
$
All constants here may depend on the
curve. The small displacements in the
lemma are allowed on either side.

Let $Psi$ map $D$ conformally to the unit
disk with $Psi(0)=0$. We use the standard
Riemann mapping theorem, the boundary
homeomorphism for Jordan domains and
Schwarz reflection. In particular both
maps and their inverses extend conformally
across the boundary. In local coordinates
straightening the analytic arcs one can
reflect the maps and their inverses, which
remain inverse by uniqueness. Compactness
gives a common collar of extension.

#pagebreak()
= A phase with positive derivatives

Use the nonvanishing holomorphic function
$
                        S(z)=frac(Psi(z),z Psi'(z))
$
near the closed interior, with $S(0)=1$.
Choose $W$ holomorphic and nonvanishing
near the closed exterior, including infinity,
with $abs(W)=abs(S)$ on $Gamma$. Indeed
expand $log abs(S(gamma(theta)))$ in its
exponentially converging Fourier series
by real analyticity. Keep the constant
term and twice the negative frequencies,
replace $exp(ii theta)$ by $Phi(z)$ and
exponentiate. The real part before
exponentiation is the desired log on
the boundary.

In the collar put
$
                   A_n=W Phi^n-S .
$
On $Gamma$ write $W/S=exp(ii beta(theta))$
with periodic real $beta$, since both
functions have winding zero. Also write
$Psi(gamma(theta))=exp(ii chi(theta))$
with $chi'>0$. For large $n$ there are
$n$ distinct zeros $b_j=gamma(theta_j)$
on the curve given by
$
                   n theta_j+beta(theta_j)=2 pi j .
$
They have the positions claimed on page
three and mutual distances at least $c/n$
by the derivative bounds and the regular
simple parametrization.

At each zero we have
$
           b_j A'_(n)(b_j)=frac(n+beta'(theta_j),chi'(theta_j)).  quad (4)
$
Indeed differentiate $S(exp(ii(n theta+beta))-1)$
on the curve. At the zero use
$Psi'(b_j) gamma'(theta_j)=ii chi'(theta_j) Psi(b_j)$.
Thus (4) is positive and comparable to
$n$, with no phase error.

#pagebreak()
= A polynomial with nearly the same zeros

Write $Gamma_t$ for $abs(Phi)=exp(t)$
in the collar. Choose $delta>0$ small
enough for all preceding extensions on
$abs(t)<=3 delta$, with zero inside
$Gamma_(-3 delta)$.

Let $B_n$ be the polynomial part at infinity
of $W Phi^n$. It has degree $n$. Outside
$Gamma_(-delta)$, including on that curve,
$
                      B_n=W Phi^n+O(exp(-2 delta n)).
$
Indeed the decaying Laurent part is given
up to sign by the Cauchy integral on
$Gamma_(-2 delta)$, with the boundary
values of $W Phi^n$ there. In particular
$B_(n)(0)=O(exp(-delta n))$ by the maximum
principle inside $Gamma_(-delta)$.

For $N=floor(n/2)$ take $T_N$ the polynomial
part of $Phi^N$ with the same estimate.
Use the polynomial of degree at most
$N-1$
$
 P_(n)(z)=frac(1,2 pi ii) integral_(Gamma_(2 delta))
 frac(S(w),w-z) frac(T_(N)(w)-T_(N)(z),T_(N)(w)) dif w .
$
Inside and on $Gamma_delta$ it approximates
$S$ with error $O(exp(-delta N))$. This
follows from Cauchy's formula since
$abs(T_N)>=c exp(2 delta N)$ on the contour
and $abs(T_N)<=C exp(delta N)$ on the
smaller closed region by the maximum
principle.

Consequently $D_n=B_n-P_n$ has degree $n$,
$
 D_(n)(0)=-1+O(exp(-c n)), quad D_n=A_n+O(exp(-c n))
$
in the second estimate on a fixed smaller
collar. There we also have exponential
accuracy for the first derivative by
shrinking the collar.

#pagebreak()
= Provisional weights

Within distance $1/n$ of $Gamma$ we have
$abs(A''_(n))<=C n^2$ by differentiation,
since $abs(Phi)^n$ stays bounded there.
Thus on a circle of radius $exp(-c' n)$
about each $b_j$, with $0<c'<c$ small,
the linear term of $A_n$ at its zero
dominates the Taylor remainder and the
approximation error on page five.
Rouché's theorem gives a simple zero $z_j$
of $D_n$ in each such circle. These
exhaust its zeros and
$
   z_j D'_(n)(z_j)=b_j A'_(n)(b_j)+O(exp(-c'' n))
$
for some $c''>0$, by the derivative
bounds. In the rest of the lemma we write
$c$ for positive constants which may
decrease from one estimate to the next.

Take the Lagrange weights at zero
$
                 lambda_j=frac(-D_(n)(0),z_j D'_(n)(z_j)).
$
By interpolation
$
            sum_j lambda_j p(z_j)=p(0)
                        quad ("degree " p<=n-1).
$
With $w_j=Re lambda_j$, formula (4) gives
$
    frac(c,n)<=w_j<=frac(C,n), quad
           abs(lambda_j-w_j)<=C exp(-c n) .                 quad (5)
$
In particular the real weights sum to
one. We must still arrange *exact*
quadrature with them. We move the nodes
using an interpolation estimate adapted
to their derivatives.

#pagebreak()
= Conditioning the correction

Use the Lagrange polynomials and their
antiderivatives
$
         L_(j)(z)=frac(D_(n)(z),(z-z_j)D'_(n)(z_j)), quad
         R_(j)(z)=integral_0^z L_(j)(w) dif w .
$
These have the bounds
$
   abs(L_(j)(z))<=C quad "inside and on " Gamma_(1/n), \
   abs(L'_(j)(z))<=C n quad "within distance " c_0/n
                                  " of " Gamma, \
               abs(R_(j)(z_i))<=C .                           quad (6)
$
Indeed $D_n$ is bounded on $Gamma_(1/n)$
by page five. That curve stays at distance
at least $c/n$ from the $z_j$ by the
conformal collar and the small displacements.
Use $abs(D'_(n)(z_j))>=c n$ and the maximum
principle for $L_j$. Cauchy's derivative
estimate gives the next bound for sufficiently
small $c_0>0$. For the last bound integrate
on paths of bounded length, using a fixed
path to the boundary in the closed interior,
a boundary arc and a short straight segment.

To correct the nodes solve in displacements
$h_i$ the equations
$
  sum_i w_i (R_(j)(z_i+h_i)-R_(j)(z_i))
             =sum_i (lambda_i-w_i)R_(j)(z_i).                 quad (7)
$
The right side has size $O(exp(-c n))$
by (5) and (6). The left side has diagonal
linear part $w_j h_j$, since
$L_(j)(z_i)=delta_(i j)$.

#pagebreak()
= Exactness after displacement

On the closed ball $norm(h)_infinity<=r$,
$r<=c_0/(2n)$, the nonlinear remainder
on the left of (7) has Lipschitz constant
$C n r$ in the maximum norm. Indeed on
each segment within this ball the
derivative of the $i$-th summand with
its linear term removed has modulus at
most $C n r w_i$ by (6). Sum the weights.

Move this remainder to the right and
divide by $w_j$. The resulting map has
Lipschitz constant at most $C n^2 r$ and
value at zero of size at most
$C n exp(-c n)$. With $r=exp(-c n/2)$ the
map is a contraction of the ball into
itself for large $n$. Thus (7) has a
solution with exponentially small
displacements.

Put $a_i=z_i+h_i$. By (7) the two functionals
$
        p mapsto sum_i w_i p(a_i), quad
        p mapsto sum_i lambda_i p(z_i)
$
agree on all $R_j$, and also on constants.
They therefore agree on polynomials through
degree $n$, since the $L_j$ span those
through degree $n-1$. We need just the
agreement through degree $n-1$, where
the second functional is evaluation at
zero. This proves (3) and the lemma.

In particular for
$D(z)=product_i (z-a_i)$ we have
$
       sum_i frac(w_i,z-a_i)-frac(1,z)
                         =frac(-D(0),z D(z)).               quad (8)
$
Indeed the left side has order at most
$O(abs(z)^(-n-1))$ at infinity by (3),
so multiplication by $z D(z)$ gives a
constant, determined at zero.

#pagebreak()
= A limiting curve

We construct analytic curves approaching
a Jordan curve with the required distribution
of angles. Use
$
        P(z)=z^2+c_*, quad c_*=1/100.
$
On the closed unit disk solve
$
                   H(t)=sqrt(H(t^2)-c_* t^2)
$
with the square root near one. Indeed on
the closed ball $norm(H-1)_infinity<=0.04$
of continuous functions analytic inside,
the operation on the right maps the ball
into itself and contracts with factor
$0.52$. The argument of the root is within
$0.05$ of one, giving both estimates by
the derivative bound. The fixed point
has $H(0)=1$.

The function $H$ is Hölder with exponent
$alpha=4/5$ on the circle. Iterate from
the constant one. Each step multiplies
the preceding Hölder seminorm by at most
$0.52 dot 2^alpha<1$ and adds a bounded
term by the same derivative estimate.
Pass to the uniform limit.

For $abs(z)>=1$ put $f(z)=z H(1/z)$.
Then
$
             f(-z)=-f(z), quad P(f(z))=f(z^2).             quad (9)
$
The function has no zeros there and is
one-to-one near infinity. In the open
exterior, equality at two points would
imply equality at the iterated squares
by (9). These are eventually equal by
injectivity near infinity, hence equal at
the start since opposite points have
different values. Thus $f$ is conformal
in the open exterior.

#pagebreak()
= Angles and expansion

On the unit circle $f$ is also injective.
Indeed distinct angles under doubling
eventually have circular separation at
least a quarter turn, when closeness of
$f$ to the identity precludes equality.
No circle value can be an open exterior
value since their forward orbits under
$P$ are bounded and unbounded respectively.

Write $t$ in turns modulo one with uniform
probability $dif t$, and put
$
   T(t)&=2 t mod 1, quad x(t)=f(exp(2 pi ii t)), \
   Gamma&=x(RR \/ ZZ), quad omega=x_* dif t .
$
Thus $Gamma$ is a Jordan curve, and
$Gamma(r)=f({z:abs(z)=r})$ for $r>1$ are
analytic Jordan curves converging to it.
Each encloses zero by winding number
using closeness to the circle. For these
analytic curves exterior angles are given
by $f(r exp(2 pi ii t))$, since $f$ on
$abs(z)>r$ maps onto the exterior of
$Gamma(r)$ by injectivity, properness
there and behavior at infinity.

Use the expansion and its centered log
$
      D_(j)(t)&=product_(l=0)^(j-1) 2 abs(x(T^l t))
                            =2^j exp(S_(j)(t)), \
      S_(j)(t)&=sum_(l=0)^(j-1) A(T^l t), quad A(t)=log abs(x(t)).
$
Each successive factor of $D_j$ is in
$[1.9,2.1]$. The Hölder function $A$ has
mean zero by the mean value theorem for
$log abs(H)$, since $H(0)=1$. Also $A(0)!=0$,
since $x(0)$ is the real fixed point of
$P$ near one, strictly less than one.

#pagebreak()
= Uniform distortion

For a small fixed $tau>0$, if the circular
distance $d$ between $t$ and $t'$ satisfies
$
            tau 2^(-j-1)<d<=tau 2^(-j),
$
then
$
         frac(c,D_(j)(t))<=abs(x(t)-x(t'))<=frac(C,D_(j)(t)).       quad (10)
$
Indeed the distance between angles after
$j$ doublings is between $tau/2$ and $tau$.
At these separations the image distance
is bounded above and below by injectivity
and compactness. In going backwards divide
by
$
            abs(x(T^l t)+x(T^l t')) quad (0<=l<j)
$
by (9). These factors differ from the
corresponding ones in $D_(j)(t)$ in log by
at most $C(2^l d)^alpha$, by Hölder
continuity and small $tau$. The sum is
bounded. This proves (10).

In particular, uniformly in $t,j$,
$
              omega(B(x(t),frac(1,D_(j)(t)))) asymp 2^(-j).       quad (11)
$
For the lower bound take angles sufficiently
close, within $tau 2^(-j-K)$ for a fixed
large $K$. For the upper bound all distances
greater than $tau 2^(-j+K)$ are excluded
for large $j$ by (10), expansion and
compactness at separations above $tau$.
Changing the ball radius by any fixed
positive factor only changes the constants.

The oscillation of $log D_j$ on any binary
interval of length $2^(-j)$ is bounded
by a fixed constant, by summing the Hölder
bounds for $A$. The image of such an
interval containing $t$ has diameter
$O(frac(1,D_(j)(t)))$ by (10), allowing a fixed
shift of $j$ in that estimate.

#pagebreak()
= Fluctuations in the expansion

We prove that for some $c>0$ and all large
$j$, each sign satisfies
$
           "Prob"(plus.minus S_j>=c sqrt(j))>=c .            quad (12)
$
No limit theorem on the size of fluctuations
is needed.

For a function of angle put
$
         L g(t)=frac(g(t/2)+g((t+1)/2),2).
$
This averages over inverse images under
$T$ and $L(g compose T)=g$. The uniform
norm of $L^k A$ is $O(2^(-alpha k))$ by
the mean zero and the Riemann sum error
on intervals of length $2^(-k)$. Thus
$
          h=sum_(k>=1) L^k A, quad B=A+h-h compose T
$
are continuous, with $L B=0$ and
$B(0)=A(0)!=0$.

The variables $B(T^l t)$ are bounded
reverse martingale differences. Given
$T^(l+1)t$, their conditional mean is
zero by the two uniform inverse branches.
Read any finite sum from last to first.
By orthogonality the sum $R_j$ of the
first $j$ terms has
$
       bb(E) R_j^2=j integral B^2 dif t>=c j, quad
                     bb(E) R_j^4<=C j^2 .
$
For the fourth moment, on adding one term
to a partial sum, the cubic power of that
partial sum times the new term has zero
mean. The other increments cost at most
a constant times one plus the preceding
second moment in expectation. Sum over
the additions.

#pagebreak()
= Density of the angle measure

By Hölder's inequality
$
 bb(E) abs(R_j)>=frac((bb(E) R_j^2)^(3/2),
                          (bb(E) R_j^4)^(1/2))>=c sqrt(j).
$
The positive and negative parts have the
same mean. On each side discard values of
size below $c' sqrt(j)$ for sufficiently
small $c'$. Cauchy–Schwarz using the
second moment gives probability bounded
below for the remainder. Since $S_j-R_j$
is uniformly bounded by telescoping,
this proves (12).

Consequently $limsup S_j=+infinity$ and
$liminf S_j=-infinity$ almost surely.
Each event has positive probability by
(12) and is invariant under doubling by
boundedness of $A$. Use ergodicity of
the binary shift. The same ergodicity
gives $S_j/j ->0$ almost surely.

By (11), at radii $r=frac(1,D_(j)(t))$,
$
       frac(omega(B(x(t),r)),r) asymp exp(S_(j)(t)).
$
This proves both density oscillations
of (1) for $omega$. It also proves local
dimension one by $S_j/j ->0$, using the
bounded ratio of successive radii to pass
to all radii. Translations, fixed changes
of scale and restriction to an open set
preserve these conclusions at points in
that set.

In particular any Borel set of positive
$omega$-measure has Hausdorff dimension
at least one. For each $d<1$ some positive
mass subset has the bound $r^d$ on all
small ball masses with a common starting
radius, so a covering argument gives
dimension at least $d$.

#pagebreak()
= Length and rectifiable curves

The points of infinite upper linear density
form a set of zero one-dimensional Hausdorff
measure. Indeed for each $L$ and arbitrarily
small upper cutoff on radii, cover these
points by balls with $omega(B)>L r$.
Take disjoint balls whose fivefold enlargements
cover the set. The enlarged diameters
sum to at most $10/L$, giving the claim.
Thus $omega$ has a carrier of length zero
and dimension one by page thirteen.

For any nonconstant rectifiable curve
on a compact parameter interval let $nu$
be one-dimensional Hausdorff measure on
its image. It is finite. At each point
of the curve, every sufficiently small
ball of radius $r$ has $nu$-mass at least
$r$. Indeed distance to the center maps
the portion in the ball onto an interval
from zero up to $r$, by connectedness.
By measure differentiation, for
$omega$-almost every $x$ the ratio
$
            frac(nu(B(x,r)),omega(B(x,r)))
$
has a finite limit as $r arrow.b 0$.
This contradicts lower density zero for
$omega$ if that curve has positive
$omega$-mass. Singletons are also null by
(11). The result includes countable unions
of rectifiable curves.

The two density conclusions are both useful.
Infinite upper density gives concentration
on a set of length zero. Lower density zero
prevents concentration even on rectifiable
curves that might contain subsets of length
zero.

#pagebreak()
= Returning to positive residues

Fix $r_l arrow.b 1$ with $1<r_l<1.02$.
Apply the quadrature lemma to $Gamma(r_l)$
with angles as on page ten. We can take
$l=l(n) -> infinity$ so slowly that the
following all hold for large $n$.
For $0<=j<n$,
$
 n^(-1-1/l)&<=w_j<=n^(-1+1/l), \
 abs(a_i-a_j)&>=n^(-1-1/l) quad (i!=j), \
 max_j abs(a_j-f(r_l exp(2 pi ii j/n)))&<=1/l .
$
Indeed at fixed $l$ these hold eventually
by the bounds in the lemma and continuity
of the parametrization. Use increasing
starting indices and all intermediate $n$.

It follows that
$
     frac(1,n) sum_j delta_(a_j) -> omega, quad
                       a_0 -> x(0).
$
Here the convergence of $f$ up to the unit
circle is uniform on a closed collar.
Also $0.9<abs(a_j)<1.1$ for large $n$.

Choose a constant $1<s<1.2$ to be specified
below. Write $b_j=s(a_j-a_0)$ and take
$
      F_(n)(z)=sum_j frac(w_j,z-b_j)-frac(1,z+s a_0),
      quad Q_(n)(z)=product_j frac(z-b_j,8).
$
All $abs(b_j)<3$, and $b_0=0$. The unique
negative residue is well outside the
observation disk. On $abs(z)<=0.12$ the
product $F_n Q_n$ is uniformly bounded
by the displayed formula and positivity,
using $sum_j w_j=1$. This verifies all
the stated pole and clearing conditions.

#pagebreak()
= No loss of negative mass

Set $y=a_0+z/s$ and $D(y)=product_(j)(y-a_j)$.
From (8),
$
       F_(n)(z)=frac(-D(0),s y D(y)).
$
There are no finite zeros. The local
$L^1$ limit of $frac(log abs(F_n),n)$ is
$
     u(z)=integral (log abs(a)
            - log abs(x(0)+z/s-a)) dif omega(a).
$
Indeed the term $frac(log abs(s y),n)$ tends
uniformly to zero in the observation disk.
The other log with a moving singularity
converges by weak convergence and truncation,
since its local $L^1$ truncation error goes
to zero uniformly in the position of the
singularity.

It follows that
$
 mu= -frac(Delta u,2 pi)
   = (a mapsto s(a-x(0)))_* omega
$
on the open disk $abs(z)<0.08$, restricting
the pushforward to that disk. This is the
full limiting normalized count of poles
there. It is nonzero since every open
neighborhood of $x(0)$ has positive
$omega$-mass. This proves (1) and the
claims about length and curves.

It remains to check (2) for this restricted
measure. We make the choice of $s$ to
control boundary contributions to the
signed entropy. We will see that the
variation of the expansion in (12) gives
large positive terms even though the
signed estimate is uniform.

#pagebreak()
= Choosing a boundary and stopping intervals

Write
$
    b(t)=s(x(t)-x(0)), quad E={t:abs(b(t))<0.08}.
$
Choose $s$ so that for small $h>0$
$
       "Prob"(abs(abs(b(t))-0.08)<=h)<=C sqrt(h).           quad (13)
$
Indeed average over $s in (1,1.2)$.
At a fixed $t$ the length in $s$ is
$O(h)$, since when the test is possible
$abs(x(t)-x(0))$ is bounded away from zero.
Markov's inequality and Borel–Cantelli
over dyadic $h$ give the assertion with
the bound extended by monotonicity.
Now $mu=b_* (1_E dif t)$.

For $eps=2^(-m)$ partition the angle circle
using dyadic intervals in turns. Stop at
the first depth $k=k(t)$ such that
$
        inf_(t' in I_(k)(t)) D_(k)(t')>=1/eps ,
$
where $I_(k)(t)$ is the half-open interval
containing $t$ at that depth. Stop on a
whole interval at a time. The depth is
uniformly $O(m)$ by expansion. By bounded
distortion on the parent from page eleven,
and the bound on a single expansion factor,
$
                   1/eps<=D_(k)(t)<=C/eps.                   quad (14)
$
Each stopped interval has image under $b$
of diameter at most $C eps$ by page eleven,
and for every angle $t$
$
           mu(B(b(t),2 eps))<=C 2^(-k(t))                 quad (15)
$
by (11), (14) and the fixed scaling.

#pagebreak()
= Mean stopping depth

We claim
$
       integral_E k(t) log 2 dif t
                = abs(E) log(1/eps)+O(1).                  quad (16)
$
Here $abs(E)$ is angular probability.
Indeed by (14) it suffices to bound
$
 integral_E S_(k(t))(t) dif t
     =sum_(j>=0) integral_(E ∩ {k>j}) A(T^j t) dif t .
$
The event $k>j$ is a union of whole
depth-$j$ intervals, on each of which
$A(T^j t)$ has mean zero. Only intervals
intersecting both $E$ and its complement
can contribute. Their total length is
$O(2^(-alpha j/2))$ by (13) and the Hölder
bound on $b$. This proves the claim.

For the grid of the theorem write
$
              H=-sum_P mu(P) log mu(P).
$
Every point $b(t)$ lies in a square of
$mu$-mass at most $C 2^(-k(t))$ by (15).
Thus $H>=integral_E k(t) log 2 dif t-O(1)$.

For the other direction, a stopped interval
$I$ has $a_I=abs(I ∩ E)<=abs(I)$ and its
image meets only a bounded number of grid
squares. Recording both the interval and
the square therefore gives
$
    H<=sum_I a_I log(1/a_I)+O(1)
              <=integral_E k(t) log 2 dif t+O(1).
$
Indeed splitting a mass increases entropy
and the conditional entropy on each
interval is bounded. For the second step
use $a_I log(frac(abs(I),a_I))<=frac(abs(I),e)$.
With (16) this proves the signed bound
of (2) since $mu(CC)=abs(E)$, extending
$mu$ by zero outside the disk.

#pagebreak()
= The positive part diverges

Fix a binary interval with closure in $E$,
of depth $j_0$. On that interval with its
normalized probability, $T^(j_0)t$ is
uniform. By (12), for all large $m$,
a subset of angles in this interval of
absolute probability at least $c>0$ has
$
                    S_(m)(t)>=c sqrt(m),
$
allowing for the bounded initial $j_0$
terms. Take
$
            j=m-floor(c' sqrt(m))
$
with $c'>0$ sufficiently small. Dropping
the last $m-j$ factors of $D_(m)(t)$ leaves
$
              D_(j)(t)>=2^m
$
on the subset, since each dropped factor
is at most $2.1$.

Take all depth-$j$ intervals meeting this
subset. They lie in $E$, up to endpoints
which we can discard. Their images under
$b$ have diameter at most $C eps$ by page
eleven and hence meet at most a fixed
number $K$ of grid squares each. On each
such interval some grid square takes
angular mass at least $2^(-j)/K$ from
the interval. Consequently a set of total
mass at least $c/K$ maps into squares
$P$ with $mu(P)>=2^(-j)/K$. Indeed the
angle intervals are disjoint, even if
several use the same grid square.

For these squares
$
         log frac(mu(P),eps)>=(m-j) log 2-log K,
$
so the positive sum in (2) is at least
a constant times $sqrt(m)$. This proves
the theorem.

#pagebreak()
= What the example obstructs

Pages seventeen to nineteen give both
bounds in (2) for the same restricted
measure. Thus a signed estimate of this
kind alone cannot yield finite upper
linear density, even with the local
positive-residue compactness hypotheses
and with no loss of mass in the limiting
logarithmic Laplacian.

In particular the discard step for
dimension below one in the #tr cannot
be extended to carriers of length zero
or arbitrary carriers of dimension one
by only using these planar data. The
negative measure can even vanish on
all rectifiable curves while being
carried by a length-zero set.

Two restrictions on this conclusion
matter for the moment application.

+ The example concerns one projection.
  The quadrature identity (3) tests
  powers of a single complex coordinate.
  It puts no similar constraint on all
  complex null projections of the same
  real array.
+ The argument allows the negative pole
  outside the observation disk and makes
  no assertion of the simultaneous
  quantitative bounds at the other
  scales and tilts used in the #tp.

The example therefore leaves open a
stronger moment estimate from relationships
between the projected functions. It
gives no lower bound on the number of
physical equilibria.
