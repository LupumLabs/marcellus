#set document(title: "A scalar Coulomb level near a small distance")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let pd = link("maxwell-positive-dispersion.typ")[dispersion estimate]
#let pw = link("maxwell-pair-windings.typ")[pair winding theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let card = math.op("card")
#let avg = math.op("Avg")
#let grad = math.nabla

= A scalar level near a small distance

Consider a ball about a Coulomb site, with
exterior sites much farther away than the
radius of the ball. Near the complex null cone
of the central site, suppose the exterior
potential stays very close to one value.
We show how to control the signs of *all*
distance roots along such a motion, using
a single nonnegligible exterior multipole.

There are two reductions.

+ On the exact cone, the scalar level gives
  a polynomial curve to the required precision.
  We select one linear projection with controlled
  numbers of nearby roots in *every* fiber.
  We keep both values in a quadratic projection
  of the cone. This allows approximate contacts
  with no global choice of a nearby point on
  the cone.
+ For positive exterior charges we give a
  sufficient packing condition for the required
  multipole. It concerns the exterior sites
  after inversion and uses no individual lower
  strength bound.

The transport on an approximate curve uses the
#dp. These are local results on paper.
The chart must work throughout the motion.
A wall of this chart is a possible exit, and
there is no bound here on the number of returns.

#pagebreak()
= The exterior field

Use $n>=4$ distinct real sites $p_i in RR^3$ of
norm at most one. Take nonzero charges $q_i$
with $max_i abs(q_i)=1$. Let $A>=1$ and $delta>0$
be fixed. Write
$
              ell=log(n+2), quad E/ell -> infinity,
                           quad E<=n^A.
$
Take a site $p_j$, a scale $n^(-A)<=R<=1$, and
a nonempty list $S$ of exterior sites. Put
$
 d_i=norm(p_i-p_j)>= R, quad
 a_i=frac(R(p_i-p_j),d_i^2), quad c_i=frac(q_i,d_i)
                  quad (i in S).                            quad (1)
$
The $a_i$ lie in the real unit ball. The charges
can be complex. Use the bilinear dot product and
Hermitian norms, except for the maximum norms
specified later. Assume for some integers $m>=1$
$
 m=o(E/ell), quad
 sup_(z dot z=0, norm(z)=1)
     abs(sum_(i in S) c_i (a_i dot z)^m) >= exp(-o(E)).      quad (2)
$
This hypothesis includes its own scale of
normalization. The list can vary with $n$.

For complex positions $X$ put
$
 Q_i (X)=(X-p_i) dot (X-p_i), quad
                         r_i^2=Q_i (X)!=0 .
$
Write $V_S=sum_(i in S) q_i/r_i$. Fix a complex
number $V_*$ of modulus at most $n^(A+3)$.
For example, $V_*$ may be a physical potential.
Changing the fixed power in this bound costs
only a change of constants.

#pagebreak()
= Transport in a fixed chart

On a compact bordered Riemann surface let
$X$ and all $r_i$ be holomorphic, including
on a neighborhood of the boundary. Assume
throughout
$
 norm(X-p_j)<=R n^(-delta), quad
 abs(Q_j (X))<=e^(-10E), quad
                   abs(V_S-V_*)<=e^(-10E).                 quad (3)
$
For $i in S$ take the branch positive at $p_j$,
continued on the ball. For the other labels
allow arbitrary branches. Suppose at most
three of the $abs(r_i)$ are below $n^(-A)$
at any point, increasing $A$ if needed.
No further lower bound on the exceptional
moduli is required.

A packet prescribes an open half-plane through
zero for each $r_i$. Set $J=C sqrt(n) ell^(7/2)$
with a sufficiently large constant $C$ depending
on the fixed parameters.

*Theorem.* Given any input packet, for all
sufficiently large $n$ there is a continuous
function between zero and one on the surface,
subharmonic in the interior, with the following
properties.

+ At points in the input packet its value is at
  least $exp(-C sqrt(n) ell^(5/2))$.
+ Its positive set lies in a union of at most
  $e^J$ packets. The list can be common to
  all these surfaces at fixed data.

Consequently from any interior point in the
input packet the exit belongs to this list
with probability at least $exp(-C sqrt(n) ell^(5/2))$,
by submean.
It suffices to consider connected surfaces
with nonempty boundary.

The same function estimate holds on a
metrizable space with these data continuous,
testing subharmonicity on disks on which $X$
is holomorphic. This follows by the same
application of the #dp.

#pagebreak()
= How the chart can arise

The sites outside $S$ in (3) can include many
very weak charges close to $p_j$. For example,
assume
$
 abs(sum_i q_i/r_i-V_*)<=e^(-12E), quad
 abs(q_i)<=e^(-30E), quad
 abs(r_i)^2>=abs(q_i)n^(-C_1) quad (i in.not S).
$
Here the last two assumptions are for omitted
labels and $C_1$ is fixed. Then each omitted
term in the potential has modulus at most
$n^(C_1/2)e^(-15E)$. This proves the potential
bound in (3) for large $n$. There is no need
for a small omitted *force* at a near contact.

For the bounded field range of the #pa, choose
a strongest site as anchor one, take the
four-column margin including infinity at least
$n^(-A)$, and work where the ordinary complex
position $X$ is defined. The lower bounds on
the squared distances follow from (4) on page
four of that estimate. Indeed $r_i=r_1 v_i$
there and $abs(1/r_1)^2=abs(z dot z)$ in the
inversion coordinates, bounded by a fixed
power of $n$. The same argument and the
three-contact bound there ensure the required
exception count.

In the setting of the #pd one possible precision
is $E=epsilon n ell$ with fixed small $epsilon>0$.
Then (2) allows order $o(n)$. The assumptions
still require a separation of the exterior sites
from the ball, the stated branches and a
potential estimate on the whole motion.
The #pw uses a second small distance instead,
and gives a different bound on the exceptional
probability.

#pagebreak()
= Replacing the scalar function

Put
$
     r=16 R n^(-delta), quad u=(X-p_j)/r, quad kappa=r/R .
$
Use the coordinates $u=(u_1,u_2,w)$. Thus
$norm(u)<=1/16$ on the given motion. The
analytic function
$
   U(u)=sum_(i in S) c_i (1-2 kappa a_i dot u)^(-1/2)-V_*
$
uses the roots near one. It agrees with
$V_S-V_*$ on the cone $u dot u=0$. Indeed
the discarded term inside each parenthesis
is $frac(Q_j (X),d_i^2)$ on using the squared distance
instead. In (3) the resulting total error is
at most $n^C e^(-10E)$ since the arguments
are near one and $sum_i abs(c_i)<=n^(A+1)$.

Use the Taylor polynomial $P$ in total degree
through
$
           D=ceil(C_delta E/ell)
$
for a sufficiently large constant $C_delta$.
On the polydisk $norm(u)_infinity<=n^(delta/2)$
the series defining $U$ have arguments of size
$O(n^(-delta/2))$ after subtracting one.
The absolute binomial coefficients are at most
one. Hence $abs(P)<=n^C$ there with error at
most $e^(-30E)$ for large $n$. In particular
$
     abs(P(u))<=e^(-9E), quad
               abs(u dot u)<=e^(-9E)                       quad (4)
$
on the actual motion. All estimates with $n^C$
allow changing fixed exponents.

#pagebreak()
= A nonzero restriction to the cone

At a null unit vector $z$, the coefficient of
$s^m$ in $P(s z)$ is
$
   binom(2m,m) (kappa/2)^m
                            sum_(i in S) c_i (a_i dot z)^m .
$
The constant $V_*$ has no effect since $m>0$.
By (2) this coefficient has modulus at least
$e^(-o(E))$ for some $z$, because $m ell=o(E)$.
Thus $P$ attains modulus at least this large
on a null vector of norm at most one.

Define a polynomial $Q$ of degree at most $2D$
by
$
    Q(u_1,u_2)=P(u_1,u_2,w)P(u_1,u_2,-w),
               quad w^2=-u_1^2-u_2^2 .                     quad (5)
$
It is bounded by $n^C$ on the bidisk of radius
$n^(delta/3)$ by the preceding bounds. On the
motion (4) gives $abs(Q(u_1,u_2))<=e^(-4 E)$
for large $n$. To see this, one choice of the
exact square root in (5) is within $e^(-9 E/2)$
of the actual $w$, by factoring the difference
of squares. The first derivatives of $P$ on
the bounded polydisk cost at most $n^C$ by
Cauchy's formula. No continuous choice of the
nearer root has been made.

We also have
$
           sup_(abs(u_1),abs(u_2)<=4)
                      abs(Q(u_1,u_2))>=e^(-o(E)).           quad (6)
$
The next argument avoids a separation condition
on the maximizing point and its reflection.

#pagebreak()
= Taking the product

Parametrize the null cone by
$
       (u_1,u_2,w)=(s^2-t^2,ii(s^2+t^2),2s t) .
$
Every null vector of norm at most one occurs
with $abs(s),abs(t)<=1$. Indeed the two squares
are specified by the first two coordinates,
and the signs can give the last coordinate.
After substitution put $P_0 (s,t)=P(u_1,u_2,w)$.
Its sup norm on the unit bidisk is at least
$e^(-o(E))$ by the null-vector calculation.

For a nonzero polynomial $p$ of degree at most
$d$ in each variable, its average log modulus on
the unit torus is at least the logarithm of its
sup norm on the unit bidisk minus $2d log 2$.
In one variable use the factorization into linear
factors and
$
    avg_theta log abs(e^(ii theta)-z)=log max(1,abs(z)).
$
The loss per factor is at most $log 2$.
Apply this estimate successively, beginning at
a maximizing pair of points. The upper bound on
the logarithm is finite and the iterated lower
bound gives integrability. A zero slice in one
variable can occur only at finitely many values
of the other variable.

Use this for $P_0$ with $d=2D$. The product
$P_0 (s,t) P_0 (s,-t)$ has mean log modulus at least
$-o(E)$ since $D=o(E)$. It is the substitution
in $Q$ from (5). The first two coordinates have
modulus at most two on the unit torus. This
proves (6).

#pagebreak()
= Choosing a projection

There is a slope $alpha in [-1,1]$ such that
$
       P_* (y,t)=Q(y,t+alpha y)
$
satisfies
$
 inf_(abs(t)<=3) sup_(abs(y)<=4) abs(P_* (y,t))
                                   >= exp(-o(E)).           quad (7)
$
Here $t$ is the projection coordinate, independent
of the cone parametrization. The proof also gives
an explicit loss of $exp(C d)$ relative to the
supremum in (6), with $d=max(1,2D)$.

Consider $4d$ equally spaced slopes $alpha_j$
in the indicated interval. For each choose a
complex $t_j$ of modulus at most three minimizing
the line supremum on the left. Suppose all these
suprema are at most $T$. For real $x in [2,4]$
write $z_j=t_j+alpha_j x$. With uniform averaging
on that interval,
$
 avg_x log^+ frac(1,abs(z_i-z_j))
       <= C + log^+ frac(1,abs(alpha_i-alpha_j)) quad (i!=j).
$
Indeed after factoring out the slope difference,
one can replace the remaining complex translation
by its real part. The positive logarithmic
singularity has bounded integral. At each slope
the sum of the right sides over the others is
$O(d)$ by summing $log(4d/k)$.

Hence on a set of $x$ of measure at least one the
sum of the left integrands over all ordered pairs
is at most $C d^2$. At each such $x$ we can keep
$d+1$ nodes with individual sums at most $C' d$.
These nodes are distinct, with product of distances
from each one to the other retained nodes at least
$exp(-C' d)$.

#pagebreak()
= Uniform local degree

Lagrange interpolation in the second argument
at the retained nodes gives
$
             abs(Q(x,z))<=exp(C d) T quad (abs(z)<=4)
$
on the indicated set. For the first argument
choose $d+1$ points in that set with pairwise
separation at least $1/(4d)$. Successive choices
are possible by the length deleted. In increasing
order, the product of distances from point $k$,
indexed from zero, is at least
$(4d)^(-d) k! (d-k)! >= exp(-C d)$.
Interpolating again gives the same type of bound
on the bidisk in (6), proving (7).

By a sufficiently small change of slope we
can retain (7) with a factor two loss and avoid
the finitely many zeros of the nonzero top
homogeneous part of $Q$ on $(1,alpha)$. This
uses uniform continuity on the fixed closed
polydisks at each $n$. Write $p=P_*$ at the
new slope. Its leading coefficient $a$ in
$y$ is constant and nonzero. No lower bound
on $abs(a)$ is required. The constant polynomial
case cannot occur if there is an actual point,
by (6) and (4) with the comparison after (5).

On every fiber $abs(t)<=3$ the number of roots
$y_i$ of $p(y,t)=0$ in $abs(y)<=5$, with
multiplicities, is uniformly $o(E/ell)$. Indeed
center Jensen's formula at a point in (7) for
the new polynomial. Each root in the indicated
disk costs at least $c_delta ell$ on a circle of
radius $n^(delta/5)$, whereas the total is
at most $o(E)+C ell=o(E)$. A slight change of
the radius avoids any zeros on the circle.

#pagebreak()
= Both values in the fiber

Use the coordinates
$
       y=u_1, quad t=u_2-alpha u_1, quad w=u_3,
           quad q(y,t)=-y^2-(t+alpha y)^2.
$
On actual points $abs(y),abs(t),abs(w)<=1$ and
$
           abs(p(y,t))<=e^(-3E), quad
           abs(w^2-q(y,t))<=e^(-9E) .                       quad (8)
$
Take the model multiset in the two transverse
variables $(y,w)$ over $t$,
$
                 (y_i, plus.minus w_i),
             quad p(y_i,t)=0, quad w_i^2=q(y_i,t).
$
Include both copies even at a zero of $q$. These
are finite algebraic fibers with degree and
defining polynomial degrees bounded by $n^C$.
One may use the normalizations of the components,
with the generic multiplicities. The multiset at
every fiber then agrees with the displayed one
by continuity of polynomial roots with multiplicity.
The count in any closed ball of radius one centered
in the polydisk of radius three is at most
$M=o(E/ell)$, by the preceding section. Increase
$M$ to at least one.

The model point $(y_i,w_i)$ need not be the
closest one in the fiber. It can even have
large coordinates. We verify the two profile
bounds with the leading coefficient $a$ of
$p$ and the entire multiset. The maximum norm
is used in the transverse space.

#pagebreak()
= The logarithmic profile

For $0<=f<=4E$
define
$
 D_f=E+2 log abs(a)
  + sum_(i, plus.minus)
        log max(e^(-f),abs(y-y_i),abs(w minus.plus w_i)).   quad (9)
$
It is continuous and plurisubharmonic. Off the
branch values use the maximum of log moduli
and a constant. Across the exceptional fibers
one can use continuity and removability on
disks, or pull the disk back to split the
finite root lists and use the submean inequality.

On $abs(y),abs(t),abs(w)<=3$ each summand at
$f=0$ differs from $log max(1,abs(y_i))$ by a
bounded amount. This uses
$abs(w_i)<=C(1+abs(y_i))$. Thus
$
 D_0= E+2 avg_theta log abs(p(e^(ii theta),t))+O(D).
$
Indeed $log abs(a)+sum_i log max(1,abs(y_i))$
is the mean by the unit-circle formula on page
seven. This accounts for the factor two and
also allows large roots.

The mean in this display lies between $-o(E)$
and $o(E)$ by (7), the one-variable argument
on page seven with radius four for the sup norm,
and the polynomial upper bound on a bidisk of
radius $n^(delta/4)$ after the change of slope. The one-variable
loss is at most $2D log 5$.
This gives $E/2<=D_0<=2E$.

#pagebreak()
= The other end of the profile

At an actual point put $h_i=abs(y-y_i)$.
The product of the two maxima from (9)
for a given $i$ at $f=4E$ is at most
$
                 C(1+abs(y_i)) max(h_i,e^(-4E)).
$
Indeed each of the two vertical differences is
bounded by $C(1+abs(y_i))$, and their product
in modulus is at most
$
        abs(w^2-q(y,t))+abs(q(y,t)-q(y_i,t))
                 <= e^(-9E)+C h_i (1+abs(y_i)).
$
Use (8). The horizontal and cutoff terms also
give the claimed bound.

Summing the logarithms now gives
$
 D_(4E) <= E + O(D)
  &+ avg_theta log abs(p(e^(ii theta),t)) \
  &+ avg_theta log abs(p(y+e^(-4E)e^(ii theta),t)).
$
The first mean is at most $C ell$, and the last
is at most $-2E$ for large $n$ by (8) and the
Cauchy derivative bound $n^C$ on the smaller
polydisk. Consequently $D_(4E)<=0$. This uses
the whole pair of values in (9). No inverse gap
of the roots is involved.

#pagebreak()
= Applying distance priority

Use the #dp with precision $B=E$. Use a
fixed exponent in that theorem large enough
for all the polynomial bounds here, in particular
at least $2A$ for the exception count on squared
moduli. The local degree bound gives
$E/(M ell)-> infinity$.
The coordinates on the actual surface are
holomorphic in the stated chart. The tested
squares
$
         G_i=(p_j+r(y,t+alpha y,w)-p_i)
                 dot (p_j+r(y,t+alpha y,w)-p_i)
$
are polynomials of bounded degree with bounded
coefficients and first derivatives on the
enlarged chart. Here $r$ is the fixed spatial
scale, with scalar multiplication of a vector.
The actual squares are exactly $G_i$.
The lower bound outside at most three labels
is part of the hypotheses. The sector patterns
of the $G_i$ have polynomial cost at any fixed
sector resolution. They use linear tests on
real and imaginary parts of a fixed number of
monomials, hence an arrangement in fixed real
dimension.

Use the resulting sign tests with an angular
subdivision of the input packet if needed.
For each sector of the square, each of its
two roots has a specified narrow angular window.
On a half-plane of roots the choice can change
only on the ray of the square of its boundary.
Include these rays in the arrangement. Thus only
polynomially many input lists are needed, with
a constant number of extra angular choices per
exceptional label. At the output take half-planes
containing the supplied narrow windows, using
three choices per unrestricted label as
needed to cover the circle.

Take the maximum of the input tests. It remains
subharmonic by the submean property. The
polynomial factors in the list size are absorbed
by increasing $C$ in $J$. This proves the
fixed chart theorem.

#pagebreak()
= Moving the real origin

One can use the moment criterion at a real
point $x$ within $R n^(-delta)$ of $p_j$.
Replace $p_j$ by $x$ in (1), keeping $R$.
The new site distances are at least $R/2$.
We show that (2) there implies (2) at $p_j$,
possibly with a different order.

For a homogeneous harmonic polynomial $H_k$ of
degree $k>=1$ in three real variables, extended
to complex arguments, the supremum on the
complex unit ball is at most $C^k$ times its
supremum on null unit vectors. Indeed fix a
real unit vector $e$ and average $H_k (e+ii v)$
over the unit circle in its perpendicular plane.
Taylor expansion gives
$
 sum_(j=0)^(floor(k/2))
  frac((-1)^j,4^j (j!)^2)
                 (Delta_(e^perp))^j H_k (e) .
$
The coefficients follow by averaging a power of
a cosine. By harmonicity the planar Laplacian
can be replaced by minus the second derivative
along $e$. Every term becomes a nonnegative
multiple of $H_k (e)$ and the first is $H_k (e)$.
Since $e+ii v$ has norm $sqrt(2)$ and is null,
this bounds the real supremum. Polarization
of the polynomial on real arguments bounds its symmetric
multilinear form on real unit vectors by
$k^k/k!$ times that supremum, by the signed
sum formula. Expanding into real and imaginary
arguments gives the asserted complex bound.

#pagebreak()
= Comparison of Taylor orders

Consider the full exterior potential with its
specified analytic branches. Subtract its value
at $p_j$. On the complex ball of radius
$3 R n^(-delta)$ about $p_j$ the result has
supremum at least $e^(-o(E))$ by Cauchy's
estimate at $x$. Indeed use there a null unit
vector in the assumed criterion and restrict
to the line of radius $R n^(-delta)$ in that
direction. The factor lost in the coefficient
is at most $exp(O(m ell))$, as on page six.

At $p_j$ the Taylor series in units $R$ has
homogeneous harmonic parts $H_k$. The potential
is harmonic near that point, first on real
arguments and hence by analytic continuation.
The series is bounded by $n^C$ on a fixed
smaller ball in these units. Thus the term of
order $k$ on the tested ball has modulus at
most $n^C (C n^(-delta))^k$.

Let the lower bound on the supremum be $e^(-b)$
with $b>=0$ and $b=o(E)$. Truncate at order
$ceil(C'_delta (1+b/ell))=o(E/ell)$, taking
$C'_delta$ large enough that the tail is below
$e^(-b)/2$. Some positive order $k$ up to the
cutoff has a unit-ball supremum for $H_k$ at
least $e^(-o(E))$. The previous page gives
the same type of bound on a null unit vector.
On null vectors the order $k$ part is precisely
the moment in (2) multiplied by
$binom(2k,k)/2^k$. This proves the claim.

When using the packing test below at $x$, one
can use scale $R/2$ there to keep all inverse
sites in the unit ball. Changing the scale by
two costs only $exp(O(k))$ on the moment.

#pagebreak()
= A source of moments

We give a sufficient condition for (2) requiring
neither a lower bound on each exterior charge nor a
specified spherical distribution. In this section
all masses are positive.

*Proposition.* Take a real parameter $N -> infinity$. In each
array take a probability on finitely many points
$a_i$ of the closed real unit ball, with masses
$mu_i>0$. Suppose for some fixed $c_0>0$, $K>=1$,
$
 sum_(norm(a_i)>=c_0) mu_i >=c_0, quad
 sup_b card {i:norm(a_i-b)<=1/sqrt(N)} <= K.              quad (10)
$
Then for some positive integers $m=o(N)$,
$
 sup_(z dot z=0, norm(z)=1)
      abs(sum_i mu_i (a_i dot z)^m) >= exp(-o(N)).         quad (11)
$
The small quantities in (11) and in the order
can be taken uniform at fixed $c_0,K$. The number
of points does not occur in the assertion.

For (2) take $N=E/ell$ and positive exterior
charges, and set $mu_i=frac(c_i,sum_(j in S) c_j)$.
Require $sum_(j in S)c_j>=exp(-o(E))$, automatic
if the exterior includes a strongest charge.
A fixed positive share of this mass on an annulus
$R<=d_i<=C R$ gives the first hypothesis. For $E=epsilon n ell$
with fixed $epsilon>0$, bounded local counts at
scale $n^(-1/2)$ suffice for the second. This is
a condition on the *inverse* sites in (1).
The same proof works with $N->infinity$ smaller
than $E/ell$, if the correspondingly stronger
local count is available. One may also test at
the displaced origin of the preceding section,
using its own inverse sites and masses.

#pagebreak()
= Exponential tests on null vectors

It suffices to contradict the failure of (11)
on any subsequence for which, for some fixed small
$eta>0$, all the moments through $floor(eta N)$,
starting at order one, have the indicated
supremum at most $exp(-eta N)$. Indeed, applying
this for a sequence $eta arrow.r 0$ and increasing
the thresholds on $N$ proves the assertion.

Take a fixed $r>0$ small enough in terms of $eta$.
For every $z in CC^3$ with $z dot z=0$,
$norm(z)<=4r$, the assumptions give
$
          abs(sum_i mu_i exp(N z dot a_i)-1)
                                    <=exp(-eta N/2).        quad (12)
$
The terms through the cutoff contribute at most
$exp(-eta N+4 r N)$. For the remaining terms
use $k! >= (k/e)^k$ and $frac(4 e r,eta) <=e^(-2)$.

In contrast, for real $u$ define
$
 Z(u)=sum_i mu_i exp(N u dot a_i), quad
                 h(u)=frac(log Z(u),N).
$
On a real ball $B$ of fixed positive radius with
$r/2<=norm(u)<=r$ we have $h(u)>=c>0$, for large
$N$. Indeed partition the directions of the
$a_i$ into a bounded number of sets of small
angular diameter. Some piece of the mass in (10)
has mass bounded below. Use $u$ in a ball pointing
in those directions. Its radius and $c$ are
independent of the array.

The function $h$ is convex with gradient bounded
by one. Put
$
       p_i (u)=frac(mu_i exp(N u dot a_i),Z(u)), quad
                b(u)=sum_i p_i (u) a_i=nabla h(u).
$

#pagebreak()
= A well centered change of weights

Let $tau=2/sqrt(N)$. Select $u in B$ such that
$
 N sum_i p_i (u) norm(a_i-b(u))^2 <= C, \
 N (h((1 plus.minus tau)u)-h(u)
                minus.plus tau u dot b(u))<=C.             quad (13)
$
Here and below $C$ can depend on the fixed
parameters. To verify (13), the first left
side is $Delta h(u)$. Its integral on the ball
of radius $2r$ is bounded by the divergence
theorem. For either sign the second left side
is at most
$
        N tau^2 r^2 integral_0^1
                Delta h((1 plus.minus t tau)u) dif t
$
by the integral remainder and positivity of the
Hessian. After integration over $B$, each
dilation has bounded inverse Jacobian. Since all
three quantities are nonnegative, their sum is
bounded somewhere in $B$.

Fix this $u$ and write $p_i=p_i (u)$, $b=b(u)$.
At least half the mass of the $p_i$ lies within
$frac(C_1,sqrt(N))$ of $b$ by (13). This ball can be
covered by a bounded number of balls from (10).
Thus there is one index $*$ in the ball with
$p_* >=c'>0$. Define
$
      d'_i=sqrt(N) u dot (a_i-a_*), quad
      C_i=N Pi(a_i-a_*),
$
where $Pi$ is orthogonal projection to the
two-plane perpendicular to $u$, in any real
orthonormal coordinates there. Estimate (13)
gives
$
                 sum_i p_i e^(2 abs(d'_i))<=C_2 .           quad (14)
$
Indeed the two exponential sums centered at $b$
are exactly the exponentials of the last two
remainders in (13). Changing the center to
$a_*$ costs only a bounded factor.

#pagebreak()
= Looking in a transverse circle

Write $v(theta)=(cos theta,sin theta)$ in that
two-plane. With $-1<=t<=1$ apply (12) to the null
vector
$
       z=(1+t/sqrt(N))(u+ii norm(u) v(theta)).
$
Divide the exponential sum by $Z(u)$ and
remove the common factors from the shift
by $a_*$. Uniformly in $t,theta$ we obtain
$
 sum_i p_i exp(t d'_i)
      exp(ii (1+t/sqrt(N)) norm(u) v(theta) dot C_i)
                  = O(exp(-c N/2)).                       quad (15)
$
The change of the real exponent due to $a_*$
has absolute value at most $r sqrt(N)$.

Take a subsequence along which $norm(u)->r_0>0$.
Use the measures
$
                sum_i p_i delta_((d'_i,C_i))
$
on $RR times RR^2$, of total mass one. On each
compact set there are only boundedly many atoms
before taking limits. Indeed the underlying
$a_i$ lie within $O(1/sqrt(N))$ of $a_*$, with
constant depending on the compact set.
Thus after a further subsequence these measures
converge against continuous compactly supported
functions to a locally finite collection of
atoms of total mass at most one. For example,
one can use weak compactness on the one-point
compactification. A bound on the number of atoms
in a larger compact set passes to its interior by
testing in disjoint open neighborhoods. The limit
on the finite part has mass at least $c'$ at
$(0,0)$, and still satisfies (14) by truncation.

#pagebreak()
= Keeping the central atoms

Write $(d,C')$ for the atoms of the limiting
measure $sigma$. Then
$
       integral e^(t d) exp(ii r_0 v(theta) dot C')
                  dif sigma(d,C') = 0                     quad (16)
$
for all the same $t,theta$. To see this, first
integrate (15) against any smooth function of
$theta$. The tail at large $abs(d'_i)$ is uniformly
small by (14). For bounded $abs(d'_i)$ the angular
integrals tend uniformly to zero at large
$norm(C_i)$. Rotate to place the phase in the
first coordinate, delete short arcs around the
two stationary points of the cosine, then
integrate by parts on the remainder. The rotated
tests have uniform first derivative bounds.
We can therefore pass to the limit on compact
sets. This proves (16) by continuity in $theta$.

At fixed $theta$ the left side in (16) is analytic
in $t$ on $abs(Re t)<2$ by (14), so also vanishes
on the imaginary axis. Average on $t=ii s$,
$-T<=s<=T$, and let $T->infinity$. Dominated
convergence isolates exactly the atoms with $d=0$.
There are finitely many of these. In fact any
finite list of distinct such atoms has at most
$K$ members, since small enough neighborhoods of
the list can only come from sites within
$1/sqrt(N)$ of $a_*$ for large $N$. The list
includes the origin.

#pagebreak()
= Finite waves cannot vanish

We have obtained a nonempty finite list of
distinct vectors $(a,b) in RR^2$ with positive
weights, for which the weighted sum of
$
           exp(ii r_0 (a cos theta+b sin theta))
$
is zero on the circle. With $z=e^(ii theta)$
the summands are
$
 exp(A z+D/z), quad
 A=frac(ii r_0,2)(a-ii b), quad D=frac(ii r_0,2)(a+ii b).
$
Their sum is zero throughout the punctured plane
by analytic continuation. The coefficients $A$
are pairwise distinct. Along a ray on which
their real growth rates are distinct, divide
by the fastest exponential and take the limit
at infinity. Its weight would be zero.
This contradiction proves the proposition.

*Limits.* Local packing in (10) enters both in
finding the central atom and in isolating a
finite list on the circle. Cancellation on
one circle is possible for a continuous positive
measure. For example take the pushforward of
uniform probability on the unit sphere in
$RR^3$ to its first two coordinates. At real
frequency of length $s$, the Fourier transform
is the spherical average of $exp(ii s x_1)$,
equal to $sin(s)/s$. Dilation gives a zero on
any prescribed nonzero frequency circle.
This example concerns only the last step.
It gives no obstruction to a moment estimate
by a different argument.
