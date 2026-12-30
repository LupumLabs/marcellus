#set document(title: "Exterior ball contacts and tilted harmonic moment tests")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let mp = link("maxwell-moment-pressure.typ")[moment pressure estimates]
#let pr = link("maxwell-pressure-rank.typ")[linear pressure theorem]
#let sp = link("maxwell-surface-pressure.typ")[surface criterion]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let supp = math.op("supp")
#let grad = math.nabla
#let tr = math.op("tr")
#let area = math.cal("H")
#let lift = math.cal("A")

= Harmonic moments at exterior balls

For at most $n$ points $a_i$ of the real
unit ball in dimension three let $w_i$ be
positive masses summing to one. Use the
harmonic moments
$
  M_k=sup_(z dot z=0,norm(z)=1)
              abs(sum_i w_i (z dot a_i)^k)
$
with complex bilinear products and Hermitian
norms. The goal is to find integers
$
            1<=k=o(n), quad M_k>=exp(-o(n)).               quad (1)
$

For example, (1) holds if the arrays tend
in Hausdorff distance to a solid cube and
every weight is at least $exp(-o(n))$,
uniformly. One can take any compact convex
body with nonempty interior. There is no
sampling rate, no spacing hypothesis and
no need for a positive limiting mass away
from zero.

We give an exterior ball criterion that
also allows arbitrarily many exponentially
small outliers. The limiting support of
the counting measure may be the entire
unit ball. We prove a local bound on the
number of labels required at a contact
and a rank theorem with nonlinear tilts.
These are paper results.

#pagebreak()
= Limits with depths

The alternative to (1) is that for some
fixed $0<eta<=1$ along a subsequence
$
            M_k<=exp(-eta n) quad (1<=k<=eta n).           quad (2)
$
Indeed if each fixed threshold eventually
allows a strict reverse inequality, choose
thresholds tending to zero slowly. In the
proof assume (2). Add a label at zero of
weight $-1$, writing $w_i$ also for this
weight. Pass to further subsequences with
limits
$
 lift &= lim {(a_i,abs(w_i)^(1/n))}, \
 nu &= lim frac(1,n) sum_i delta_(a_i).
$
Use Hausdorff convergence in the closed unit
ball times $[0,1]$ and weak convergence of
finite measures, respectively. These limits
always exist after passage. For $(a,d) in lift$
write $D=-log d$ for its depth, with
$D=infinity$ at $d=0$. Set
$
 K={a:(a,1) in lift}, quad
 Omega="unbounded component of " RR^3 without K .
$
Thus $0 in K$. The set $K$ records locations
of labels approaching them with absolute
weight $exp(-o(n))$ along the convergent
subsequence. All labels staying a fixed
positive distance from $K$ have exponentially
small absolute weights with a fixed positive
rate.

Neither $K$ nor $supp nu$ is assumed to
contain the other. A single label can enforce
a contact, whereas $nu$ measures the cost
of having enough labels nearby.

#pagebreak()
= The exterior ball criterion

Let $b in K$, $b!=0$. Suppose a ball
$B(c,R) subset.eq Omega$ has $b$ on its
boundary. Assume for some $delta>0$
$
    D>=delta max(0,R-norm(a-c))
                          quad ((a,d) in lift).            quad (3)
$
The center, radius and constant can all
depend on $b$.

*Theorem.* Under (2) every such point satisfies
$
             nu(B(b,s))>=c_b s                             quad (4)
$
for some $c_b>0$ and all sufficiently small
$s>0$. Consequently all these points form a
set of $sigma$-finite $area^1$ measure.

In particular, to prove (1) it suffices that
in every subsequential limit $lift$ there
is a set of such points of Hausdorff
dimension greater than one. For this
sufficiency test use the same negative label
when taking limits of the original data.

Every supporting plane of a convex body
gives exterior balls touching it at any
specified point of contact. If all positive labels
have limiting positions in the body and
the zero-depth set contains its boundary,
(3) holds there. When adding the balancing
label one must also allow zero. If zero lies
outside the body, omit at most the contact
zero and take small enough exterior balls
avoiding zero. The complement of a compact
convex body in three dimensions stays path
connected on removal of one extra point.

This proves the example on the first page.

#pagebreak()
= Dense arrays and outliers

For a more general class take a compact
convex body $C$ inside the unit ball and
a subset of $partial C$ of dimension greater
than one. Suppose every point of this subset
is approached by positive labels of weight
$exp(-o(n))$. Assume that for every positive
label
$
        -frac(log w_i,n)>=delta "dist"(a_i,C)-o(1)
$
uniformly for some fixed $delta>0$. Then
(1) follows. For a ball outside $C$, its
positive interior distance to the boundary
is at most the distance to $C$.
The restriction at the balancing label
is met by avoiding it as before.

For instance put a fixed positive fraction of
the labels on a mesh filling a small solid
cube centered at zero, with unnormalized
weights $exp(-sqrt(n))$. Put another
positive fraction on a mesh filling the
whole unit ball with weights $exp(-n)$.
Use asymptotically uniform meshes and put
weight one at one more label tending to
zero inside the cube. Normalize. Now

+ the limiting probability mass is at zero,
+ the limiting count support fills the ball,
+ the limiting linear pressure near zero
  is the support function of the cube.

The last function is piecewise linear with
Hessian zero almost everywhere. Thus its
rank alone in the #pr gives no contradiction.
The #sp also does not apply. In this example
every face gives the contradiction to (4).


#pagebreak()
= A local test at positive depth

We state the analytic version of the test.
Write
$
                U_(n)(x)=sum_i frac(w_i,norm(x-a_i)).
$
Fix a nonnegative smooth radial mollifier
supported in the unit ball with integral
one. Let $V_n$ be $U_n$ mollified at radius
$n^(-8)$. Each term agrees with the original
outside that radius by harmonicity. All
derivatives of any fixed order are bounded
by a fixed power of $n$ uniformly in $x$.
This follows by scaling the mollification
of $1/norm(x)$ and using total absolute
mass two.

Let $b!=0$ be the position of $(b,d_b) in lift$
with finite depth $h=-log d_b$. A test
function $g$ is real and $C^4$ on an open
set containing the compact support of a
smooth cutoff $chi$, equal to one near $b$.
Require
$
   g(b)=h, quad g(a)<=D
       quad ((a,d) in lift, a in supp chi),                quad (5)
$
and
$
   e^(n g)(abs(V_n)+norm(grad V_n))<=exp(-epsilon n)
                   quad "on " supp(grad chi)               quad (6)
$
for some $epsilon>0$ and all large $n$.
Here $supp chi$ is a closed set. The strict
saving in (6) can come from negativity of
$g$ alone, or from exterior estimates proved
below. In particular there will be no
hypothesis about a small potential in the
examples.

#pagebreak()
= Curvature and two count estimates

Require $grad g!=0$ on $supp chi$. In the
curved case put $e=grad g/norm(grad g)$
and $T=grad^2 g$ pointwise and assume there
$
             T[e,e]>max(0,-lambda_(min)(T)).               quad (7)
$
The matrix can be indefinite.
We also allow an affine test, with no
curvature requirement. A test shall mean
one of these two cases with (5) and (6).

*Local theorem.* Under (2) the following hold.

+ At a contact $b$ with a curved test,
  $
          limsup_(s arrow.b 0) frac(nu(B(b,s)),s^2)>0.     quad (8)
  $
+ If two tests at the same point have
  distinct gradients there, (4) holds.
  Either or both tests may be affine.
  The two cutoff functions may differ.

In particular all nonzero contacts with
curved tests together form a set of
$sigma$-finite $area^2$ measure, and the
contacts with two distinct gradients
form a set of $sigma$-finite $area^1$
measure. Indeed for each integer $j>=1$
consider points having arbitrarily small
balls with measure at least $1/j$ times
the corresponding power of their radius.
Use the fivefold covering lemma at any
upper bound on radii. The sum of the powers
of the disjoint radii is at most $j nu(RR^3)$.

An array can have repeated labels and equal
projected locations. The nonzero condition
keeps the negative label outside a small
neighborhood of the contact.

#pagebreak()
= From infinity to the inner cutoff

We first justify (6) in the exterior ball
criterion. On every compact subset of
$Omega$ there is a $gamma>0$ such that
$
            abs(V_n)+norm(grad V_n)<=exp(-gamma n).         quad (9)
$
Here and below estimates in $n$ hold
eventually along the chosen subsequence.

For clarity, start with the unmollified
potential outside radius two. The degree
zero term of the multipole expansion
cancels. The degree $k$ zonal coefficient
in direction $u$ is the average of
$
           sum_i w_i ((u+ii v) dot a_i)^k
$
over the unit $v$ perpendicular to the real
unit $u$. Indeed each averaged polynomial
is harmonic, axially symmetric and one at
$u$, giving the normalized zonal harmonic
in the Newton expansion. Thus through
$floor(eta n)$ these coefficients for
$k>=1$ have modulus at most
$2^(k/2) exp(-eta n)$. For higher orders
use total absolute mass two and
$abs((u+ii v) dot a_i)<=1$. Summing with
the inverse radius factors gives a fixed
positive exponential rate.

To reach any compact set in $Omega$, use
finite chains of open balls joined to
this exterior region. Keep the closures of
their threefold dilations disjoint from
$K$. For example follow compact paths in
$Omega$ with sufficiently small balls of
fixed radius and steps shorter than that
radius, and use a finite cover of the
target by smaller balls.

#pagebreak()
= Exterior continuation

Retain labels in a sufficiently small fixed
neighborhood of $K$ to make the remaining
potential harmonic on all these enlarged
balls. The deleted terms have exponentially
small total mass, so at the initial exterior
balls the exponential estimate persists.

On harmonic balls propagate an exponential
bound at radius $r$ to radius $2r$ using
a bounded estimate at radius $3r$. For
example the mean square on concentric
spheres is a sum of even powers of the
radius with nonnegative coefficients, by
orthogonality of homogeneous harmonics.
Use log convexity in log radius at $5r/2$
and interior estimates. The crude bounds
follow by positive distance of the retained
labels from the enlarged balls. Every finite
chain therefore retains a positive rate,
also for the gradient on smaller balls.
Mollification does not affect the retained
terms there and the deleted mollified terms
are still exponentially small including
first derivatives. This proves (9).

For the ball in (3) let
$
              g(x)=alpha (frac(1,norm(x-c))-frac(1,R))
$
with $alpha>0$ sufficiently small. Use a
cutoff vanishing up to distance $R/4$ from
$c$, one from $R/2$ through $2R$, vanishing
beyond $3R$, with transitions only between
these ranges. The inner transition satisfies
(6) by (9) for small $alpha$, and on the
outer transition $g$ is strictly negative.
Condition (5) follows by $4 alpha/R^2<=delta$.
The radial Hessian eigenvalue is twice the
absolute value of either negative tangential
eigenvalue, so (7) holds. Two choices of
$alpha$ give (4) by the local theorem.

#pagebreak()
= A weighted estimate

We now prove the local theorem. First,
for either type of test,
$
          norm(e^(n g) chi V_n)_2<=exp(o(n)).              quad (10)
$
Indeed
$
          norm(e^(n g) Delta(chi V_n))_2<=exp(o(n)).
$
Terms containing derivatives of $chi$ are
controlled by (6). The Laplacian of $V_n$
is the mollified mass distribution times
$-4pi$. On $supp chi$, each contributing
label gives at most a polynomial times
$
               exp(n g(x)) abs(w_i)<=exp(o(n)).
$
This last estimate is uniform by compactness.
A subsequential violation of it would give
a limiting position in $supp chi$ since
$norm(x-a_i)<=n^(-8)$, and a limiting lift
of positive second coordinate violating (5).

For the implication to (10), take $f=chi V_n$,
$u=e^(n g) f$. On real functions write
$
 e^(n g) Delta f &=(S+A)u, \
 S &=Delta+n^2 norm(grad g)^2, \
 A &=-2n grad g dot grad -n Delta g .
$
Here $S$ is symmetric and $A$ skew under
integration by parts. In the affine case
they commute. Then
$norm((S+A)u)_2>=norm(A u)_2$
controls $n norm(u)_2$ up to a constant
by the one-dimensional Poincaré inequality
along the fixed gradient, since the support
is bounded.

#pagebreak()
= The commutator for indefinite curvature

In the curved case write $v=grad g$. By
integration by parts
$
  2 ⟨ S u,A u ⟩
    &=4 n integral T[grad u,grad u]
                 +4 n^3 integral T[v,v]u^2 \
    &quad -n integral (Delta^2 g) u^2 .
$
For example the terms from $Delta$ in
$[S,A]$ are $-4n "div"(T grad u)$ and
$-n (Delta^2 g)u$. The multiplication
term of $S$ contributes $4 n^3 T[v,v] u$.

Choose a smooth function $l$ with
$
      max(0,-lambda_(min)(T)) < l < T[e,e]
$
on $supp chi$ by the uniform gap in (7)
and smooth approximation. The square of
$S u+2n l u$ yields
$
 norm(S u)_2^2
 &>= -4n ⟨ S u,l u ⟩-4n^2 norm(l u)_2^2 \
 &>= 4n integral l norm(grad u)^2
       -4n^3 integral l norm(v)^2 u^2 \
 &quad -C n^2 norm(u)_2^2 ,
$
where the differentiated coefficient term
is $-2n integral (Delta l) u^2$.
Adding gives
$
       norm((S+A)u)_2^2>= c n^3 norm(u)_2^2
$
for some $c>0$ and all sufficiently large
$n$. Indeed $T+l I$ is positive definite
and $T[v,v]-l norm(v)^2$ is bounded below
by a positive constant on the support.
This proves (10).


#pagebreak()
= Choice of a real center

Use one curved test or two tests as
appropriate. Write $g_*$ for the test or
the maximum of the two near $b$. In the
second case denote the two gradients
there by $P_1,P_2$. Take two points of the
segment joining $P_1,P_2$ of different
norms. This is possible since squared norm
on a nonconstant segment is strictly convex.
Write these points as
$
              p e + d, quad p e - d, quad norm(e)=1
$
with $p>0$. In particular $e dot d!=0$.
Here $d$ is a vector used only in the local
argument. In the single case use
$p e=grad g(b)$ with $p>0$.

Fix a small scale $s>0$ and put
$
 x_s=b+s e, quad Y_i=frac(a_i-x_s,s), quad D_i=norm(Y_i).
$
Here $D_i$ denotes scaled distance, distinct
from the limiting depth $D$. Work on a
common neighborhood of both tests with
cutoffs one. On bounded sets of $y$,
Taylor expansion at $b$ gives, respectively,
$
 g_(*)(b+s y)
  &=h+p s e dot y + frac(s^2,2) T[y,y]+O(s^3),        quad (11) \
 g_(*)(b+s y)
  &>=h+p s e dot y + s abs(d dot y)-C s^2.            quad (12)
$
In (11) $T$ denotes the Hessian at $b$.
For (12), the maximum of two linear forms
dominates their convex combinations.

By (5), delete all labels with $D_i<1/4$
at total cost in absolute mass at most
$exp(-n(h+p s/2))$. Indeed their limiting
depths are at least $h+3p s/4-O(s^2)$
by either estimate. Take $n$ large for each
fixed $s$.

#pagebreak()
= A projected transform

Write $U$ for the unmollified potential of
the retained labels. At points $x$ near
$b$ at distance at least $n^(-4)$ from
all retained labels we have
$
   abs(U(x))+norm(grad U(x))
        <=exp(-n(min(g_(*)(x),h+p s/2)-o(1))).              quad (13)
$
Indeed on the ball of radius $n^(-5)$
about $x$, subtracting the deleted mollified
terms leaves exactly $U$. The bound (10)
for each test controls its own weighted
norm of $V_n$. The deleted terms are
bounded by a polynomial times their
total mass. Apply harmonic interior
estimates on this small ball, using that
the test functions vary by $O(n^(-5))$.
All $o(1)$ in the rest of the proof tend
to zero as $n$ grows at each fixed $s$.

For a unit vector $v$ perpendicular to $e$,
choose a unit normal $u$ to their plane.
Put, for retained labels,
$
 B_i=frac(Y_i,D_i^2), quad z_i=(e+ii v) dot B_i, quad
 G_(v)(z)=sum_i frac(w_i,D_i (z-z_i)).
$
The Kelvin transform at $x_s$ is
$
 W(B)=frac(s,norm(B)) U(x_s+frac(s B,norm(B)^2))
          =sum_i frac(w_i,D_i norm(B-B_i)).
$
Thus for $B=e Re z+v Im z+u w$ and $z$ off
the projected locations,
$
  G_(v)(z)=-frac(1,2) integral_RR
                    (e-ii v) dot grad W(B) dif w.          quad (14)
$
For each term integrate
$(abs(z-z_i)^2+(w-u dot B_i)^2)^(-3/2)$
to get $2/abs(z-z_i)^2$.

#pagebreak()
= Real bounds on complex circles

Take $1/16<=r<=1/8$ and $abs(z+1)=r$.
For now suppose $abs(z-z_i)>=n^(-2)$
for every retained label. Along the line
in (14) write
$
 y=e+frac(B,norm(B)^2), quad
 y_0=e+frac(e Re z+v Im z,abs(z)^2), quad
 L(z)=1+Re(1/z).
$
In particular $e dot y_0=L(z)$,
$abs(L(z))<=1/7$. Set
$
               a=frac(abs(w),sqrt(1+w^2)).
$
Uniformly on these circles we have
$
 e dot y-L(z)&=frac(-Re z dot w^2,
                     abs(z)^2(abs(z)^2+w^2))>=c a^2, \
 norm(y-y_0)&<= C a .                                    quad (15)
$
All $y$ stay bounded. The corresponding
points $b+s y$ satisfy the clearance in
(13). In scaled coordinates their distances
from retained poles are
$
                  D_i frac(norm(B-B_i),norm(B)).
$
This is at least $c n^(-2)$ for $norm(B)<=8$
and at least $1/8$ otherwise, since $D_i>=1/4$.
The fixed factor $s$ is harmless.

The derivative in (14) costs at most a fixed
multiple of the bound in (13) times
$(1+w^2)^(-1)$ by the formula for $W$.
Thus a lower bound for the rate on the
whole fiber is also a lower bound for the
rate in $abs(G_(v)(z))$, with an $o(1)$ loss.

#pagebreak()
= What the fibers retain

In the single case, (11) and (15) give
$
 min(g_(*)(b+s y),h+p s/2)
 >=h+p s L(z)+frac(s^2,2) T[y_0,y_0]-C s^3.               quad (16)
$
Indeed the gain $c p s a^2$ absorbs errors
$O(s^2 a)$ up to $O(s^3)$. The cutoff
$h+p s/2$ exceeds the right side for
small $s$.

In the double case we have for some $c_1>0$
$
 min(g_(*)(b+s y),h+p s/2)
 >=h+p s L(z)+c_1 s abs(d dot y_0)^2-C s^2 .              quad (17)
$
Indeed in (12) the sum
$c p a^2 + abs(d dot y)$
dominates a fixed positive multiple of
$abs(d dot y_0)^2$ by (15) and boundedness.
Take $c_1$ small so the cutoff still applies.

In either case the circle average of $L$
is zero. In the orthonormal basis $e,v$,
the coordinates of $y_0$ are the real and
negative imaginary parts of $1+1/z$.
On $z=-1+r exp(ii t)$ we have
$
                 1+1/z=-sum_(j>=1) r^j exp(ii j t).
$
The two coordinates therefore have mean
zero, covariance zero and common mean square
$r^2/(2(1-r^2))$. Consequently

+ in (16) the quadratic mean term uses
  $T[e,e]+T[v,v]>0$ by (7),
+ in (17) it uses
  $(d dot e)^2+(d dot v)^2>0$.

These inequalities have uniform positive
margins in $v$ and $r$.

#pagebreak()
= The holomorphic estimate

Let $j=2$ for (16) and $j=1$ for (17).
Form a polynomial
$
                  Q(z)=product_(D_i<=2) frac(z-z_i,8)
$
using retained labels. Then $Q G_v$ is
holomorphic on $abs(z+1)<=1/8$.
Indeed all other projected locations have
modulus less than $1/2$. The polynomial
has modulus at most one there since
$abs(z_i)<=4$.

For each $v$ select a radius $r$ as on
page thirteen with the required clearance
$n^(-2)$. The forbidden intervals have total
length at most $2(n+1)n^(-2)$. Equations
(13) to (17) bound $log abs(Q G_v)$
from above on the circle by $-n$ times
the right side of (16) or (17), up to
$o(n)$, uniformly over the choices.

Use the Poisson integral of this upper
bound, by subharmonicity. At $-1$ the
constant term in the rate is $h$ and the
remaining mean has a gain of at least
$c s^j$ by the preceding calculation,
taking $s$ sufficiently small first.
At $abs(z+1)<=r/2$ the Poisson kernel
differs from its central value by
$O(abs(z+1))$ with uniform constants.
The nonconstant part of the rate is $O(s)$.

Thus for fixed $c_2,c_3>0$, decreasing
them if necessary, we have
$
          abs(Q G_v)<=exp(-n(h+c_2 s^j))                   quad (18)
$
on $abs(z+1)<=rho=c_3 s^(j-1)$, with
$rho<=1/32$. This holds for all sufficiently
large $n$ at every sufficiently small fixed
$s$, uniformly for all $v$.


#pagebreak()
= A contour through the projected cluster

Take a circle centered at $-1$ of radius
$t in [rho/2,rho]$. For almost every $t$,
the minimum modulus of $Q$ on the circle
has negative logarithm at most
$
        sum_(D_i<=2) log frac(8,abs(t-abs(z_i+1))).
$
For each term the average over $t$ is at
most
$
              log frac(C,max(rho,abs(z_i+1))).
$
For $abs(z_i+1)>=2rho$ this is immediate.
Otherwise scale $t$ by $rho$ and use uniform
integrability of the translated logarithm
on $[1/2,1]$ for translations in $[0,2]$.

For the double case $rho$ is a constant.
For the single case we also average over
the unit circle of $v$ perpendicular to $e$.
For both cases the resulting cost per
factor is at most
$
              log frac(C,max(rho,norm(a_i-b)/s)).           quad (19)
$
To check this, put $Y=Y_i$ and $B=Y/norm(Y)^2$.
Then
$
   z_i+1=(e+ii v) dot (B+e), quad
   norm(B+e)=frac(norm(Y+e),norm(Y)).
$
In particular the last norm is at least
$norm(a_i-b)/(2s)$. For a nonzero vector
$B+e$ either its longitudinal component or
its perpendicular component has norm at
least half its norm. In the second case
projection onto $v$ costs at most the
mean negative log of the absolute cosine
in addition to a fixed constant. The bound
using $rho$ always holds separately. This
also covers $B+e=0$.

#pagebreak()
= Positive residues

Choose $v,t$ with the total cost bounded by
the sum of (19), increasing $C$ if necessary,
and no projected location on the circle.
The actual labels realizing $(b,d_b)$
include one of absolute mass
$exp(-n(h+o(1)))$ with position tending
to $b$. It is positive since $b!=0$.
At each fixed $s$ its distance $D_i$ tends
to one and its projection tends uniformly
in $v$ to $-1$. Thus it survives and occurs
inside this circle.

Every pole of $G_v$ inside has positive
residue. Only labels with $D_i<=2$ can
occur there and the negative label is
excluded for sufficiently small $s$. Even
coincident residues add. Integrate $G_v$
around the circle divided by $2 pi ii$.
The integral is at least $exp(-n(h+o(1)))$
by this one label. Using (18) on the contour
and dividing by $Q$ therefore gives
$
 c_2 s^j <= frac(1,n) sum_(D_i<=2)
       log frac(C,max(rho,norm(a_i-b)/s))+o(1).
$
All these labels lie in the closed ball of
radius $3s$ at $b$. Increase $C$ so every
summand is positive on that ball and use
the original count, including deletions.
Passing to the weak limit gives
$
 c_2 s^j <= integral_(overline(B)(b,3s))
       log frac(C,max(rho,norm(a-b)/s)) dif nu(a).         quad (20)
$
Indeed the integrand extended by zero
outside this closed ball is bounded and
upper semicontinuous at each fixed $s$.

#pagebreak()
= Resolving the two scales

In the double case $j=1$ and $rho$ is fixed.
The right side in (20) is bounded by
$C' nu(B(b,4s))$, proving (4).

In the single case $j=2$ and $rho=c_3 s$.
The right side is at most
$
 C' nu(B(b,4s)) + integral_0^s frac(nu(B(b,t)),t) dif t .
$
This follows by integration in the radius
of the positive part of the log of
$s/norm(a-b)$, even allowing an infinite
bound. If (8) failed we would have
$nu(B(b,t))=o(t^2)$ and the whole expression
would be $o(s^2)$. This contradicts (20).

It matters that the log loss is integrated
in (19). Replacing the denominator by
$rho$ everywhere would give a factor of
order $log(1/s)$, which a zero upper
quadratic density need not pay.

This completes the local theorem and the
exterior ball criterion. The limiting steps
never ask for uniform convergence of the
arrays on shrinking neighborhoods. They
also require no lower spacing estimates
for the projected poles.

== A further consequence

The local theorem controls contacts for a
continuum of tests with the *same* limiting
count measure. In the remaining argument
we use this fact for an independent
restriction on tilted pressures.

#pagebreak()
= Nonlinear tilts

Let $G$ be real $C^4$ on a neighborhood
of the closed ball of radius three at zero.
Define on real $p$
$
       H(p)=max_((a,d) in lift) (p dot a+G(a)-D).
$
The function is convex and one-Lipschitz.
The maximum exists by upper semicontinuity
and the balancing label makes it finite.

Consider the open set of $p$ where
$g(x)=p dot x+G(x)-H(p)$
has nonzero gradient and satisfies (7)
throughout that closed ball, and
$
          max_(2<=norm(x)<=3) g(x)<gamma,                 quad (21)
$
where $gamma>0$ is a common rate in (9)
for the closed annulus. One can use any
smaller positive rate. Choose a cutoff
one through radius two and zero beyond
radius three. Every nonzero maximizing
position is then a curved contact by (5),
(6), (21), since the gradients of $g$
are those of $p dot x+G(x)$.

*Rank theorem.* Under (2) the Alexandrov
Hessian of $H$ has rank at most one almost
everywhere on this open set.

This means the matrix of the second order
expansion at points where it exists, with
no assertion about singular distributional
derivatives. The #pr concerns linear tilts
and includes a version using only small
null exponential sums. The present proof
uses the Newton potential of the signed
list under (2).

#pagebreak()
= Two-dimensional sections

Suppose the rank is at least two on a set
of positive three-dimensional measure.
We work at points of second order expansion,
which exist almost everywhere by Alexandrov's
theorem. Write the gradient there as $b(p)$
and the matrix as $A(p)$. The gradient
equals the unique maximizing position,
since every maximizer is a subgradient.
For any subgradient $b'$ at $p'$ we have
$
        b'=b(p)+A(p)(p'-p)+o(norm(p'-p)).                 quad (22)
$
Indeed set $r=norm(p'-p)$ and compare
subgradient inequalities at $p'$ with the
expansion at $p$, using steps
$plus.minus epsilon r$ in coordinate
directions from $p'$. For each coordinate
the error is $O_(p)(epsilon r)+o_(p)(r)/epsilon$
at fixed $epsilon$. Now let $epsilon$
decrease.

Since $A(p)$ is positive semidefinite,
one coordinate two-plane has positive
definite compression at each point in
question. By a countable choice of plane,
uniform lower and upper bounds, scales
in (22), and small cubes, we obtain a
measurable set of positive volume and a
fixed two-plane such that on every parallel
section of the set the map
$
                            p mapsto b(p)
$
is bi-Lipschitz. In detail take the error
in (22) less than half the lower bound
on the compression times the displacement,
and keep each cube diameter below the
resulting scale. Then project the difference
of gradients to that plane for the lower
bound and use a common matrix norm bound
for the upper bound.

#pagebreak()
= Disjoint images

All selections on the preceding page
can be made measurably. The derivatives
and expansion bounds can be tested using
differences on a countable dense set of
increments by continuity. For (22) one
can equivalently choose uniform bounds
and scales in the quadratic expansion and
fix the small step parameter there first.
Take a compact subset of positive volume.

By Fubini, uncountably many distinct parallel
sections have positive planar area. Their
images have positive $area^2$ measure by
the bi-Lipschitz property. Remove zero from
these images. Each remainder lies in the
common set of curved contacts, which has
$sigma$-finite $area^2$ measure by (8).

A point appearing in two distinct sections
has two tests with different gradients
$p+grad G(b)$. Such positions form a set
of $area^2$ measure zero by (4).
We can take a common Borel null set
containing all of them. The compact images
with this set and zero removed are therefore
pairwise disjoint measurable sets of positive
measure inside a $sigma$-finite measure
space. There can only be countably many,
a contradiction proving the rank theorem.

This argument does not require that one
can choose maximizing positions continuously
through a change of maximizer. Repeated
labels with the same limiting position
cause no problem either.


#pagebreak()
= An explicit rank obstruction

Return to the two meshes on page four,
taking $C=[-r,r]^3$ with $0<r<1/4$.
The limiting zero-depth set is $C$ and
all other lifted positions outside it
have depth one. Choose $beta>0$ small
and write $x=(t,y)$ with two transverse
coordinates. Take
$
  G(x)=beta (frac(t^2,100)-frac(norm(y)^2,400)), quad
  p=(p_1,p') ,
$
where
$
       abs(p_1-beta)<beta/10, quad norm(p')<beta r/400.
$
The Hessian of $G$ has eigenvalues
$beta/50,-beta/200,-beta/200$.
On the ball of radius three, the axial
component of $p+grad G$ exceeds $0.8 beta$
and its transverse norm is below $0.1 beta$.
Thus (7) holds since the squared axial
component of the normalized gradient
exceeds $2/5$. Condition (21) holds for
sufficiently small $beta$, and positions of
depth one cannot maximize.

The optimizer in the cube has
$t=r$, $y=200 p'/beta$, so
$
         H(p)=p_1 r+frac(beta r^2,100)
                        +frac(100 norm(p')^2,beta).
$
Its Hessian has rank two throughout this
open set, which again rules out (2).
The negative curvature allows a family of
winners on a flat face whose interior no
linear tilt can select uniquely.

#pagebreak()
= Consequences and limits

For positive exterior labels of the #sl,
take its inverse positions and normalize
the weights $q_i/d_i$ to have sum one.
The centers and scales there may vary with
$n$. When the original sum is at least
$exp(-o(n log n))$, conclusion (1) supplies
the required moment at precision
$E=epsilon n log(n+2)$ for any fixed
$epsilon>0$. The complex chart and branch
conditions remain separate.

The criterion uses (3) only for the
specified exterior contacts. It is automatic
for a finite set of limiting depths, since
zero-depth positions avoid the open ball.
In general, very small positive depths
approaching zero faster than the distance
into every available ball can defeat this
test. The local theorem still gives a
condition at positive depths, without a
lower bound on the other depths apart from
(5).

Even with all depths zero, a closed set
can have many exterior ball contacts close
together without a lower bound on the
radii of those balls. The constants in (4)
are pointwise. The argument does not show
that the accessible contacts always have
dimension greater than one. It also leaves
the case in which all zero-depth positions
tend to the origin. Other sufficient tests
are given by the #mp.

Thus this provides additional classes for
the harmonic moment input. It leaves the
unrestricted exponent gap for counts of
real equilibria open.
