#set document(title: "Harmonic jets at several axes")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let deg = math.op("deg")
#let avg = math.op("avg")

= Testing one axis among several

Take at most $n$ positions $a_i$ in the
unit ball of real three-space with weights
$w_i$. Use the complex bilinear product
and Hermitian norm. For any sublist $T$
write
$
          M_(k)(T)=sup_(z dot z=0,norm(z)=1)
                    abs(sum_(i in T) w_i (z dot a_i)^k)
$
and use $M_k$ alone for the entire list.
We seek integers
$
                      1<=k=o(n), quad M_k>=exp(-o(n log n)).   quad (1)
$

The #ac treats positive masses in a tube
of radius $C/n$ about a line through zero.
Here we allow other tubes on different
lines whose directions can approach one
another. Their weights can even be signed.
We separate the test on a chosen line by
matching a list of transverse derivatives,
or jet, of a homogeneous harmonic polynomial.

We also prove a scalar consequence of the
contact argument. If relevant projections
approach a real interval, failure forces
an absolutely continuous part in their
limiting *count*, even if the collapse is
arbitrarily slow. This allows applications
to slabs. These are paper proofs.

#pagebreak()
= Geometry and normalization

Fix $A>=0$ and $zeta>0$. Use a unit vector
$e_0$ and $m$ other unit vectors $e_j$,
all real. The vectors and $m$ can vary with
$n$. For $1<=j<=m$ put
$
   theta_j=dist(e_j,RR e_0), quad
          n^(-A)<=theta_1<=dots<=theta_m<=1 .
$
Thus the angle condition concerns only
separation from the chosen axis. Other
axes can even repeat. Partition the labels
into a chosen list $T$ and the other
lists $T_j$, $1<=j<=m$. Require
$
   dist(a_i,RR e_0) &<= n^(-zeta) theta_1 quad (i in T), \
   dist(a_i,RR e_j) &<= n^(-zeta) theta_j quad (i in T_j).     quad (2)
$
When $m=0$ impose no condition in (2).

Take $w_i>0$ on $T$ with sum there one.
There are two ranges for the other lists,
whose weights may be complex.

+ *Bounded number.* The number $m$ is
  bounded independently of $n$, with
  $sum_(i in.not T) abs(w_i)<=exp(o(n log n))$.
+ *Growing number.* Take
  $
   L=1+frac(4(A+1),zeta), quad B=2L+7, \
     m<=frac(log log n,2 log B), quad
             sum_(i in.not T) abs(w_i)<=exp(O(n)).
  $

These conditions can be used after removing
any labels with total absolute weight
$<=exp(-gamma n log n)$ for fixed $gamma>0$.
Such labels have a negligible effect on (1)
since $abs(z dot a_i)<=1$ in the test.

#pagebreak()
= Two consequences for the chosen list

*Tube result.* In the bounded number
range assume $T$ satisfies page two of the
#ac on axis $e_0$. More explicitly, take
fixed $C,C'>0$ and $c,gamma>0$. In $T$
allow

+ a tube of radius $C/n$ around $RR e_0$,
+ points within $n^(-gamma)$ of any of
  a fixed finite number of moving centers
  $c_l e_0$ with $abs(c_l)<=1$,
+ points of weight at most $exp(-gamma n log n)$.

Require somewhere in $T$ that
$
            abs(e_0 dot a_i)>=c, quad w_i>=exp(-C' n).         quad (3)
$
Then (1) holds.

For example take $A<1$, $gamma>A$ and
$0<zeta<min(1-A,gamma-A)$. For large $n$
the width and center conditions already
give the first line of (2), apart from
negligible labels. For a rival axis at
a fixed positive angle its allowed tube
can thus have any fixed inverse power
width, by choosing $zeta$ small enough.
There is no gap condition between positions
on the same tube.

*Even power result.* In either range, if
all of $T$ is in the tube of radius $C/n$
and (3) holds with
$w_i>=exp(-o(n))$ in place of the displayed
weight lower bound, then (1) holds. This
also allows the growing number of axes.

#pagebreak()
= A consequence for slabs

*Slab result.* In either range take real
orthogonal unit vectors $u,v$, allowed
to vary with $n$. On $T$ put
$
             z_i=(u+ii v) dot a_i, quad t_i=Re z_i .
$
Suppose for each fixed $P>0$ we have
$
   max_(i in T, w_i>=exp(-P n)) abs(Im z_i)->0                quad (4)
$
with empty maximum zero. Require (3) with
$abs(t_i)$ in place of $abs(e_0 dot a_i)$.

If (1) fails, on some subsequence there is
a fixed $P>0$ such that a weak limit of
$
              frac(1,n) sum_(i in T, w_i>=exp(-P n))
                                         delta_(t_i)         quad (5)
$
has a nonzero absolutely continuous part
with respect to length on the line.
In particular (1) holds if all weak limits
of $frac(1,n) sum_(i in T) delta_(t_i)$
are singular. Indeed the full count limits
dominate the corresponding restricted
limits after further selection.

For $m=0$ there is no tube hypothesis
at all here. For example, $T$ can approach
a plane through zero in a slab of any
width tending to zero. It suffices to
have a singular limiting count along
one direction in the plane, assuming
that limit exists and some label satisfies
the indicated lower bounds in this direction.
Even a singular count with full support on
an interval is allowed. The weights can
have exponential variation.

With other axes one can take $u=e_0$
and $v$ any perpendicular unit vector.
Then (2) already implies (4) when $m>=1$.

#pagebreak()
= The separation estimate

Suppose (1) fails. As on page three of
the #ac, along a subsequence we can assume
for fixed $0<eta<=1$ that
$
              M_k<=exp(-eta n log n) quad (1<=k<=eta n).     quad (6)
$
We first show the following consequence
for each fixed $0<kappa<eta$, uniformly
in $kappa n<=k<=eta n$.

+ In the bounded number range
  $
                         M_(k)(T)<=exp(-c' n log n)            quad (7)
  $
  with $c'>0$ allowed to depend on
  $kappa,eta,A,zeta$ and the bound for $m$.
+ In the growing number range
  $
                         M_(k)(T)<=exp(-c' n sqrt(log n)) .    quad (8)
  $

For $m=0$ these follow immediately.
For the separation proof let $m>=1$.
Only (2), the sums of absolute weights
and (6) will be used. The signs on $T$
will matter in the applications.

Each homogeneous degree is treated on its
own. The main issue is controlling the
cost of matching jets on almost parallel
axes. We will use two coordinates for
null vectors and differential operators in
one variable to eliminate all the other
axes. At a chosen angular scale we can
track the coefficient losses from each
elimination. In particular only *earlier*
axes substantially closer to $e_0$ will
cost inverse powers of small angles in
the estimate on a rival tube.

#pagebreak()
= Transverse data

For each axis take a real orthonormal
basis $f_j,g_j$ of the plane perpendicular
to $e_j$, and put $w_j^±=f_j±ii g_j$.
Here the superscripted vectors are
unrelated to the weights. For a homogeneous
harmonic polynomial $H$ of degree $k$ use
the data
$
 J_(j,l)^±(H)=frac([h^l]H(e_j+h w_j^±),binom(k,l))
                         quad (0<=l<=r_j),
$
where $[h^l]$ extracts the indicated
coefficient and we use $l=0$ just once.
The nonnegative integers $r_j<k$ will
be specified later.

If these data vanish, every transverse
term of $H$ at this axis through degree
$r_j$ vanishes. Indeed write
$
          H(x e_j+X)=sum_(l=0)^k x^(k-l) H_(l)(X)
$
for $X$ in the perpendicular plane.
If the earlier terms are zero, $H_l$
is harmonic on this plane by the
three-dimensional Laplace equation.
For $l>0$ it is then a linear combination
of the two powers
$
                       ((f_j±ii g_j) dot X)^l.
$
This follows also by using the two
complex coordinates in which the
Laplacian is four times the mixed second
derivative. At $X=w_j^±$ one power is
zero and the other equals $2^l$.
Hence both coefficients vanish. The
induction starts with the value on the
axis.

Our aim is to match on $e_0$ the data
of any null power $H(x)=(z dot x)^k$ in
the test, and set all the rival data zero.

#pagebreak()
= Polynomials in the null direction

Use coordinates $f_0,g_0,e_0$. Put
$
   Z(t)=frac(1,2)(1-t^2,ii (1+t^2),2t), quad
                     Q_(x)(t)=Z(t) dot x .
$
We have $Z dot Z=0$ and $norm(Z(t))=sqrt(2)$
on the unit circle. For a complex linear
functional $Lambda$ on polynomials of
degree at most $2k$ set
$
                       H_*(x)=Lambda(Q_x^k).
$
This is homogeneous harmonic of degree $k$.
Its transverse data are $Lambda$ applied
to the rows
$
                 Q_(e_j)^(k-l) Q_(w_j^±)^l.                 quad (9)
$
For $j=0$ the rows are
$
                   (-1)^l t^(k+l), quad t^(k-l)
$
respectively. For $j>=1$ all its rows
have the form
$
             Q_(e_j)^(k-r_j) P, quad deg(P)<=2r_j .
$
The modulus of the constant coefficient
of $Q_(e_j)$ is $theta_j/2$.

The reciprocal coordinate replaces any
input $P$ of degree at most $2k$ by
$
                     P^(*)(t)=t^(2k) P(1/t).
$
Use the same reversal of each quadratic
with exponent two. Then the rows have
the same description with these reversed
quadratics, interchanging the two target
degrees $k±l$. All bounds on the quadratic
coefficients persist, including the
constant coefficient moduli. In the
next steps we work in either coordinate.

#pagebreak()
= Eliminating an axis

Write $q_j$ for the quadratic of $e_j$
in the coordinate in use. For a parameter
$p$ use the operator
$
       cal(L)_(j,p) U=frac(q_j U'-p q_j' U,k).
$
It takes $q_j^p P$ to $q_j^(p+1) P'/k$.
On another term $q^a P$ with quadratic
$q$ and $a>=1$ it produces
$
        frac(q^(a-1),k)
           (q_j q P'+a q_j q' P-p q_j' q P).
$
Thus the exponent of the indicated
quadratic can be decreased by one while
increasing the remaining degree bound
by three. This estimate also works when
the two quadratics coincide.

Starting with $S_0=0$, set
$
       R_j=2r_j+3 S_(j-1)+1, quad S_j=S_(j-1)+R_j
$
for $1<=j<=m$. Require for now
$
                          r_0+S_m<=k/2.                    quad (10)
$
At stage $j$ apply $R_j$ successive
operators with that index, increasing
$p$ in unit steps starting at
$k-r_j-S_(j-1)$. This kills all rows of
axis $j$. Indeed the preceding $S_(j-1)$
operations leave them in the form
$
             q_j^(k-r_j-S_(j-1)) P,
             quad deg(P)<=2r_j+3 S_(j-1).
$
The exponents to be decreased are positive
since $r_j+S_(j-1)<=S_j$. All intermediate
degrees are at most $2k+S_m<=3k$ and
$0<=p<=2k$ by (10). The composite operator
$cal(L)$ kills every rival row.

#pagebreak()
= Recovering the target coefficients

We first recover the rows of target
degrees $k-r_0,...,k$ in the chosen
coordinate. On the target row space
the initial polynomial is divisible by
$t^(k-r_0)$. After $d$ individual operators
it is still divisible by $t^a$ for
$a=k-r_0-d$.

Track the vector of coefficients at
powers $a,...,a+r_0$ with weights $s^h$
at exponent $h$, for $0<s<=1$. The
next operator with
$q_j=u_0+u_1 t+u_2 t^2$ takes this vector
$y$ to the corresponding vector $y'$ at
starting exponent $a-1$ by
$
 y'_i=frac(u_0 (a+i),k s) y_i
     +frac(u_1 (a+i-1-p),k) y_(i-1)
     +frac(u_2 s(a+i-2-2p),k) y_(i-2)
$
for $0<=i<=r_0$, with negative indices
zero. This lower triangular matrix is
invertible since the diagonal moduli are
at least $theta_j/(4s)$ by (10). The
other two entries are bounded by an
absolute constant.

For an *arbitrary* input $P$ of degree
at most $2k$, apply $cal(L)$, take the
specified final coefficient vector and
invert all these triangular matrices.
Remove the initial weights. Call the
result at degree $k-l$ the linear
functional $D_(l)(P)$ for $0<=l<=r_0$.
By diagonal conjugation of the coordinate
maps it is independent of $s$. It vanishes
on rival rows and on the target row space
is exactly coefficient extraction at
degree $k-l$. Lower starting powers in a
general input need no recovery.

#pagebreak()
= The inverse costs

Use
$
                  norm(P)_s=max_h s^h abs([t^h]P).
$
The full weighted coefficient norm grows
under an operator of index $j$ by a factor
at most
$
                        C_0 max(1,theta_j/s)
$
for an absolute $C_0$. Indeed the same
three coefficients as on page nine apply
for every output degree with indices in
the indicated degree range. On inverting
just the triangular parts, the output
weighted vector with maximum norm one
yields an initial weighted vector of
maximum norm at most
$
  C_0^(S_m+r_0) max(1,s/theta_1)^(r_0)
                      product_(j=1)^m (s/theta_j)^(R_j) .   quad (11)
$
Increase the absolute constant if necessary.

To see (11), solve each row for $y_i$.
Each resulting term either goes back one
operator keeping the index, or moves to a
strictly smaller index in the same inverse
step. Each move costs at most $C_0 s/theta_j$
using the diagonal lower bound. Every
completed path goes back one operator
exactly $R_j$ times for each $j$. The
number of extra moves is at most $r_0$,
since they decrease the index by one or
two and no move increases it. There are
at most $4^(S_m+r_0+1)$ paths by recording
their move types. This proves the stated
bound after adjustment of the constant.

The two costs now cancel for the steps
with $theta_j>=s$. This is why the order
in which the axes are processed matters.

#pagebreak()
= The interpolating functional

Define
$
        E(s)=max(1,s/theta_1)^(r_0)
                    product_(j=1)^m max(1,s/theta_j)^(R_j).
$
By the preceding page, removing the
initial weight $s^(k-l)$ gives
$
      abs(D_(l)(P))<=C_0^k s^(-k+l) E(s) norm(P)_s .
$
Use the ordinary coordinate to extract
each target degree $k-l$ and for $l>0$
the reciprocal coordinate on $P^*$ to
extract degree $k+l$. Multiply the latter
functional by $(-1)^l$. These functionals
are dual to the target rows on page seven
and vanish on all rival rows, since the
construction also applies in the reciprocal
coordinate.

Multiply each by the desired corresponding
data of $H(x)=(z dot x)^k$ and sum to get
$Lambda$. Each datum has modulus at most
$2^k$ by the binomial formula and
$norm(z)=1$. Thus
$
 abs(Lambda(P))<=C_0^k s^(-k) E(s)
                     max(norm(P)_s,norm(P^*)_s) .           quad (12)
$
We use $C_0$ for a sufficiently large
absolute constant, allowed to increase.

This constructs $H_*$ matching $H$ through
the prescribed transverse order at $e_0$
and zero through the prescribed orders
at the other axes. It is a single
polynomial, with (12) available at every
scale $s$. We will first take $s=1$ to
control its moment and then use smaller
scales for the errors on the tubes.

#pagebreak()
= Bounds on all the tubes

By (12) with $s=1$,
$
  abs(sum_i w_i H_*(a_i))<=C_0^k E(1) M_k
                     <=C_0^k n^(A (r_0+S_m)) M_k.           quad (13)
$
Indeed apply it to $P=sum_i w_i Q_(a_i)^k$.
Both coefficient norms are bounded by
the maximum modulus on the unit circle,
at most $2^(k/2) M_k$ by the null property
of $Z$ on page seven.

Now fix $j>=1$, put $s=theta_j$ and take
$
                          x=t e_j+h u,
$
with real $abs(t)<=1$, $u$ a real unit
vector perpendicular to $e_j$, and complex
$abs(h)=s$. Both $Q_x$ and its quadratic
reversal have norm at scale $s$ at most
$C_0 s$. For $Q_(e_j)$ this follows from
the constant coefficient moduli on page
seven and the bounded coefficients. The
perturbation by $h Q_u$ also has this
bound. Thus both norms for the powers
of degree $k$ are at most $(C_0 s)^k$,
allowing for coefficient convolution.
By (12),
$
              abs(H_*(x))<=C_0^k E(theta_j)
                   <=C_0^k n^(A (r_0+S_(j-1))).
$
The last inequality uses the ordering
of the $theta_j$.

For $e_0$ instead take $s=theta_1$.
Now $Q_(e_0)=t$ in the polynomial
variable and $E(theta_1)=1$. We get
$
                 abs(H_*(x)-H(x))<=C_0^k
$
on the analogous circle of radius $s$,
using also $abs(H(x))<=2^k$.

#pagebreak()
= Choosing the orders

The functions of $h$ just bounded have
zeros of orders at least $r_j+1$ at zero,
including $r_0+1$ for the difference on
the chosen axis. The maximum principle
after dividing by these powers gives,
by (2),
$
   abs(H_*(a_i)-H(a_i))
        &<=C_0^k n^(-zeta(r_0+1)) quad (i in T), \
   abs(H_*(a_i))&<=C_0^k n^(A(r_0+S_(j-1))-zeta(r_j+1))
                                  quad (i in T_j).           quad (14)
$

Use $L,B$ from page two in both ranges
and take a small fixed $b>0$ with
$
               b<min(kappa/4,eta/(4(A+1))).
$
Choose
$
         r_0=floor(b n/B^m), quad
                        r_j=ceil(L (r_0+S_(j-1))).
$
For large $n$ the first order is at least
one, since $B^m<=sqrt(log n)$ eventually.
By the recurrence on page eight,
$
             r_0+S_j<=B (r_0+S_(j-1)).
$
Indeed $S_j=4 S_(j-1)+2r_j+1$, so the
constant from rounding is absorbed by
the choice of $B$. This gives
$r_0+S_m<=b n$, proving (10) and keeping
the power of $n$ in (13) below $eta n/4$.

Since $zeta L>=A+zeta$, every error in
(14) is at most
$
                           C_0^k n^(-zeta r_0) .
$
There is no dependence on the smallest
angle between rival axes.

#pagebreak()
= Completing separation

Combining the bounds and summing with
absolute weights,
$
  M_(k)(T)<= C_0^k (n^(eta n/4) M_k+
                 n^(-zeta r_0) sum_i abs(w_i)).
$
For a bounded number of axes we have
$r_0>=c' n$ for some fixed $c'>0$.
In the growing number range we have
$r_0>=b n/(2 sqrt(log n))$. The respective
weight bounds and (6) give (7) and (8).
This completes the separation proof.

For the even power result it now suffices
to take $k$ even with $k/n->beta$, for
a sufficiently small fixed $0<beta<eta$.
Use the projection $z_i=(e_0+ii v) dot a_i$
with any transverse real unit vector $v$.
For $i in T$ with $abs(Re z_i)>=c/2$, the
argument of $z_i$ differs from zero modulo
$pi$ by at most $2 C/(c n)$, where $c$
is from (3). Choose $beta$ so small that
$
                  Re(z_i^k)>=abs(z_i)^k/2
$
there. One such label contributes at
least $exp(-o(n)) c^k/2$ by the weight
assumption. All the other labels with
$abs(Re z_i)<c/2$ together cost at most
$(2c/3)^k$ for large $n$. Thus
$
                           M_(k)(T)>=exp(-O(n))
$
allowing also for the projection norm
$sqrt(2)$. This contradicts either (7)
or (8), used with $kappa<beta$.

#pagebreak()
= Using only a high range of degrees

We explain the transfer to the full tube
result. Work with (7) on $T$. Its exponent
$c'$ can be much smaller than $kappa$.
Both the lower cutoff on $k$ and the
different exponent in the error matter.

The two scalar arguments on page four
and pages six and seven of the #ac
use $z_i$ as on page fourteen and a
polynomial $Q$ of degree at most $eta n$
with a zero at the origin of order at
least $s=floor(lambda n)$ for some
fixed $0<lambda<eta$. Indeed the first
argument uses a positive multiple of $n$
as the power at each center, including
zero. The second uses the factor at
$c_0=0$ in (21) there, or equivalently
the fixed roots in the scalar multiplier
on page six. We can always take a smaller
fixed $lambda$.

Use the following function in both
arguments, with $b_h=sum_(i in T) w_i z_i^h$,
$
 F_(s)(z)=sum_(i in T) frac(w_i,z-z_i)-
                     sum_(h=0)^(s-1) frac(b_h,z^(h+1)).
$
On any contour away from zero enclosing
a region avoiding zero it still gives
exactly the sum of the enclosed positive
residues after integration and division
by $2 pi ii$. Writing $Q(z)=sum_j q_j z^j$
we have the identity
$
 Q(z) F_(s)(z)=sum_(i in T) frac(w_i Q(z_i),z-z_i)
             +sum_j q_j sum_(h=s)^(j-1) b_h z^(j-1-h).       quad (15)
$
Expand the divided differences and use
$q_j=0$ for $j<s$. Thus the scalar error
involves only the degrees covered by (7)
with $kappa<lambda$.

#pagebreak()
= Transfer to the contact argument

In the scalar estimates the error in
(15) is smaller than every fixed
exponential, since all coefficients and
projection normalizations cost $exp(O(n))$
and we have (7). This suffices for the
finite support contradiction on page
six of the #at as used in the #ac.
It also keeps (6) of the #ac valid for
the modified $F_s$. Everything from the
rectangle bound through the analytic
localization in that proof uses only
this scalar estimate, positivity on $T$
and the compactness assumptions there.

The remaining invocation of null moments
in the #ac is in testing harmonic
polynomials on pages twenty-six and
twenty-seven. The degrees lie between
$beta_* n/2$ and $eta n$ for large $n$,
where $beta_*>0$ is the smallest fixed
exponent at the centers in that proof.
Use (7) with $kappa<beta_* / 2$.
Each coefficient sum is bounded there by
$
                        n^l exp(O(n)), quad l=o(n).
$
Thus the error remains $exp(-c'' n log n)$
for a fixed $c''>0$, however small the
constant in (7). The extra labels on
$T$ can still be handled by shifted
minimum degrees and the tiny weight
bound, as before. The transverse argument
then gives the same contradiction. This
proves the tube result.

This step explains the separate treatment
of growing $m$. The bound (8) suffices for
(15), whereas $l=o(n)$ by itself may cost
too much in the harmonic lift. We proceed
with a different consequence using only
the scalar estimate.

#pagebreak()
= Contact on a projection

Assume the hypotheses of the slab result
and (6). Take simultaneous limits
$
 K&=lim { (t_i,s_i):i in T}, quad s_i=w_i^(1/n), \
 Xi&=lim frac(1,n) sum_(i in T) delta_((t_i,s_i)),
$
in Hausdorff and weak convergence
respectively. Here $z_i,t_i$ are from
page four. The measure $Xi$ is supported
on $K$. Define the upper semicontinuous
profile
$
        H(t)=max{log s:(t,s) in K}
$
on $[-1,1]$, allowing $-infinity$ as on
page four of the #ac. There exists a
nonzero $t$ with $H(t)$ finite by the
weight hypothesis of the slab result.
Every sequence of labels with a limit
$(t,s)$ having $s>0$ has $z_i->t$ by (4).

Fix
$
                 alpha,beta>0, quad alpha+beta<eta/16 .
$
We apply pages five through twelve of
the #ac with just the center zero and
$L(z)=beta log abs(z)$. The scalar
multiplier is
$
              Q(z)=z^d product_(j=1)^p (z-y_j)
$
with $d$ even nearest to $beta n$ and
$p=floor(alpha n)$. The empirical
probability of the $y_j$ in $[-1,1]$
approaches the truncated energy maximizer
$nu_tau$ there for each fixed $tau>0$
sufficiently small.

To distinguish the root $s_i$ of the
weight from the Laurent cutoff in (15),
write $F$ for $F_s$ with $s=floor(beta n/2)$.
Use $z_i$ as on page four throughout
(15).

#pagebreak()
= The scalar estimates available

The argument on page six of the #ac
gives
$
         frac(1,n) log abs(Q(z) F(z))<=A_tau+o(1)             quad (16)
$
for $abs(z)<=6$ at distance at least
$n^(-3)$ from all $z_i$ and zero. Indeed
in estimating $w_i abs(Q(z_i))$, labels
with $s_i->0$ have normalized log tending
to $-infinity$ by boundedness of all
positions and roots. At every other limit
use $z_i->t$ from page seventeen. The
polynomial error in (15) is smaller than
every fixed exponential by (7) or (8).

Thus we may use the rectangle argument and
its consequences there. Specifically,
as $tau$ tends to zero along a sequence,
$
   A_tau->a, quad nu_tau->nu, quad
      sigma=beta delta_0+alpha nu, quad v=P_sigma,
$
where $a$ is finite, $nu$ is an absolutely
continuous probability measure on
$[-1,1]$ and
$
                 P_(sigma)(z)=integral log abs(z-x) dif sigma(x).
$
We write $a$ for the limiting energy
constant to avoid confusion with the
angle parameter $A$. We have
$
               H+v<=a, quad H+v=a quad nu"-almost everywhere".  quad (17)
$
The potential $v$ is continuous near
each real $b$ with $0<abs(b)<2$, also
from nonreal directions by page ten of
the #ac and reflection.

The next argument compares $nu$ with
the original count. The comparison
concerns labels attaining the upper
profile, even when other labels at the
same limiting position have weights of
very different orders.

#pagebreak()
= A count on the graph

For $q in (0,1)$ define the measure
$
             xi_q=pi_* (Xi |_(s>q)), quad pi(t,s)=t .
$
Here $pi$ in the pushforward denotes
projection onto the first coordinate.
Use a countable dense set of $q$ such
that $Xi$ gives no mass to $s=q$. In
particular the complex counts
$
                      frac(1,n) sum_(i in T, s_i>q) delta_(z_i)
$
converge weakly to $xi_q$ on the real
axis by (4).

We claim
$
           xi_q >= alpha nu |_{t:H(t)>log q}.                 quad (18)
$
It suffices to prove the density comparison
at $nu$-almost every such $b$ satisfying
(17), since $nu$ is absolutely continuous.
Fix $b$ with this equality, $0<abs(b)<1$,
and with finite symmetric linear densities
of $xi_q$ and $sigma$, equal to their
respective absolutely continuous densities.
These conditions hold for the required
almost every $b$ by differentiation.

For each sufficiently small good radius
$r$ about $b$ we will show
$
  integral log^+ frac(r,abs(b-x)) dif xi_(q)(x)
      >= integral log^+ frac(r,abs(b-x)) dif sigma(x).         quad (19)
$
We can use almost every small radius.
Divide by $2r$ and let $r$ tend to zero
through these radii. Indeed for either
measure $mu$ the corresponding integral
is
$
                  integral_0^r mu(B(b,t)) frac(dif t,t).
$
This gives the comparison of densities
and proves (18) once (19) is established.

#pagebreak()
= Removing the smaller weights

Use a fixed small $r$ with $r<abs(b)/2$
such that $xi_q$ gives no mass to the
circle $abs(z-b)=r$. Require also that
this circle eventually avoids disks of
radius $n^(-3)$ around every projected
label. This holds for almost every $r$
since the excluded lengths are summable.
Finally take the disk small enough that
$
                      a-v(z)>log q
$
throughout the closed disk, by (17) at
$b$ and continuity.

Put
$
 F_(q)(z)&=F(z)-sum_(i in T, s_i<=q) frac(w_i,z-z_i), \
 W_(n)(z)&=product_(i in T, s_i>q, abs(z_i-b)<r) (z-z_i).
$
Inside the disk the only poles of $F_q$
are the indicated larger labels. The
Laurent terms at zero have no residue
inside. Thus $F_q W_n$ is holomorphic
on a neighborhood of the closed disk,
even if projected locations coincide.
On its boundary by (16),
$
 frac(1,n) log abs(F_q W_n)
     <=frac(1,n) log abs(W_n)+
          max(A_tau-frac(1,n) log abs(Q), log q)+o(1).      quad (20)
$
Indeed the removed terms have sum at
most $n^4 q^n$ in modulus. Infinite
upper bounds at zeros of $Q$ are harmless
in the integral estimates below.

Fix $0<h<r/8$. We use (20) to bound
the maximum of $frac(1,n) log abs(F_q W_n)$
on the closed disk of radius $2h$ about
$b$, and use positivity to bound the same
maximum below.

#pagebreak()
= The outer circle

For any root $y$ in the unit disk the
function $log abs(z-y)$ on the fixed
circle of radius $r$ has uniformly bounded
absolute integral. Its average with respect
to normalized arclength equals
$
                    log max(r,abs(b-y)) .
$
This also gives the integral bound since
the positive part is bounded. Further,
weak convergence of root measures of
bounded mass on the unit disk gives $L^1$
convergence of the potentials on this
circle. Indeed the proportion of the
circle within distance $epsilon$ of any
point is $O_(r)(epsilon)$ at small
$epsilon$. Truncating the log from below
at $log epsilon$ therefore costs
$O_(r)(epsilon)$ per unit mass by integration
over levels. The truncated potentials
converge uniformly.

Apply the Poisson inequality using (20).
On the disk of radius $2h$ the Poisson
kernel relative to the center is
$1+O(h/r)$ uniformly. The right side of
(20) has bounded absolute integral
independently of $n$ and small $tau$ by
the root bounds. Thus we can use its
circle average at a cost $O_(r)(h)$.
At fixed $tau$, $frac(1,n) log abs(Q)$
converges in $L^1$ there to
$
                  beta log abs(z)+alpha P_(nu_tau)(z).
$
Let $n$ tend to infinity and then take
$tau$ to zero along the sequence on page
eighteen. The maximum term in (20)
converges in the circle average to
$a-v(z)$ by the choice of $r$ and the
$L^1$ bounds. The term for $W_n$ has
average tending to
$xi_(q)(B(b,r)) log r$ by the circle mean
and the boundary mass condition.

#pagebreak()
= An inner circle

In summary, for
$
            U_(n)(h)=max_(abs(z-b)<=2h)
                        frac(1,n) log abs(F_(q)(z) W_(n)(z)),
$
we have
$
 limsup_n U_(n)(h) <= xi_(q)(B(b,r)) log r + a
      -integral log max(r,abs(b-x)) dif sigma(x)+O_(r)(h).      quad (21)
$
We used the mean of $v$ on the circle
and Fubini with the absolute integral
bound on page twenty-one.

On every circle with radius $t in [h,2h]$
about $b$ avoiding all poles, the maximum
modulus of $F_q$ is at least
$
                       exp(n H(b)+o(n))/(2h).
$
Indeed for all large $n$ there are labels
approaching $b$ with $s_i->exp(H(b))>q$
by the Hausdorff limit. Integrate to get
the sum of the enclosed positive weights.
On that circle every factor of $W_n$ is
at least $abs(t-abs(b-z_i))$ in modulus.
Use the lower bound for $U_(n)(h)$ this
gives and average it over $t$. With
$
            J_(h)(d)=frac(1,h) integral_h^(2h) log abs(t-d) dif t
$
we obtain
$
   liminf_n U_(n)(h)>=H(b)+
                    integral_(B(b,r)) J_(h)(abs(b-x)) dif xi_(q)(x).
$
Here $J_h$ is continuous for fixed $h$
by translation continuity of the locally
integrable log. Use again the weak
convergence of the projected counts and
the good choice of $r$.

#pagebreak()
= Taking the inner limit

As $h$ decreases to zero,
$J_(h)(d)->log d$ for $d>0$. Also
$
                        J_(h)(d)>=log d-C_0
$
by scaling by $h$, using log integrability
at bounded scaled distances and direct
comparison elsewhere. Since $xi_q$ has
finite linear density at $b$, this lower
bound is integrable in the preceding
formula by the layer integral on page
nineteen. Fatou and (21) give
$
 H(b)+integral_(B(b,r)) log abs(b-x) dif xi_(q)(x)
    <= xi_(q)(B(b,r)) log r + a
      -integral log max(r,abs(b-x)) dif sigma(x).
$
Substitute $H(b)=a-v(b)$ to get (19)
and hence (18).

In particular some $xi_q$ has a nonzero
absolutely continuous part since $H$ is
finite $nu$-almost everywhere. Taking
$P=-log q$ proves the slab result.
More precisely put
$
   Gamma={(t,s) in K:s>0, log s=H(t)}.
$
Then
$
                       pi_* (Xi |_(Gamma)) >=alpha nu.       quad (22)
$
Indeed exhaust the dense set of thresholds
by increasing finite subsets. On the
region where $exp(H(t))$ exceeds some
threshold, use the largest one strictly
below $exp(H(t))$, partitioning by this
choice. Apply (18) on each part.
On $K$ the indicators retaining the
corresponding $s$ above the chosen
threshold, and zero when none is available,
converge pointwise to the indicator of
$Gamma$. Bounded convergence gives (22)
on every Borel set.

#pagebreak()
= A diffuse example

The graph comparison can apply even if
the limiting axial count is uniform.
For instance take $m=0$, $n=N^2$ and
$T$ indexed by $0<=j,l<N$, with
$
           t_(j,l)=j/(2N), quad
  w_(j,l)=frac(exp(-n(p t_(j,l)+l/N)),Z_n)
$
for fixed $p>0$, where $Z_n$ normalizes
the weights. Allow an arbitrary component
in direction $v$ tending uniformly to zero
and any components perpendicular to both
$u,v$, subject to the unit ball condition.

Here $1<=Z_n<=n$ and the requirement of
a weight at finite exponential depth away
from zero holds by using $l=0$ and $j$
near $N/2$. The joint count $Xi$ is the
image of uniform area on the unit square
under
$
                (x,y) mapsto (x/2,exp(-p x/2-y)).
$
This follows by uniform convergence of
the normalized weight roots and Riemann
sums. It assigns zero mass to every graph
$s=s(t)$ of a Borel function by Fubini,
whereas the first marginal alone has
constant density on an interval.
Thus (22) precludes (6) on every
subsequence. This proves (1).

More generally the graph conclusion only
requires (4) and a nonzero position of
finite depth in the projection, after
the moment bounds on $T$ have been
obtained. There is no lower bound on the
speed at which the projected imaginary
parts on each fixed depth range tend to
zero.

#pagebreak()
= Scope of the tests

In the #sl one can use the positions
given there by inversion about the test
center, and weights proportional to
$q_i/d_i$. For the normalization here take
the sum on the positive chosen list $T$.
The original sum on $T$ must be at least
$exp(-o(n log n))$ to retain the stated
precision by this argument. The resulting
(1) supplies the moment bound at
$E=epsilon n log(n+2)$ for each fixed
$epsilon>0$, with real weights in that
application. Its other chart and branch
requirements remain in force.

The harmonic interpolation isolates
individual directions only with the
width and angle conditions (2). Its cost
grows exponentially in the number of
other axes in the degree allocation on
page thirteen. We use no cancellation
or positivity among their weights.
The chosen list itself still needs
positivity, and the applications require
a label at finite exponential depth away
from the origin. In the slab argument
a positive length contact supported by
a suitable joint count remains possible
as far as (22) is concerned.

In particular these tests do not give a
general bound on the number of physical
equilibria.