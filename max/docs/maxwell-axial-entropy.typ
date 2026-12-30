#set document(title: "Finite axial entropy and moving groups of transverse poles")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let tw = link("maxwell-transverse-width.typ")[transverse width theorem]
#let sc = link("maxwell-screw-tubes.typ")[screw motion theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let grad = math.nabla
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= Many parallel lines

Consider at most $n$ positive masses near
a line through the origin in three-space.
If they lie on a growing number of parallel
lines in this tube, can a harmonic moment
of sublinear order still distinguish them
from a single mass at zero?

We give a paper proof for
$o(frac(n,log(2n h)))$ parallel lines, with $h$
the tube width up to a fixed factor.
We require $n h>=1$ and
$h=o(1/sqrt(n))$.
There is no separation condition.
Different lines may be indistinguishable
to arbitrarily high precision.

The result is local. In short axial
intervals we can use different lines,
and even group the positions in disks
of different radii in the transverse
plane. For instance if $h<=n^(-1/2-epsilon)$
for some fixed $epsilon>0$, we allow
$o((log n)^2)$ groups of physical radius
$n^(-1-tau)$ for any fixed $tau>0$.

The #sc restricts a limiting set of
transverse positions. Even a single
limiting point can hide all the groups
considered here. We will use finite
axial scales and an energy estimate
outside the individual groups.

#pagebreak()
= The moment problem

Take at most $n$ points $a_i$ of norm
at most one with positive weights $w_i$
of sum one. In orthonormal coordinates
that may move with $n$, use a tube list
$
 a_i=(t_i,h Y_i), quad norm(Y_i)<=C, \
 1/n<=h=o(1/sqrt(n)), quad N=n h
$
with fixed $C>=1$.
Allow each remaining point weight
at most $exp(-gamma n log n)$ or
distance at most $n^(-gamma)$ from
one of a fixed number of moving centers
$(c_l,0)$, $abs(c_l)<=1$, including zero.
Take $gamma>0$ fixed.

Assume for all large $n$ at least one
label of either list has
$
           abs(t_i)>=c, quad w_i>=exp(-C' n)
$
with fixed $c,C'>0$. Put
$
 M_j=sup_(z dot z=0,norm(z)=1)
                    abs(sum_i w_i (z dot a_i)^j)
$
using complex bilinear product and
Hermitian norm. We seek integers
$
            1<=j=o(n), quad M_j>=exp(-o(n log n)).            quad (1)
$

*Parallel lines.* We have (1) if the
tube list lies on $o(frac(n,log(2N)))$ lines
parallel to the axis. The same conclusion
holds if it lies within $n^(-1-tau)$ of
$
                   o(frac((log n) Lambda_n^2,log(2N))), quad
             Lambda_n=log frac(n,N^2+log n)
$
such lines, for fixed $tau>0$.

We give a local version and a more
precise necessary inequality below.

#pagebreak()
= Two axial scales

Take $d=d_n$, $delta_0=delta_(0,n)$ with
$
 0<delta_0<=d->0, quad h<=d^2, quad
       N^2+log n=o(n delta_0).
$
Set $H_i=(log w_i)/n$.
If (1) fails we can take a subsequence
and $0<eta<=1$ such that
$
        M_j<=exp(-eta n log n) quad (1<=j<=eta n).            quad (2)
$
Indeed success above this threshold
eventually for each $eta$ gives (1)
by decreasing $eta$ slowly.

*Local obstruction.* After further
selection under (2), there are constants
$0<c_0<1<K$ and measurable sets
$E_n subset [-2,2]$ of length at least
$c_0$. For every $x in E_n$ one can take
a tube label $*$ with
$
 b=t_*, quad abs(b-x)<=d, quad
            min_l abs(b-c_l)>=c_0, quad H_*>=-K .
$
Use this same label for *all*
$
      delta_0<=delta<=d, quad R=n delta.
$
In the transverse plane identified
with $CC$, take the positions $Y_i$
of tube labels satisfying
$
       abs(t_i-b)<=K delta, quad abs(H_i-H_*)<=K delta.      quad (3)
$
Every cover of these positions by
$m$ disks of radius $n^(-tau)/N$,
for fixed $tau>0$, has
$
       m>=c_tau frac(log n,log(2N))
                               (log frac(R,N^2+log n))^2
$
for large $n$, with $c_tau>0$.
At radius $exp(-c_1 R)$ we have
$
                 m>=frac(c_1 R,log(2N))
$
for a constant $c_1>0$.

#pagebreak()
= Unequal disks

Here is the inequality yielding both
bounds. Use any finite cover of (3)
by disks of positive radii $r_j$ and
choose larger radii $s_j$ with
$
        s_j>=4 r_j, quad sum_j s_j<=c_2/N,                   quad (4)
$
where $c_2>0$ is sufficiently small.
Let
$
   A=sum_j frac(1,log(s_j/(2 r_j))), quad
                       e_*=max_j log(1/r_j).
$
Then with $C_1>=1$,
$
 R<=C_1 (N^2+log n+e_*) exp(C_1 sqrt(A log(2N))).             quad (5)
$
The constants through (5) are fixed
on the selected subsequence. They
may depend on the initial data, scale
sequences, moment threshold and
subsequence. They are independent of
$x,delta$ and all choices in the cover.
The disks can overlap.

For $r_j=n^(-tau)/N$ we can assume
$m<=(log n)^3$, using $s_j=n^(-tau/2)/N$.
Then $A=O_(tau)(m/log n)$. We have
$
 log frac(R,N^2+log n+e_*)=
                         log frac(R,N^2+log n)+O_(tau)(1),
$
tending uniformly to infinity. This
proves the first bound on page three.

For $r_j=exp(-c_1 R)$ take $s_j=sqrt(r_j)$
and assume $m<c_1 R/log(2N)$. Condition
(4) holds for large $n$ and
$A<=3/log(2N)$. This contradicts (5)
if $c_1$ is sufficiently small.

#pagebreak()
= Using the obstruction

For the parallel lines result take
$delta_0=delta=d>=exp(-Lambda_n/2)$,
which ensures both scale bounds on page
three since $N^2/n>=h$. In the first case choose
$d$ tending to zero so slowly that
the number of lines is $o(frac(n d,log(2N)))$.
One disk per line contradicts the second
bound on page three. In the second
case scaling the transverse distances
by $1/h$ gives the first disk radius
there and $log(R/(N^2+log n))>=Lambda_n/2$.
This proves the result.

For a local application take $delta=d$
again. One may let the centers of all
disks depend on an axial interval of
radius $P d$ about $x$, and on a weight
interval of radius $P d$ in $H_i$.
It suffices for either violating cover
bound to hold in little-oh form uniformly over the
weight intervals, for each fixed $P>=1$ and
all $x$ outside sets of length tending
to zero. For the exponential radius
one may use exact positions, or use
$exp(-a n d)$ with $a$ any fixed positive
constant and $o(frac(n d,log(2N)))$ disks,
by decreasing $c_1$. Take $P>K+1$.

For $delta<d$ only the initial contact
has resolution $d$ in $x$. The windows
thereafter shrink around the actual
label, so the same conclusion holds
if the exceptional axial locations
for centers $b$ have $d$-neighborhoods
of length tending to zero.

We prove the obstruction in two steps.
First we obtain a positive length of
good locations from an entropy bound
at height $d$. Then we estimate the
escape of a logarithm from the disks
to an exterior annulus.

#pagebreak()
= The finite energy problem

Assume (2) and fix positive constants
$
           alpha+sum_l beta_l<eta/16,
                quad beta_*=min_l beta_l .
$
Call a tube label admissible if
$min_l abs(t_i-c_l)>=d$. For real $t$
put
$
   D(t)=sum_l beta_l log abs(t-c_l), quad
   K_(d)(t)=log sqrt(t^2+d^2).
$
Temporarily suppose there is at least
one admissible label. Choose probability
weights $p_i$ on these labels maximizing
$
  2 sum_i p_i (H_i+D(t_i))
        +alpha sum_(i,j) p_i p_j K_(d)(t_i-t_j).
$
This continuous function has a maximum
on a finite simplex. Put
$
 nu&=sum_i p_i delta_(t_i), \
 v(t)&=D(t)+alpha integral K_(d)(t-y) dif nu(y), \
 A_0&=sum_i p_i (H_i+v(t_i)).
$
Moving towards the mass at any single
admissible label gives
$
                    H_i+v(t_i)<=A_0,                        quad (6)
$
since twice the difference of the two
sides is the one-sided derivative.
Equality holds for $p_i>0$ by averaging.

We have $A_0<=O(1)$ by direct bounds.
To get the lower bound we cannot
just use the given label of finite
exponential depth. It can be arbitrarily
close to a center, and even at a
different location the diagonal
kernel contributes $log d$.

#pagebreak()
= Real roots for a smoothed kernel

Use the projection $z_i=t_i+ii (a_i)_2$
on all labels, where the second real
coordinate is transverse. To realize
$v$ use a monic polynomial $Q$ with
real roots. Take $k_l$ copies of $c_l$
where $k_l$ is even nearest to $beta_l n$.

For the other roots use the measure
$alpha P_d ast nu$ with Poisson density
$
                     P_(d)(y)=frac(d,pi(y^2+d^2)).
$
Restrict to $[-4,4]$ without normalizing
and put one root each time the integer
part of $n$ times the cumulative mass
increases. Thus counts divided by $n$
have discrepancy at most $2/n$ on every
interval in this range. For the moment,
if no label is admissible use instead
just the center roots, $v=D$ and
$A_0=-infinity$.

For real $abs(t)<=2$ away from the
centers by at least $d$, and
$abs(y)<=C h$, we have
$
 frac(log abs(Q(t+ii y)),n)<=v(t)+O(d),                     quad (7)
$
and on the real axis also the reverse
estimate up to $O(d)$ if $t$ avoids
the roots by at least $n^(-4)$.

Indeed for any real $a,y$ we have
$
 integral_RR log abs(a+ii y-u) P_(d)(u) dif u
                                  =K_(d+abs(y))(a).
$
At $y=0$ this is the formula on page
eleven of the #ac. For other $y$ use
that formula twice and $P_s ast P_d=P_(s+d)$,
which follows by the Fourier transform
$exp(-s abs(xi))$ of $P_s$ in angular
frequency. Fubini follows by log
integrability and the quadratic tails.

#pagebreak()
= The errors and the contour

The tails outside $[-4,4]$ cost $O(d)$
in the formula for the extra roots,
since $nu$ is supported on $[-1,1]$.
Truncate the log kernel from below
at $-4 log n$. The integral changes by
$O(n^(-4)/d)$ by the density bound and
integration over a real interval of
radius $n^(-4)$. The truncated kernel
has supremum in absolute value and
variation $O(log n)$ on $[-4,4]$, so
the discrepancy costs $O((log n)/n)$
by summation by parts. The change from
$d$ to $d+abs(y)$ costs $O(h/d)$.
For the center factors the rounding
and displacement cost
$O((log n)/n+h/d)$ as well. All these
costs are $O(d)$ since $h<=d^2$.
This proves (7) with its stated reverse.

Now set
$
          F(z)=sum_i frac(w_i,z-z_i)-frac(1,z).
$
Uniformly on $abs(z)<=12$ away from
all $z_i$ and zero by at least $n^(-4)$ we have
$
     abs(Q(z)F(z))<=exp(n A_0+O(n d))+exp(-n B_n),           quad (8)
$
where $B_n->infinity$. Replace $Q(z)$
by $Q(z_i)$ or $Q(0)$ in each numerator.
The divided differences are polynomials
in the projected position of degree
less than $eta n$ with coefficient sums
$exp(O(n))$ by the bounded roots. Constant
terms cancel and (2) bounds the error by
$exp(-eta n log n+O(n))$, allowing for
the projection norm $sqrt(2)$.

On admissible labels apply (6) and (7).
On the rest use the tiny weights or a
center factor of modulus at most
$(d+C h+n^(-gamma))^(k_l)$ against
$exp(O(n))$. This proves (8).

#pagebreak()
= Positive residues

Use a rectangle over $[a,b'] subset [-2,2]$
missing zero, of heights $± 8$. Take
endpoints at distance at least $d$
from the centers and at least $n^(-4)$
from all roots and all $t_i$. On the
boundary $abs(Q)$ is at least the smaller
of its moduli at the real endpoints,
by the real roots of modulus at most
four. Integrating $F$ around the
rectangle and using positivity gives
for $a<t_i<b'$
$
 H_i<=max(A_0+O(d),-B_n)-min(v(a),v(b'))+O(d).               quad (9)
$
This allows any list for $i$ and
coincident projected positions.

Use the given label with $abs(t_i)>=c$
and $H_i>=-C'$. The endpoints around it
can be chosen with $v(a),v(b')>=-O(1)$.
Indeed on either side there is a fixed
length interval staying away from zero.
Exclude small fixed neighborhoods of
all centers of total length less than
one third of this length and the stated
tiny intervals at roots and positions.
The integral of $abs(v)$ on $[-2,2]$ is
bounded uniformly by log integrability.
Thus (9) forces nonempty admissible
lists and $A_0>=-O(1)$ eventually.

By (6), at every label with $p_i>0$
we have $v(t_i)>=-O(1)$ and $H_i>=-O(1)$.
In particular these labels stay at
a fixed positive distance from every
center. Also
$
 integral.double log^+ frac(1,abs(s-t)+d) dif nu(s) dif nu(t)
                     <=O(1)
$
by the formula for $A_0$. Any weak limit
of these probabilities has no atoms.
For instance bound the squared mass
of a short interval of length $r$ by
$O(1/log(1/(r+d)))$ and use open intervals.

#pagebreak()
= The real envelope

Pass to limits of the centers and a weak
limit of $nu$. Choose a fixed closed
interval $J subset (-2,2)$ separated
from the limiting centers and carrying
positive limiting mass in its interior.
For all $a<t_i<b'$ in $J$ we now have
$
          H_i<= A_0-min(v(a),v(b'))+O(d).                   quad (10)
$
Indeed move the endpoints out by at
most $O(n^(-3))$ to avoid all excluded
intervals in (9). The Lipschitz bound
for $v$ on a neighborhood of $J$ is
$O(1/d)$. At a support point $t_i$
the equality of (6) thus gives
$
             v(t_i)>=min(v(a),v(b'))-O(d).
$

On $J$ use the continuous envelope
$
 w(t)=min(max_(a in J,a<=t) v(a),
                      max_(a in J,a>=t) v(a)).
$
It is nondecreasing up to a maximum
of $v$ and nonincreasing afterwards,
and $w>=v$. We claim that
$
 0<=w(t)-v(t)<=C_(3)(d+nu([t-12d,t+12d])).                    quad (11)
$
In particular its integral is $O(d)$.

To prove this choose maximizing endpoints
on both sides of $t$. If $w(t)>v(t)$
and $t$ is outside the support, cut
the interval at all its support points.
The resulting gap $[a,b']$ containing
$t$ has endpoint values at least
$w(t)-O(d)$ by the preceding estimate
using the original two maximizers.
It suffices to compare the kernel to
its chord across this gap.

#pagebreak()
= Chords of the kernel

Take a charge at $y<=a$. If $a-y>=d$
the kernel $K_(d)(s-y)$ is concave on
$[a,b']$. Otherwise its chord can exceed
its value at $t$ only within $12d$ of
$y$, and there by at most an absolute
constant.

Indeed when $b'-a<=10d$ this follows
from $0<=a-y<d$ and direct comparison.
For a longer interval put $u=(b'-a)/d$.
The increase of the chord at $a+d$
over the left endpoint value is at most
$
              frac(log(1+u),u)<=frac(log 11,10)
                        <frac(log 2,2).
$
This uses the triangle inequality for
the two distances to $y+ii d$. The
kernel itself gains at least
$(log 2)/2$ there since
$(s+1)^2+1>=2(s^2+1)$ for $0<=s<=1$.
Thus concavity from $a+d$ onward gives
the chord bound on that part. On the
first length $d$ use just monotonicity
and the same bound on chord gain.

Reflection handles $y>=b'$. The center
logarithms are concave across the gap.
Integrating the chord comparison gives
(11), including the earlier bound on
the support. Integrate (11) using Fubini
for the asserted $O(d)$ estimate.

The cost here depends on the local
mass and the width of the exceptional
region around an individual charge.
No sum over a hierarchy of gap lengths
is needed. This lets the next estimate
work at height $d$ itself.

#pagebreak()
= A horizontal integral

Pass to a limit of a maximizing
position of $v$ on $J$. In the interior
away from this position take nested
closed intervals
$
                J_0 subset J_1 subset J_2 subset J
$
with each inside the interior of the
next and positive limiting mass in the
interior of $J_0$. This is possible
by absence of atoms. On a neighborhood
of $J_2$ the function $w$ is monotone
for large $n$ and uniformly bounded.
Indeed $w$ is bounded above and $w>=v$
gives an integral bound on its negative
part, so monotonicity gives the lower
bound away from the ends. In particular
its variation on $J_2$ is bounded.

In the upper half-plane put
$
 Phi(z)=sum_l frac(ii beta_l,z-c_l)+
           alpha integral frac(ii,z+ii d-t) dif nu(t).
$
Its real part is positive, and
$
 Im Phi(x+ii y)=partial_x (P_y ast v)(x)
$
by the identity on page seven.
Uniformly for $d<=y<=1$ we have
$
                  integral_(J_1) abs(Phi(x+ii y)) dif x<=C_4 .    quad (12)
$
For the real part integrate the Poisson
kernels. For the imaginary part first
multiply $v$ by a smooth cutoff in $J_2$
equal to one near $J_1$. The remaining
terms cost $O(1)$ by local integrability
and logarithmic growth. On the cutoff
use $w$ instead of $v$. This costs
$O(d/y)$ in the integral by (11) and
$norm(P_y')_1=O(1/y)$. The cut off $w$
has uniformly bounded variation, so its
Poisson derivative has bounded integral
in absolute value. This proves (12).

#pagebreak()
= Entropy at the cutoff scale

The analytic function $Phi log Phi$
with the right half-plane branch has
uniformly bounded absolute area integral
over $J_1 times [d,1]$. Indeed use
$abs(Phi)<=C_5/y$ and (12), bounding
the product directly for $abs(Phi)<=1$.
Take vertical sides enclosing $J_0$ in
$J_1$ with uniformly bounded absolute
integrals by averaging. The sides can
depend on $n$. The contour identity from
height $d$ to one thus bounds the integral
of $Re(Phi log Phi)$ on the bottom.

Writing $Phi=p+ii q$, use
$
               p log p<=Re(Phi log Phi)+frac(pi,2) abs(q).
$
By (12), boundedness of the negative
part of $p log p$ and positivity of the
kernels in $p$, we obtain
$
 sigma=P_(2d) ast nu, quad
                integral_(J_0) sigma log(2+sigma)<=C_6 .     quad (13)
$
This is a finite version of the argument
on pages ten through twelve of the #ac.
Only the integral of the imaginary part
in absolute value was required here.

The set in $J_0$ within distance $d$ of
some support point has length bounded
below by a positive constant. Indeed on
this set the integral of $sigma$ is
bounded below, by taking support points
in a fixed smaller open interval with
positive limiting mass. Each contributes
a fixed fraction of its mass there by
scaling the Poisson kernel. Now (13)
bounds the integral on a set of length
$s$ by $M s+C_6/log(2+M)$ for every $M>0$.

#pagebreak()
= Choosing positions

Take the same smooth cutoff $chi$ in $J_2$
equal to one near $J_1$. On the line
use the positive measure
$
             mu=nu+abs((chi w)')+frac(1,n)
                                     sum_("tube" i) delta_(t_i)
$
where the second term denotes variation
of the distributional derivative, with
zero extension. Its mass is uniformly
bounded. By the weak maximal inequality
the locations violating
$
                    mu([x-r,x+r])<=K_0 r quad (r>0)         quad (14)
$
have length $O(1/K_0)$. This follows
also by taking disjoint intervals from
the violating intervals whose fivefold
enlargements cover the locations.
Take $K_0$ fixed sufficiently large.
Removing these locations from the set
on page thirteen gives $E_n$ of length
bounded below. The conditions are
measurable by using rational radii from
above in (14).

For each $x in E_n$ choose $b=t_*$
within $d$ with $p_*>0$. The bounds
on $b,H_*$ on page three follow from
page nine. In addition the number of
tube labels within $r>=d$ of $b$ is
$O(n r)$. This last bound will not be
needed to prove (5).

We need good derivatives near $x$.
For every fixed $P>=1$, uniformly on
$abs(t-x)<=P d$ we claim
$
                        abs(v'(t))<=C_P.                     quad (15)
$
A direct bound by integrating reciprocal
distances would lose a logarithm. We
use the locally monotone function a
second time.

#pagebreak()
= Derivatives at good positions

First $abs(Im Phi(t+ii d))<=C_P$ in
this range. In the Poisson derivative
as on page twelve the contribution of
$chi w$ is bounded by integrating $P_d$
against the variation in (14). This is
$O_(P)(1)$ by summing dyadic annuli about
$x$ starting at radius $(2P+30)d$ and
including the inner ball. The error
from $chi(v-w)$ uses (11). Its absolute
integral in any interval about $x$ of
radius $r>=d$ is $O(d r)$ by (14) and
Fubini. Against
$
                  abs(P'_(d)(s))<=C_7 frac(d,(d+abs(s))^3)
$
the same annuli give the required bound.

To pass from $Im Phi(t+ii d)$ to $v'(t)$
the centers cost $O(1)$ by separation.
For the integral over $nu$ use
$
     abs(K'_(d)(s)-K'_(2d)(s))<=C_8 frac(d^2,(d+abs(s))^3).
$
This again sums by (14), proving (15).

Consequently if $delta<=d$ and an
admissible label satisfies
$
 abs(t_i-b)<=P delta, quad
              H_i+v(t_i)>=A_0-P delta,
$
then
$
                   abs(H_i-H_*)<=C'_P delta                 quad (16)
$
by (6), equality there at $*$ and (15).

Next we realize the smoothed potential
by *paired nonreal roots*. This gives
a positive polynomial weight at the
chosen label and the required control
of even its high derivatives. The
previous real roots were used only
in the scalar contour argument.

#pagebreak()
= Quantiles for the positive polynomial

Fix $x in E_n$, the chosen $b$ and any
$delta$ on page three. Form a new monic
polynomial $p$ using the same center
roots with multiplicities $k_l$.
For the remaining roots use the
cumulative mass of $alpha nu$. Place a
pair at $y±ii d$ for each unit increase
in the integer part of $n/2$ times
this cumulative mass at $y$. Count
multiple jumps with multiplicity.
Write $omega$ for the real measure at
these $y$ with mass $2/n$ per pair.

The interval discrepancy between $omega$
and $alpha nu$ is at most $4/n$. For
every admissible $t=t_i$, summation by
parts as on page eight gives
$
                 log p(t)=n v(t)+O(log n).                  quad (17)
$
Here $p(t)>0$ and now the kernel is
exactly $K_d$, of variation and absolute
supremum $O(log n)$ on bounded intervals.

We record two estimates at the selected
$x$. With $r>=d$,
$
 omega([x-r,x+r])&<=C_9 r, \
 abs(integral frac(x-y,(x-y)^2+r^2) dif omega(y))&<=C_9 .     quad (18)
$
The first follows by (14). For the
second, (15) at $x$ bounds the analogous
integral with $alpha nu$ at $r=d$, as
the centers stay away. For $2d<=r<=1$
use $Im Phi(x+ii (r-d))$. The proof on
page fifteen applies with Poisson height
$r-d>=d$, since the error estimate for
the cutoff is $O(d/(r-d))$ by the same
annuli. For intermediate radii compare
directly to $d$ as there, and above one
use boundedness. The discrepancy in
this integral costs $O(1/(n r))$ by
variation.

#pagebreak()
= Growth away from the chosen position

For every admissible $t=t_i$, put
$s=d+abs(t-x)$. We claim, for complex
$z$,
$
       abs(p(t+z))<=p(t) exp(C_(10) n abs(z) s/d).           quad (19)
$
The centers cost this much since
$abs(t-c_l)^(-1)=O(s/d)$ by separation
at $x$ and admissibility at $t$.
For the remaining roots we estimate the
increase in log modulus divided by $n$.

The part at $abs(y-x)<=4s$ costs at most
$C s log(1+abs(z)/d)$ by (18).
Put $r=max(s,abs(z))$. For
$4s<abs(y-x)<=4r$ the cost is $O(abs(z))$.
Indeed the set is empty unless $r=abs(z)$,
and on a dyadic shell at distance
comparable to $2^(-j)r$ use mass
$O(2^(-j)r)$ and log increase $O(1+j)$,
starting with a fixed number of shells
at distance comparable to $r$.

For $abs(y-x)>4r$ expand through the
linear term. Averaged over each pair,
the increase is
$
 Re(z) frac(t-y,(t-y)^2+d^2)
                          +O(frac(abs(z)^2,(x-y)^2)).
$
Replace the linear coefficient by
$(x-y)/((x-y)^2+r^2)$ with error
$O(r/(x-y)^2)$. Since the integral
of $1/(x-y)^2$ on this part is $O(1/r)$
by (18), both errors cost $O(abs(z))$.
The remaining signed integral is bounded
by (18), subtracting the inner part by
its mass $O(r)$ and the kernel bound
$O(1/r)$. This gives (19).

#pagebreak()
= Two factors on the axis

Use the entire test, positive on the real axis, on page
eight of the #at,
$
  cal(D)(u)=frac(sin(u+ii) sin(u-ii),(1+u^2) sinh(1)^2)
$
with removable singularities. On the
real axis
$
  frac(1,1+u^2)<=cal(D)(u)<=(1+u^2)^(-a_0)
$
for some fixed $a_0>0$. Indeed the
numerator after division by $sinh(1)^2$
is $1+sin(u)^2/sinh(1)^2$. Use the strict
inequality $sinh(1)>1$, the quadratic
expansion at zero and decay at infinity.
For real $u$ and complex $z$ the same
page gives
$
       abs(cal(D)(u+z))<=cal(D)(u) exp(C_(11) abs(z)).
$
Take $a>0$ fixed sufficiently small
depending on $eta$, and set
$
 f(t)=product_(r in {d,delta})
             cal(D)((t-b)/r)^(floor(a n r)),
$
with a repeated factor when the two scales agree.
For real $abs(t)<=1$ this has values
between $exp(-o(n))$ and one, since
$r log(1+4/r^2)->0$. Its complex
growth from a real argument is at
most the factor $exp(2C_(11) a n abs(z))$.

Let $P$ be its Taylor polynomial at
zero through degree $floor(eta n/8)$.
On $abs(t)<=3$ the error is at most
$exp(-c_3 n)$ with $c_3>0$ by Cauchy's
estimate on radius six, taking $a$
small. Thus $P(t)=(1+o(1))f(t)>0$
on $[-1,1]$.
Put $g=p P$, of degree below $eta n/4$
for large $n$ and coefficient sum
$exp(O(n))$ by the root and Taylor
bounds.

#pagebreak()
= Weights after localization

Use $W=exp(n A_0)$, so $abs(log W)=O(n)$.
For admissible labels write
$
 v_(i,0)=frac(w_i g(t_i),W), quad
 u_i=frac(abs(t_i-b),delta), quad
                       U_i=1+frac(abs(t_i-b),d).
$
By (6), (17) and the preceding page,
for a fixed $a_1>0$,
$
 log v_(i,0)<=O(log n)+n (H_i+v(t_i)-A_0) \
    -a_1 R log(1+u_i^2)-a_1 n d log(1+(U_i-1)^2).           quad (20)
$
Also $log v_(*,0)>=-O(log n)$ because
$f(b)=1$ and (6) is an equality.
Retain just the admissible labels with
$
                       v_(i,0)>=exp(-R).                     quad (21)
$
These include $*$ and all satisfy (3)
for a sufficiently large fixed $K$.
Indeed $u_i$ is bounded by (20) and
$H_i+v(t_i)>=A_0-2 delta$. Use (16).
In particular $U_i$ is bounded by a
fixed constant on retained labels.

We use all derivatives
$
    v_(i,j)=frac(w_i g^((j))(t_i),W (B n)^j)
$
for tube labels including inadmissible
ones, agreeing with the earlier notation
at order zero. Here $B>=1$ is fixed
sufficiently large. At admissible labels,
for some $C_(12)$ independent of $B$,
$
    abs(v_(i,j))<=(C_(12) U_i/B)^j v_(i,0) quad (j>=0).      quad (22)
$
For $0<j<=eta n$ use the Cauchy radius
$j/(n U_i)$ in (19) and page eighteen,
with $s/d<=2U_i$ and $j!<=j^j$.
The Taylor error there is negligible
relative to the real value. Higher
derivatives vanish.

#pagebreak()
= The cutoff in the derivative vector

Choose a fixed $U_0>=3$ larger than
the bound for retained labels. Take
$B>=2 C_(12) U_0$. For $U_i<=U_0$ at
admissible labels this gives
$
                    abs(v_(i,j))<=2^(-j) v_(i,0).           quad (23)
$
At all inadmissible tube labels
$
         abs(v_(i,j))<=exp(-n B_n') d^(-j), quad B_n'->infinity,   quad (24)
$
by the Cauchy radius $d$, since a
center factor costs at most $(2d)^(k_l)$
there and all other factors, including
$1/W$, cost $exp(O(n))$.

Let
$
 J'=floor(a_2 R), quad L=B N,
$
where $a_2>0$ will be sufficiently
small and fixed. For $0<=j<=J'$ we
need the following three estimates
for the absolute sum
$
              sum_(k>=0) frac((L C/2)^(2k),(k!)^2)
                                     abs(v_(i,j+2k)).        quad (25)
$
+ On retained labels the part with
  $j+2k>J'$ is at most $exp(-c_4 R)$.
+ On admissible discarded labels the
  whole sum is at most $exp(-c_4 R)$.
+ On inadmissible tube labels the
  whole sum is at most $exp(-c_4 R)$.

Here $c_4>0$ is fixed. In fact by (23)
the first assertion costs at most
$n^(O(1)) 2^(-J') exp(L C)$ and the
second at $U_i<=U_0$ costs at most
$exp(-R+L C)$. We have $L^2=o(R)$.
For (24) use $exp(L C/d)$ and
$d^(-J')=exp(o(n))$, since $h<=d^2$
and $delta<=d->0$.

#pagebreak()
= The distant labels

It remains to bound (25) at admissible
labels with $U_i>U_0$. For some
$a_3>0$, (20) gives
$
 v_(i,0)<=exp(O(log n)-a_3 n d log U_i).
$
This step uses the factor at scale
$d$, even when $delta$ is much smaller.
By (22), (25) costs at most
$
      v_(i,0) U_i^(J') exp(C_(13) N U_i).
$
The power is absorbed by taking
$a_2<a_3/4$ since $R<=n d$.
As $U_i<=1+2/d$ and $h<=d^2$ we have
$
       sup_(U_0<U<=1+2/d) frac(N U,n d log U)->0.
$
Indeed the ratio is at most
$d U/log U$, increasing there as a
function of $U$ with maximum tending
to zero. Thus the exponential factor
is absorbed as well, proving (25)
with its claimed bounds.

In particular no uniform growth
estimate at a fixed rate $B n$ was
required for all real positions.
We use the fixed $B$ for control of
the vector on (21), where (23) holds.
We can then integrate its field at
distance comparable to $1/N$ in the
transverse plane.

The following argument uses no count
bound on (21). All polynomial losses
in $n$ are absorbed since $log n=o(R)$ uniformly.

#pagebreak()
= Harmonic polynomials

Write $v_i$ for the vector through
$J'$ and $S$ for the upper shift on
these coordinates, $(S v)_j=v_(j+1)$
with zero at the end. Use Euclidean
and induced matrix norms and put
$T=L^2 S^2$. For $Y_±=Y_1±ii Y_2$
and integers $m>=0$ put
$
 V_m^±(Y)=Y_±^m sum_(k>=0)
              frac(m! (-T/4)^k norm(Y)^(2k),k!(m+k)!).
$
For retained labels we claim, with
some fixed $a_4,c_5>0$,
$
 norm(sum_i V_m^±(Y_i) v_i)<=exp(-c_5 R)
                           quad (0<=m<=a_4 R).              quad (26)
$
As in the #tw, page thirteen, test for
$0<=j<=J'$ the harmonic polynomial
$
 frac((X_±/h)^m,(B n)^j) sum_(k>=0)
   frac(m! (-1/4)^k norm(X)^(2k),k!(m+k)!) g^((j+2k))(t)
$
in the original axial and transverse
variables $t,X$. The transverse
Laplacian cancels the preceding axial
second derivative. Its degree is below
$eta n$ since $m=o(n)$. In variables
$(t-c_l,X)$ the minimum degree is at
least $k_l-j+m>=beta_* n/2$ for large
$n$, since $J'=o(n)$. This includes
the original coordinates.

The sum of absolute coefficients in
any of these systems is at most
$n^m exp(O(n))$. Indeed each derivative
costs at most $n$, the factorials sum
the costs $O(n)^(2k)$ to $exp(O(n))$,
the translations are bounded and
$1/h<=n$.

#pagebreak()
= The transverse field

By (9) of the #at, each homogeneous
harmonic part of degree $l$ has weighted
sum bounded by $(2l+1) 2^(l/2) M_l$ times
its supremum on the sphere. Thus by (2)
our weighted sum after division by $W$
has modulus at most $exp(-c_6 n log n)$
for some $c_6>0$. The same type of
error removes the extra list by tiny
weights or shifted minimum degrees,
since $m=o(n)$.

On each tube label this test contributes
$
 (Y_i)_±^m sum_(k>=0)
   frac(m! (-L^2/4)^k norm(Y_i)^(2k),k!(m+k)!) v_(i,j+2k).
$
On retained labels the part through
$j+2k<=J'$ is the corresponding entry
of (26). All discarded terms together
per label cost at most $C^m exp(-c_4 R)$
by (25) and $m!/(m+k)!<=1/k!$.
Choosing $a_4$ sufficiently small and
allowing polynomial factors proves (26).

Use the matrix kernel of pages fifteen
and sixteen of the #tw on $CC$,
$
 G(z)=frac(1,2 pi) sum_(k>=0)
     frac((-T/4)^k abs(z)^(2k),(k!)^2)
        (log abs(z)-sum_(p=1)^k 1/p).
$
Define the real field $U$ and the
two-block vector $F$ by
$
       U(z)=sum_i G(z-Y_i) v_i, quad F=(U,L^(-1) dz U)
$
using only retained labels. From now
on $F$ is this field, with
$dz=(partial_x-ii partial_y)/2$ and
$db=(partial_x+ii partial_y)/2$
in the transverse plane.

#pagebreak()
= Exterior and interior estimates

The kernel is a fundamental solution
of $Delta+T$ by the radial Laplacian.
We have
$
                norm(F)<=exp(-c_7 R) quad (4C<=abs(z)<=5C)    quad (27)
$
for some $c_7>0$. Indeed the expansions
on page sixteen of the #tw express
the field there in the sums on page
twenty-two with matrix coefficients of
norm at most $exp(O(L))(2C)^(-m)$.
They follow by expanding in independent
complex $Y_+,Y_-$ on the bidisk of
radius $2C$, using the equation to
recover mixed coefficients from the
two axes. Each sum before multiplication
by this coefficient costs at most
$n^(O(1)) C^m exp(O(L))$ by (20), (23)
and the factorials. Use (26) for the
low modes and sum the geometric tail.
Since $L+log n=o(R)$, this proves (27).

Everywhere on $abs(z)<=6C$ off the
sources the series gives
$
 norm(F(z))<= n^(O(1)) exp(O(L))
                    (1+1/dist(z,cal(Y)))                    quad (28)
$
where $cal(Y)$ is the finite nonempty
set of retained positions. At each
$Z in cal(Y)$, for fixed $n$,
$
 lim_(z->Z) (z-Z) F(z)=frac(1,4 pi L)
                           (0,sum_(Y_i=Z) v_i).              quad (29)
$
Indeed $G$ has leading term
$(log abs(z))/(2 pi)$ times the identity
at zero with remaining terms tending
to zero also after first differentiation.
The sum in (29) includes all retained
labels there. Its first coordinate is
positive and its norm is at most twice
that coordinate, by (23).

#pagebreak()
= A circle of positive residues

There is a fixed $0<a_5<1/4$ such that
on every circle
$
  abs(z-Y_*)=r, quad a_5/N<=r<=2a_5/N
$
avoiding $cal(Y)$ we have
$
                 max log norm(F)>=-O(log n).                quad (30)
$
We give the details as the circle can
enclose other sources. Off the sources,
$
    db F=(overline(dz U),-T U/(4L)), quad
                         norm(db F)<=L norm(F).
$
Use a measurable matrix $Q_0$ of norm
at most $L$ sending $F$ to $db F$ and
zero on its orthogonal complement,
using zero at zeros and poles. On the
disk of radius $3 a_5/N$ about $Y_*$
solve
$
 db M=-M Q_0, quad norm(M-I)<=1/10
$
as on pages nineteen and twenty of the
#at. The Cauchy integral costs at most
$12 a_5/N$ on bounded matrix functions
in operator norm. Thus for $12 a_5 B<=1/12$
the integral equation is a contraction
with a continuous solution as claimed.

Then $M F$ is holomorphic off the
sources by the distributional product
rule, with at most simple poles by
(29). In $4 pi L M F$ take coordinate
zero of the second block. By (29)
the real part of each residue is at
least $4/5$ of the sum of $v_(i,0)$
there. At $Y_*$ this is at least
$exp(-O(log n))$ by page nineteen.
Integrating on the circle proves (30)
since $L r$ is bounded.

#pagebreak()
= A superharmonic function

Use the corrected logarithm on pages
seventeen and eighteen of the #tw
on the disk $abs(z)<6C$. Namely
$
            V=log norm((F,exp(-n)))+D_0
$
is subharmonic off $cal(Y)$ for a
continuous real correction $D_0$ with
$abs(D_0)<=C_(14) (L+L^2)$. This follows
there from $norm(db F)<=L norm(F)$,
by the distributional lower bound for
the Laplacian of the log by a divergence
of a bounded field minus $2 L^2$, then
subtracting the potential of this
divergence and adding $L^2 abs(z)^2/2$.

Fix a cover and radii as in (4).
Decrease $c_2$ if needed so $c_2<1/10$.
Ignore disks meeting no retained point,
which can only decrease $A,e_*$. Denote
the remaining centers by $Z_j$. Outside
the closed disks $abs(z-Z_j)<=3r_j/2$
all source distances are at least
$exp(-e_*)/2$. By (28) we can take
$
             E=C_(15) (N^2+log n+e_*)>=1
$
so that $V<=E-1$ in this part of the
disk. By (27) and $L^2=o(R)$ we have
$V<=-c_7 R/2$ on the exterior annulus,
decreasing $c_7$ if necessary.

In the complement of the closed small
disks use
$
                W_0=min(c_7 R/3,E-V)
$
up to $abs(z)=5C$, and extend it by
$c_7 R/3$ outside. This is a continuous
positive superharmonic function, since
it is constant across the join and a
minimum preserves superharmonicity.
It is at least one for large $n$.

#pagebreak()
= An energy estimate for escape

Write $u=log W_0$. For every real compactly
supported Lipschitz function $chi$ in
the open domain of $W_0$,
$
        integral chi^2 norm(grad u)^2
                      <=4 integral norm(grad chi)^2 .       quad (31)
$
Use planar area measure. Indeed for
smooth positive superharmonic functions,
$Delta u<=-norm(grad u)^2$. Integrate
against $chi^2$ and use Cauchy-Schwarz.
For the stated function convolve locally
with a smooth nonnegative approximate
identity. On compact subsets the logs
converge uniformly by continuity. The
bound with a cutoff equal to one on
each compact gives locally square
integrable weak derivatives by weak
compactness. Lower semicontinuity then
gives (31) for every indicated $chi$.

For each $j$ take a cutoff equal to zero
up to radius $2 r_j$ around $Z_j$ and
one from radius $s_j$ on, interpolating
linearly in log radius. Its energy on
the plane is $frac(2 pi,log(s_j/(2r_j)))$.
The minimum of these functions thus
has energy at most $2 pi A$, by taking
an active gradient almost everywhere.
We can cut off again at infinity at
arbitrarily small energy cost by a
radial cutoff falling from one to zero
over arbitrarily large log length,
well outside all these disks.

Since $u$ is constant near infinity,
(31) proves
$
              integral_D norm(grad u)^2<=8 pi A,             quad (32)
$
where $D$ is the complement of all
closed disks of radii $s_j$. In
particular there is no additive
constant in this estimate.

#pagebreak()
= A path and a full circle

Use polar coordinates $r,theta$ about
$Y_*$. Take $c_2$ in (4) sufficiently
small compared with $a_5$. Among
angles going out from radius $a_5/N$
to radius $7C$, at least half miss all
closed disks of radii $s_j$. Indeed if
a disk reaches such a radius its center
is at distance at least $a_5/(2N)$,
and its angular cost is $O(N s_j/a_5)$.
Also at least half the radii in
$[a_5/N,2a_5/N]$ give full circles in
$D$ since the total excluded length is
at most $2 sum_j s_j$.

In coordinates $l=log r,theta$, the
energy integral is unchanged, with
integrand $abs(partial_l u)^2+
abs(partial_theta u)^2$ in these
variables. We may use absolutely
continuous restrictions on almost
every coordinate segment lying inside
$D$, by the one-dimensional Sobolev
property and Fubini in coordinate
rectangles. These representatives
agree with the continuous function.
By (32) and averaging we can choose
one of the good rays with integral
of $abs(partial_l u)^2$ in $l$ at
most $C_(16) A$, and one good circle
with integral of $abs(partial_theta u)^2$
in $theta$ at most $C_(16) A$. Indeed
the good radii have positive log length
bounded below uniformly.

Follow the ray from $7C$ to this circle,
then travel around it. The total length
in these coordinates is $O(log(2N))$.
Cauchy-Schwarz gives everywhere on the
circle
$
       u>=log(c_7 R/3)-C_(17) sqrt(A log(2N)).                quad (33)
$

#pagebreak()
= Conclusion

At some point of this circle, (30) and
the correction bound give
$
      V>=-C_(18) (N^2+log n), quad
         W_0<=E-V<=C_(19) E .
$
Combine this with (33) and the definition
of $E$ to get (5). This finishes the
proof of the local obstruction.

The argument needs just one good ray
from an annulus and one circle on which
integration can detect the chosen
positive residue. Neither the good ray
nor the other sources enclosed by this
circle must be known in advance.
The logarithm in (32) is applied to a
positive superharmonic function formed
from a corrected log norm. In particular
a fixed loss in (33) costs a multiplicative
factor in (5).

One other consequence concerns very
small groups of transverse positions.
Suppose the tube can be covered by disks
in $Y$ of radius $exp(-n^a)$ for fixed
$0<a<1$. Use
$
 Lambda_(n,a)=log frac(n,N^2+n^a), quad
 d=delta=delta_0=exp(-Lambda_(n,a)/2).
$
These scales satisfy page three.
We must have at least
$
                 c_a frac(n^a Lambda_(n,a)^2,log(2N))
$
disks along the subsequence of failure.
Indeed if there are at most
$n^a (log n)^3$, one can use
$s_j=exp(-n^a/2)$ in (4). Now
$A=O(m/n^a)$ while
$log(frac(R,N^2+log n+e_*))$ is
$Lambda_(n,a)/2+o(1)$. Apply (5).
The positions within each disk can
be arbitrary.

#pagebreak()
= A local example with distinct offsets

Use $h=n^(-2/3)$, $d=n^(-1/12)$,
$delta_0=delta=d$ and set
$m=floor(log n)$. Use $J=floor(n/(2m))$
uniform axial rows $t_i=i/(2J)$ for
$1<=i<=J$, placing $m$ labels per row.
In each consecutive block of
$ceil(2J d)$ rows choose an arbitrary
rotation of a regular $m$-gon of radius
$1/log n$ centered at zero in $Y$.
Place the labels in each row within
$n^(-1)$ of its respective vertices.
Use perturbations making all offsets
distinct. The last block can be shorter.

Assign weight $exp(-n(1+t_i))$ to each
label in row $i$ and put the remaining
weight at the origin in the extra list.
The norm, normalization and finite depth
conditions hold for large $n$. Every
fixed multiple of the axial length $d$
meets only boundedly many blocks and
therefore requires $O(log n)$ disks
of radius $n^(-1)$ in $Y$. The local
application on page five with
$tau=2/3$ proves (1), independently
of the rotations.

Here the limiting active positions in
the #sc collapse to zero in $Y$.
Indeed the axial normalized counts
converge to length measure on $[0,1/2]$
and the marks $exp(H_i)$ follow the
continuous function $exp(-1-t)$.
The extra logarithmic mark there also
converges to its limiting value on the
interval, since the smoothed kernel
has variation and absolute supremum
$O(log n)$ and the mesh is $O(m/n)$.
Removing its smoothing costs a quantity
tending to zero by log integrability.
The single limiting transverse position
has a positive count atom at almost
every interior row coordinate, consistent
with that necessary condition.

#pagebreak()
= Scope of the proof

The bounded number regime for rival
axes in #aj is also allowed under
its stated geometry and weight hypotheses,
applying the present tube and witness
conditions to the positive chosen list
with its normalization. In fact (7)
there supplies under failure of (1) the
same kind of bound as (2) on the chosen
list for degrees from any sufficiently
small fixed multiple of $n$ up to
$eta n$, with a possibly smaller fixed
constant in the exponent.

For the contour on page eight use
(15) there in place of $F$, subtracting
the Laurent terms below a cutoff smaller
than $beta_* n/2$. The divided differences
then use only the high degrees since
$Q$ vanishes at zero to at least this
order. The rectangles avoid zero.
The harmonic tests on page twenty-two
already have this minimum degree and
their coefficient cost is $exp(o(n log n))$.
The rest of the argument uses only the
chosen list. Thus the obstruction on
this list is necessary for failure on
the entire array.

In the growing number regime of #aj,
use (8) there and restrict to scales on
page three satisfying in addition
$
                         d sqrt(log n)->0.
$
The scalar errors still beat every
fixed exponential by the coefficient
cost $exp(O(n))$. The harmonic tests
now cost
$
               exp(O(n)+O(n d log n))
                    =exp(o(n sqrt(log n))),
$
since $m<=a_4 R$ on page twenty-two.
This suffices in (26), with the same
subsequent arguments. Thus in this
range the local obstruction still holds
subject to the extra scale condition.

#pagebreak()
= Consequences with other axes

In particular, take the growing number
regime on page two of #aj. Its hypotheses
include a lower bound $n^(-A)$ on the
distance of each other unit direction
to the chosen line and the relative
tube widths of (2) there. They allow
a suitable constant times $log log n$
other axes and even complex weights
on them.

On the positive list impose page two
here with
$
   N^2=o(frac(n,sqrt(log n))).
$
Then (1) for the full list follows if
the chosen tube list lies on
$
             o(frac(n,sqrt(log n) log(2N)))
$
lines parallel to its axis. Indeed take
$d=delta=delta_0=u_n/sqrt(log n)$ where
$u_n->0$ sufficiently slowly. Then
$N^2+log n=o(n d)$ and the line count
is $o(frac(n d,log(2N)))$. Also
$h<=d^2$ eventually by slowing $u_n$
if necessary. This contradicts the
exponential radius obstruction under
failure, exactly as on page five.

For the #sl take inverse positions with
positive weights proportional to
$q_i/d_i$. If the normalizing sum is
at least $exp(-o(n log n))$, (1) gives
its moment input for $E=c' n log(n+2)$
at every fixed $c'>0$. All other chart
and branch hypotheses remain necessary
for that application.

No bound on the unrestricted count
follows here. In a window of length
$d$ at the selected position there can
still be order $n d$ distinct offsets,
each of appreciable depth. The cover
inequality can accommodate that many.
The smallness of $n h^2$ and
the witness of finite depth remain
hypotheses.
