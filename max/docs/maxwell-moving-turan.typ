#set document(title: "A moving Turán bound and positive rows in a Maxwell tube")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.73em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let st = link("maxwell-shear-transfer.typ")[fixed power argument]
#let at = link("maxwell-axial-tube.typ")[axial tube argument]
#let sl = link("maxwell-scalar-levels.typ")[scalar level argument]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let area = math.op("area")
#let dist = math.op("dist")

= A moving Turán bound

Let $q>=1$ and
$
 F(z)&=sum_(i=1)^q b_i e^(a_i z), \
 M(z)&=max_i (log b_i + Re (a_i z)), \
 &quad b_i>0, quad a_i in CC .
$
Take any disk $B(c,R)$ in the complex
plane, $R>0$. The maximum in $M$ may
change arbitrarily often as the point
in the disk varies.

*Theorem 1.* For $0<delta<=1/2$, outside
a set of area at most $delta pi R^2$ in
this disk,
$
 log abs(F(z)) >= M(z)
          - C_delta q log(2+abs(c)/R).                       quad (1)
$
One may take
$C_delta=C delta^(-1) log(2/delta)$
with an absolute $C$. No separation,
upper frequency or relative coefficient
bound is required.

The cost in $q$ and in the radius
cannot in general be reduced in order.
Take $F(z)=(1+e^z)^(q-1)$ for $q>=2$.
For small $R$ on $B(pi ii,R)$ its
modulus is at most $(2R)^(q-1)$
whereas $M>=0$.

We will apply (1) on two very different
scales to positive Maxwell moments.
The moment theorem starts on page seven.

#pagebreak()
= Recovering a positive term

First suppose $a_1=0$ and $b_1=1$.
We claim that for every $w in CC$, $r>0$,
$
 sup_(B(w,r)) abs(F)
    >= exp(-C q log(2+abs(w)/r)).                             quad (2)
$
Put
$
 B&=1+abs(w)/r, quad N=ceil(4 q B), \
 h&=w/N, quad A_i=e^(h a_i), quad
           Q(t)=product_i (t-A_i).
$
All points $(N+k)h$ for $0<=k<q$
are in the disk. Put $b=1/(8B)$.
There is an $s in [1-2b,1-b]$ with
$
 product_i frac(1+abs(A_i),abs(abs(A_i)-s))
                                 <= (C/b)^q .
$
Indeed average the logarithm in $s$.
For $abs(A_i)>=2$ each summand is
bounded. Otherwise the positive part
of $log(frac(b,abs(abs(A_i)-s)))$ has average
at most two by integration.

Form the polynomial
$
 P(t)=frac(1,2 pi ii)
  integral.cont_(abs(z)=s)
  frac(Q(t)-Q(z),z-t) frac(z^(-N),Q(z)) dif z
$
using the polynomial divided difference
even at $z=t$. At a node $t=A_i$ the
integrand becomes $-frac(z^(-N),z-A_i)$.
The integral gives $A_i^(-N)$ for
$abs(A_i)>s$ and zero otherwise, by
enlarging the contour to infinity.
Coincident nodes cause no difficulty.

#pagebreak()
= A disk estimate with a fixed divisor

Write $P(t)=sum_(k=0)^(q-1) P_k t^k$.
By telescoping the two products the
coefficient sum of the divided difference
is at most $q product_i (1+abs(A_i))$
on the circle. Therefore
$
 sum_k abs(P_k)<=q s^(1-N)(C/b)^q <= (C' B)^q,
$
since $N b=O(q)$. Positivity at the
original origin gives
$
 sum_k P_k F((N+k)h)
   =sum_i b_i A_i^N P(A_i)
   =sum_(abs(A_i)>s)b_i >=1 .
$
This proves (2).

For (1) use coordinates $z=c+R u$.
Write $B=1+abs(c)/R$ and set
$
 L_(i)(u)&=log b_i+Re(a_i z), \
 S_(i)(v)&= {u : M(z)-L_(i)(u)<=v}.
$
Each $S_(i)(v)$ is a closed intersection
of half-planes, possibly empty or all of
the plane. Within the unit disk the area
at distance at most $d<=1$ from its
boundary is at most $C d$, uniformly
in the level and the index. Indeed cut
by the square $[-3,3]^2$. The boundary
needed is contained in the resulting
polygonal boundary, of bounded length
by convexity and coordinate projection.
Cover this by $O(1/d)$ disks of radius
$2d$, also for a segment or point.

Dividing by $b_i e^(a_i z)$ on $S_(i)(v)$
gives a function of modulus at most
$q e^v$. As a function of the original
$z$ it still has positive coefficients
and a unit constant term.

#pagebreak()
= Propagating a small value

Suppose the set
$
 E={u : abs(u)<=1, quad log abs(F(z))<= M(z)-U}
$
has area at least $delta pi$, where $U$
will be the loss in (1). There is a
subset $E'$ of area at least $delta$
such that for $u in E'$ and $0<d<=1$
$
           area(E inter B(u,d))>=c_0 delta d^2 .
$
Indeed delete the maximal dyadic squares
of $[-2,2]^2$ in which the density is
below $delta/16$, losing area at most
$delta$ of $E$. A square containing $u$
of side between $d/4$ and $d/2$ gives
the claim, ignoring dyadic boundaries.

Suppose for such $u$ that
$B(u,d) subset.eq S_(i)(v)$. Apply
submean to
$
         log abs(frac(F(z),b_i e^(a_i z)))
$
on disks of radius $d/2$ about points of
$B(u,d/4)$ in the $u$ coordinate.
Each contains $B(u,d/4)$, where the
indicated fraction of points in $E$
gives the upper bound $v-U$. Elsewhere
on the disk we have $v+log q$.
Consequently throughout $B(u,d/4)$
$
         abs(frac(F(z),b_i e^(a_i z)))
                 <= q exp(v-c_1 delta U).                   quad (3)
$
Here $c_0,c_1>0$ are absolute. With
all $q$ terms present, (2) on a tiny
disk could cost too much. We reduce
the number of terms as the disks shrink.

#pagebreak()
= Levels for removing terms

Take $d_0=A_0=1$ and for $j>=1$ put
$
 d_j=c_2 delta^2 2^(1-j), quad A_j=sqrt(d_j).
$
Take $c_2>0$ small so $sum_(j>=1) C sqrt(d_j)
<delta/2$ with the boundary constant
on page three. Stop at the first $J>=1$
with $A_J q<1$. In particular
$J=O(log(2q))$.

Set $V_0=c_1 delta U/2$ and
$
 V_(j-1)-V_j=C_3 (
       A_(j-1) q log(frac(4B,d_j))+log(2q))
                          quad (1<=j<=J),
$
where $C_3$ is a sufficiently large
absolute constant for (2). We have
$
 sum_(j=1)^J A_(j-1) log(frac(4B,d_j))
                    <= C(log(2/delta)+log B).
$
Also $J log(2q)=O(q)$, so $V_J>=0$
by choosing the constant of (1) large
enough.

Retain successively points $u in E'$
at which at most $A_j q$ sets $S_(i)(V_j)$
meet $B(u,d_j)$. This starts automatically
at $j=0$. We show the area loss at each
step $j>=1$ is at most $C sqrt(d_j)$.
Then points remain at the end. This is
impossible since the maximizing term
at $u$ always provides a meeting set.

#pagebreak()
= The cost of changing divisor

Consider a point retained at step $j-1$.
If $B(u,d_j) subset.eq S_(i)(V_j)$ for
some $i$, use (3) there. Keep just the
terms whose sets met the preceding disk,
including $i$. After division by the
$i$ term, all discarded terms together
cost at most
$
               q exp(V_j-V_(j-1))
$
on the current disk. Indeed the gap
of each discarded term exceeds $V_(j-1)$,
and the divisor's gap is at most $V_j$.
By (3) and $V_(j-1)<=c_1 delta U/2$
the retained sum after division has
modulus at most
$
               2q exp(V_j-V_(j-1))
$
on $B(u,d_j/4)$. In the original
coordinate this disk has radius $R d_j/4$
and center of modulus at most $R B$.
Applying (2) to at most $A_(j-1) q$
terms contradicts the choice of $C_3$.

Thus each meeting set at step $j$ has
boundary within $d_j$ of the point.
Their count on the previous retained
set has integral at most $C q d_j$ by
page three. Deleting where the count
exceeds $A_j q$ costs area at most
$frac(C d_j,A_j)=C sqrt(d_j)$ as asserted.
This proves Theorem 1.

In particular, on a centered disk the
area fraction where $abs(F)<=e^M n^(-c q)$
tends to zero uniformly in $q$ for
each fixed $c>0$. On unit disks at
polynomial distance the loss in (1)
at half area is only $O(q log n)$.

#pagebreak()
= Positive rows in a tube

Use at most $n$ points $a_i=(t_i,X_i)$
in the real unit ball in three dimensions,
with orthonormal coordinates allowed to
vary. Use positive weights $w_i$ of sum
one. With bilinear product and Hermitian
norm put
$
 M_k=sup_(norm(z)=1,z dot z=0)
                       abs(sum_i w_i (z dot a_i)^k).
$
Fix $C>=1$, $gamma>0$, an integer $J>=1$
and
$
 alpha,zeta>=0, quad epsilon>0, quad
                        alpha+zeta+epsilon<1/2.
$
Use $J$ moving centers $c_l in [-1,1]$
including zero. Allow extra labels with
$
 w_i<=e^(-gamma n log n) quad "or" quad
 min_l norm(a_i-(c_l,0))<=n^(-gamma).
$
Partition all remaining labels into
$m=o(n)$ nonempty rows. Use row centers
$b_j in [-1,1]$ and row sizes $q_j$.
For $i$ on row $j$ require
$
 norm(X_i)<=C h, quad h=n^(-1+alpha), \
 abs(t_i-b_j)<=C n^(-1-zeta-epsilon), \
 abs(b_j-b_k)>= max(q_j,q_k)n^(-1-zeta)
                                          quad (k!=j).       quad (4)
$
Finally require some label, possibly
extra, with
$
          abs(t_i)>=n^(-o(1)), quad
                     w_i>=exp(-o(n log n)).                 quad (5)
$
All little-oh hypotheses are along the
sequence, with the displayed parameters
fixed.

#pagebreak()
= Sublinear orders

*Theorem 2.* With these data, for each
fixed $0<eta<=1$ there are integers
$
 frac(eta n,400J)<=k<=eta n, quad
                   M_k>=exp(-o(n log n)).                   quad (6)
$
Consequently there are also integers
$1<=k=o(n)$ with the same little-oh
log cost, by diagonal selection.

For example take $n=m q$, with $m,q$
tending to infinity and $m$ equally
spaced rows in $[-1/2,1/2]$, spacing
$1/m$. Put $q$ labels at each row, with
arbitrary transverse positions in the
stated radius and positive weights as
above. Require (5) and use exact axial
positions. This works for *every fixed*
$alpha<1/2$ with $alpha>=0$, taking
$zeta=0$ and $epsilon$ small. The
spacing can be much smaller than $h$
when $q=o(n^alpha)$. The rows can also
have unequal sizes, even of order $n$.

The #st allows general axial positions
but its fixed power depends on the order
fraction. Here the width exponent does
not shrink as $eta$ decreases. The price
is (4) and the row count, and we give
a little-oh cost at scale $n log n$
rather than a linear cost.

The proof tests a transverse exponential
against many different axial polynomials.
We will use positivity at the original
origin in Theorem 1 even though the
tested frequencies go to infinity.

#pagebreak()
= A witness away from the centers

Suppose (6) fails. Pass to a sequence
with $M_k<=e^(-chi n log n)$ throughout
the interval for fixed $chi>0$. Write
$
 b=frac(eta,100J), quad s=floor(b n/3), quad
              P_(0)(t)=product_l (t-c_l)^(floor(b n)).
$
Put $z_i=t_i+ii (a_i)_2$, $Z_r=sum_i w_i z_i^r$.
For $s<=r<deg P_0$ the projection gives
$abs(Z_r)<=2^(r/2) e^(-chi n log n)$.
On $abs(z)<=12$, away from poles,
$
 P_(0)(z) (sum_i frac(w_i,z-z_i)
             -sum_(r=0)^(s-1) frac(Z_r,z^(r+1)))
 = sum_i frac(w_i P_(0)(z_i),z-z_i)+O(e^(-frac(chi n log n,2))).
$
Indeed in each monomial of the divided
difference the terms with $r<s$ cancel
the subtraction because the order at
zero is at least $s$. The remaining
coefficients and powers cost $e^(O(n))$.

Take a rectangle of heights $plus.minus 4$
over an interval containing the witness
of (5) in its interior and avoiding
zero. On each side of the witness
choose an endpoint at distance between
one quarter and one half of its absolute
axial coordinate. Stay at distance
$n^(-o(1))$ or more from all centers
and at least $n^(-4)$ from all $t_i$.
This is possible by deleting intervals
of total length below half the available
length, using bounded $J$.

#pagebreak()
= Trimming whole rows

Divide the equality by $P_0$ and integrate
around the rectangle. Its boundary has
$abs(P_0)>=exp(-o(n log n))$. By positivity
the residue sum on the left is at least
the witness weight. The distances to the
poles on the right are at least $n^(-4)$.
Thus some label has
$
              w_i abs(P_(0)(z_i))>=exp(-o(n log n)).
$
In particular $w_i>=exp(-o(n log n))$
and $min_l abs(z_i-c_l)>=n^(-o(1))$,
using the bounded locations and fixed
$b$. This excludes both types of extra
label. By (4) the row of this new label
satisfies
$
             w_i abs(P_(0)(b_j))>=exp(-o(n log n)).            quad (7)
$

Transfer every row with
$min_l abs(b_j-c_l)<= n^(-epsilon/8)$
to the extra list. They are all allowed
there on replacing $gamma$ by
$
                gamma_0=min(gamma,epsilon/8)/2 .
$
At least the row in (7) remains. In the
rest of the proof use just the remaining
rows, relabeled in increasing order,
again with count $m$. For these identify
the transverse plane with $CC$, and write
$
 X_i=h Y_i, quad abs(Y_i)<=C .
$
Fix now
$
            2(alpha+zeta+epsilon)<beta<1 .
$
All estimates below are for sufficiently
large $n$, and implicit constants may
depend on the fixed data and proof
parameters, never on the locations,
frequencies in the stated ranges or
relative weights.

#pagebreak()
= A harmonic lift

For $frac(n^beta,2)<=abs(lambda)<=3 n^beta$
and a polynomial $P$ of one variable use
$
 Phi_(lambda)(P)(t,Y)=
  e^(lambda Y) sum_(l>=0)
  frac(1,l!)(frac(-h^2 overline(Y),4 lambda))^l
                           P^((2l))(t).                     quad (8)
$
The sum is finite. This is harmonic in
$(t,X)$ since the Laplacian is
$
         partial_t^2+4 h^(-2) partial_Y partial_(overline(Y)).
$
In fact, on expanding the exponential,
each fixed difference $d=r-l$ between
its index $r$ and the derivative index
$l$ gives a harmonic polynomial. The
transverse differentiation at $(r,l)$
cancels the axial differentiation at
$(r-1,l-1)$, with the difference unchanged.

*Claim.* There exist fixed $v,c_*>0$
such that for every multiple $P$ of $P_0$
of degree at most $eta n/4$, with sum
of absolute coefficients at most
$e^(v n log n)$,
$
 abs(sum_(i " on rows") w_i Phi_(lambda)(P)(t_i,Y_i))
                               <=e^(-c_* n log n).            quad (9)
$
We prove this before choosing the
multiplicities in the polynomials.

Truncate (8) by keeping $d<=floor(u n)$
for small fixed $u>0$. In the expansion
about any $(c_j,0)$, an axial term of
original degree $a$ gives total degree
$a+d$, lying between $a/2$ and $a+u n$
since $2l<=a$. Thus at every center,
including zero, all degrees lie between
$s$ and $eta n$ if $u<=eta/4$.

#pagebreak()
= The two coefficient bounds

Consider the sum of absolute coefficients
in the real variables, after any of these
translations. Up to the common factor
$exp(v n log n+O(n))$, the contribution
for $(r,l)$ is at most
$
             frac(n^(2l),r! l!) (frac(abs(lambda),h))^(r-l).
$
This uses $n^(2l)$ for differentiation,
binomial translation, and ordinary
expansion of $X,overline(X)$, with at
most $O(n)$ total degree.

For $d>=0$ sum using $r!>=l!$ and
$
 (frac(abs(lambda),h))^d<= (3n^2)^(u n), quad
 sum_(l>=0) frac(n^(2l),(l!)^2)<=e^(2n).
$
For $d=-a<0$ use $l=r+a$ and bound
by
$
             frac(n^(2r),(r!)^2)
                    frac((2 n^(1+alpha-beta))^a,a!).
$
The sum costs $e^(O(n))$ since $beta>alpha$.
Hence the coefficient sum of the
truncation is at most
$
              exp((v+2u)n log n+O(n)).
$
Choose $u<=eta/4$ so that
$
        4u<min(chi,gamma_0 b/4).
$
Take $0<v<u$ for now. Apply (9) in
the #at to the homogeneous terms about
zero. They are separately harmonic.
For degree $k$ the weighted sum on
all labels costs at most
$(2k+1)2^(k/2)M_k$ times its unit
sphere supremum. Thus the full weighted
sum is at most $e^(-u n log n)$ in
modulus for large $n$.

#pagebreak()
= Restoring the exponential

For the transferred and original extra
labels use either their tiny weights or
the minimum degree $s$ after translation
to the relevant center. The coefficient
bound then gives at most
$
 n exp((v+2u)n log n+O(n)) n^(-gamma_0 s)
                              <=e^(-u n log n)
$
in all, since $s>=b n/4$ for large $n$.

On the remaining rows restore the
terms $d>floor(u n)$. They have $r>u n$.
At each label their absolute sum is
at most
$
 exp(v n log n)
 exp(frac(C h^2 n^2,4 abs(lambda)))
               sum_(r>u n) frac((C abs(lambda))^r,r!).
$
The middle factor is bounded since
$beta>2alpha$. The last sum is at most
$
              exp((-(1-beta)u+o(1)) n log n)
$
by the factorial bound. Fix
$v=(1-beta)u/4$. This proves (9), for
example with $c_*=v$.

We use $0<kappa<min(eta/8,v/100)$
as an axial degree budget. Introducing
the parameter $lambda$ has shortened
the scale on which we must approximate
a constant. In (8) the derivatives
test a scale of order $frac(h,sqrt(abs(lambda)))$,
strictly smaller than the minimum
spacing in (4). We next make this
comparison uniform over all row sizes.

#pagebreak()
= Three scales for the rows

Write
$
 D&=n^(-1-zeta), quad tau=D n^(-epsilon/2), \
 tau_j&=D sqrt(q_j)n^(-epsilon/4), quad
 H=n^(1+zeta+epsilon/8).
$
Thus $H tau=n^(-3epsilon/8)$ and
$frac(h^2,abs(lambda) tau^2)=o(1)$.
Also $abs(t_i-b_j)=o(tau)$ on row $j$.
For every fixed $K>=1$ and integers
$0<=m_j<=K q_j+1$ we have
$
 frac(tau sqrt(m_j+1),tau_j)&=O_(K)(n^(-epsilon/4)), \
 frac(tau_j,abs(b_j-b_k))&<=n^(-epsilon/4)
                                       quad (j!=k).          quad (10)
$

At each row $j$,
$
 sum_l frac(floor(b n),abs(b_j-c_l))
      +sum_(k!=j) frac(m_k,abs(b_j-b_k))<= C_K H.             quad (11)
$
Indeed for the first sum use the trimming
on page ten. The intervals of radius
$q_k D/4$ about $b_k$ are disjoint.
For $k!=j$ the distance to $b_j$ on
such an interval is comparable to
$abs(b_j-b_k)$. Integrating inverse
distance from $D/2$ to three gives the
second sum $O_(K)(D^(-1)log n)$.

Every center and every other row is
also at distance at least $q_j/H$
from $b_j$, using $q_j<=n$. These
estimates allow Taylor expansion of
a reciprocal even on a large row.

#pagebreak()
= Assigning multiplicities

Fix $n^beta<=abs(lambda)<=2 n^beta$.
Put
$
 W_(j)(lambda)&=max_(i " on " j)
                   w_i exp(Re(lambda Y_i)), \
 L_(j k)&=log abs(b_j-b_k) quad (j!=k), \
 L_(j j)&=log tau_j .
$
Write $W_j=W_(j)(lambda)$ temporarily.
With fixed $K$ to be chosen large, take
real $p_j$ maximizing
$
 sum_j p_j log(W_j abs(P_(0)(b_j)))
       +frac(1,2)sum_(j,k) L_(j k) p_j p_k
$
over the compact set
$
        0<=p_j<=K q_j, quad
        sum_j p_j=min(kappa n,K sum_j q_j).
$
Denote its partial derivatives by
$
       log A_j=log(W_j abs(P_(0)(b_j)))+sum_k L_(j k) p_k .
$
If any index reaches its cap, some
such index maximizes $A_j$. Indeed
transferring mass from a capped index
to any uncapped one cannot improve the
objective to first order. If none
reaches the cap, all positive $p_j$
maximize $A_j$ by the same reasoning.
No concavity is required.

By (7), since $abs(lambda)=o(n)$ and
$L_(j k)>=-2 log n$ for large $n$,
$
        max_j A_j>=exp(-(2 kappa+o(1))n log n).             quad (12)
$
This is why a witness is needed even
though relative weights on the rows
are otherwise arbitrary.

#pagebreak()
= Rounding in axial order

Take integers
$
       m_j=floor(sum_(k<=j) p_k)-floor(sum_(k<j) p_k).
$
They have total at most $kappa n$,
individual discrepancies at most one
and discrepancy at most one on every
consecutive interval. Replace $p_k$ by
$m_k$ in $A_j$ to get
$
 hat(A)_j=W_j abs(P_(0)(b_j)) tau_j^(m_j)
                      product_(k!=j) abs(b_j-b_k)^(m_k).
$
Then $abs(log(hat(A)_j/A_j))<=C log n$
with absolute $C$. The off-diagonal logs
are monotone on each side of $j$ and
bounded by $2 log n$ in modulus. Use
summation by parts on each side and
the direct bound on the diagonal.

For any maximizer $j$ of $A_j$ this gives
$
 hat(A)_k<=n^(C_0) hat(A)_j quad ("all " k), \
 hat(A)_j>=exp(-3 kappa n log n).                            quad (13)
$
These inequalities still hold, for a
fixed absolute $C_0$ large enough and
sufficiently large $n$, after replacing
every $W_k$ by $W_(k)(lambda')$ for any
$abs(lambda'-lambda)<=1$. Indeed each
factor changes by at most $e^C$ in
either direction and (12) had slack.

Fix this $j$ and use
$
 Q_(j)(t)=P_(0)(t)product_(k!=j)(t-b_k)^(m_k).
$
We will test $Q_j$ times a short
correction to make it very flat at
$b_j$. This uses only its distances
to *other* rows and to the centers.

#pagebreak()
= A reciprocal at the selected row

Let $a=epsilon/100$, $L=floor(a m_j)$.
Take $R_j$ to be the Taylor polynomial
through degree $L$ at $b_j$ of
$frac(Q_(j)(b_j),Q_(j)(t))$. Put
$
                           P=Q_j R_j .
$
For $r<=L$ the Taylor coefficient at
order $r$ in $R_j$ is bounded by
$frac((C_K H)^r,r!)$. Indeed on a circle of
radius $s<=q_j/(2H)$ the reciprocal
ratio has modulus at most $exp(C_K H s)$
by (11), using each distance at least
twice the radius. For $r>=1$ take
$s=r/(4K H)$, allowed since $L<=2K q_j$,
and apply Cauchy, enlarging $C_K$.
The constant coefficient is one.
The forward ratio $frac(Q_(j)(t),Q_(j)(b_j))$
has the same coefficient bound at
*every* order by multiplying its
linear factors and using (11).

The polynomial $P$ meets the degree
and coefficient requirements of (9).
Indeed $L<=m_j$ so its degree is at
most $eta n/100+kappa n$. Its
coefficient sum is at most
$
 2^n sum_(r=0)^L (2C_K H)^r <= exp(v n log n),
$
using $H<n^2$, $L<=kappa n$ and the
choice of $kappa$. In what follows
constants in prefactors may depend on
$K$. All exponents giving a saving will
be independent of $K$.

#pagebreak()
= A bound on each complex plane

At the selected row the ratio
$frac(P(t),Q_(j)(b_j))-1$ vanishes through
order $L$ and has coefficients bounded
by $frac((C_K H)^r,r!)$ after another constant
increase. Therefore
$
 sup_(z in CC) e^(-abs(z)^2/tau^2)
       abs(frac(P(b_j+z),Q_(j)(b_j))-1)
                       <= n^(-epsilon (L+1)/4).              quad (14)
$
Indeed at order $r$ the supremum is at
most $(C'_K H tau)^r$ by maximizing a
monomial times a Gaussian and using
$r!>=(r/e)^r$. Sum the tail using
$H tau=n^(-3epsilon/8)$.

Use now any $lambda'$ from page sixteen
and write $W_k=W_(k)(lambda')$ throughout.
For another row $k$, put $d=abs(b_k-b_j)$.
From the linear factors at $b_k$,
$
 W_k abs(Q_(j)(b_k+z))<=
 hat(A)_k (abs(z)/tau_k)^(m_k) d^(-m_j)
                           exp(C_K H abs(z)).
$
The factor $d^(-m_j)$ removes the
missing $j$ roots. For the correction,
by expanding the powers about $b_k$,
$
 abs(R_(j)(b_k+z))<=
                (1+C_K H d)^L exp(C_K H abs(z)).
$
Here use the coefficient bound on page
seventeen and separate the two arguments
in $frac((d+abs(z))^r,r!)$ by the binomial
formula. The finite sum of $frac((C_K H d)^r,r!)$
through $L$ is bounded by the stated
power, also when $L=0$.

#pagebreak()
= Suppression on the other rows

Assume $p_j>=B$ with a large fixed $B$.
Thus $m_j>=p_j/2$. The maximum of
$
      (abs(z)/tau_k)^(m_k) exp(-abs(z)^2/(2 tau^2))
$
is at most one by (10), interpreting
the zeroth power as one. The remaining
half of the Gaussian absorbs both
exponentials on the previous page at
cost at most two by $H tau=o(1)$.

Divide by
$W_j abs(Q_(j)(b_j))=hat(A)_j tau_j^(-m_j)$.
Then (13), (10) and $1+C_K H d<=n^3$
give
$
 sup_(z in CC) e^(-abs(z)^2/tau^2)
       frac(W_k abs(P(b_k+z)),W_j abs(Q_(j)(b_j)))
 &<=2 n^(C_0) (tau_j/d)^(m_j) n^(3 L) \
 &<=n^(-epsilon m_j/8) .                                    quad (15)
$
Here $B$ is large enough in terms of
$C_0,epsilon$, independently of $K$.

Combining (14) and (15), put
$
  G_(k)(t)=frac(W_k P(t),W_j Q_(j)(b_j))-bold(1)_(k=j).
$
With $c_2=a epsilon/16$, for all $k$,
$
            abs(G_(k)(b_k+z))<=
             n^(-c_2 p_j) exp(abs(z)^2/tau^2).               quad (16)
$
This uses $L+1>=a m_j$. In particular
the same loss holds for the target
error and the entire contribution of
each competing row.

#pagebreak()
= What the lift sees

For label $i$ in row $k$, apply Cauchy
to (16) on the circle about $t_i$ of
radius $sqrt(2l) tau$ for $l>=1$.
Since $abs(t_i-b_k)=o(tau)$,
$
 abs(G_k^((2l))(t_i))<=
 n^(-c_2 p_j) frac((2l)! e^(C l),(2l)^l tau^(2l)).
$
For $l=0$ use (16) directly. Thus
$
 abs(sum_(l>=0) frac(1,l!)
  (frac(-h^2 overline(Y_i),4 lambda'))^l
                        G_k^((2l))(t_i))<=3 n^(-c_2 p_j).
$
Use $(2l)!<=l! (2l)^l$ and the geometric
ratio $O(frac(h^2,abs(lambda') tau^2))=o(1)$.

Multiply by $frac(w_i e^(lambda' Y_i),W_k)$
of modulus at most one and sum.
By (8), (9) and (13) we obtain
$
 frac(abs(sum_(i " on " j) w_i e^(lambda' Y_i)),W_j)
 <=3n n^(-c_2 p_j)+
        frac(e^(-v n log n),hat(A)_j)
 <=n^(-c_3 p_j),                                             quad (17)
$
where $c_3=c_2/2$. Indeed $tau_j<1$,
$p_j<=kappa n$ and $kappa<v/100$.
Increase $B$ in terms of $c_2$ if needed.

The same row, $p_j$ and polynomial
work on the whole unit disk about
$lambda$. The normalizing factor in (17)
is the maximum individual modulus
at the *moving* argument $lambda'$.

#pagebreak()
= Two uses of the moving bound

Apply (1) at $delta=1/2$ on the unit
disk in (17) with $q_j$ terms. Since
$abs(lambda)<=2 n^beta$, this yields
$
                  p_j<= C_4 q_j ,
$
where $C_4$ is independent of $K$.
Now fix $K>max(B,C_4)$. If any index
were at its cap, a maximizing one
would be there by page fifteen. This
contradicts the displayed estimate.
Thus $sum_j p_j=kappa n$, and every
row with $p_j>=B$ is maximizing.

Rows with $p_j<B$ account for at most
$B m=o(n)$ in this sum. Those with
$p_j<kappa q_j/4$ account for at most
$kappa n/4$. Thus rows satisfying
both reverse inequalities account for
at least $kappa n/2$, and their $q_j$
sum to at least $kappa n/(2K)$.
For every $lambda$ in the annulus,
therefore, indices satisfying
$
 abs(sum_(i " on " j) w_i e^(lambda Y_i))
          <=W_(j)(lambda) n^(-c_3 kappa q_j/4)                quad (18)
$
have this lower bound on total size.

For each row, by page six its set (18)
has area $o(n^(2beta))$ in the disk of
radius $2n^beta$, uniformly in the row.
Multiply these areas by $q_j$ and sum.
The result is $o(n^(1+2beta))$ whereas
the annulus gives at least
$3 pi n^(2beta) kappa n/(2K)$. This
contradiction proves Theorem 2. Only
the sets (18) needed to be measurable.

#pagebreak()
= Complex weights near other lines

Here is one use of the lower endpoint
in (6). On a sublist $T$ impose Theorem
2, with weights summing to one there.
Use at most $n$ labels in all. Put
arbitrary complex weights on the rest
and require
$
               W=sum_i abs(w_i)<=exp(o(n log n)).
$
Partition these other labels into a
bounded number of lists $T_j$ with
unit axes $e_j$. If $e_0$ is the chosen
tube axis, take
$
 theta_j=dist(e_j,RR e_0)>=n^(-A)
$
for fixed $A>=0$, and index in increasing
order of $theta_j$. For fixed $l>0$
require
$
 dist(a_i,RR e_0)&<=theta_1 n^(-l) quad (i in T), \
 dist(a_i,RR e_j)&<=theta_j n^(-l) quad (i in T_j).
$
The first condition includes all extra
labels on the chosen list. All labels
must be in the unit ball.

Then (6) and the diagonal conclusion
still hold on the full array. Indeed
fix $eta$ and use pages twenty-two to
twenty-four of the #st with $k$ from
(6). In the definition of $U$, replace
$H n$ by $log^+(frac(1,M_(k)(T)))=o(n log n)$
where $M_(k)(T)$ denotes the chosen-list
moment. The construction there uses
only this moment lower bound. By its
(10), $r_0+S_m=o(n)$ and $B_*=o(n log n)$,
using $m$ locally for the number of
other lists. The order condition holds
since $k>=eta n/(400J)$. Its (9) adds
$O(n)+B_*$ to the chosen-list log loss
$log^+(frac(1,M_(k)(T)))$.

#pagebreak()
= Transport in a scalar chart

Use pages twenty-five and twenty-six
of the #st, retaining every chart and
motion hypothesis. In their notation
let $E>=c' n log(n+2)$ for any fixed
$c'>0$. Take the real auxiliary point
$x$ and inverse sites
$
 d_i=norm(p_i-x), quad a_i=frac(s R(p_i-x),d_i^2),
                     quad c_i=q_i/d_i quad (i in S)
$
there, writing $q_i$ now for charges.
Suppose $Z=sum_(i in T)c_i>0$ for a
nonempty chosen list $T subset.eq S$,
with $log^+(1/Z)=o(E)$.
On these sites impose Theorem 2 with
$w_i=c_i/Z$. If $T!=S$ impose also
page twenty-two with the same
normalization on the other sites.

Then the sign transport conclusion
on page three of the #sl holds. Indeed
by diagonal selection some $1<=k=o(n)$
has
$
        log^+ frac(1,M_k^x)+sigma k log(n+2)
                    <=log^+ frac(1,Z)+o(n log n)=o(E)
$
for the unnormalized moment. This gives
(11) in the #st directly. In particular
each input packet has a subharmonic
test with log loss $O(sqrt(n) (log(n+2))^(5/2))$
and positive set covered by
$exp(O(sqrt(n) (log(n+2))^(7/2)))$ packets,
with the common list there.

For fixed tube exponents as in (4) the
same geometry works for every fixed
$c'>0$. The argument leaves open general
axial configurations, losses at smaller
$E$, returns to the chart and the
unrestricted count of equilibria.
