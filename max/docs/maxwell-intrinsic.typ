#set document(title: "Quadratic oscillation on a smooth Coulomb branch")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.5pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Quadratic oscillation on a smooth branch

Let $V(X)=sum_i q_i / norm(X-p_i)$ and $F=-nabla V$, with $X=(x,y,z)$.
At complex arguments use the bilinear square of the distance under
the square root and take the branch positive at the origin. Norms on
complex vectors are Euclidean.

*Theorem (paper proof).* For $m>=4$ and odd $n>=3$ there are
$
 N=2(m+n+5)
$
distinct sites on the unit sphere, with half the charges $+1$ and half
$-1$, and with pairwise distances at least $c/N$. The sites depend
analytically on a real parameter $epsilon$ near zero. All constants
$c,C,rho>0$ below are absolute. The permitted size of $epsilon$ may
depend on $m,n$.

In a fixed neighborhood of zero the equations $F_x=F_y=0$ define a
single smooth graph $gamma(z)=(x(z),y(z),z)$, holomorphic on $abs(z)<rho$.
The transverse Hessian of $V$ has a uniformly bounded inverse and is
indefinite on the real graph. Both the graph and its first derivative
are uniformly bounded. Put $f(z)=F_z (gamma(z))$.
- At $epsilon=0$ the origin is an isolated equilibrium with field
  derivative of rank two. The function $f$ vanishes to order $m n-1$ there.
- For every sufficiently small $epsilon>0$ there are exactly $m n-1$
  equilibria in the ball of radius $2 epsilon$ about zero. They are all
  regular and have alternating determinant signs in order of height.
- Even on the same graph, with distances measured in ambient space,
  a single doubling gives
  $
    max_(z in RR, norm(gamma(z)-gamma(0))<=2 epsilon) abs(f(z))
    >= (7/6)^(m n-1)
    max_(z in CC, norm(gamma(z)-gamma(0))<=epsilon) abs(f(z)) > 0 .
  $

For comparable $m,n$, this requires an exponent of order $N^2$ in
any uniform bound on this intrinsic growth. On ambient balls all
constant projections have growth of order two even after subtracting
an affine function. The estimate on pages 6 and 7 also allows
*polynomial direction fields* of degree up to $c min(m,n)$.

The construction composes two Chebyshev polynomials through the two
transverse equations. It concerns signed charges. The total count
outside the small ball is unrestricted.

#pagebreak()
= Three groups on the unit sphere

The first eight sites give a fixed potential $B$. At each of the two
heights $h=1/3,2/3$ take the four sites
$
  (u r_h,v r_h,h), quad r_h=sqrt((1-h^2)/2), quad
  q=u v, quad u,v in {-1,1}.
$
They affinely span space. The potential is odd in $x$ and in $y$,
and its expansion begins
$
  B=a x y + alpha x y z + O(norm(X)^4), quad
  a=12 sum_h r_h^2=26/3, quad alpha=60 sum_h h r_h^2=20 .
$
These coefficients follow by expanding
$(1-2p dot X + X dot X)^(-1/2)$.

== An odd potential for the inner polynomial

Set $l=n+1$. For $0<=j<l$ take the following two sites, with $u=plus.minus 1$,
$
  (0,u sin phi_j,cos phi_j), quad q=u(-1)^j, quad
  phi_j^0=(j+1/2) pi/l .
$
The angles start at $phi^0$. Write $J$ for their potential. It is odd
in $y$ and even in $x$. Its derivative on the axis is
$
 A(z)=J_y (0,0,z)
 =2 sum_(j=0)^(l-1) (-1)^j sin phi_j
    (1-2 z cos phi_j + z^2)^(-3/2).
$
The coefficient of $z^k$ is a fixed linear combination of the sums
$S_i=sum_j (-1)^j sin(i phi_j)$ for $1<=i<=k+1$, with nonzero last
coefficient. Indeed the binomial series gives $sin phi$ times a
polynomial of degree $k$ in $cos phi$, and
$sin(i phi)/sin phi$ has degree $i-1$ with nonzero leading term.

At the starting angles $S_i=0$ for $1<=i<l$, and $S_l=l$. This
follows by summing the geometric series over all $2l$ reflected
vertices of the alternating polygon. Consequently $A(z)$ starts
with $beta z^n$ for some $beta != 0$. The first $n$ coefficients,
through degree $n-1$, are independent local coordinates after
freezing one suitable angle. Indeed the derivative matrix for the
first $n$ sine sums has entries $i(-1)^j cos(i phi_j^0)$. A row
relation would give a polynomial of degree at most $n$ vanishing
at the $n+1$ distinct cosines. Independence of the cosine polynomials
rules this out. Freeze the column outside any invertible minor.

#pagebreak()
= An even potential for the outer polynomial

Take an equatorial polygon with sites $(cos theta,sin theta,0)$.
Use the angles $theta_0=0$, $theta_m=pi$, and $plus.minus theta_j$
for $1<=j<m$, with charge $(-1)^j$ for each angle of index $j$.
Start at $theta_j^0=j pi/m$. Its potential $E$ is even in $y$.

Write $C_k$ for the signed sum of $cos(k theta)$ over these $2m$
vertices. Always $C_0=0$. Initially $C_1,...,C_(m-1)$ vanish and
$C_m=2m$. The first $m-1$ nonconstant sums are independent local
coordinates. Their Jacobian has entries $-2k (-1)^j sin(k theta_j^0)$.
Dividing each column by the nonzero sine of its angle reduces
invertibility to polynomial interpolation at $m-1$ distinct cosines.

In $E(x,0,z)$ the coefficient of $x^k$ for $k>=1$ is
$
  c_k (z) C_k + sum_(i<k) c_(k i) (z) C_i, quad c_k (0)>0 ,
$
with fixed analytic coefficients. Expand the kernel in $x$ and use
the cosine polynomials as on page 2. The top power of $cos theta$ has
positive coefficient at zero. Put $d=2m c_m (0)$.

== Prescribing the two polynomials

Let $T_j (cos t)=cos(j t)$. For $j>=1$ its leading coefficient is $2^(j-1)$
by the cosine recurrence. Choose
$
 M(t)=beta 2^(1-n) T_n (t), quad L=-beta 2^(1-n)/a, \
 P(X)=d L^m 2^(1-m) (T_m (X/L)-T_m (0))=sum_(k=1)^m P_k X^k .
$
In particular $P_m=d$. Write $delta=epsilon^n$. By the analytic
inverse function theorem choose the angles so that
$
 [z^k] A(z)=epsilon^(n-k) [t^k] M(t) quad (0<=k<n), \
 C_k=delta^(m-k) frac(P_k,c_k (0)) quad (1<=k<m).
$
Here brackets extract a coefficient. These are exactly $n+m-1$
conditions on the same number of angle variables. All return to
their starting values at zero.

At the starting values the odd polygon misses the equator by at least
$sin(pi/(2l))$ in height because $l$ is even. Consecutive chords
in each polygon have length at least $2/l$ or $2/m$ respectively.
The fixed group stays a positive distance from both planes. Small
perturbations preserve at least half the minimum gap.

#pagebreak()
= The critical values on the graph

Write $V=B+J+E$. On a fixed small complex ball the starting polygons
have potentials bounded by $C 2^(-min(m,n))$, also for derivatives
through order four. Indeed their signed sums kill all angular
frequencies below $l$ or $m$ by a geometric series. On $norm(X)<=1/8$
the binomial series has ratio in magnitude at most $17/64$, and
its term of index $j$ has frequencies at most $j$. Sum the tails
including the vertex count, then use Cauchy estimates on a smaller
ball. By continuity the same bounds with twice the constant hold for
sufficiently small perturbations.

The transverse Hessian at zero initially has diagonal zero and
off-diagonal $a$. On a fixed small ball it stays within $a/4$ in
operator norm of this matrix $H$, by the derivative bounds, after
shrinking the perturbation. Thus $w mapsto w-H^(-1) nabla_w V(w,z)$,
$w=(x,y)$, is a contraction. It maps a fixed closed ball in $w$
into itself for all $abs(z)<=2rho$ after reducing $rho$ and $epsilon$,
since its value at $w=0,z=0$ tends to zero. This gives the unique
holomorphic graph and the uniform derivative bounds.

Use the substitution $(x,y,z)=(delta X,delta^(m-1) Y,epsilon t)$.
On every fixed complex compact set the scaled potential satisfies
$
  delta^(-m) V(delta X,delta^(m-1) Y,epsilon t)
    -> Y (a X+M(t))+P(X). quad (1)
$
Indeed $B+J$ is odd in $y$ with linear coefficient
$A(z)+(a+O(z))x+O(x^2)$. In $E$ the terms involving $y$ are
$O(y^2)$. In the coefficient of $x^k$ on page 3 each lower mode
$i<k$ contributes $O(delta^(k-i))$ after scaling for $k<=m$.
Higher powers give a vanishing remainder. The scaled series extend
holomorphically through $epsilon=0$ by the same expansions.

The limiting transverse equations have the unique solution
$X=L T_n (t)$, $Y=-frac(P' (X),a)$ with Jacobian determinant $-a^2$.
The implicit function theorem on compact $t$-disks gives convergence
of the rescaled graph to this solution. The local solutions agree by
uniqueness in the original ball. Hence on the graph the scaled potential
converges to $d L^m 2^(1-m)(T_(m n) (t)-T_m (0))$ by cosine composition.
Its derivative in $t$ is $-epsilon delta^(-m) f(epsilon t)$.
Holding the sites fixed at their starting positions instead gives
(1) with $M=beta t^n$ and $P=d X^m$. The reduced limit is then
$d(-beta/a)^m t^(m n)$, proving the asserted order.

#pagebreak()
= Counting and measuring the oscillation

Write $K=m n$. The derivative $T'_K$ has exactly $K-1$ simple zeros,
at $cos(j pi/K)$ for $1<=j<K$, by differentiation of the cosine
identity. The convergence on page 4 holds with derivatives.
Consequently the scaled derivative has exactly one simple real root
near each of these zeros and no others on $[-2,2]$. Use strict
monotonicity in disjoint small intervals and uniform nonvanishing on
their complement. All corresponding points have norm below
$2 epsilon$ since their transverse coordinates are $o(epsilon)$.
Every zero there must lie on the graph. The determinant of $D^2 V$
is the transverse determinant times the second derivative of the
reduced potential, by differentiating the transverse equations and
taking the Schur complement. This proves regularity and alternation.

Put $U_j=T'_(j+1)/(j+1)$. The sine identity gives $U_0=1$, $U_1=2t$,
$U_(j+1)=2t U_j-U_(j-1)$. Hence
$
  max_(abs(t)<=1) abs(U_j (t)) <= (5/2)^j, quad U_j (7/4)>=3^j .
$
For the second inequality consecutive terms increase by at least a
factor of three by induction. A point within $epsilon$ of $gamma(0)$
has $abs(z)<=epsilon$, while $gamma(7 epsilon/4)$ is within
$2 epsilon$ of $gamma(0)$ by the scaled graph convergence.
The lower limit of the ratio is bounded below by $(6/5)^(K-1)$, giving the
strictly smaller base on page 1 for small positive $epsilon$.

== Quadratic ambient growth

For $g=b dot F-L$ with constant $b in CC^3$ and affine $L$ put
$
 W_"k" (X,r)=max_(Y in "k"^3, norm(Y-X)<=r) abs(g(Y)), quad
 "k"=RR " or " CC .
$
For every real $X$ with $norm(X)<=rho$ and $0<r<=R<=rho$ we have
$
 W_RR (X,r)>=c norm(b) r^2, quad
 W_CC (X,R)<=C(R/r)^2 W_RR (X,r). quad (2)
$
Initially the cubic term is precisely $alpha x y z$, since both
polygons kill all degrees below four. Its directional derivatives
recover the three components of $b$ in the mixed quadratic terms.
By the uniform bounds and continuity, some real unit direction $v$
therefore has $abs(D^2 g(X)[v,v])>=c norm(b)$. Use the central
second difference with step $r$ for the lower bound, reducing $rho$
to absorb $O(norm(b)r^3)$. First differences then give
$r norm(D g(X))<=C W_RR (X,r)$. Taylor expansion through first order
on the complex ball proves (2).

#pagebreak()
= Polynomial directions in the ambient space

*Theorem (paper proof).* In the same examples take any complex
polynomial vector $b(X)$ and scalar $L(X)$ of degree at most $D$.
For $g=b dot F-L$ use the same maxima as on page 5. If
$D+1<=c min(m,n)$ then, on the same range of balls,
$
 W_CC (X,R) <= (C R/r)^(C(D+1)) W_RR (X,r). quad (3)
$
Unless both polynomials vanish identically, the small maximum is
positive. Together with page 1 this excludes a bound for the
intrinsic exponent that is linear in the worst ambient exponent,
even for this enlarged family of tests of linearly growing degree.

== A lower bound from eight fixed sources

Write $F_star=-nabla B$ and $g_star=b dot F_star-L$. Normalize the maximum
of $norm(b)+abs(L)$ on a fixed complex ball of radius $s$ at zero to
one. On any larger fixed compact set the polynomials are bounded by
$C^(D+1)$ by Cauchy estimates on complex lines from zero.

For each fixed site take a loop in $CC^3$ based at zero on which
continuation flips precisely its own square root. Indeed on the
line $t e$ for a generic real unit $e$ the quadratics
$1-2(e dot p_i)t+t^2$ have pairwise disjoint simple roots, since
the eight dot products are distinct and of modulus below one.
Loop around one root while avoiding the others. Take $s$ so small
that the complex balls of radius $4s$ along these finitely many
loops miss every zero of the eight quadratics, and $s<=rho$.
Choose finite chains of centers on the loops at spacing below $s$,
so each intervening arc stays in the first ball of radius $s$.
On the enlarged balls each continued branch satisfies
$abs(g_star)<=C^(D+1)$.

Write $u$ for the initial maximum of $abs(g_star)$ at radius $s$.
At each step the maximum on the next $s$-ball is bounded by the
geometric mean of the present $s$- and $4s$-maxima by the three-circle
inequality on complex lines. Thus at the base after continuation
it is at most $C^(D+1) u^lambda$ for an absolute $lambda>0$,
taking $u<=1$ as the other case is immediate.
Subtracting the initial value isolates
$2q_i b(X) dot (X-p_i)$ divided by the cubed distance, up to sign.
The differences of the site vectors span space. Hence both $b$ and
then $L$ on the base ball are bounded by $C^(D+1) u^lambda$.
Normalization yields $u>=exp(-C(D+1))$.

#pagebreak()
= Passing to all smaller real balls

On the base ball the two added polygons change $g_star$ by at most
$C 2^(-min(m,n))$ by page 4. Under the stated degree restriction
this is at most half the lower bound. Thus for $norm(X)<=rho$,
writing $M(t)=W_CC (X,t)$, we have
$
  M(2rho)>=exp(-C(D+1)), quad M(4rho)<=exp(C(D+1)).
$
Here $rho$ was chosen small enough for all these balls to remain
inside the fixed domain of the estimates on page 4.
Convexity of $log M(t)$ in $log t$ gives
$
 M(R) <= (R/r)^(C(D+1)) M(r) quad (0<r<=R<=2rho). quad (4)
$
For completeness, on a complex line the three-circle inequality
follows by the maximum principle on an annulus applied to
$g^a t^(-b)$ with positive integer $a$ and integer $b$, where $t$
is the line coordinate. Approximate the slope between the two log
maxima by $b/a$ and take the supremum over lines. This also justifies
the chain estimate on page 6.

== Real values suffice

Take a point $X+u+i v$ attaining $M(r/32)$ with $u,v$ real. The
function $h(t)=g(X+u+t v)$ is bounded by $M(r)$ for $abs(t)<=16$
and by $W_RR (X,r)$ on the real interval $[-1,1]$. Its Taylor
polynomial $Q$ through degree $j>=1$ has error at most $16^(-j) M(r)$
on the unit disk. Any such polynomial satisfies
$
  abs(Q(i)) <= 3^(j+1) max_([-1,1]) abs(Q).
$
Indeed the cosine coefficients of $Q(cos theta)$ are bounded by
twice the real maximum by orthogonality. The cosine recurrence gives
$abs(T_k (i))<=3^k$, and summing proves the estimate. Hence
$
 M(r/32)<=3^(j+1) W_RR (X,r)+(3^(j+1)+1)16^(-j) M(r).
$
Take $j=ceil(C'(D+1))$ with sufficiently large absolute $C'$.
By (4) the last term is at most half the left side. One more
application of (4) proves (3).

The estimates apply to all the perturbed examples after one choice
of the upper threshold for $epsilon$ for each $m,n$. Neither that
threshold nor a lower bound on the spacing of the equilibria enters
the exponent in (3).

#pagebreak()
= How far one rescaling can go

Here is a matching upper bound in a regime that includes the example.
The sites may now have arbitrary distances and arbitrary strengths.

*Theorem (paper proof).* Take a sequence of potentials $V_j$ with a
fixed number $N>=1$ of sites. Translate the centers to zero and rotate
the coordinates as desired. Use positive lengths $a_j>=b_j$ and $s_j$
whose maximum divided by the nearest site distance tends to zero.
Suppose the functions
$
 P_j (X,Y,t)=frac(V_j (a_j X,b_j Y,s_j t)-V_j (0),a_j b_j)
$
are uniformly bounded on the real unit ball. Assume the original
transverse Hessians in $(x,y)$ evaluated at these scaled points
converge uniformly there to a constant invertible matrix $H$.
For example, a fixed limit at zero and uniformly bounded third
derivatives suffice when the lengths shrink to zero.

Pass to a subsequence on which $b_j/a_j -> lambda$ and $P_j -> P$.
Such a subsequence always exists by Theorem 3 of
#raw("maxwell-line-growth.typ"). The convergence holds with all
derivatives on compact complex sets and $P$ is a polynomial of total
degree at most $D=2N$.

The limiting transverse equations $P_X=P_Y=0$ have a unique
polynomial graph $(X(t),Y(t))$ over the whole complex plane. Put
$R(t)=P(X(t),Y(t),t)$. If $R$ is nonconstant, the number of equilibria
in any fixed bounded region of the rescaled coordinates is eventually
at most
$
  D(D-1)-1 . quad (5)
$
The conclusion holds along the chosen subsequence. It also bounds
complex critical points there, counted with multiplicity.

== Proof

When $lambda>0$ the limiting transverse Hessian is constant, with
entries $H_(1 1)/lambda$, $H_(1 2)$ and $lambda H_(2 2)$.
It has the same determinant as $H$. The transverse equations are
linear in $(X,Y)$ with polynomial inhomogeneous terms of degree at
most $D-1$ in $t$. Substituting the solution gives
$deg R<=2(D-1)<=D(D-1)$.

When $lambda=0$, the identities $(P_j)_(X Y)=(V_j)_(x y)$ and
$(P_j)_(Y Y)=(b_j/a_j)(V_j)_(y y)$ in the scaled coordinates give
$P_(X Y)=h=H_(1 2)$ and $P_(Y Y)=0$. These hold everywhere by
polynomial identity.

#pagebreak()
= The unequal scales

Consequently the limiting polynomial has the form
$
 P=Y(h X+M(t))+Q(X,t), quad deg M<=D-1, quad deg Q<=D .
$
If $h=0$ the limiting transverse Hessian would be singular.
In fact its determinant equals $det H$ at every point of the unit
ball because the scaling preserves the determinant even before taking
limits. Equivalently, boundedness of $(P_j)_(X X)$ forces $H_(1 1)=0$
here. Thus $h!=0$, and
$
 X(t)=-frac(M(t),h), quad Y(t)=-frac(Q_X (X(t),t),h), quad
 R(t)=Q(-frac(M(t),h),t).
$
In particular $deg R<=D(D-1)$. This is precisely the composition
that gives $T_(m n)$ on page 4.

In both cases the full critical equations for $P$ reduce to this
graph and $R'(t)=0$. At each complex zero of $R'$ the transverse
Jacobian is invertible. The analytic implicit function theorem and
the local uniform convergence give transverse graphs for all large
$j$ on a smaller disk, converging with derivatives. One can apply
the contraction argument of page 4 about the limiting point. The
derivatives of the reduced potentials converge to $R'$ there, so
Rouché’s theorem on the disk boundary preserves the number with
multiplicity. These are the local multiplicities of the full system
since the transverse equations and $t$ are analytic coordinates.
No other zeros can remain in a bounded region by compactness.
Summing the multiplicities of $R'$ proves (5).

== The remaining case

If the reduced polynomial is constant, the limiting equations vanish
along the graph. In the unequal-scale case this happens precisely when
$
  Q(X,t)=c+(h X+M(t)) S(X,t)
$
for a polynomial $S$, by division in $X$. The change of variable
$Y'=Y+S(X,t)$ removes this term from the limit. It also changes the
original Coulomb kernels by a nonlinear substitution, so the linear
rescaling theorem no longer applies directly.

The quadratic upper bound rules out further independent factors of
growing degree in the oscillation visible after one such rescaling.
It leaves open successive scales with a constant reduced limit, loss
of transverse invertibility, and the unrestricted equilibrium count.
