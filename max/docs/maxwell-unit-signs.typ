#set document(title: "Cubically many equilibria from alternating unit charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))

= Cubically many equilibria from alternating unit charges

*Theorem (paper proof).* Let $D>=3$, let $N>=4D-2$ be even and fix
$0<rho<1$. Put $2D$ sites on the unit circle in the $x y$-plane and
$N-2D$ on the unit circle in the $z y$-plane. Give them charges $+1$
and $-1$ in alternating circular order on each circle. One can choose
distinct rational sites so the Coulomb potential
$
 V(X)=sum_j q_j/norm(X-p_j)
$
has finitely many critical points off the sites, all nondegenerate.
Each of the regions
$0<norm(X)<rho$ and $norm(X)>1/rho$ contains at least
$
 B(D) = frac(D(D-1)(D-2),3)
$
of these points. These are simultaneous lower bounds. There may be
further critical points in either region or between them.

If $N>=4D+2$, the sites can be arbitrarily close to the vertices of
two regular polygons of the indicated sizes, with all site distances
at least $1/(2N)$. Thus along the even integers the total count can be
at least $(1/96-o(1))N^3$ with this separation. For $N=4D-2$ or $4D$,
the construction uses close opposite pairs on the second circle.

*Precision.* For $4D-2<=N<=4D+4$ one can achieve the counts, global
regularity and any stated separation with
$O(D^3 log D+D log(1/rho))$ bits per rational coordinate.
The bound concerns existence. It does not require the polygons to
be approximated to an independently prescribed tolerance.

== Context

#link("https://shivakintali.github.io/papers/Maxwell-Cubic.pdf#page=2")[Kintali]
obtains the larger coefficient $1/48$ with variable real charges on
two rays followed by perturbation.
#link("https://hexagonmath.org/pdf/2611.01370v1#page=2")[Besevic, Theorem 1.1]
gives the same count $2B(D)$ at $4D-2$ sites with variable neutral
charges on two great circles. We use his interior and exterior
mechanism and give a common argument for the two local models.

The change here is to keep every strength fixed at $+1$ or $-1$.
Moving the angles lets us prescribe small Fourier moments. To reach
$4D-2$ sites we also use a divided difference of two nearby polygons.
A final perturbation along the circles makes every critical point
regular. For example, $106$ alternating unit charges suffice for at
least $11 thin 700>105^2$ regular equilibria.

#pagebreak()
= Two critical point problems on one scale

Write $X=(x,y,z)$ and $i=sqrt(-1)$. For $1<=m<=D$ define
$
  H_(m)(X) = Re(e^(-i pi/4) (w_m+i y)^m), quad
  w_m = cases(x & "if" m equiv D "mod" 2, z & "otherwise").
$
Fix $2<=k<D$. For each $eta in {0,1}$ we show that
$
 norm(X)^eta (H_(k)(X)+H_(k+1)(X)) quad (1)
$
has at least $k(k-1)$ nondegenerate critical points with $y!=0$.
Use coordinates $t=y$, $u=w_k/t$, $v=w_(k+1)/t$. Define
$
 A_(m)(u)=Re(e^(-i pi/4)(u+i)^m), quad
 A=A_k, quad B=A_(k+1), quad R=sqrt(1+u^2+v^2).
$
Each $A_m$ has degree $m$ and $m$ simple real roots. They are
$cot((j+3/4)pi/m)$ for $0<=j<m$. For $m>=2$ at least one root
lies in $[-1,1]$.

In any product of bounded gaps between consecutive roots of $A$ and
$B$, (1) becomes $abs(t)^eta t^k R^eta (A(u)+t B(v))$.
The unique stationary $t!=0$ is
$
 t=-frac((k+eta) A(u),(k+eta+1) B(v)).
$
The second derivative in $t$ is nonzero and the stationary value is
nonzero. Its log absolute value, up to a constant, is
$
 L(u,v)=eta log R+(k+eta+1)log abs(A(u))-(k+eta)log abs(B(v)).
$

We have $L_(u u)<0$ and $L_(v v)>0$. Indeed
$(log abs(A))''=-sum_(A(a)=0)(u-a)^(-2)<=-1/(2(1+u^2))$
using a root with $abs(a)<=1$. The same estimate holds for $B$.
Both pure second derivatives of $log R$ are at most $1/R^2$ in
absolute value. For each $v$ there is a unique maximizer in $u$,
since $L$ tends to $-infinity$ at both ends. This maximizer depends
smoothly on $v$. The maximum tends to $+infinity$ at the ends of
the $v$-gap, as seen by fixing any interior $u$. Its minimum gives
a critical point with negative Hessian determinant for $L$.

At this point the Hessian of the stationary value is a nonzero
multiple of the Hessian of $L$. It is the Schur complement of the
$t$ entry in the full Hessian, by differentiating the stationarity
equation. Thus the full Hessian is invertible. There are $(k-1)k$
disjoint rectangles, as required.

#pagebreak()
= Nesting the scales and inverting the sphere

Choose a small parameter $tau>0$ and write
$
 b_m=tau^((D-m)^2), quad P(X)=sum_(m=1)^D b_m H_(m)(X).
$
For $2<=k<D$ let $r_k=tau^(2(D-k)-1)$. Then
$
 frac(P(r_k X),b_k r_k^k)
   =sum_(m=1)^D tau^((m-k)(m-k-1)) H_(m)(X)
   -> H_(k)(X)+H_(k+1)(X)
$
as $tau$ decreases to zero. This convergence is in $C^2$ on compact
sets, including after multiplication by $norm(X)^eta$ away from zero.
Each of the finitely many points from (1) persists in its own small
neighborhood by the implicit function theorem. The rescaled
neighborhoods on different scales are disjoint for sufficiently small
$tau$, since $r_k/r_(k+1)=tau^2$. Thus each of $P$ and $norm(X) P$
has at least $sum_(k=2)^(D-1) k(k-1)=B(D)$ regular critical points
away from zero. Fix such a $tau$.

== The required approximation

It suffices to obtain potentials $V_s$ for the stated unit charges,
with $s$ tending to zero through positive values, such that for a
constant $C>0$
$
 frac(V_(s)(s X),C s^D) -> P(X) quad (2)
$
in $C^2$ on compact sets. Indeed, stability of regular critical
points gives at least $B(D)$ for $V_s$ in $0<norm(X)<rho$. Here and
below $C^2$ stability also follows by applying the implicit function
theorem with the function in $C^2$ on a closed ball as parameter.

Every site is a unit vector. Consequently inversion $J(X)=X/norm(X)^2$
satisfies
$
 V_(s)(J(X))=norm(X)V_(s)(X).
$
Multiplying (2) by $norm(X)$ and using $J(s X)$ now gives at least
$B(D)$ critical points in $norm(X)>1/rho$. Invertibility of the
Hessian at a critical point is invariant under this smooth change
of coordinates. The exterior points come from a different critical
point problem in the small ball. We do not assume that inversion
carries a critical point of $V_s$ to another one.

#pagebreak()
= From Fourier moments to the small ball

Use the coordinate function $w=x$ or $w=z$, respectively. Parametrize
the site by $(w,y)=(cos theta,sin theta)$ with the third coordinate
zero. Write
$
 M_m=sum_j q_j e^(-i m theta_j), quad
 h_m=2 binom(2m,m)/4^m quad (m>=1).
$
The sum here runs over one circle, where $M_0=0$. For a single site
$p(theta)$ the kernel at $s X$ is
$
 (1-s((w+i y)e^(-i theta)+(w-i y)e^(i theta))+s^2 norm(X)^2)^(-1/2).
$
In the coefficient of $s^m$ the largest Fourier frequencies are
$plus.minus m$. Summing those two terms with the charges gives
$
 h_m Re(M_m (w+i y)^m).
$
All other terms of degree $m$ use lower frequencies by the binomial
expansion. The remainder after degree $D$ is $O(s^(D+1))$ uniformly
in the angles in $C^2$ on each fixed compact set of $X$, by smoothness
near $s=0$ and compactness of the angle circle.

Set $C=2D h_D$. On each circle, for $1<=m<D$, prescribe
$
 M_m = cases(
  s^(D-m) (C b_m/h_m) e^(-i pi/4) & "if" w=w_m,
  0 & "otherwise".
 ) quad (3)
$
For degree $D$ we need only
$
 M_D -> 2D e^(-i pi/4) " on the first circle", quad
 M_D -> 0 " on the second". quad (4)
$
A frequency $l$ with $0<l<m$ contributes only $O(s^(m+D-l))$ at
degree $m$. The negative frequencies are conjugates. This proves
(2) from (3) and (4), including the constant term by neutrality.

The prescription also gives a nonzero dipole $d=sum_j q_j p_j$.
Indeed $d dot X$ is the degree-one term of $V_(s)(X)$ at zero and the
first moment in (3) on the active circle is nonzero.

#pagebreak()
= Moving two regular polygons

Start with $2L$ angles $theta_j=pi/(4L)+pi j/L$, $0<=j<2L$,
and signs $(-1)^j$. The geometric sum gives $M_m=0$ for $1<=m<L$
and $M_L=2L e^(-i pi/4)$. The real differential of the map of angles
to $(M_1,dots,M_(L-1))$ is onto. In fact any linear relation on its
rows gives a real trigonometric polynomial with frequencies
$1,dots,L-1$ vanishing at all $2L$ angles, after removing each
column's sign. Such a polynomial vanishes identically by the bound
$2(L-1)$ on its zeros. The factors $-i m$ from differentiation are
nonzero, so the relation is trivial.

On the first circle take $L=D$. By the submersion theorem we can
solve (3) with angles tending to these regular angles, giving (4)
by continuity. On the second take $L=N/2-D$. If $L>D$, use the
same argument with moments through $L-1$, prescribing zero also for
$m>=D$ in that range. This settles $N>=4D+2$.

Within either regular polygon the shortest chord is
$2sin(pi/(2L))>=2/L$. Each site has $abs(w)>=sin(pi/(4L))>=1/(2L)$,
since the angles avoid $pi/2$ modulo $pi$ by at least $pi/(4L)$.
This last estimate bounds cross-circle distances from below. The
stated separation therefore holds with room for small perturbations.

== A divided difference for the two shorter sizes

For $L=D-1$ or $D$ on the second circle use opposite pairs at
$theta_j+epsilon a_j$ and $theta_j-epsilon a_j$, respectively
positive and negative, with $a_j>0$, $0<=j<L$. The map to
$(M_m/epsilon)_(1<=m<=L)$ extends smoothly to $epsilon=0$, with
values
$
 -2 i m sum_(j=0)^(L-1) a_j e^(-i m theta_j). quad (5)
$
Its differential there in the $a_j,theta_j$ is onto for distinct
centers. A real linear relation yields a real mean-zero trigonometric
polynomial $T$ of degree at most $L$ with $T(theta_j)=T'(theta_j)=0$
for every $j$, by differentiating (5) in both variables. Unless
identically zero, it has at most $2L$ zeros counted with multiplicity,
by clearing negative powers of $e^(i theta)$. It would then have
only double zeros and constant sign elsewhere, contradicting zero
mean. Hence $T=0$ and all coefficients of the relation vanish.

#pagebreak()
= Choosing the split and ensuring global regularity

Start (5) at $theta_j=-pi/(4L)+2pi j/L$ and $a_j=a>0$.
The entries below $L$ vanish and the last is $2L^2 a e^(-i pi/4)$.
In both cases use the implicit function theorem with parameter
$epsilon$ and variables $a_j,theta_j$.

- For $L=D-1$ take $s=epsilon$, $a=C b_L/(2L^2 h_L)$. Dividing
  (3) by $epsilon$ gives smooth targets with exactly these limits.
- For $L=D$ take $s=epsilon^2$, $a=1$. All divided targets in (3)
  tend smoothly to zero. Keep the last divided moment fixed at its
  initial value in (5).

Thus the centers and half-width factors can be chosen tending to
their initial values. In both cases $M_D=O(epsilon)$ by pairing.
There are distinct alternating sites for small positive $epsilon$.
The first polygon stays away from the intersection of the circles.
This completes (2) and the two local counts.

== Regularity away from the selected points

Vary the angles independently in a small open set preserving the
counts, distinctness, circular order, nonzero dipole and any required
separation. Exclude all coordinate axes for the sites. On the open
domain where $X$ avoids the sites, the differential in the angles
of $-nabla V(X)$ has rank three. Indeed, any vector $h$ annihilating
it makes
$
 theta mapsto h dot (X-p(theta))/norm(X-p(theta))^3
$
stationary at every site angle on its circle. After multiplication
by $norm(X-p(theta))^5$ the derivative is trigonometric of degree at
most two. Five sites force it to vanish identically. The quotient
is then constant off any coincidence. If the projection of $X$ on
that plane is nonzero, squaring the identity forces the constant
to be zero, since $norm(X-p(theta))^6$ has a nonzero third harmonic.
So $h$ is normal to the plane and $h dot X=0$. With zero projection
the denominator is constant and $h$ is again normal.

This forces $h=0$ when each circle has at least five sites. In the
remaining case the first circle still forces $h$ normal to it. If
$h!=0$, rescale it to the $z$-unit vector. Then either $z=0$ or
$X$ lies on the $z$-axis.

#pagebreak()
= The four-site exception and rational positions

Write $p(theta)=(0,sin theta,cos theta)$ on the second circle.
For $z=0$ the stationary equation just obtained is
$
 (1+norm(X)^2)sin theta + y sin^2 theta -3 y = 0.
$
The left side is strictly increasing as a function of $sin theta$
in $(-1,1)$, since $1+norm(X)^2>=2abs(y)$. This gives at most two
allowed angles. For $X=(0,0,z)$ the equation is
$
 sin theta (1-2z^2+z cos theta)=0.
$
The sites avoid the axes, so again there are at most two angles.
Four distinct sites are impossible under the rank defect.

== A generic choice followed by approximation

The joint zero set of the field in position and angles is now a
smooth manifold of dimension $N$. By Sard's theorem almost every
angle tuple is a regular value of its projection to the parameters.
At each preimage the kernel of the projection differential is
the kernel of the spatial field derivative, so every equilibrium
for such a tuple is regular.

To see that regularity persists at a chosen such tuple, first remove
small neighborhoods of the sites. The singular term at each dominates
the sum of the others there, uniformly for small angle changes.
Near infinity use neutrality and the nonzero dipole. For $X=r u$,
$norm(u)=1$, Taylor expansion gives
$
 -nabla V(r u) = r^(-3) (3(d dot u)u-d) + O(r^(-4)).
$
The norm of the leading vector in parentheses is at least $norm(d)$.
The expansion is uniform for nearby angles and all unit $u$, so a
single large radius excludes all farther equilibria for those
parameters. The chosen tuple thus has a compact discrete critical
set, hence a finite one. On the remaining compact region, regularity
persists by continuity near these points and the field stays nonzero
outside their neighborhoods.

Finally, rational points are dense on each circle by the usual
rational parametrization. We may therefore make the sites rational
within this open set. We next quantify this last step by choosing
the rational positions directly from a finite grid.

#pagebreak()
= Precision of the construction

For the rest of the proof take $4D-2<=N<=4D+4$. All constants in
$O$ notation are absolute. We first bound the cost of perturbing
the two local models. Call a quantity bounded here if its absolute
value is at most $D^(O(D))$. This convention applies also to
reciprocals when expressly stated.

At the critical point in a bounded rectangle on page 2, we have
$abs(u)+abs(v)=O(D)$ by the cotangent formula. The roots of either
polynomial are spaced by at least $pi/D$ since $abs(cot')>=1$ on
$(0,pi)$. Both $u$ and $v$ have distance at least $c/D^2$ from
the corresponding roots, for an absolute $c>0$. Indeed
$abs(A'/A)<=1$ at stationarity. If one root is closer than
$pi/(2D)$, the other terms in $A'/A=sum_(A(a)=0)1/(u-a)$ have
total absolute value $O(D^2)$. The nearest term must obey that
bound as well. The argument for $B$ is identical.

By factoring the polynomials with leading coefficient $1/sqrt(2)$,
the values of $A,B$ and the stationary $t=t_0$ are bounded together
with their reciprocals. Write $t=t_0 lambda$ and divide (1) by
$abs(t_0)^eta t_0^k$. The result for $lambda>0$ is
$
 G=lambda^(k+eta) R^eta (A(u)+lambda t_0 B(v)).
$
Its derivatives through order three are bounded within distance
$1/2$ of the stationary triple $(1,u,v)$. At that triple both $G$
and $G_(lambda lambda)=-(k+eta)(k+eta+1)G$ have bounded reciprocals.
The estimates for $L$ on page 2 give $-L_(u u),L_(v v)>=c/D^2$.
The Schur complement thus has determinant of magnitude at least
$G^2 c^2/D^4$, so the inverse Hessian of $G$ is bounded too.

Consequently there is an absolute $a>0$ such that every perturbation
of $C^2$ norm at most $D^(-a D)$ on these half-unit balls preserves
one regular point per rectangle. Indeed choose a smaller ball of
radius $D^(-a_0 D)$ inside each rectangle in the $u,v$ coordinates.
Take $a_0$ large enough that Hessian variation times the inverse
Hessian norm is below $1/4$. Then take $a$ large enough that the
Newton map using that fixed inverse Hessian contracts by at most
$1/2$ and moves the center by less than half the radius.

#pagebreak()
= The angular parametrizations

We will take $tau=D^(-b D)$ and $s=rho D^(-c D)$ with sufficiently
large absolute constants $b,c$, chosen in that order. We record
bounds for solving (3) at these values. The constants in this
paragraph and the next estimates are independent of $b,c$.
In particular $h_m$ and its reciprocal are polynomially bounded
in $D$ for $m<=D$, by the central binomial coefficient bound
$binom(2m,m)>=4^m/(2m+1)$.

At a regular polygon the rows of the real differential on page 5
are orthogonal with norms $m sqrt(L)$ by geometric summation.
The map has a right inverse of polynomially bounded norm. Second derivatives
are polynomially bounded as well. Hence for small $s$ the angle
changes needed for (3) are $s D^(O(1))$.
Throughout this page the assertion holds once $s<=D^(-C')$ with a
sufficiently large absolute $C'$. Indeed one can restrict to the
image of the right inverse and use the same contraction argument
as on page 8, with all bounds polynomial.

For the paired construction take the initial $a_j=1$. When $L=D-1$
rescale $epsilon$ on page 6 to $s C b_L/(2L^2 h_L)$, where here
$C=2D h_D$ as in (2). This gives the same top target in (5) as
for $a=1$. Lower entries of (3) divided by $epsilon$ are
$O(s D^(O(1)))$ since $b_m<=b_L$ for $m<L$. For $L=D$ retain
$epsilon=sqrt(s)$. The divided targets are then
$O(sqrt(s) D^(O(1)))$, since the last active entry at $m=D-1$
has only one power of $s$ before division.

The inverse differential of (5) has polynomial norm at these
initial data. After removing row factors of modulus $2m$, the
variation at $m$ is $U_m-i m W_m$, where $U,W$ are the discrete
Fourier transforms of the real variations of $a_j,theta_j$ on the
$L$ equally spaced indices. For $1<=m<L$ the conjugate row at
$L-m$ gives $U_m+i(L-m)W_m$. The row $m=L$ gives both real zero
modes. Fourier inversion proves the estimate. The divided map has
polynomial bounds through two derivatives near these data by writing
each divided difference as the integral of a first derivative.
Thus the same contraction argument applies with changes
$O(sqrt(s) D^(O(1)))$. In particular the errors in (4) are at most
$sqrt(s) D^(O(1))$ in all cases, and any close paired distances
are at least $s tau D^(-O(1))$.

#pagebreak()
= Uniform errors in the rescaled models

Use the coordinates of page 8 and put $T=r_k t_0$,
$Y=lambda (u,1,v)$, exchanging $x,z$ as needed. On each half-unit
ball consider
$
 (lambda R)^eta frac(V_(s)(s T Y), C s^D b_k T^k). quad (6)
$
For $eta=1$ this includes the norm factor up to a constant.
We bound all errors in $C^2$ on those balls.

First replace $frac(V_(s)(s T Y),C s^D)$ by $P(T Y)$. Relative to $b_k T^k$
the $m$-th coefficient of $P(T Y)$ is
$
 d_m=tau^((m-k)(m-k-1)) t_0^(m-k).
$
The $k,k+1$ terms of the normalized polynomial give $G$ exactly.
For the others $(m-k)(m-k-1)>=abs(m-k)$. Since $abs(t_0)^(plus.minus 1)$
and the $C^2$ norms of $(lambda R)^eta H_(m)(Y)$ are at most $D^(O(D))$,
a sufficiently large $b$ makes the sum of all other terms smaller
than $D^(-a D)/3$. It also ensures $abs(T)<=1$ and $norm(s T Y)<rho$
and separates the norm ranges of the small balls for distinct $k$,
using $r_k/r_(k+1)=tau^2$.

To justify the replacement, the degree-$m$ coefficient of the
single-site kernel at $sigma Y$ has $C^2$ norm at most $(C_1 D)^(m+1)$,
with an absolute $C_1$. This follows by Cauchy estimates on
$abs(sigma)=1/(C_2 D)$ for large $C_2$, where the binomial expansion
and its first two spatial derivatives converge uniformly. The same
estimate applies to each Fourier coefficient by averaging.

For $1<=m<=D$ the highest frequencies give the desired term by (3),
up to the error in (4) for $m=D$. Every lower frequency $0<l<m$
carries the extra factor $s^(m-l) b_l/b_m<=s$. Thus the total
error through $D$ is at most
$sqrt(s) D^(O(D)) max_(m<=D) abs(d_m)$, including the norm factor.
The tail after degree $D$ is at most $s D^(O(D)) abs(d_D)$ by
geometric summation using $abs(T)<=1$. Since all $d_m$ are bounded
by $D^(O(D))$, a sufficiently large $c$ makes these two errors together
smaller than $D^(-a D)/3$.

#pagebreak()
= Rational sites from a finite grid

All small balls used above still give regular points after further
angular changes of size at most
$
 delta = rho^D D^(-C_3 D^3)
$
per site, with a sufficiently large absolute $C_3$. Indeed
$s^D b_k abs(T)^k >= rho^D D^(-O(D^3))$, directly from the powers
in $s,b_k,r_k$ and the bound on $1/abs(t_0)$. Before division the
angular derivatives in (6), through two chart derivatives, have
polynomial bounds since $norm(s T Y)<=1/2$ by increasing $c$.
Use the remaining error allowance on page 10. The dipole stays
nonzero by (3) at $m=1$. The bounds on polygon separation and pair
widths preserve distinctness and order. The starting angles on
pages 5 and 6 avoid the coordinate axes by at least $pi/(4L)$ on
each circle, and the preceding changes preserve this avoidance.

Parametrize each circle by $(1+t^2)^(-1)(1-t^2,2t)$ up to signs,
choosing a chart with $abs(t)<=1$. The speed is at most two.
Choose a closed dyadic interval around each parameter of length
between $delta/16$ and $delta/4$. Uniform continuous sampling on the
product misses the singular event almost surely by page 7.

For completeness, fix all but one parameter $t in [A,B]$.
As in #raw("maxwell-equal.typ"), introduce the moving site as
three variables constrained by its chart of degree at most three
after clearing denominators. Put $y_j=X-p_j$ and impose
$
 u_j^2 norm(y_j)^2=1, quad sum_j q_j u_j^3 y_j=0, quad norm(v)^2=1,  sum_j q_j (u_j^3 v-3u_j^5 (y_j dot v)y_j)=0, quad
 w^2=(t-A)(B-t).
$
The squared residual sum has degree at most 16 in $N+11$ variables.
All solutions with $u_j>0$ fit strictly inside a compact box in that
orthant by the uniform pole and infinity estimates on page 7.
Thus the singular section is compact. By #raw("projection_bound")
in #raw("PolyMax/Projection.lean") it has at most $16^(N+11)$ interval
components. Indeed separate representatives of any finite collection
of components by closed slabs with boundaries missing the solutions.

Use the midpoints of $M=2^(5N+50)$ equal subdivisions per interval.
Replacing one independent law at a time changes singular probability
by at most $2 dot 16^(N+11)/M$ per step by counting endpoint cells.
The total is below one. A regular choice exists with
$O(log(1/delta)+N)$ bits per coordinate, proving the stated bound.

#pagebreak()
= Moving both cluster centers by inversion

There is a separate way to obtain two clusters. Put $e=(0,1,0)$
and $0<a<1$. On either circle write $z$ for the complex coordinate
whose real part is the $e$-coordinate. A virtual site $v$ on this
circle with coordinate $z$ gets weight
$
 sigma w_(a)(z), quad w_(a)(z)=frac(sqrt(1-2a Re z+a^2),sqrt(1-a^2)),
 quad sigma in {1,-1}.
$
The physical site is $J_(a)(v)$ with charge $sigma$, where $J_(a)$
is inversion about $a^(-1)e$ of radius $sqrt(1-a^2)/a$. A second
map $K_(a)$ inverts about $a e$ with radius $sqrt(1-a^2)$ and then
reflects across the plane through $a e$ normal to $e$. They agree
on the unit sphere. Their images of zero are $a e$ and $a^(-1)e$.

For either map $Phi$, with inversion radius $r$ and center $c$, put
$h(Y)=r/norm(Y-c)$. The distance formula for inversion gives
$
 V_("phys")(Phi(Y))=frac(V_("virt")(Y),h(Y))
$
since $h(v)=frac(1,w_(a)(z))$. At each fixed $a$ the factor $1/h(s X)$
tends smoothly to a positive constant as $s$ tends to zero. Thus
matching the virtual moments of (3) through degree $D$, including
the degree-$D$ targets from (4), gives $B(D)$ selected regular
points in arbitrarily small neighborhoods of both centers. Swapping
the planar coordinate order simply conjugates and rotates each complex
moment, so these targets are available in the present convention.
Here the virtual masses must vanish. Multiply all the desired moments
by a common small positive constant so they fit the local inverses
below. This rescales the limit by the same constant.

== The limit near zero

With $2L$ sites and $D+1<L$, first prescribe ordinary signed moments
through $D+1$ near the alternating regular polygon as on page 5.
Allow only the real part of the last input to vary. Write
$u=a-2 Re z$ and expand
$
 (1+a u)^(-1/2)=Q(a u)+(a u)^(D+1) R(a u)
$
with $deg Q<=D$, $R$ analytic and $R(0)!=0$. Replace the weighted
mass output by $sum sigma w_(a)(z) u^(D+1)R(a u)$. At $a=0$ its
derivative in the extra input is $2(-1)^(D+1) R(0)$, by expanding
$(-z-overline(z))^(D+1)$. The other outputs are the original low
moments. This gives a smooth local inverse with parameter. For small
fixed $a>0$ the replacement is linear in the original outputs by
the expansion and $sum sigma=0$. That linear map is onto since its
image contains a neighborhood of zero, hence invertible.

#pagebreak()
= The limit near the sphere

For $a<1$ sufficiently close to one, $D<L$ suffices. Multiply the weights by $sqrt(1-a^2)$. At
$a=1$ the resulting weight is the chord length $abs(1-z)$. Take
$ n=2L+1, quad z_j=exp(2pi i (j+1)/n), quad sigma_j=(-1)^j quad (0<=j<2L). $
These are the vertices of the regular $n$-gon except
$1$. Move $z_j$ to $z_j e^(2 i theta_j)$. For small angles,
$
 sigma_j abs(1-z_j e^(2 i theta_j)) =
 i (z_j^(L+1) e^(i theta_j)-z_j^L e^(-i theta_j)).
$
Indeed the chord is twice the sine of the half-angle. At zero
angles the weighted moments of orders $0$ through $D$ vanish, since
$sum_j z_j^l=-1$ for $1<=l<=2L$.

Write $B_m=sum_j theta_j z_j^(L+1+m)$ for $0<=m<=D$.
Differentiating the moments gives the mass change $-2 Re B_0$ and
the changes
$
 (2m-1)B_(m-1) - (2m+1) B_m quad (1<=m<=D).
$
Take $B_0$ real and solve successively. Real angles realizing all
these $B_m$ are
$
 theta_j=2/n Re sum_(m=0)^D B_m (z_j^(L-m)-1).
$
This follows by summing roots of unity. The subtraction makes the
omitted vertex contribute zero. Thus the differential is onto.
The inverse function theorem applies jointly with $a$ near one.
The initial vertices have nonzero imaginary parts, so all nearby
virtual sites keep $abs(Im z)>=c>0$ uniformly. Restoring the common
weight only rescales the target data at each fixed $a<1$.

The physical sites approach $e$ uniformly, since
$
 norm(J_(a)(v)-e) <= frac(1-a^2,a^2 c) + abs(a^(-1)-1).
$
Thus with $2(D+1)$ sites on each circle the two clusters and all
sites can lie in one arbitrarily small neighborhood of $e$. The
two clusters can be chosen disjoint at each such $a$.

*Formal scope.* Under #raw("PolyMax/Realization"), Lean checks
#raw("Fourier.realize"), #raw("Weighted.realizable_zero") and
#raw("Weighted.realizable_one") with the strict size conditions above.
These give local $C^2$ sections with unit positions and fixed signs.
The neighborhood of attainable data may depend on $a$.
#raw("Weighted.rule_of_realizable") transfers these sections to
height moments, and #raw("UnitCharges.near_pole") proves uniform
convergence from the transverse bound. These certificates concern
local realization. The full rational, global regularity and precision
claims on page 1 are paper results here.
