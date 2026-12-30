#set document(title: "Splitting isolated Coulomb equilibria by moving one site")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Splitting isolated Coulomb equilibria by moving one site

*Theorem (paper proof).* Fix distinct sites $p_1,...,p_n$ in $RR^3$ and
nonzero real charges $q_1,...,q_n$. Count critical points of
$
  V(x) = sum_(i=1)^n q_i / norm(x-p_i)
$
away from the sites. Choose any one site $p_j$. An arbitrarily small
displacement of $p_j$ alone makes every critical point nondegenerate and
gives at least as many critical points as the original number of isolated
ones. This holds for each prescribed list of charges, including mixed signs.

Here is the local estimate. Take disjoint closed balls about the isolated
critical points, each free of poles and containing just its center as a
critical point. At a center $a$ write
$
  V(a+x)=V(a)+H_d (x)+O(norm(x)^(d+1)), quad H_d != 0.
$
The function is analytic and harmonic off the sites, so its first
nonconstant term $H_d$ is homogeneous and harmonic of degree $d>=2$.
Write $I_a$ for the local Brouwer degree of $nabla V$ at $a$.
Let $N_a^+(t)$ and $N_a^-(t)$ count
critical points in this ball after moving $p_j$ to $p_j + t e$ and
$p_j - t e$, respectively. For almost every unit vector $e$, for all
sufficiently small $t>0$, both configurations are globally Morse and
simultaneously at every center
$
  max(1,abs(I_a)) <= (N_a^+(t)+N_a^-(t))/2 <= (d-1)^2 <= (n-1)^2 . quad (1)
$
The middle quantity is an integer. Its upper bound in terms of $d$ is
attained at every degree by positive charges. The better of the two
displacements after summing over the balls gives the theorem. This uses
a single sign for the entire configuration.

== Consequence for global counts

The supremum over site positions of the number of isolated equilibria
equals the supremum of the total count over globally Morse configurations.
Thus a polynomial bound on the latter implies the same polynomial bound
on the former, with the same site count and charge restrictions. The
argument leaves open the growth of this common supremum. In particular,
the last inequality in (1) concerns one original critical point.

The proof counts directions on small spheres about each center. Opposite
displacements together count all the resulting branches, including those
at critical points of local degree zero. When the Hessian
has rank two we have $d=2$ and the combined count is exactly two. The
split is $(1,1)$ for nonzero index and $(2,0)$ in some order for index
zero, by the signed degree formula.

#pagebreak()
= Projecting the leading harmonic gradient

Put $H=H_d$, $k=d-1$. The following calculation applies to any nonzero
homogeneous harmonic polynomial $H$ of degree $d>=2$ in three real
variables. For a unit
vector $b$ project $nabla H$ onto $b^perp$ and use an orthonormal basis
there to obtain a pair $P=(U,W)$ of forms of degree $k$. We study their
common zeros on $S^2$.

*Existence.* Differentiation commutes with the Euclidean Laplacian,
so $U,W$ are harmonic. Separating the factor $r^k$ in polar coordinates
gives $Delta_S U = -k(k+1)U$ and likewise for $W$. If the pair never
vanished, simple connectivity would give a smooth global phase
$U+i W=rho exp(i phi)$ with $rho>0$. Then
$
  op("div")_S (rho^2 nabla_S phi)
  = op("div")_S (U nabla_S W-W nabla_S U)=0.
$
Multiplying by $phi$ and integrating gives $nabla_S phi=0$. A constant
phase contradicts the zero means of both components since $integral rho>0$.
Thus there is at least one antipodal pair.

*Singular directions.* Suppose $nabla H(v)=0$ for a unit $v$.
Choose coordinates with $v=(0,0,1)$ and write
$
  H(x,y,z)=sum_(j=m)^d z^(d-j) h_j (x,y), quad h_m != 0.
$
Euler's identity gives $H(v)=0$, and $nabla H(v)=0$ eliminates the
linear part. Thus $m>=2$. The lowest horizontal degree
in the Laplace equation gives $Delta_(x,y) h_m=0$. Hence
$h_m=Re(c(x+i y)^m)$ for some nonzero complex $c$. In the chart $z=1$
the first two derivatives start with $nabla h_m$ and the third has order
at least $m$. Since $norm(nabla h_m)=m abs(c) norm((x,y))^(m-1)$, the
singular directions are isolated and form a finite closed set.

Choose $b$ with $b dot v != 0$ at all these directions. Projection maps
the horizontal plane isomorphically to $b^perp$. The lowest part of $P$
near $v$ is therefore an invertible linear image of $nabla h_m$.
Its absolute real local degree is $m-1$, by the winding of a conjugate
power. Its complexification has local degree $(m-1)^2$ as a map of four
real variables. Indeed, invertible complex linear changes put the pair
in the form $(s^(m-1),w^(m-1))$ with $s=x+i y$, $w=x-i y$.
Both degrees persist for the full pair by homotopy on a small boundary
sphere, since these leading pairs vanish only at the origin.

*Other directions.* By Sard's theorem we can also take $plus.minus b$
to be regular values of $(nabla H) / norm(nabla H)$ off the singular set.
At each remaining zero the projected pair has invertible differential
on the sphere. Its absolute real and complex degrees are both one.
These choices hold for almost every $b$. All the zeros are now isolated,
hence finite by compactness.

#pagebreak()
= From angular zeros to displaced critical points

Write $l_v=m-1$ at a singular direction and $l_v=1$ at each other zero.
Counting both antipodes, we have
$
  2 <= sum_v l_v <= sum_v l_v^2 <= 2k^2 . quad (2)
$
For the last inequality, choose a line avoiding the finitely many real
projective zeros and work in the complementary affine chart. Its local
degrees agree in absolute value with the sphere calculation because
the coordinate change is
invertible and the pair is multiplied by a common unit. Perturb the two
dehomogenized polynomials by tiny complex constants giving a regular
value in $CC^2$. Each simple complex root counts positively for Brouwer
degree, so the neighborhoods of the real projective points contribute
$(sum_v l_v^2) / 2$ distinct roots in total. The affine Bézout bound gives
at most $k^2$. Regularity excludes a common affine curve for this
perturbed pair. This argument allows common factors in the original pair.

== An analytic family with three parameters

Let $F$ be real analytic near $(0,0)$ in $RR^3 times RR^3$ with values in
$RR^3$. Assume $F(x,0)$ is the gradient of a harmonic function with isolated
critical point at zero and first nonconstant term $H$. Suppose
$A=D_h F(0,0)$ is invertible. Solve for the parameter by the implicit
function theorem. Locally all solutions have the form
$
  h=g(x)=-A^(-1) nabla H(x)+O(norm(x)^(k+1)).
$
Indeed the difference $F(x,h)-F(x,0)$ is an analytic matrix times $h$
whose value at the origin is $A$. Thus $g(x)!=0$ for small $x!=0$
by isolation of the original zero.

For a unit $e$, use $b=(A e)/norm(A e)$. This change of direction is a
smooth diffeomorphism, so the preceding exclusions still have area zero.
For $r>0$ small and $u in S^2$, form the two components
$
  P_r (u) = -r^(-k) op("proj")_(b^perp) A g(r u).
$
They extend analytically to $r=0$ with $P_0=P$ on the sphere. Their
zeros are precisely the directions where $g(r u)$ is parallel to $e$.

For almost every $e$ these zeros are simple for every sufficiently small
$r>0$. To see this, first fix any sequence $r_j$ decreasing to zero and
apply Sard to $u mapsto g(r_j u)/norm(g(r_j u))$ at both $plus.minus e$
for all $j$. At a preimage this regularity is exactly simplicity since
$op("proj")_(b^perp) A$ has kernel $RR e$. The radii of failure are
definable in the o-minimal structure of restricted real analytic functions
by restricting all data to small compact charts. A finite union of
intervals and points missing this sequence misses a whole interval
$(0,delta)$. For Coulomb data, semialgebraic sets suffice throughout.

#pagebreak()
= Counting the branches

Choose disjoint small coordinate disks around the zeros $v$ of $P_0$.
Uniform convergence excludes zeros of $P_r$ elsewhere for all small $r$.
The real degree in each disk gives at least $l_v$ simple real zeros.
There are at most $l_v^2$. For this upper bound, extend each chart and
the analytic family holomorphically to a fixed small complex ball at
$v$. The degree on this ball stays $l_v^2$ by continuity on the boundary.
Each simple real zero is also a simple complex zero. A tiny regular
complex target preserves all those simple zeros and makes every
preimage count positively. This proves the upper bound without any
assumption about other complex preimages. Here the real disk is the
real slice of the chosen complex ball.

By cylindrical cell decomposition, shrinking $delta$ if needed, the
finite fibers over $0<r<delta$ consist of disjoint continuous definable
graphs $u_i (r)$. Indeed with $r$ first in the coordinate order, each
remaining coordinate of a cell over an interval must be a graph by
finiteness. On such a branch write
$
  g(r u_i (r))=s_i (r)e.
$
The scalar $s_i$ is nonzero, tends to zero, and is strictly monotone
after a further shrinking by definable monotonicity. Thus each branch
contributes exactly one root across $h=plus.minus t e$ for every
sufficiently small $t>0$. A compact annulus free of original zeros
excludes any additional roots out to the chosen ball boundary.
Consequently the combined count is between $sum_v l_v$ and $sum_v l_v^2$.

Almost every direction also gives regular roots for both displacements
for all sufficiently small $t>0$. Indeed Sard applied to $g$ gives a null
set of critical values. Polar coordinates give a null set of bad radii
along almost every ray, and definability makes this set finite locally.
Differentiating $F(x,g(x))=0$ gives the equivalence of invertibility of
$D g$ and $D_x F$ there. The signed counts in either displacement both
equal the original local degree by homotopy on the fixed boundary.
This gives the parity assertion and the index bound in (1). In particular
the same proof works for adding opposite constant fields to a harmonic
gradient, by taking $F(x,h)=nabla V(x)+h$.

== What the count measures

The local complex multiplicity can be arbitrarily large at fixed $d=2$.
For $m>=3$, let $Z_m$ be the axially symmetric solid harmonic with
$Z_m (0,0,z)=z^m$, obtained from the degree-$m$ Legendre polynomial.
Consider $x^2-y^2+Z_m$. Its first two partial derivatives vanish along
the axis and have invertible transverse Jacobian at the origin, so their
complex analytic zero germ is precisely the axis. The third gradient
component there is $m z^(m-1)$, giving multiplicity $m-1$. The two
opposite generic constant fields together yield exactly two nearby real
critical points. For odd $m$ the index vanishes, since a tiny constant
in the positive axial direction gives no nearby root.

*Background.* The spherical calculation is related to
#link("https://arxiv.org/pdf/0705.2547")[Gichev, _Some remarks on spherical harmonics_, Propositions 2 and 3 and Lemma 4].
For the one-variable monotonicity and cell decomposition results see
#link("https://metaphor.ethz.ch/x/2022/hs/401-4037-72L/notes_o-minimality.pdf")[the ETH notes on o-minimality, §4].
For o-minimality of restricted analytic functions see
#link("https://math.berkeley.edu/~scanlon/papers/ominaoscanlon.pdf")[Scanlon, Theorem 3.27].

#pagebreak()
= The Coulomb family and the site bound

Take $F$ to be the spatial gradient with $p_j$ replaced by $p_j+h$.
At any point away from the sites the derivative in $h$ is
$
  q_j / norm(y)^3 (I - 3 (y y^T)/norm(y)^2), quad y=x-p_j-h.
$
The eigenvalues of the parenthesis are $1,1,-2$, so the preceding
argument applies in translated coordinates at each center. Globally
the zero set in $(x,h)$ away from poles and collisions is a smooth
three-manifold. The projection to $h$ has a critical point exactly where
the spatial derivative is singular, by the same implicit graph formula.
Sard and polar coordinates apply again, and the bad parameters are
semialgebraic by projection. Thus for almost every direction both
configurations are globally Morse for every sufficiently small $t>0$.
Semialgebraic sets have finitely many connected components, so there are
finitely many original isolated zeros and finitely many zeros in each
Morse configuration. All local conditions can be imposed simultaneously.

To see $d<=n$, put $y_i=p_i-a$ and $w_i=y_i/norm(y_i)^2$. These vectors
are distinct and nonzero. Choose a complex vector $z$ with $z dot z=0$
for the bilinear dot product such that $lambda_i=z dot w_i$ are distinct
and nonzero. Take $z=u+i v$ with $u,v$ real orthonormal and their common
normal avoiding the directions of all $w_i$ and $w_i-w_j$ for $i!=j$.
The complexified Taylor series on the line $a+s z$ is
$
  sum_i q_i / norm(y_i) (1-2 s lambda_i)^(-1/2).
$
Vanishing in degrees $1,...,n$ would annihilate the nonzero vector of
coefficients $q_i/norm(y_i)$ by a Vandermonde matrix times an invertible
diagonal, since each binomial coefficient is nonzero. This proves $d<=n$.

== Sharpness in the degree of the leading term

For $d>=2$ take $H=Re((x+i y)^d)+c Re((z+i y)^d)$ with generic $c>0$.
The pair $(H_x,H_z)$ has no projective zero at $y=0$. In $y=1$, each
coordinate equation has $k$ simple real roots, since
$Re((x+i)^k)=0$ at $x=cot((2j+1)pi/(2k))$ for $0<=j<k$.
At the $k^2$ pairs $H_y!=0$ after excluding finitely many $c$.
Indeed both imaginary parts of the $k$th powers are nonzero there. Thus
$nabla H$ never vanishes on the sphere and all $2k^2$ angular zeros
for the $y$-axis are simple. This persists in an open cone of projection directions.

For a positive realization, use density $1+epsilon H$ against uniform
probability area on the unit sphere, with $epsilon>0$ small. Carathéodory
gives positive atomic weights on at most $(d+1)^2$ sites matching all
harmonics through $d$, since their dimension including constants is
$(d+1)^2$ and mass is fixed. The Legendre expansion and spherical harmonic
addition formula give the interior potential through degree $d$ as
$1+epsilon H/(2d+1)$. The leading gradient is nonzero on
the unit sphere, so the origin is isolated. In the cone above the two
sums in (2) both equal $2k^2$. This forces equality in the upper bound
for almost every corresponding displacement direction.

#pagebreak()
= The counting reduction in Lean

The proof of #raw("oneSiteRegularization") in #raw("PolyMax/OneSite.lean")
takes a shorter route to the lower bound needed for counting. It covers
signed charges and does not require all the original zeros to be isolated.
The index formulas, upper bound and sharpness in (1) remain paper results.

== Solve for the moving site

Use the field $F=-nabla V$. With the other sites fixed, the required
field at $x$ from site $j$ is the negative sum of their contributions.
The map $y mapsto q_j y/norm(y)^3$ is invertible away from zero. Inverting
it gives the displacement $g(x)$ required for equilibrium. At a root of
the initial configuration, $g$ is smooth nearby. Strict differentiability
of the inverse gives an invertible linear map $A$ such that
$
  g(x)=A F(x)+o(norm(F(x))).
$
The same comparison holds for $g-h$ at a root after a displacement $h$.
Thus regular values of $g$ give only regular roots. The equal-dimensional
Sard lemma suffices.

== Two cones and no gaps

At each isolated root the first nonzero field term is homogeneous
with symmetric, trace-free derivative. Project this term along $A^(-1)e$
for a generic direction $e$. If it has no spherical zero before projection,
a continuous phase and the maximum principle give an angular hit.
A regular value gives a linear term on a transverse disk. Otherwise
choose one spherical zero. The next leading field there is planar
and reduces to a conjugate power by symmetry, zero trace and homogeneity.

In either case the projected displacement on small disks has a zero
in the interior and none on the rim, by winding. Take the two opposite
truncated cones over such a disk. The vertex is the only point in
either cone with $g=0$. Hence each cone realizes displacements $s e$
with $abs(s)$ positive and arbitrarily small. For small nonzero $s$
no solution touches either boundary.

Lift the equations using $s$, the spatial coordinates and the positive
inverse distances. Project to $abs(s)$. If there were arbitrarily small
gaps, alternating hits and misses would supply arbitrarily many
disjoint compact regions with polynomial zeros only in their interiors.
The finite bound in #raw("Regions.lean") forbids this. Thus each cone
realizes *every* sufficiently small magnitude, allowing either sign.

== One sign for the entire configuration

The isolated locus is finite. Choose disjoint neighborhoods and a common
direction that also gives regular values at both signs along the sequence
$1/(k+1)$. At a sufficiently late step each neighborhood contributes
two distinct points across the two signs. One sign retains at least
the original count. This argument uses neither local degree nor cell
decomposition.
