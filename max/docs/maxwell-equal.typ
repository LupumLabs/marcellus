#set document(title: "Many regular equilibria of separated unit charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Many equilibria of separated unit charges

*Theorem (paper proof).* For every sufficiently large integer $N$
and every $0<rho<=1/128$ there are $N$ rational sites $p_i$ on
the unit sphere in three dimensions, all with charge $+1$, such that
- the sites have mutual distances at least $c/sqrt(N)$,
- all equilibria off the sites are regular and their number is finite,
- the ball of radius $rho$ at zero contains at least $c N^(3/2)$
  equilibria with mutual distances at least $c rho/sqrt(N)$.

Here and below $c,C$ denote positive absolute constants, which may
change between occurrences. Write
$
  V(X)=sum_i frac(q_i,norm(X-p_i)), quad F=-nabla V, quad
  S(X)=sum_i frac(q_i,norm(X-p_i)^3).
$
The count and separation of the selected roots persist if each
position and each strength change by at most $rho^(C sqrt(N))$.
Throughout this range the selected roots satisfy
$
  sigma_min (D F(X)) >= rho^(C sqrt(N)) S(X).
$
The perturbations may move sites off the sphere. No uniform stability
outside the selected cluster is asserted.

*Rational coordinates.* All but six sites need
$O(sqrt(N) log(1/rho))$ bits per coordinate. The remaining six need
$O(N+sqrt(N) log(1/rho))$ bits each to ensure global regularity.
If regularity is required only for the selected roots, the shorter
bound applies to every site. We count numerator and denominator bits
and prove existence without an algorithm for finding the initial design.

== Relation to positive constructions

#link("https://shivakintali.github.io/papers/Maxwell-Superlinear.pdf#page=11")[Kintali]
obtains the exponent $3/2$ for positive charges using a harmonic
exponential sum and positive cubature.
#link("https://hexagonmath.org/pdf/2611.01137v2#page=1")[Besevic]
gives an explicit large constant for positive charges on the sphere
using a nested polynomial construction and a spherical moment map.
We use a six-exponential variant of the first mechanism and move
an equal-weight design by a prescribed tangential vector field.
We trade explicit counting constants for equal strengths, quantitative
separation and direct control of the perturbation size.

#pagebreak()
= A rectangular array of critical points

Let $D$ be a large integer. Use coordinates $Z=(x,y,z)$ and set
$
 H(Z)= e^(sqrt(2) z) sin x sin y + 1/4 e^x cos z.
$
The second derivatives sum to zero separately in each term.
Equivalently this is a sum of six exponentials with complex
frequency vectors of Euclidean norm at most two and bilinear square
zero. Write $H=sum_(k>=0) H_k$ in homogeneous harmonic layers.

Set $u=D/1024$. Choose independently the integer multiples
$
 x=j pi in [-u,0], quad l pi in [-u,u], quad z=k pi in [0,u] .
$
Put $A=e^(sqrt(2) z)$ and $B=e^x/4$. Choose the unique $y$ within
$pi/6$ of $l pi$ satisfying
$
  sin y=-(-1)^(j+k) B/A.
$
This is possible because $B/A<=1/4$. Direct differentiation gives
$nabla H=0$. For $b=(-1)^k B$, $a=(-1)^j A cos y$ the Hessian is
$
 M=mat(b,a,-sqrt(2)b; a,0,0; -sqrt(2)b,0,-b), quad
 det M=b a^2 .
$
In particular the sign alternates with $k$. Since $abs(a)>=A/2$,
all cofactors are $O(A^2)$, and $B>=e^(-u)/4$, we have
$norm(M^(-1))<=C e^u$. This gives at least $c D^3$ points, with
pairwise distances greater than two, in $norm(Z)<=D/256$ for large $D$.

== Allowing an analytic error

Let $G$ be real on the real domain and holomorphic on a neighborhood
of the closed complex ball $norm(Z)<=D/64$. Suppose that up to
an additive constant
$
  max_(norm(Z)<=D/64) abs(G(Z)-H(Z))<=C 8^(-D) . quad (1)
$
Here $C$ is fixed. Cauchy estimates give the same error up to an
absolute factor for the first two derivatives on $norm(Z)<=D/128$.
On this smaller ball $norm(D^3 H)<=C e^(D/64)$ by the exponential
representation.

#pagebreak()
= Persistence and the initial design

At each point $Z_0$ on page 2 put $r=e^(-D/8)$.
Throughout its real closed $r$-ball,
$
  norm(M^(-1)) norm(D^2 G-M)
    <= C e^u (8^(-D)+r e^(D/64)) <= 1/4
$
for large $D$. Also $norm(M^(-1) nabla G(Z_0))<=C e^u 8^(-D)<r/4$.
Thus $Z mapsto Z-M^(-1) nabla G(Z)$ contracts that ball into
itself. The resulting unique critical point has least Hessian singular
value at least $c e^(-u)$. On its enclosing ball’s boundary,
$
 norm(nabla G(Z)) >= c r e^(-u). quad (2)
$
Indeed the norm of $M^(-1) nabla G(Z)$ is at least
$r-r/4-r/4$ by integration along a radius.

== Separated spherical designs

Use normalized surface area $sigma$ on $S^2$.
By #link("https://arxiv.org/pdf/1303.5991#page=4")[Bondarenko,
Radchenko and Viazovska, Theorem 1], if $N>C_0 (6D)^2$, there are
points $p_1,...,p_N$ on the sphere separated by $c/sqrt(N)$ whose
uniform average agrees with the integral against $sigma$ on every
polynomial of degree at most $6D$. Choose $D=floor(c_0 sqrt(N))$
with a sufficiently small fixed $c_0>0$.

For a unit vector $p$ use the kernel $K(p,X)=norm(p-X)^(-1)$, with
the analytic continuation
$(1-2p dot X+X dot X)^(-1/2)$ near zero. At complex arguments
the dot product is bilinear and the norm is Euclidean. Write
$K=sum_(j>=0) K_j$ in homogeneous powers of $X$. For real $X!=0$
the #link("https://dlmf.nist.gov/18.12.E11")[Legendre generating function]
gives
$
 K_j (p,X)=norm(X)^j P_j (p dot X / norm(X)).
$
Here $P_j$ is the Legendre polynomial normalized at one. In $p$
this is a spherical harmonic of degree $j$. The
#link("https://dlmf.nist.gov/14.30.E9")[addition theorem]
with our probability normalization gives
$
 integral K_j (p,X) H_k (p) dif sigma(p)
   = delta_(j k) frac(H_k (X),2k+1).
$
This polynomial identity extends to complex $X$.

#pagebreak()
= Moving the sites without changing charges

Write $nabla_S$ for the tangential gradient on the sphere. For
$1<=k<=D$ and $0<=j<=5D$ we have
$
 frac(1,N) sum_i nabla_S K_j (p_i,X) dot nabla_S H_k (p_i)
 =frac(k(k+1),2k+1) delta_(j k) H_k (X). quad (3)
$
Indeed the scalar product is a polynomial on the sphere of degree
at most $j+k$. Use ambient polynomial extensions and subtract the
product of the two radial derivatives from the scalar product of
the gradients. The design therefore integrates it exactly.
Integration by parts gives (3), since the spherical Laplacian of
$H_k$ is $-k(k+1) H_k$ by harmonicity in polar coordinates.

Set $h=D/(64rho)$, $delta=rho^(3 D)$ and define the real tangent field
$
 Y(p)=sum_(k=1)^D frac(2k+1,k(k+1)) h^k nabla_S H_k (p).
$
From the six exponentials,
$
 max_p norm(Y(p)) <= C sum_(k=1)^D frac((2h)^k,k!)
   <= C rho^(-D) e^(D/32) <= (2/rho)^D .
$
The factor $k$ in a differentiated monomial is absorbed by
$(2k+1)/(k(k+1))$. Move each site to
$
 p'_i=frac(p_i+delta Y(p_i),norm(p_i+delta Y(p_i))).
$
Their displacements are at most $C (2rho^2)^D$, retaining at least
half the initial separation.

== What remains after summing

For $norm(X)<=rho$ in complex space the terms $K_j (p,X)$ and their
first two derivatives in the site variable have size at most
$C (4rho)^j$ on the sphere. Use the kernel formula at $t X$ for
$abs(t)=1/(4rho)$ and Cauchy’s estimate in $t$. The argument of
the inverse square root differs from one by at most $9/16$.
For the derivatives one may differentiate the displayed continuation
in ambient $p$ and then restrict to the sphere. This also bounds
second derivatives along the normalized site paths, with the square
of the speed factor.

#pagebreak()
= Realizing the harmonic function

Keep the terms through $5D$ in the normalized potential.
At the original sites their average is one by the design identity.
Their first variation under the motion is prescribed by (3).
The derivative bound on page 4 controls the Taylor remainder uniformly,
giving
$
 frac(1,N) sum_i K(p'_i,X)
 = 1+delta sum_(k=1)^D h^k H_k (X)
 +O((4rho)^(5D)+delta^2 (2/rho)^(2D)). quad (4)
$
The first error term includes the entire discarded tail at the
moved sites. After dividing by $delta$ the two errors are bounded by
$C(4^5 rho^2)^D$ and $C(4rho)^D$, respectively, both at most
$C 16^(-D)$.

For any sites $p''_i$ and strengths $q_i$ within $rho^(4D)$ of
$p'_i$ and one, respectively, use their potential $V$ and put
$
 G(Z)=H_0+frac(V(Z/h)/N-1,delta).
$
The notation $V$ at complex points uses the square root of
$(p''_i-X) dot (p''_i-X)$ positive at zero. In the indicated
neighborhood its reciprocal and first derivatives in the site
variable are uniformly bounded on $norm(X)<=rho$. Thus these extra
changes cost at most $C rho^D$ in $G$. The Taylor tail of $H$ at
$norm(Z)<=D/64$ is bounded by
$
 C sum_(k>D) frac((D/32)^k,k!) <= C (e/32)^D <= C 8^(-D).
$
Together with (4) this proves (1) uniformly.

The points given by page 3 now have physical coordinates $X=Z/h$.
They lie inside the $rho$-ball and have spacing at least $1/h$.
Since $S(X)$ is comparable to $N$ there and
$D^2 V=N delta h^2 D^2 G$ at corresponding points,
$
 frac(sigma_min (D F),S) >= c delta h^2 e^(-u) >= rho^(4D).
$
Likewise on the boundaries in (2), in physical coordinates, putting
$d(X)=min_i norm(X-p''_i)$ gives
$
 frac(norm(F(X)),d(X) S(X)) >= c delta h r e^(-u) >= rho^(4D). quad (5)
$
We may use half the perturbation allowance for rationalizing the
sites and retain half for subsequent changes.

#pagebreak()
= Global regularity using six sites

Select six fixed directions on the sphere with no four coplanar.
For example, choose each new direction outside all circles through
previous triples. Take small disjoint caps about the six directions
preserving this property. The initial design has a site in each
of the concentric half-size caps when $D$ is large. For a cap
center $v$, the polynomial $((1+v dot p)/2)^k$ has integral $1/(k+1)$
and exponentially small maximum outside the smaller cap. Choose
$k$ fixed and large, then use $6D>=k$. These six sites remain in
the original caps under all the motions considered.

Vary only these active sites in small spherical neighborhoods.
All strengths are now fixed at one. At any ordinary point $X$ the
derivative of $F(X)$ in a site’s two tangent directions has image
a plane with normal
$
 n(p)=p-frac(3(p-X)(1-p dot X),2 norm(p-X)^2).
$
Indeed up to a nonzero factor the derivative is the restriction of
$I-3 v v^top$ for $v=(p-X)/norm(p-X)$, with inverse
$I-(3/2) v v^top$.

These six tangent images together span space. Otherwise all the
normals are parallel to one fixed nonzero $b$. If $X$ and $b$
are independent, each active site is in their linear span by the
formula. At $X=0$ every normal is parallel to its site. Both
possibilities contradict the cap choice. In the remaining case
$X!=0$ and $b$ is parallel to $X$. At most two sites are parallel
to $X$, and every other active site must have the coefficient of
$p$ in the normal formula equal to zero, giving
$
 p dot X=2 norm(X)^2-1 .
$
Again four lie in a plane.

The incidence $F(X)=0$ is therefore a smooth manifold of dimension
12 in the product of the active parameter space and physical space
away from the sites. Projection to the 12 parameters has a kernel
in its derivative precisely when $D F(X)$ in physical space has
one. By Sard’s theorem almost all parameter choices have no singular
equilibria. All zeros lie in the convex hull by the field equation
with positive weights. They also stay uniformly away from the sites
on a compact parameter box preserving separation, since one field
term diverges while the others stay bounded. Thus the zero set for
a regular choice is compact and discrete, hence finite.

#pagebreak()
= Rational coordinates and the bit bound

Near each moved site take one of the two stereographic charts,
using an orthogonal coordinate reflection if necessary,
$
 (t,s) mapsto frac((2t,2s,1-t^2-s^2),1+t^2+s^2).
$
For a suitable chart both parameters at the site have absolute value
at most one. The stereographic map has derivative norm at most two. Enclose each parameter in a closed dyadic interval of
length $2^(-b)$ with $b=ceil(4D log_2 (1/rho))+10$. Every point in
the resulting box moves every site by less than $rho^(4D)/2$.
Midpoints alone give the shorter bit bound on page 1, since
stereographic projection uses only a fixed number of rational
operations. Freeze all inactive sites at these midpoints.

== Sections of the singular set

Use the grid argument of #raw("maxwell-grid.typ") for the remaining
12 coordinates. Fix all but one, say $t in [A,B]$. Introduce the
corresponding site $P$ as three variables and impose the chart
equation by clearing its positive denominator. This has degree at
most three. With $y_i=X-p_i$ using the current positions, introduce
positive inverse distances $u_i$, a unit vector $v$ and a scalar $w$,
and impose
$
 u_i^2 norm(y_i)^2=1, quad sum_i u_i^3 y_i=0, quad norm(v)^2=1, \
 sum_i (u_i^3 v-3u_i^5 (y_i dot v)y_i)=0, quad w^2=(t-A)(B-t).
$
These equations witness exactly a singular equilibrium. Their
squared residual sum, including the chart equations, has degree
at most 16 in $N+11$ variables. The positive branch lies strictly
inside a compact box with all $u_i>0$ by the uniform bounds on
page 6 and the constraints. Its projection to $t$ is compact.

The projection is a union of at most $16^(N+11)$ intervals, including
singletons. Indeed select finitely many distinct components and
separate representative values with disjoint closed intervals whose
endpoints miss the projection, using open gaps between components
inside the parameter range and cuts outside the range at the ends.
Apply the Lean theorem #raw("projection_bound") in
#raw("PolyMax/Projection.lean") to this nonnegative polynomial and
the enclosing box. This argument applies even when the fiber has
a continuum of singular zeros.

#pagebreak()
= Choosing the active coordinates

The singular event is measurable by compactness of its full lifted
incidence on the product box. Under independent continuous uniform
parameters it has probability zero by page 6. In each interval
take the midpoints of $M=2^(4N+50)$ equal subintervals. Replacing
one coordinate law at a time changes the probability by at most
$2 dot 16^(N+11)/M$ per coordinate, by conditioning on all others
and counting endpoint cells in each section. Thus the final grid
probability of the singular event is at most
$
 24 dot 16^(N+11)/M < 1 .
$
A nonsingular choice exists. Its chart coordinates have
$O(b+N)$ bits, and so do its rational site coordinates.
The total encoding length for the configuration is
$O(N^(3/2) log(1/rho))$ bits. This completes the proof.

== Sharpness of the local logarithmic cube

Fix $rho=1/128$. For all sufficiently small $tau>0$ take
$N=floor(c_1 log^2 (1/tau))$ with $c_1>0$ small enough that
$rho^(4D)>=tau$. By (5) each selected root belongs to a different
connected component of
$
 {X : norm(F(X)) < tau d(X) S(X)}
$
off the sites. Indeed each enclosing ball contains the root and
has no boundary point in this open set. All these balls lie inside
a single fixed box about zero of radius less than one tenth the
nearest-site distance at its center. Their number is at least
$c log^3 (1/tau)$. The same lower bound counts roots with least
singular value at least $tau S(X)$ there.

The single-box polynomial test in #raw("maxwell-conditioning.typ")
costs $O((1+log(1/tau))^3)$ components containing zeros. Thus the
power three for one such box is sharp even for equal strengths and
separated sites. This comparison concerns the cost inside one box.
It leaves open the dependence on the number of boxes in a global
estimate and the count without any threshold.

== Scope of verification

The projection theorem used on page 7 is formalized. The construction,
analytic estimates, design argument and application of the grid
bound in this note are paper proofs.
