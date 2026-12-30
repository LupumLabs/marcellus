#set document(title: "Counting Coulomb zeros along rays in field space")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let adj = math.op("adj")
#let sign = math.op("sgn")

= Counting along rays in field space

Take $N>=1$ distinct sites $p_i in RR^3$ with nonzero real charges
$q_i$. Off the sites put
$
 d_i=norm(x-p_i), quad u_i=(x-p_i)/d_i, quad
 F=sum_i q_i u_i/d_i^2, quad A=D F, quad H=det A .
$
Suppose every physical equilibrium is regular, meaning $H!=0$ there.
Write $M$ for their number, $Q=sum_i q_i$ and $P=sum_i q_i p_i$.
Use $K=1$ when $Q!=0$, and $K=2$ when $Q=0$ and $P!=0$. These are
the two exterior cases considered here.

*Ray theorem.* For almost every unit vector $e$, the set
$
  R_e={x : F(x)=s e " for some " s>0}
$
is a smooth curve, possibly disconnected. Let $a(e),b(e)$ be the
numbers of strict local maxima and minima of $s$ along it. Both are
finite and
$
  M=N-K+2(a(e)-b(e)). quad (1)
$
For positive charges $a(e)-b(e)$ equals the number of equilibria with
positive field determinant. The subtraction in (1) accounts for
extra turns along the same ray.

*Area theorem.* Use the smooth sheets $Sigma$ across which $H$
changes sign, normal $nu$ pointing from negative to positive. Page
three specifies the sheets at singularities. Then
$
 B=frac(adj(A) F,norm(F)^3), quad
 M=N-K-1/(2pi) integral_Sigma B dot nu dif S . quad (2)
$
The integral is absolutely convergent. Its signed angular distribution
is uniform. We give a polynomial estimate with a weight, an example
where angular area concentrates near $F=0$, and an equivalent signed
count using critical points of $norm(F)^2$. These are paper arguments.

#pagebreak()
= Ends of a regular ray

On the complement of the poles and zeros write $U=F/norm(F)$.
Choose a regular value $e$ of $U$, as allowed by
#link("https://math.berkeley.edu/~jchaidez/materials/reu/lee_smooth_manifolds.pdf#page=147")[Sard's theorem].
Then $R_e$ is an analytic one-manifold. At each equilibrium the inverse
function theorem gives one end with $s -> 0$. At distance $rho$ from a
pole in unit direction $v$,
$
 rho^2 F(p_i+rho v)=q_i v + O(rho^2).
$
The right side extends analytically to $rho=0$. Its normalized
direction there is a diffeomorphism of the sphere, giving one end at
the pole with $s -> infinity$.

At spatial infinity put $x=v/rho$, $norm(v)=1$. Take $m=2$ for
nonzero mass and $m=3$ for the neutral dipole. Direct expansion gives
$
 rho^(-m) F(v/rho) = V(v)+O(rho), quad
 V(v)=cases(
 Q v & quad Q!=0,
 3(P dot v)v-P & quad Q=0.
 )
$
Again this is analytic up to $rho=0$. Indeed the unscaled summands are
$q_i rho^(2)(v-rho p_i)(1-2rho p_i dot v+rho^2 norm(p_i)^2)^(-3/2)$.
The displayed leading term never vanishes. Thus all equilibria lie in
a compact region away from the sites and are finite by regularity.

The normalized $V$ has $K$ preimages of a generic $e$, all regular.
For the dipole, put $p=P/norm(P)$ and $t=v dot p$. The axial component
of the normalized image is
$
  (3t^2-1)/sqrt(1+3t^2).
$
It increases strictly with positive derivative in $t^2$ from $-1$
to $1$. The transverse component determines the azimuth once the
sign of $t$ is chosen. Exclude the two axial target directions.

At each polar and exterior preimage apply the implicit function theorem
in the angular variables. Compactness of the sphere excludes additional
ends. The leading powers and analyticity make $s$ strictly monotone
on every sufficiently short end, with $s -> 0$ on all $K$ exterior ends.

#pagebreak()
= Counting turns on the curve

Remove short end collars. What remains is a compact one-manifold with
boundary, so there are finitely many circle and interval components.
Nonconstant components have finitely many stationary points by
analyticity and strict derivative signs sufficiently far out on the
ends. A circle contributes equally many maxima and minima. An interval
with both ends at $s=0$ has one extra maximum. Two ends at
$s=infinity$ give one extra minimum. Mixed ends balance. Consequently
$
   2(a(e)-b(e))=(M+K)-N.
$
For a positively oriented orthonormal frame $(e,b,c)$ put
$
 T=nabla(b dot F) times nabla(c dot F)=adj(A)e.
$
This tangent to $R_e$ never vanishes there since $e$ is a regular
direction. In this orientation $T dot nabla(e dot F)=H$. Thus the
strict maxima are crossings from $H>0$ to $H<0$, and minima have the
reverse crossing. The signed index identity in #raw("maxwell-index.typ")
gives the positive-charge interpretation of (1).

== Choosing sheets without a fold assumption

Off the sites the zero set of $H$ lies in an algebraic hypersurface.
Indeed $A=sum_i q_i d_i^(-3)(I-3 u_i u_i^top)$. Clear $product_i d_i^5$
in each entry and take the determinant. Multiply its values over all
independent choices of signs of the $d_i$. The result is even in
each formal distance, hence polynomial in $x$ after substitution.
It is nonzero near each pole off the pole itself, since every sign
choice gives an invertible dominant term. Take the squarefree part.

Its singular set has dimension at most one, since no irreducible
factor in characteristic zero divides all partial derivatives of the
squarefree polynomial. On the smooth real surface off poles and zeros
take just the patches where $H$ has opposite signs on the two sides.
This condition is locally constant along the surface. Indeed each
local open side is connected and $H$ never vanishes there. These
patches form $Sigma$. Repeated factors and sheets of even contact
require no multiplicity convention.

#pagebreak()
= The signed angular measure

Also exclude the directions hit by the singular set, a null set by
its dimension, and the critical values of $U$ on the entire smooth
part of the auxiliary surface. The singular set here and below omits
poles and equilibria. One can use finite smooth semialgebraic
decomposition for the dimension assertion. The ray now crosses this
surface transversely at every intersection, so the crossings of
$Sigma$ are exactly the strict extrema. In particular a whole circle
of constant $s$ cannot occur for such an $e$.

Write $dif omega$ for sphere area. For orthonormal tangents $v,w$ to
$Sigma$ with $v times w=nu$ we have
$
 U dot (D U v times D U w)
  = frac(F dot (A v times A w),norm(F)^3) = B dot nu .
$
On $R_e$, $B=T/s^2$. Thus this Jacobian is positive at a minimum and
negative at a maximum. The absolute area formula counts both, and the
signed one counts their difference. In particular for every bounded
Borel function $phi$ on the sphere,
$
 integral_Sigma phi(U) B dot nu dif S
 = frac(N-K-M,2) integral_(S^2) phi(e) dif omega(e). quad (3)
$
Here the
#link("https://lwmath.github.io/files/Simon_GMT.pdf#page=71")[surface
area formula] can also be obtained by summing change of variables on
a countable partition of the regular patches into injective pieces.
The exceptional values are null by Sard's theorem.

For absolute integrability, the intersections of $R_e$ with the
smooth auxiliary surface form a semialgebraic family in $e$. Generic
fibers are discrete, hence finite, with a common finite bound by
#link("https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=63")[Hardt's
semialgebraic triviality theorem]. No polynomial estimate is used
here. Formula (2) follows by taking $phi=1$.

At rank at most one the adjugate vanishes. At rank two $A$ is symmetric
and trace free with eigenvalues $lambda,-lambda,0$ and unit null
vector $n$. Hence $adj(A)=-lambda^2 n n^top$.

#pagebreak()
= A flux check at infinity

The two exterior counts can also be read directly from the signed
angular flux. On any oriented test surface the same Jacobian formula
gives $U^*(phi dif omega)$ as flux of $phi(U) B$. For smooth $phi$ the
form is closed since it is pulled back from the sphere. Multiply
the flux by $sign H$ separately on each side of the critical surface.
The jump in the direction $nu$ is $2 phi(U) B dot nu$.

On a small outward oriented sphere about an equilibrium, the limiting
angular map is $v mapsto frac(A v,norm(A v))$. Its degree is $sign H$.
The extra multiplier therefore gives the flux
$integral_(S^2) phi dif omega$. At a pole the angular map has degree
$sign(q_i)$, while $sign H=-sign(q_i)$. Thus every pole gives the
negative of the same flux.

On a large outward oriented sphere of radius $R$, let
$U_infinity=V/norm(V)$ and write $J_infinity$ for its signed spherical
Jacobian. The expansion on page two gives
$
  R^(3m+3) H(R v) -> -m norm(V(v))^3 J_(infinity)(v).
$
Indeed the derivative in the radial direction after scaling by
$R^(m+1)$ tends to $-m V$ and the two tangential columns tend to the
corresponding derivatives of $V$. Where $J_infinity!=0$ the multiplier
therefore reverses the Jacobian sign if positive and retains it if
negative. The weighted integrand tends to $-phi(U_infinity) abs(J_infinity)$,
also where the limiting Jacobian is zero. Bounded convergence gives
exterior flux $-K integral_(S^2) phi dif omega$.

The exterior flux minus the sums at poles and zeros thus agrees with
twice the left side of (3), including the factor two for the dipole.
This check uses only the limiting spheres. The ray proof of (3)
avoids any application of Stokes' theorem across singular interfaces.

#pagebreak()
= A weighted area estimate

Put
$
 alpha_i=q_i/d_i^3, quad S=sum_i alpha_i, quad L=sum_i abs(alpha_i),
 quad D_j^j=1/L sum_i abs(alpha_i) d_i^j,
$
$
 eta_j=norm(F)/(L D_j), quad J=abs(B dot nu), quad
 C_N=N^3+6(N^9+N^6).
$
For $j=2,3$ we have $0<eta_j<=1$ on $Sigma$ by the power mean
inequality. There is no lower bound required on $abs(H)$, on the
nonzero singular values of $A$, or on the separation of the sites.
Then
$
 integral_Sigma eta_2^2 J dif S &<= 3 dot 4pi N C_N
       quad "for positive charges", \
 integral_Sigma eta_3^3 J dif S &<= 19 dot 4pi N C_N
       quad "for arbitrary signs". quad (4)
$
The first estimate is unchanged by reversing all charges.

== Projecting from individual sites

For each $i$ the area Jacobian on $Sigma$ of the direction map
$x mapsto u_i$ is
$
  J_i=abs(nu dot u_i)/d_i^2 .
$
On a ray from $p_i$ missing all other sites, let $t>0$ be distance
along the ray. The squared distances $R_j=d_j^2$ are positive
quadratics. Each column of $A$ is a sum of polynomial vectors of
degree at most two times $R_j^(-5/2)$. Multilinearity of determinant
therefore expresses $H$ as a sum of $N^3$ terms
$
   P_(a b c)(t) (R_a R_b R_c)^(-5/2), quad deg P_(a b c) <= 6.
$
It is nonzero for small $t$ by pole dominance. The real power bound
#raw("Curve.power_dichotomy") from #raw("PolyMax/Curve.lean") gives at
most $C_N$ zeros on this entire interval. The excluded directions
are finite. Applying the area formula to $u_i$ gives
$integral_Sigma J_i dif S <=4pi C_N$.

#pagebreak()
= Comparing the two projections

It suffices to work at rank two. Put
$W=sum_i alpha_i u_i u_i^top$, so $A=S I-3W$.
For positive charges, $W$ is positive semidefinite and $S=L$.
In particular $abs(lambda)<=L$ since one eigenvalue of $A$ is
$abs(lambda)$. The null relation gives
$
 n=3 sum_i (alpha_i/L)(u_i dot n)u_i.
$
Using the adjugate formula on page four,
$
 eta_2^2 J <= abs(nu dot n)/D_2^2
 <= 3 sum_i frac(alpha_i d_i^2,L D_2^2) J_i <= 3 max_i J_i .
$
For mixed signs the null relation might have $S=0$. Instead use
$adj(A)=A^2-lambda^2 I$. This gives
$
  adj(A) F = sum_i alpha_i c_i u_i,
$
$
  c_i=(S^2-lambda^2)d_i-6 S (u_i dot F)+9(u_i dot W F).
$
We have $norm(W)<=L$, $abs(lambda)<=2L$ by the individual field
derivatives, and $abs(S^2-lambda^2)<=4 L^2$. Hence
$
 eta_3^3 J &<= frac(sum_i abs(alpha_i)(4L^2 d_i+15 L norm(F))d_i^2 J_i,
                         L^3 D_3^3) \
 &<= (4+15 eta_3 D_2^2/D_3^2) max_i J_i <=19 max_i J_i .
$
Summing the individual area bounds proves (4).

== The remaining signed integral

Use $(j,C)=(2,3)$ or $(3,19)$ as applicable and $0<tau<=1$.
Set $T_tau=-1/(4pi) integral_(Sigma inter {eta_j<tau}) B dot nu dif S$.
Then
$
 abs(M-(N-K+2T_tau)) <= 2C N C_N tau^(-j).
$
For example $tau=1/N$ leaves a polynomial error for all signs. Thus
bounding just this signed contribution from small fields would suffice.
The following example tests this limit.

#pagebreak()
= A small field can carry a hemisphere

Use the three sites
$
 (1,0,0), quad (-1/3,plus.minus sqrt(8)/3,0)
$
with strengths $2/3-epsilon,1,1$, where $epsilon>0$ tends to zero.
At $epsilon=0$ the origin is an equilibrium,
$
 A(0)=op("diag")(0,-8/3,8/3), quad
 partial_(x x) F_(x)(0)=-80/9 .
$
Indeed all distances there are one. The second axial derivative
sums $q_i (9 a_i-15 a_i^3)$ for axial site coordinates $a_i$.
The changed charge adds $epsilon$ to $F_x$ at zero.

Use local domain coordinates $(x,v)$ with $x$ the axial coordinate
and $v=(F_y,F_z)$. Write the field in these coordinates as
$(f(x,v),v)$, suppressing the parameter. Initially $D f=0$ at zero
and $f_(x x)=-80/9$ there since the axis remains the axis in these
coordinates. Thus $f_x=0$ gives a smooth sheet $x=g(v)$ of strict
axial maxima. It coincides locally with $H=0$ by the chain rule.
Its field image is the graph
$
  f(g(v),v)=h(v)=epsilon+O(epsilon^2+norm(v)^2),
  quad D h=O(epsilon+norm(v)).
$
The estimates follow from Taylor expansion in both variables. The
first derivative of the critical value in $epsilon$ at zero is one
since the spatial derivative of $f$ vanishes there. We retain the
exact symmetry of the strengths. Pages nineteen and twenty verify
that all equilibria are regular for every sufficiently small positive
$epsilon$.

The equation $v=0$ gives two simple zeros of $f$ near zero for the
perturbed system by strict concavity and $h(0)>0$. The transverse
derivative remains well conditioned. The least singular value of the
full field derivative at those two roots tends to zero.

#pagebreak()
= Area at the concentrating sheet

Take the patch $norm(v)<=epsilon^(3/4)$ on the critical sheet. It has
$eta_2,eta_3=O(epsilon^(3/4))$ uniformly. Its angular image lies in
the hemisphere $e_x>0$. Radial projection of $(h(v),v)$ is injective
there, since
$
  h(v)-D h(v) v=epsilon+O(epsilon^2+norm(v)^2)>0
$
makes $r/h(r w)$ increase strictly in $r$ for every unit $w$.
The angular images exhaust the hemisphere in the limit, as
$epsilon^(3/4)/h(epsilon^(3/4) w)$ tends uniformly to infinity.
For fixed $e_x>=delta>0$ this gives a point with $s=O_(delta)(epsilon)$.

At all these crossings the field magnitude has a strict maximum along
its ray. Indeed with $e=(e_x,e_perp)$ the local ray equation is
$
  s e_x=f(x,s e_perp).
$
The derivative of the left side minus the right with respect to $s$
at the sheet is $(h-D h v)/s>0$. The first derivative of $s$ in
$x$ is zero and the second is strictly negative by $f_(x x)<0$.
Consequently the patch contributes $2pi+o(1)$ to both
$integral J dif S$ and $-integral B dot nu dif S$.

This example rules out uniform decay of the unsigned near-zero
area already at $N=3$. We will see that the signed contribution of
this shrinking patch survives even after including the entire
small-field region. This leaves open the growth as $N$ increases.

== The corresponding critical point of the squared magnitude

On the patch $f>0$. For a stationary point of
$(f^2+norm(v)^2)/2$ with $f!=0$ one needs $x=g(v)$ and
$v+h(v)nabla h(v)=0$. There is a unique small solution by the implicit
function theorem, with $v=O(epsilon^2)$. It has one negative Hessian
eigenvalue. Indeed the second derivative in $x$ is $f f_(x x)<0$
and the function after eliminating $x$ has Hessian tending to the
identity in $v$. This saddle is the local instance of a general
index formula.


#pagebreak()
= A second signed count using the gradient

For smooth $h$ on all of space put
$
  G_h=A F+norm(F)^2 nabla h
     =e^(-2h) nabla(e^(2h) norm(F)^2/2).
$
Every physical zero contributes index $+1$, since $D G_h=A^2$ there.
Suppose for now that all additional zeros are regular, and write
$
  S_h=sum_(G_h=0, F!=0) sign det D G_h .
$
For $h=0$, $G_0$ points inward near infinity. In fact page two gives
$
  x dot G_0=(-m+O(1/norm(x)))norm(F)^2.
$
The same inward sign holds for $G_h$ whenever
$x dot nabla h=o(1)$ at infinity. At each pole
$G_(h)(p_i+rho v)=-2 q_i^2 rho^(-5)(v+o(1))$.
Hence the zeros are confined to a compact set away from the poles
and are finite. Index addition gives
$
      M=N-1-S_h . quad (5)
$
Indeed the outer boundary has degree $-1$ and each pole has degree
$-1$, by homotopy to the antipodal map. The degree here is the
outward spherical flux of the normalized map's pullback of $dif omega$,
divided by $4pi$. Stokes' theorem after excising small balls about
the poles and zeros gives the identity. The flux at a regular zero
equals the determinant sign in these units by linearization.

For $h=0$ the additional zeros lie on $H=0$. Moreover
$op("tr") D G_0=op("tr") A^2>=0$, since the components of $F$ are
harmonic. A negative index therefore requires precisely one negative
Hessian eigenvalue. Combining (2) and (5) gives
$
  1/(2pi) integral_Sigma B dot nu dif S = 1-K+S_0 .
$
The right side has no angular denominator. It still requires a signed
count of stationary points, including those at very small fields.

#pagebreak()
= Two generic tilts with fixed physical data

Regularity of the additional zeros in (5) can always be arranged by
taking
$
 h_(a)(x)=(a dot x)/sqrt(1+norm(x)^2), quad a in RR^3 .
$
In fact
$
  partial_a nabla h_a=frac(1,sqrt(1+norm(x)^2))
  (I-frac(x x^top,1+norm(x)^2)), quad
  x dot nabla h_a=frac(a dot x,(1+norm(x)^2)^(3/2)).
$
The matrix is positive definite and the last quantity tends to zero
at infinity. At $F!=0$ the parameter derivative of $G_(h_a)$ is
invertible. Thus the zero incidence there is smooth of dimension
three. The projection to $a$ has a nontrivial kernel precisely when
the spatial derivative is singular. Sard's theorem on this projection
proves (5) for almost every $a$, including arbitrarily small tilts.
The sites, charges and all physical zeros stay fixed.

For the linear choice $h_(a)(x)=a dot x$ with $a!=0$,
$G_(h_a)/norm(F)^2$ tends to $a$ at infinity. Its exterior degree is
zero by homotopy to a constant. The poles and the generic regularity
argument are unchanged. Thus
$
   M=N-S_(h_a) quad "for almost every " a . quad (6)
$
In either version the additional indices are the Hessian signs for
the tilted squared field. The trace argument on page ten was specific
to the untilted case.

In particular, a polynomial upper bound on the number of extra
negative indices for just one regular tilt per configuration would
suffice for a polynomial bound on $M$. One can also work at zero
tilt for generic positions, keeping every strength fixed. We give the
submersion argument next because a failure of genericity there would
change the critical point problem.

#pagebreak()
= Generic positions at fixed nonzero strengths

For $N>=4$ and any fixed nonzero strengths, almost all choices of
positions have the following properties off the sites. All zeros of
$F$ and $G_0$ are regular, $A$ never vanishes, and $H=0$ is smooth
with nonzero differential. Distinct positions spanning affine space
are generic, so we work on this open set. In particular the vectors
$r_i=x-p_i$ span at every $x$.

For each field, joint submersivity at its zeros implies the stated
generic regularity by Sard's theorem on the projection to positions.
Indeed surjectivity of this projection's derivative on the zero
incidence is equivalent to surjectivity of the spatial derivative,
by the tangent equation. For a target of dimension greater than
three this gives generic avoidance. For $F$ one site suffices because
$A_i=q_i d_i^(-3)(I-3 u_i u_i^top)$ is invertible and the position
derivative is $-A_i$.

For $A$ the position derivatives span the five-dimensional space of
trace-free symmetric matrices. Otherwise a nonzero matrix $B_0$ in
that space annihilates them in the trace pairing. For each $i$ the
gradient in $r_i$ of
$
 op("tr")(B_0 A_i)=-3 q_i d_i^(-5) r_i^top B_0 r_i
$
then vanishes. By homogeneity the scalar itself vanishes, hence
$B_0 r_i=0$ by differentiation of the expression at that point.
Spanning gives a contradiction. Thus almost surely $A$ avoids zero.
On the trace-free symmetric space a nonzero singular matrix has rank
two, and the differential of determinant is nonzero there by the
rank-one adjugate formula. Applying the same projection argument on
this open set proves the claim for $H$.

For $G_0$ the physical zeros were already handled by $D G_0=A^2$.
The remaining case is a relation between the first two field jets.

#pagebreak()
= The derivative at a stationary nonzero field

Suppose $A F=0$ with $F!=0$. Write $f=F/norm(F)$ and suppose that a
unit vector $z$ annihilates all position derivatives of $A F$. Put
$
  w=frac(A z,norm(F)), quad t=f dot z .
$
In particular $f dot w=0$. Suppress $i$ on $u=u_i,d=d_i$ and write
$alpha=f dot u$, $beta=z dot u$. The tensor $T_i=D A_i$ in spatial
variables is fully symmetric. Transposing the stationarity derivative
with respect to $p_i$ gives
$
  T_(i)[f] z + A_i w=0, \
  T_(i)[f] z=-3 q_i d^(-4)
    (alpha z+beta f+(t-5 alpha beta)u).
$
Multiplication by $A_i^(-1)=d^3 q_i^(-1)(I-3/2 u u^top)$ yields
$
  2d w=3 L(u), quad
  L(u)=2(alpha z+beta f)-(t+alpha beta)u .
$
Taking the dot product with $f$ gives
$beta=-t alpha/(2-alpha^2)$. If $t=0$ then $z$ is orthogonal to every
site displacement, impossible. If $w=0$ then
$u dot L=3 alpha beta-t=0$, again forcing $t=0$. Hence
$w!=0$ and $0<abs(t)<1$ since $A f=0$.

Use an orthonormal frame with first vector $f$ and
$z=t f+s e_2$, $s=sqrt(1-t^2)$. For $v=alpha^2$ we obtain
$
 u_2=-frac(t alpha (3-v),s (2-v)), quad
 u_3^2=1-v-frac(t^2,s^2) frac(v(3-v)^2,(2-v)^2),
$
$
 L_2=frac(2alpha,s)(s^2+frac(t^2 (1-v)(3-v),(2-v)^2)), quad
 L_3=-frac(2t(1-v),2-v)u_3 .
$
If $w_2=0$ then all $alpha$ vanish, impossible by spanning. Thus
every $alpha$ has the sign of $w_2$, and $0<v<1$ by the formula for
$u_2$.


#pagebreak()
= One direction is forced

The remaining ratio is
$
 abs(w_3/w_2)=frac(abs(t)s abs(u_3),
    sqrt(v) (s^2 frac(2-v,1-v)+t^2 frac(3-v,2-v))).
$
As $v$ increases on the admissible range, $u_3^2$ strictly decreases
and both fractions in the denominator strictly increase. The right
side is strictly decreasing, including at a possible endpoint with
$u_3=0$. Thus all sites give the same $v$. The sign of $alpha$ is
fixed, so $u_2$ is fixed as well. Finally $w_3$ determines the sign of
$u_3$ from $L_3$, including zero. All directions $u_i$ coincide, a
contradiction. This proves submersivity for $G_0$ at the remaining
zeros and completes the generic positions argument.

== A degree with polynomial variation on lines

Return to arbitrary configurations satisfying page one. Let $Omega$
omit the sites and physical zeros. On it put
$
  g=-nabla log norm(F)=-frac(A F,norm(F)^2), quad
  Y_j=arctan g_j quad (1<=j<=3).
$
At $g=a$, for the linear tilt, $D G_(h_a)=-norm(F)^2 D g$.
Formula (6) therefore becomes
$
  sum_(g(x)=a) sign det D g(x)=M-N quad "for almost every " a.
$
The map $g$ is semialgebraic. Generic fibers are uniformly finite for
each configuration by Hardt's theorem. The arctangent coordinate
change to the open cube $(-pi/2,pi/2)^3$ preserves signs, so the
area formula gives an absolutely convergent integral
$
  integral_Omega det D Y dif x=pi^(3)(M-N). quad (7)
$
Lean checks (7) in #link("../proofs/Max/Hypotheses/PolyMax/Energy/Area/Cauchy.lean")[#raw("Energy.area_angles")].
We next bound one derivative at a time by the method of (4).

#pagebreak()
= The missing two singular values

On any affine line $ell$ parametrized by arclength, each equation
$g_j=c$ on $Omega$ clears to
$
   (A F)_j+c norm(F)^2
    =sum_(i,k) P_(i k)(t)(R_i R_k)^(-5/2)=0,
$
where $R_i=d_i^2$ and $deg P_(i k)<=6$. Indeed the field numerator
with the denominator $R_i^(5/2)$ has degree at most three and the
derivative numerator has degree at most two. For almost every $c$,
all solutions on the open line domain are isolated and so are
isolated zeros of the displayed expression with positive bases.
By #raw("Curve.count_all") there are at most
$
 L_N=N^2+6(N^6+2N^4)
$
such points across the entire line. This argument ignores any
identically vanishing pieces at exceptional levels. The area formula
in one variable gives
$
  integral_(ell inter Omega) abs(partial_ell Y_j) dif t <= pi L_N.
$
Here and below variation on an open line domain sums the integrated
absolute derivatives, with no jumps charged at the deleted points.

Write $sigma_1>=sigma_2>=sigma_3$ for the singular values of $D Y$,
and $w(x)=(1+norm(x)^2)^(-2)$. Then
$
  integral_Omega w sigma_1 dif x <= 9 pi^2 L_N .
$
Indeed $sigma_1$ is bounded by the sum of nine absolute entries.
For each use Fubini along parallel lines, bounding $w$ by its line
supremum, whose integral over the orthogonal plane is $pi$.
Choose $a$ with independent standard Cauchy coordinates, so
$arctan a$ is uniform in the cube. The area formula yields
$
  op("E") sum_(g(x)=a) frac(w(x),sigma_(2)(x) sigma_(3)(x))
  = 1/pi^3 integral_(Omega inter {sigma_3>0}) w sigma_1 dif x
  <= 9 L_N / pi .
$
This leaves a concentration problem for the two smaller singular
values. A purely qualitative subharmonicity constraint and the line
variation bounds alone cannot control (7), as we show next.


#pagebreak()
= A test outside the Coulomb class

For a physical squared magnitude $V=norm(F)^2$, the function $V^(1/4)$
is subharmonic away from the sites and zeros. In fact with
$f=F/norm(F)$,
$
 Delta V^(1/4)=1/2 norm(F)^(-3/2)
   (op("tr") A^2-3/2 norm(A f)^2)>=0.
$
This follows by differentiation and harmonicity of each component.
The squares of the other two eigenvalues of a trace-free symmetric
matrix sum to at least half the square of any selected eigenvalue.

There are positive real analytic semialgebraic functions $V$ off
one pole and arbitrarily many isolated quadratic zeros, satisfying
this inequality $Delta V^(1/4)>=0$ on their open domain, for which
$
 Y_j=arctan g_j, quad g=-1/2 nabla log V
$
have uniformly bounded integrated variation on every line but
arbitrarily large signed integral (7). These functions are surrogates.
The construction tests the information retained in passing from
level counts to variation.

Choose $M>=1$ points $b_i$ in $1<norm(x)<2$, no three collinear.
Take $delta>0$ so small that every line meets at most two closed
$delta$-balls around the points. Otherwise, after selecting a fixed
triple, a convergent subsequence of directions and closest points to
the origin would give a line through that triple. With
$z=x/norm(x)^2$ and $a_i=b_i/norm(b_i)^2$, put
$
  phi(r)=1-(1+r^2/epsilon^2)^(-1/4), quad
  V=norm(x)^(-4) product_i phi(norm(z-a_i)).
$
Take $epsilon>0$ sufficiently small depending on the points.
Each zero at $b_i$ has an isotropic positive definite quadratic
leading term, by the identity
$
  norm(z-a_i)=norm(x-b_i)/(norm(x) norm(b_i)).
$
The sole pole is at zero with $V tilde.op norm(x)^(-4)$, and at
infinity $norm(x)^4 V$ tends to a strictly positive constant.

#pagebreak()
= The subharmonicity and the index

For $r>0$ write $a=(1+r^2/epsilon^2)^(-1/4)$ and
$gamma=r phi'/phi$. Differentiation in three dimensions gives
$
 gamma=1/2(a+a^2+a^3+a^4), quad
 r^2 Delta log phi=gamma+r gamma'
      =gamma((1+5 a^4)/2-gamma).
$
The last factor is positive since
$
  1-a-a^2-a^3+4a^4
  >=3/4-5/2 a^2+7/2 a^4>0,
$
using $a<=1/4+a^2$ and $a^3<=(a^2+a^4)/2$.
Thus $u(z)=product_i phi(norm(z-a_i))^(1/4)$ is subharmonic away
from the $a_i$, by taking the exponential of a subharmonic function.
Differentiating inversion gives
$
  Delta_x (norm(x)^(-1) u(z))=norm(x)^(-5) Delta_z u(z),
$
proving the claim about $V^(1/4)$.

For the gradient put
$
 R=x/norm(x)^2, quad T_i=(x-b_i)/norm(x-b_i)^2, quad
 c_i=1/2 gamma(norm(z-a_i)).
$
The distance identity on page sixteen gives
$
   g=2R+sum_i c_i (R-T_i).
$
At $b_i$ the leading vector is $-T_i$ since $c_i ->1$. At the pole
it is $2R$ since every $c_i ->0$. At infinity $g ->0$.
For any regular nonzero target the outer degree of the difference
map is zero, the inner degrees are $-1$ at each zero of $V$ and $+1$
at the pole. Thus the signed fiber count is $M-1$ and by the same
area argument as in (7),
$
  integral det D Y dif x=pi^(3)(M-1).
$
The integral omits the pole and zeros. It remains to bound variation
by a constant independent of $M$.

#pagebreak()
= Uniform variation for the example

We use one consequence of Hardt's theorem. In a fixed semialgebraic
family of smooth scalar functions on open parts of lines, almost all
levels have uniformly bounded preimage count for each member. Indeed
the finite fibers of the joint graph projection to parameters and
level have uniformly bounded size, and regular fibers are finite.
Thus a member bounded by $c$ has integrated variation $O(c)$, and
its arctangent always has variation $O(1)$ by the one-variable area
formula. Each use below involves at most two centers at once, with
line, centers, cutoffs and $epsilon$ allowed as parameters.

On $norm(x)>1/2$ fix a line and set aside the at most two centers
whose $delta$-balls meet it. Each other summand $c_i (R-T_i)$ has
norm at most $1/M$ for sufficiently small $epsilon$, uniformly
over all lines. Indeed $norm(T_i)<=1/delta$ and
$norm(x)/norm(x-b_i)<=1+2/delta$, so $norm(z-a_i)$ is bounded away
from zero and $c_i$ tends uniformly to zero there. Each coordinate
of each such term has variation $O(1/M)$ by the family argument.
Their sum $v$ in a given coordinate has $abs(v)<=1$ and variation
$O(1)$. The remaining expression $u$ in that coordinate, including
$2R$, has $arctan u$ of variation $O(1)$. This also bounds the
variation of $arctan(u+v)$ up to absolute constants, since
$
  1/(1+(u+v)^2)<=3/(1+u^2) quad (abs(v)<=1).
$

On $0<norm(x)<1/2$, all $c_i$ and $c_i T_i$ have norm at most
$1/M$ by the same choice after shrinking $epsilon$. Their coordinate
variations are $O(1/M)$. Thus $g_j=c R_j+v$ with $2<=c<=3$,
$abs(v)<=1$, and both $c,v$ of variation $O(1)$. In
$arctan(c R_j+v)$ the derivatives in $c,v$ are uniformly bounded and
that in $R_j$ is $O(1/(1+R_j^2))$. The family argument for
$arctan R_j$ finishes the bound. Intersections with the cutting
sphere are finite and do not affect the integrals.

This obstruction concerns variation. It leaves open the use of full
line level counts, the trace-free field jet identities, and signed
cancellation between different parts of the small-field region.


#pagebreak()
= Exact control of the three-site example

We finish the argument of pages eight and nine. By a similarity in
the plane take sites $(1,0)$, $(0,plus.minus 1/sqrt(2))$ with strengths
$b=2/3-epsilon,1,1$. At every equilibrium the barycentric
coefficients are proportional to $q_i/d_i^3$, so all equilibria are
interior to the triangle. In planar coordinates $(u,v/sqrt(2))$ their
coefficients are
$
  mu_1=u, quad mu_2=(1-u+v)/2, quad mu_3=(1-u-v)/2.
$
The derivative normal to the plane is strictly positive with no
mixed entries. On $v=0$ the remaining equation is
$
   b=frac(2u(1-u)^2,(u^2+1/2)^(3/2)).
$
The right side increases to $2/3$ at $u=1/4$ and decreases thereafter,
since its derivative has the sign of $1-3u-4u^2$. This locates all
the axial equilibria in the local chart for small $epsilon>=0$.

For $v>0$ use coordinates
$
  z=u/(1-u), quad r=(mu_2/mu_3)^(1/3)>1, quad
  w=v/(1-u)=(r^3-1)/(r^3+1), quad s=r+1/r .
$
The equation $d_3=r d_2$ gives
$d_2^2=2v/(r^2-1)$. Inserting $d_2^2=u^2+(1-v)^2/2$ yields
$
  3(s+2)(s-1)^2 z^2-4(s-1) z-4s=0 .
$
Indeed $w(r^2+1)/(r^2-1)=s(s+1)/((s+2)(s-1))$ and
$1-w^2=4/((s+2)(s-1)^2)$. The positive root is simple and equals
$
   z=frac(2+2 sqrt(1+3s(s+2)),3(s+2)(s-1))
     =frac(2s,(s-1)(sqrt(1+3s(s+2))-1)).
$
It decreases strictly with $s>2$.

#pagebreak()
= No cancellation from other small fields

The second barycentric equation $b=u d_1^3/(mu_2 d_2^3)$ now gives
$
  b^2=frac((1+w^2/2)^3,8(1+z)^3)
    ((s+2)(s-1)z)^2 (s+2)^2 ((s-1)/(s+1))^3 .
$
This uses $d_1^2=(1-u)^2(1+w^2/2)$ and
$(r^2-1)/w=r(s+2)(s-1)/(s+1)$. Each factor increases with $s$,
including $(s+2)(s-1)z$ by the first formula for $z$. The product
has strictly positive derivative and runs from $4/27$ to infinity.
For $b$ near $2/3$ there is exactly one upper equilibrium, and one
lower by symmetry.

These zeros are regular. In fact the planar field is the sum of
$(q_i/d_i^3-mu_i/(d_2^3 mu_2))(x-p_i)$ for $i=1,3$, using
$sum_i mu_i (x-p_i)=0$. The two displacement vectors are independent
there. The two scalar equations above arise from the coefficients
by smooth changes of coordinates, multiplication by nonvanishing
factors and substitution of the first equation into the second.
Their derivatives are independent by the simple positive root and
the strictly positive derivative along it.

Return to the original variables and use $tau=sqrt(epsilon)$.
For either weight $eta_j$, the portion of $Sigma$ with $eta_j<tau$
lies in the local chart for sufficiently small $epsilon$. Indeed
$eta_j$ stays uniformly positive near the poles and infinity by its
definition and positivity of the strengths. Any other limiting point
must have both $F=0$ and $H=0$ in the limiting configuration, which
only occurs at the origin.

In that chart $L D_j$ stays bounded above and away from zero.
The entire patch of page nine is included. The rest lies in
$epsilon^(3/4)<=r=norm(v)<=C tau$, now using the field coordinates of
that page. Its absolute angular area is at most
$
 integral frac(abs(h-D h v),(h^2+r^2)^(3/2)) dif v
 <= C' integral_(epsilon^(3/4))^(C tau) frac(epsilon+r^2,r^2) dif r
 = O(epsilon^(1/4)+tau).
$
This is the radial projection formula applied to the graph.
Consequently $T_tau -> 1/2$. Even the complete signed small-field
contribution fails to decay uniformly.
