#set document(title: "A quadratic jump in the signed Coulomb count at infinity")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= A quadratic jump at infinity

*Theorem (paper proof).* For each odd $ell>=3$ there are $N=2ell+2$
distinct sites in $RR^3$ with fixed nonzero signed strengths and the
following property. The potential and field are
$
  V(x)=sum_i q_i / norm(x-p_i), quad F=-nabla V.
$
All equilibria off the sites are regular and their number $M$ is finite.
For *any one* of the $ell+1$ axial sites in the construction, multiply
its strength by $1+epsilon$. For every sufficiently small nonzero
$epsilon$ of either sign all equilibria are again regular, now numbering
$
  M+ell^2 = M+(N/2-1)^2 .
$
Each original root persists. All the additional roots go to infinity
as $epsilon -> 0$, at distances comparable to $abs(epsilon)^(-1/ell)$.
The initial configuration is independent of $epsilon$.

*Mechanism.* The first nonzero exterior multipole has degree $ell$.
Its latitudes of stationary value give $ell-1$ candidate rows. One
sign of the change selects half of them, the other sign selects the
rest. A regular polygon forces exactly $2(ell+1)$ azimuths per selected
row. One more equilibrium appears on the axis.

This shows why regularity at every finite root alone cannot give local
constancy of the signed-charge count. The example has zero total charge.
For nonzero total charge a uniform far-field exclusion holds for all
small changes. The example gives a quadratic lower bound for the
worst-case isolated count with mixed signs. An unrestricted polynomial
upper bound remains open here.

== Exterior coordinates

Write $x=u/rho$, with $u in S^2$ and $rho>0$. Near $rho=0$,
$
  V(u/rho)=rho sum_i q_i (1-2 rho p_i dot u+rho^2 norm(p_i)^2)^(-1/2)
  =rho sum_(m>=0) rho^m H_m(u).
$
These series are analytic uniformly on the sphere. Each $H_m$ extends
to a homogeneous harmonic polynomial of degree $m$, since replacing
$rho u,rho^2$ by $y,norm(y)^2$ inside the sum after removing the prefactor gives a
harmonic function near zero. Write $P_m$ for the Legendre polynomial
with $P_m(1)=1$. We use the
#link("https://dlmf.nist.gov/18.12.E11")[generating function]
and the #link("https://dlmf.nist.gov/18.2.vi")[simple interior zeros]
of orthogonal polynomials.

#pagebreak()
= Choosing the sources

Take $k=ell+1$ unit charges at the regular $k$-gon on the equator of
the unit sphere, starting at $(1,0,0)$. Add $ell+1$ charges of strengths
$b_i$ at distinct heights $h_i$ on the vertical axis. Put $w=u_3$.
An axial charge contributes $b_i h_i^m P_m(w)$ to $H_m$.
For $m<k$ the polygon contributes $c_m P_m(w)$ for a constant $c_m$.
Indeed its angular frequencies are multiples of $k$ and at most $m$
in absolute value. A rotationally invariant homogeneous harmonic is
determined by its value at the north pole, as the Laplace equation fixes
successive coefficients of $(x_1^2+x_2^2)^j x_3^(m-2j)$.

Impose
$
  sum_i b_i h_i^m=-c_m quad (0<=m<ell), quad
  A=c_ell+sum_i b_i h_i^ell != 0 .
$
Thus $H_ell=A P_ell$. For fixed distinct heights the equalities leave
an affine line by Vandermonde. Its direction has every entry nonzero
by deleting any one column. The last moment varies by the full
Vandermonde determinant. Excluding $A=0$ and zero strengths removes
only finitely many choices. Allowing the heights to vary gives a
nonempty smooth parameter manifold by the same rank calculation.
We next choose one point on it to ensure regularity.

== Exactly which meridians matter

In cylindrical coordinates $(r,phi,z)$ with $r>0$ the angular
derivative vanishes exactly at $phi=j pi/k$, $0<=j<2k$, and the
second angular derivative there is nonzero. Indeed for distance $d>0$,
$
  d^(-1)=1/pi integral_0^infinity v^(-1/2)/(d^2+v) dif v .
$
For polygon vertices put $B=1+r^2+z^2+v$, and choose $0<a<1$
with $a+a^(-1)=B/r$ for $v>0$. A geometric series yields
$
  sum_(j=0)^(k-1) 1/(B-2r cos(phi-2pi j/k))
  = (k a)/(r(1-a^2)) (1-a^(2k))/(1-2a^k cos(k phi)+a^(2k)).
$
The right side increases with strictly positive derivative in
$cos(k phi)$. For each $v>0$ the angular derivative has the sign
of $-sin(k phi)$, and at its zeros the second derivative has the sign
of $-cos(k phi)$. These tests pass through the integral by local
differentiation under it, since off the sites the denominators stay
bounded below by a positive constant plus $v$. Axial charges add no
angular derivative.

#pagebreak()
= Regularity with the low moments fixed

Fix one of these meridians. We claim that at each $r>0,z$ off the
sites the allowed parameter derivatives span both meridional field
coordinates. On the axis the analogous claim holds for the vertical
coordinate alone.

If the first claim fails, a nonzero linear combination of field
coordinates has differential in the span of the differentials of the
moment constraints. The axial contribution to this combination is
$sum_i b_i f(h_i)$ with
$
  f(h)=(a+b h)/((z-h)^2+r^2)^(3/2), quad (a,b)!=(0,0).
$
Thus some polynomial $P$ of degree $<ell$ satisfies
$
  f(h_i)=P(h_i), quad f'(h_i)=P'(h_i) quad "for all" i .
$
Indeed compare derivatives in the unrestricted strengths and heights
separately, cancelling $b_i != 0$ in the height equations.
The first derivative of $f-P$ vanishes at all heights and, by Rolle,
in every intervening gap. From these $2ell+1$ distinct zeros another
$ell-1$ applications of Rolle give at least $ell+2$ zeros of $f^((ell))$. But with
$D=(z-h)^2+r^2$ we have
$
  f^((j))=Q_j/D^(3/2+j), quad
  Q_(j+1)=D Q_j'-(3/2+j) D' Q_j, quad deg Q_j<=j+1 .
$
The numerator cannot vanish identically, since $f$ is nonzero and
decays at infinity. This is a contradiction.

On the axis use $f(h)=(z-h)/abs(z-h)^3$ instead. The same comparison
gives a polynomial $(z-h)^2 P(h)$ with stationary values $plus.minus 1$
at $ell+1$ distinct heights. Its derivative has degree at most $ell$,
so the polynomial is constant, impossible since it vanishes at $h=z$.

== A single choice works everywhere

For each meridian the two equations in $(r,z)$ therefore cut out a
smooth joint zero manifold. Sard's theorem applied to its projection
onto the allowed parameters gives invertible spatial derivative at
every such root for almost every parameter. Indeed the projection has
equal source and target dimensions and its kernel is the spatial
kernel. Mixed derivatives with $phi$ vanish by reflection and the
angular second derivative is nonzero. On the axis apply the same
argument to one equation in $z$. Rotational symmetry and zero trace
make the field derivative diagonal with entries $-c/2,-c/2,c$, where
$c$ is the nonzero axial derivative. Choose parameters outside the
finite union of null sets. This proves regularity in full space.

#pagebreak()
= Counting what comes in from infinity

First consider any fixed configuration whose first nonzero coefficient
is $H=H_ell$, $ell>=1$, with no simultaneous zero of $H,nabla_S H$
on the sphere. Here $nabla_S$ denotes the spherical gradient. Change
one strength additively by $delta=sigma t^ell$, $sigma in {-1,1}$,
$t>0$. In the exterior, equilibria satisfy the radial and angular equations
$
  0=partial_rho V&=delta (1+O(rho))+rho^ell ((ell+1)H+O(rho)), \
  0=rho^(-1) nabla_S V&=delta O(rho)+rho^ell (nabla_S H+O(rho)).
$
The errors come from analytic functions, uniformly on the sphere.
The paired leading vector $((ell+1)H,nabla_S H)$ has norm bounded
below. These estimates exclude all original roots sufficiently far
out. For small $rho>0$ they also force $rho^ell$ comparable to
$abs(delta)$ at perturbed roots, by taking norms on each side of
the vector equality between the old and added terms.

Set $rho=t s$ and divide both equations by $t^ell$. Then $s$ stays
in a fixed compact subinterval of $(0,infinity)$ and at $t=0$ we get
$
  sigma+(ell+1)s^ell H(u)=0, quad s^ell nabla_S H(u)=0.  quad (1)
$
Each nondegenerate stationary direction with $sigma H(u)<0$ yields
exactly one nearby regular root by the implicit function theorem.
The radial derivative in $s$ is nonzero. All other limits must still
solve (1). Thus when $H$ on the sphere is Morse this already gives
the exact exterior count.

== Applying the test to the polygon

Now $H=A P_ell(w)$. The polynomial has $ell$ simple interior zeros,
so $P_ell'$ has exactly $ell-1$ simple intervening roots and none
at the endpoints. The two poles are nondegenerate stationary directions
since the spherical Hessian there is $-w A P_ell'(w)$ times the metric.
Thus no extra branches approach the poles. For each sign exactly one
pole qualifies by oddness, and its unique branch stays axial by symmetry.

Every remaining branch lies on one of the $2k$ meridians already
identified, since we changed only an axial strength. In each meridian
use $w$ as a local coordinate at an interior latitude. The limiting
angular equation there is $s^ell A P_ell'(w)=0$. Its derivative in
$w$ is nonzero at each candidate. Applying the implicit function theorem
in $(s,w)$ and using the nonzero angular second derivative in $phi$
gives one regular root per selected latitude on each meridian.

#pagebreak()
= The total count and the angular hypothesis

Oddness pairs the $ell-1$ interior stationary latitudes with opposite
nonzero values. Compactness in $(s,u)$ and local uniqueness exclude
any further exterior roots. Thus for either sign the increase outside
a sufficiently large fixed ball is
$
  1+2k (ell-1)/2=ell^2 .
$
Inside the ball small neighborhoods of the sites contain no roots
uniformly under small changes, since the single divergent contribution
has norm at least $abs(q_i)/(2d_i^2)$ at distance $d_i$ and the others
are bounded. On the remaining compact set the original regular zeros
are finite. Each persists uniquely, and away from their neighborhoods
the original field norm has a positive minimum. This proves the total
count. Taking $delta=epsilon b_i$ gives the relative version for either
sign, with a common smallness threshold by finiteness of the axial sites.

== A comparison for general Morse multipoles

Under the hypotheses of (1), if $H$ on the sphere is Morse the average
number of escaping roots for the two signs is at most $ell^2-ell+1$.
Indeed each stationary direction contributes for one sign, so the
average equals the number of stationary projective directions. Here
is a plane Bézout proof.

Choose orthonormal coordinates so the finitely many stationary
directions avoid $z=0$. In $z=1$ they solve
$
  H_x-x H_z=0, quad H_y-y H_z=0
$
for the homogeneous extension, with simple roots by the Morse
hypothesis. Homogenize as $z H_x-x H_z,z H_y-y H_z$. One may perturb
the three partial derivatives independently to homogeneous forms
$U,V,W$ of degree $ell-1$, preserving at least these simple roots.
Choose $W$ with $ell-1$ distinct complex projective zeros on $z=0$
(take a nonzero constant when $ell=1$).
Such binary forms are dense by the discriminant test. The two forms
$z U-x W,z V-y W$ can be taken coprime. Indeed the first lacks
the factor $z$, and for each of its finitely many irreducible factors
divisibility of the second is a proper linear or affine condition on
$V$, since $z^ell$ is an available variation. Bézout gives at most
$ell^2$ projective intersections, of which at least $ell-1$ occur
on the line at infinity. This proves the comparison.

The polygon violates precisely the angular Morse condition. Increasing
$k$ arbitrarily with odd $ell$ fixed in the same proof gives
$1+k(ell-1)$ escaping roots for each sign. Thus a bound in terms of
the first multipole degree alone fails for changes of one strength.
For every $N>=8$ take the largest odd $ell<=N/2-1$ and
$k=N-ell-1$. The increase is $N^2/4-O(N)$ along all site counts.

#pagebreak()
= Moving a site and the degree at infinity

Here are two related bounds for *any* field of distinct sites with nonzero signed strengths and bounded zero
set. Let $ell$ be the first exterior degree with $H=H_ell != 0$.
Then $ell <= N-1$. Indeed restrict the analytic series after removing
$rho$ on page one to $y=s z$ for a complex null vector $z$ with the
$z dot p_i$ distinct, using the bilinear dot product. Take $z$ to be
a real orthonormal pair combined as $v+i w$ with common normal avoiding
all site differences. The first $N$ coefficients are nonzero multiples
of the respective power sums $sum_i q_i (z dot p_i)^m$. They cannot
all vanish by Vandermonde.

*Displacement.* Move any one site by $plus.minus t e$. For almost every
unit $e$, for all sufficiently small $t>0$, the average number of roots
outside a sufficiently large fixed ball is at most $ell^2+1$. It is zero
when $ell<=1$. *Signed index.* On any sufficiently large sphere the
degree $D$ of $F/norm(F)$ satisfies $abs(D)<=ell^2+1$. If all zeros
are isolated their indices therefore sum to $D-sum_i op("sgn")(q_i)$,
by excising small spheres about the sites.

== Two angular maps

For displacement $h$ of site $j$, put $E=rho^(-2) F_h(u/rho)$. Then
$
 E(rho,u,0)=rho^ell (P(u)+O(rho)), quad
 P=(2ell+1)u H-nabla H, \
 E(rho,u,h)-E(rho,u,0)=rho (q_j (3u u^top-I)+O(rho)) h .
$
The first line follows by radial and tangential differentiation, the
second by expanding the single-site field, uniformly for small $h$.
For $ell=0$ the leading field never vanishes. For $ell=1$ it is a
nonzero dipole $(3u u^top-I)nabla H$, uniformly nonzero even under
small displacements. This excludes escape in these cases.

For $ell>=2$ solve $E/rho=0$ uniquely near $h=0$ by the analytic
implicit function theorem, uniformly over the sphere. The solution is
$
  h=g(rho,u)=-rho^(ell-1)/q_j (G(u)+O(rho)), quad
  G=nabla H-(ell-1)/2 u H ,
$
since $(3u u^top-I)^(-1)=3u u^top/2-I$. For all small positive $rho$
the vector $g$ is nonzero by the original exterior exclusion. We count
directions parallel to a generic line for both $E(rho,u,0)$ and $g$.

#pagebreak()
= Bounding the angular count

We detail the changes to the projection argument of
#raw("maxwell-splitting.typ"), pages two to four. For $P$ with $ell>=1$
or $G$ with $ell>=2$ homogenize the vector as
$
  L(u)=a Q(u) nabla H(u)+b u H(u), quad Q(u)=u dot u,
$
where $a,b,a ell+b$ are all nonzero. On the real sphere a zero
requires $H=nabla H=0$ by Euler's identity. At such a direction
take the chart centered at the north pole with $z=1$. The first
nonzero horizontal term of $H(x,y,1)$ is a planar harmonic of degree
$m>=2$ by the Laplace equation. Euler's identity puts the vertical derivative $H_z$ in order
at least $m$, so the leading term of $L$ is $a$ times the horizontal gradient. This isolates the zero, and there
are only finitely many such directions by compactness.

Project onto $e^perp$ with $e$ generic, avoiding orthogonality to these
directions. At each such zero the complex local intersection multiplicity
of the pair is $(m-1)^2$. Indeed in complex coordinates $x plus.minus i y$
the leading pair is equivalent to the two pure powers of degree $m-1$,
so higher terms preserve its local degree. Other real zeros of the
projection are simple by Sard applied to $L/norm(L)$ off its zeros.

== Subtracting the forced complex intersections

In the complex projective plane perturb $H$ in the term $b u H$ alone
to a nearby form of degree $ell$ cutting $Q=0$ at $2ell$ distinct
points. Such forms are dense by the discriminant on the parametrized
conic, since products of general lines suffice. Both projected forms
vanish at those points, all nonreal. The first projected form is not
divisible by $Q$ since its restriction is a nonzero linear form times
the perturbed restriction. Perturb the second further by $Q$ times
an arbitrary small form of degree $ell-1$ to avoid all factors of
the first, as on page five. The isolated real projective zeros of
the original pair retain their complex local counts in disjoint
neighborhoods away from the conic. Hence Bézout bounds their sum by
$(ell+1)^2-2ell=ell^2+1$.

On the sphere this allows twice that sum. For the analytic families
on page six remove the leading powers of $rho$ and constant factors.
For small positive $rho$ every simple real projected zero costs
one unit of this same budget by local complex degree. Indeed complexify
the charts near each limiting zero and perturb to a regular complex
value preserving the simple zeros. Compactness excludes further real
zeros. The case $ell=0$ for the index follows directly from the monopole.

#pagebreak()
= Passing from angular fibers to roots

For almost every $e$, the projected zeros just counted are simple
for all sufficiently small positive $rho$. Apply Sard to the
normalized nonvanishing maps at a sequence of radii decreasing to zero
for both targets $plus.minus e$. For a fixed good $e$, the set of
bad radii is semialgebraic, since the Coulomb equations, local implicit
graph and derivative tests are semialgebraic. A semialgebraic subset
of the real line missing this sequence misses an entire interval next
to zero.

For the degree $D$ of the normalized field, each of $e$ and $-e$
must have at least $abs(D)$ preimages. The combined budget
$2(ell^2+1)$ gives the index bound.

For the displacement problem the projected zeros give the directions
where $g(rho,u)$ is parallel to $e$. After shrinking the interval the
finite fibers are disjoint continuous semialgebraic graphs $u_i(rho)$
by cell decomposition. Along each such graph
$
  g(rho,u_i(rho))=s_i(rho)e
$
with $s_i$ nonzero and tending to zero. Semialgebraic monotonicity
makes each $s_i$ strictly monotone after another shrinking. Thus each
graph contributes exactly once across the two displacements for all
sufficiently small $t>0$. This proves the average bound. Changing the
fixed large ball to any larger one makes no difference for small $t$
by compactness of the intervening annulus.

For the cell decomposition and monotonicity facts see
#link("https://metaphor.ethz.ch/x/2022/hs/401-4037-72L/notes_o-minimality.pdf")[the ETH notes on o-minimality, §4].

== Consequence for the total after a displacement

Suppose all original equilibria are isolated. There are finitely many
by semialgebraicity. Write $d_a$ for the first nonconstant Taylor
degree of the potential at each equilibrium $a$. Apply the local
estimate in #raw("maxwell-splitting.typ") simultaneously there.
The compact remainder excluding the poles contributes no new roots
by the same argument as on page five. Thus for almost every direction
and all sufficiently small displacements the average *total* count
across the two signs lies between the original count and
$
  sum_a (d_a-1)^2 + cases(0 quad & "if" ell<=1, ell^2+1 quad & "if" ell>=2).
$
All estimates here are paper proofs. The bound still depends on
the number of original equilibria.

#pagebreak()
= A quadratic count inside one component

There is a consequence for the proposed local counting problem in
#raw("polynomial-maxwell.typ"). For every $N>=8$ and *any* prescribed
$tau>0$, the construction gives a configuration having at least
$1+k(ell-1)$ regular equilibria in one connected component of
$
  norm(F(x)) < tau r(x) S(x), quad r(x)=min_i norm(x-p_i), quad
  S(x)=sum_i abs(q_i)/norm(x-p_i)^3
$
off the sites. This is $N^2/4-O(N)$ roots in the same component.
Here $ell$ is the largest odd integer at most $N/2-1$ and $k=N-ell-1$.
No additional charges are needed.

== The uniform exterior test

In #raw("PolyMax/Exterior.lean"), Lean proves #raw("exterior_test").
For $x=R u$, $norm(u)=1$, the expression
$
  R^2 (norm(F(x))-tau r(x) S(x))
$
tends to $abs(sum_i q_i)-tau sum_i abs(q_i)$ as $R$ tends to infinity.
The convergence to this base value is joint in the sites and strengths
approaching their base values, uniformly in $u$. Indeed, replace each
site by $p_i/R$ and evaluate at $u$. This is exact by homogeneity.
The resulting expression is continuous near zero scaled positions
and the whole unit sphere, which is compact.

At total charge zero and with at least one nonzero strength the limit
is strictly negative. Thus one fixed exterior $norm(x)>R_0$ lies in
the small-field region for all nearby data. The exterior is connected
as an image of a sphere times an interval. Lean checks this conclusion
in #raw("exterior_component"). At nonzero total charge the test with
$tau=0$ instead proves #raw("exterior_exclusion").

== Applying the test

Start at the zero-total configuration of page two. Fix $R_0$ by the
test. For either sign of a sufficiently small axial change all the
new roots are beyond $R_0$, giving the claim. In particular the argument
works for $tau$ set by an arbitrary positive function of $N$. It uses
the paper escape count on pages one to five.

One can additionally remove every distance tie at every root by a
generic small change of the sites as on page six of the overview.
The counted roots persist in the same fixed exterior and the strict
test still holds. This last perturbation need only retain the stated
lower bound.

#pagebreak()
= An explicit eight-site example
#let sign = math.op("sgn")

Put unit charges at $(plus.minus 1,0,0)$ and $(0,plus.minus 1,0)$. The four axial
heights and corresponding strengths are
$
  h=(-1,0,1,2), quad b=(1/2,-9/2+delta,-1/2,1/2).
$
In the entire region $norm(x)>=10^6$ there are no equilibria at $delta=0$
and *exactly nine* for every #box[$0<abs(delta)<=5 dot 10^(-18)$]. All nine
are regular. Four pairs have opposite indices, and the ninth has field
index $sign(delta)$. This statement concerns only the exterior. We need
no generic choice of axial heights and make no regularity claim inside.

== Eight meridians

Use $rho=1/norm(x)$, $w=u_3$, and longitude $phi$. For $abs(w)<1$ the
square's contribution to $V/rho$ is
$
  f(cos^2 phi)+f(sin^2 phi), quad
  f(t)=(a-c sqrt(t))^(-1/2)+(a+c sqrt(t))^(-1/2),
$
where $a=1+rho^2$ and $c=2rho sqrt(1-w^2)$. For $0<rho<=10^(-6)$ the
power series of $f$ has strictly positive coefficients and radius greater
than one. Thus $f''>0$ on $[0,1]$. The longitude derivative is
$sin(2phi)(f'(sin^2 phi)-f'(cos^2 phi))$. Its zeros are precisely
$phi=j pi/4$ for $0<=j<8$, simple, with alternating maxima and minima.
All mixed longitude derivatives of order two vanish there.

== Uniform estimates up to the poles

On any fixed meridian the opposite pairs remove odd powers of
$sqrt(1-w^2)$. Through order three the square contributes
$(4,0,-2P_2(w),0)$ to the coefficients of $V/rho$ by direct expansion.
The axial moments are $(-4+delta,0,2,3)$. Hence
$
 V=rho delta+rho^4 A, quad A=3 P_3(w)+E, quad
 E=sum_(m>=4) rho^(m-3) H_m(w), quad P_3(w)=(5w^3-3w)/2.
$
Each $H_m$ has degree at most $m$ and sum of absolute coefficients at
most $10 dot 5^m$. Indeed expand the inverse square roots on page one.
Each pair of opposite equatorial sites uses only even powers $2j$ of
a horizontal coordinate, whose polynomial in $w$ has coefficient sum
at most $2^j$. Thus per unit strength the scalar series
$(1-4z-4z^2)^(-1)$ majorizes every coefficient sum, also for the
axial sites of height at most two in absolute value. Its coefficients
are at most $5^m$ by the two-term recurrence. Here use the strengths at
$delta=0$, of absolute sum ten, since the change affects only the monopole.

== One component even at a small threshold

For $abs(delta)<=5 dot 10^(-18)$ this whole exterior lies in one component
at $tau=10^(-17)$. Indeed the rescaled field $rho^(-2) F$ has constant term
$delta u$ and cubic term $3 rho^3 (4P_3(w) u-nabla_(S^2) P_3(w))$ of norm
at most $30 rho^3$, with no linear or quadratic terms.
Per unit strength its coefficient norms are majorized by
$(1+2z)/(1-2(4z+4z^2))$ by expanding the field directly, since
the absolute binomial coefficients for exponent $-3/2$ grow by ratios at
most two. This majorant is below five at $z=1/12$. Hence the remaining
tail is at most $50(12rho)^4$, again using the unchanged higher terms.
Thus $rho^(-2) norm(F)<4 dot 10^(-17)$ while
$rho^(-2) r S >= (1-2rho) sum_i abs(q_i)/(1+2rho)^3>9$.
The exterior is connected.

#pagebreak()
= Counting all nine exterior roots

For $j+k=l<=2$ and $abs(w)<=1$, differentiating the series gives
$
 abs(rho^j partial_rho^j partial_w^k E)
 <= 10 sum_(m>=4) m^l 5^m rho^(m-3)
 < cases(0.007 quad & l=0, 0.026 quad & l=1, 0.101 quad & l=2).
$
Indeed successive terms have ratio below $10^(-5)$. The leading
latitude derivative is $9(5w^2-1)/2$. Outside the two strips
$0.4<=abs(w)<=0.5$ its magnitude is at least $0.9$. Within each strip
it crosses zero and its derivative $45w$ has magnitude at least 18.
Thus $A_w=0$ defines exactly two branches on each selected meridian,
one in each strip. They satisfy
$
  abs(rho w')=abs(rho E_(rho w)/A_(w w)) < 0.006.
$
Include also the two constant polar branches $w=plus.minus 1$, stationary
in the angular variables by symmetry.

== One radial crossing

On each branch the remaining equation is
$
  partial_rho V=delta+rho^3 D=0, quad D=4A+rho A_rho.
$
Here $abs(D-12P_3(w))<0.054$, and $abs(12P_3(w))>=5.25$ on both
strips and at the poles. Hence #box[$abs(D)>5$]. Along a branch
$A_w w'=0$, so
$
  abs(rho D') <= 5 abs(rho E_rho)+abs(rho^2 E_(rho rho))
  +abs(rho E_(rho w)) abs(rho w') < 0.24.
$
Thus $rho^3 D$ runs strictly monotonically from zero to a value of
magnitude greater than $5 dot 10^(-18)$, with derivative of the sign
of $D$. For nonzero $delta$ in the stated range each meridian contributes
the unique root with $sign(w)=sign(delta)$, and the axis contributes
one with $sign(w)=-sign(delta)$. At $delta=0$ no branch contributes.

== Regularity and index

Off the axis the angular Hessian is diagonal with nonzero entries.
At a pole of sign $sigma$ it is scalar in horizontal coordinates by
quarter-turn symmetry, with entry $-sigma rho^4 A_w$ since
$w=sigma sqrt(1-u_1^2-u_2^2)$, and $A_w>0$ there.
Eliminating the angular block gives the derivative of $partial_rho V$
along the branch as its Schur complement. This is nonzero. At a
critical point a coordinate change preserves the Hessian determinant
sign. For $F=-nabla V$ the sign reverses in dimension three. Thus
the polar field index is $sign(delta)$ and the eight other indices
alternate, since the latitude sign stays fixed.
