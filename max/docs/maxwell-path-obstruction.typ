#set document(title: "Rational paths and a hidden equilibrium curve")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let sign = math.op("sgn")
#let tr = math.op("tr")
#let PP = math.bb("P")

= Rational paths and a hidden equilibrium curve

How much can one deduce from a uniform bound on every rational
path? We give an obstruction with a specific relaxation of the
Coulomb equations. The strengths can vary with the observation
point in thin shells, away from all sites and equilibria.
The examples are semialgebraic and have any prescribed finite
smoothness. These are paper proofs.

*Theorem.* Fix an integer $k>=3$. For every $m>=1$ and every
$epsilon>0$ there are 66 distinct sites $p_j$ on a sphere and positive
$C^k$ functions $q_j$ on $RR^3$ with
$norm(q_j-1)_(C^k)<epsilon$. Set $d_j=norm(X-p_j)$. Off the sites
we have both equations
$
   V(X)=sum_j frac(q_(j)(X),d_j), quad
   F(X)=-nabla V(X)=sum_j frac(q_(j)(X),d_j^3)(X-p_j). quad (1)
$
All zeros of $F$ are regular. Their number $M$ is finite and at least
$2m+2$. In an open neighborhood of every zero the strengths are
constant, so the entire field germ there is an ordinary Coulomb
field. The strengths are also constant near all sites and at infinity.
Both $sqrt(norm(F))$ and $norm(F)/V$ are subharmonic off the sites.

*Path bound.* Fix any semialgebraic test in position and the jets
through order $k$ of the strengths, potential and field. Free real
parameters are allowed. On every rational path with common denominator
and numerators of degrees at most $d$, its truth set off the sites has
at most
$
    C (d+1)
$
connected components. The constant depends only on $k$ and the test.
It is independent of $m,epsilon$, the test parameters and the path.
We use the same examples simultaneously for all $d$.

*Scope.* This gives no counterexample with fixed charges. In
particular, harmonicity in the transition shells is missing. The path
bound survives even for tests that inspect the strengths themselves.

*Stronger version.* Starting on page 19 we allow an additional
compact region of variable strengths. A modification then satisfies
$C (d+gamma+1)$ for paths given by meromorphic coordinates of degree
at most $d$ on *every* real compact Riemann surface of genus $gamma$.
It retains the same 66 sites at each scale and the same local
Coulomb condition at every zero.

#pagebreak()
= The signed three-dimensional count

Omit the sites and zeros to obtain $Omega$. Set
$
  A=D F, quad g=-nabla log norm(F)=-frac(A F,norm(F)^2), quad
  Y_i=arctan g_i.
$
For the examples in (1),
$
  integral_Omega det D Y dif X = pi^(3)(M-66). quad (2)
$
Thus signed area is unbounded while the constants in the path
bound stay fixed. In particular, every scalar level $v dot g=c$,
every coordinate level of $Y$ and the condition $det A=0$ obey the
path bound. It handles identically vanishing intervals by counting
components. It also bounds the integrated variation of each $Y_i$
on the path by $pi C(d+1)$ by the one-dimensional area formula.

For fixed strengths the relevant comparison is
#raw("Energy.area_angles") in #raw("PolyMax/Energy/Area"). The
argument below tests how much of the area identity can be recovered
from path bounds and local information. It strengthens the variation
obstruction in #raw("maxwell-ray-index.typ") in two ways. We retain
level counts of arbitrary fixed semialgebraic tests in the jets on
rational paths of unbounded degree, and the field is a genuine
gradient with Coulomb formulas for both potential and field.

== Why the paths cannot follow the examples

The unperturbed local model has an entire critical oval. We use
$
   P(x,y)=x^4+y^4-1, quad Gamma={ (x,y,0) : P(x,y)=0 } .
$
The complex projective completion in the plane has genus three.
Rational paths have a uniform length bound close to this particular
curve. For paths of degree $d$ the length in the plane at distance
$O(delta)$ from the oval is $O(d/log(1/delta))$, counting repeated
traversals. We prove the estimate next. It permits $m$ independent
modifications along the oval at widths exponentially small in $m$.
A separate Wronskian argument controls repeated oscillation within
each modification.

#pagebreak()
= A length bound near a hyperbolic curve

Let $C subset PP^(2)(CC)$ be a fixed smooth connected projective plane
curve of genus at least two with homogeneous equation $H=0$ of
degree $b$. Take the Fubini–Study metric and set
$
   h([Z])=log frac(norm(Z)^b,abs(H(Z)))
$
with value $+infinity$ on $C$. Let
$Phi: PP^(1)(CC) -> PP^(2)(CC)$ be a morphism given by homogeneous
polynomials of degree $d$ without a common zero. Length and area
below are computed on the source with multiplicity under $Phi$.
Use the round metric on the source.

*Tube estimate.* For $L$ sufficiently large, the complex area above
$ {h>L}$ is $O_(C)(d/L)$. If $Phi$ is real, in any fixed compact part
of the real affine chart the Euclidean length of the real path
above $ {h>L}$ is also $O(d/L)$, with a constant depending on that
compact set and $C$. Constant maps have zero length and area.

For the quartic $H=X^4+Y^4-Z^4$, smoothness follows from the three
partials. Projection to $x$ gives the connected four-sheeted cover
$y^4=1-x^4$ with four totally ramified points and no branching at
infinity. Indeed continuation about a simple root cycles all sheets.
Lifting a triangulation with the branch values among its vertices
gives Euler characteristic $4 dot 2-4 dot 3=-4$. In the chart
$Z=1$, $abs(P)<delta$ implies $h>log(1/delta)$.

== Related result

#link("https://www.numdam.org/article/ASENS_2006_4_39_3_527_0.pdf#page=2")[Duval's theorem
on Ahlfors currents] says that an irreducible algebraic curve
charged by such a current in a projective manifold is rational or
elliptic. The proof here is direct for a fixed smooth plane curve.
We will need the length of the real part and uniformity in $d$.
The boundary of a tube on the parameter sphere can have many
components, even when their total image length is small.

#pagebreak()
= A signed area estimate for planar domains

Write $omega$ for the Fubini–Study area form on $C$. For any smooth
map $f$ of a compact oriented surface $S$ of genus zero with boundary
into $C$,
$
   abs(integral_S f^* omega) <= C_0 "length"(f|_(partial S)). quad (3)
$
The constant depends only on the target. The formula also applies
to a finite union of such surfaces. One may use piecewise smooth maps
with matching traces across smooth seams.

By #link("https://ems.press/content/book-chapter-files/23489#page=17")[uniformization],
$C$ has the upper half-plane as universal cover with its hyperbolic
metric. On $C$ the two metrics are uniformly comparable. The lifted
form is $frac(B(u,v),v^2) dif u ∧ dif v$ with $B$ positive and bounded.
It has a primitive of bounded hyperbolic norm,
$
  alpha=(integral_v^infinity B(u,s) frac(dif s,s^2)) dif u.
$
Differentiation is legitimate since the hyperbolic gradient of $B$
is bounded. The integral of $alpha$ around a lifted geodesic triangle
is uniformly bounded, since a hyperbolic triangle has
#link("https://www.math.brown.edu/reschwar/Papers/surfacebook.pdf#page=122")[area
at most $pi$].

Choose $ell>0$ small enough that every loop of hyperbolic length
less than $ell$ lies in a coordinate disk and lifts to a closed loop.
Cap all such image loops by filling the corresponding source circles
with disks mapped into these coordinate disks. One may contract to
a point there, using a smooth radial cutoff constant near the disk
center. The absolute value of the signed area added by each cap is
bounded by a constant times the loop length, by the primitive and
Stokes' theorem. If the resulting surface is closed, it is a sphere
and its map lifts globally, giving signed area zero.

In the remaining case the number of boundary circles is at most
the total remaining hyperbolic length divided by $ell$. It suffices
to bound the area by a constant times that number plus a constant
times the total length.

#pagebreak()
= Straightening and projection

Mark three vertices on each remaining boundary circle. If there
are $r$ circles, cut along $r-1$ disjoint joining arcs to make a
disk, using at most $O(r)$ further vertices for the endpoints.
Triangulate the resulting polygon by $O(r)$ triangles. Each face
map lifts separately. Its signed area equals the integral of $alpha$
on its lifted boundary. Straighten each lifted edge by the hyperbolic
geodesic joining its endpoints. The integral on the new triangle is
bounded as on the previous page.

On an internal edge the two straightening errors cancel. In fact
the two lifts of the edge differ by a deck isometry, which also
matches the geodesics. Pulling back $alpha$ by this isometry changes
it by a closed form, exact on the upper half-plane. Thus the error
is identical in the two lifts, with opposite orientations in the
boundary sum. This also handles the paired copies of the cuts.
For an original boundary edge the error is at most twice its lifted
length times the norm bound on $alpha$, by minimality of the geodesic.
This proves (3), with no dependence on the number of short loops.

== Holomorphic maps into a fixed tube

Let $omega_2$ be the ambient Fubini–Study form. In a small fixed
tubular neighborhood of $C$ let $r_C$ be the smooth normal projection.
There is a bounded one-form $beta$ on a smaller closed tube with
$
  omega_2=r_C^* omega + dif beta .
$
Indeed contract the normal fibers smoothly to zero and integrate the
contraction of the closed form with the homotopy velocity, by the
homotopy formula. Compactness bounds this primitive and the derivative
of $r_C$. The normal tube itself follows from the inverse function
theorem for the normal exponential map at the zero section and
compactness.

If $Phi(S)$ lies in this tube for a smooth domain $S$ of the
parameter sphere, the complex area satisfies
$
 integral_S Phi^* omega_2 <= C_1 "length"(Phi|_(partial S)). quad (4)
$
Apply (3) to $r_C ∘ Phi$, then Stokes to $Phi^* beta$.
Holomorphicity makes the left side actual area. In particular a
nonconstant sphere cannot lie entirely in this tube.


#pagebreak()
= Choosing the tube boundary

Write $u=h ∘ Phi$. Assume $Phi$ nonconstant. With normalization
$omega_2=i partial overline(partial) log norm(Z)$ in a local
holomorphic lift, we have
$
  integral_(PP^1) Phi^*omega_2 = pi d, quad
  Delta u dif A_0=2b Phi^* omega_2 quad "off " Phi^(-1)(C).
$
Here $dif A_0$ is round area. In a complex coordinate the form pulls
back to half the Euclidean Laplacian of the log norm times Euclidean
area. For the total area, use the polynomial lift on the affine
source line. Its log norm at radius $R$ is
$d log R+O(1)$ with radial derivative $d/R+O(R^(-2))$.
The second formula follows because the log modulus of the nonvanishing
polynomial in the denominator is harmonic. The pullback area density
is half the squared Hilbert–Schmidt norm of $D Phi$ by conformality.

For a finite regular value $s$, let $l(s)$ be the image length of
$ {u=s}$ and let $A(s)$ be the area over $ {u>s}$. Integration on
$ {u<=s}$ gives
$
  integral_(u=s) norm(nabla u) dif l_0 <= 2 pi b d ,
$
where $dif l_0$ is round arclength. For all sufficiently large $T$,
$ {u>=T/2}$ maps into the fixed tube. By the
#link("https://lwmath.github.io/files/Simon_GMT.pdf#page=82")[coarea
formula] and Cauchy–Schwarz,
$
 integral_(T/2)^T l(s) dif s
 &<= integral_(T/2<u<T) norm(D Phi)_"HS" norm(nabla u) dif A_0 \
 &<= C_2 sqrt(A(T/2) d T).
$
The second factor uses coarea again with the preceding boundary
bound. The function $u$ is smooth on this finite band and the
critical values have measure zero. Hence some regular $s in (T/2,T)$
has
$
 l(s)<=C_3 sqrt(d A(T/2)/T), quad A(T)<= A(s)<=C_1 l(s).
$
The last inequality uses (4) on the closure of the preimage.
Regular level boundaries are compact smooth one-manifolds.

#pagebreak()
= Passing to real length

Set $B(T)=T A(T)/d$. The preceding inequalities give
$B(T)<=C_4 sqrt(B(T/2))$. On a fixed starting interval $[T_0,2T_0]$
the total area bound gives $B(T)<=2pi T_0$. Inductively on doubled
intervals $B$ is bounded by $max(2pi T_0,C_4^2)$. Thus $A(L)=O(d/L)$.
For $T=L$ the same choice gives both $l(s)$ and $A(s)$ of order
at most $d/L$.

Fix a nonnegative smooth cutoff $chi$ supported in the affine
target chart and equal to one near the compact set of interest.
Write $Z$ for the affine coordinates of $Phi$. For $0<eta<1$ use
$
  w_eta=(chi ∘ Phi) sqrt(norm(Im Z)^2+eta^2)
$
extended by zero outside the chart. The square root has nonnegative
Laplacian by convexity and harmonicity of the imaginary coordinates.
Its first derivatives on the cutoff support are $O(norm(D Phi))$,
and derivatives hitting the cutoff in the Laplacian of the product
cost at most $C norm(D Phi)^2$ by the chain rule. Consequently
$
  (Delta w_eta) dif A_0 + C Phi^*omega_2
$
is a positive measure of mass $O(l(s)+A(s))$ on $ {u>s}$. Indeed
$norm(nabla w_eta)<=C' norm(D Phi)$ there, so the boundary integral
is controlled by image length, using conformality on the boundary.

Pass to $eta=0$ by distributional convergence, testing first with
compactly supported cutoffs between zero and one in this open domain.
In a real source coordinate $t+i v$, along the real axis where
$Z'(t)!=0$,
$
   norm(Im Z(t+i v))=abs(v)(norm(Z'(t))+O(v))
$
with smooth positive second factor locally. Thus the limiting measure
contains $2(chi ∘ Phi) norm(Z'(t)) dif t$ on that axis, by the jump
of the normal derivative. The finitely many branch points contribute
no real length. This proves the real estimate over $ {u>L}$.

#pagebreak()
= Paying for visits to disjoint balls

Choose $m$ centers $a_j$ on a fixed short arc of $Gamma$, equally
spaced in arclength. Their planar projections have mutual distance
at least $c/m$ by choosing the arc with one tangent coordinate bounded
away from zero. Take the outer radii of the modification balls equal
to $2delta$, where
$
 0<delta<=c_0 e^(-m).
$
Choose $c_0$ sufficiently small for disjointness and for the estimates
below. One can decrease $delta$ further as needed.

Let $X(t)=(x(t),y(t),z(t))$ be any real rational path as on page one.
Remove undefined parameters, including any common denominator zeros
canceled in simplifying the formulas. Its planar projection extends
to a real morphism of the complex projective line of degree at most
$d$, by homogenizing and canceling common factors. The projection
may be constant.

Every visit to a ball is on the portion where
$
  abs(x),abs(y)<=2, quad abs(P(x,y))< C_5 delta .
$
This portion and its complement have $O(d+1)$ intervals and points,
by clearing denominators in these fixed polynomial tests. Constant
tests cause no cuts. By the length theorem the total planar variation
on this portion is $O(d/m)$. Split each interval by accumulated
planar arclength into pieces of length at most $c/(3m)$. In total
there are $O(d+1)$ pieces, and each can meet at most one ball since
$4delta<c/(3m)$. The estimate includes repeated visits. In particular
it applies to paths nearly vertical over the plane.

== Why the logarithm occurs

A real arc of the oval is the graph $y=(1-x^4)^(1/4)$ on
$[-1/2,1/2]$. Truncating its convergent binomial series after $j$
terms gives a polynomial path of degree $O(j)$ with error $O(16^(-j))$
and planar length at least one on this interval. Thus even for this
curve a uniform bound with $o(d/L)$ in place of $O(d/L)$ as $L$
tends to infinity is impossible.

#pagebreak()
= Oscillation inside the pieces

Suppose the data to be tested have a fixed semialgebraic formula
outside the balls and a fixed one on and around a single ball,
with numerical parameters allowed to depend on the ball. The latter
formula must agree with the exterior data wherever it is used
outside that ball. We will arrange this by a single cutoff profile.
Then the path bound on page one follows.

Indeed, after
#link("https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=29")[real
quantifier elimination], each piece uses a bounded number of polynomial
sign tests of bounded degree $D$ in position. Coefficients can vary
from piece to piece. One can also include a fixed number of extra
rational inputs of degrees at most $d$ in the path parameter. Clear
denominators by a common even power on the defined domain, including
the extra inputs. All the resulting polynomials lie in one vector
space of bounded dimension and degree $O(d)$. Indeed take the span
of the cleared monomials of degree at most $D$ in the inputs.

Choose any basis $f_1,...,f_r$ of this span. Each initial Wronskian
$W(f_1,...,f_j)$ is a nonzero polynomial of degree $O(d)$.
For nonvanishing, row reduce the corresponding polynomials to
distinct degrees. The top determinant coefficient is a nonzero
Vandermonde factor times the product of leading coefficients.
Cut once more at the zeros of all these Wronskians. This costs
$O(d+1)$ points *across all pieces*.

On each remaining interval any nonzero member of the span has
at most $r-1$ distinct zeros. Divide by $f_1$, differentiate and
apply Rolle's theorem inductively. The shortened list
$(f_i/f_1)'$ for $i=2,...,r$ has initial Wronskians
$W(f_1,...,f_j)/f_1^j$, by the product rule and expansion along
the constant column. A constant quotient is immediate. This proves
the assertion, including Boolean combinations by cutting at the
zeros of all nonidentical tests on each interval. Endpoints and
exceptional singletons cost only $O(d+1)$ in total.


#pagebreak()
= A harmonic model with a critical oval

In space use the harmonic polynomial
$
   U_0=z P(x,y)-z^3/6 Delta_(x y) P+z^5/120 Delta_(x y)^2 P.
$
Here $Delta_(x y)$ denotes the planar Laplacian. The polynomial is
harmonic by cancellation, since the third iterated planar Laplacian
vanishes. Along $Gamma$ the gradient vanishes and the Hessian
eigenvalues are
$
   norm(nabla P), quad -norm(nabla P), quad 0,
$
with kernel the tangent to $Gamma$. Indeed only the two mixed
entries with the vertical direction, and their transposes, can be
nonzero. The planar gradient is nonzero all along the oval.

Take a fixed small closed tubular neighborhood $K$ of $Gamma$.
For example, use the normal coordinate $r$ in the plane and the
vertical coordinate $z$, with $r^2+z^2<=r_0^2$. Write $s$ for
arclength along the oval. If $W$ is a fixed $C^(k+1)$ function
and $t$ is sufficiently small, the two equations
$
  partial_(r)(U_0+t W)=partial_(z)(U_0+t W)=0
$
in $K$ give a single graph $(r,z)=b(s,t)$ near the zero section.
Indeed the derivative in the two normal variables is invertible
there. Use the implicit function theorem in finitely many charts,
choosing the initial tube small enough for local uniqueness and
then using compactness outside those chart neighborhoods.
In particular $b(s,0)=0$.

The remaining equation is vanishing of the derivative in $s$ of the
potential restricted to this graph. After dividing that derivative
by $t$ it converges in $C^1$ as $t ->0$ to $(W|_Gamma)'$, since the
normal derivatives vanish on the graph. Equivalently integrate the
$t$ derivative of the restricted potential, which is $W(s,b(s,t))$.
Each simple zero on the oval gives one nearby regular critical point.
The normal Hessian is invertible and its Schur complement is exactly
the second derivative on the graph. If all the limiting zeros are
simple these give all critical points in $K$.

#pagebreak()
= Two simple roots in each ball

Take $l(X)=x+y$. Its restriction to the oval has exactly two
critical points, both nondegenerate. Indeed $(1,1)$ is parallel to
$(x^3,y^3)$ exactly at the two diagonal points, where the curvature
is nonzero. Choose the short arc of page eight, with tangent $T$
oriented so that $partial_T l>=c_6>0$ there. At center $a_j$ write
$T_j=T(a_j)$, $lambda_j=partial_(T_j) l$ and put
$
  u=frac(T_j dot (X-a_j),delta), quad v=z/delta, quad
  H_j=lambda_j delta (-2u+u^3/3-u v^2).
$
Each $H_j$ is a harmonic cubic in space.

Use a fixed semialgebraic $C^(k+2)$ nonincreasing function $chi$,
equal to one below $9/4$ and zero above $4$. For instance on the
middle interval integrate $(s-9/4)^(k+2)(4-s)^(k+2)$ from the
argument up to $4$, dividing by the full interval integral. Set
$
 chi_(j)(X)=chi(norm(X-a_j)^2/delta^2), quad
 W=l+sum_j chi_j H_j .
$
The support balls are disjoint and lie inside $K$ for small $delta$.
On the oval about $a_j$ use arclength $delta h$ from the center.
After subtracting $l(a_j)$ and dividing by $lambda_j delta$, the
restriction of $W$ converges as $delta -> 0$ in $C^2$ on $abs(h)<=3$ to
$
    h + chi(h^2)(-2h+h^3/3).
$
This follows from the arclength Taylor expansion, uniformly in the
choice of center. Its derivative is $h^2-1$ for $abs(h)<=3/2$ and
is at least one on $3/2<=abs(h)<=2$, since the cubic derivative is
positive and $h(-2h+h^3/3)<=0$. Outside it is one.
Each ball meets the oval only on the indicated arclength chart for
small $delta$, by smooth embedding and compactness. Hence there are
two simple critical points per ball, both strictly inside the core
$norm(X-a_j)<3delta/2$. Elsewhere only the two original ones remain.

#pagebreak()
= Stability and a common set of sites

Fix $m$, then $delta$ small as above, and finally a sufficiently
small $t>0$. The function
$
  U=U_0+t W
$
has exactly $2m+2$ regular critical points in $K$. None lies on
$partial K$ or in any closed transition shell
$3delta/2<=norm(X-a_j)<=2delta$. These conclusions are open for
the $C^(2)(K)$ norm. Around each simple zero, postcompose the gradient
in local coordinates with its inverse linearization on the target.
Subtracting this normalized gradient from the identity gives a strict
contraction of a small closed ball into itself, also for nearby
functions. Use a positive gradient minimum on the compact remainder.
We may also take $t$ small enough to have $U$ arbitrarily close to
$U_0$ in $C^(3)(K)$ for each fixed $m,delta$.

== A spherical design of size 66

Take the six latitudes with heights $plus.minus sqrt(u_i)$ where
$u_i$ are the three roots of
$
   u^3-u^2+u/5-1/105=0 .
$
The signs at $0,1/10,1/5,1$ alternate, locating one root in each
successive interval. On each latitude take eleven equally spaced
longitudes. Denote the resulting unit directions by $b_i$.
The uniform average is exact for sphere polynomials of degree at
most six. Indeed the longitude sum integrates all frequencies
through six. The constant frequency is a polynomial in height of
degree at most six, since each surviving horizontal power contributes
an integer power of $1-z^2$. Surface area gives uniform height on
$[-1,1]$. Odd moments vanish by symmetry and
$
   1/3 sum_i u_i^j=1/(2j+1) quad (j=1,2,3)
$
by the cubic's coefficients. The sum here uses the three roots.

The same points are unisolvent through degree five. On any latitude
the eleven samples determine every frequency through five. For
frequency $l$, divide out $(1-z^2)^(abs(l)/2)$. The remaining
polynomial of degree at most $5-abs(l)$ is determined by the six
distinct heights, as required.

#pagebreak()
= Realizing the harmonic terms

Put the sites at $p_i=R b_i$ for large $R$. On any fixed bounded
set the
#link("https://dlmf.nist.gov/18.12.E11")[Legendre expansion] gives
$
  1/d_i=sum_(a>=0) R^(-a-1) Z_(a)(X,b_i), quad
  Z_(a)(X,b)=norm(X)^a P_(a)((X dot b)/norm(X)),
$
using polynomial continuation at zero. Here $P_a$ is the Legendre
polynomial of degree $a$. Truncation after $a=D$ gives remainder
$O(R^(-D-2))$ with any fixed number of derivatives. Indeed after
factoring out $R^(-1)$ the normalized kernel is a smooth function jointly of
$X$ and $1/R$ on a neighborhood of the compact set at $1/R=0$.

For each harmonic polynomial $H$ of degree at most five there exist
fixed real coefficients $c_(i a)(H)$, linear in $H$, such that
$
   sum_i c_(i a)(H) Z_(l)(X,b_i)=cases(
      H_(a)(X) & quad l=a,
      0 & quad l!=a
   ) quad (0<=l<=5),
$
where $H_a$ denotes the homogeneous part of degree $a$.
Indeed in the variable $b$ the $Z_l$ belong to mutually orthogonal
spherical harmonic spaces. On the space of degree $a$ the
#link("https://dlmf.nist.gov/14.30.E9")[addition theorem] gives a
functional producing $H_a$, by integration against a scalar multiple
of its restriction to the sphere. Extend by zero on the other degrees
and use the injectivity of evaluation just proved. These choices
can be made linearly and $c_(i a)=0$ for an absent homogeneous part.

Set
$
  c_(i)(H,R)=sum_(a=0)^5 R^(a-6)c_(i a)(H), quad
  J_(R)(H)=R^7 sum_i frac(c_(i)(H,R),d_i).
$
Then $J_(R)(H) -> H$ in every fixed $C^(j)(K)$ norm. Also
$R^(7)(sum_i 1/d_i-66/R) -> 0$ in those norms by exactness through
degree six and vanishing of the mean in positive degrees.

#pagebreak()
= Local variations of strengths

Use provisional strengths
$
   q_i^* =1+c_(i)(U_0+t l,R) + t sum_j chi_j c_(i)(H_j,R).
$
Write $V=sum_i q_i^* / d_i$. For the fixed parameters chosen so far,
$
    R^(7)(V-66/R) -> U quad "in " C^(3)(K).
$
Consequently all critical points in $K$ and the exclusions on the
shells persist for large $R$. All the strengths tend to one in
$C^(k+1)$ on space. The varying part is $O(R^(-3))$ in that norm
since each $H_j$ has degree at most three. Constants here may depend
on $m,delta,t,k$.

== Correcting the gradient exactly

The extra vector in the negative gradient of $V$ is
$
   D=-sum_i frac(nabla q_i^*,d_i)
    =-t R^(-7) sum_j J_(R)(H_j) nabla chi_j.
$
It is supported on the shells and is $O(R^(-7))$ in $C^k$. We seek
four corrections $tau_i$ on affinely independent directions, zero
on all other indices, such that
$
 sum_i frac(R tau_i,d_i)=0, quad
 sum_i R^2 tau_i frac(X-p_i,d_i^3)=R^2 D .
$
On a fixed bounded neighborhood of $K$ the four columns tend in
$C^k$ to $(1,-b_i)$, so the system has a bounded smooth inverse
with bounded derivatives through order $k$. Such directions exist
by unisolvence. The corrections are $O(R^(-5))$ in $C^k$ and extend
by zero outside that neighborhood. This leaves $V$ unchanged,
and $q_i=q_i^*+tau_i$ satisfies both identities (1) everywhere.

In particular the varying strengths are positive for large $R$. The
correction uses the same four sites in every shell. No correction
is made in the cores, where the potential and field are those of
genuine constant positive charges at these 66 locations. Different
cores can use different constant vectors.


#pagebreak()
= Global regularity and tests of the jets

Finally add a sufficiently small vector of constants $beta_i$ to
the strengths, keeping the notation $q_i,V,F$ for the result.
This preserves both identities (1), the roots and exclusions in $K$
up to small motions, and positivity. The constants can be taken
smaller than $R^(-8)$, so they preserve all limiting estimates for
the potential and its derivatives on $K$.

Outside the balls the field is now the ordinary field of a single
vector of constant strengths. For almost every $beta$ all roots of
that ordinary field are regular. Indeed the derivative in $beta$ at
each nonsite point has columns $(X-p_i)/d_i^3$ spanning space by
affine spanning of the sites. Thus the incidence manifold of zeros
is smooth of dimension 66. Projection to $beta$ has singular derivative
exactly where the spatial derivative of the field is singular, as
seen by setting the parameter variation to zero in the tangent
equation. Apply
#link("https://math.berkeley.edu/~jchaidez/materials/reu/lee_smooth_manifolds.pdf#page=147")[Sard's theorem].
The constant-strength assertion is also proved in Lean as
#raw("PolyMax.ae_regular_weights").

With such a choice all roots are regular. They avoid neighborhoods
of the sites by dominance of each pole, and a neighborhood of
infinity by positivity of the total exterior strength. The root
set is therefore compact and discrete, hence finite. Each root
lies either in a core or away from every closed ball. All strengths
are locally constant there.

== Applying the path argument

Each formula within one ball uses only 66 distances, linear algebra
of fixed size and polynomials of bounded degree, with the center,
tangent, coefficients and scales as parameters. Extend this formula
by the common exterior formula off that ball. Derivatives through
order $k$ have the same fixed semialgebraic description, by
differentiation on each open region and continuity across the
boundary spheres. The cutoff has two extra derivatives. Site
exclusions are fixed polynomial tests. Thus the single-ball
hypothesis of page nine holds, including for the strengths themselves.
No bound on the sizes of the numerical parameters is required.

#pagebreak()
= Two subharmonic functions

On $Omega$ put $S=norm(F)$, $e=F/S$ and $w=sqrt(S)$. Since $A$ is
symmetric, differentiating gives
$
    2 S^(3/2) Delta w
       = tr(A^2)+F dot Delta F - 3/2 norm(A e)^2 . quad (5)
$
Off the transition shells $Delta F=0$ and $tr A=0$ by harmonicity.
In a basis starting with $e$ the last two diagonal entries have
squares summing to at least half the square of the first entry.
The off-diagonal entries occur twice in $tr(A^2)$, proving
$Delta w>=0$ there.

On $K$ use the rescaled quantities
$
   V'=R^7 V, quad F'=R^7 F, quad A'=R^7 A, quad S'=norm(F').
$
At points of $Gamma$ in the model $U_0$, the corresponding right
side of (5) is at least $norm(nabla P)^2/2$ for *every* unit
vector $e$, by the three eigenvalues and harmonicity. By compactness
this strict margin persists throughout $K$ on choosing the tube
small enough at the outset. Then take $t$ sufficiently small and
$R$ sufficiently large. By $C^3$ approximation the right side of
(5) for the primed field is bounded below by a fixed $c_7>0$ on $K$,
uniformly in $e$. This proves the first inequality and gives a
strict margin on every transition shell.

For the second inequality use
$
  Delta(S/V)=frac(2w,V) Delta w
     +2/V norm(nabla w-w/V nabla V)^2 - frac(S Delta V,V^2) .
$
Off the shells this is nonnegative. Inside, apply the same identity
with primed quantities. The first term is at least
$c_7/(S' V')$, whereas the absolute value of the last term is at
most $C_8 S'/(V')^2$. Both $S'$ and $Delta V'$ are bounded and
$V'=66 R^6+O(1)$. This proves the claim. At a zero the two functions
are continuous, nonnegative and zero, giving the submean inequality
directly.

#pagebreak()
= Flux budgets and signed area

Write $Q_i$ for the common exterior values of the strengths,
$Q=sum_i Q_i$. The two total fluxes are
$
  integral_Omega Delta sqrt(S) dif X
    &=4 pi (sum_i sqrt(Q_i)-sqrt(Q)), \
  integral_Omega Delta(S/V) dif X &=4 pi (66-1).
$
Indeed at a pole at radius $r$ the leading terms are
$sqrt(Q_i)/r$ and $1/r$. At infinity they are $sqrt(Q)/r$ and
$1/r$. These expansions differentiate termwise, by the ordinary
Coulomb formulas. At a regular root, $S$ is comparable to distance
$r$ and has bounded first derivatives off the root. The gradients of
the two functions are respectively $O(r^(-1/2))$ and $O(1)$.
Excising small balls and applying the divergence theorem gives the
formulas, since the integrands are nonnegative. Compare
#raw("maxwell-curvature.typ").

== Counting by the level map

For any nonzero regular value $a$ of $g$, its fiber is compact.
Indeed $g -> 0$ at infinity. At a pole in direction $v$ of unit
length, $r g -> 2v$. At a root with derivative $B$, we have
$
   r g -> -frac(B^2 v,norm(B v)^2).
$
Both limits are uniform by the local expansions. Thus the normalized
map of $g-a$ on small outward spheres has degree $+1$ at each pole
and $-1$ at each root. Here $B^2$ is positive definite. On a large
sphere the degree is zero. Apply Stokes to the pullback of the unit
sphere area form after removing small balls also about the regular
preimages. Each such ball contributes $sign det D g$, by the linear
approximation. Hence the signed fiber count is $M-66$.

For this fixed semialgebraic $g$ the regular fiber sizes are
uniformly bounded by
#link("https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=63")[Hardt's theorem].
Coordinatewise arctangent preserves signs and gives a cube of volume
$pi^3$. By Sard's theorem and the
#link("https://lwmath.github.io/files/Simon_GMT.pdf#page=71")[area formula],
the determinant is absolutely integrable and (2) follows.


#pagebreak()
= Scaling and a test that detects the oval

The same 66 unit directions work as the actual sites if one asks
for closeness of the strengths to one through order three. Still
take any $k>=3$ for smoothness and the path tests. Indeed change
coordinates by $X=R Y$ and use
$
   tilde(q)_(i)(Y)=q_(i)(R Y), quad
   tilde(V)(Y)=R V(R Y), quad tilde(F)(Y)=R^2 F(R Y).
$
Both equations (1) hold at unit scale. The varying part of $q_i^*$
has $C^3$ norm at most $C_(m,delta) t R^(-3)$ before scaling.
The corrections are $O(R^(-5))$ there. Hence first decreasing $t$
and then increasing $R$ gives any desired $C^3$ closeness in the
new coordinates. Higher derivatives may grow. Scaling just changes
parameters in the path tests. Both fluxes and the signed integral
are invariant under this scaling, the latter by the degree argument.

== Which hypotheses are lost?

There is genuine failure of harmonicity. In a core the difference
of the potential from its ordinary exterior formula is
$t R^(-7) J_(R)(H_j)$. This is nonzero somewhere in each core for
large $R$, since the polynomial $H_j$ is nonzero there. A harmonic
potential on the whole complement of the sites would agree with
the exterior formula throughout by analyticity. Making the defects
small in any fixed finite number of derivatives in the original
coordinates does not restore this continuation.

For the construction so far, one low-degree algebraic test *does*
detect the modifications. Use the fixed genus-three curve $Gamma$
and the polynomial vector $T=(-partial_y P,partial_x P,0)$.
The scalar $T dot F$ on the oval has at least $2m+2$ simple zeros.
Indeed the tangential derivative of $U$ there is that of $t W$.
For each fixed $m,delta,t$ the scaled potentials, after subtraction
of a constant, converge to $U$ in $C^2$ on this curve. We next show
how to avoid even this obstruction by allowing the target curve to
vary and admitting one more region of variable strengths.


#pagebreak()
= Paths of arbitrary genus

Here is a stronger variant. Let $D$ be a compact connected Riemann
surface of genus $gamma$ with antiholomorphic involution. Its fixed
locus $D(RR)$ is a disjoint union of circles, possibly empty.
A path is a triple of real meromorphic functions on $D$, restricted
to $D(RR)$ away from their poles. Real means that the involution
acts by complex conjugation on their values. The degree of a function
is its total pole order, zero for constants.

*Theorem.* The conclusions on page one hold with a change in
the allowed variation of strengths. We now permit variation away
from the roots within one additional fixed compact patch of $K$.
The path estimate strengthens as follows.
For every path as above with each coordinate of degree at most $d$,
the number of connected components of the truth set in the
parameter domain is at most
$
  C (d+gamma+1).
$
One can include a fixed number of further real meromorphic inputs
of degree at most $d$, with their poles also excluded. The constant
is independent of $m,epsilon,d,gamma,D$ and numerical parameters of
the test. The signed area, fluxes and scaling conclusions persist.
At every zero the field is still exactly that of positive constant
strengths on an open neighborhood.

The estimate concerns branches on the source. For instance it
applies to the real normalization of a projective curve with affine
coordinate functions. It makes no assertion about isolated real
points of a singular curve having no real point above them.

== Three changes

First, we keep track of the coefficient of source genus in the tube
estimate. A target of sufficiently high genus makes this coefficient
small. Second, we allow sparse powers of the path coordinates with
arbitrarily large exponents. Their logarithmic derivatives give
one Wronskian partition at controlled cost. Third, we bend a patch
of the critical oval to follow a high-degree sparse equation and
replace it inside each core by a low-degree harmonic model. The
width of the balls can be as small as needed after the new target
curve is fixed.

#pagebreak()
= Separating the genus contribution

Let $C$ be a smooth plane target of degree $b$ and genus $G>=2$
meeting the line at infinity transversely in $b$ points. Let
$Phi:D -> PP^(2)(CC)$ be given by affine meromorphic coordinates
$(x,y)$, with common poles of total order $a$. Here each point
contributes the larger of the two pole orders, allowing zero for
a regular coordinate. The map extends over these points by clearing
the poles locally. Its total area is $pi a$. Apply the calculation
on page six to the lift $(x,y,1)$ off the poles. At a pole of
common order $r$ the log norm is $-r log abs(t)$ plus a smooth
function in a local coordinate $t$, giving contribution $pi r$.
In particular the area of $C$ itself is $pi b$.

Let $sigma$ be the hyperbolic area form on $C$. Its integral is
$4 pi (G-1)$ by
#link("https://research.rug.nl/files/202787202/LIPIcs_SoCG_2021_31.pdf#page=4")[Gauss–Bonnet].
Thus by
#link("https://webspace.science.uu.nl/~crain101/manifolds-2023/DG-2023.pdf#page=177")[top-degree
de Rham cohomology], on $C$ we have
$
    omega = b/(4(G-1)) sigma + dif theta
$
for a smooth one-form $theta$. Its norm can depend on $C$.

Let $S$ be a smooth compact domain in $D$ mapped into the fixed
tube of page five. Then
$
  integral_S Phi^*omega_2
     <= K_C "length"(Phi|_(partial S)) + K_* frac(b gamma,G-1). quad (6)
$
Here and below $K_C$ can change from line to line and depend on
the whole target curve. $K_*$ denotes absolute constants, also
allowed to depend on the one fixed affine compact set for the
real trace. *All dependence on the metric geometry of the target
is confined to the boundary constant in (6).*

To see this, use the normal projection as on page five, absorbing
the exact forms into the boundary term. Apply the straightening
proof to the projected map with area form $sigma$, whose lift has
primitive $frac(dif u,v)$ of norm one. We spell out the count of faces.

#pagebreak()
= Uniformity of the genus coefficient

Cap short boundary loops as before, at cost bounded by image
length with a target-dependent constant. On a connected piece of
genus $p$ with $r$ remaining circles one needs $O(p+r)$ triangles,
with an absolute constant. Indeed join the boundary circles if
present, then make the usual paired cuts for the $p$ handles.
This yields a polygon with $O(p+r)$ edges, including the marked
boundary edges. A closed surface of positive genus uses the
$4p$-gon, and a closed sphere has signed area zero.

Each triangle costs at most $pi$ after straightening. All internal
errors cancel as on page five. Terms involving $r$ are absorbed
by length. The sum of the genera $p$ is at most $gamma$. One can
see this by cutting $D$ along the original boundary circles,
since a separating cut preserves the sum of genera and a
nonseparating cut decreases it. Capping changes no genus. Thus
the contribution independent of boundary is at most an absolute
constant times $gamma$ for $sigma$. Multiplication by $b/(4(G-1))$
proves (6).

== Complex area and real trace

Use the tube height $h$ of page three and any conformal source
metric. For $L>=L_(0)(C)$ both the complex area over $ {h>L}$ and, for real $Phi$,
the real length there in the fixed affine compact set satisfy
$
     K_C a/L + K_* frac(b gamma,G-1) quad "as an upper bound." quad (7)
$
If the image lies in $C$, use (6) on the whole source and the
cutoff proof on page seven without a boundary. Constant maps
are immediate. Otherwise put $E=K_* b gamma/(G-1)$ from (6).
The choice of regular $s in (T/2,T)$ on page six gives
$
  A(T) <= A(s) &<= K_C sqrt(a A(T/2)/T)+ E \
               &<= 1/4 A(T/2) + K_C a/T + E .
$
Thus $A(T)<=K'_C a/T+2E$ by induction on doubled intervals,
using the total area bound to start and $K'_C>=2 K_C$.
The same bound holds for $A(s)$. Apply Young’s inequality
separately to $l(s)$ to obtain $l(s)<=A(T/2)/4+K_C a/T$.
Thus its target-dependent constant also multiplies only $a/T$. The real trace
estimate costs only a fixed multiple of $A(s)+l(s)$, since its
cutoff and affine compact set are fixed. This proves (7).


#pagebreak()
= Sparse tests on a Riemann surface

Let $u_1,...,u_n$ be real meromorphic inputs of degrees at most
$d$ on $D$. Fix a list of at most $r$ monomials in these inputs,
of arbitrary nonnegative integer exponents. There is a partition
of the defined real locus into $O_(n r)(d+gamma+1)$ arcs and points
such that every element of their real span either vanishes identically
or has fewer than $r$ distinct zeros on each open arc.

Indeed $D(RR)$ has at most $gamma+1$ circles. Locally at a real
point there is a holomorphic coordinate making the involution
conjugation, by symmetrizing a coordinate after adjusting its phase.
The quotient is therefore a connected compact surface with these
circles as boundary. Its Euler characteristic is half that of $D$
by lifting a triangulation, and capping its boundary gives Euler
characteristic at most two. This proves the count.

Discard zero monomials, take a basis from the list and cut at
all zeros and poles of the nonzero inputs, at cost $O(n d)$.
For each initial segment $f_1,...,f_j$ of the basis put
$p=j(j-1)/2$. In a holomorphic coordinate $t$ form
$
     frac(W_(t)(f_1,...,f_j),f_1 dots.c f_j) (dif t)^p .
$
This is an intrinsic meromorphic $p$-differential since change of
coordinate acts triangularly on the derivative rows. Its only
possible poles are at the real and nonreal zeros and poles of
the nonzero inputs, with order at most $p$ each. Indeed an
order-$a$ derivative of any nonzero meromorphic function divided
by that function has pole order at most $a$, regardless of the
order of the function. The determinant uses each row once.

This differential is nonzero. Complex independence follows from
real independence by conjugation. At an ordinary point use constant
column operations on the functions to give distinct increasing
orders of vanishing of their germs. A nontrivial relation of germs
would hold globally by analytic continuation. The first determinant
coefficient after these operations is nonzero by the Vandermonde
calculation with these orders.

#pagebreak()
= Paying for sparse powers once

The divisor of the differential has degree $p(2 gamma-2)$, by the
#link("https://mathweb.tifr.res.in/Documents/Publications/Pamphlets/riemann.pdf#page=68")[canonical
divisor formula]. Equivalently divide it by the $p$-th power of
a nonzero meromorphic differential and count zeros and poles of
the quotient. For $p=0$ this is just the function case. Thus the
additional cuts at the real zeros of these differentials cost
$O_(n r)(d+gamma+1)$ in total. Split any remaining circle at one
point. Rolle's proof on page nine applies on each resulting open
arc, using a smooth real coordinate. Nonvanishing of the initial
Wronskians is independent of that choice. This proves the assertion.

Consequently the argument applies without any dependence on the
integer $b$ to polynomial tests of fixed degree in
$
   x,y,z,x^b,y^b
$
and any fixed number of extra meromorphic inputs. Include the
monomials of all these tests in a single list. This permits
different coefficients and different Boolean combinations of
bounded size on different pieces of a path, as on page nine.
Tests can first be reduced by quantifier elimination as long as
the initial formulas have fixed complexity using the displayed
inputs, treating the two powers as additional variables.

== The new target

Choose an even integer $b>=max(8,m)$. For arbitrarily small
$eta>0$ the plane curve
$
    P_b=P+eta E_b=0, quad E_b=x^b+y^b
$
has smooth projective completion $C$. At infinity the top form
has $b$ distinct zeros. In the affine chart each coordinate at
a singular point must be zero or satisfy
$x^(b-4)=-4/(b eta)$, and similarly for $y$. The equation then
requires $(1-4/b)(x^4+y^4)=1$. This excludes all but finitely
many positive $eta$ for singularities, since each nonzero coordinate
is a fixed choice of complex constant times $eta^(-1/(b-4))$.
For smooth choices $C$ is connected and has genus
$G=frac((b-1)(b-2),2)$ by the
#link("https://math.uchicago.edu/~farb/ModM4/jang1-11.pdf#page=9")[degree-genus formula].

#pagebreak()
= Uniform counting of the visits

Choose a fixed short arc of the original oval, inside the positive
quadrant and away from the diagonal. As before take $l=x+y$.
Require the arc and a slightly larger neighborhood on the oval
to admit an orientation with $partial_T l$ bounded below by a
positive constant. Work on a nearby arc of $P_b=0$, which can be
made arbitrarily close in $C^3$ for each fixed $b$ by choosing
$eta$ small. Thus the lower bound on the derivative and the
separation $c/m$ for the chosen centers are uniform, with possibly
smaller fixed constants. Take the centers in $z=0$.

Choose $L$ sufficiently large for (7) and such that $K_C/L<=1/m$.
This is done once for the target, independently of the source
curve, the test and its inputs. Then decrease $delta$ so that
every visit to a ball of radius $2delta$ around a center lies in
$
  abs(x),abs(y)<=2, quad abs(P_b)<e^(-L).
$
This is possible by continuity. On this portion $h>L$ for the
homogenization of $P_b$. Its defining conditions are sparse tests,
so the total number of pieces needed to isolate it is
$O(d+gamma+1)$ by the preceding argument. The projected length
there, counting traversals, is at most
$
   K_* (d/m+gamma/b).
$
Here the planar map has common pole order $a<=2d$, and
$b/(G-1)=2/(b-3)$. The constant is independent of $b,eta,m$.
This is the reason for retaining the separate genus coefficient
in (6).

Subdivide by arclength as on page eight. The cost of the new cuts
is $O(d+gamma+1)$ since $m<=b$. Every piece can meet at most one
ball. Refining by the Wronskian partition for any fixed test costs
only another $O(d+gamma+1)$ across all pieces. This proves the path
estimate provided the formulas fit the single-ball rule with the
additional sparse inputs. We now construct such formulas without
using any high-degree harmonic expansion at the sites.


#pagebreak()
= Bending only a patch of the critical oval

Use a fixed $C^(k+2)$ semialgebraic cutoff $rho$, even in $z$,
supported in the interior of $K$ where $x,y>0$, away from the two
extrema of $l$ on $Gamma$. Choose it equal to one on a neighborhood
of the short arc and all the balls, with support meeting $Gamma$
only in the slightly larger arc. A rescaled radial cutoff centered
on the plane suffices for sufficiently short arcs.

At each new center $a_j$ let $L_j$ be the first Taylor polynomial
of $E_b$ in $x,y$ there. With the same profiles $chi_j$ about the
new centers set
$
   B &= U_0 + eta z (rho E_b (1-sum_j chi_j) + sum_j chi_j L_j), \
   U &= B+t W, quad W=l+sum_j chi_j H_j .
$
Use the cubics of page eleven with tangent and slope taken on
$P_b=0$ at the center. There is no conflict of scales here.
For each fixed $b$, $B-U_0$ is $O_(b)(eta)$ in $C^(3)(K)$ independently
of small $delta$ and the number of disjoint balls. Indeed the only
rapidly varying part within a ball is
$
    eta z chi_j (L_j-E_b).
$
The Taylor remainder and its first and second derivatives are
$O_(b)(delta^2), O_(b)(delta), O_(b)(1)$, and its third derivatives are
bounded for fixed $b$. The factor $z$ is $O(delta)$ and each
derivative of the cutoff costs at most a factor $O(1/delta)$.
Thus every term with at most three derivatives is bounded as
claimed. Similarly the expression in parentheses in $B$ is bounded
in $C^2$ independently of $delta$ for fixed $b$.

First choose $eta$ sufficiently small for the bounds on $B-U_0$
below, avoiding the finite set of exceptional positive values. Then choose $L$ as above and $delta$ as small
as needed. In particular no bound on the geometry of the projective
target in terms of $b$ is required.

#pagebreak()
= Local harmonic cores on the new arc

The function $B$ is odd in $z$. Its vertical derivative on $z=0$ is
$
   tilde(P) = P + eta (rho E_b (1-sum_j chi_j) + sum_j chi_j L_j)|_(z=0).
$
This is a small $C^2$ perturbation of $P$ on the planar part of $K$.
Its zero set there is a single nearby oval, by strict monotonicity
in the original normal direction and the signs at the two ends of
each normal segment. It agrees with the original oval off the
patch. At each center the value and gradient of $tilde(P)$ agree
with those of $P_b$. Thus the new oval passes through all centers
with the required tangents.

This oval in $z=0$ is the whole critical set of $B$ in $K$. Indeed
all horizontal derivatives vanish in that plane, and the two
normal equations in the original coordinates have at most one
solution on each normal disk. To see the latter, their derivative
matrix in the disk is uniformly close to the invertible matrix of
$U_0$ at its center by taking $K$ thin and the $C^2$ perturbation
small. Integrating on straight segments gives injectivity.
The normal block stays nonsingular. The Hessian along the new oval
has only the mixed planar and vertical entries and their transposes,
as follows by oddness in $z$.

The arclength calculation on page eleven still applies to this
oval. Its curvature stays bounded independently of $delta$, and
the rescaled arclength parametrization about each center tends in
$C^2$ to its tangent line on bounded intervals. Indeed the scaled
second derivative is $delta$ times the original second derivative.
The balls meet only these local arcs by the uniform small $C^1$
graph representation. On the remaining modified arc the derivative
of $l$ stays positive in the chosen orientation. Thus $W$ restricted
to the new oval has exactly $2m+2$ simple critical points.

For each fixed choice so far, take $t>0$ sufficiently small.
The normal reduction and stability proof on pages ten and twelve
give exactly $2m+2$ regular critical points of $U$ in $K$. All are
in the open cores or outside the support of $rho$, a positive
distance from the closed transition shells.

#pagebreak()
= Transfer of the bent model

The harmonic polynomial used in the $j$-th core correction is
$
    D_j=eta z L_j + t H_j .
$
Its degree is at most three. In the transfer on pages thirteen and
fourteen use
$
  q_i^* &= 1+c_(i)(U_0+t l,R)+sum_j chi_j c_(i)(D_j,R), \
  Z &= R^(-7) eta z rho E_b (1-sum_j chi_j), \
  V &= sum_i frac(q_i^*,d_i)+Z .
$
Then $R^(7)(V-66/R) -> U$ in $C^(3)(K)$ for the now fixed parameters.
To recover both equations (1) solve for the same four corrections
as before, with right hand sides
$
  sum_i frac(R tau_i,d_i) &= R Z , \
  sum_i R^2 tau_i frac(X-p_i,d_i^3)
    &= R^2 (-nabla Z-sum_i frac(nabla q_i^*,d_i)).
$
Here $sum_i frac(nabla q_i^*,d_i)$ equals
$R^(-7) sum_j J_(R)(D_j) nabla chi_j$. Hence the corrections are
again $O(R^(-5))$ in $C^k$ and vanish in every open core and outside
the support of $rho$. This proves the required transfer, including
local constancy near every root in $K$ and positivity. As before add
arbitrarily small generic constants. The varying model is confined
to the interior of $K$, so all arguments outside $K$ are unchanged.

The subharmonicity proof on page sixteen uses only $C^3$ proximity
of the normalized model to $U_0$ inside $K$, with ordinary harmonicity
off $K$. Thus both inequalities persist. The same applies to the
fluxes and (2). For unit-sphere scaling, the newly added polynomial
$eta z L_j$ has degree at most two, so its contribution to the
varying strengths before scaling is $O(R^(-4))$ in $C^3$, with
constants allowed to depend on the fixed patch and balls. Thus
the same conclusion of $C^3$ closeness to one holds.

#pagebreak()
= Scope of the obstruction

On the support of $rho$ every bounded-order derivative of $E_b$
can be written using $x,y,x^b,y^b$ and $b$ by a fixed rational
formula since $x,y>0$ there. Off that support the sparse powers
are unnecessary in the field formula. The four-column inverse
is used only where it is nonsingular. Thus on any path piece
meeting at most one ball, the data through order $k$ have fixed
semialgebraic descriptions in the indicated inputs, with numerical
parameters. This verifies the remaining hypothesis of page 24
and proves the stronger theorem.

In both variants there are unboundedly many regular roots with
individually exact Coulomb germs. The examples obey the two
subharmonic inequalities, the flux budgets and the signed area
identity simultaneously. In the stronger variant the scalar
test bounds even have the degree and genus dependence expected
from taking logarithmic derivatives on an algebraic curve. For
example a plane curve of degree $D$ with smooth projective completion
has genus $O(D^2)$, so these tests cost $O(D^2)$ on its real part
in affine coordinates.

== What a counting argument can still use

A fixed number of local algebraic tests of bounded jet order is
allowed, with arbitrary coefficients. Tests quantifying over the
*whole field* at other points, or comparing the different local
strength vectors by continuation across space, are outside the
statement. The constants can depend on the test. We do not match the numerical
constants of any particular Coulomb path bound or assert uniformity
as the jet order tends to infinity. The full gradient
field with fixed charges remains harmonic component by component
off the sites. This condition couples different balls even when
the field there is very small.

One possible next step for genuine Coulomb fields is to control
the length or oscillation of a common zero branch of two field
components using the exact equations between the neighborhoods
of successive zeros. The Wronskian argument here controls tests
on a given algebraic parameter surface. It supplies no estimate
for the complexity of a branch selected by the field itself.
No polynomial upper bound for the original fixed-strength problem
follows from this construction.
