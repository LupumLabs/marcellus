#set document(title: "Curvature and the lifetime of Coulomb handles")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.7pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.98em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let tr = math.op("tr")
#let divergence = math.op("div")
#let lean(file, names) = link("../proofs/Max/Hypotheses/PolyMax/Energy/" + file + ".lean", raw(names))

= Curvature and the lifetime of Coulomb handles

Take $N>=1$ distinct sites in $RR^3$ with positive strengths $q_i$.
Away from the sites put
$
 V=sum_i q_i / norm(x-p_i), quad F=-nabla V, quad S=norm(F).
$
For a regular value $t>0$ write $Sigma_t={V=t}$. It is a compact
smooth surface, possibly disconnected. Let $g(t)$ be the sum of the
genera of its components. Ignore critical values in level integrals.

*Theorem.* With no restriction on charge ratios or separations,
$
  integral_0^infinity g(t) frac(dif t,t) <= (N-1)/2 . quad (1)
$
There is no regularity hypothesis on the equilibria. In particular
a torus persisting from level $b$ down to $a$ costs at least
$log(b/a)$ of this total. Simultaneous handles are counted separately.

For positive charges Morse theory relates the left side to the
equilibrium count. Suppose all equilibria are nondegenerate with
distinct potential values. If $M$ is their number, the descending
superlevel sets have exactly
$
  B=(M-N+1)/2
$
one-dimensional persistence intervals. The sum of their lengths
in $log t$ is the integral in (1). Thus at most $(N-1)/(2 ell)$
intervals have length at least $ell>0$. This controls a portion of
the count. Even for three comparable charges the length of one
interval can tend to zero.

== Where the bound comes from

The logarithmic level map $L=-nabla log S$ satisfies
$divergence L=2K$, where $K$ is the Gaussian curvature of the
equipotential through the point. The function $S/V$ has nonnegative
Laplacian and the same leading term $1/r$ at every pole and at
infinity. Its total Laplacian off the poles is therefore
$4pi(N-1)$. Each handle costs at least $8pi$ per unit of logarithmic
level in the coarea formula for this measure.

#pagebreak()
= A pointwise identity and its Lean proof

Work off the sites and zeros of $F$. The following calculation also
applies to signed charges. Use $n=F/S$, the unit normal toward
decreasing potential, and $P=I-n n^top$. Put $A=frac(D F,S)$. This
symmetric matrix has trace zero since $V$ is harmonic. Relative to
the tangent plane and the normal, write
$
 A=mat(B,w; w^top,-tr B), quad L=-A n, quad D n=P A .
$
Here $B$ is the derivative of the normal on tangent vectors.
Our sign convention gives positive eigenvalues on an outward
oriented sphere. Write $H=frac(tr B,2)$, $K=det B$,
$B^circle=B-H I_2$ and $L_T=P L$. Thus $L dot n = 2H$.

Every component of $F$ is harmonic. Differentiating $log S$ gives
$
 divergence L=2 norm(L)^2 - tr(A^2)
   =(tr B)^2 - tr(B^2) = 2K .
$
For any real $alpha$,
$
 Delta S^alpha = alpha S^alpha (alpha norm(L)^2-2K).
$
In particular, with Frobenius norm on matrices,
$
 E := norm(L)^2-4K
 =2 norm(B^circle)^2+norm(L_T)^2, quad
 Delta sqrt(S)=sqrt(S) E/4 . quad (2)
$
Equality $Delta sqrt(S)=0$ holds exactly when the level is
umbilic at the point and $L_T=0$.

== Formal scope

In #raw("PolyMax/Energy"), #lean("Curvature/Normal", "potential_gradient")
uses the potential in #raw("Electrostatics.Kelvin").
#lean("Curvature/Normal", "shape_apply") identifies the tangent derivative.
#lean("Curvature/Normal", "gaussian_eq_det") checks the determinant in any
adapted orthonormal frame. The ambient shape kills $n$.
#lean("Curvature/Divergence", "divergence_level"),
#lean("Curvature/Laplacian", "laplacian_norm_rpow"),
#lean("Curvature", "laplacian_sqrt_norm") and
#lean("Curvature", "laplacian_sqrt_norm_eq_zero") prove the formulas above
with the Euclidean Laplacian. The flux totals below are also checked in
#lean("RootFlux", "integral_root_defect") and #lean("Flux", "integral_fluxDensity").
Coarea, topology and persistence are paper arguments.

#pagebreak()
= Exact flux without a charge ratio

For now all charges are positive. Put $u=sqrt(S)$ and $W=S/V$.
Where $S>0$, harmonicity of $V$ gives the exact square completion
$
 Delta W &= frac(2u,V) Delta u +
     frac(2,V) norm(nabla u - u/V nabla V)^2 \
 &= frac(S,V) D, \
 D &= E/2 + 1/2 norm(L - (2S)/V n)^2 \
 &= norm(L_T)^2 + 2 (H-S/V)^2 + 2(H^2-K). quad (3)
$
The last line uses $nabla V=-S n$. Each summand is nonnegative.

== The critical set carries no missing mass

Both $u$ and $W$ are continuous and subharmonic on the punctured
space. Off their zeros this follows from (2) and (3). At zeros the
local submean inequality holds because the functions are nonnegative.
Their distributional Laplacians are positive Radon measures.

On compact subsets away from the sites, $W$ is locally Lipschitz and
$u$ locally Hölder of exponent $1/2$. For either function $f$, with
exponent $beta$, its Laplacian measure satisfies
$
  (Delta f)(B_(r)(x)) <= C r^(1+beta)
$
uniformly there for small $r$. Test against a smooth nonnegative
cutoff equal to one on $B_(r)(x)$ and supported in $B_(2r)(x)$.
Subtract $f(x)$ before integrating against the cutoff Laplacian,
whose absolute integral is $O(r)$.

The zero set of $F$ lies in a countable union of smooth curves.
Indeed every zero has finite analytic order $k>=1$ by pole
dominance and analytic continuation. At each point of order $k$,
some partial derivative of $F$ of order $k-1$ has nonzero differential.
It vanishes on that order stratum. Its differential is symmetric and
trace free, hence has rank at least two. The implicit function theorem
for two components gives a local covering curve. Use second
countability on each stratum. The ball estimate gives zero measure
to each such curve, by covering compact arcs with $O(1/r)$ balls.
Thus both measures are given by their classical densities off the
critical set.

#pagebreak()
= The two flux constants

Write $Q=sum_i q_i$. As the distance $r$ to site $i$ tends to zero,
$
 u=sqrt(q_i)/r+O(1), quad W=1/r+O(1).
$
At infinity with $r=norm(x)$ the corresponding expansions are
$
 u=sqrt(Q)/r+O(r^(-2)), quad W=1/r+O(r^(-2)).
$
Indeed $r V$ and $r^2 F$ approach the relevant strength and that
strength times the radial unit vector, uniformly in direction. The
normal to a punctured domain points toward each deleted site on
the inner spheres and toward infinity on the outer sphere. A term
$c/r$ contributes $+4pi c$ at the former and $-4pi c$ at the latter.

To justify these fluxes distributionally, choose a smooth radial
cutoff $psi$ equal to one near zero and zero outside a ball. Test
with $psi(x/R)-sum_i psi((x-p_i)/epsilon)$, taking $0<=psi<=1$,
$R$ large and $epsilon$ small. The dilated transitions are disjoint.
Writing $eta$ for the profile, radial integration gives
$
 integral_(RR^3) norm(x)^(-1) Delta psi(x) dif x
  =4pi integral_0^infinity (r eta''(r)+2 eta'(r)) dif r=-4pi .
$
The primitive is $r eta'(r)+eta(r)$. Rescaling each transition makes
every remainder tend to zero. Fatou's lemma first gives finiteness,
then dominated convergence identifies the total. Thus
$
 integral Delta u dif x &= 4pi (sum_i sqrt(q_i)-sqrt(Q)), \
 integral Delta W dif x &= 4pi (N-1).
$
All spatial integrals here exclude the sites. Applying coarea with
$norm(nabla V)=S$, using (2) and (3), gives
$
 integral_0^infinity integral_(Sigma_t) E/sqrt(S) dif A dif t
   &= 16pi (sum_i sqrt(q_i)-sqrt(Q)), \
 integral_0^infinity integral_(Sigma_t) D dif A frac(dif t,t)
   &= 4pi(N-1). quad (4)
$
The factor $16pi$ comes from (2). The density $D$ contains $E/2$.

#pagebreak()
= Topology on each regular level

For each connected component $C$ let $g_C$ be its genus. Give $C$
the normal $n$ chosen on page two. Then
$
  integral_C H^2 dif A >= integral_C max(K,0) dif A >= 4pi .
$
Indeed $H^2>=K$. Every direction occurs as a normal at a supporting
plane with semidefinite second fundamental form. For the outward
orientation maximize height, and for the inward orientation minimize
it. The absolute Jacobian of the Gauss map is $abs(K)$. The area
formula on $ {K>=0}$ therefore gives the second inequality. No
convexity of $C$ is needed. Gauss–Bonnet gives
$integral_C K dif A=4pi(1-g_C)$.

Define the flux toward increasing potential by
$
 j_(C)(t) &= 1/(4pi) integral_C partial_(-n) W dif A \
 &= 1/(4pi) integral_C (2H S/t-S^2/t^2) dif A, quad j(t)=sum_C j_(C)(t).
$
In the following display let $X=integral_C H^2 dif A-4pi>=0$ and
$Y=integral_C (H-S/t)^2 dif A>=0$. Then
$
 4pi (j_(C)(t)-1) &= X-Y, \
 integral_C D dif A &= 8pi g_C + 2(X+Y)+integral_C norm(L_T)^2 dif A \
 &>=8pi (g_C+abs(j_(C)(t)-1)).
$
Summing and applying (4) proves a refinement of (1),
$
 integral_0^infinity (g(t)+sum_C abs(j_(C)(t)-1)) frac(dif t,t) <= (N-1)/2 .
$
The first line of (4) gives an independent check. On a positive
level, write $d_i=norm(x-p_i)$ and $q_"min"=min_i q_i$. Then
$
 S<=sum_i frac(q_i,d_i^2)<=frac(1,q_"min")sum_i (q_i/d_i)^2<=frac(t^2,q_"min").
$
Since $E>=4(H^2-K)$ we have $integral_C E dif A>=16pi g_C$.
This gives the weaker bound
$frac(sum_i sqrt(q_i)-sqrt(Q),sqrt(q_"min"))$ on the left side of (1).

#pagebreak()
= Local flux and persistence

For regular $0<a<b$, integration over the compact slab $a<=V<=b$
gives
$
 j(b)-j(a)=1/(4pi) integral_a^b integral_(Sigma_t) D dif A frac(dif t,t) .
$
The boundary is smooth and $W$ is smooth near it. Thus the
distributional formula applies by smooth cutoff approximation there,
even with singular levels inside. It follows that $j$ extends to an
absolutely continuous function on compact positive intervals.
It increases from $1$ to $N$ by the end fluxes. The refined bound
on this slab has right side $(j(b)-j(a))/2$. Restricting to any
connected component of the slab gives the same estimate with the
corresponding boundary fluxes. In particular, following a single
component between critical levels gives
$
  frac(dif j_C,dif log t) >= 2 g_C+2 abs(j_C-1) .
$
This last formula also follows by smooth variation and coarea.

== Counting intervals

Fill the poles in $Omega_t={V>=t}$. At high levels the set is $N$
disjoint balls and at low levels it is a single ball, by the radial
asymptotics and their first derivatives. Each component contains a
pole by the maximum principle. The complement of $Omega_t$ has no
bounded component by the minimum principle for $V$ on $ {V<t}$.
Thus $H_(2)(Omega_t)=0$ by Alexander duality. Each connected component
of $Omega_t$ has connected boundary, since a second boundary
component would enclose a cavity. By doubling the three-manifold,
its Euler characteristic is half that of the boundary. Consequently
its total first Betti number over a field is $g(t)$.

If all critical points are Morse with distinct values, the only
handles for the descending filtration have index one or two by
harmonicity. Exactly $N-1$ merge components. Each remaining index-one
handle creates a loop. Each index-two handle kills a loop since it
cannot create second homology. This proves the count on page one.
Integrating the number of live intervals gives their total logarithmic
length. There are finitely many critical points here by compactness
away from the ends and nondegeneracy.

#pagebreak()
= A short interval with three sites

Use the family from #raw("maxwell-ray-index.typ"),
$
 (1,0,0), quad (-1/3,plus.minus sqrt(8)/3,0), quad
 q=(2/3-epsilon,1,1), quad epsilon arrow.r 0^+ .
$
In the source plane put $v(x,y)=V(x,y,0)$. The filled spatial
superlevel retracts vertically to the filled planar superlevel,
since $V$ decreases strictly with $abs(z)$. On the axis for $x<1$,
$
 -partial_x v(x,0)=frac(R(x)-(2/3-epsilon),(1-x)^2), quad
 R(x)=frac(2(x+1/3)(1-x)^2,(x^2+2x/3+1)^(3/2)).
$
The sign of $R'$ on $(-1/3,1)$ is that of $-x(3x+5)$.
Here $R(0)=2/3$ and $R(x)=2/3-40x^2/9+O(x^3)$.
There are exactly two stationary points on $x<1$, at
$x_(plus.minus)=plus.minus sqrt(9epsilon/40)+O(epsilon)$. They are planar
critical points by symmetry. The transverse second derivative
$partial_(y y) v$ tends to $8/3$ at these points by differentiation.
Thus $x_(-)$ gives a saddle of value $b$ and $x_(+)$ a minimum of value $a$.

For $a<t<b$ there is a bounded component of $ {v<t}$ containing the
minimum. To see this, take a small fixed rectangle about zero on
which $partial_(y y)v>0$. Choose its right edge at a small positive
$x$ and the horizontal edges far enough from the axis that they and
the right edge lie above $b$ for all small $epsilon$. This is possible
by strict transverse convexity and the limiting cubic on the axis.
Replace its left edge by $x_(-)$, on which $v>=b$. The pocket is
unique inside by the axial monotonicity and transverse convexity.
Above $b$ the minimum connects to infinity along the negative axial
ray, since $R<=0$ for $x<=-1/3$. At and below $a$ the pocket is gone.
The retractions commute with inclusions. By naturality of planar
Alexander duality, the indicator of this pocket in reduced
zeroth cohomology gives a loop interval with endpoints $a,b$.
Indeed it restricts to the same indicator within that range and to
zero below. No class from above can distinguish the pocket from
infinity.

Integrating the axial formula gives $b-a=(2/sqrt(10)) epsilon^(3/2)
+O(epsilon^2)$, while $a,b arrow.r 8/3$. Thus the interval has
vanishing logarithmic length even with comparable strengths and
fixed separated sites.

#pagebreak()
= Scope of the flux method

The short intervals persist if all equilibria must be Morse with
distinct values. Perturb the three positive strengths by
$o(epsilon^2)$. The pocket argument works on $a+epsilon^2<t<b-epsilon^2$,
since the potential change is uniformly small on the rectangle and
escape ray. Below $a-epsilon^2$ the rectangle is empty of sublevel
points, and above $b+epsilon^2$ the point $(x_(+),0)$ connects to infinity.
Thus there is an interval with endpoints within $epsilon^2$ of
$a,b$, respectively.

Such generic perturbations exist. Every equilibrium is planar.
The planar gradient has surjective strength derivative off the sites
because the sites are noncollinear. Sard's theorem on the incidence
manifold gives regularity for almost every strength vector.
The vertical potential second derivative is strictly negative there
and the mixed derivatives vanish. The finitely many regular roots
continue locally, with no others by uniform end behavior.
Distinct critical branches have distinct vectors of derivatives of
their values in the strengths, since distances to the three sites
determine a planar point. Thus equal values can be avoided.

An upper bound on $M$ still requires control of short intervals.
A local estimate after rescaling at each birth or death could
help if it assigned a uniform cost to that event. This remains open.

== Signed fields

There is a weighted extension. Take nonzero signed strengths $q_i$,
and choose any positive $b_i$. Use $h=sum_i b_i/norm(x-p_i)$ in
place of the denominator $V$ in (3). Put
$
 D_h=E/2+1/2 norm(L+2 nabla log h)^2 .
$
Then $Delta(S/h)=(S/h)D_h$ away from the sites and equilibria.
The same regularity and cutoff arguments apply. At site $i$ the
coefficient of $1/r$ is $abs(q_i)/b_i$. At infinity it is
$frac(abs(sum_i q_i),sum_i b_i)$, also valid for a neutral field since
then $S=O(r^(-3))$. Coarea for the signed potential and the
$E$ estimate on each compact component give
$
 integral_(RR backslash {0}) sum_(C subset Sigma_t)
     frac(g_C,max_C h) dif t
 <= 1/2 (sum_i frac(abs(q_i),b_i)-frac(abs(sum_i q_i),sum_i b_i)).
$
The sum is over connected components of regular levels. All nonzero
levels are compact. This estimate need not control the lifetime in
$log abs(t)$, since near cancellation $h$ can greatly exceed $abs(t)$.

== Related methods

#link("https://arxiv.org/pdf/1908.09754#page=4")[D. Stern, §2]
uses the Bochner and Gauss identities, coarea and Gauss–Bonnet to
relate harmonic level geometry to Euler characteristics in dimension
three. #link("https://arxiv.org/abs/1209.4669")[T. H. Colding and
W. P. Minicozzi II] develop harmonic monotonicity formulas measuring
how Green function levels approach umbilicity. The calculations here
use the explicit end coefficients of the Euclidean multipole potential.
