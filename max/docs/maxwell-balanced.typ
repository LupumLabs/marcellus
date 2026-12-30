#set document(title: "Off the affine span. A sharp bound for five signed charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.74em, spacing: 1em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let aff = math.op("aff")
#let spanop = math.op("span")
#let base = "../proofs/Max/Hypotheses/PolyMax/Balance/"
#let proof(file, name) = link(base + file + ".lean", raw(name))
#let sard = "https://julianchaidez.net/materials/reu/lee_smooth_manifolds.pdf#page=147"

= Off the affine span

*Five signed charges in three dimensions have at most eight isolated
Coulomb equilibria outside their affine span.* If there is even one
such point, the same bound holds for the full exceptional locus.
The bound is attained by five distinct sites in strictly convex
position in a plane. All eight equilibria outside the plane are regular.

For a nonempty array of $N$ sites $p_i in RR^d$ and nonzero real
strengths $q_i$, fix $gamma>0$ and write, away from the sites,
$
  w_(i)(x)=q_i norm(x-p_i)^(-gamma), quad
  F(x)=sum_i w_(i)(x)(x-p_i), quad S(x)=sum_i w_(i)(x).
$
Write $H=aff{p_i}$. An equilibrium is a zero of $F$. It is
*exceptional* if $S=0$ as well. Every equilibrium outside $H$ is
exceptional, since otherwise the equation gives an affine combination
of the sites. Denote the exceptional locus by $E$.

*Upper bound.* Suppose $A subset.eq E$ contains a point $x in.not H$
isolated among the equilibria outside $H$. For any number of sites,
$
 dim spanop{w(y):y in A} <= 2 quad ==> quad
 abs(A) <= 2(d+1). quad (1)
$
The rank hypothesis is automatic for $N<=d+2$ sites. The other
points in $A$ may be singular or belong to $H$.

*Sharpness.* For every $d>=3$ and $gamma>0$ there are $d+2$ sites in
a hyperplane attaining (1), with every equilibrium regular. The sites
and strengths can be rational. This includes the Newtonian exponent
$gamma=d$ and the inverse-cube weight $gamma=3$.

*Status.* Lean checks (1) for $gamma=3$ in every finite dimension and
an exact sharp example in dimension three. The general exponent,
the construction in every $d>=3$ and the perturbation for regularity
throughout the space are proved on paper below. No bound on ordinary
equilibria in $H$ follows from (1).

Pages 11 to 15 count singular points twice and give the exact
maximum by sign count for $N=d+2$ and $gamma=3$. The last page
constructs reflected pairs with prescribed analytic multiplicities.

#pagebreak()
= Lifted squared distances

Fix an isolated equilibrium $x in.not H$ as in (1). The complement
of $H$ is open, so $x$ is isolated among all equilibria. Write
$D_i=norm(x-p_i)^2$ and $D(y)_i=norm(y-p_i)^2$. Take $u$ with
$(x-p_i) dot u=1$ for every $i$, using the displacement from the
orthogonal projection of $x$ to $x$, divided by its squared length.
Define
$
 L(v,c)_i=(x-p_i) dot v+c D_i, quad
 Phi(v)=2v+norm(v)^2 u.
$
Then $D(x+v)=L(Phi(v),1)$. The derivative of $Phi$ at zero is
twice the identity. Consequently for $(v,c)$ near $(0,1)$ there is
a nearby point $y=x+Phi^(-1)(v/c)$ with $L(v,c)=c D(y)$.

At a positive profile $r$ put $W_(i)(r)=q_i r_i^(-gamma/2)$.
The linear relations
$
 sum_i W_(i)(r)=0, quad sum_i W_(i)(r) p_i=0 quad (2)
$
are unaffected by a common positive scaling of $r$. For
$r=D(y)$ they say exactly that $y in E$. Thus (2) for
$r=L(v,c)$ near the base parameters forces $v=0$ by isolation.
In particular $L$ is injective. A kernel vector could be added in
small multiples to $(0,1)$, so its spatial part vanishes, and
$D_i>0$ forces its last coordinate to vanish too.

Two consequences will be used. First, the vectors $x-p_i$ span
$RR^d$ by testing $L(v,0)=0$. Every $w(y)$ for $y in E$ lies in
the kernel of the matrix with these columns, by (2). This proves
the automatic rank assertion.

Second, each positive ray of profiles is realized by at most two
points. Indeed, if $D(y)=c D(z)$ then injectivity applied to
$L(Phi(y-x),1)=L(c Phi(z-x),c)$ gives $c=1$ and
$Phi(y-x)=Phi(z-x)$. Thus $y-z$ is parallel to $u$. Intersect this
line with a sphere centered at any one site.

#pagebreak()
= A weighted Rolle argument

Put $R_(t)(s)=(1+t s)^(-beta)$ with $beta=2/gamma>0$ on
$1+t s>0$. A nontrivial linear combination of $m$ such functions
with distinct parameters has at most $m-1$ distinct zeros on the
common positive interval. At equality all the zeros are simple.

Indeed, a single active term never vanishes. Otherwise choose an
active parameter $b$ and differentiate after multiplying the sum
by $(1+b s)^beta$. The derivative of the term for $t$ with unit
coefficient is
$
 beta (1+b s)^(beta-1) (b-t)(1+t s)^(-beta-1).
$
After removing the common positive factor, the resulting combination
is nontrivial and has one fewer term. Use induction and Rolle's theorem.
At equality a multiple zero contributes a further derivative zero,
besides the ones between consecutive zeros, which is impossible.

*Interpolation.* Let $s_i$ be arbitrary, allowing repetitions.
If $m$ rows $(D_i R_(t)(s_i))_i$ with distinct $t$ in the common
positive interval lie in a space $U$ of dimension less than $m$, then
$
                (D_i f(s_i))_i in U quad "for every function" f. quad (3)
$
Indeed, every square submatrix on distinct arguments and parameters
is invertible by the zero bound and $D_i>0$. There are fewer than
$m$ distinct arguments, so interpolate the data on those arguments
using equally many rows. The other entries follow by repetition.

== Applying the rank assumption

Fix an index $j$. Rescale each $w(y)$ for $y in A$ to equal $w(x)$
in coordinate $j$. Each scaling is positive. If they all coincide,
the profiles lie on one ray. Otherwise they lie on an affine line by
the rank bound, and each rescaled vector has the form
$
           (w_(i)(x)(1+t s_i))_i, quad s_j=0, quad s!=0. quad (4)
$
The entire line satisfies (2) in weight coordinates, since two
distinct vectors on it do.

#pagebreak()
= Completing the count

For every parameter attained in (4) one has $1+t s_i>0$ for all $i$.
Inverting the weight formula gives
$
 r(t)=(D_i R_(t)(s_i))_i in U="range" L,
$
since $D(y)$ is a positive multiple of this row. If more than $d+1$
parameters occur, (3) puts $r(t)$ in $U$ throughout a neighborhood
of zero. Pull back by the continuous inverse of $L$ on its image
and write $r(t)=L(v(t),c(t))$. The parameters approach $(0,1)$.
By (4), $W(r(t))$ satisfies (2). Hence $v(t)=0$. Coordinate $j$
forces $c(t)=1$, so $r(t)=D$ near zero. This contradicts $s!=0$.

There are at most $d+1$ parameters, with at most two points per
parameter. This proves (1), including the case of repeated slopes.
For $N<=d+2$ the set of isolated equilibria outside $H$ is therefore
always bounded by $2(d+1)$. If this set is nonempty, use one of its
points with $A=E$.

== Formal scope

For $gamma=3$ the argument is checked in
#proof("Five/Rank", "Five.encard_of_weight_rank") and
#proof("Five", "Five.encard_of_size"). The three-dimensional count is
#proof("Five", "Balance.isolated_off_span_five"). The proofs allow
coincident sites, require nonzero charges and impose no regularity.
They also cover the empty array. Its field vanishes everywhere, so
isolation then forces the ambient space to be a singleton.

#proof("PowerKernel/Rolle", "PowerKernel.count") and
#proof("PowerKernel", "PowerKernel.mem_of_many") check the distinct-zero
bound and (3) for all $beta>0$. The simplicity observation is used only
in the paper construction. The geometric steps are
#proof("Five/Isolation", "Five.lift_isolated"),
#proof("Five/Geometry", "Five.fiber_pair") and
#proof("Five/Interpolation", "Five.slope_zero").

The isolation assumption matters. For instance the exceptional
locus of concyclic signed sites may contain entire circles as in
#link("maxwell-circles.typ")[the circle construction].

#pagebreak()
= An exact five-site example

Here $d=gamma=3$. The third coordinate of each site is zero.
The columns of the following array are the sites with their charges.
$
  mat(64 p_(i,1); 64 p_(i,2); 64 q_i)_(i=1)^5 =
  mat(-32,-37,-59,-20,10; -45,-36,58,64,15; 57,-65,44,-30,6).
$
They form a strictly convex pentagon in the given order. For example,
the ten signed double areas of increasing triples in these integer
coordinates, in lexicographic order, are
$
 -272, -653, -678, -4179, -5946, -3858, -3798, -5540, -3833, -2091.
$
The following table rounds the four upper centers for display.
Reflection in the site plane gives the other four.

#align(center)[
#table(
  columns: 3, inset: (x: 16pt,y: 4pt), align: right, stroke: none,
  fill: (x,y) => if y == 0 { rgb("#deefeb") } else if calc.even(y) { rgb("#f0f5f5") },
  [*$x_1$*], [*$x_2$*], [*$x_3$*],
  [$-0.342711096$],[$-0.545733834$],[$1.391243808$],
  [$0.049998065$],[$0.005566251$],[$0.995324849$],
  [$-0.028641343$],[$0.161583647$],[$0.798618296$],
  [$-0.095840839$],[$0.215581481$],[$0.681294455$],
)
]

The eight-dimensional boxes append all five inverse distances.
#proof("Eight/Data", "Eight.boxes") gives the exact centers on a
$2^(-55)$ grid, with common radius $2^(-53)$ in the maximum norm.
The approximate inverse matrices use a $2^(-16)$ grid.
#proof("Eight/Verification", "Eight.checked") verifies all eight
#link("maxwell-certificates.typ")[rational contraction tests] by kernel
reduction, including both signs of the height. The bounds for the
fast test are $P_0=2$, $Q=2$ and $M=512$.

The boxes give distinct regular roots outside the plane. By (1) they
exhaust $E$. See #proof("Eight", "Eight.exhaustive"),
#proof("Eight", "Eight.eight") and #proof("Eight", "Eight.sharp").
This certificate makes no regularity claim for equilibria within
the plane at these fixed strengths.

*Finding the array.* The numerical search used the construction below
with a cubic seed
$
 (s^3/10-3s/4, s^2/10-4/5,sqrt(7/80)s).
$
Its squared norm minus one is
$(s^2-1)(s^2-4)(s^2-9)/100$. We matched its Taylor coefficients through
degree three with four power functions, then searched nearby dyadic
sites and strengths. Only the rational data enter the certificate.

#pagebreak()
= Constructing sharp examples

Fix $d>=3$, $gamma>0$, $N=d+2$, $beta=2/gamma$, and let
$t_j=j epsilon$ for $j=0,...,d$ and small $epsilon>0$. We first
produce a curve $P_(epsilon):[-1,1] arrow.r RR^d$ for which
$
  1, P_(epsilon,1),...,P_(epsilon,d) quad "span the functions" quad
  R_(t_j)(s)=(1+t_j s)^(-beta). quad (5)
$
We need $d+2$ distinct unit values $n_i=P_(epsilon)(s_i)$ and one extra
unit vector $K$ related to them. The purpose of (5) is that each
desired profile will be an affine function of the $n_i$.

== A polynomial limit

Take $delta=1/(d+3)$ and the vector polynomial
$
 P(s)=(T_(d)(s),delta(s+2),delta s^2,...,delta s^(d-1)),
 quad T_(d)(cos theta)=cos(d theta).
$
The cosine addition recurrence makes $T_d$ a polynomial of degree
$d$. Thus $1$ and the components of $P$ form a basis up to degree
$d$. The function $norm(P(s))^2-1$ is strictly positive at the $d+1$
successive extrema of $T_d$, including the endpoints. At each of
the $d$ zeros of $T_d$ we have $norm(P)^2<=(d+7)delta^2<1$. These sign changes
give $2d$ distinct roots in $(-1,1)$, all simple by the degree.

In $P$ replace every monomial $s^k$ by
$
  frac(sum_(j=0)^k (-1)^(k-j) binom(k,j) R_(t_j)(s),
   epsilon^k (-1)^k product_(l=0)^(k-1) (beta+l)).
$
For $k=0$ this means one. Taylor expansion at $t=0$ is uniform for
$abs(s)<=1$ and small $t$. The order $k$ difference kills lower
powers and takes $j^k$ to $k!$, so each replacement is $s^k+O(epsilon)$.
The change of basis is triangular with nonzero diagonal. It follows
that (5) holds and $P_(epsilon) arrow.r P$ uniformly. Each component of
$P_(epsilon)$ is continuous in $s$ throughout $[-1,1]$ when $d epsilon < 1$.

#pagebreak()
= The extra unit vector

Take $d+3$ ordered roots of $norm(P(s))^2-1$, possible because
$d+3<=2d$. Denote the first $d+2$ by $a_1<dots<a_N$ and the last
by $alpha_0$. By uniform convergence and the sign changes choose
$s_i arrow.r a_i$ with $norm(n_i)=1$ for $n_i=P_(epsilon)(s_i)$. Every $d+1$
of the $n_i$ are affinely independent for small $epsilon$ by the
limiting Vandermonde matrices.

Let $mu$ span the relations $sum_i mu_i=0$, $sum_i mu_i n_i=0$,
using signed maximal minors of the matrix with columns $(1,n_i)$.
Its limit is a nonzero multiple of
$
       mu_i^0=frac(1,product_(k!=i)(a_i-a_k)).
$
Indeed this vector kills all polynomials through degree $d$ by
taking the highest coefficient in interpolation at $d+2$ nodes.
In particular the entries are nonzero with alternating signs.

For $alpha$ in a small closed interval about $alpha_0$ to the right
of all the nodes, put
$
 b_(i)(alpha)=frac(mu_i/(s_i-alpha),sum_k mu_k/(s_k-alpha)),
 quad K(alpha)=sum_i b_(i)(alpha)n_i. quad (6)
$
In the limit these coefficients are the Lagrange weights for
evaluation at $alpha$. This follows by multiplying numerator and
denominator by $product_k (alpha-a_k)$ in the limiting formula
with $mu^0$. The denominator after multiplication is $-1$ by
interpolation of the constant one. Thus the denominators in (6)
stay away from zero and $K(alpha) arrow.r P(alpha)$ uniformly.

The simple root at $alpha_0$ now gives $alpha arrow.r alpha_0$ with
$norm(K(alpha))=1$. Write $K=K(alpha)$ and $b_i=b_(i)(alpha)$.
Then $K$ is distinct from each $n_i$, since $P$ separates their
limiting arguments. Moreover
$
       sum_i b_i=1, quad sum_i b_i n_i=K, quad
       (b_(i)(s_i-alpha))_i in RR mu. quad (7)
$

#pagebreak()
= Returning to physical sites

In the hyperplane $H=K^perp$ use the projection $Pi$ onto $H$ to put
$
 p_i=frac(Pi n_i,1-K dot n_i), quad
 D_i=1+norm(p_i)^2=frac(2,1-K dot n_i), quad
 q_i=b_i D_i^(gamma/2-1).
$
The inverse formula is $n_i=(2p_i+(norm(p_i)^2-1)K)/D_i$.
The sites are distinct and span $H$. Indeed, if an affine functional
$a+B dot p$ with $B in H$ vanishes on the sites, multiplication by
$1-K dot n_i$ gives $a+(B-a K) dot n_i=0$ for all $i$. The affine
span of the $n_i$ gives $a=0$, $B=0$.

Equation (7) gives two independent affine relations on the sites,
$
 lambda_i=b_i/D_i, quad eta_i=frac(b_i s_i,D_i).
$
For $lambda$ use $sum_i b_(i)(1-K dot n_i)=0$ and $sum_i b_i Pi n_i=0$.
The same equations hold with $mu$ in place of $b$, which gives the
claim for $eta$ by (7). These span all relations by dimension.

By (5) write $R_(t_j)(s_i)=A_j+B_j dot n_i$. The coefficients
approach $(1,0)$ since the first $d+1$ nodes give a uniformly
invertible system and the left sides tend to one. For $C_j=A_j+B_j dot K$ put
$
  X_j=-frac(Pi B_j,C_j), quad
  h_j=frac(sqrt(A_j^2-norm(B_j)^2),C_j).
$
Both $C_j$ and $h_j$ are positive for small $epsilon$. Expanding
with the inverse formula for $n_i$ gives
$
 norm(X_j plus.minus h_j K-p_i)^2= frac(D_i R_(t_j)(s_i),C_j).
$
The weights are $C_j^(gamma/2)(lambda+t_j eta)$ and satisfy (2).
Different $j$ give nonproportional weights and each pair has opposite
nonzero heights. These are $2(d+1)$ distinct exceptional equilibria.

#pagebreak()
= Regularity of the constructed pairs

For a point $y$ off the site hyperplane, the displacements span
$RR^d$. Their kernel on weight vectors is the fixed two-dimensional
space $U=spanop{lambda,eta}$, by the affine relations. Thus
$F(y)=0$ is equivalent to $w(y) in U$. At any such root,
$
 D F(y) v= sum_i (D w_(i)(y)v)(y-p_i),
$
since the extra term $S(y)v$ vanishes. A singular derivative would
give a nonzero $v$ with $D w(y)v in U$.

Allow an extra variable $c>0$, and take the map $(y,c) mapsto c D(y)$
into $RR^N$. Its image lies in the hyperplane
$
     L_0={r:sum_i mu_i r_i/D_i=0},
$
since $D(y)_i/D_i$ is affine in $n_i$ by the inverse formula.
This map is locally invertible onto $L_0$ at $y$ off $H$. Indeed,
write $y=X+h K$, $X in H$. Then
$
 frac(c D(y)_i,D_i)=A+B dot n_i, quad
 A=frac(c,2)(1+norm(y)^2), quad
 B=frac(c,2)(1-norm(y)^2)K-c X.
$
The coefficients are unique. Recover $c=A+B dot K$, then $X,h$
as on the previous page using the chosen sign of $h$.

The map $r mapsto W(r)$ is a diffeomorphism on positive profiles
to the orthant of $q$. At $c=1$ its composition with the preceding
map has derivative of rank $d+1$. The scale derivative is proportional
to $w(y)$. Thus a singularity as above would put the full plane $U$
in the tangent space of $W(L_0 ∩ RR_(>0)^N)$ at $w(y)$.
Inverting $W$ on the line $C_j^(gamma/2)(lambda+t eta)$ gives
the curve with entries $frac(D_i R_(t)(s_i),C_j)$. At $t=t_j$ its
derivative would belong to $L_0$. Thus
$
  g'(t_j)=0, quad g(t)=sum_i mu_i (1+t s_i)^(-beta).
$
But $g(t_j)=0$ for all $d+1$ parameters. The weighted Rolle argument
with $N=d+2$ distinct slopes gives simplicity. This proves regularity,
so (1) shows that the pairs exhaust $E$.

#pagebreak()
= Convexity and perturbation

The signs alternate in the order of the $s_i$ because the $mu_i$
alternate and every $s_i-alpha$ has the same sign. All sites are
vertices of their convex hull. To see this, work first at the limit,
where $K_0=P(alpha_0)$. For $B perp K_0$ consider the polynomials
$
         a+(B-a K_0) dot P(s).
$
These form the entire space of polynomials of degree at most $d$
vanishing at $alpha_0$, by independence and dimension. For each $i$,
choose $(alpha_0-s)(s-a_i)^2$. Dividing its values on the first $N$
nodes by $1-K_0 dot P(a_k)$ gives the values of an affine functional
on the limiting sites, with unique minimum at site $i$. These strict
separations persist.

== Making all equilibria regular

Rotate the configuration so that $H$ is a coordinate hyperplane.
Under small changes of sites within $H$ and of strengths, the
regular pairs persist by the implicit function theorem. They exhaust
$E$ throughout this neighborhood by (1). In particular at every
equilibrium in $H$ we have $S!=0$. There the derivative is block
diagonal with normal entry $S$. Only the derivative within $H$
remains to be controlled.

Fix the sites and let the strengths vary. Away from the sites,
the map $(q,y) mapsto F_(q)(y)$ for $y in H$ takes values in $H$ and
has surjective strength derivative, since the displacements span
$H$. The zero set is smooth of dimension $N$. Its projection to
strengths is critical precisely when the spatial derivative in $H$
is singular, by testing the kernel on vectors $(0,v)$. By
#link(sard)[Lee, _Introduction to Smooth Manifolds_, Theorem 6.10],
almost every nearby vector of strengths makes every root regular.
Also require $sum_i q_i != 0$. At each $p_i$ let $B_i$ be the field
of the other sites. Require $B_i!=0$ for $gamma<1$, or
$norm(B_i)^2!=q_i^2$ for $gamma=1$. These exclude finitely many
proper algebraic sets in the strengths. Indeed $B_i$ is a nonzero
linear map of the other strengths and independent of $q_i$.

The local term has magnitude $abs(q_i) r^(1-gamma)$ at distance $r$.
It tends to zero, stays at $abs(q_i)$ or diverges, respectively
for $gamma<1$, $gamma=1$ or $gamma>1$. Thus continuity of the other
terms excludes roots near every site uniformly for nearby data.
At infinity $F(x)=norm(x)^(-gamma)((sum_i q_i)x+O(1))$ locally
uniformly. Any sequence of singular roots as the data converge
would therefore yield one at the limit. Rational approximation
within the coordinate hyperplane preserves regularity.

#pagebreak()
= Charging singular points

Assume one isolated equilibrium $x in.not H$, $N<=d+2$, and let
$m$ be the smaller sign count. For the same arbitrary $gamma>0$ we have
$
 abs(E)+abs({y in E : det D F(y)=0})
   <= 2 min(d+1,2m+1). quad (8)
$
A singular equilibrium outside $H$ further gives
$abs(E)<=2 min(d,2m)$. The stronger paper proof below counts full
local analytic multiplicities outside $H$. The formal results count
singular points twice.

Write $C(y)$ for the matrix with columns $y-p_i$. Since $C(x)$
has rank $d$, $H$ is a hyperplane and $N>=d+1$. Indeed, $w(x)$
is a nonzero relation. With the earlier $u$, for any $y$ we have
$
 C(y)=(I+(y-x)u^top)C(x).
$
The left factor is invertible precisely outside $H$.
For $y in.not H$, the derivative of $Phi$ at $y-x$ is twice the
transpose of that factor. Thus $(z,c) mapsto c D(z)$ is locally
invertible onto the distance space $U="range" L$ at $(y,1)$.
Composing with $W$ gives an immersion, since $W$ is a diffeomorphism
on positive profiles. Its derivative takes $(v,a)$ to
$
             D w(y)v - (gamma/2)a w(y).
$
At an off-span equilibrium, $D F(y)v=C(y)D w(y)v$. Hence null
velocities plus the scaling direction inject into the kernel of
$C(x)$. In particular
$
      dim ker D F(y) <= N-d-1.
$
This last bound works for any site count given the isolated base
point. When $N=d+1$ all off-span roots are regular and the weight
kernel is a line. Its one profile ray contains at most two points.
If one is in $H$, it must be the sole realization, since points with
the same distances have their perpendicular bisector containing $H$.
This proves (8) in this case.

#pagebreak()
= The scalar equation and multiplicity

Let $N=d+2$. Take $b=w(x)$ and a basis $b,(b_i s_i)_i$ of the
kernel of $C(x)$, with $s_j=0$ at a distinguished index.
All exceptional points occur on (4) after positive rescaling.
Let $mu!=0$ annihilate $U$, now a hyperplane. Thus
$mu in ker C(x)$ and $mu_i=b_(i)(A+B s_i)$ for real $A,B$.
The parameter of every exceptional point satisfies
$
 g(t)=sum_i mu_i D_i (1+t s_i)^(-beta)=0. quad (9)
$
The function does not vanish identically near zero. Otherwise the
lift argument on page 4 would produce a family through $x$.
In particular after merging equal slopes some coefficient remains.

At an off-span equilibrium $y$ with parameter $t_0$ normalize by a
variable $c>0$, choosing $W_(j)(c D(y))=b_j$. In a neighborhood
the normalization uniquely solves for $c$ analytically since its
derivative is nonzero. Write $rho=W(c D(z))$. The local algebra of
the field at $y$, meaning real analytic germs modulo the components
of $F$, is unchanged by adjoining this variable and equation.
The remaining equations become $C(x)rho=0$ by the invertible factor
on the previous page and nonzero rescaling.

The coordinates $rho$ identify this chart with the smooth analytic
hypersurface $mu dot W^(-1)(rho)=0$. Imposing $C(x)rho=0$ and
$rho_j=b_j$ cuts out the affine line (4) in the ambient weight space.
These are independent linear constraints. Substitution in the
hypersurface equation leaves exactly (9). Thus the local algebra
is the ring of one-variable analytic germs at $t_0$ modulo $g$,
of dimension $"ord"_(t_0) g$. Dimension one is equivalent to
regularity, by the linear parts of the generating equations.

Each parameter accounts for at most twice its order in (9), counting
each off-span root with that multiplicity and every in-span exceptional
point twice. Indeed, a profile meeting $H$ is a singleton as above.

#pagebreak()
= Variation of signs

For distinct slopes, a power sum with nonzero coefficients has at
most as many zeros, counted with multiplicities, as the sign changes
in its ordered coefficients. If there is no change, the sum has one
strict sign. Otherwise take a pivot $a$ strictly between consecutive
slopes of opposite signs. Since $1+t a>0$ on the common interval,
weighted differentiation replaces each coefficient $c_i$ by
$c_(i)(a-s_i)$, up to a common positive factor, and increases $beta$
by one. This removes one sign change. Every zero of order $r$
contributes at least $r-1$ derivative zeros with multiplicity, in
addition to one between consecutive distinct zeros. Induction proves
the assertion, also for any finite sample.

In (9), sort the terms by slope, omitting zero coefficients. Passing
from $q_i$ to $mu_i D_i$ costs at most one additional change, since
$b_i D_i$ has the sign of $q_i$ and the other multiplier is affine
in $s_i$. Combining repeated slopes cannot increase the changes.
For each nonzero group sum one can retain a term of its sign and
delete the rest. Thus the number of changes is at most $2m+1$, and
also at most $N-1=d+1$. This proves (8). A singular off-span point
uses at least one extra order, so at most $min(d,2m)$ distinct
parameters can occur in that case.

*Rigidity.* For $d>=2$, if the left side of (8) exceeds $2d$, then
$N=d+2$, all slopes are distinct and the ordered coefficients of
(9) alternate. The charges have at most one same-sign gap in slope
order, and $m>=ceil(d/2)$.

*Lean scope.* For $gamma=3$ see
#proof("Transverse", "exceptional_double"),
#proof("Transverse", "regular_of_many"),
#proof("Variation", "exceptional_sign_bound") and
#proof("Variation", "exceptional_sign_pattern").
#proof("Variation/Descartes", "PowerKernel.count_of_aligned") uses
arbitrary lists of linear factors correcting the signs.
#proof("Variation/Ordered", "PowerKernel.count_changes") gives the
ordered rule. Both tests count specified derivative zeros twice.

#pagebreak()
= Attaining the smallest sign class

In dimension $d>=3$ the construction on pages 6 to 10 gives
$d+2$ sites and $2(d+1)$ off-span roots, with sign counts differing
by at most one. For odd $d$ this already attains $m=ceil(d/2)$.
For even $d>=4$ we can also attain $m=d/2$.

Use the *second* of the $d+3$ ordered roots as $alpha_0$ and the
others for the sites. Use a small interval in the corresponding gap
in (6), disjoint from all site nodes. The interpolation and sign-change
argument for $norm(K(alpha))^2-1$ works there without alteration.
Relative to alternating signs, the denominator $s_i-alpha$ in (6)
flips just the first entry, up to a global sign. The two counts are
$d/2$ and $d/2+2$. Convexity follows by using the exposing polynomial
$(s-alpha_0)^2(s-a_i)^2$ on page 10, now of degree four.

== Every minority size of at least two

When $2<=m<d/2$, start in dimension $d_0=2m$ with the same exponent
$gamma$, minority $m$, and $2m+1$ pairs, hence $2(2m+1)$ roots.
Adjoin $k=d-d_0$ orthogonal coordinates. Replace one majority site
$p$ of strength $q$ by the $k+1$ vertices $p+epsilon v_l$ of a
regular simplex in the new directions, each of strength $q/(k+1)$.
The $v_l$ are unit vectors with mean zero and mean outer product
$I/k$, as seen by projecting coordinate vectors onto the zero-sum
subspace and normalizing. There are now $d+2$ sites.

On the old space the field stays in that space, so the regular
roots persist there for small $epsilon>0$. Their heights remain
nonzero over the enlarged site hyperplane. At each such point
all new sites are at one distance $r$. The mixed derivative blocks
vanish by symmetry, and $S=0$ leaves the new block
$-gamma q epsilon^2 I/(k r^(gamma+2))$. Thus all $2(2m+1)$ roots are
regular. Equation (8) excludes any further exceptional point. The
regularity and rational approximation argument on page 10 still
applies, now using saturation of (8) with signs fixed.

#pagebreak()
= The single opposing charge

For the inverse cube and distinct sites, the sole minority charge
case has a stricter bound. By #proof("Profile", "Balance.dist_eq"),
any two exceptional points have identical distances to all sites.
With an isolated off-span root the distance argument on page 2
gives at most two exceptional points.

To attain this for $N=d+2$, $d>=3$, take the $d$ unit vertices of
a centered regular simplex in a hyperplane and add the antipode of
the first. Start with unit strengths at the simplex vertices and
add one unit to the first vertex and one at its antipode. The positive
sites have zero first moment. Put a negative charge at the center,
chosen to cancel $S$ at height one. This gives a reflected pair.
The derivative has zero mixed block, a negative definite tangential
block from the spanning positive directions, and a positive normal
entry. Indeed, after cancellation of $S$ the normal entry is
$gamma$ times the positive total weight times $1-1/2$. The construction
works for all $gamma>0$. The two-point upper bound quoted here is
for $gamma=3$.

== Exact counts for the inverse cube

For distinct $d+2$ sites in dimension $d>=3$, the maximum number of
isolated equilibria outside the affine span, at fixed smaller sign
count $m$, is therefore
$
 cases(0 quad & m=0, 2 quad & m=1, 2 min(d+1,2m+1) quad & m>=2).
$
For $m=0$ use spanning positive data within the hyperplane and the
perturbation on page 10. For $m=1$ the regular pair persists under the same
perturbation argument, with the two-point bound excluding other
exceptional points. Thus the table is unchanged if every equilibrium
is required to be regular and all data rational. These attainment
statements are paper proofs.

The count concerns equilibria off the affine span. Even for all
positive strengths the total count can be much larger, as shown by
the #link("maxwell-certificates.typ")[five-site positive example].

#pagebreak()
= Prescribing multiplicities

*Paper construction.* With $d>=3$, $N=d+2$, $gamma>0$, every
partition $r_1+...+r_l=d+1$ into positive integers occurs as the
local analytic multiplicities of $l$ reflected pairs outside the
hyperplane, with no further exceptional points. This part uses
real data and permits singular roots.

Choose distinct $tau_1,...,tau_l$ with $tau_1=0$. On page 6 replace
the $d+1$ power functions by
$
  lr((partial_tau^k R_(epsilon tau)(s)))_(tau=tau_j),
       quad 1<=j<=l, quad 0<=k<r_j.
$
Their span still contains one. To obtain a basis converging uniformly
to the monomials, interpolate the function of $tau$ by a polynomial
of degree at most $d$ matching these derivatives. The fixed square
interpolation matrix is invertible since a polynomial in its kernel
has $d+1$ zeros with multiplicities. Taylor expansion through order
$d$ in $epsilon$ has uniform error $O(epsilon^(d+1))$ on the sampled
jets for $abs(s)<=1$. Interpolation reproduces the Taylor polynomial.
Divide the interpolant's coefficient of $tau^k$ by
$
  frac(epsilon^k (-1)^k product_(h=0)^(k-1)(beta+h), k!)
$
to recover $s^k+O(epsilon)$. The constant coefficient is exactly one.

Now use the sphere construction on pages 7 and 8 with this replacement.
Choose the site nodes on both sides of zero, possible by keeping a
negative root and two positive roots among the chosen $d+3$, the
last used as the spare. The scalar equation on page 9 has zeros of
orders at least $r_j$ at $epsilon tau_j$ by the annihilation of the
jets. Distinct slopes and nonzero coefficients give exactly those
orders by weighted Rolle. Each parameter gives two physical roots.

Every exceptional weight has the form $a lambda+b eta$ with $a>0$,
since $a+b s_i>0$ at every node and the nodes straddle zero. Thus
all parameters are covered after normalizing $a$ to one. Use this
linear normalization in place of the fixed coordinate on page 12.
The same local algebra argument gives the asserted multiplicities.
