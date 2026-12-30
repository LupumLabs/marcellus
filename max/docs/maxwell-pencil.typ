#set document(title: "Counting Coulomb equilibria with one distance parameter")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Counting with one distance parameter

Take $N>=1$ distinct sites $p_i in RR^3$ with nonzero real charges $q_i$.
Off the sites write
$
  R_(i)(X)=norm(X-p_i)^2, quad
  V(X)=sum_i q_i R_(i)(X)^(-1/2), quad F=-nabla V .
$
Let $Z$ be the physical zero set of $F$. We count connected components,
so the bounds include isolated equilibria of every order. These are
paper proofs. Page twelve describes the formalized cases.

*Curve theorem.* On the real points of any complex affine algebraic
curve of degree $D$ in three-space, the intersection with $Z$ has
$O(D^2 N^3)$ components. The same bound holds for any scalar field
component. Whole arcs of zeros are allowed. Here and below we use
reduced curves and sum degrees over their irreducible components.

*Distance theorem.* Suppose the sites split into a fixed number of
groups and the squared distances in each group have the form
$
  R_(i)(X)=A_g B_(i)(u), quad i in g, quad A_g>0, quad u in C(RR).
$
Here $C$ is a curve of degree $D$, the $B_i$ are polynomials of
degree at most $d>=1$, and the joint constraints on $X,u$ and the
scales $A_g$ have fixed semialgebraic format, apart from $u in C$.
There are $O(D(D+d)N^c)$ equilibrium components on the covered set.
The constants and $c$ depend only on the format and number of groups.
Page four makes the hypotheses precise.

In particular a regular polygon of equal charges with a fixed number
of additional axial charges of either sign has a polynomial bound
in all of space. Pages five and six give applications and a reduction
to counting along branches.

*Limitation.* Even for globally regular positive charges on a circle,
one smooth branch of $F_y=F_z=0$ can carry $N-1$ alternating
equilibria in an arbitrarily small ball. Every open subarc can have
exponential algebraic degree, forcing exponential complexity in the
distance hypothesis too. The last pages prove both claims.

#pagebreak()
= A Wronskian count on real arcs

Take an irreducible complex affine curve $C subset CC^3$ of degree
$delta$. We use the
#link("https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page=13")[affine Bézout
inequality and degree under linear projection] as in Krick, Pardo and
Sombra, §1.2.1. If $C$ differs from its conjugate there are at most
$delta^2$ real points by intersection. Otherwise choose real orthogonal
coordinates $(t,v,w)$ with $t$ nonconstant. The plane projection
closures have irreducible equations $P(t,v)=0$, $Q(t,w)=0$ over the
reals of degrees at most $delta$. Both depend on their second variable.
Thus $J=P_v Q_w$ is nonzero on $C$ except at $O(delta^2)$ points.

Where $J!=0$ the two equations cut out a smooth local graph and $C$
coincides locally with that graph, since its dimension is one.
On real points use the nowhere vanishing tangent derivative
$
  T=(nabla P times nabla Q) dot nabla , quad T t=J .
$
The real part here consists of $O(delta^2)$ open arcs with global
coordinate $t$. Indeed $t$ is strictly monotone along each connected
component oriented by $T$. To count them, truncate by
$norm(u)^2<=M$ and $J(u)^2>=1/M$ for $u=(t,v,w)$. Every component
meeting this compact region has a maximum of $t$ on its intersection
with the region, necessarily on a truncation boundary. For generic
large $M$ these boundaries meet $C$ in $O(delta^2)$ points by Bézout.
Any finite selection of components is seen for large enough $M$.

== A real zero estimate

On one open arc let $f_1,...,f_h$ be independent real analytic
functions. Write $W_j=W(f_1,...,f_j)$ for the determinant with rows
$T^r$, $0<=r<j$, and $W_0=1$. Each $W_j$ is nonzero as a function.
Indeed $T$ changes the ordinary Wronskian by $J^(j(j-1)/2)$.
Gaussian elimination on Taylor series gives a basis with distinct
initial orders. The first determinant coefficient is a nonzero
multiple of their Vandermonde, by the falling factorial formula
for derivatives.

#pagebreak()
= Paying for the Wronskians once

For $f$ in the span, nonzero, shorten the list so its last coefficient
is nonzero. Put $G_j=W(f_1,...,f_j,f)$ and $G_0=f$. Then
$G_(h-1)$ is a nonzero multiple of $W_h$. For $1<=j<h$,
$
 T(G_(j-1)/W_j) = (W_(j-1) G_j)/W_j^2 .
$
This is the two-row minor identity applied to $G_j$. Differentiating
a Wronskian replaces only its last row, since all other replacements
duplicate a row. Writing $z$ for distinct zeros, Rolle on the pieces
cut by $W_j=0$, then counting the cut points too, gives
$
 z(G_(j-1)) <= 1+2 z(W_j)+z(W_(j-1))+z(G_j).
$
Thus $z(f)<=h-1+3 sum_(j=1)^h z(W_j)$. This argument works on
arbitrary finite lists of zeros. For background on real root bounds by
Wronskians see
#link("https://doi.org/10.1016/j.jsc.2014.09.036")[Koiran, Portier and Tavenas].

*Application.* On arcs where all $B_i>0$, take $H$ terms of the form
$
 f_a=L_a product_i B_i^(-3 m_(a i)/2), quad
 deg L_a <= l, quad sum_i m_(a i)<=l , quad m_(a i) in NN ,
$
where $l>=1$ is fixed. Set $E_a=product_(i : m_(a i)>0) B_i$.
The derivative $T^r f_a$ is the same radical product times a
polynomial of degree at most $l+r(2delta+l d)$ divided by $E_a^r$.
Indeed $T$ increases degree by at most $2delta$ and the logarithmic
derivative of the radical product has denominator $E_a$ with numerator
degree at most $2delta+l d$. The product rule gives the claim by induction.

Consequently a size $j$ Wronskian factors columnwise into the radical
products divided by $E_a^(j-1)$ and a polynomial determinant of degree
$O_(l)((delta+d)j^2)$. Its nonvanishing as a function on one arc implies
the same on every admissible arc, by Bézout. Choose a basis sublist
on one arc. Independence and maximality transfer by this test on
the basis and on every one-term extension.

#pagebreak()
= A single parameter with extra scales

Cut the real arcs at zeros of all $B_i$. If any vanishes identically
there are no admissible points on this component. Otherwise we have
$O(delta^2+delta d N)$ arcs and exceptional points. On the positive
arcs one fixed linear combination of the $H$ terms on page three may
vanish identically on some arcs. On each remaining arc use the same
basis, shortened as needed. All zeros of its $j$th Wronskian together
cost $O_(l)(delta(delta+d)j^2)$ by a *single* Bézout bound on $C$.
Hence the test sign is constant on a partition into at most
$
 O_(l)((delta^2+delta d N) H + delta(delta+d) H^3) quad (1)
$
arcs and points, including the admissible exceptional points, for
$H>=1$. Combining a fixed number of such tests costs their sum.

For a field coordinate on the curve take $u=X$, $B_i=R_i$,
$L_i=q_i (X_j-(p_i)_j)$ and $H=N$. Summing (1) for all three coordinates
and over the irreducible components proves the curve theorem.

== The distance theorem

Let $C subset CC^3$ have degree $D$. Let $Y$ be a semialgebraic set of
tuples $(u,X,A,b)$ with $A in (0,infinity)^k$ and optional auxiliaries
$b$. Bound the number of variables, the number and degrees of polynomial
tests and $k$ by fixed constants. For $u in C(RR)$ and every tuple in
$Y$ assume the distance identities on page one whenever all $B_(i)(u)>0$.
The covered set is exactly the $X$ projection with these conditions.
No uniqueness of lifts or compactness is required.

For each group form a scalar and a vector
$
 (S_g,M_g)= sum_(i in g) q_i (1,p_i) B_(i)(u)^(-3/2) .
$
With these values the field equation reads
$
 sum_g w_g (S_g X-M_g)=0, quad w_g>0, quad w_g^2 A_g^3=1. quad (2)
$
For the next step treat $u,S,M$ as independent parameters.

#pagebreak()
= Pullback and a spatial application

Apply #link("https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=63")[Hardt's
semialgebraic triviality theorem] to the projection of $Y$ with (2)
onto those parameters. Use the coefficients defining $Y$ as additional
parameters. There are finitely many formula shapes at fixed format.
Thus a fixed finite list of polynomial sign tests suffices to determine
a trivializing piece, by taking semialgebraic descriptions of the pieces.
On each piece the family is a product over the base with a fixed fiber,
which has finitely many connected components. Include the empty fibers.

Choose $l>=1$ bounding the test degrees. Substituting the actual
$S,M$ into any test yields a sum as on page three with $H=O_(l)(N^l)$,
allowing a zero term. By (1) and summing over $C$, the parameter graph
splits into $O(D(D+d)N^(3l))$ arcs and points each lying in one piece.
The graph is continuous on each arc, so its pullback has at most
the fixed fiber component count there. Projection onto $X$ cannot
increase that count. Taking the union proves the distance theorem.

== A polygon and axial charges

Place equal nonzero charges at the vertices of a regular $m$-gon,
$m>=3$, in the unit circle at $z=0$. Add $k$ arbitrary axial charges
at distinct heights $h_j$. Optionally include a second regular $m$-gon
on the same circle rotated by $pi/m$, with equal charges of opposite
sign to the first polygon. For fixed $k$ the full equilibrium set has
polynomially many components.

In cylindrical coordinates $(r,phi,z)$ off the axis, angular
stationarity forces $phi=j pi/m$, $0<=j<2m$, with the first vertex at
angle zero. Here is the calculation from #raw("maxwell-escape.typ").
For $b=1+r^2+z^2+s$, $s>0$, take $0<a<1$ with $a+a^(-1)=b/r$.
A geometric series summed over the vertices gives
$
 sum_(j=0)^(m-1) 1/(b-2r cos(phi-2pi j/m))
 = (m a)/(r(1-a^2)) (1-a^(2m))/(1-2a^m cos(m phi)+a^(2m)).
$

#pagebreak()
= Counting the meridians

Integrate against $s^(-1/2) dif s/pi$ from zero to infinity to obtain
the sum of inverse distances. Differentiation under this integral
holds locally away from the sites since the denominators are bounded
below by $s$ plus a positive constant. The angular derivative has
the sign of $-sin(m phi)$ for unit charges. Rotation by $pi/m$ and
negation together preserve this sign. The axial terms have no effect.
For the single regular polygon see also
#link("https://arxiv.org/pdf/1404.7198#page=3")[Bilogliadov, §3].

On each of these meridians, include $r=0$ and use a line as the
parameter curve with coordinate $t$. For both polygons together set
$
 A=1+r^2+z^2, quad t=2r/A, quad B_(i)(t)=1-t cos(phi-theta_i)
$
where $theta_i$ is the vertex angle. For each axial site use a singleton
group with $A_j=r^2+(z-h_j)^2>0$, $B_i=1$. These equations and
$X=(r cos phi,r sin phi,z)$, $r>=0$, have fixed format at fixed $k$.
The sites themselves are omitted by positivity. The distance theorem
and the $2m$ choices of angle give the asserted bound.

For positive charges one may instead take arbitrarily many coplanar
concentric aligned regular $m$-gons, each with its own common weight,
and optionally a central charge. The angular test still applies after
rescaling each ring. The vertical field is a positive multiple of $z$.
The resulting $m$ full lines in the plane give at most $m(2N-1)$
zeros by #link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira,
Theorem 2] applied to the longitudinal field, which is nonzero near
infinity by positivity.

== A conditional reduction

Along a regular branch $F_y=F_z=0$ orient the tangent by
$nabla F_y times nabla F_z$. The derivative of $F_x$ along this vector
equals $det D F$. Consecutive zeros have opposite signs of this
determinant if both are simple. It suffices to cover the minority
class for regular systems with nonzero dipole by curves of polynomial
total degree. Apply the curve theorem, then #raw("maxwell-index.typ")
to pass to arbitrary isolated roots.
Even an arc contained in $Z$ cannot contain a regular root.

#pagebreak()
= Alternation on one branch

Take $N=2L$ with $L>=2$. Let $a_i,w_i$ be the $L$ nodes and positive
weights of #link("https://dlmf.nist.gov/3.5.v")[Gauss quadrature] for
uniform probability on $[-1,1]$. At each of the two sites
$(a_i,plus.minus sqrt(1-a_i^2),0)$ put charge $w_i/2$.
Write $U(x)=V(x,0,0)$. The
#link("https://dlmf.nist.gov/18.12.E11")[Legendre generating function] gives
$
 U(x)=sum_(j>=0) c_j x^j , quad c_j=sum_i w_i P_(j)(a_i).
$
By exactness through degree $N-1$ and
#link("https://dlmf.nist.gov/18.3")[orthogonality],
$c_0=1$, $c_1=dots=c_(N-1)=0$. Also $c_N<0$. Indeed subtract from
$P_N$ its positive leading coefficient times $product_i (t-a_i)^2$.
The remainder is integrated exactly and the product vanishes on the
nodes with strictly positive integral.

Vary the nodes and weights. The map to $(c_0,...,c_(N-1))$ has invertible
derivative. A row relation would give a polynomial of degree below
$N$ vanishing with its first derivative at every node, since the weights
are nonzero. Such a polynomial must vanish identically.

== Prescribing all the nearby roots

Set $f=U'$ and $h=N-1$. For $h$ real targets $s_1,...,s_h$ near zero
impose $c_0=1$ and the $h$ equations
$
 frac(1,2 pi upright(i)) integral_(abs(zeta)=1/2)
 frac(f(zeta),product_(j=1)^k (zeta-s_j)) dif zeta=0,
 quad 1<=k<=h.
$
These are real analytic in targets and parameters. The integrand uses
the branches continued from zero, and conjugation gives real values.
At coincident zero targets the left sides are $k c_k$, so the implicit
function theorem gives nearby positive rules for every small tuple.
Successively dividing $f$ by $x-s_j$, Cauchy's formula says exactly
that each division is removable at its target, including repetitions.

#pagebreak()
= Keeping the whole configuration regular

The final analytic quotient is close to $N c_N<0$ near zero for small
targets, by Cauchy's formula on the same contour. Thus distinct targets
give $N-1$ simple zeros with alternating derivatives on the axis, all
equilibria by reflection. This saturates the longitudinal count of
$2L-1$ for $L$ distance profiles. Compare #raw("maxwell-doubling-limits.typ")
for constructions with different constraints on the weights.

At the original center the Hessian of $V$ is
$op("diag")(0,1,-1)$ by exactness on quadratics. Indeed the contribution
per unit charge at $p$ is $3 p p^top-I$. Consequently the equations
$F_y=F_z=0$ define just the axis locally, with invertible transverse
derivative throughout a small closed box, shrinking the box and the
allowed perturbations if needed. At the targets the sign of $det D F$
equals the sign of $f'$, giving $L-1$ positive and $L$ negative signs.

Fix these sites and allow independent small changes of all $N$ weights.
The branch persists as a single graph over a common short $x$ interval
containing all the targets in its interior, by the implicit function
theorem with parameters. The simple roots persist in order with their
signs. All of this can take place inside any prescribed ball about zero,
for each $N$. The perturbed roots need no longer lie on the axis.

For almost every choice of weights the planar field has only regular
zeros by #raw("WeightGeneric.lean") and
#raw("ae_regular_weights_of_span"), since these sites affinely span the
plane. Positive weights force all zeros into the plane. There the normal
derivative of the normal field is strictly positive and the mixed
derivatives vanish. Thus every spatial zero is regular. By the positive
index formula in #raw("maxwell-index.typ") there are then at least
$
 N-1 + 2(L-1) = 2N-3
$
regular zeros in total. We can simultaneously impose the generic
algebraic conditions on the next two pages. Proper complex algebraic
exceptional sets have real measure zero.

#pagebreak()
= The degree of the actual branch

Write the fixed planar sites as $(a_i,b_i)$, now indexing all $N$ sites
separately. Choose three indices with $b_1$ different from both $b_2,b_3$
and $a_2!=a_3$. Such a choice uses one site and its reflection, then
a site of negative second coordinate from a different pair, starting
with $b_1>0$. All $b_i$ are nonzero. On $z=0$ put
$
 R_i=(x-a_i)^2+(y-b_i)^2, quad s_i^2=R_i,
 quad g_i=(y-b_i)/s_i^3.
$
Work over $CC$ off the lines $R_i dot (y-b_i)=0$. The surface obtained by
adjoining the square roots is smooth and irreducible. Indeed the two
linear factors of each $R_i$ occur nowhere else because the sites are
real and distinct. Their valuations show independence modulo squares
in $CC(x,y)$. Thus the extension has degree $2^N$ by successive quadratic
adjunction. Equivalently, a rational function becoming a square after
one adjunction has square class either trivial or that of the radicand,
as seen by squaring $a+b sqrt(R)$. The coordinate ring is free on the
squarefree monomials, so embeds in this field. Smoothness follows from
$s_i!=0$.

The projective map with coordinates $g_i$ has rank two on a nonempty
open set. To see this, continue locally over a generic point on
$y=b_1$. There $g_1/g_3$ has a simple transverse zero and $g_2/g_3$
varies along the line, since $R_2,R_3$ restricted there are
nonproportional quadratics. The rank test is unchanged by every sign
choice. Restrict the base to the open set where it holds, with cover
$W$. The map on $W$ has finite fibers since its differential is injective.

By #link("https://arxiv.org/pdf/2001.08672#page=2")[Poonen and Slavov,
Theorem 1.5], a general hyperplane pulls back to an irreducible set on
$W$. Indeed the image has dimension two, so the bad locus in the
dual projective space has dimension at most $N-2$. The hyperplane
coefficients are our weights.

#pagebreak()
= A lower bound for every covering degree

A general section $sum_i q_i g_i=0$ is smooth on $W$. At a specified
point, singularity imposes three independent linear conditions on
the weights by rank two. Varying the point adds two dimensions.
Two sign choices inequivalent up to overall sign give two independent
linear conditions since all $g_i!=0$. Their joint incidence has dimension
$N$, so for general weights their common zeros are at most finite by
the fiber dimension theorem. There are only finitely many choices.

Consider the polynomial
$
 H(x,y)=product_(epsilon_1=1, epsilon_i=plus.minus 1)
 (sum_i epsilon_i q_i (y-b_i) product_(j!=i) s_j^3).
$
Indeed sign changes permute factors up to overall signs whose product
is one. On the base open set, its zero set is the image of the single
irreducible section, by varying the lift. The polynomial has generic
multiplicity one there by smoothness and the finite intersections just proved,
since the cover is locally invertible. No omitted plane curve contributes
a factor for general weights. On $R_i=0$ the $i$th term survives
generically, and on any other excluded curve at least one term is
generically nonzero, as the $b_i$ are not all equal. Evaluating at one such
point per curve excludes a finite union of hyperplanes in weight space.

Thus $H$ is irreducible. Its degree in $x$ is
$
 3(N-1) 2^(N-1).
$
Indeed taking $s_i=x+O(1)$ at infinity gives leading coefficient
$product_epsilon sum_i epsilon_i q_i (y-b_i)$, nonzero for general
weights. The entire real branch on page eight lies in $H=0$, since
$F_z=0$ forces $z=0$. Every open subarc is Zariski dense in this
plane curve by Bézout. The exponential degree therefore persists even
after arbitrary shrinking.

This obstruction concerns the curve obtained by retaining two field
equations. It leaves open the possibility of cheaper curves through
the finite set of crossings alone.

#pagebreak()
= What the obstruction rules out

Suppose a distance chart covers infinitely many points of that branch
and $2k<N$. One group contains three sites. Those three squared distances
are independent linear forms in
$
 (1+x^2+y^2,2x,2y)
$
because no three distinct circle sites are collinear. Invert the linear
system on the corresponding three $B_i$. The common scale cancels,
giving the pair
$
 frac((2x,2y),1+x^2+y^2)
$
as ratios of polynomials of degree at most $d$ on the parameter curve.

The planar image of this rational map is contained in the zero set of
a nonzero polynomial of degree at most $d D$. Indeed on an irreducible
component of degree $delta$, a constant image costs one line. For a
nonconstant image, a general affine line meets its closure in as many
points as its degree, all in the image since the image contains an open
subset of that curve. The pullback has at most $d delta$ points by
Bézout. Omit components where the denominator is identically zero and
multiply the resulting equations.

Pulling back to the $(x,y)$ plane and clearing denominators costs degree
at most $2d D$. The result is nonzero because the displayed pair has
invertible derivative at zero. It vanishes on infinitely many points
of $H=0$, whence
$
  2d D >= 3(N-1) 2^(N-1).
$
Even a finite cover needs at least one chart paying this cost.

== Distinguishing the two restrictions

#raw("PolyMax/Pencil.lean") bounds isolated common roots for a subspace
of strengths by its codimension. Here the weights are fixed and the
restriction is on distances. Even an exponential algebraic degree for
one branch says little about the codimension of a strength space fixing
its crossings. Neither hypothesis in itself gives a uniform bound for
arbitrary physical branches.

#pagebreak()
= Formalized univariate and rational cases

In #raw("PolyMax/Curve.lean") and its submodules,
#raw("Curve.power_dichotomy") treats
$
  f(t)=sum_(i=1)^N L_(i)(t) B_(i)(t)^(e_i), quad
  deg L_i,deg B_i<=d, quad e_i in RR.
$
On any interval where all $B_i>0$ the sum vanishes identically or
has at most $N+d(N^3+N^2)$ distinct zeros, including endpoints in
the interval. #raw("Curve.radical_dichotomy") specializes to inverse
cubes of square roots. #raw("Curve.count_all") bounds isolated zeros on
the entire positive domain by $N+d(N^3+2N^2)$, even if some intervals
consist of zeros. Coincident and dependent terms are allowed.

== Interpolating the jets

Select $m$ columns whose Wronskian is nonzero somewhere. Where it
is invertible, interpolate the first $m$ rows of the sum, starting
at order zero. Count isolated points where these coefficients also
match row $m$. At $m=0$ this is the original zero problem. Near any
such isolated match there is a failure, so one summand must fail too.
Append it. The enlarged Wronskian is now nonzero somewhere.

Where both determinants are nonzero, the last interpolation coefficient
in the enlarged system vanishes exactly at the old matches. Its
derivative vanishes exactly at the new matches. Indeed differentiating
the interpolation equations leaves the coefficient derivatives in the
kernel of the first $m$ rows. Vanishing of the last derivative forces
all to vanish by the old determinant. The last differentiated equation
then tests the next row. This gives a Rolle step without assuming
independence of the original terms. The two Wronskians have numerator
degrees at most $d m^2$ and $d(m+1)^2$.

== The physical image

#raw("Curve.count_rational") bounds equilibria isolated relative to the
image of three degree-$d$ polynomials divided by a common denominator
of degree at most $d$, omitting its zeros. The bound is
$max(1,N+2d(N^3+2N^2))$, allowing constant paths. For nonconstant
paths one linear functional detects a nearby nonzero field value per
sampled root. Analyticity then isolates the scalar zeros. See
#raw("polynomial_curve_bound") for the polynomial specialization.
