#set document(title: "Sharp local slices of Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Sharp local slices of Coulomb equilibria

At distinct sites $p_i in RR^3$ put real strengths $q_i$, at least one
nonzero. Write $n$ for the number of sites and
$
  U(x)=sum_i q_i / norm(x-p_i), quad F(x)=-nabla U(x).
$
Equilibria are zeros of $F$ away from the sites. Their order is the
least degree of a nonzero homogeneous term in the *spatial field*.
For the order bound $1<=k<n$ see #raw("Splitting/Coulomb.lean").

*Local theorem.* At an equilibrium $o$ of order $k$, there are a ball
$B$ about $o$ and a two-dimensional subspace $L$ such that on every
translate $T$ of $L$,
$
  sum_(x in B ∩ T, F(x)=0) op("ord")_x (F)^2 <= k^2.
$
In the same ball at most $k^2$ points of $T$ are critical for the
restricted potential $U|_T$. For any finite family of centers we may
choose one direction and one radius, using the order of each center
in its own inequality. No spatial isolation assumption is needed.

*Sharp splitting.* For each $k>=1$ there are $4k+4$ distinct rational
unit sites and nonzero signed strengths of sum zero giving an isolated
order-$k$ zero at the origin. The leading field has no real zero
direction. A polynomial change of the strengths of degree at most $k$
preserves their signs near zero and their sum identically. For every
sufficiently small fixed radius and all sufficiently small positive
parameters $s$, the entire spatial ball contains exactly $k^2$ zeros.
All are regular and lie on the plane $z=0$. After dividing positions
by $s$ they tend to a prescribed grid $A times A$ on that plane, for
any set $A$ of $k$ distinct real numbers.

The local inequality concerns one field. The splitting statement
attains its cost in a family converging to that field. On the central
slice of the unchanged field the center already uses the full budget.
The proof below also explains why the estimate on a transverse slice
is stable under small changes of strengths. This matters because a
generic change may destroy the central zero. The larger upper bound
$(n-1)^2$ follows from the order bound alone.

== Formal scope

The checked upper results are #raw("coulomb_slices") and
#raw("coulomb_weighted_slices") in #raw("PolyMax/LocalSlice.lean")
and #raw("LocalSlice/Multiplicity.lean"). The lower results are
#raw("coulomb_sharp_grid") and #raw("coulomb_sharp_local_cluster") in
#raw("LocalSlice/Sharp.lean"). The last page gives a paper refinement
of the site count. The perturbation observation on page 3 is also a
paper consequence. Throughout we write spatial coordinates in the order
$(x,z,y)$ to agree with the Lean construction.

#pagebreak()
= Why a transverse plane exists

Write $F(o+h)=H(h)+O(norm(h)^(k+1))$. The derivative of $H$ is
symmetric and trace free. Homogeneity gives $H=nabla P$ for the
nonzero harmonic form
$
  P(h)= (h dot H(h))/(k+1).
$
We seek real independent $v,w$ such that the two degree-$k$ forms
$
  A(X,Y)=v dot H(X v+Y w), quad B(X,Y)=w dot H(X v+Y w)
$
have no common zero in $CC^2$ except the origin. Call such a plane
transverse. Using only real zeros here would lose the algebraic rank
estimate on the next page.

== A squarefree harmonic polynomial

For real polynomials set $M_d (f,g)=(Delta^d (f g))(0)$. If $f$ is
harmonic and $deg g<d$, then $M_d (f,g)=0$. In the product rule every
surviving application of $Delta$ must differentiate the second factor
at least once, since all derivatives of $f$ remain harmonic.

If $deg f=d$, then $M_d (f,f)>0$. To see this, expand with
$
  Delta(f g)=(Delta f)g+f(Delta g)+2 sum_j (partial_j f)(partial_j g).
$
Each summand in the iterated rule is a positive multiple of the product
of two values $(Delta^a partial^alpha f)(0)$ and
$(Delta^b partial^alpha f)(0)$ with $a+b+abs(alpha)=d$. Both can be
nonzero only if $2a+abs(alpha)<=d$ and $2b+abs(alpha)<=d$, forcing
$a=b$. Some derivative of order $d$ is nonzero, giving strict positivity.

If a nonzero harmonic polynomial were $Q^2 R$ with $deg Q>0$, take
$d=deg(Q R)$. Then $M_d (Q^2 R,R)=M_d (Q R,Q R)$ would be both zero
and positive. Thus it is squarefree over $RR$, and remains so over
$CC$. Indeed a repeated complex irreducible factor and its conjugate
give a repeated real factor, taking a real normalization if they are
associates.

== A common choice for finitely many centers

Choose $v$ with $P(v)!=0$. Translation $u ↦ u+t v$ is an
automorphism in the enlarged polynomial ring. Thus $P(u+t v)$ is
squarefree, also as a polynomial in $t$ over $RR(u)$. A Bézout identity
with its derivative, cleared of denominators, gives a nonzero polynomial
in $u$ off whose zero set the specialization has simple roots.
Choose $w$ there. The binary form $P(X v+Y w)$ has only simple
projective roots, since $P(v)!=0$ covers infinity. Euler's identity
now gives transversality. Dependence of $v,w$ would give a repeated
root. At each choice avoid a finite union of proper polynomial zero
sets to accommodate all the centers at once.

#pagebreak()
= A finite test for all monomial moments

Let $S_j$ be the complex binary forms of degree $j$. For $0<=i<k$ the map
$
  S_i ⊕ S_i arrow.r S_(k+i), quad (p,q) ↦ A p+B q
$
is injective by coprimality. Choose a complement of dimension $k-i-1$.
At $i=k-1$ the map is onto. Use as tests bases of all $S_j$ for $j<k$
and of the chosen complements. The number of tests is
$
  sum_(j=0)^(k-1) (j+1) + sum_(i=0)^(k-1) (k-i-1)=k^2.
$

For a complex linear functional $L$ on polynomials put
$M=sup_(a,b>=0) abs(L(X^a Y^b))$. Suppose $M<infinity$ and $L$
vanishes on the tests. If every monomial multiple of either $A$ or
$B$ has value under $L$ of modulus at most $eta M$, then
$M<=C eta M$ for a constant depending only on the leading pair and
the splittings. Indeed, decompose each monomial up to degree $2k-1$
using the maps above. For higher degrees take out a monomial leaving
degree $2k-1$ and use the last, surjective map. The finitely many
coefficient sums controlling this reduction work for *all* degrees.
For $C eta<1$ every moment therefore vanishes.

== Uniformity in the offset

For small $r>0$ and $norm(u)<=1$, sample the field at
$
  o + r (X v + Y w + r u).
$
On the unit square $abs(X),abs(Y)<=1$, divide its two tangential
components by $r^k$. The resulting $g_1,g_2$ differ from $A,B$ by
$O(r)$ in the sum of absolute coefficients of their power series.
Indeed, the term of degree $k$ changes by $O(r)$ on expanding its
translated arguments. For the remaining terms, an order-$j$ Taylor
multilinear map contributes at most a fixed factor times its operator
norm times $r^(j-k)(norm(v)+norm(w)+1)^j$. Sum inside the radius of
absolute convergence. A sufficiently small spatial ball fits these
charts for every intersecting translate. Take a point of the slice in
the ball as origin of the chart, then shrink the ball to control both
the offset and the plane coordinates strictly inside the square.

Take $L$ to be a linear combination of evaluations at finitely many
common zeros in that square. Its moments are bounded. All monomial
multiples of $g_1,g_2$ have zero observation, so the coefficient
estimate gives the required small residual for $A,B$. More than $k^2$
points allow nonzero weights killing the tests, impossible since
polynomials separate finitely many points. At fixed small $r$, the
strict coefficient bound also persists under small changes of the
strengths, by linearity and absolute convergence of each site's series.

#pagebreak()
= Why order $j$ costs $j^2$

Work with a finite list of distinct centers $z_i$ strictly inside the
normalized square. At each, both sampled functions vanish on each
fixed ray to order at least $j_i=m_i+1$. This holds for the tangential
components at an equilibrium of that spatial order. We prove the bound
without any separation assumption on the original list.

At one center $z$ with $m=j-1$, take the triangular grid
$
  z + h(a,b), quad a,b in ZZ_(>=0), quad a+b<=2m,
$
where $h>0$ is small. Put a complex weight at each node. For each of
the two functions $g$, require the weighted samples of $g$ on this
triangle to annihilate every monomial of degree below $m$. The number
of weights less the number of these constraints is
$
  ((2m+1)(2m+2))/2 - 2 (m(m+1))/2 = (m+1)^2.
$
If $sum_i j_i^2>k^2$, there are nonzero weights satisfying all these
local constraints and killing the $k^2$ global tests on page 3.
Use $L$ for the combined weighted observations and $M$ for their
moment supremum. We show uniformly over monomials $T$ that
$abs(L(T g))<=C' h M$. Constants below may depend on the fixed list.

*Cost of isolating a node.* Represent $(a,b)$ by the triple
$(a,b,2m-a-b)$. For each coordinate take the affine factors cutting
out every lower integer level of that coordinate, using actual grid
distances so adjacent levels differ by $h$. There are $2m$ factors.
Their product vanishes at every other node of this triangle, and has
modulus at least $h^(2m)$ at the target. For each node of another
triangle add a factor through it in a coordinate separating the two
centers. These new factors remain bounded away from zero at the target
as $h$ shrinks. The product has bounded coefficient sum, so each
weight has size $O(h^(-2m) M)$.

*Gain from the constraints.* The function contributes $O(h^(m+1))$
at each node. Subtract the Taylor polynomial of $T$ at $z$ through
degree $m-1$ using the constraints. The remainder is $O(h^m)$
uniformly in $T$, since on any smaller closed square the order-$m$
derivatives of all monomials are uniformly bounded. For $m=0$ use the
monomial itself. Multiplying the three estimates gives $O(h M)$.
Lean obtains the same uniform gain by a recurrence on monomials.

Choose $r$ first so the series error uses less than half the tolerance
on page 3, then choose $h$ so the residual uses the rest. For the
unnormalized functions include the fixed factor $r^(-k)$ here.
All moments must vanish, contradicting the isolating polynomials.

#pagebreak()
= A polynomial with exactly the desired grid

Write $A={a_1,dots,a_k}$ and $P(X)=product_i (X-a_i)$. Let $Q$ be its
polynomial primitive vanishing at zero. We use the harmonic potential
$
  V(x,z,y)=op("Re") Q(x+i z)+beta op("Re") Q(y+i z).
$
Here $i$ inside a complex argument is the imaginary unit. With
$C=P(x+i z)$ and $D=P(y+i z)$ its gradient is
$
  (op("Re") C, -op("Im") C-beta op("Im") D, beta op("Re") D).
$
On $z=0$ the zeros are the prescribed grid. At $(a_j,0,a_l)$ the
derivative of the gradient is diagonal with entries $u,-u-v,v$ where
$u=P'(a_j)$ and $v=beta P'(a_l)$. Both derivatives are nonzero, so
all these zeros are regular for all sufficiently large $beta>0$.

== A uniform ratio, including infinity

Homogenize the complex polynomial by setting
$
  G(s,x,z)=product_j (x+i z-s a_j), quad
  op("Im") G(s,x,z) = z B(s,x,z).
$
The real polynomial $B$ at $z=0$ is the derivative in $x$ of
$product_j (x-s a_j)$. On the compact set
$
  max(abs(s),abs(x),abs(y),abs(z))=1, quad
  op("Re") G(s,x,z)=op("Re") G(s,y,z)=0,
$
we have $B(s,y,z)!=0$. For $z!=0$ this follows from the reality of
the roots. For $z=0$ we must have $s!=0$, as otherwise $x=y=0$ as
well. Thus $y$ is a simple root of the scaled real polynomial.

Choose $beta$ also greater than an upper bound of
$-B(s,x,z)/B(s,y,z)$ on this compact set. By homogeneity, the two
real equations and the vanishing of the sum of the imaginary parts
with weights $1,beta$ now force $z=0$ at every scale. At $s=1$
this excludes all other spatial zeros. At $s=0$ it says the leading
homogeneous gradient has no real zero away from the origin.

On the preferred plane the two leading tangential components are
$x^k$ and $beta y^k$, with no common nontrivial complex zero. Thus
this same plane is transverse in the sense of page 2. For the physical
field below both components have the opposite sign, since our
convention is $F=-nabla U$.

#pagebreak()
= Fixed sites and a polynomial perturbation

Put $d_⋆=k+1$. On the $x z$ circle use the rational parametrization
$
  (x,z)=((1-t^2)/(1+t^2), (2t)/(1+t^2)), quad
  t=0, plus.minus 1,dots,plus.minus d_⋆ .
$
Take the exchanged copy in the $y z$ circle. Both circles contain
the same two poles $z=plus.minus 1$. Counting those once gives
$4d_⋆$ distinct rational unit sites.

== Real harmonic modes

On one circle, use equal strengths at reflected sites. There are
$d_⋆+1$ distinct first coordinates $a$. For each $1<=d<=d_⋆$ choose
the total weights of these groups to extract the coefficient of $a^d$
from polynomials of degree at most $d$. This is ordinary interpolation.
At $d=d_⋆$ all weights are nonzero, by testing a monic polynomial
vanishing at all but one of the coordinates. Lean obtains the modes by
circle interpolation and symmetrization, with the same monic test.

For degree $l$ the average of $(a x plus.minus sqrt(1-a^2) z)^l$
over the two signs is a polynomial in $a$ of degree at most $l$ with
leading coefficient $op("Re")(x+i z)^l$. This includes the singleton
at $a=1$. Thus all lower moments vanish and the degree-$d$ moment
is exactly the real harmonic power. Add the two circles with relative
amplitude $beta$ as above. The shared weights are multiplied by
$1+beta$, so neither top weight cancels.

== The normalized potential

For a unit site $p$ the potential at $r X$ is
$(1-2r p dot X+r^2 norm(X)^2)^(-1/2)$. In degree $d$ the coefficient
of $(p dot X)^d$ is $c_d=2^(-d) binom(2d,d)$. The other terms involve
lower powers of the height. Divide the weights of mode $d$ by $d c_d$
and call the resulting vector $w_d$. Writing $P(X)=sum_(j=0)^k b_j X^j$,
set
$
  q(s)=sum_(j=0)^k b_j s^(k-j) w_(j+1).
$
All strengths sum to zero, and $q(0)=w_(k+1)$ has no zero entries.
The potential at $s X$, divided by $s^(k+1)$, extends jointly with two
continuous derivatives near each $(0,X)$ and equals $V(X)$ there.
Indeed each mode cancels every lower Taylor coefficient before
division. With only the top mode, the
corresponding limit of the normalized potential is
$
  1/(k+1) op("Re") ((x+i z)^(k+1)+beta (y+i z)^(k+1)).
$
Taking minus the gradient identifies the order-$k$ leading field at
the limiting configuration.

#pagebreak()
= Exhaustion and the site budget

The rescaled field $s^(-k) F_(q(s)) (s X)$ extends with one continuous
derivative and has limit $-nabla V(X)$. Each grid point continues by
the implicit function theorem. Reflection in $z=0$ gives another
branch with the same initial point. Local uniqueness makes the two
branches identical, so all continued points stay in the plane.
On any fixed closed ball in the rescaled coordinates, compactness
and local uniqueness exclude any additional zeros for small $s>0$.

To exclude intermediate scales, put $X=r u$ with $norm(u)=1$ in the
physical coordinates. In $r^(-k) F_(q(s)) (r u)$ the contribution of
mode $j+1$ is its continuous normalized field at $(r,u)$ times
$b_j (s/r)^(k-j)$. At $(r,s/r)=(0,0)$ only the top mode remains.
It is nonzero on the whole unit sphere. Thus for some $delta,c>0$
every zero with $0<r<delta$ must satisfy $r<=s/c$. This returns us to
a fixed compact set in the rescaled coordinates. At $s=0$ the limiting
zero is isolated for the same reason. Equivalent norms give the same
local statement.

== Four fewer sites, on paper

For $k>=2$, use both real endpoints of each circle and $k-1$ reflected
pairs with distinct nonzero real coordinates other than the endpoints.
There are $2k$ sites per circle. Choose rational unit points and denote
by $R_A,R_B$ the monic polynomials vanishing at the respective $k+1$
real coordinates, each root taken once.

For the top mode on each circle annihilate $a^j$ for $1<=j<=k$ and
assign moment one to $a^(k+1)$. This is an invertible Vandermonde
system after multiplying weights by their nonzero coordinates. All
weights are active by the monic test on that new system. Applying
the original rule to $R_A$ gives mass $-1/(R_A (0))$, and similarly
for $B$. Take $beta=-(R_B (0))/(R_A (0))$. It can be made positive and
arbitrarily large by moving a single reflected pair of $A$ toward a
pole from the appropriate side. In each degree up to $k+1$ the
constant term of the averaged height polynomial is the same on both
circles, so these masses cancel its contribution. Lower modes use
ordinary interpolation separately, as before. This yields $4k$ sites.

Within this zero-mass two-circle construction each arm with sites off
the common axis needs at least $2k$ of them. Indeed vanishing of the
field through degree $k-1$ successively kills all height moments through
degree $k$. By polarization, test the first coordinate times any circle
polynomial of degree at most $k-1$. This isolates that arm. Up to $2k-1$
distinct circle points admit interpolation by these polynomials, using
Laurent powers from $1-k$ to $k-1$ and a Vandermonde matrix. This
would force every off-axis weight there to vanish.

A global bound would have to control how many different translates are
needed. Even in one fixed family the isolated equilibria can have
distinct heights, and a separate bound for every height does not add up
to a spatial count. In the construction above the absence of real zero
directions supplies the compactness needed to rule out intermediate
scales. The upper theorem also applies when such directions exist. In
that case controlling the motion along them is a separate problem.
