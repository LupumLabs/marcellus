#set document(title: "Prescribing Coulomb equilibria by positive charges on a sphere")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= A fixed sphere can prescribe arbitrary local data

*Theorem (paper proof).* Fix $m>=1$ distinct points $a_i$ inside the
open unit ball in $RR^3$ and an integer $d>=1$. At each point record
the homogeneous Taylor terms of degrees $1,...,d$ of a harmonic
potential. This list has
$
  D=m sum_(j=1)^d (2j+1) = m d (d+2)
$
real coordinates. There exist $D+1$ distinct sites $p_k$ on the unit
sphere such that the potentials
$
  V(x)=sum_k q_k / norm(x-p_k), quad q_k>0, quad sum_k q_k=1,
$
realize a whole neighborhood of zero in this data space. The sites
are fixed for that neighborhood. The strengths are uniquely determined
and affine in the data. With fixed sites and unit total mass, $D+1$ is
optimal for this full-dimensional interpolation problem.

The data consist of arbitrary harmonic forms in each degree, with no
constant terms specified. The dimension follows by subtracting the
dimension of forms two degrees lower from that of all degree-$j$ forms
in three variables, using harmonic decomposition.

== An immediate consequence

Take $d=2$. At each point prescribe a zero gradient and a sufficiently
small symmetric trace-free invertible Hessian. For instance choose a
small positive multiple of $op("diag")(1,1,-2)$ or its negative
independently at each point. The $8m+1$ sites then give all $m$ points
as regular equilibria with prescribed local index signs. The Coulomb
field is the negative gradient, so its determinant has the opposite
sign to the Hessian determinant. There may be other roots.

For every $a_i != 0$ the sites may simultaneously be chosen so that
all distances from $a_i$ are distinct. At the origin a tie is unavoidable.
The same sites work for sufficiently small displacements of the target
points, with an adjusted neighborhood of data. This follows from
invertibility and strict positivity in the proof below.

The optimality assertion concerns independent control of all the
Taylor coefficients listed above. It gives no minimum number of sites
for realizing the zeros alone.

#pagebreak()
= Why the single-site data span

Let $J(p)$ be the vector of Taylor terms for the single source
$1/norm(x-p)$ at the prescribed centers. Its average over the unit
sphere is zero. Indeed the average potential inside the sphere is
radial and harmonic, hence constant by regularity at zero. All needed
derivatives pass under the integral since each center is strictly inside.

Suppose a linear functional on the data vanishes on all $J(p)$.
Applying it to a variable source position $y$ gives a function $U(y)$
harmonic off the centers. At center $a_i$ the degree-$j$ Taylor term
is a linear combination of order-$j$ derivatives of the Newton kernel.
In particular the contribution to $U$ from this block has the form
$
  norm(y-a_i)^(-j-1) Y_(i j)((y-a_i)/norm(y-a_i)).
$
Here $Y_(i j)$ is the functional on the block evaluated on the zonal
harmonic $norm(h)^j P_j(u dot h/norm(h))$ in the increment $h$, with
$u=(y-a_i)/norm(y-a_i)$. This is the
#link("https://dlmf.nist.gov/18.12.E11")[Legendre generating expansion].
These zonal harmonics span the degree-$j$ space as $u$ varies, by the
spherical harmonic addition formula. Thus $Y_(i j)$ is identically
zero only if the whole block functional is zero.

By hypothesis $U$ vanishes on the unit sphere. Since it decays at
infinity, the maximum principle on exterior annuli applied to both
signs shows that it vanishes outside. By analyticity and connectedness
it vanishes everywhere off the finite set of centers. At any center
multiply by the highest relevant power of the radius and take radial
limits. All contributions from other centers are bounded there.
The highest nonzero block at this center would therefore vanish in
every direction, a contradiction. This proves the span assertion.

== Getting positive strengths with fixed support

Every nonzero functional takes both signs on $J(S^2)$ by the span
assertion, continuity and the zero average. Separation implies that
zero is interior to the convex hull. This is also the implication in
#raw("SpherePolynomial.Balance.interior_hull") in Lean.

Take a finite list whose convex hull contains a neighborhood of zero,
for example by representing small positive and negative coordinate
vectors. This property survives small perturbations of the sites since
the support function has a positive minimum on the dual unit sphere.

#pagebreak()
= Selecting the simplex

Perturb that list on the sphere so every $D$ columns are linearly
independent. Each relevant determinant is a real analytic function
on a connected product of spheres. It is nonzero somewhere by the span
assertion, hence its nonvanishing locus is open dense. Intersect the
finitely many such loci. Avoid repeated sites and distance ties to any
nonzero prescribed center at the same time. A tie is a proper analytic
condition since the scalar product with a nonzero center is nonconstant
on the sphere.

Take a minimal sublist representing zero as a convex combination. It
has at most $D+1$ entries by Carathéodory and at least $D+1$ by linear
independence of every shorter sublist. Its weights are positive and
its vertices affinely independent by minimality. The augmented square
matrix with columns $(1,J(p_k))$ is therefore invertible. Its inverse
on $(1,v)$ supplies the claimed affine weights, all positive for $v$
near zero. Conversely $n$ fixed sites with normalized strengths give
at most $n-1$ dimensions of data. This finishes the theorem.

== Consequences for one small-field region

Let $F=-nabla V$, $r$ the nearest distance to a site and
$S=sum_k q_k / norm(x-p_k)^3$. Given $tau>0$, place any $m$ distinct
targets in the closed ball of radius $R$ about zero with
$0<R<=1/2$ and $512R<tau$. For the regular realization on page one,
the *whole ball* lies in one component of $norm(F)<tau r S$. Indeed
all site distances there are between $1/2$ and $3/2$, so $r S>=1/16$
and $norm(D F)<=16$ by summing the single-site operator norms.
Compare with any one prescribed root to get $norm(F)<=32R$.

For targets strictly inside that ball, one can also perturb the sites
to remove distance ties at *all* equilibria and make every root regular
by the genericity argument in #raw("polynomial-maxwell.typ"), page six.
In this variant the sites may leave the unit sphere and the selected
roots move. The strict low-field inequality persists on the compact
ball by continuity.

*Formal boundary.* Lean checks the ball estimate in
#raw("PolyMax/ClusterSegment.lean") and a separate axial interpolation
construction needing only $4m+2$ sites on a unit circle. The arbitrary
three-dimensional interpolation theorem and its fixed-support optimality
are paper results. No uniform lower bound on the size of the attainable
neighborhood is asserted as the centers approach one another.
