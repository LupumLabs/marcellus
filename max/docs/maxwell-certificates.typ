#set document(title: "Polynomial Maxwell. Rational witnesses and 24 regular roots")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#let ink = rgb("#18494a")
#show heading: set text(fill: ink)
#show raw: set text(size: 9pt)

= Five positive charges, 24 certified roots

*Theorem (Lean).* Place three charges of strength $243$ at the
permutations of $(8,-4,-4)$ and two charges of strength $1$ at
$plus.minus (1,1,1)$. In three dimensions their Coulomb field
$
  F(x)=sum_i q_i frac(x-p_i, norm(x-p_i)^3)
$
has *at least 24 distinct regular zeros* away from the sites. A regular
zero has invertible derivative and is isolated. This refutes the classical
upper bound $(N-1)^2$, which would give $16$ here.

#link("https://arxiv.org/pdf/2607.27197#page=2")[Arathoon, Ball and Kvalheim]
established the five-charge counterexample. The integer geometry above
uses their triangular bipyramid idea with height to circumradius ratio
$1/(4 sqrt(2))$. Here the fixed input and finite-box verification give
a kernel-checked instance. No claim is made that the list is exhaustive.

== Where the 24 boxes lie

For a representative write $x=(2s+t,t-s,t-s)$. Cyclic permutation
gives three boxes when $s!=0$. The table groups heights of opposite
sign and rounds the projected centers for display. The proof checks
all 24 boxes, including the rotated copies.

#align(center)[
#set text(size: 10.8pt)
#table(
  columns: (auto,auto,auto,auto), inset: (x: 10pt, y: 4pt),
  align: (right,right,right,right), stroke: none,
  fill: (x,y) => if y == 0 { rgb("#deefeb") } else if calc.even(y) { rgb("#f0f5f5") },
  [*$s$*], [*$t$*], [*Boxes*], [*Total so far*],
  [$0$], [$0$], [1], [1],
  [$0$], [$plus.minus 0.057487671$], [2], [3],
  [$-0.007379938$], [$0$], [3], [6],
  [$-0.478988282$], [$0$], [3], [9],
  [$-0.776744650$], [$0$], [3], [12],
  [$0.024383282$], [$plus.minus 0.071467497$], [6], [18],
  [$0.034995133$], [$plus.minus 0.083870909$], [6], [24],
)
]

The formal input in #raw("Five/Data.lean") uses ten representatives,
with centers on a $2^(-55)$ mesh in eight dimensions and common radius
$2^(-53)$ in the sup norm. The matrix entries lie on a $2^(-16)$ mesh.
#raw("Five/Verification.lean") uses kernel reduction.
#raw("Five.twenty_four") applies the soundness theorem below.

*Global regularity.* Allow any one prescribed site an arbitrarily small
nonzero displacement. #raw("Five.nearby_all_regular") retains at least
24 roots and ensures that *every* root is regular. This second assertion
allows a change of site position. Both assertions fix the five strengths.

#pagebreak()
= A finite test, with no square roots

Introduce one variable $u_i$ per site and put $z=(x,u)$ and $D=N+3$.
Use the Euclidean norm in these $D$ equations of degree at most four, collected as $H(z)$,
$
  sum_i q_i u_i^3 (x-p_i)=0, quad
  u_i^2 norm(x-p_i)^2 - 1 = 0 quad (1<=i<=N).
$
On the branch with all $u_i>0$ the auxiliary variables are exactly the
inverse distances. The auxiliary derivative of the last $N$ equations
is diagonal with nonzero entries $2 norm(x-p_i)$. Restriction to their
tangent graph recovers the field derivative. Thus regularity of the
lifted and physical zeros is equivalent.

== The certificate

A box gives a rational center $c$, radius $r>0$ and square matrix $L$.
Require each auxiliary center coordinate to exceed $r$. For every
pair of boxes require some coordinate gap between their centers to
exceed the sum of their radii. All norms below are sup norms.

Compute $P(a,b,c;v)$ by differentiating $H$ along $v$, writing each
cubic product of affine factors using one position from each slot.
The assignment is fixed in #raw("Witness/Polar.lean"). It is affine
in each position separately, linear in $v$, and $P(z,z,z;v)=D H(z)v$.
For the box require
$
  2 norm(L H(c)) < r, quad
  2 norm(v-L P(a,b,c';v)) < 1
$
for all independent choices $a,b,c' in {c plus.minus D r e_j : 1<=j<=D}$
and $v in {plus.minus D e_j : 1<=j<=D}$. These are finite rational
tests. No determinant or exact matrix inversion is required.

== Why they work

The convex hull of the $2D$ position probes contains the entire cube.
Indeed for $norm(w)<=r$ the point $c+w$ is the average of
$c+D w_j e_j$, each on a tested axis segment. Apply this in all three
slots, then in the direction slot with the unit cube. Consequently
$norm(v-L D H(z)v)<=norm(v)/2$ throughout the box. In particular
$L D H(z)$ is injective, so both square factors are invertible.

The map $z mapsto z-L H(z)$ has Lipschitz constant at most $1/2$ on
the box. By the center condition it sends the closed box into its
interior. Its unique fixed point is a regular lifted zero. Positive
inverse distances give a physical root. Two disjoint boxes cannot
represent the same root since the positive lift is unique.

#pagebreak()
= The converse and its limits

*Theorem (Lean).* For any proposed count $B: NN -> NN$ the following
two assertions are equivalent.

+ Every configuration of $N>=1$ distinct sites with nonzero real
  strengths has at most $B(N)$ isolated physical equilibria.
+ There is no valid certificate for $B(N)+1$ roots with $N$ distinct
  integer sites and nonzero integer strengths, for any $N>=1$.

One implication follows from soundness. To see the converse, select
$B(N)+1$ isolated equilibria in a counterexample.

1. Move one chosen site as in #raw("maxwell-splitting.typ"). This
   retains at least that many regular roots with the same strengths.
2. Regular roots persist under joint perturbation of sites and
   strengths. Multiply all parameters by an integer $m$ and round
   down. On dividing back by $m$ these data converge to the original
   parameters. For every sufficiently large $m$ the selected count,
   distinct sites and signs persist. Homogeneity transports regular
   roots to the integer system.
3. At each selected lifted root take the exact inverse derivative and
   center a real box there. At radius zero the correction and all
   derivative defects vanish. For sufficiently small positive radius
   the tests pass with strict margins, including positivity and pairwise
   separation. Approximate all entries by rationals simultaneously.

This is #raw("isolated_iff_certificate") in #raw("Witness.lean").
#raw("Witness/Basic.lean") gives the stand-alone statement
#raw("CertificateBound"). Certificate validation is decidable.
The proof gives no bit bound on the data needed to witness failure.
It does not decide whether a proposed bound holds.

== Reducing the cost of a successful check

The full test uses $(2D)^4$ vector probes per box. For small radii
#raw("Witness/Fast.lean") gives a sufficient test with just $2D$.
Evaluate the defect at the center with margin $1/4$ and allow at most
$1/4$ for variation. If $P_0,Q,M$ bound absolute position and site
coordinates, charges and matrix entries respectively, and
$delta=D r$, an upper bound on the variation in each output coordinate is
$
 D M (N Q+3) dot 4D dot 3 (2 P_0)^2 delta .
$
Here $P_0$ covers the probes too. The factor $3$ comes from telescoping
a cubic product. The five-site verification takes $P_0=8$, $Q=256$,
$M=4096$ and checks the estimate in exact arithmetic.
