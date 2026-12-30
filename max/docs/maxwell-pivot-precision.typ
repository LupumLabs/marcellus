#set document(title: "Largest minors at exponential precision")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let cl = link("maxwell-folded-clusters.typ")[clusters of contacts]
#let EE = math.bb("E")

= Largest minors at exponential precision

Consider a holomorphic system linear in its
input parameters. Each column may use a
bounded number of square roots, with different
radicals in different columns. In the #pa
the density of the input enters to a fixed
power. When the perturbations have radius
$exp(-n)$ this alone costs an exponential.

Here we obtain polynomial dependence on the
*logarithm* of the inverse radius. We use
a sign bound uniform in position. No radial
bound is needed for the area estimate, though
a particular weight may need one to verify
the sign bound.

Two features allow small input disks.

+ We approximate entries of a matrix obtained
  by solving for a largest minor. Each entry
  is small, but the actual numerator and
  denominator used to define it may be
  arbitrarily small. We give relative
  approximations even with cancellation.
+ We split a Jacobian into rows of one
  approximation and individual error rows.
  An extra radical in an error row can be
  retained exactly. All the rows are derivatives of
  functions with small ranges on the set of
  interest. This suffices for the integral
  without estimating any derivative errors.

This is a paper result. It is an estimate of
an average. Passing to a prescribed input
requires a separate argument.

#pagebreak()
= The system

Fix positive integers $d,c$. Use $n>=1$
polynomials $Q_i$ of degree at most $c$ and
the graph
$
 cal(X)={ (x,r): x in CC^d, quad
                    r_i^2=Q_i (x)!=0 quad (1<=i<=n) } .
$
Use a $d$ by $N$ matrix $A$, $N>=d$. In each
column allow rational functions of $x$ and
at most $c$ radicals, of numerator and
denominator degrees at most $c$. Take any
open part $Omega$ of the graph where all
denominators are nonzero and $A$ has rank $d$.

For $H>=1$ take independent complex inputs
$
          b_j=b_j^0+epsilon_j z_j, quad
      epsilon_j>0, quad abs(b_j^0)<=e^H epsilon_j .
$
Assume $abs(z_j)<=1$ and plane densities at
most $D>=1$. In particular a uniform area
distribution in each disk suffices. Radii
may differ.

Take a nonnegative Borel weight $W$ on
$Omega$. To define its sign bound choose the
principal roots with argument in
$(-pi/2,pi/2]$ and use
$
                 sigma_i=r_i/sqrt(Q_i), quad 1<=i<=n.
$
Require
$
          sum_(sigma in {plus.minus 1}^n) sup_sigma W <= M,    quad (1)
$
with each supremum over all positions with
the specified signs in $Omega$. Use zero
for an empty set. This holds with $M=1$
for the indicator of the principal signs,
regardless of position and even if radical
moduli have no upper or lower bounds.

#pagebreak()
= The area bound

*Theorem.* Almost surely all solutions of
$A(x,r)b=0$ in $Omega$ are simple, and
$
   EE sum_"solutions" W <= C (n+N+H)^C D^d M .                 quad (2)
$
Here $C$ depends only on $c,d$. In particular
there is no dependence on the sizes of the
matrix coefficients or on lower bounds for
a chosen minor. This allows arbitrary nonzero
rescalings of columns inside the matrix, with
the rank hypothesis and (1) still required.

For example use any real sites $p_i$ spanning
$RR^3$ affinely, with no size or gap bounds.
Use the complex bilinear square
$
     Q_i=(x-p_i) dot (x-p_i), quad
                 A_i=frac(x-p_i,r_i^3)
$
for column $i$. At every $x$ the vectors
$x-p_i$ span $CC^3$ by differences, and all
columns are defined on the indicated graph.
Thus on *principal roots* the expected number
of complex equilibria is polynomial in $n,H$
for independent uniform area inputs, including
disks of radius $exp(-n^a)$ about any strengths
of modulus at most one for fixed $a$. There
is no location cutoff. This expectation by
itself does not count equilibria at the centers
of those disks.

The stronger uniformity in (1) than a pointwise
bound over signs is used below. We give two
verifications for cycles at the end.

#pagebreak()
= Polynomially many choices

We use $P$ for changing bounds
$C(n+N+H)^C$ as in (2). Fix a sign list
$sigma$. We need to select local formulas
by tests of bounded degree. A test can use
the real coordinates of $x$ and a bounded
number of radicals with the specified signs.
All fixed bounds here depend only on $c,d$.

First, at most $P$ polynomial tests of bounded
degree in real coordinates have at most $P$
realizable joint sign
lists. Lift to the list of all monomials up
to the degree bound, of fixed length $b$,
and use the hyperplane arrangement in $RR^b$.
Indeed a flat of equalities is determined by
at most $b$ independent ones. On each flat the
number of strict regions for $m$ hyperplanes
is at most $sum_(j=0)^b binom(m,j)$ by adding
one hyperplane at a time and counting the
regions it cuts on that hyperplane. Ignore
hyperplanes containing the flat.

To include the radicals one reduces to such
real polynomial tests. Real and
imaginary parts of any chosen square root
use signs and a fixed number of real square
roots of nonnegative expressions by the usual
formula. Clear positive denominators and
eliminate such square roots one at a time.
For a sign of $a+b sqrt(t)$ first separate
signs of $a,b$ and the case $t=0$, then compare
$a^2$ with $b^2 t$ when needed. All these
lists and degrees per test stay bounded.

#pagebreak()
= Comparable evaluations

Assume the graph nonempty. Let $b$ be the
dimension of the span of the polynomials
$Q_i$. It is bounded since $c,d$ are fixed.
At each position choose a basis from this
list maximizing
$
          frac(abs(det(Q_(j_1),...,Q_(j_b))),
                         product_k abs(Q_(j_k) (x))) ,         quad (3)
$
with determinant in fixed coordinates and
ties broken in order. For this basis expand
$
               Q_i=sum_j a_(i j) Q_j .
$
By comparing with one column replaced in
(3), each $abs(a_(i j) Q_j (x))<=abs(Q_i (x))$.
Choose a largest such term. Then
$
           1<=abs(z)<=b, quad z=frac(Q_i (x),a_(i j) Q_j (x)) .
$
Partition this fixed annulus into finitely
many pieces of relative radius below $1/4$,
each with center $z_0$. Retain the basis
radicals exactly. Use
$
            r_i=r_j sqrt(a_(i j)) sqrt(z),
$
with either choice of the first root fixed
and the second branch chosen to give equality.
For the latter use the Taylor branch at
$z_0$ with the appropriate sign.

All choices for all $i$ need at most $P$
joint lists by page four. Indeed all the
comparisons use bounded degree and at most
a bounded number of radicals per test, and
there are at most $n^b$ candidate bases.
One can use boxes for the annulus pieces.
The branch is determined by the sign of the
real part of the required root divided by a
fixed root at $z_0$, since $abs(z/z_0-1)<1/4$.

#pagebreak()
= Relative approximation

With these choices, a polynomial $f$ of
bounded degree in $x$ and a bounded number
of radicals has a rational approximation
$F$ in $x$ and the basis radicals with
$
              abs(F-f)<=lambda abs(f), quad 0<lambda<1/2,      quad (4)
$
of degrees $O(1+log(1/lambda))$. The formula
can be chosen by a bounded number of further
tests as on page four independently of $lambda$.
The rational denominator is nonzero throughout
the part where the formula is used.

For an individual $r_i$ use the representation
on page five and truncate the series for
$sqrt(z)$ in $(z-z_0)/z_0$ at degree
$O(1+log(1/lambda))$. The binomial series gives
(4). Keep the basis radicals exact.

Proceed by induction on the number of
radicals outside the basis. Write
$
         f=a+b r_i, quad g=a-b r_i
$
by using $r_i^2=Q_i$ to reduce the powers.
If $abs(f)>=abs(g)$, then
$
           abs(a), abs(b r_i)<=abs(f) .
$
Approximate each of $a,b,r_i$ to relative
error $lambda/20$ by induction and the
individual approximation. The direct sum of
the first approximation and the product of
the last two gives (4), also at $f=0$.

#pagebreak()
= Cancellation and selection

If $abs(f)<abs(g)$, form
$
                     f=frac(a^2-b^2 Q_i,g) .
$
The numerator uses one fewer radical. For
the denominator the direct approximation of
the preceding page works with the opposite
sign since $abs(g)>abs(f)$. Approximating both
numerator and denominator to relative error
$lambda/10$ suffices for (4), and the latter
approximation is nonzero. This proves the
induction, whose depth and intermediate
polynomial degrees before approximation are
bounded. In particular the tests use the
*exact* expressions of bounded degree.
By division, (4) holds also for a rational
function on its domain, decreasing the
internal tolerance by another constant.

Now absorb $epsilon_j$ in column $j$ and
write $b$ for the new inputs of centers
$beta_j=b_j^0/epsilon_j$. Thus $abs(beta_j)<=e^H$
and $abs(b_j-beta_j)<=1$. Select columns $J$
of a largest absolute $d$ by $d$ determinant
of the rescaled matrix, breaking ties in a
fixed order. On this part put
$
            C=A_J^(-1) A_(J^c), quad b_J=-C b_(J^c) .
$
We continue to denote the rescaled matrix
by $A$. Each entry of $C$ has modulus at
most one by Cramer's rule, and is a rational
function of bounded degrees using at most
$(d+1)c$ radicals.

Use (4) on the entries with
$
                   lambda=e^(-H)/(10N) .
$
There are at most $P$ simultaneous choices
of the approximants for each fixed $J$ and
signs, by page four. The rational formulas
have degrees at most $P$.

#pagebreak()
= Area on a branch

Fix the inputs $b'$ on $J^c$. On the open
set where the pivot is invertible use the
holomorphic map
$
                         B=-C b' .
$
Almost every target $b_J$ is a regular value
by Sard's theorem on a countable atlas.
At a solution, nonsingularity of the derivative
of $B$ is equivalent to simplicity of the
original equations by multiplying by $A_J$.
This proves the almost sure assertion by
Fubini and the finite list of pivots.

Restrict to a Borel part as above with a
chosen pivot, signs, basis and list of
approximants. Also impose
$
                 abs(B_i-beta_(J_i))<=1, quad 1<=i<=d ,
$
indexing the pivots in order. The conditional
expected number there is at most
$
                  D^d integral abs(det partial B)^2 dif x .   quad (5)
$
Here $partial$ denotes the complex Jacobian
in the position coordinates, and the integral
is on this part with volume pulled back from
position. This is the area formula, or one
can partition the regular set into countably
many Borel pieces of injectivity and sum the
ordinary changes of variables.

We claim the integral is at most $P$, despite
the number of radicals in $B$. Write $F$ for
the matrix of rational approximants and put
$
              B^*=-F b', quad E_(i j)=(F_(i j)-C_(i j))b'_j .
$
Then $B_i=B_i^*+sum_j E_(i j)$. On this part
$
             abs(E_(i j))<=1/(5N), quad
                  abs(B_i^*-beta_(J_i))<=2 .                  quad (6)
$

#pagebreak()
= Taking the rows separately

The last decomposition uses holomorphic
formulas locally at every point of the part,
with the chosen rational functions fixed.
It is an identity in a neighborhood even if
the selection rule changes there. Expand
$det partial B$ by rows with each row taken
from $B_i^*$ or an individual $E_(i j)$.
There are at most $(N+1)^d$ terms. By
Cauchy–Schwarz it suffices to bound the
integral of the squared modulus of each
term by $P$.

Each term is the Jacobian determinant of
a map with values in a product of disks of
radius two by (6). The centers need not be
bounded. This map is rational of degrees
at most $P$ on a graph retaining the basis and
only a bounded number of other radicals.
Indeed each $B_i^*$ uses only the basis besides
$x$, and each chosen error adds only a bounded
number of radicals. Taking a common denominator
for $N$ terms still costs polynomial degree.

Forgetting the other radicals is injective
on the part in question by the signs,
and preserves the local position coordinates.
At a regular point the equations prescribing
a target on the smaller graph have an isolated
solution. Clearing the nonzero denominators
preserves isolation and the radical equations
have bounded degrees in a bounded number of
variables. Bézout therefore gives at most $P$
such points for each target. The area formula
bounds the integral by $P$ as claimed.

Multiply (5) by the supremum of the weight
for these signs. All bounds are uniform in
$b'$. For each sign list sum over the at most
$P$ choices of pivot, basis and formulas,
then use (1). This proves (2).

#pagebreak()
= A cycle

Suppose $n>=3$ and the $Q_i$ at each position
are evaluations of a polynomial $Q$ of fixed
degree at distinct ordered real nodes $T_i$
in $[-1,1]$. Include the degree in the constants.
Use the increasing cycle including the return
edge and put
$
              Y=product_(i arrow.r j)
                                abs((1+r_i/r_j)/2) .
$
For $L>=1$, $J>=0$ consider a weight
$
 W<=bold(1)_(Y>=exp(-J))
    bold(1)_(max_i abs(Q_i)<=e^L min_i abs(Q_i)) .
$
We will give bounds in (1). Of course they
scale with the upper bound on $W$.

Set $K=100 n^3$. Subdivide the annuli
$
   2^l <= abs(z)<2^(l+1), quad l in ZZ ,
$
meeting $[e^(-L),e^L]$ in modulus, dividing
radial interval and argument interval
$(-pi,pi]$ into $K$ equal parts each. Specify
one such small sector for each $Q_i/Q_1$ and
impose the displayed range of the moduli.
Specify also the sign of each
$
               frac(sqrt(Q_i),sqrt(Q_1) sqrt(Q_i/Q_1))
$
on principal roots. Use half-open parts.
These conditions give at most $(n+L)^C$
nonempty cells by the sign count on page
four applied to these polynomially many
tests in $n+L$. For the angles use the rays
bounding the sectors, clearing denominators
with conjugates. For (1) we can sum the
separate bounds over cells.

#pagebreak()
= A mean square estimate

Take a representative position for a nonempty
cell. The chosen ratios $r_i/r_1$ for fixed
signs change there by a factor $1+O(n^(-3))$
over the whole cell. Thus on an edge with
unsigned ratio $z$ at the representative
using the specified roots, the two choices
of factor are bounded on the cell by
$
              abs(1 plus.minus z)/2+C n^(-3) abs(z) .
$
The mean square of these bounds for the two
signs is at most
$
               (1+C' n^(-3)) (1+abs(z)^2)/4 .
$
Average the product over independent edge
signs and then condition on product one,
costing at most two. These conditioned choices
correspond to the sign lists modulo simultaneous
negation, uniformly distributed. The sum over
all sign lists of the suprema on this cell
of $Y^2$ is therefore at most
$
              C product_(i arrow.r j) max(1,abs(Q_i/Q_j))
                          <=exp(C L).
$
Indeed the powers of two cancel up to a constant,
and the variation of $log abs(Q)$ on the list
is $O(L)$ by the range of the moduli and bounded
crossings of modulus thresholds. A constant
modulus costs nothing.

Multiplying by $exp(2J)$ thus suffices per
cell, since a sign list with positive weight
somewhere has supremum of $Y^2$ at least
$exp(-2J)$ there. By page ten one may take
$
                  M=(n+L)^C exp(C L+2J) .
$

#pagebreak()
= A larger threshold

Suppose also the node gaps are at least
$n^(-A)$ for fixed $A>=1$. With constants
depending also on $A$ one may take per cell
$
 M_"cell"=2^(C sqrt(n) log n)
         sum_(0<=j<=C(1+(L+J)/(log n))) binom(n,j).             quad (7)
$
Use $M=(n+L)^C M_"cell"$ in (1).
This is the large-threshold estimate of
pages twenty-two and twenty-three of #cl,
made simultaneous in a cell.

Indeed factor $Q$ at the representative into
linear factors and a nonzero constant. For
each complex zero omit the edges incident
to a closest node, and omit the return edge.
For a zero of modulus at most two, the linear
distances on the remaining nodes are between
$n^(-A)/2$ and three. Their logarithms have
variation $O(log n)$ since the distances first
decrease and then increase. For larger zeros
the ratio of extreme distances is bounded.
Along the ordered path the argument of a
linear factor changes by at most $pi$ in
total, with a possible jump for a real zero.

Hence except on $O(sqrt(n) log n)$ edges,
$
                     abs(Q_i/Q_j-1)<=C/sqrt(n).
$
On each remaining edge fix the relative sign
giving the smaller cycle factor at the
representative. Its factor is $O(1/sqrt(n))$
throughout the cell by the ratio estimate.
The product on any subset of other edges
is at most $exp(C L)$ by the same variation
bound as on page eleven, now at the actual
position. Thus at most $O(1+(L+J)/(log n))$
of the small choices are possible for large
$n$. Listing one initial sign, these choices
and the signs on omitted and exceptional edges gives (7), increasing
the constant for bounded $n$.

#pagebreak()
= Range of the estimate

For instance let $d=3$, $N=O(n)$ and use the
quartic
$
          Q(T)=T^4+(1-2Y)T^2-2X T+D
$
at the ordered nodes of page twelve. Here $Y,D$
denote coordinates, distinct from the cycle
product and the density bound. For input strengths
$q'_T$ take the three equations
$
              sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .
$
One may vary independent multipliers of the
given strengths, one per reflected level,
and add independent changes on individual
labels times any common nonzero scalar.
These are columns using at most two radicals.
The latter columns give rank three by the
Vandermonde determinant, even if the scalar
is arbitrarily small.

For complex input disks of radius $exp(-C n)$
about one for the multipliers and about zero
for the additive variables, restrict to
$
           min_T abs(Q(T))>=exp(-C n) max_T abs(Q(T))
$
and cycle product at least $exp(-C n)$.
By (7) and (2) the expected count for uniform
area distributions is
$
                      exp(O(frac(n log log n,log n))) .
$
Indeed $H,J,L$ can all be taken $O(n)$, and
$sum_(j<=b) binom(n,j)<=(e n/b)^b$ for
$1<=b<=n$ by the binomial theorem.

If only the precision of the inputs needs
a larger power of $n$ in the exponent,
use that larger power for $H$ in the system
and approximation estimates but keep the
actual smaller range $L$ for pages ten
through twelve. The sector sizes do not depend
on $H$. The sign bound and hence the same
asymptotic count persist. This application of (2) with
(7) counts only positions in the chosen support.
