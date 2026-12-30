#set document(title: "Arbitrary refinement trees on one positive Coulomb family")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus bound]
#let cuts = link("maxwell-tilted-cuts.typ")[tilted cuts]
#let money = link("maxwell-resolution.typ")[mass estimate]
#let first = link("maxwell-branching.typ")[one-doubling construction]
#let pos = link("../proofs/Max/Hypotheses/PolyMax/Cluster.lean")[positive interpolation]
#let TT = math.cal("T")
#let cyl = math.cal("C")
#let diag = math.op("diag")

= Arbitrary trees with positive charges

The #first exhibits long chains with high equal-share costs.
It uses pairs of very large opposite charges. Here the sites
lie on one fixed rational curve, all charges are positive and
the total equilibrium count is polynomial by known estimates.

With $n$ distinct sites $p_i in RR^3$ write $d_i=norm(x-p_i)$,
$d=min_i d_i$ and, off the sites,
$
 F=sum_i q_i (x-p_i)/d_i^3, quad S=sum_i abs(q_i)/d_i^3, quad
 f=frac(norm(F),d S).
$
Put $tau_j=2^(-2^j)$. Retain a component of $U_j={x:f(x)<tau_j}$
if it meets the set where $f<=tau_j/16$. These are exactly the
components in the #money. Each retained component at a finer
level has a unique retained parent.

*Theorem.* For every sufficiently large $m$, put $n=2m+4$.
There is a fixed set of $n$ sites for which the following holds.
Take any ordered rooted tree $TT$ with $m$ leaves and at least
two children per internal node. Give each internal node $A$ an
integer split level $j_A$ in
$
 j_0=16+ceil(4log_2 n) <= j_A <=
       500n^2-ceil(log_2 n)-10,                             quad (1)
$
strictly increasing down each path. Some choice of positive
strengths realizes this tree inside a single component of $U_(j_0)$.

More precisely, that component contains exactly $m$ equilibria,
one per leaf in axial order. Through level $1+max_A j_A$, every
retained descendant contains an equilibrium. The children of $A$
separate in the step from $j_A$ to $j_A+1$. Between scheduled
splits the corresponding component has just one retained child.
Thus suppressing the intervening single-child edges recovers $TT$.
There can be other components outside the starting one.

#pagebreak()
= Uniform geometry and consequences

All inputs in the theorem can be taken integral with entries at most
$2^(2^(500n^2))$ in absolute value. Every equilibrium is regular.
After common dilation back to the unit sphere the sites are rational,
with individual denominators polynomial in $n$. They lie on the
same curve for every $m$. No four are coplanar. The ratio of largest
to smallest strength is $O(n)$.

Consequently every four-column test in the #ann has least singular
value at least $n^(-C)$ for one absolute $C$. Indeed four distinct
sites give independent columns $(1,p_i,norm(p_i)^2)$ by affine
independence. With the infinity column $(0,0,1)$ use that no three
sites are collinear. Nonzero minors of these fixed orders have
inverse polynomial lower bounds by the rational denominators.

In particular the #cuts give a polynomial count over the *whole*
space. In parameter order on the curve, each complex squared-distance
sublevel test has boundedly many crossings by clearing denominators.
There are no exceptional quartets at a sufficiently large logarithmic
margin parameter. For a common complex null point $x_0$ of three
sites, the imaginary part of the fourth squared distance is twice
the circumradius times the signed height above their plane, up to
sign. Both factors have inverse polynomial lower bounds by the same
margins. We normalize the maximum strength to one for this application.

== What the tree alone can tell us

A comb gives a branch of cost $(m-1)log 2$ under equal sharing,
even with the inner retention test. One may leave $n$ intervening
levels between each pair of splits. Suppose a rule assigning
positive shares of sum at most one sees the ordered retained tree
in the chosen component through just $n$ levels beyond the current
split. It may know $n,m$ and the entire schedule of split times.
After each allocation continue the child of smaller share. The next
split is still outside the visible tree. The resulting tree is
realized by the theorem, and the final cost is again at least
$(m-1)log 2$. This argument concerns rules using only that tree
information. Geometry or quantitative field data can distinguish
branches which the visible tree treats alike.

#pagebreak()
= Fixed sites on a rational curve

Write $b=m+2$. Use the unit circle parametrization
$
 z(t)=(1-t^2)/(1+t^2), quad s(t)=2t/(1+t^2), \
 w(z)=frac((1-u^2,2u),1+u^2), quad u=z/1000, quad
 p(t)=(s(t) w(z(t)), z(t)).
$
Choose positive rational $t_a$ for $1<=a<=b$ so the numbers
$z_a=z(t_a)$ satisfy
$
  abs(z_a-x_a)<=b^(-12), quad
  x_a=cos theta_a, quad theta_a=(2a-1)pi/(2b).
$
At each height use both $p(t_a)$ and $p(-t_a)$. Hence equal
strengths in a pair give zero transverse field on the axis. The
line of each pair is very close to horizontal first-axis direction.

One can avoid all coplanar fours while using rational parameters
of numerator and denominator $b^(O(1))$. For two whole pairs the
lines at distinct heights have different directions by the formula
for $w$. In the other cases there is a height used once. Fix all
other heights at distinct admissible values. The three other points
determine a plane since they are distinct points of a sphere.
The curve is contained in no plane. Indeed any such plane would
contain both horizontal directions at different heights and would
therefore have to be horizontal, which is impossible. A rational
identity on any open subinterval would hold on the whole curve.

Thus each four-point determinant has a nonzero polynomial numerator
of bounded degree in the parameters. Their product has degree
$O(b^4)$. Intervals of length $b^(-14)$ about $tan(theta_a/2)$
are admissible and disjoint for large $b$, by the formula for $z$
and the spacing of the angles. Use grids of mesh $b^(-21)$ in
these intervals. The product cannot vanish on the entire grid,
by univariate interpolation one variable at a time. This fixes the
sites independently of the tree.

#pagebreak()
= A positive integration rule with room to vary

Use $I(P)=frac(1,2) integral_(-1)^1 P(x) dif x$. First integrate polynomials
of degree below $b$ by their values at the $x_a$. The cosine
functions $cos(j theta)$, $0<=j<b$, are mutually orthogonal on
the $b$ sampled angles, with squared lengths $b$ for $j=0$ and
$b/2$ otherwise. This follows by summing a geometric progression.
Also
$
 I(cos(j arccos x))=cases(
  0 & "for odd" j, 1/(1-j^2) & "for even" j)
$
by substitution. Inverting the cosine expansion gives weights
$
 W_a=1/b (1-2 sum_(l=1)^floor((b-1)/2)
                      frac(cos(2l theta_a),4l^2-1)).
$
The sum of $2/(4l^2-1)$ telescopes, so
$1/b^2 <= W_a <= 2/b$.

If $M=max_a abs(P(x_a))$, the cosine coefficients of $P(cos theta)$
are at most $2M$ in absolute value. Thus on $[-1,1]$,
$
     norm(P)_infinity<=2b M, quad norm(P')_infinity<=2b^3 M
$
using $abs(sin(j theta))<=j abs(sin theta)$. In particular
$max_a abs(P(x_a)-P(z_a))<=2b^(-9)M$. This gives
$M<=2max_a abs(P(z_a))$. Apply the difference bound to the
cardinal polynomials at the $z_a$, those with value one at one
sample and zero at the rest. The integration weights at the $z_a$
differ from $W_a$ by at most $4b^(-9)$, since the $W_a$ are
positive and sum to one.

For Legendre polynomials $P_j$ normalized at one, let
$V_(j a)=P_j (z_a)$ for $0<=j<b$. This is invertible by interpolation.
A cardinal polynomial at the perturbed nodes has supremum at most
$4b$, so its $j$th Legendre coefficient has modulus at most
$4b(2j+1)$ by orthogonality and $abs(P_j)<=1$. These are the rows
of $V^(-1)$. Its maximum absolute row sum is at most $4b^3$.

#pagebreak()
= Prescribing an axial factor

Take arbitrary real numbers $s_l$ with $abs(s_l)<=b^(-40)$,
$1<=l<=m$. Set
$
 h(t)=product_l (t-s_l), quad g(t)=t h(t), quad lambda=b^(-12).
$
Give each member of pair $a$ strength $w_a/2$. On the axis the
negative axial field is
$
  phi(t)=sum_a w_a phi_a (t), quad
  phi_a (t)=frac(z_a-t,(1-2t z_a+t^2)^(3/2))
      =sum_(j>=0)(j+1)P_(j+1)(z_a)t^j .
$
The series is the differentiated
#link("https://dlmf.nist.gov/18.12.E11")[Legendre generating function].
We solve for total mass one and remainder $lambda h$ on division
of $phi$ by $g$. This gives a quantitative form of #pos suited to
arbitrarily close roots.

If all $s_l=0$, the remainder rows are just the Taylor coefficients
of orders zero through $m$. Along with the mass row the matrix is
$V$ with rows scaled up by factors $1,1,2,...,m+1$. Its inverse
still has maximum absolute row sum at most $4b^3$. The data with
mass one and zero remainder give the positive integration weights
by Legendre orthogonality.

For general $s_l$ the quotient of $phi_a$ is
$
 B_a (t)=frac(1,2pi "i") integral_(abs(z)=1-1/b)
                  frac(phi_a (z),g(z)(z-t)) dif z .
$
Indeed $phi_a-g B_a$ is a polynomial of degree at most $m$ by the
Cauchy formula and the divided difference $(g(z)-g(t))/(z-t)$.
On this contour $abs(g(z))>=1/8$ for large $b$, while the series
bounds $abs(phi_a (z))$ by $b^2$. Thus $abs(B_a (t))=O(b^2)$ on
$abs(t)<=1/2$. Each coefficient through order $m$ is also $O(b^2)$
by expanding the integral, since $(1-1/b)^(-m-1)$ stays bounded.

#pagebreak()
= Uniform bounds on the transverse derivative

The sum of absolute coefficients of $g-t^(m+1)$ is at most
$(1+b^(-40))^m-1=O(b^(-39))$. Hence the remainder rows differ
from the Taylor rows by $O(b^(-37))$ per entry. The perturbed
matrix has inverse row sum at most $8b^3$ by the geometric series.
The coefficients of $lambda h$ have modulus at most $2lambda$.
Applying the inverse to the error at the integration weights now
gives positive weights $w_a$ within $O(b^(-9))$ of $W_a$, uniformly
in all the spacings. In particular
$
  phi(t)=h(t)(lambda+t B(t)), quad B=sum_a w_a B_a, quad
     abs(t B(t))<=lambda/100 quad (abs(t)<=r=b^(-24)).
                                                               quad (2)
$

Write a point as $(y,t)$ with $y in RR^2$. Write $F_0$ for this
symmetric field. Its transverse derivative at zero is
$
       A=I_2-3 sum_a w_a (1-z_a^2) w(z_a) w(z_a)^top .
$
The directions differ from $(1,0)$ by at most $1/400$ and
$sum_a w_a (1-z_a^2)=2/3+O(b^(-8))$ by the integration rule.
Thus $norm(A-diag(-1,1))<1/20$ for large $b$. Both transverse
singular values are between $0.95$ and $1.05$.

Use the cylinder $cyl={norm(y)<=r,abs(t)<=r}$. The fields extend
holomorphically to its complex version with absolute bounds for
derivatives through order two. Indeed the sites are unit vectors,
the mass is one and the squared distances are uniformly close to
one there. The transverse derivative of the first two components
is within $1/100$ of $A$ throughout. The transverse derivative of
the last component is at most $1/100$, since it vanishes on the
axis by symmetry. These estimates give, for real points,
$
  0.9 norm(y)<=norm((F_0)_perp (y,t))<=1.1 norm(y), quad
  abs((F_0)_3 (y,t)+phi(t))<=0.01 norm(y).                    quad (3)
$

#pagebreak()
= Products that prescribe the split levels

Put $L_A=2^(j_A)$ at each internal node, $U=max_A L_A$ and
let $m_A$ count leaves below $A$. Start with a virtual parent of
the root carrying $e=D=0$. At node $A$ with parent $P$ put
$
   e_A=e_P+ceil(frac(3L_A/2-D_P,m_A)), quad
   D_A=D_P+m_A (e_A-e_P), quad rho_A=2^(-e_A).
$
Then $3 L_A/2<=D_A<3 L_A/2+m_A$. By (1), $L_A>=2^16 n^4$
and $L_A>=2 L_P$ for actual parents. Hence $e_A-e_P>=L_A/(2n)$.
Also $e_A<=D_A<=2U$.

At each internal node give its children successive digits starting
with zero. For a leaf $l$ let $s_l$ be the sum, along its path, of
each digit times the corresponding $rho_A$. The tail after node
$A$ is less than $rho_A/100$ by the exponent gaps. Thus the $s_l$
are in $[0,b^(-40)]$ and in the prescribed order, with consecutive
gaps at least $2^(-2U)/2$. For an internal node $A$ let $I_A$ be
the interval spanned by its leaves.

*Product estimates.* On $I_A$ and in each of the gaps between
successive children, respectively, we have
$
    abs(h(t))<= (2n)^m 2^(-D_A) quad (t in I_A), \
    abs(h(t))>= 4^(-m) 2^(-D_A) quad ("at the gap midpoint").  quad (4)
$
For a leaf outside $A$ use the divergence node $B$ and compare its
distance to any $t in I_A$ with $rho_B$. It is between $rho_B/2$
and $2n rho_B$. For leaves inside $A$ use $rho_A$ for the upper
comparison and $rho_A/4$ as a lower bound at the midpoint.
The exponent in the product sums to $D_A$ since each increment
$e_B-e_P$ on the path is used by exactly $m_B$ factors.

#pagebreak()
= An integer grid of globally regular strengths

We need freedom to change the strengths independently. Here is
a degree bound for the excluded set on our fixed sites. Write
$v_i=x-p_i$, $Q_i=v_i dot v_i$ and $r_i^2=Q_i!=0$.
Use $mu_i=q_i/r_i^3$ in the force equation, so
$
             sum_i mu_i p_i=x T, quad sum_i mu_i=T.
$
By affine independence of the first four sites, solve for the first
four $mu_i$ as polynomials of degree at most two in the $n$
variables $(x,T,mu_5,...,mu_n)$. A singular equilibrium requires
$
  Delta=(product_i Q_i^3)
       det(sum_i mu_i (I_3-3 v_i v_i^top /Q_i))=0 .
$
This is a nonzero polynomial of degree at most $6n+6$.
Use the midpoint of sites one and two with $mu_1=mu_2=1$ and
the others zero. The three eigenvalues there are $-4,2,2$.

Pull back all monomials in the $q_i$ of degree at most $D=2^(8n)$
by $q_i=mu_i r_i^3$. Reducing squares of the $r_i$ leaves at
most $2^n$ square-free radical factors with coefficients of degree
at most $5D$ in the $n$ variables. Reduce these coefficients modulo
$Delta$ by a graded monomial order. No degree increases. The space
of reduced expressions has dimension at most
$
 2^n (6n+6) binom(5D+n-1,n-1) < binom(D+n,n).
$
Indeed each standard monomial must fall short in at least one
exponent of the leading monomial. Fix such an exponent and count
monomials in the other $n-1$ variables. For the strict inequality
use $5D+n<=6D$ and $D>2^n (6n+6)n 6^(n-1)$.

Linear dependence supplies a nonzero polynomial in strengths
vanishing at every singular input, even allowing other radical
signs. This argument uses no margin on the determinant at a root.

#pagebreak()
= Preserving the marked roots after rounding

Change each individual strength by less than
$epsilon=2^(-16n U)$, choosing a multiple of $2^(-40n U)$.
There are more than $D$ choices per entry, so the preceding
polynomial can be avoided. Positivity and the ratio bound persist.
Multiplying strengths by $2^(40n U)$ and independently clearing
the site denominators gives the required integer data by (1).
The site dilation costs $O(n log n)$ bits and is fixed before
the tree is chosen. We continue to work before both scalings.

Write $F$ for the perturbed field. On the complex cylinder its
difference from $F_0$ in value and derivative is at most $C n epsilon$.
For each $abs(t)<=r$ there is a unique transverse zero $y(t)$
of $F_perp$ with $norm(y)<=r$. Indeed
$
                     y mapsto y-A^(-1) F_perp (y,t)
$
is a contraction of constant below $1/4$ and moves zero by at most
$C n epsilon$. Iteration converges uniformly, giving a holomorphic
$y(t)$ in the disk, real on the real interval, of norm at most
$C' n epsilon$. The remaining scalar function $-F_3 (y(t),t)$
differs from $phi(t)$ by at most $C'' n epsilon$.

On $abs(t)=r$, (2) gives $abs(phi)>=lambda (r/2)^m/2$.
Thus Rouché's theorem gives exactly $m$ zeros, counted with
multiplicity. They are real. At each $s_l plus.minus 2^(-3U)$
all the factors of $h$ have modulus at least $2^(-3U)$,
so the sign of $phi$ is preserved. The endpoints for each leaf
have opposite signs, and the intervals are disjoint. This gives
one root per interval. There are no other zeros in the cylinder.

Throughout the real cylinder $0.99<=d S<=1.01$ by the mass and
distance estimates. On its boundary (2) and (3) give
$f>=lambda (r/2)^m/4>tau_(j_0)$ for large $n$. Thus a connected
component meeting the interior cannot leave it at any level in
the stated range.

#pagebreak()
= Connectivity and retention

In the cylinder write $x_l$ for the equilibrium near $s_l$.
The straight segment from $x_l$ to $(0,s_l)$ has $f<=C 2^(-3U)$
by the derivative bound and the location just proved.
This is below every threshold under consideration, the smallest
of which is $2^(-2U)$.

On the axis above $I_A$, (2) and (4) give
$
    f<=2 (2n)^m 2^(-D_A)+C n epsilon < 2^(-L_A).
$
On the entire transverse disk through any child-gap midpoint
of $A$, (2) through (4) give
$
   f>=lambda 4^(-m) 2^(-D_A)/4-C n epsilon > 2^(-2L_A).
$
Indeed a small field forces small $y$ by (3), so its third
component cannot mask a large axial value. Both strict inequalities
use $D_A=3L_A/2+O(n)$ and $L_A>=2^16 n^4$. Hence all roots
of a node are connected until its split, and separated by children
thereafter. Crossing from one child to another would require
crossing the midpoint disk by continuity of the axial projection.

Finally fix any $tau=tau_j$ in the range. A point in the cylinder
with $f<=tau/16$ satisfies
$
              norm(y)<=tau/10, quad abs(phi(t))<=tau/10
$
by (3) and $n epsilon=o(tau)$. Straight motion to the axis stays
below $tau$ by the same estimates. At a nonroot of $h$ move
along the axis toward an adjacent root of $h$ in a direction
in which $abs(h)$ never increases. Between two roots this follows
from concavity of $log abs(h)$, and outside the extreme roots
each factor decreases toward the nearest one. By (2) the absolute
axial field before rounding grows by a factor of at most two
on this path. The rounded field still stays below threshold.
At its endpoint use the first segment in reverse to reach $x_l$.

Every retained component inside the cylinder therefore contains a
marked root. This proves the theorem, including the assertion on
the full retained tree down to the last scheduled refinement.
