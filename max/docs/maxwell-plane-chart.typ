#set document(title: "A direct annulus bound for equilibria in the site plane")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus averaging]
#let plan = link("maxwell-planar.typ")[the planar regularization note]
#let low = "https://lipn.univ-paris13.fr/~mustafa/ANR-ADDS/Papers/SpanningTreeAlgo-SOCG21.pdf#page=1"
#let signs = "https://arxiv.org/abs/math/0603256"
#let av = math.op("Avg")
#let ii = math.upright("i")

= A direct bound in the site plane

Identify the plane of the sites with $CC$. Use $n>=2$
distinct points $a_i$, allowing collinearity, and real
nonzero strengths $q_i$ of either sign. We count the
equilibria in this plane of the three-dimensional
Coulomb potential. No regularity or nonzero critical
value assumption is made.

Take $H>=log(n+2)$ and assume
$
  abs(a_i)<=2, quad abs(a_i-a_j)>=e^(-H) quad (i!=j),
             quad e^(-H)<=abs(q_i)<=1 .
$
Use a cyclic order in which every set
$
         {i:abs((z-a_i)(w-overline(a_i)))<=R},
                  quad z,w in CC, quad R>=0
$
has at most $kappa>=1$ crossings. A crossing is an
edge with just one endpoint in the set.

*Theorem.* The number of equilibria in the plane is at
most
$
                              exp(C kappa H) .                  quad (1)
$
The constant is absolute. This includes the local
complex multiplicities of the two planar equations
on the physical branches. Spatial multiplicity when
a third equation is imposed is a separate matter.

One can take $kappa=O(sqrt(n))$ for arbitrary planar
sites and bounded $kappa$ for sites on a fixed number
of bounded-degree rational carriers, as detailed on
page five. Thus at inverse polynomial margins the
first estimate is subexponential and the second is
polynomial. In particular the latter counts *all*
in-plane equilibria for the parabola
$a_i=t_i+ii t_i^2$, $t_i in [-1,1]$. The argument
uses the two factors of a planar squared distance to
rule out the small denominators before averaging.

#pagebreak()
= A chart for the two equations

Use complex variables $z,w$ with $w=overline(z)$
on the real plane. For the moment allow complex
strengths $b_i$ with
$
                 1/n<=abs(b_i/q_i)<=n .
$
As on page two of #plan the two equations are
$
      sum_i frac(b_i,(z-a_i)r_i)=0, quad
      sum_i frac(b_i,(w-overline(a_i))r_i)=0,                 quad (2) \
      r_i^2=(z-a_i)(w-overline(a_i))!=0.
$
Indeed the two coordinate derivatives are invertible
linear combinations of the derivatives in $z,w$.
The latter are $-1/2$ times the two sums. The derivative
normal to the plane vanishes at real points in it.

Fix a label $k$ and use
$
     s=1/(z-a_k), quad t=1/(w-overline(a_k)), quad
                               sigma_i=r_i/r_k, \
     A_i=1+(a_k-a_i)s, quad
     B_i=1+(overline(a_k)-overline(a_i))t .
$
The extended chart has $sigma_k=1$ and
$
 sigma_i^2=A_i B_i!=0, quad
 sum_i frac(b_i,A_i sigma_i)=0, quad
 sum_i frac(b_i,B_i sigma_i)=0 .                             quad (3)
$
For $s t!=0$ this gives exactly (2) up to simultaneous
sign reversal. Choose either original root at $k$
and recover all others by the ratios. The chart
allows $s=0$ or $t=0$ and we will count the extended
solutions too.

The coordinate changes preserve the local multiplicities
at all finite physical points. Every radical equation
here is locally solvable for its radical and the
two force rows were only rescaled by nonzero factors.

#pagebreak()
= Bounds on both families of factors

Write $E$ for a bound $exp(C H)$ with the absolute
constant increasing as needed. Normalize the factors by
$
 alpha_i=abs(A_i)/sqrt(1+abs(s)^2), quad
 beta_i=abs(B_i)/sqrt(1+abs(t)^2).
$
All are bounded above by an absolute constant. At most
one $alpha_i$ can be below $1/E$, since any two linear
forms $A_i,A_j$ on $(1,s)$ have determinant of modulus
at least $e^(-H)$ and bounded coefficients. The same
holds for the $beta_i$.

Put $u=min alpha_i$, $v=min beta_i$. Up to a factor
common to the row the term moduli in the first sum
of (3) are
$
                 abs(b_i) alpha_i^(-3/2) beta_i^(-1/2).
$
The term at a minimizing $alpha_i$ has modulus at
least $u^(-3/2)/E$. The sum of moduli of all other
terms is at most $E v^(-1/2)$. The second row gives
the opposite comparison with $u,v$ interchanged.
Thus
$
           u^(-3/2)<=E v^(-1/2), quad
           v^(-3/2)<=E u^(-1/2) .
$
Multiplication gives $u v>=1/E$. Hence all factors
in both families are at least $1/E$ in normalized
modulus. In particular $s,t$ are bounded by $E$ by
the two factors at $k$. We have proved
$
        1/E<=abs(A_i),abs(B_i),abs(sigma_i)<=E .              quad (4)
$
Equations (3) consequently give a compact set in
affine space at fixed strengths. This analytic set
is finite by the maximum principle on compact
irreducible components. The argument covers every
allowed strength and the bounds give properness also
over compact parameter sets.

#pagebreak()
= Multiplicity and sign averaging

Let
$
             Y=product_(i arrow.r j) frac(1+sigma_i/sigma_j,2)
$
over the directed cycle. The sum $S(b)$ of $abs(Y)^2$
over (3), counting multiplicities, is continuous in
the strengths and separately subharmonic. Indeed
the $n-1$ radical equations with $i!=k$ give local
holomorphic graphs. The other two equations have
isolated zeros in the two remaining variables.
Conservation of number in small neighborhoods gives
continuity by properness. Along a strength line the
finite projection is a cover away from isolated branch
values or intersections. This follows on normalizing
the reduced incidence, whose components have dimension
one by the equation count and finite fibers. On
separate branches multiplicities are locally constant
by conservation of number. Thus $S$ is subharmonic
also at the exceptional points by continuity.

A crude bound with multiplicities is $2^(n-1)(2n)^2$
by Bézout. Use the quadratic equations in (3) and
clear each row using all the corresponding linear
factors and all the radicals. All clearing factors
are units at the counted solutions.

As in #ann, independent uniform changes $b_i mapsto
epsilon_i b_i$ just permute the lifts across inputs
via $sigma_i mapsto epsilon_i epsilon_k sigma_i$.
The edge signs are independent up to their product
being one. Thus
$
 av_epsilon abs(Y(epsilon sigma))^2
  <=2^(1-n) product_(i arrow.r j) max(1,abs((A_i B_i)/(A_j B_j)))
  <=2^(1-n) exp(C kappa H).
$
For the last inequality integrate the crossing bound
on thresholds of $log abs(A_i B_i)$, whose range is
$O(H)$ by (4). For $s t!=0$ this is the crossing
bound on page one up to a common scale. It extends
to $s t=0$ by continuity, since a threshold set
can be defined with a strict gap at the finitely
many values.

#pagebreak()
= Counting physical points

The average of $S$ over all strength signs is at most
$exp(C kappa H)$ by the crude bound and page four.
Apply the pair comparison of #ann on relative annuli
of radii $1/n,n$, removing the sign averages one at a
time. At each step the value at multiplier one is at
most $1+4/(n+1)$ times the upper bound for the two-sign
mean throughout that annulus. The whole loss is at
most $e^4$. Hence $S(q)<=exp(C kappa H)$.

At a physical lift the ratios are positive and the
arithmetic-geometric mean gives
$
          Y>=product_(i arrow.r j) sqrt(sigma_i/sigma_j)=1 .
$
This proves (1). In particular possible degeneracy in
the transverse direction never enters the estimate.

== Crossing numbers

For arbitrary planar sites each threshold is given
by a real polynomial inequality of degree at most
four in the two real coordinates of a label. This
also covers the thresholds
$
      abs(a norm(p)^2-2p dot x+D)<=R
$
for arbitrary complex scalar coefficients $a,D$ and
complex vector $x$, writing $p$ for a real planar
site. Any $k$ tests induce $O(k^2)$ patterns by
the #link(signs)[polynomial sign bound]. By the
#link(low)[low-crossing matching theorem], as on
page four of #ann, an even set of $l$ labels admits
a perfect matching with $O(sqrt(l))$ crossings of
every threshold. Match representatives, carrying
one forward at an odd stage. Contract the pairs
and repeat. The geometric sum is $O(sqrt(n))$ for
the resulting tree. Traversing each edge twice
and shortcutting repeated vertices gives the cycle.

On a real rational parametrization of bounded degree
use parameter order. Clearing denominators gives a
bounded-degree univariate sign test, with bounded
crossings even at multiple roots. Concatenate the
orders on finitely many such parametrizations, placing
each site only once. This proves the claims on
page one.
