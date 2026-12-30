#set document(title: "Counting Coulomb equilibria over one real parameter")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.76em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let dks(page, label) = link("https://arxiv.org/pdf/1103.4561#page="+str(page))[#label]
#let kps(page, label) = link("https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page="+str(page))[#label]
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let ar = "maxwell-arithmetic.typ"
#let hp = math.op("ht")
#let deg = math.op("deg")
#let proj = math.bb("P")
#let grad = math.nabla
#let card = math.op("card")
#let cost = math.op("≲")

= Counting equilibria over one real parameter

Let $p_(i)(t) in RR^3$ and $q_(i)(t) in RR$ for $1 <= i <= n$ have
rational polynomial entries of degree at most $d$. Assume a common
positive denominator and all integer coefficients after clearing it
are bounded in absolute value by $exp(H)$, with $H >= 1$. Let
$M(t)$ count the isolated zeros away from the sites of
$
 F_(t)(x) = sum_i (q_(i)(t) (x-p_(i)(t)))/norm(x-p_(i)(t))^3 .
$
Write $A=2^n$, and use $u cost v$ for $u <= C (1+n+d)^C v$
with an absolute $C$. Logarithms are natural unless marked.

*Theorem.* Uniformly for *every real* $t$, including transcendental
parameters, we have
$
 M(t) cost A^(9/10) H^(3/10).
$
With the quadratic component estimate in
#link(ar)[Arithmetic complexity and isolated Coulomb equilibria, (11)],
this improves to
$
 M(t) cost A^(6/7) H^(2/7).
$
Thus a common real parameter can carry unlimited precision.
For example, the second bound has exponential base at most
$2^(6/7)$ when $d,H$ grow subexponentially. The coefficients of the
family still matter.

The roots counted may be singular. No genericity of the given
family, transversality of its bifurcations, or total charge condition
is required. We use simple folds only in an auxiliary problem.
Both bounds here are paper results. The first uses the checked
#link(base+"Conditioned/Components.lean")[cubic component estimate].
The last section gives a limitation of extension to more parameters.

#pagebreak()
= Why local counts can be transferred

If the count is large at $t$, sample on either side at rational
parameters with $O(L)$ bits. Large counts there cost arithmetic
height. Otherwise many changes of count must occur in a short
interval on each side. An integer polynomial of controlled height
pays for close pairs of *distinct* parameter values. We will count
these pairs with multiplicity. If too much weight lands on $t$
itself, it forces $t$ to be algebraic of low arithmetic complexity.

== The compact zero set

First work on any open interval where the sites are distinct and
all charges active. Suppress $t$ and put
$
 d_i=norm(x-p_i), quad v_i=1/d_i, quad
 S=sum_i abs(q_i)v_i^3, quad R=sum_i v_i^2, quad
 G=R norm(F)^2/S^2 .
$
Use the one-point compactification $bb(S)^3$ of physical space.
At a site $G$ extends continuously by 1, by taking the leading
terms of the three factors. This holds locally uniformly in the
parameter. Near infinity put $x=u/norm(u)^2$ and
$
 b_i=(1-2p_i dot u+norm(p_i)^2 norm(u)^2)^(-1/2),
 quad B=sum_i q_i b_i^3, quad C=sum_i q_i b_i^3 p_i .
$
Then $v_i=norm(u)b_i$ and
$
 G=(sum_i b_i^2) (B^2-2B u dot C+norm(u)^2 norm(C)^2)
   /(sum_i abs(q_i)b_i^3)^2 .
$
In particular $G$ is analytic at infinity, including for neutral data.
Write $c(t)$ for the number of components of $ {G_t=0}$ on the
sphere. Each isolated equilibrium gives a component. At most one
component has no physical representative.

#pagebreak()
= Two estimates used in the transfer

Fix $k=3$ or $k=2$. We use the bound
$
 m(tau) cost (1+log(1/tau))^k
$
for $0<tau<=1$, where $m(tau)$ counts the components of
$ {norm(F)<tau (min_i d_i) S}$ containing equilibria, on punctured
physical space. For $k=3$ see
#link(base+"Conditioned/Components.lean")[Conditioned.component_encard]
and the #link(base+"Conditioned/Components/Patch.lean")[definitions]
of the scale and core. For $k=2$ use #link(ar)[(11) of the arithmetic note].
Either input can be used independently.

We prove two estimates. The absolute logarithmic Weil height of
a scalar $b$ is written $hp(b)$. At algebraic $t$ of degree $D$,
$
 c(t) cost (A D(H+hp(t)))^(k/(k+1)). quad (1)
$
At arbitrary $t$ we also have $c(t) cost A$.

For each good interval there is a finite multiset of algebraic
numbers, stable with multiplicities under Galois conjugation,
with counting measure $mu$ and
$
 mu(CC) cost A, quad integral hp(b) dif mu(b) cost A H . quad (2)
$
At any two parameters $l<r$ in the interval,
$
 abs(c(l)-c(r)) <= 2mu([l,r]). quad (3)
$
The closed interval allows events to specialize to either endpoint.
Repeated values of $b$ are essential. For instance, several folds
of the auxiliary problem may have the same limiting parameter.

We give the transfer first. The proofs of (1) through (3) follow.

#pagebreak()
= A weighted separation estimate

For an algebraic number $b$ of degree $D$, $D hp(b)$ is the
logarithmic Mahler measure of the primitive minimal polynomial.
Equivalently the height is the sum of the local $log max(1,abs(b)_w)$
with normalized local degree weights. These formulas agree by
factoring the minimal polynomial at each place and using
multiplicativity of the nonarchimedean coefficient norm.
See also #link(ar)[the height conventions of the arithmetic note].

For a multiset as in (2), the product formula gives
$
 sum_(b,c, b!=c) log^+ 1/abs(b-c) cost A^2 H . quad (4)
$
Here pairs are ordered and repetitions of unequal values count.
Indeed use one common splitting field. Summing at all archimedean
embeddings and dividing by the field degree does not change the
left side, by Galois invariance. The average for a given pair is at
most $hp((b-c)^(-1))$, which equals $hp(b-c)$ and is bounded by
$hp(b)+hp(c)+log 2$ by the local triangle inequalities. This proves
(4) without assuming that any of the numbers are simple.

If $t$ has mass $j>0$, then all its $D$ conjugates have the same
mass. Consequently
$
 j D (H+hp(t)) cost A H. quad (5)
$
In particular if $j>=c(t)/8>0$, (1) yields
$
 c(t) cost A^(2k/(2k+1)) H^(k/(2k+1)). quad (6)
$
The same conclusion applies to limits of distinct events mapping
to a single parameter. Applying (4) to copies of that same point
would have been invalid.

#pagebreak()
= Sampling on two sides

We can assume $abs(t)<=1$. For larger $abs(t)$ use $z=1/t$,
replacing every entry $g$ by $z^d g(1/z)$. At $z!=0$ this merely
rescales all positions and all charges by a common nonzero scalar.

One may combine identically coincident sites and remove identically
zero charges. These operations preserve every previously counted
isolated root, since its neighborhood avoids the original sites.
They enlarge $H$ by at most $log n$. If nothing remains the count
is zero. The exceptional real parameters at which a remaining
collision or vanishing occurs are roots of nonzero integer
polynomials of degree at most $d$ and coefficient logarithms
$O(H+log(n+1))$. There are $cost 1$ of them, with degrees $cost 1$
and heights $cost H$, by the univariate Mahler measure bound.
At these parameters first combine and remove sites again, then
apply (1) to the resulting good family at that parameter. In
particular this handles constant families too.

Take the sum of the measures in (2) over the complementary good
intervals. Include every exceptional value with all its conjugates,
each with weight $cost A$ large enough to dominate the uniform
bound for $c$. The resulting measure still satisfies (2).
Fix a good parameter $t$ and write $M=c(t)>0$.
For any integer $L>=3$ take the two nearest *strictly* bracketing
dyadic grid points of step $2^(-L)$. If either is in the same good
interval with count at least $M/2$, (1) gives
$
 M cost (A(H+L))^(k/(k+1)). quad (7)
$
Otherwise each closed segment to the corresponding grid point has
mass at least $M/4$, by (3) or an intervening exceptional value.

#pagebreak()
= The exponents

If the mass at $t$ is less than $M/8$, each segment with $t$
deleted still has mass at least $M/8$. Every pair across these
two disjoint sets has distance at most $2^(1-L)$. Use (4) to get
$
 M^2 L cost A^2 H. quad (8)
$
The alternative with mass at least $M/8$ was covered by (6).

For $H>= A^(1/k)$ the claimed bounds follow from $M cost A$.
Otherwise take
$
 L=3+ceil(A^(2/(3k+1)) H^((k+1)/(3k+1))).
$
In particular $L>=H$. Both (7) and (8) give
$
 M cost A^(3k/(3k+1)) H^(k/(3k+1)).
$
The bound in (6) is at least as strong in this range of $H$.
These are the stated exponents at $k=3$ and $k=2$.

== Scope

Rational functions can be used in place of polynomials at
parameters where they are defined. Multiply through by a common
polynomial denominator, again rescaling both positions and
strengths. The degree and logarithmic coefficient size of the
result are polynomial in the original $n,d,H$ by the product
bound for coefficient sums. If the original rational coefficients
have numerator and denominator logarithms bounded by $H$, the
resulting size parameter is at most $(1+n+d)^(O(1)) H$, preserving
the displayed powers of $H$.

We next prove the estimates used in the transfer. The first
step counts limiting events with their multiplicities.

#pagebreak()
= Counting limits of simple points

We use the following observation for equations depending on a
parameter $s$. Work over $QQ$ in a product of projective spaces
with one block $[1:s]$, a separate block $[1:y]$ for a scalar to be
recorded, and finitely many further blocks. In the affine chart,
suppose there are as many equations as variables *other than* $s$.
Let $C$ be the reduced union of the closures of components meeting
the locus where the Jacobian in those other variables is invertible.
Such components are curves by the implicit function theorem and
each maps nonconstantly to the $s$-line. The selection is defined
over $QQ$ and may be empty. Put
$
 Z=C dot {s=0}
$
with intersection multiplicities. Retain the finite values of $y$
on this zero-cycle, including all conjugates with multiplicities.

*Counting rule.* For sufficiently small $s>0$, the number of real
affine simple points with $y$ in any fixed closed bounded interval
$I$ is at most twice the mass of this list in $I$.

To see this, normalize the reduced projective curve. Its real locus
is a compact smooth one-manifold, possibly empty. The normalization
is an isomorphism over smooth points. See the Stacks Project on
#link("https://stacks.math.columbia.edu/tag/0BXX")[nonsingular models of curves]
and #link("https://stacks.math.columbia.edu/tag/0BXR")[finite normalization].
Every simple point lifts uniquely. The pullback of $s$ has finite
positive order at each point over zero, hence is strictly monotone
on each of the two sufficiently short real half-arcs. Compactness
places all relevant lifts in these neighborhoods for small $s$.
Only points with limiting $y in I$ need be kept. This applies also
at the boundaries of the other projective blocks.

#pagebreak()
= Multiplicity and arithmetic size

Over $CC$, at a point of the cut take the local ring $U$ of the
reduced curve and its finite normalization $V$. The quotient
$V/U$ has finite length. Multiplication by $s$ is injective on
both rings. Its kernel and cokernel on $V/U$ have equal length.
Thus the exact sequence modulo $s$ gives
$
 dim_CC (U \/ s U)=dim_CC (V \/ s V) .
$
The left side is the local intersection multiplicity. The right
side dominates the number of points above it, by evaluation at
their distinct residue fields. This proves the counting rule even
when several arcs meet at one singular limit.

== The arithmetic estimate for the cut

Use the canonical mixed heights of D'Andrea, Krick and Sombra
#dks(42)[(DKS, Definition 2.50 and Proposition 2.51)].
For projective dimensions $r_j$ work in the extended Chow ring
with variables $theta_j,eta$, truncated by
$theta_j^(r_j+1)=eta^2=0$. Effective cycles have coefficientwise
nonnegative classes. The ambient class is 1. For each equation
clear denominators, homogenize separately and use the factor
$
 log norm(P)_1 eta + sum_j deg_(j)(P) theta_j,
$
where $norm(P)_1$ is the sum of absolute integer coefficients,
bounding the supremum norm on the unit polydisk.
Use $theta_s$ for the last cut. By
#dks(46)[DKS Theorem 2.58(3)] the product bounds the class of $Z$.

Here is why improper components cause no difficulty. Before each
cut discard components contained in its divisor. Every desired
simple point has independent differentials for *every prefix*
of the equations. Its local component therefore survives each cut
with the expected dimension. After the equations keep just $C$,
lowering multiplicities to one. All selections can be made
Galois invariant. The final cut is proper on $C$. A zero equation
gives no simple points and is handled by the empty list.

#pagebreak()
= Reading the height of a scalar

Write $theta^r=product_j theta_j^(r_j)$. The coefficient of
$theta^r$ bounds the number of recorded values with multiplicity.
The coefficient of $eta theta^(r-e_y)$ bounds their total $hp$,
up to a factor $product_(j!=y)(r_j+1)$. We give details to cover
coordinates at infinity and nonrational points.

For each other block choose one of its homogeneous coordinates.
Keep points where all chosen coordinates are nonzero. Project
these blocks to $proj^0$ by the chosen coordinates and keep the
$y$-line. By #dks(48)[DKS Proposition 2.64] this cannot increase
the indicated mixed height. Permuting coordinates beforehand does
not affect the estimate, since the suprema and multidegrees are
unchanged. The pushforward is a divisor on $proj^1$, counting all
geometric points with their multiplicities. Its height equals
the logarithmic Mahler measure of its primitive binary form by
#dks(44)[DKS Proposition 2.53(2)]. This equals the sum of the
heights of the finite roots with multiplicities. Summing over the
chart choices covers every point and gives the asserted factor.

== The blocks used here

Take $[1:x] in proj^3$, $[1:v] in proj^n$, and a bounded number of
scalar lines, always including $s$ and $t$. In all applications
there are $n$ equations
$
 v_i^2 ((x-p_(i)(t)) dot (x-p_(i)(t)))=1, quad 1<=i<=n. quad (9)
$
The dot product is bilinear over $CC$. These rows have degrees
at most 2 in $x$, 2 in $v$ and $2d$ in $t$. The coefficient sum
after clearing denominators has logarithm $cost H$.
All additional rows are bounded in number.

#pagebreak()
= The auxiliary level problem

On a good interval use the fixed signs of $q_(i)(t)$ to write
$abs(q_(i)(t))$ as a polynomial. With
$
 omega(x)=(2x,1-norm(x)^2)/(1+norm(x)^2) in bb(S)^3
$
write
$
 P=G_(t)(x)+s^2 a dot omega(x), quad a in ZZ^4 .
$
Here $G_t$ is the normalized squared field above.
We need two square systems in addition to (9).

- *Moving parameter.* Solve in $(t,x,v)$ the equations (9) and
  $ P=a_0 s, quad grad_x P=0, quad a_0 in ZZ_(>0). quad (10) $
  The scalar to be recorded is $y=t$.
- *Fixed algebraic parameter.* Add a variable $T$, impose the
  primitive minimal polynomial of $t$ of degree $D$, and use
  $ P=T, quad grad_x P=0. quad (11) $
  The scalar to be recorded is $y=T$. Here all conjugates of the
  fixed input parameter are allowed in the algebraic equations.

Differentiate on the graph in (9), using
$grad_x v_i=-v_i^3(x-p_(i)(t))$. Replace squared norms by bilinear
squares and clear $S$ and $1+x dot x$ denominators. On their
nonvanishing locus, clearing preserves the rank at solutions.
Physical points always lie in that locus. Each additional equation
apart from the minimal polynomial has degree $cost 1$ and logarithmic
coefficient sum $cost H$ provided $log(2+norm(a)+abs(a_0)) cost 1$.
Indeed the formulas use fixed powers of the inputs, sums of
polynomially many terms, and a fixed number of differentiations.
In (11) the minimal polynomial has logarithmic coefficient sum
$<= D(hp(t)+log 2)$ by its linear factorization.

#pagebreak()
= Size of the two lists

Write $U,X,V$ for the Chow variables of $t,x,v$. In the product
bounding the class, the contribution of (9) is bounded by
$
 (2V+2X+2d U+B eta)^n, quad 0<= B cost H.
$
Only terms using at most five factors other than $2V$ survive,
since $X^4=U^2=eta^2=0$. Thus all coefficients without $eta$ are
$cost A$ and those with $eta$ are $cost A H$. The remaining fixed
number of rows, excluding the minimal polynomial, have the same
effect up to polynomial factors, since at most one height term
may occur. The chart factor for the recorded scalar is $O(n+1)$.

It follows that (10) gives a list satisfying (2). For (11) the
extra factor is bounded by
$
 D U+D(hp(t)+log 2)eta.
$
Thus the total scalar height of the list for (11) is
$
 cost A D(H+hp(t)). quad (12)
$
This use of separate projective blocks avoids exponential costs
from adjoining the physical coordinates and the deformation.

We also need a degree bound at a fixed arbitrary real $t$.
For $a$ generic and fixed $s>0$ the critical points of $P$ away
from the poles are nondegenerate, by the rank argument on the
next page. The three gradient rows and (9) at that parameter
therefore have at most $cost A$ physical critical points by
the ordinary multiprojective bound, keeping only simple points
as above. See #dks(12)[DKS, Theorem 1.11].
One can allow an additional point at infinity.

#pagebreak()
= Making only the auxiliary equations generic

We verify that the integers $a,a_0$ can be chosen with the claimed
size. Consider the complex incidence with parameters
$(s,a,a_0)$, restricting to $s!=0$ and nonvanishing denominators.
In (11) allow the unused $a_0$ freely. The $v$ rows have invertible
diagonal derivative in $v$. The minimal polynomial row, when present,
is simple. For the remaining rows, variation of $a$ spans all three
gradient entries since $omega$ has rank three. Indeed its inverse
on the image divides the first three coordinates by one plus the
last. The value entry is controlled independently by $a_0$ in (10)
or by $T$ in (11). This proves full joint rank, and proves the
fixed-parameter real assertion for the three gradient rows too.

Thus all points over generic parameters are simple in the fiber
variables. More precisely, the bad parameter set is the projection
of the incidence with vanishing fiber determinant. It is constructible
by #link("https://stacks.math.columbia.edu/tag/054K")[Chevalley's theorem].
Its measure is zero by
#link("https://math.mit.edu/~hrm/manuscripts/milnor-characteristic-classes.pdf#page=53")[Sard's theorem]
applied to the projection from the smooth incidence, considered as
a real manifold. Joint rank makes criticality equivalent to singularity
of the fiber derivative. A dense constructible set contains a nonempty
Zariski open subset. The closure of the bad set is therefore proper.

In (10) also exclude events exactly at spatial infinity. In the
$u$-chart the value and three gradient entries there are rational
in $t$ by the displayed formula for $G$ at $u=0$. Their joint rank
in $a,a_0$ is four as before. The incidence now has only one unknown
$t$ in the fiber, so its image also has proper closure. In (11)
we may exclude criticality at infinity at the chosen $t$ by requiring
the first three entries of $a$ jointly nonzero, for all small $s>0$.

#pagebreak()
= A bounded integer direction

For the choice in (11) perform the genericity argument with $t$
fixed at the chosen algebraic value. No condition on the other
conjugate fibers is needed. The minimal polynomial row later restores
the parameter as a variable and preserves simplicity at this value.
Thus no high degree $D$ enters the choice.

Each bad image closure has degree at most
$(2+n+d)^(O(n+1))$. Indeed all equations, including the determinant,
have degrees polynomial in $n+d$, and there are $O(n+1)$ of them.
Open restrictions are handled by keeping components meeting the open
set before projecting. Use affine Bézout and monotonicity of degree
under linear projection, #kps(13)[Krick, Pardo and Sombra, section 1.2.1].
A proper closed set is contained in a hypersurface with degree at most
its degree. For each irreducible component project generically to one
more than its dimension, pull back the equation of the image closure,
and multiply. The dimension assertion follows by retaining algebraically
independent coordinate functions and adding one more coordinate.

Take the product of these nonzero equations in $s,a,a_0$.
Choose one nonzero coefficient in $s$. On a positive integer grid
of side length one more than its degree it cannot vanish identically,
by univariate interpolation in succession. This gives
$log(2+norm(a)+abs(a_0)) cost 1$ and excludes the bad loci for all
sufficiently small positive $s$.

The same fixed $a,a_0$ works throughout the good interval in (10).
Choices for (11) may depend on $t$. Their sizes are uniform.
In particular the list bounds have no inverse dependence on how
small a deformation is needed.

#pagebreak()
= Components of low levels

Fix a good real $t$ and write $G=G_t$. For fixed $a,a_0$ as above
we claim that, for sufficiently small $s>0$,
$
 {G+s^2 a dot omega<=a_0 s} subset bb(S)^3
$
has exactly $c(t)$ components and smooth boundary.

First the claim holds with $a=0$. Positive critical values near
zero are absent, since the critical values below $1/2$ form
a semialgebraic null set by Sard, hence a finite set. On positive
compact bands below these values the normalized gradient flow
identifies nested sublevels up to deformation retraction. Every
component contains a zero, by minimizing on that component.
Two distinct components of the zero set cannot stay joined in
all small sublevels, since intersecting nested compact connected
components would join them in the zero set. There are only finitely
many components by semialgebraicity. This proves the assertion,
including the case of an empty zero set.

To turn on the perturbation, replace $a$ by $lambda a$,
$0<=lambda<=1$. If arbitrarily small $s>0$ admit a singular boundary
point, semialgebraic choice gives a curve $w(s)$ of such points for
all small $s>0$. It is rectifiable after shortening, since its
coordinates are bounded and eventually continuous and monotone.
See #link("https://arxiv.org/pdf/2611.32426")[Coste, Theorems 2.1 and 3.1].
Along this curve
$
 G(w(s))=a_0 s + O(s^2), quad norm(grad G(w(s)))=O(s^2).
$
Between $s/2$ and $s$ the first relation forces change of order $s$.
The second bounds the change by $O(s^2)$ times the curve length,
a contradiction. Regular boundary throughout the homotopy gives
isotopic sublevels by integrating the normal velocity, with a cutoff
away from the boundary.

#pagebreak()
= Changes across events

Use (10) with small fixed $s$ on a compact interval $[l,r]$ of good
parameters. The boundary stays away from the poles by compactness.
Choose $s$ small enough for regular boundaries and the component
claim at the two endpoints. At any event the square system is simple.
After elimination of the $v$ rows, its first derivative row in $(t,x)$
is $(partial_t P,0,0,0)$. Hence $partial_t P!=0$ and the spatial
Hessian is invertible. The boundary is locally $t=phi(x)$ with
a nondegenerate critical point of $phi$. There are finitely many
events, since they are isolated in a compact region with none at
infinity.

Each event changes the count by at most one. Here are details
which also apply to repeated critical values. In disjoint small
coordinate balls the Morse lemma (Milnor, _Morse Theory_, Lemma 2.2)
reduces the moving sublevel to
$
 -norm(y)^2+norm(z)^2 <= b ,
$
with three variables in all and $b$ passing through zero in one
direction or the other. This boundary is transverse to each ball
sphere for $abs(b)$ small. Outside the balls the domains and
attaching sets on the spheres move by isotopy. Indeed solve the
linear velocity equation along the regular boundary, tangent to
the spheres on their collars by transversality, and extend the
velocity by partitions of unity and cutoffs. Integrate on the
compact band.

With zero negative directions a single ball appears. With one,
two caps join and the two attaching disks are preserved. With two,
the local part and its attaching set are both connected on either
side. With three, a shell fills in. These statements follow by
slicing in the radius of the negative coordinates. The component
counts therefore differ by at most the number of events, also
when the balls are attached to the same exterior components.

Applying the counting rule to (10) with $I=[l,r]$ proves (3).
This completes the proof of the transfer measure (2).

#pagebreak()
= Arithmetic at a single input

We include the fixed-parameter argument to justify using (1)
for entire components, including singular and nonisolated sets.
It follows the merger argument in #link(ar)[the arithmetic note]
with the compactified function and the cycle bound (12).

For arbitrary good $t$, choose one point on each component of
$ {G_t=0}$. The low-level argument already gives $c(t) cost A$.
Indeed on a sufficiently small positive regular sublevel one
can perturb by a small generic linear functional on the sphere,
preserving the component count. Each component then has an interior
critical minimum. Apply the ordinary degree bound above.

Now fix algebraic $t$. Select one physical zero from each component
which has one, giving at least $c(t)-1$ points. For integer $L>=1$
let $tau=2^(-L)/n$. Connect selected points lying in the same
component of $ {norm(F)<tau (min_i d_i) S}$ by finitely many paths
in that open set. Their compact union, including the points, has
$
 G<n tau^2<=2^(-2L).
$
Choose $b>0$ sufficiently small that the selected points lie
in distinct components of $ {G<=4b}$ and $4b<2^(-2L)$.
Take the bounded integer direction for (11). By uniform convergence
the points lie in distinct components of $ {P<=b}$ and in at most
$m(tau)$ components of $ {P<=2^(-2L)}$ for small $s$.

The local Morse argument just given applies with the level itself
as moving parameter. There must be at least
$
 J=max(0,c(t)-1-m(tau))
$
distinct critical points with values in $[b/2,2^(-2L)]$.
To avoid endpoint issues one may decrease both levels slightly
while keeping the points and paths inside. A reduction by one in
the number of components meeting the selected points requires at
least one joining event.

#pagebreak()
= Paying for each merger

These critical points are ordinary physical points, since criticality
at infinity was excluded. Each supplies a simple real solution of
(11) in the variables $(t,x,v,T)$, at the chosen algebraic parameter.
The counting rule supplies at least $J/2$ recorded values, with
multiplicities, in the closed interval $[b/2,2^(-2L)]$.

No recorded value used here is zero. On the Galois-stable multiset
from (11), the sum of $log^+(1/abs(y))$ over nonzero values is bounded
by the sum of heights, by averaging over embeddings as for (4).
Thus
$
 J L log 2 cost A D(H+hp(t)).
$
The component estimate at $tau=2^(-L)/n$ yields
$
 c(t) cost (1+L)^k + A D(H+hp(t))/L.
$
Taking $L=ceil((A D(H+hp(t)))^(1/(k+1)))$ proves (1). This
finishes the proof for polynomial families.

== Why the two deformations are separate

In the fixed-input argument the recorded scalar is a critical
*value* of the normalized energy. In the moving argument it is
a *parameter* at which the component count at a low level can
change. The first estimate pays for very small positive values.
The second uses close pairs of parameter values and permits even
a large atom at a single parameter. In both cases the projective
cut at $s=0$ takes place before height estimates on individual
deformed solutions. Consequently there is no arithmetic cost for
taking $s$ arbitrarily small.

#pagebreak()
= A many-parameter obstruction

The following example concerns algebraic counting arguments.
It uses no Coulomb equations. The parameter dimension is $k>=2$
and $x in [-1,1]^k$ now denotes a parameter. Define
$
 e_1=2x_1-1, quad e_j=x_j-x_(j-1)^2 quad (j>=2),
 quad E=sum_j e_j^2.
$
For $m>=10$ put $N=2^m$. Take unknowns $v_1,...,v_m,w$ with
$
 v_(i)(v_i-1)=0, quad
 w^2=j(v)x_k^2-N^2 E, quad j(v)=1+sum_i 2^(i-1) v_i .
$
These equations have degrees at most four and coefficient
logarithms $O(m+log k)$. The number of simple real points is
$
 2 card {j in {1,...,N} : N^2 E < j x_k^2}.
$
The discriminant set in the box is defined by
$
 product_(j=1)^N (N^2 E-j x_k^2) = 0 .
$
Its defining polynomial has degree $4N$ and logarithmic coefficient
sum $O(N(m+log k))$. The maximum count $2N$ is attained when
$x_j=2^(-2^(j-1))$ for all $j$. Yet even one regular solution in
the box forces the final parameter to have size comparable to
$2^(-2^(k-1))$.

To verify the claims, the binary equations have invertible diagonal
derivative at each choice. The only possible singularity has $w=0$.
All the walls and all parameters giving solutions satisfy
$norm(e)<=abs(x_k)/sqrt(N)$. Here $x_k!=0$, since $e=0$ forces
the specified positive tuple. Use coordinates $z=e/x_k$ on this set.

#pagebreak()
= Verifying the walls

For any $norm(z)<=1/sqrt(N)$ put $u in [-1,1]$ and define
$
 y_(1)(u)=(1+u z_1)/2, quad y_(j)(u)=y_(j-1)(u)^2+u z_j .
$
Then $abs(y_1)<=0.52$ and $abs(y_j)<=0.32$ for $j>=2$, by induction.
The derivative has magnitude at most $1/(2sqrt(N))$ at the first
step and $4/sqrt(N)$ at every later step. Indeed the second step
costs at most $(1+0.52)/sqrt(N)$, and the remaining recursion on
the scaled bound is $b arrow.r 0.64 b + 1$.

Thus $y_k$ is a contraction with factor at most $1/8$.
Its unique fixed point $u$ is positive and comparable to
$y_(k)(0)=2^(-2^(k-1))$, since $abs(u-y_(k)(0))<=abs(u)/8$.
Putting $x_j=y_(j)(u)$ gives the unique inverse to $z=e/x_k$,
smooth by the implicit function theorem. The estimates are strict
enough to allow a neighborhood of the closed ball.
All walls are therefore disjoint smooth spheres in these coordinates,
of radii $sqrt(j)/N$. At the $j$th wall exactly one pair is born or
dies through an ordinary fold. This follows directly from the
nonzero normal derivative of $x_k^2(j-N^2 norm(z)^2)$.

For rational parameters, a nonzero $x_k$ this small requires
$Omega(2^k)$ denominator bits. Taking $k=m$ already gives dimensions
linear in the number of binary equations. Thus low coefficient
complexity, a discriminant of degree and logarithmic height
$2^m m^(O(1))$, and simple jumps by two do not suffice for the
same conclusion with unrestricted parameter dimension.
For general Coulomb configurations the number of parameters also
grows. Removing that dependence, or exploiting the particular
distance equations to prevent such concentration, remains open.
