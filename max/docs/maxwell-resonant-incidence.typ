#set document(title: "A subcubic bound on resonant four-site contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let pp = math.bb("P")
#let gl = math.op("GL")
#let lin = math.op("span")
#let contact = link("maxwell-logarithmic-contacts.typ")[the logarithmic contact test]
#let masks = link("maxwell-contact-masks.typ")[the integer mask argument]
#let curves = link("maxwell-contact-curves.typ")[the equilibrium curve argument]
#let gk = "https://arxiv.org/pdf/1011.4105#page=11"
#let gp = "https://arxiv.org/pdf/1410.8871#page=2"
#let bgt = "https://arxiv.org/pdf/1005.1881"
#let tao = "https://arxiv.org/pdf/math/0601431#page=17"
#let murphy = "https://arxiv.org/pdf/1907.13569#page=18"

= Counting resonant contacts

Let $p_1,...,p_n$ be distinct sites in $RR^3$, with no three
collinear and no five concyclic. Give them arbitrary nonzero real
strengths $q_i$. For four concyclic sites let $c$ be their unique
affine dependence up to scale. Call the quartet *resonant* if
$
                   sum_i root(3,c_i q_i^2)=0 , quad (1)
$
taking real cube roots. This is exactly the possibility of a zero
quadratic coefficient in #contact at their common contact.

*Theorem.* There is an absolute $epsilon>0$ such that the number
of resonant quartets is
$
                         O(n^(3-epsilon)).
$
In contrast, the number of concyclic quartets alone can be of
order $n^3$. For example an evenly sampled ellipse has a fourth
partner for almost every triple, as in
#link("maxwell-contacts.typ")[the contact obstruction].
At least order $n^2$ resonances are possible even with unit
strengths and polynomial separation, by the stacked triangles
in #masks.

*Stability at a small scale.* Under the polynomial geometric
and strength margins of #masks we also get a subcubic count
with both equalities, contact and resonance, relaxed to errors
below $exp(-exp(n^alpha))$ for a suitable absolute $alpha<1$.
The argument uses small random subarrays and an elementary
gap estimate.

This is a paper proof. It gives no upper bound on physical
equilibrium counts by itself. Interpolating through exceptional
contacts and controlling values on physical roots remain
different problems.

#pagebreak()
= Pair curves

Use
$
 P_i=(1,p_i,norm(p_i)^2), quad X_i=P_i/q_i^2, \
 B((h,y,b),(k,z,c))=h c+k b-2 y dot z .
$
This form has signature $(1,4)$. We have $B(P_i,P_i)=0$
and $B(P_i,P_j)=norm(p_i-p_j)^2>0$ for distinct labels.
Any three columns are independent, by their Gram determinant.
Their real span contains no more than four site columns. Indeed
membership implies coplanarity of the sites and agreement of
the squared norm with its affine interpolant on the triangle,
giving its circumcircle.

On a quartet the coefficients $c_i$ have two signs of each
kind by strict convexity on the circle. They satisfy
$sum_i c_i P_i=0$. In #contact the four summands in the
quadratic test, up to common scaling, are arbitrary cube roots
of $c_i q_i^2$. Group real cube roots by their multiplying
cube roots of unity. For cancellation the three real group
sums must coincide. If all groups are nonempty, two singleton
groups must have the same sign, leaving a group of the opposite
sign. Thus the common sum must be zero and (1) follows.
The converse uses just the real choices.

For each pair take the open arc in $RR^5$
$
      A_(i j)(s)=s^3 X_i+(1-s)^3 X_j, quad 0<s<1 .
$
By scaling the coefficients in (1) so the positive cube roots
sum to one, every resonance gives an intersection of two arcs
on disjoint pairs. It suffices to count such pairs of arcs.
Their projective chords are distinct and meet in at most one
point. The projective parameter on each open arc is injective.
The pair of intersecting arcs determines the quartet.

#pagebreak()
= The strategy

Here is the reason to keep the affine size of a point on an
arc, in addition to its projective direction. We project the
vectors by a generic linear map from $RR^5$ to $RR^4$. The arcs
are real cubic curves in this four-dimensional space. Their
directions are portions of lines in projective three-space.
We will count only original intersections, called *hits* below.
A hit always refers to a pair of arcs. Multiple pairs through
one point must all be counted.

Three bounds are used.
+ We discard a subcubic number of hits to cap the number of
  lines through any remaining hit at $n^(1-eta)$, with an
  absolute $eta>0$. This uses real isometries of $B$.
+ In any subfamily of $N$ arcs, the remaining hits number
  $O(N^(3/2) log n + N n^(1-delta))$, for an absolute
  $delta>0$. Here the projective lines give the estimate
  except for doubly ruled quadrics. The cubic powers exclude
  a large complete grid of hits on one such quadric.
+ Among arcs lying in any fixed-degree hypersurface in
  $RR^4$ the number of hits is subcubic with an absolute power
  saving. Here the cubic powers exclude a three-dimensional
  family of intersections generated by four curves of endpoints.

A four-dimensional polynomial partition, iterated a small
multiple of $log n$ times, will combine these bounds. The
subfamily bound suffices at the final cells. We prove the bound
on each hypersurface with respect to the full $n$, so we keep
the number of partition steps small enough to pay for every
hypersurface separately.

#pagebreak()
= Very rich directions

Work first in the original five-space. A projective direction
$[z]$ at a hit has $B(z,z)>0$ by the positive coefficients
on the open arcs. Call such a direction timelike. The reflection
$
                 T_z x=x-2 frac(B(x,z),B(z,z)) z
$
exchanges projectively the two endpoints on every secant line
through $[z]$. Indeed that line comes from a two-space of
signature $(1,1)$ containing $z$. The reflection exchanges its
two null lines. The pairs are disjoint by independence of triples.

We claim that for some absolute $eta>0$ there are at most
$n^(1/2)$ timelike directions on at least $n^(1-eta)$ secants
for all sufficiently large $n$. Their total cost in hits
is $O(n^(5/2))$. Here and below we count all the secants through
the direction, regardless of equality of affine arc values.

We give the group argument, adapting the iteration in #curves
and #link(murphy)[Murphy, Theorem 24] to projective points
and a density that shrinks as a small power of $n$. Put
$Y={ [P_i] : 1<=i<=n }$ and call a real isometry $g$
popular at level $alpha$ if $abs(Y inter g Y)>=alpha n$.

When $alpha n>=8$ there are $O(alpha^(-4) n^4)$ such isometries.
Each takes at least a constant times $(alpha n)^4$ ordered
independent quadruples in $Y$ into $Y$. Indeed each triple
spans at most four site directions. Two ordered quadruples
admit at most four such maps. Pairwise products under $B$
determine the four ray scalings up to a common sign, and
the spanned four-space is nondegenerate since it contains a
positive vector. Its orthogonal complement is a line.
Count the possible pairs of ordered quadruples.

#pagebreak()
= Timelike reflections in one coset

A left coset of a nilpotent subgroup of $gl_(5)(CC)$ contains
at most $4/alpha$ timelike reflections each exchanging at
least $alpha n>=8$ labels with other labels of $Y$.

First, their normal directions must span at most a two-space.
Otherwise choose independent positive normals $u,v,w$ and
consider $X=T_u T_v$, $Y'=T_w T_v$. Both lie in the subgroup.
They preserve the three-space of the normals, of signature
$(1,2)$. On it, $X$ fixes the orthogonal complement of
$lin(u,v)$ and has distinct positive reciprocal eigenvalues
different from one on that plane. Indeed after normalizing
the positive squares to one the plane determinant is one
and its trace is $4 B(u,v)^2-2>2$. The same applies to $Y'$.
Both products preserve the two components of the positive
cone individually and have determinant one.

Their restricted group is nontrivial and nilpotent, so has
a nonidentity central element. In the eigenbasis of $X$ it
acts diagonally, with entries $a,1/a,1$ on the two null lines
and the remaining negative line, by isometry and determinant.
Here $a>0$ by preservation of the cone components. Thus the
three eigenvalues are distinct. Commutation with this element
forces $Y'$ to have the same eigenlines, and to act as the
identity on the negative one. But the images of $X-I$ and
$Y'-I$ are the distinct planes $lin(u,v)$ and $lin(w,v)$.

Fix a label $i$ outside the common normal space. Every matched
partner lies in the span of $P_i$ and that space, so there are
at most three partners. For each one, the projective chord meets
the normal space projectively in at most one point. At most
two labels are in the normal space itself. Counting exchanges
outside it gives the bound $3n/(alpha n-2)<=4/alpha$.

#pagebreak()
= Iterating popularity

Take $A_0$ the specified reflections, $alpha_0=n^(-eta)$.
Suppose $A_0$ nonempty. Fix a large integer $J$, then take
$eta$ sufficiently small. Put $alpha_(j+1)=alpha_j^2/2$ for
$j<J$. In particular $alpha_j>=c_J n^(-2^J eta)$ and
$alpha_J n>=8$ for large $n$.

Given a set $A_j$ of $N$ isometries popular at level $alpha_j$,
at least $alpha_(j+1) N^2$ pairs $a,b$ satisfy
$
       abs(Y inter a Y inter b Y)>=alpha_(j+1)n
$
by Cauchy–Schwarz. The quotients $a^(-1)b$ from these pairs
are popular at the new level. Group them by dyadic multiplicity,
retaining a group accounting for at least
$frac(c alpha_(j+1) N^2, log n)$ pairs. This is possible since
$N=O(n^8)$. Use the distinct retained quotients for $A_(j+1)$.

If a proportion $rho$ of $A_(j+1)$ lies in one left coset
of a subgroup, at least $frac(c rho alpha_(j+1),log n)$ of $A_j$
lies in a left coset of the same subgroup. Indeed multiplicities
differ by at most a factor two, and one can fix the first
element of a pair by averaging.

Some step has $abs(A_(j+1))<=C n^(8/J) abs(A_j)$ by telescoping.
At that step, with
$
          K=C n^(8/J) alpha_J^(-1) log n ,
$
the retained pairs from $A_j^(-1) times A_j$ have density at
least $1/K$ and their products number at most $K N$.

#pagebreak()
= Discarding the rich directions

Apply #link(tao)[Tao, Theorem 5.4, (ii) to (iv)] for the
discrete group with counting measure. A translate of a
$K^(O(1))$-approximate group contains at least a proportion
$K^(-O(1))$ of $A_j$. A right translate can be written as a
left translate of a conjugate. By
#link(bgt+"#page=27")[Breuillard, Green and Tao, Theorem 2.5],
such an approximate group in $gl_(5)(CC)$ is covered by
$K^(O(1))$ left cosets of a nilpotent subgroup.
The powers here are absolute.

Pass the resulting proportion back through the previous
steps, using the actual $alpha_(i+1)$ at step $i$.
The bound on a coset in $A_0$ gives
$
 abs(A_0) <= frac(4,alpha_0) K^C
      product_(i=0)^(j-1) frac(C log n,alpha_(i+1)).
$
Thus the exponent of $n$ is at most
$
           C'/J+C' 2^J eta + o(1)
$
for absolute $C'$ and fixed $J,eta$. Choose $J$ large, then
$eta$ small, to get the stated bound $n^(1/2)$.

We henceforth omit hits in those directions. Put
$R=n^(1-eta)$. At each retained hit there are at most $R$
secants through its projective direction. Distinguishing the
two types of points will be useful. Many different points in
affine space could project to one projective point, but each
secant passes through that projective point at most once on
its parametrized open arc.

#pagebreak()
= Projection and the bound for subfamilies

Choose a real linear projection $pi: RR^5 arrow.r RR^4$ preserving
the ranks of all lists of at most four original columns. This is
possible by avoiding finitely many proper algebraic conditions.
Write $x_i=pi X_i$. The $[x_i]$ are distinct, no three collinear
and no more than four coplanar in $pp^3$. The projected arcs
$
               s^3 x_i+(1-s)^3 x_j
$
lie on distinct real algebraic curves of bounded complexity.
In linear coordinates $a,b$ in the plane of the pair, these
curves satisfy $(1-a-b)^3=27a b$, obtained from $a=s^3$,
$b=(1-s)^3$. The equation defines a curve and contains the
arc, which is all that is needed.

The projective lines of distinct pairs are distinct. No skew
lines become incident since ranks of four columns are preserved.
All intersections on a given line remain distinct, since the
projection is injective on that line. Thus at a retained hit,
every projected secant through its direction comes from a
secant through the original direction. One may choose a real
affine chart of $pp^3$ retaining all site directions and all
line intersections. We now have ordinary lines in $RR^3$,
with at most six in any plane.

*Subfamily bound.* In any family of $N$ arcs, the retained hits
number at most
$
                  O(N^(3/2) log n+N n^(1-delta)) quad (2)
$
for some absolute $delta>0$.

We first treat intersections of at least three lines. For
$3<=r<=sqrt(N)$,
#link(gk)[Guth and Katz, Theorem 2.11] bounds the number of
points of multiplicity at least $r$ by $O(N^(3/2)/r^2)$.
One can pad to a square number of lines by generic additions,
with square root at least six.

#pagebreak()
= Reducing to grids on a regulus

The same bound up to $2 sqrt(N)$ follows by using the threshold
$floor(sqrt(N))$, handling small $N$ directly. Above that range
the number of such points is at most $2N/r$. In fact, if $h$
points have $I>=h r$ incidences, then $I^2<=N(I+h^2)$ by
Cauchy–Schwarz and uniqueness of a line through two points.
This implies the claim since $N/r^2<1/4$.

Each point of multiplicity in $[r,2r)$ accounts for at most
$O(r^2)$ hits and we can stop at $R$. Dyadic summation gives
$O(N^(3/2) log n + N R)$.

For the points of multiplicity two, repeatedly remove all
remaining lines on any regulus containing more than
$10 sqrt(N)$ of them. Here a regulus is a smooth doubly ruled
quadric, viewed projectively. For each removal there are
$O(N)$ intersections between removed and remaining lines
since a line outside meets the quadric at most twice and
each point there is on only two rulings. There are at most
$sqrt(N)$ removals. In the final remainder the total number
of intersection points is $O(N^(3/2))$ by
#link(gk)[Guth and Katz, Theorem 2.10], padding generically
to the original size rounded up to a square with square root
at least six. Generic additions need not create a large regulus,
since three skew lines determine one.

Each individual removal has $l<=n$ lines, since each contains
two site directions and at most two rulings pass through each
of those directions. Hits within the removal join opposite
rulings. We next prove that their graph omits a complete
bipartite grid of some absolute size $t$ by $t$.

#pagebreak()
= The grid problem

Given the grid exclusion, a removal costs $O(l^(2-1/t))$
hits. Indeed count the $t$-subsets on one side adjacent to
each vertex on the other side. The sum of the binomial
coefficients is at most $(t-1) binom(l,t)$, which gives the
bound by convexity. Summing over removals proves (2) with
$delta=min(eta,1/t)$.

We use elementary complex algebraic geometry below. Bounded
complexity means a bounded number of variables and polynomial
conditions of bounded degree. We use the facts that projections,
closures and irreducible decompositions preserve bounded
complexity, and zero-dimensional sets then have bounded size.
See #link(bgt+"#page=9")[Breuillard, Green and Tao, §3] and
#link(bgt+"#page=39")[Lemma A.4]. We use dimension of a
constructible set in the sense of its Zariski closure.
All generic statements in the algebraic arguments are over
$CC$.

For a putative grid choose projective coordinates on the
quadric
$
                     Z(u,v)=(1,u,v,u v).
$
Indeed a smooth split quadric is the projectivization of
rank-one two-by-two matrices after a linear change. Select
finite parameters for the grid lines, all intersections and
all endpoints by a change in the two projective line
coordinates. For a line of the first family, its two endpoint
vectors are
$
             a_i Z(u,v_i), quad i=1,2 ,
$
where $v_1!=v_2$ and both scalars are nonzero. For a line of
the second family write
$
             b_j Z(u_j,v), quad j=1,2 .
$
All these are the actual projected vectors after the same
linear change, with their affine scalings retained.

#pagebreak()
= From a finite grid to an algebraic identity

At an intersection $Z(u,v)$ its coefficients in the first
pair of endpoint vectors are
$
     L_1=frac(v-v_2,a_1 (v_1-v_2)), quad
     L_2=frac(v-v_1,a_2 (v_2-v_1)).
$
Write $M_1,M_2$ for the analogous coefficients on the second
pair, interchanging $u,v$ and replacing $a$ by $b$. A hit
implies
$
       root(3,L_1)+root(3,L_2)=root(3,M_1)+root(3,M_2) quad (3)
$
for some choices of the four cube roots. Indeed the actual
affine crossing is a nonzero multiple of $Z(u,v)$. For that
multiple the two sums can both be taken equal to one.
The disjunction over choices in (3) is polynomial after
clearing denominators. Take the product of the differences
over all choices, invariant under each cube-root action.

If (3) holds on a large finite grid, it holds on a product
of two bounded-complexity algebraic sets containing the two
lists of grid lines with their parameters and scalars.
To see this, for the first list take the common zero set of
the polynomial specialized at all members of the second list.
Then for the second take the common zero set obtained by
specializing at the entire first zero set. Both have bounded
complexity by taking a basis of the polynomials in each list.

Choose an irreducible component on each side containing more
than four of its original lines. This is possible if the grid
is sufficiently large. The appropriate parameters $u$ and $v$
are then nonconstant. No endpoint map on its component can
be contained projectively in a plane, since its values on
the original lines are distinct and at most four are coplanar.
In particular no $v_i$ is a fractional-linear function of $u$,
even a constant, and similarly for $u_j$.

#pagebreak()
= The fractional powers exclude a grid

Choose a generic member $A$ of the first component. Pair it
with a member $B$ of the second component satisfying
$v=v_(1)(A)$. The two components are independent before this
constraint. Since both parameter functions are nonconstant we
can choose a generic pair on a component of this equality that
dominates each side. In detail, restrict to smooth open sets
where both functions are submersions. Their images contain
Zariski open subsets of the line, and at each equality there
both local projections are submersions.

Take $w=v-v_1$ as a local parameter transverse to this equality.
All denominators are units. The term $L_2$ has a simple zero,
and $L_1$ is a unit. Thus one of $M_1,M_2$ must vanish, since
a lone term in $w^(1/3)$ cannot cancel holomorphic terms.
The other is a unit. At a generic equality point the vanishing
$M_j$ has a simple zero, since it is proportional to
$u-u_(3-j)$ with a unit coefficient, and $u$ is a submersive
coordinate on the first side.

Indeed (3) holds as an analytic identity with local choices
on adjoining $w^(1/3)$. The finite product vanishes, so one
factor vanishes identically. Separating integral powers from
powers congruent to $1/3$ modulo one gives $L_2=M_j$ by cubing.
This identity holds on the entire product by irreducibility.
Consequently
$
          c(A) (v-v_(1)(A))=d(B) (u-u_(3-j)(B))
$
for nonzero rational functions $c,d$ on the respective
components. Fix two choices of $B$ with different $v$.
Subtraction gives $c$ affine in $u$, and substitution gives
$c v_1$ affine in $u$. This contradicts the nonplanarity
on the first component and proves the absolute grid exclusion.

#pagebreak()
= Intersections on a hypersurface

We next seek a bound for hits among arcs lying in the
zero set of any nonzero polynomial $F$ of fixed degree on
$RR^4$, with constants allowed to depend on this degree.
For this we need a statement about four arbitrary complex
algebraic curves.

Call a tuple $(y_1,...,y_4)$ of vectors in $CC^4$ linked if
any three are independent and there are nonzero complex
numbers $s_i$ with
$
               sum_i s_i=0, quad sum_i s_i^3 y_i=0. quad (4)
$
Every hit gives such a tuple of projected endpoints.
For a linked tuple the cubes of the $s_i$ are determined
up to scale by the dependence. Thus there are finitely many
possible projective choices of the $s_i$.

*Curve lemma.* For irreducible algebraic curves
$A_i subset CC^4$ whose projective direction curves $C_i$
are nonplanar in $pp^3$, the set of linked tuples in their
product has dimension at most two. Here $C_i$ is the closure
of the image $y arrow.r [y]$ for $y in A_i$, $y!=0$.
Repeated curves are allowed, and the map onto the direction
curve need not be generically one-to-one.

The proof over the next several pages uses the generic
differential rank of algebraic maps in characteristic zero.
Equivalently one can work on smooth dense open sets with
complex analytic coordinates. On an irreducible curve,
a nonconstant rational map to a curve has finite fibers on
its domain and is locally invertible at generic points.
Whenever limits are needed one can use its compact smooth
model, where the coordinate functions are meromorphic.

#pagebreak()
= Basic facts on nonplanar curves

We record the geometric facts used in the proof. Directions
and planes are projective in this part.

*Tangents.* At independently generic points on two nonplanar
curves, their projective tangents are skew. Indeed, fix the
first tangent and project away from it to a projective line.
The second curve maps nonconstantly by nonplanarity. Its
derivative is nonzero at a generic point, giving the claim.
This also applies to two generic points on one curve.

*Secants.* The map taking points on these two curves and a
point of their joining line to the latter point in $pp^3$
has differential of rank three at all interior parameters
of a generic pair. By interior here we mean distinct from
both endpoints. The derivatives in the two curve parameters
supply the tangent directions modulo the line, independently
by skewness. In particular the direction obtained by *any*
algebraic choice of an interior point over generic pairs varies
in dimension at least two. The secant map has finite fibers
on a dense open set. The set of directions with a positive
dimensional fiber has dimension at most one. Indeed their
preimage is in a proper subset of the three-dimensional source.

*Trisecants.* A line joining two independently generic points
as above contains no third distinct point on any fixed
nonplanar curve. Otherwise a two-dimensional family in the
secant source would map to that curve, contradicting the
rank bound. The points and joining lines here can be taken
on the smooth open sets of the first two curves. All claims
also apply through finite covers of the curves.

#pagebreak()
= Tangent planes of a space curve

For clarity, a tangent plane here means any plane containing
the tangent line. These planes to a nonplanar irreducible
curve $C$ form an irreducible surface after taking closure in
the dual space. Indeed they form a pencil at each smooth
point, and a plane cannot contain the entire curve.

At a generic point of $C$, write a local homogeneous lift
$y(t)$. Then $y,y',y''$ are independent, since otherwise
$lin(y,y')$ would have zero derivative in the Grassmannian
and $C$ would be a line. A generic tangent plane $N$ at the
point therefore has ordinary contact of order two. In the
incidence $N y=N y'=0$, differentiation gives
$
               (dif N)y=0, quad (dif N)y'+(N y'')dif t=0.
$
Thus the plane map from this incidence is immersive there.
At a generic smooth point of the dual surface, its tangent
space is defined by $(dif N)y=0$, recovering $[y]$ uniquely.
This proves both uniqueness of the generic point of tangency
and distinctness of the dual surfaces for distinct curves.

The dual surface is not contained in the family of planes
through any fixed point. Otherwise the same tangent-space
calculation would give that fixed point as the generic
contact point. Consequently a generic tangent plane avoids
any prescribed finite list of points and is transverse to
all other curves in a prescribed finite list of distinct
nonplanar irreducible curves. It also meets the original
curve transversely away from its one ordinary tangency.
One can always exclude singular points and exceptional
direction values of the finite covers here.

#pagebreak()
= If the linked tuples have dimension three

Each linked tuple lies projectively in a unique plane.
Each plane gives only finitely many tuples, since all
$C_i$ are nonplanar. Thus a counterexample to the curve lemma
has an irreducible three-dimensional family dominating plane
space, including a choice of the projective coefficients in (4).
In such a family *every triple* of the $y_i$ varies independently
and generically. In fact its three directions determine the
plane and there are only finitely many choices left. These
arguments use constructible sets, so the projections contain
dense open subsets of their targets.

We will use that it is impossible on this family to have
$s_1+s_2=s_3+s_4=0$ identically, in any ordering.
This would give
$
                      [y_1-y_2]=[y_3-y_4].
$
The left side varies in dimension two over generic $y_1,y_2$.
To verify this, the two affine tangent directions and
$y_1-y_2$ must be independent generically. Otherwise fix
$y_1$ and project $y_2-y_1$ away from the tangent vector of
$A_1$ to the projectivization of the three-dimensional
quotient. The derivative along $A_2$ would vanish identically.
This would put $A_2$ in an affine plane, contrary to
nonplanarity of $C_2$. The rank assertion follows.

Now hold a generic $y_3$ fixed. The left side still varies
in dimension two by independence of triples, whereas the
right side varies in dimension at most one. This proves
the impossibility.

#pagebreak()
= Coalescing two directions

Suppose $C_1=C_2$. We specialize the first two points towards
a common generic direction $p$ of that curve. Use arbitrary
local sheets of $A_1,A_2$ over a common open arc, avoiding
all exceptional values. Hold $[y_1]=p$ fixed and take
$[y_2]$ approaching $p$ with a simple local parameter $t$
vanishing at collision. Hold $y_3$ independently generic.

The limiting plane is spanned by the tangent at $p$ and
$[y_3]$. It is a generic tangent plane because projection
of $C_3$ away from the tangent line is nonconstant. Thus
the limiting fourth direction is distinct from $p,[y_3]$.
Indeed intersections away from $p$ are transverse, and
only the first two points can coalesce at $p$ since contact
there is ordinary. If another direction curve is different
from $C_1$, it misses a generic $p$ altogether. There is
no collinearity of the three distinct limiting points by
the trisecant observation. The limiting $y_4$ is a regular,
nonzero affine value and continues holomorphically, by
transversality and genericity of the limiting plane.

To spell out this specialization, the projection to the
first three affine curves contains a dense open set. For
generic $y_1,y_3$ the missing $y_2$ values are finite.
The plane through the three directions extends analytically
at zero by dividing the wedge of their representatives by
$t$. All transverse choices of the fourth point extend on
a small disk, in finitely many sheets. If $C_4=C_1$, the
two local plane intersections at the tangency have already
been used. If $C_4=C_3$, the transverse intersection at
$[y_3]$ is already used. Neither may be repeated because
any three directions in the linked tuple are independent.

#pagebreak()
= The orders at collision

Along one of the transverse sheets, take the four signed
three-by-three minors $c_i$ of the columns $y_i$, using a
fixed generic projection of their plane to three vector
coordinates. They give the dependence at nonzero $t$.
The minors $c_1,c_2$ are units. Of $c_3,c_4$, both vanish
and $c_4$ vanishes simply since the third direction is
off the tangent line at collision. A contributing sheet
has no minor identically zero.

At least one sheet satisfies the cube-root identity
$
                     sum_i root(3,c_i)=0
$
identically after adjoining $t^(1/3)$, with choices of roots.
Indeed a finite union of zero sets of nonzero analytic germs
cannot cover the punctured disk. Equivalently one may take
a sequence from the given family tending to zero and pass
to fixed choices. If $c_3$ vanished to order greater than
one, the nonzero term of order $1/3$ from $c_4$ would have
no partner. Thus it too vanishes simply.

Separating integral from fractional powers now yields
$c_1+c_2=c_3+c_4=0$ after cubing the pair equalities.
In particular the two affine differences are parallel.
This must hold generically in the given family. To check
this last point, if parallelism were a proper condition
there, the parallel part would project to dimension at
most two in the triple product. For generic $y_1,y_3$
we could exclude the remaining finitely many $y_2$ and
apply the same argument using only the nonparallel family.
The resulting sheet would contain nonparallel tuples
approaching zero, a contradiction.

Thus this case contradicts page sixteen. This proof allows
the two affine lifts to have different weights and to come
from different affine curves over the common direction curve.

#pagebreak()
= Two descriptions of the same affine crossing

It remains to exclude four distinct $C_i$. By page sixteen
we may normalize $s_1+s_2=1$ in (4) generically. We get
$
 z=s^3 y_1+(1-s)^3 y_2
         =t^3 y_3+(1-t)^3 y_4, quad s,t in.not {0,1}.
$
The triples $(y_1,y_2,s)$ and $(y_3,y_4,t)$ are each dominant
in their respective parameter spaces. Indeed for the first
triple the image has dimension at least two. If it had
dimension two, its projective crossing directions $[z]$
would vary in dimension at least two by the rank calculation
for secants on page fourteen. Over generic such triples we
would have a one-dimensional family of pairs $y_3,y_4$ giving
secants through that direction. This contradicts the bound
of one on the dimension of directions admitting a positive
dimensional family of secants. Interchange the pairs for
the other assertion.

Both parametrizations of $z$ therefore sweep the same
irreducible hypersurface in $CC^4$. The rank is three since
it is already three after projectivizing on the generic
secants. At a generic smooth point take its affine tangent
normal $N$ up to scale, a covector in projective three-space.
Differentiating both parametrizations gives
$
 N (y_i)'=0 quad "for all" i, \
 N z=s^2 N y_1=(1-s)^2 N y_2=t^2 N y_3=(1-t)^2 N y_4 .
$
Here primes are along the respective affine curves.
The common value is nonzero since
$y_1,(y_1)',y_2,(y_2)'$ are independent at generic points by
skewness of the projective tangents.

#pagebreak()
= A normal approaching the dual surface

The normal $N$ varies in dimension three. Indeed, except
for at most one exceptional projective covector per curve, $N y_i$
is nonconstant on that affine curve, since the vectors span
$CC^4$. The exceptional covectors cannot be generic normals.
A fixed generic normal would contradict the displayed
identities for arbitrary generic $y_1,y_2,s$. For other $N$
the critical point conditions $N (y_i)'=0$ give finitely many
choices on the smooth curves, and then the nonzero value
identities give only finitely many $s,t$.

In particular the pairs $(y_1,N)$ are dense in the
three-dimensional incidence $N (y_1)'=0$ over a smooth open
set, irreducible by its projective plane fibers. Approach
a generic pair there where also $N y_1=0$. Such pairs give
the tangent planes to $C_1$ discussed on page fifteen.
Use a sequence of generic linked tuples, possible since
a dense constructible image contains a dense open set.
Choose local representatives for $N$ converging to a nonzero
covector $N_0$. Then $N y_1$ tends to zero.

None of the other $N y_i$ can approach zero along a subsequence.
For detail, compactify each $A_i$ on its smooth model. At
a regular nonzero affine limit, where the direction map is
immersive, a zero limit would make $N_0$ tangent to $C_i$,
excluded by distinctness. At poles of the vector functions
avoid annihilating the leading vector, and likewise avoid
the finitely many exceptional nonzero direction values.
At a zero of the affine vector, write it in a local parameter
as $u^a (b+O(u))$, $a>0$, $b!=0$. The critical condition would
give $N_0 b=0$ by taking the leading derivative direction.
Again there are only finitely many such forbidden points.

#pagebreak()
= Completing the curve lemma

The identities on page nineteen imply, with appropriate
choices of square roots,
$
  frac(1,sqrt(N y_1))+frac(1,sqrt(N y_2))
        =frac(1,sqrt(N y_3))+frac(1,sqrt(N y_4)).
$
Indeed choose the four summands to be $s,1-s,t,1-t$ divided
by the same square root of $N z$. Only the first becomes
unbounded in the specialization. This contradiction proves
the curve lemma.

== Its finite consequence

Suppose each $A_i$ has bounded complexity and carries a list
of at most $n$ points. The number of linked tuples chosen from
the four lists is $O(n^2)$, with constant depending only on
the complexity. Indeed the linked locus is constructible of
bounded complexity by (4) and projection. A set of bounded
complexity and dimension at most $d$ in a product of a fixed
number of irreducible curves meets such a grid in $O(n^d)$
points. Take the closure and work component by component.
For a positive dimensional component a nonconstant coordinate
cuts dimension by at least one at every prescribed value.
Induct on dimension, using the zero-dimensional bound at the
end.

For the application we must still explain why a hypersurface
containing many of the arcs can be handled by *curves* of
endpoints. We give an elementary decomposition that allows
all site weights and does not require genericity of the finite
lists on any particular curve.

#pagebreak()
= Extracting products from the arc condition

Fix $F!=0$ of bounded degree on $CC^4$. An arc on $F=0$ has
endpoints obeying the algebraic relation
$
   E(x,y) quad <=> quad
   F(s^3 x+(1-s)^3 y)=0 quad "identically in" s .
$
Use its coefficient equations. Fix $theta=1/100$. Up to
$O(n^(2-theta))$ ordered pairs, the relation on the finite
list $x_1,...,x_n$ is covered by $O(n^(5theta))$ products
$V times W$ of irreducible varieties of bounded complexity,
each containing at least five labels and satisfying $E$
identically.

To prove this, start with all second endpoints assigned to
$W=CC^4$. Within any current variety $W$ with a list of
assigned labels, look for a polynomial in $y$ of degree
at most $deg F$, nonzero on $W$ in the sense of not vanishing
identically, whose zero set takes at least $n^(-theta)$
of the current nonempty list. Remove those labels, assigning
them to the components of the intersection, breaking ties
arbitrarily. Repeat on the remaining list in $W$ until no
such polynomial exists. Process all child lists in the same
way.

At each node there are $O(n^theta log n)$ removals, by
geometric shrinkage. Each gives boundedly many children.
The depth is at most four by dimension drop. Thus the
nonempty terminal lists, including remainders at intermediate
nodes, number $O(n^(5theta))$ and their varieties have bounded
complexity. Empty lists may be dropped. For each fixed first
endpoint $x$ and each terminal list, either $E(x,dot)$ holds
identically on the variety or its solutions take fewer than
$n^(-theta)$ of that list. In the latter case use a single
coefficient equation witnessing failure of the identity.

#pagebreak()
= Why the products use curves

The latter pairs total $O(n^(2-theta))$ by disjointness of
the lists. For a terminal $W$, the condition that $E(x,dot)$
hold identically there defines a bounded-complexity set of
first endpoints. Use a basis of the equations specialized at
all $y in W$ and take irreducible components $V$. Products
with fewer than five available labels in either factor
cost $O(n^(1+5theta))$ pairs in total. This proves the
decomposition.

Every remaining $V,W$ spans $CC^4$ linearly, by the bound
of four labels in a projective plane. We claim that each
factor has dimension one. Suppose $dim V>=2$. At generic
smooth $x in V,y in W$ write
$
                      U=T_x V+T_y W
$
for the sum of affine tangent vector spaces translated to
the origin. At generic $s$, the differential of the arc map
has image spanned by $U$ and $s^2 x-(1-s)^2 y$. It has
rank at most three by $E$. Thus $dim U<=3$. It is at least
three, since otherwise, fixing generic $x$, all generic
tangents of $W$ lie in a fixed two-space $T_x V$, putting
$W$ in an affine plane.

Consequently varying $s$ puts both $x,y$ in $U$. If $T_x V$
has dimension three this contradicts the span of $W$.
Otherwise project $W$ modulo $T_x V$ for fixed generic $x$.
At generic $y$ its derivative lies in the line spanned by
the projected $y$. Thus the projective image is constant,
again contradicting the span of $W$. This proves the claim,
by symmetry. Neither factor can be zero-dimensional since
it is irreducible and contains distinct labels.

#pagebreak()
= The hypersurface estimate

The endpoint curves have nonplanar direction curves, again
by the five labels in each factor. Every pair of products
in the decomposition now costs $O(n^2)$ hits by the finite
consequence on page twenty-one. This totals
$O(n^(2+10theta))$ hits.

Each exceptional arc costs only $O(n)$ hits. Indeed fixing
its two endpoints and one more label puts the fourth in the
plane of these three directions, which has at most four labels.
Thus the number of hits among all arcs on any one hypersurface
is
$
                           O(n^(3-theta)). quad (5)
$
The implied constant may depend on the fixed degree.

== What happens on a partition boundary

At any step partition the four-dimensional affine space by
a nonzero real polynomial $F$ of degree at most $E$, where
$E$ will be a large absolute constant. If both arcs at a hit
are contained in its zero set, (5) applies with the same $n$
at every step. Otherwise one of them has at most $3E$ points
on that zero set by substitution. At most $R$ arcs can
participate at any retained hit point by the projective cap.
The number of retained hits on that boundary is therefore
$
                  O_(E)(n^(3-theta)+n^2 R).
$
We use only original hits throughout. In particular an
additional coincidence created by the projection could not
increase this boundary charge.

#pagebreak()
= Partitioning to a small depth

Use #link(gp)[Guth, Theorem 0.3] on the algebraic curves
of page eight for the $N$ arcs in the current family. With
a polynomial of degree at most $E$, each connected component
of the complement meets at most $C E^(-3) N$ arcs. There are
at most $C E^4$ components by the component bound recalled
in #link("https://arxiv.org/pdf/1410.8871#page=1")[the same paper].
Here $C$ is absolute. Recurse on the subfamily meeting each
cell, covering all remaining hits. It is harmless to count
additional hits between those arcs elsewhere.

Take $E$ so large that
$
            lambda=C E^4 (C E^(-3))^(3/2)<1 .
$
Use $h=floor(c log n)$ steps with $c>0$ fixed so small that
the total node count is
$
                O(n^a), quad a<frac(min(delta,eta,theta),2) .
$
The cost on all boundaries remains subcubic by page twenty-four.
At the leaves sum (2). The $N^(3/2)$ terms with their logarithms
cost at most $O(lambda^h n^3 log n)$ by construction. The other
terms cost $O(n^(3-delta+a))$ even using $N<=n^2$ at each leaf.
All these estimates save an absolute power of $n$. Including
the discarded very rich directions proves the theorem.

The same count applies to the exact contacts where the entire
radial equation vanishes on some disk, since its quadratic
coefficient must then vanish. We have so far used exact incidences.
The next argument transfers the result to sufficiently small
tolerances without thickening the polynomial partition.

#pagebreak()
= A quantitative consequence

Fix $A>=1$. Normalize as in #masks with $norm(p_i)<=1$,
$n^(-A)<=abs(q_i)<=1$, site separations and triangle areas at
least $n^(-A)$. For a triple take either complex contact
$x_0=b plus.minus op("i") R u$ with circumcenter $b$, radius $R$
and real unit normal $u$. At most one *other* label may have
$abs(Q_(i)(x_0))<n^(-A)$, where
$Q_(i)(x)=(x-p_i) dot (x-p_i)$ uses the bilinear dot product.

Order each quartet by label, calling the entries $1,2,3,4$.
Use either contact of the first three. Put $Delta=Q_(4)(x_0)$
and solve
$
        sum_(i=1)^4 C_i (x_0-p_i)=0, quad C_4=1 .
$
Choose absolute powers with
$
            1/(1+epsilon)<beta<alpha<1, quad
            tau=exp(-exp(n^alpha)).
$
For all large $n$, the number of quartets with
$
 abs(Delta)<=tau, quad
 abs(1+sum_(i=1)^3 C_i w_i^2)<=tau
 quad "for some" quad w_i^3=frac(q_i,q_4 C_i) quad (6)
$
is $O(n^(3-epsilon'))$, where $epsilon'=beta(1+epsilon)-1>0$.
For such small $Delta$ all $C_i$ are nonzero, as seen by
taking any three columns $x_0-p_i$. Their bilinear Gram
matrix has entries
$(Q_i+Q_j-norm(p_i-p_j)^2)/2$, with $Q_i=Q_(i)(x_0)$.
Its determinant at zero $Q_i$ is bounded away from zero
by an inverse power of $n$ by separation. This persists for
the indicated errors. All contact coordinates are polynomially
bounded by the area condition, and so are the $C_i$ and
their inverses.

#pagebreak()
= Encoding a near equality

Write $P$ in estimates for a bound $n^(O_(A)(1))$. For each
quartet in (6) take all four-by-four minors of its five-row
matrix of columns $P_i$. Also select three rows consisting
of the first row and two spatial coordinates giving maximal
absolute minor on the first three columns. This minor has
modulus at least $1/P$ by the area hypothesis. Let $c_i$ be
the signed minors on deleting one column in these three rows.
Thus $c_4!=0$.

At the data in (6) all four-by-four minors are $O(P tau)$
and $c_i/c_4=C_i+O(P tau)$. To check this, the imaginary part
of $Q_(4)(x_0)$ puts the fourth site within $P tau$ of the
plane of the first three since $R>=1/P$. Its real part puts
the projected site within $P tau$ of the circle in that plane,
again by the radius bound. Move that one site onto the circle.
There both assertions are exact, and the inverse matrix
identities and the minor bounds give the stated errors.

Use the fixed polynomial
$
  Psi(T_1,...,T_4)=
        product_(omega_i^3=1) (sum_(i=1)^4 omega_i root(3,T_i))
$
over all 81 choices. It has integer coefficients. Indeed the
product is invariant under independent cube-root actions and
its coefficients are algebraic integers fixed by conjugation
in the cube-root field. Use the extra equation
$
                      Psi((c_i q_i^2)_i)=0 .
$
Its residual is $O(P tau)$. At $T_i=c_4 C_i q_i^2$ one
factor is a cube root of $c_4 q_4^2$ times the small sum
in (6), and all others are polynomially bounded.
Replacing the inputs by $c_i q_i^2$ then uses the polynomial
bound for the derivatives of $Psi$.

#pagebreak()
= Keeping only a small subarray

Let $m=floor(n^beta)$ and fix *any* $m$ labels. In the $4m$
real variables of their positions and weights take the sum
of squares of the equations on the preceding page, for all
quartets on these labels satisfying (6) at the given data.
All degrees are bounded absolutely. There are $O(m^4)$
equations and the sum of absolute integer coefficients of
the objective is at most $P$. Its value here is at most
$P tau^2$.

Take a closed rational box containing the given subarray,
with side length $1/M$ where $M=ceil(n^(C_A))$, endpoints
multiples of $1/M$ and $C_A$ sufficiently large. Throughout
the box the sites remain distinct, weights nonzero, no three
sites collinear and no five concyclic. Indeed the separations and
triangle areas stay above half their prescribed lower bounds. Contacts have polynomial
derivative bounds there by solving the two-by-two Gram system
for the circumcenter, normalizing the real cross product and
using $R>=1/P$. So outside the one allowed extra label per
triple, all $abs(Q_(i)(x_0))$ stay above $n^(-A)/2$.
All chosen three-by-three minors stay nonzero as well.

Scale the box to a unit cube, clearing denominators by one
positive power of $M$ of bounded exponent. The integer
objective still has bounded degree, coefficient sum at most
$P$ in absolute values and minimum at most $P tau^2$.
We show that such a small minimum must be zero. Thus all
the listed quartets on these $m$ labels will hold exactly in
one nearby array. Rank three of the four columns gives the
circle and the chosen minors give the affine dependence.
The extra equation then gives (1) by page two.

#pagebreak()
= A minimum gap on a cube

Let $G$ be a nonnegative integer polynomial on the unit cube in
$r<=4m$ variables, meaning integer coefficients and nonnegative
values there. Suppose the degree is at most an absolute integer
$d>=2$ and the sum of absolute coefficients is at most $P$.
A positive minimum must be at least
$
                     exp(-exp(O_(A,d)(m)) log n). quad (7)
$
We include the argument to track the number of variables.

Perturb by adding $z sum_i t_i^(d+1)$ with $z>0$. Along a
sequence $z arrow.r 0$ the minimizers lie in the relative
interior of a fixed face, allowing the whole cube. Restrict
to this face, writing $G_0$ for the restriction and $G_z$ for
the restricted perturbation. There are $l<=r$ free variables.
At these minimizers the relations
$
            t_i^d=-frac(partial_i G_0,(d+1) z)
$
hold for all free coordinates. For each of the $d^l$
monomials with all individual powers below $d$, multiply
by $G_z$ and reduce back to their span using these relations
in a fixed order. Only equality at the minimizers is needed.
With no free variables this is just a one-by-one matrix.

The starting total degree is at most $D=l(d-1)+d+1$.
Each reduction lowers the degree of the affected monomial,
so each path of substitutions has length at most $D$. The
resulting matrix $U(z)$ has entries with common denominator
$B(z)=((d+1)z)^D$. After clearing it the coefficient sums
in absolute values are at most
$
                   (1+P+r)(1+d+d P)^(D+1).
$
Indeed substitution at one step multiplies the coefficient
sum by at most $d P$ in the numerator, and unused steps
cost a factor $d+1$.

#pagebreak()
= The sampling estimate

The determinant
$
              det(B(z) T I-B(z) U(z))
$
is a nonzero integer polynomial by its top $T$ coefficient.
It vanishes at each indicated $z$ and corresponding minimum
$T$ by evaluating the monomial vector, which includes one.
Its absolute coefficient sum has logarithm at most
$exp(O_(A,d)(m)) log n$ by the preceding bound and the
determinant expansion, since the matrix size is $d^l$.
Divide out the largest common power of $z$ and set $z=0$.
The resulting nonzero polynomial in $T$ vanishes at the
original minimum by uniform convergence. Its nonzero roots
have modulus at least the reciprocal of the absolute
coefficient sum, by first removing powers of $T$. This
proves (7).

Since $beta<alpha$, the upper bound $P tau^2$ is below (7)
for large $n$. The exact theorem therefore bounds the number
of listed quartets on *each* $m$-subset by $O(m^(3-epsilon))$.
Averaging uniformly over these subsets, each quartet occurs
with probability $binom(m,4)/binom(n,4)$. Thus their number
in the whole array is
$
   O(n^4 m^(-1-epsilon))=O(n^(3-epsilon')) .
$

The double exponential tolerance is deliberate. In the proof
of (1) in #masks one can use $tau$ here instead of
$exp(-n^B)$ for both quadratic tests, at an additional factor
$exp(O(n^alpha))$ on the counting bound. Indeed each ignored
logarithm costs at most $exp(n^alpha)$ and the Cauchy lower
bound on the other disks loses at most $exp(n^alpha)+O(n^2)$
in the logarithm using the quadratic coefficient. A fixed
factor tightening of the tolerance allows perturbation.
Thus this change preserves a strict base saving whenever
there are linearly many bounded masks. The incidence bound
alone does not produce those masks.
