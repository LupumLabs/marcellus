#set document(title: "Classifying Coulomb equilibrium curves by contacts and radicals")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let cc = link("maxwell-contact-curves.typ")[the contact curve argument]
#let cf = link("maxwell-conformal.typ")[the conformal span theorem]
#let mc = link("maxwell-mirror-circles.typ")[the circle and mirror estimates]
#let mm = link("maxwell-mirror-motion.typ")[the motion argument]
#let ri = link("maxwell-radical-incidence.typ")[radical incidence]
#let cast = link("https://arxiv.org/pdf/2510.11865#page=6")[Castelnuovo's bound]
#let PP = math.bb("P")
#let ord = math.op("ord")
#let deg = math.op("deg")
#let rank = math.op("rank")
#let re = math.op("Re")
#let im = math.op("Im")

= A classification for large signed arrays

Take $n$ distinct sites $p_i in RR^3$, no three collinear
and no five concyclic, and arbitrary nonzero real $q_i$.
Consider the complex system with the bilinear dot product
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
                sum_i frac(q_i,r_i^3)(x-p_i)=0 .             quad (1)
$
For a curve of solutions take the projective closure of
its projection
$
                     x mapsto [1:x:x dot x].
$
We always take irreducible curves. Real physical solutions
use $x in RR^3$ and positive $r_i$.

*Theorem.* For all sufficiently large $n$ every projected
curve is of one of the following two types.

+ A conic or complex line. The labels partition into
  quartets, each separately in equilibrium along the curve
  on the given lift. There are at most $frac((n-1)(n-2),3)$
  such curves.
+ A curve of degree at least three in a real mirror,
  a plane or sphere in the affine chart. The sites pair up by its reflection or
  inversion, with $q_i/r_i+q_j/r_j=0$ on the given lift
  for each pair. There are at most four such mirrors.

In particular, for all sufficiently large *odd* $n$ the
complex system is finite. For real arcs the first case
gives ordinary circles or lines. A mirror in the second
case must pair opposite signs on a physical arc.
These are necessary conditions. A mirror with cancelling
potential still requires the normal equation.

The threshold in the theorem is absolute. We do not
estimate it. No height, quantitative margin, regularity
or genericity of the strengths is required.

#pagebreak()
= The local consequence and the mechanism

Let $K$ be any compact set of nonisolated physical
equilibria where the spatial derivative of the field
has rank two. Under the same incidence hypotheses,
arbitrary sufficiently small perturbations of sites
and strengths have at most
$
                       C n^2 2^(n/2)                         quad (2)
$
isolated physical equilibria in a neighborhood of $K$.
If the original array has no complete cancelling mirror
on the physical sheet, the local count is at most
$C n^C$. These bounds hold for every $n$ with absolute
constants. The neighborhoods need not be uniform.
We deduce this from #mc at the end.

The proof of the classification compares two degrees.
We use #cc with an adjusted interpolation order, giving
an $O(n^2)$ upper bound outside complete mirrors. For a
nonconic curve we split the labels into connected blocks
by contacts with the distance divisors. Each block
separately solves (1), by the same pole removal as in
#cf.

The new lower bound uses the radicals as sections, in the
spirit of the linear series on pages three to six of #mc
and the use of projective lifts in #ri. Within a block of
$b$ labels the radicals have span of dimension at least
$b/4$. Their zeros are simple on the normalization and
lie at ramification points of the projection to position
space. We show the products of two radicals span at least
$c b^(3/2)$ dimensions. The key is a matrix of evaluations
at contacts. Squaring its entries drops its rank to
at most five. This forces a large invertible submatrix
with *no zero entries*.

Castelnuovo and Riemann–Hurwitz then force degree at least
$c b^(5/2)$ for large $b$. Applying the upper bound with
$b$ in place of $n$ gives the classification. This is a
paper argument.

#pagebreak()
= Compactification and contacts

Write
$
 B((h,y,w),(h',y',w'))=h w'+h'w-2y dot y', \
 X_i=(1,p_i,p_i dot p_i), quad
 Q={Z=[h:y:w] in PP^4 : h w=y dot y}, quad
 g_i (Z)=B(X_i,Z).
$
On the affine chart $h=1$ we have $g_i=r_i^2$ on the
lift. Let $C$ be the projected curve, $Y$ its normalization,
$d=deg C$ and $g$ its genus. It is a curve since the
radical cover is finite over the affine open set in (1).
Use the compact normalization of the lifted curve when
continuing the $r_i$. It maps onto $Y$.

Recall the boundary argument of #cc. In a local projective
frame choose $R_i=sqrt(h) r_i$ on a punctured branch, so
$R_i^2=g_i$. At any contact, meaning a point where some
$g_i$ vanishes, scale the vector $(q_i/R_i^3)_i$ by its
largest absolute entry. A subsequential limit is nonzero
and supported on the incident labels. The equation before
passage to the limit is
$
 y sum_i q_i/R_i^3 = h sum_i q_i p_i/R_i^3 .
$

At infinity a contact requires $y!=0$. Then
$y dot y=0$, so $re y, im y$ are independent, and all
incident labels lie on the real line $2 p dot y=w$.
There are at most two. The limiting coefficients sum
to zero, and their combination of the $p_i$ is parallel
to $y$, since the same parallelism holds before taking
the limit. A nonzero real site difference cannot be
parallel to a null vector. This excludes every contact
at infinity, including a single incident label.

At a finite real point only a site could give a contact.
Its one singular field term diverges in Hermitian norm
since $norm(x-p_i)>=abs(r_i)$, while all others stay
bounded. This too is impossible.

#pagebreak()
= Four labels and three coordinates

At a finite nonreal contact the incident sites lie on
the circle with center $re x$, radius $norm(im x)$ and
normal $im x$. Thus there are at most four. Since the
limiting point $x$ is outside the complex plane of that
circle, the limiting coefficients sum to zero and give
an affine dependence. There are exactly four incident
sites. Their affine dependence $c$ is unique up to scale
and has no zero entry. Also $sum c_i X_i=0$ since squared
norm is affine on the circle.

Any three of the incident $x-p_i$ are independent, by
noncollinearity and the same plane argument. Hence any
three incident $g_i$ are local coordinates on $Q$.
All four have the same positive order $a$ at the point
of $Y$ by the full support of every limit on page three.
There are only finitely many possible contact positions,
two per triangle before imposing the fourth site.
In particular the full projected solution set has
dimension at most one, since any higher-dimensional
projective component would meet $g_i=0$ in positive
dimension. Here we take closure from the open system,
so its boundary consists of limits of solutions. The
finite radical cover gives the same dimension bound
before projection.

== An upper bound on the order

Number the incident labels $1,2,3,4$ temporarily. Put
$t=r_4$ and $u_j=r_j/t$ for $j<=3$. The quotients have
nonzero finite limits on the lifted branch. Solve for
$x=x(t,u)$ using just the three coordinates
$
                     g_j=t^2 u_j^2, quad j<=3.
$
Locally the other, nonincident radicals are analytic
functions of $x$ with the prescribed limiting signs.
Multiply the vector equation by $t^3$. At $t=0$ the
Jacobian in $u$ has columns
$
                      -3 q_j u_j^(-4)(x-p_j).
$
It is invertible. Hence $u$ and $x$ are analytic functions
of $t$ on this branch.

#pagebreak()
= Normalization and separate blocks

The fourth equation $g_4=t^2$ holds identically in that
disk, since it holds along the given nonconstant branch
tending to zero. The same is true of the equations of
$C$. Thus the disk maps nontrivially into $C$ and lifts
to $Y$ through the given branch. To see the last detail,
outside a discrete set of parameters the image is a
smooth point of $C$, and along the original branch those
points converge on $Y$ to the selected point. Extension
also follows from the local parametrization of a curve
branch by its normalization. Consequently $a$ divides
two, even if the original lifted parameter was ramified.

Join two labels by an edge if they share a contact on
$C$. Call the connected components blocks. Each contact
joins its four labels and every label occurs, since
$g_i$ is a nonzero section of positive degree on $Y$.

Each block $J$ separately satisfies
$
                  sum_(i in J) frac(q_i X_i,r_i^3)=0.         quad (3)
$
Indeed in a local frame consider the sum with $R_i$ in
place of $r_i$. Away from contacts it is bounded. At a
contact of the block, use $h=1$ and subtract a multiple
of $c$ from the incident coefficients to cancel the
fourth. This preserves the sum of the lifted columns,
and the field contribution of the quartet is unchanged
since $c$ is an affine relation. The remaining three
coefficients are bounded because their columns $x-p_j$
are independent and the nonincident terms stay bounded.
This proves boundedness of the local sum.

The square of each coordinate of that sum is a holomorphic
section of the pullback of $cal(O)_Q (-3)$ on the compact
lifted normalization, as in #cf. Negative degree forces
vanishing. This proves (3), which implies the field
equation (1) on the block alone.

#pagebreak()
= Square classes and conics

Group the labels by square classes of $g_i/h$ in the
function field $CC(C)$. At a contact all four belong to
the same class. Indeed (1) separates by characters of
the multiquadratic extension, since quotients of two
radicals are fixed by all sign automorphisms exactly
when their squared ratio is a square in the base field.
A nonempty proper subset of the quartet in such an
equation cannot cancel its poles by independence of
any three incident columns. Thus a block lies in a
single square class.

If $a$ is odd, the entire square class consists of the
four incident sites. Any further member would have odd
order there too. Thus the quartet is a block, and (3)
shows that the ratios $r_i^3/r_j^3$ in it are constant.
So are the ratios $g_i/g_j$. Consequently $C$ lies in
a plane. Indeed the four $X_i$ span three dimensions,
and two independent linear forms in their span vanish
on $C$, identifying columns with forms by $B$. The
quadric $Q$ contains no projective plane since a totally
isotropic subspace in five dimensions has dimension at
most two. Hence $d<=2$.

If $d<=2$, the curve is smooth. Every $a$ is then one
since three incident $g_i$ give local coordinates and
all have the same order. Thus the labels partition into
quartets as above. One quartet containing a specified first
label is determined by two of its other three labels
since no five sites are concyclic. There are at most
$binom(n-1,2)/3$ possibilities for that quartet.

The next page shows that each such quartet determines
one plane in which to take the section of $Q$, when
$n>=8$. One must allow for a plane section splitting into
two complex lines. A complex line can occur even for
arbitrarily large arrays satisfying the incidence
hypotheses.

#pagebreak()
= A unique plane per quartet

Assume $d<=2$ and $n>=8$. For a quartet let $W$ be the
real three-space spanned by its $X_i$. It has signature
$(1,2)$ since two distinct columns span a plane of
signature $(1,1)$. If $L$ is the complex vector space
under the span of $C$, then $W_(CC) ∩ L^perp$ has dimension
two since the four distance forms are proportional and
nonzero along $C$. Moreover every ratio $g_i/g_j$ in
the quartet has positive real cube by (3).

For a conic, $L^perp$ itself is this two-space. It lies
in the complexified spans of two different quartets,
which are distinct. Indeed a three-space through three
site columns can contain only sites on their circle.
Hence $L^perp$ is the intersection of these two spans
and is defined over the reals. All the ratios are then
real and therefore positive.

For a line, $L$ is totally isotropic. Its projection to
$W_(CC)$ has rank one, spanned by $v$, say. Its kernel is
a null line in the nondegenerate two-space $W_(CC)^perp$.
The projection of $L$ to this latter space lies in that
same null line by orthogonality. Thus $v$ is null, and
the ratios are $B(X_i,v)/B(X_j,v)$.
Among four values whose ratios have positive real
cubes, two have positive real ratio $a$. Then $v$ is
perpendicular to $X_i-a X_j$, a real vector of negative
square. The orthogonal plane in $W$ has signature
$(1,1)$, so both its complex null lines are real.
Again all the ratios are positive.

The relation (3) and its uniqueness on a quartet determine
the cubes of the ratios, and hence the ratios. Its two
independent proportionality equations cut one plane in
projective four-space. This gives at most two curves and
proves the stated count for $d<=2$.

#pagebreak()
= Why complex lines must be allowed

For each of any finite number of distinct positive
numbers $a$, take the circle in coordinates $p=(u,v,w)$
$
         v=0, quad p dot p=2 a u.
$
Choose four distinct
nonzero sites on each. These circles meet only at the
origin. Avoid all lines through two earlier choices and
all circles through three earlier choices already containing
a fourth site. At each step only finitely many points are
excluded, since the current circle contains at most three
earlier sites. Thus the array can satisfy both incidence
hypotheses.

For each quartet choose its nonzero real affine relation
$c$ and put $q_i=c_i norm(p_i)^3$ on that quartet.
Use the complex position
$
                   x=t(1,upright(i),0).
$
For a site on the circle indexed by $a$, the squared
distance is
$
      p_i dot p_i-2 t (p_i)_1=norm(p_i)^2 (1-t/a).
$
The roots $r_i=norm(p_i) sqrt(1-t/a)$ with common sign
on each quartet therefore give (1) identically away from
the finitely many contacts. The conjugate line works too.

These lines pass through the physical equilibrium at zero
but contain no real arc. There the derivative on the
physical sheet annihilates both complex line directions.
Being real symmetric and traceless it must vanish, since
its real kernel has dimension at least two. The local
estimate in (2) does not apply at that point.

For any projected complex line in the classification
the plane argument on page seven likewise puts a real
null line $[v]$ on it, since the other component of a
vector of $L$ lies in the kernel there. The real form of
$Q$ contains no projective line, by signature $(1,4)$.

#pagebreak()
= Ramification for a nonconic

Henceforth suppose $d>=3$. At every contact the order
$a$ is two by pages five and six. In particular all zeros
of each $g_i$ on $Y$ have order two. Their reduced number
is $d/2$ per label. Since exactly four labels occur
together, $Y$ has $n d/8$ distinct contact points, counted
on the normalization.

At each such point the map to $Q$ has zero differential.
Indeed three incident $g_i$ give local coordinates in
the affine chart and all vanish to order two. A generic
linear projection to $PP^1$ of degree $d$ thus has
ramification at least one at each of these points.
Riemann–Hurwitz gives
$
                      g>=1-d+frac(n d,16).                  quad (4)
$
In particular if $d$ is bounded then so is $n$,
by the plane genus bound $g<d^2/2$ after a generic
birational projection to a plane.

== Sections on one block

Take a block $J$ of size $b$. It cannot have size
four by the plane-section argument, so $b>=5$.
All the $g_i$ for $i in J$ have pairwise square
ratios in $CC(C)$. As on page five of #mc we can
write
$
                          s_i^2=g_i
$
for sections of a single line bundle $L_0$ of degree
$d/2$ on $Y$. Indeed take the canonical section for
half the zero divisor of a fixed $g_j$ and multiply
by square roots of $g_i/g_j$. The square bundle is
the hyperplane bundle. The $s_i$ have no common zero.

In a local frame at a contact, chosen by taking a
square root of a nonvanishing frame from $Q$, the four
incident sections have simple zeros and every other
section has derivative zero. This follows from the
zero differential of the map and the nonvanishing of
the other sections.

#pagebreak()
= A matrix of evaluations at contacts

Let $r$ be the dimension of the span of the block
sections $s_i$. At contacts in this block take the rows
of first derivatives just described. They have exactly
four nonzero entries and their supports cover $J$.
A basis chosen from them must cover $J$ as well.
Every linear relation among the sections is killed by
all rows. Thus
$
                              r>=b/4 .
$

Fix $i in J$. Evaluate the $b$ sections on the $d/2$
points of $Y$ where $s_i=0$, with a frame at each.
The resulting matrix $M$ has the following properties.

+ Its rank is $r-1$. A section in the span vanishing at
  all these points is a multiple of $s_i$, since their
  divisor is exactly its zero divisor with simple zeros.
+ There are exactly four zeros per row, on the incident
  labels of that point.
+ Squaring entries separately gives a matrix of rank at
  most five. Its entries up to row scales are $g_j$ at
  the projected points, evaluations of linear forms in
  five variables.

We need an invertible submatrix in which every entry is
nonzero, even the off-diagonal entries. This is not a
consequence of the first two properties alone. A square
matrix with all ones off the diagonal and zeros on the
diagonal already shows the issue for a single forbidden
entry in each row.

*Matrix claim.* For $b>=8$ the matrix $M$ contains such
a submatrix of size at least $sqrt(b)/25$. The proof uses
no quantitative information on its entries.

#pagebreak()
= Proof of the matrix claim

Choose an invertible square submatrix of size $r-1$.
Omit columns with more than eight zeros and retain
independent rows to get an invertible submatrix of size
$
                      s>=(r-1)/2>=b/16 .
$
Every row has at most four zeros, every column at most
eight, and the rank bound on the entrywise square persists.

Take a largest invertible submatrix $P$ with no zeros
inside this new square matrix. Write $k>=1$ for its size.
Delete every row containing a zero in its chosen columns
and every column containing a zero in its chosen rows.
This retains $P$, and the matrix $T$ left has rank
at least $s-12k$.

Write $A$ for the columns of $T$ indexed by $P$ and $B_0$
for the corresponding rows, in the same order. Set
$
                           Z=A P^(-1) B_0 .
$
Then $rank Z<=k$. At every position where $T$ is nonzero,
$T$ agrees with $Z$. This is automatic on chosen rows
and columns. Else the bordered minor would be nonzero by
the Schur complement formula if the two entries differed,
and it would have no zero entries by the deletion rule.

Denote entrywise squaring by a superscript $circle.stroked 2$.
Then $T-Z$ and $T^(circle.stroked 2)-Z^(circle.stroked 2)$
have exactly the same support, since discrepancies occur
only at zeros of $T$. The latter rank is at most $5+k^2$,
by expanding a rank decomposition of $Z$. Each row has
support size at most four, so at most $4(5+k^2)$ columns
are nonzero. This also bounds $rank(T-Z)$. Therefore
$
                  s<=13k+4(5+k^2)<=37 k^2 .
$
Together with $s>=b/16$ this gives $k>=sqrt(b)/25$,
proving the claim.

#pagebreak()
= Derivatives of products

We prove that the products $s_i s_j$ on a block of size
$b>=8$ span dimension at least $b^(3/2)/3200$.
For each $i$ choose the minor given on pages ten and
eleven. Its row set $R_i$ consists of contacts containing
$i$. Its column set $D_i$ avoids the incident labels of
*every* point in $R_i$.

Split $J$ randomly into two parts $A,B_0$, independently
with equal probabilities. Use rows at the contacts whose
incident labels all belong to $A$, and columns indexed
by $i in A,j in B_0$. The matrix entries are the first
derivatives of $s_i s_j$ in the frames of page nine.
On a retained row $P$,
$
                (s_i s_j)'(P)=s'_i (P) s_j (P) .
$
Indeed $j$ is not incident. Thus each row has support
in only four column groups, grouping by $i$.

Fix $i$. The expected number of retained rows in $R_i$
is $abs(R_i)/16$. Given the entire assignment of the
incident labels of $R_i$, the labels in $D_i$ are still
independent fair choices. If any rows were retained then
$i in A$. On those rows with columns $j in D_i$ the
evaluation matrix has full row rank by the chosen minor.
Pick a column basis. On retaining the columns of this
basis assigned to $B_0$ the rank is at least their number,
since the factors $s'_i (P)$ are nonzero. The expected
rank for the column group indexed by $i$, counting zero
when absent, is therefore at least $abs(R_i)/32$.

The rank of the whole matrix is at least one fourth
the sum of the column group ranks. Indeed any row basis
chosen from its rows spans after each projection and
each basis row contributes to at most four groups.
Taking expectations gives the asserted bound, since
the matrix rank cannot exceed the dimension of the
span of the sections.

#pagebreak()
= The lower bound for degree

Use all products of two block sections, including squares.
These are sections of the hyperplane bundle and give a
base-point-free map to projective space. Let $r_2$ be the
dimension of the span of the image in projective space.
By page twelve $r_2>=b^(3/2)/3200-1$. Let $e$ be the
degree of the map to this image.

The squares alone recover the linear projection given
by $g_i$ for $i in J$. The $X_i$ in this block span at
least four dimensions since any five are not concyclic
and no three are collinear. If they span five, they recover
the position on $Q$ and $e=1$. Otherwise the four-space
is nondegenerate, containing a plane of signature $(1,1)$,
so projection is from a point off $Q$. It has degree two
on $Q$, branched on a smooth quadric, as one sees by
solving for the omitted coordinate. Hence $e<=2$.

The image by products has degree $d/e$. For $r_2>=3$,
#cast applied in its span bounds its geometric genus by
$
                         frac((d/e)^2,2(r_2-1)).
$
If $e=2$ then projection by the squares also has degree
two on $C$, so the normalized image is the normalization
of the projected curve by squares. Its degree in that
projection is $d/2$. It cannot be contained in the branch
quadric, and the double cover on normalizations ramifies
only above the zeros of the pulled-back branch quadratic.
Total ramification is at most $d$.

By Riemann–Hurwitz in this case, and directly for $e=1$,
$
              g <= frac(d^2,2(r_2-1))+d.
$
Combine with (4) for $n>=64$. For all sufficiently large
$b$, with an absolute $c>0$,
$
             d>=frac(n(r_2-1),16) >= c n b^(3/2)
                                >=c b^(5/2) .                quad (5)
$

#pagebreak()
= The upper estimate outside complete mirrors

We record precisely how we use #cc. For $b$ sites with
the stated incidence hypotheses, the projected equilibrium
curves *outside the complete mirror exception* have total
degree $O(b^2)$. This improves the cubic version on page
one there by taking a fixed interpolation order in its
second cut. We give the details so the change in exponent
is explicit.

Use the first surface of pages five and ten of that note,
with sum of component degrees at most $498 b$.
For one component of degree $s$ not equal to a rich
mirror, the local jet count on page nine there is
$
   frac(m^2,2) frac(r R,1.5r+R)+6r m
     <= (3r+R)m^2 (1/17.4+0.0002)
$
for every integer $m>=10 000$. Here $r$ is its local
multiplicity and $R$ the corresponding sum of tangent
multiplicities. The proof of that estimate uses a local
quotient of the jet space and an integer cut at
$floor(frac(m R,1.5r+R))$. The homogeneous quotient bound
$r(j+1)$ is also valid for $j<r$, by comparison with
$binom(j+2,2)$. The error term only needs $m>=10 000$,
independently of $s$.

Use (6) of that note, the bound on $sum(3r+R)$, unchanged.
In particular we use the estimate for the number of
rich reflection classes proved on its pages eighteen to
twenty-one. For all sufficiently large $b$ the total
cost on this component is less than
$
                 0.0308 s b^2 m^2.
$
Instead of $m=10 000s$, take
$m=2 000 000$ and interpolation degree $e=498 000 b$.
As $s<=498 b$, the available dimension
$s(e-s)^2/2$ exceeds $0.0309 s b^2 m^2$. And
$e=0.249 m b<m b/4$, as required by the orders argument.

#pagebreak()
= From blocks to all labels

The second cut therefore gives total degree at most
$498 000 b dot 498 b$ outside the rich mirrors. On rich
mirrors, pages eleven and twelve of #cc already give
$O(b^2)$ except for complete cancellation. In that exception
all labels are paired by reflection in the mirror and
the potential of each pair vanishes identically on the
chosen lift. A curve that lies in this mirror obeys the
pairwise cancellation on every equilibrium lift there,
by the local tangential differential test on page twelve
of that argument. This is precisely where the upper
estimate needs an exception.

For bounded $b$, a bound depending only on $b$ follows
from ordinary Bézout after clearing (1) and adjoining
$x dot x$, then projecting. On the open set the map is
finite, and components on the excluded divisors are
discarded. Thus the same absolute order $O(b^2)$ suffices
outside the exception after enlarging the constant.

Apply this result to each connected block of our nonconic
curve. Equation (3) puts $C$ among the projected equilibrium
curves of that block. By (5) there is an absolute $b_0$
such that a block of size $b>=b_0$ must give complete
mirror cancellation. A block of size $b<b_0$ would bound
$d$ absolutely by Bézout, even in the mirror case.
By (4) this bounds $n$ absolutely as well.

Consequently for large enough $n$ every block has such
a mirror. The mirrors agree since two distinct projective
hyperplanes in projective four-space would put $C$ in
a plane, contrary to $d>=3$. Their pairings together
give complete cancellation for the original array.
This proves the nonconic alternative. The assertion
about odd $n$ follows since every positive-dimensional
component would require either a partition into quartets
or a pairing, and the zero-dimensional part of the
algebraic system is finite.

#pagebreak()
= At most four mirrors

Write $Y_i=X_i/q_i^2$. For any paired labels on a
nonconic curve the difference $Y_i-Y_j$ is perpendicular
to the curve by cancellation. Since the curve spans its
mirror hyperplane, that difference is a normal. It has
negative square. Reflection in the hyperplane interchanges
the two vectors, so it induces a fixed-point-free
involution on the weighted columns.

Consider two distinct such mirrors, with normals $u,v$.
Their pairings have no common edge since a pair determines
the normal line. The union of the pairings is a union
of even cycles of length at least four. The columns of
any one cycle lie in the span of one column and $u,v$
by the reflection formulas. A three-space contains at
most four columns by the incidence hypotheses. Therefore
all cycles have length four.

The two reflections commute on the column span. It
contains $u,v$ as pair differences, so the first
reflection preserves the minus line of the second there.
Since those lines differ it must fix that line pointwise.
This makes $u,v$ orthogonal. In signature $(1,4)$ the
pairwise orthogonal negative normals number at most four.

For real physical arcs, $r_i,r_j>0$ require $q_i,q_j$
to have opposite signs on every such pair. The mirror
reflection is exactly the ordinary plane reflection or
sphere inversion, as in (2) of #mm. Pair cancellation
on the arc implies cancellation on the whole mirror
since the two squared-distance forms are proportional
there. No site is fixed on the mirror, as each has a
distinct finite partner.

The classification of (1) allows all complex signs. At
a fixed real array its mirror count uses only the weighted
columns and is independent of the signs of the radicals.
The physical sign condition is an extra requirement.

#pagebreak()
= Births near the nonisolated rank-two locus

At a point of $K$, two independent field equations cut
out a smooth local analytic graph over one coordinate.
The remaining equation vanishes on a sequence approaching
the point and hence identically on that graph. This
supplies a real arc with a unique complex germ. In
particular the projected curve has a real arc and is
defined over the reals. A real conic here is a circle or
line in the physical chart, as on page seven of #mc.

For sufficiently large $n$, apply (1) of #mc to the
conic part of $K$. Apply (2) of that note once per
complete physical mirror for the remaining points.
These applications can be made on compact sets. In
detail each point has a neighborhood in which the whole
physical zero locus lies on the same smooth arc. Its
projected algebraic closure is locally fixed. Subdivide
$K$ by the projected curves, of which there are only
finitely many by finite type and the dimension bound.
These pieces are relatively open and closed in $K$.
There are at most four groups of nonconic pieces by
page sixteen, giving (2). The bounds concern all
sufficiently small perturbations, including ones
destroying the original global incidences.

For bounded $n$ the uniform Bézout argument on page
six of #mc applies since the derivative has rank at
least two near $K$ for all nearby arrays. All constants
in (2) can absorb these bounded exceptions. The same
argument and (1) of that note give the polynomial claim
when a complete physical mirror is absent.

This does not bound the total number of isolated
equilibria in arbitrary space. In particular, the
classification concerns actual positive-dimensional
components. The local count does not treat splitting
near rank-zero points, coalescence of sites, vanishing
charges, or limiting arrays outside the incidence
hypotheses. Even where it applies, the size of the
neighborhood available for perturbations may depend
on the entire original configuration.
