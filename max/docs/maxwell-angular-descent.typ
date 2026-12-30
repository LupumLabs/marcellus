#set document(title: "Counting the splitting of singular Coulomb circles")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.0pt, lang: "en")
#set par(leading: 0.65em, spacing: 0.86em)
#show heading: set text(fill: rgb("#18494a"))
#let mm = link("maxwell-mirror-motion.typ")[the mirror motion argument]
#let mc = link("maxwell-mirror-circles.typ")[the circle argument]
#let rz = link("maxwell-rank-zero.typ")[the rank-zero argument]
#let sh = link("maxwell-small-hessian.typ")[the small-Hessian estimate]
#let jo = link("maxwell-order.typ")[the order bound]
#let sp = link("maxwell-splitting.typ")[one-site splitting]
#let hp = link("maxwell-harmonic-planes.typ")[the plane argument]
#let ord = math.op("ord")
#let grad = math.nabla
#let PP = math.bb("P")
#let rank = math.op("rank")
#let ii = math.upright("i")

= Splitting at a singular point of a critical circle

Take $n>=1$ distinct sites $p_i in RR^3$, no three collinear
and no five concyclic, and arbitrary real strengths $q_i!=0$.
Write
$
 V(x)=sum_i frac(q_i,norm(x-p_i)).
$
A root is an off-site zero of $grad V$. A critical conic
is a real circle or straight line consisting of roots.
Use positive distances and their local holomorphic extensions.

*Local theorem.* At a root where the whole Hessian vanishes,
apply the tests on the next two pages. If they pass, there
are neighborhoods of the point and of the data such that
every array in the latter has at most
$
                           C n^C                              quad (1)
$
isolated roots in the former. The constants are absolute.
The same holds at infinity, meaning isolated roots outside some
fixed ball, with the indicated tests in an inverted chart.

In particular an angular direction can be tangent to an
*exact* critical conic through the point. Along that conic every
order of the field vanishes. Several such directions are
allowed. At a finite point, the nonvanishing correction
criterion of #rz fails on every such direction. The rank-two
result of #mc ends before this point.

We allow arbitrary sufficiently small simultaneous changes
of strengths and sites. There is no lower bound on the
separations of the new roots or on the relative sizes of
the changes. The neighborhoods can depend on the entire
original array. This is a paper proof. It gives no uniform
size for the balls in #sh.

The proof counts on one complex disk before descending to
any smaller scales of a perturbed array. Each transverse
branch contributes to the winding on the outer circle.
A meromorphic limit on an exact conic contributes its
signed order. Pages 20 to 29 give a global application,
an obstruction and a count through a family of failed tests.

#pagebreak()
= The first angular test

Use an analytic harmonic function $G$ near $y=0$.

+ At a finite point $a$ take $G(y)=V(a+y)-V(a)$.
+ At infinity set $Y=y dot y$, $x=y/Y$ and
  $
   G(y)=sum_i q_i (1-2p_i dot y+norm(p_i)^2 Y)^(-1/2).
  $
  Thus $V(x)=sqrt(Y) G(y)$ on real punctured space.
  Harmonicity follows also by writing each nonconstant
  summand as a Coulomb potential at the inverted site.

Write $G=P_d+P_(d+1)+dots$ with first nonzero homogeneous
term $P_d$. At infinity if $d=0$ the theorem holds without
tests, by continuity of $G+y dot grad G$, which must vanish
at every root. Otherwise $1<=d<=n$. Indeed restrict to a
complex null line $y=t v$ with all $v dot p_i$ distinct.
The first $n$ coefficients are nonzero scalar multiples of
the corresponding moments, so Vandermonde applies. At a
finite point $3<=d<=n$ by #jo.

Over $CC$ use bilinear squares. Mark the directions
$[v] in PP^2$ where $grad P_(d)(v)=0$. At infinity also
mark directions where
$
       v dot v=0, quad v times grad P_(d)(v)=0 .
$
Here $times$ between vectors denotes the cross product.
The marks are finite. Indeed $P_d$ is squarefree by the
orthogonality proof in #hp, and its restriction to the
null conic is nonzero by harmonic decomposition. Euler's
identity forces $P_d=0$ at the additional marks.

*Test.* Each mark with $P_(d+1)(v)!=0$ passes immediately.
Every remaining mark must be real and pass the next test.
The absence of any remaining mark is allowed.

#pagebreak()
= A polygon for each remaining direction

Choose a real unit representative $e$ and any rational
parametrization $c(s)$ of a line or circle through zero
of degree at most two with $c(0)=0$, $c'(0)=e$. The
line $s e$ is always available. Use an orthonormal frame
$E$ of $e^perp$. Write
$
 G(c(s)+E w)=sum_(m>=0) sum_(j>=0) s^j H_(m j)(w),          quad (2)
$
where the $H_(m j)$ are binary forms of degree $m$.
Let $h_m$ be the first $j$ with $H_(m j)!=0$, or infinity.
For real $lambda>1$ set
$
 alpha=min_m (h_m+lambda m), quad
 D_(lambda)(z)=sum_(h_m+lambda m=alpha) H_(m h_m)(z).
$
Use only finite entries in the sum.

*Edge test.* At each tie for the minimum, require
$
 z in CC^2, quad z!=0, quad grad D_(lambda)(z)=0
                    ==> D_(lambda)(z)!=0 .                     quad (3)
$
One successful choice of $c$ per direction suffices.
There are at most $d$ ties. Indeed (2) still has ordinary
order $d$, so terms of transverse degree above $d$ never
minimize. Each change strictly decreases the minimizing
degree. Only the lower edges with $lambda>1$ are used.

When $h_0=h_1=infinity$ the chosen curve gives a critical
conic in physical space. At infinity inversion sends the
punctured curve into a physical line. The zero gradient
extends along the conic, since a constant potential on
an interval cannot approach a pole. In particular a
direction with an ordinary double point of $P_d=0$ and
such an exact conic always passes. Its transverse quadratic
term has order $d-2$ and wins strictly for every $lambda>1$.
The last pages give examples with many edges.

#pagebreak()
= Consequences for sets of centers

*Critical conics.* Take any collection of critical conics.
Suppose every finite rank-zero point on them passes the
tests, and infinity passes if a line is included. Then a
single neighborhood of their union in compactified space
has the bound (1) for all sufficiently nearby arrays.
This requires no quantitative margins.

Here and below the set in compactified space includes the
point at infinity of each designated line. By pages seven
to ten of #mc the number of conics is at most $binom(n-1,3)$.
On each the transverse Hessian is generically invertible.
Indeed after removing the common factor $sqrt(h)$ of that
note its quadratic form is
$
                   sum_b g_b^(-5/2) Q_b ,                   quad (4)
$
where $g_b$ are positive binary quadratics on the real
parameter line, with disjoint pairs of simple complex zeros,
and the real $Q_b$ are nonzero traceless quadratic forms.
Continuing to a zero of one $g_b$ proves nonvanishing.
A nonidentically zero entry has only polynomially many
real zeros by the Wronskian estimate on pages five and six.
Apply the local theorem at these exceptional points.
What remains outside the resulting open sets is compact
in the finite rank-two locus, covered by (1) of #mc.

*Other centers.* With the margins and cyclic crossing
bound $kappa$ of #rz, the same argument near all finite
rank-zero roots passing the tests gives the aggregate
bound $exp(C kappa (L+log(n+2)))$ of that note, by summing
(1) over its list. Here the original positions have norm
at most one. Magnitudes lie in $[e^(-L),1]$, pair distances
and triangle double areas are at least $e^(-L)$ and each
five columns $(1,p_i,norm(p_i)^2)$ have some four by four
minor of modulus at least $e^(-L)$. Absorb polynomial
factors by increasing $C$.

#pagebreak()
= A short bound on the transverse orders

In (2) put $r=min{m:h_m<infinity}$. Then
$
                 r<=2, quad h_r<=C n^C .                    quad (5)
$
Indeed if $r>=2$ the curve gives a critical conic.
At real points away from zero where its Hessian has rank
two, the kernel is the tangent line. The plane $E$ stays
transverse near zero. Thus $r=2$, using (4). At infinity
the factor $sqrt(Y)$ and the differential of inversion
are nonsingular at these real punctured points and the
lower terms vanish, so the same reasoning applies.

Each coefficient in transverse degrees zero through two
is, along $c$, a sum of $O(n)$ rational functions times
square roots of rational functions of bounded degree,
regular with nonvanishing radicands at zero. This follows
by differentiating the individual Coulomb terms. The
constant subtraction at a finite point causes no problem.

Here is the Wronskian fact used throughout. For a sum
of $n^(O(1))$ terms $R_i sqrt(S_i)$ with rational factors
and radicands of degrees $n^(O(1))$, analytic there with
$S_i!=0$, a nonzero germ has order at most $n^(O(1))$.
Choose a basis of the summands of size $b$. Its Wronskian
is nonzero by passing to a basis of distinct initial
orders and using Vandermonde. Remove one radical per
column. The remaining entries are rational of polynomial
degree with polynomial common denominator degree. Indeed
successive differentiation uses
$
         R mapsto R'+ R S_i'/(2 S_i),
$
so denominator powers grow only linearly in $b$. Clearing
the determinant gives a nonzero polynomial of polynomial
degree. Replace a basis column by the sum with nonzero
coefficient there. Its order is at most $b-1$ plus the
Wronskian order. This proves (5).

#pagebreak()
= Three analytic rows through infinity

For (4) the same argument bounds total real zero order on
the two affine charts of the real projective line. Delete
the zeros of all initial Wronskians, polynomially many.
On each remaining interval divide by the first function
and differentiate. The new initial Wronskians are the old
ones starting at size two divided by powers of the first
function. Induction and Rolle give at most $b-1$ zeros
with multiplicity. At deleted points use the individual
bound. This is the argument on page 23 of #mc.

For a finite point use $R=grad G$. At infinity use
$
 R=(G+y dot grad G, (b_1 times y) dot grad G,
                         (b_2 times y) dot grad G)            quad (6)
$
for generic real $b_1,b_2$. All physical roots in the
inverted chart satisfy $R=0$, by differentiating
$sqrt(Y) G$. No converse is needed. The leading triple
$R_k$ has degree $k=d-1$ at a finite point and $k=d$
at infinity. Its common projective zeros are just the
marks. Indeed at infinity the first row gives $P_d=0$,
and on this curve the directions of the nonzero vectors
$v times grad P_(d)(v)$ have closure of dimension at most
one. Choose $b_1 times b_2$ outside that closure. Where
the cross product vanishes use Euler. Also require
$
                  (b_1 times b_2) dot v !=0
$
at every mark, possible by finiteness. Consequently near
each mark the two angular rows test both independent
directions in $v^perp$, including at a null mark.

Use two generic real linear combinations $A$ of the rows
of $R$ and a third $B$ completing a basis. The leading
pair $A_k$ has finite projective zero set. Outside the
marks it is a generic fiber of the rational map given by
$R_k$, hence finite or empty by dimension.

#pagebreak()
= A disk that accounts for every smaller scale

Project by a real linear form $t=ell(y)$ nonzero at the
projective zeros of $A_k$. Use complementary linear
coordinates $u$ in the fibers. In $t=0$ the leading pair
has no common projective zero in $u$. Thus the local
degree of $A(0,u)$ at zero is $k^2$ by leading homotopy
and Bézout. Take a small $u$ ball with no boundary zeros
for $abs(t)<=rho$ and all sufficiently nearby arrays.
We always use the same rows, projection and chart.
Each fiber there has $k^2$ zeros with positive local
multiplicities. Indeed compact analytic fibers in a ball
are finite and the boundary keeps the degree fixed.

Form the holomorphic product
$
                 W(t)=product_(A(t,u)=0) B(t,u)              quad (7)
$
with these multiplicities. It depends continuously on the
data. To see this, disjoint balls around a given fiber
retain their individual degrees. For holomorphy one can
first replace $A=0$ by $A=q$ at regular values tending to
zero. The resulting smooth curve projects finitely, so
the product is holomorphic off isolated branch values
and continuous across them. Pass to the locally uniform
limit by the same degree argument.

Take a contradiction sequence of perturbed arrays tending to
the original one, with finite selections of regular roots
tending to the center. After fixing this sequence, choose $ell$
also separating their
positions on each array, avoiding countably many planes.
If (7) is nonzero on $abs(t)=rho$, their eventual count
is at most the winding there by the argument principle.
There is no separation cost in making this choice.

On the original array use the Puiseux branches of $A=0$
over a small punctured disk, counted with their generic
multiplicities. Each has $y=t v+o(t)$, $ell(v)=1$,
$A_(k)(v)=0$. Indeed a direction with $ell(v)=0$ would
contradict the choice of $ell$. We use orders in $t$,
allowing fractions.

#pagebreak()
= Directions resolved by the first correction

Along an original branch $A=0$ the order of $B$ is the
order of the full triple $R$. If its direction is unmarked,
this is $k$. At a mark with $P_(d+1)(v)!=0$ it is at most
$k+1$. To check the latter claim suppose instead that
$R=o(t^(k+1))$. Write $y=t z(t)$, $z(0)=v$, and abbreviate
$P=P_d$, $Q=P_(d+1)$. Use positive real $t$ on a Puiseux
determination. In particular $z'=o(1/t)$.

At a finite point $grad P(z)=O(t)$. Integration along $z$
gives $P(z)=o(t)$ since $P(v)=0$. Pair the expanded gradient
with $z$ to obtain $d P(z)+(d+1)t Q(z)=o(t)$, impossible.

At infinity the first row of (6) gives
$
         (d+1)P(z)+(d+2)t Q(z)=o(t).
$
The other rows imply for a bounded Puiseux scalar $a$
$
       grad P(z)+t grad Q(z)=a z+o(t),
$
by their independence near $v$ on the quotient by $z$.
Pairing with $z$ gives
$
                   a (z dot z)=t frac(Q(v),d+1)+o(t).
$
Thus $z dot z$ has finite order $m>=0$. Pairing instead
with $z'$ gives
$
    frac(dif,dif t) P(z)=frac(a,2) (z dot z)' +o(1)
                     =frac(m Q(v),2(d+1))+o(1).
$
But the first row requires limit $-(d+2) frac(Q(v),d+1)$
by Puiseux differentiation. This is impossible also for
a null direction. Discarding null directions without
testing them could miss factors in (7).

#pagebreak()
= Following one branch past all ties

Take a remaining real mark and the coordinates of (2).
The coordinate $s$ has order one along our branch and
can be used as parameter after Puiseux inversion.
The polynomial $D_lambda$ is harmonic in $z$.
Indeed in these coordinates the principal transverse
part of the Laplacian at zero is $Delta_w$. For weights
$1,lambda$ the only terms of weight $alpha-2 lambda$
in the equation come from that operator with constant
coefficients. Derivatives in $s$ cost strictly less
and nonconstant coefficients have positive weight.
In particular a single minimizing degree $m>=2$ gives
a real homogeneous harmonic form, a sum of nonzero
multiples of $(z_1 plus.minus ii z_2)^m$, with no
nonzero complex critical point.

Suppose first that $w$ is not identically zero. Then
$
     w=s^lambda (z+o(1)), quad z!=0, quad lambda>1.
$
Put $epsilon=0$ at a finite point and $epsilon=1$ at
infinity. Differentiate the physical potential in the
$(s,w)$ chart, subtracting its constant at a finite
point. At infinity choose $sqrt(Y)/s$ near one for
$w=o(s)$ and use this continuation. The leading
coefficients of the two types of derivatives are
$
 partial_w V &= s^(alpha+epsilon-lambda)
                         (grad D_(lambda)(z)+o(1)), \
 partial_s V &= s^(alpha+epsilon-1)
  ((alpha+epsilon) D_(lambda)(z)
                     -lambda z dot grad D_(lambda)(z)+o(1)).
                                                               quad (8)
$
These are partial derivatives before substituting the
branch. Indeed $Y=s^(2)(1+o(1))$ and the leading weighted
form of $sqrt(Y)$ is $s$ in the inverted case.
This calculation also follows by differentiating the
convergent expansion at $w=s^lambda z$ on bounded
$z$ sets, with the chain rule for fixed $w$.

#pagebreak()
= The cost of the final scale

Near the real mark $R$ is an invertible matrix times
these derivative components, with invertible limit.
At infinity its rows act on the physical differential
by the vectors
$
     frac(y,sqrt(Y)), quad frac(b_j times y,sqrt(Y)) .
$
These have independent limits by the choice on page six.
Thus if $lambda<=h_r+1$, (8) bounds $ord B$ by
$
           alpha+epsilon-1<=h_r+2(h_r+1).
$
Indeed at least one displayed leading coefficient in (8)
is nonzero, by (3) or the single-degree observation on
page nine, including the constant and linear cases.

If $lambda>h_r+1$, degree $r$ wins strictly. For $r=0$
use the second line of (8), with $h_0>=d$. For $r=1$
use the first. Both give order at most $h_r+1$. For
$r=2$ the first line dominates the second strictly and
its leading vector is nonzero. Choose the generic two
rows of $A$ also to be invertible on the two-dimensional
image of the transverse covectors by the limiting matrix
at each real mark. Then $A=0$ is impossible in this case.
The choices impose only finitely many open dense conditions.
When $w$ vanishes identically and $r=0$ or $1$, the
axial or transverse derivative on $w=0$ gives the same
order bound directly.

Only $w=0$, $r=2$ remains. This is an entire critical
conic branch. It is simple over $t$ on a small punctured
disk. Indeed the transverse Hessian of $G$ along it has
leading matrix the Hessian of $H_(2 h_2)$, invertible by
harmonicity as on page nine. The physical transverse
block gains just a factor $sqrt(Y)$ at infinity.
The projection to $A$ preserves invertibility there.
Thus even two chosen critical conics tangent to the same
direction would have to agree, since a different one
would contradict the preceding finite-order estimates.

#pagebreak()
= What is paid on the outer circle

Remove these simple conic sheets from the original product
(7). The remaining product $W_0$ extends holomorphically
across zero by boundedness. It is not identically zero and
$
               ord_0 W_0<=k^2 C n^C .                         quad (9)
$
Indeed add the Puiseux orders including repetitions, using
pages eight to ten and (5). The empty product is one.

For each conic sheet we will show that along a subsequence
there are positive scalars $T_j$ such that on every compact
subannulus of a sufficiently small punctured disk the
perturbed factor satisfies
$
         frac(B_(j)(t,u_(j)(t)),T_j) -> U(t) g'(t).                     quad (10)
$
Here $U$ is a holomorphic unit at zero, $g$ is meromorphic
there, $g'$ is not identically zero and $ord_0 g'<=C n^C$.
The index $j$ denotes the array. The perturbed sheet is
defined by the implicit function theorem on the subannulus
for all sufficiently late arrays. No extension of this
individual sheet to zero is claimed.

Take one subsequence working for all the conics and one
small radius $rho$ avoiding all zeros and poles on the
circle. The perturbed products divided by the product of
the $T_j$ for their conics converge there to
$W_0 product U g'$, by degree continuity for the remaining
factors. Consequently the exact eventual winding of (7)
on this circle is
$
                ord_0 W_0 + sum_"conics" ord_0 g' .           quad (11)
$
Shrink $rho$ after taking the limits so there are no
other zeros or poles of the limiting factors inside.
At most $k^2$ terms occur in the sum. This proves (1)
once (10) is established.

In particular a refinement by disjoint smaller disks has
sum of windings at most the outer winding, using the
*whole* perturbed product and avoiding its zeros on the
boundaries. A zero left outside all children consumes its
multiplicity. This applies down to any separation scale.

#pagebreak()
= The input from the circle normal form

Here are the details needed from pages seven to 23 of #mc.
Use the real null quadric of that note with physical
chart $X=(1,x,x dot x)$ and linear form $h(X)=X_0$.
The conic is cut out by a three-space $L$ with negative
orthogonal two-plane. The sites partition into quartets
by (7) there, using no three collinear and no five
concyclic. In each quartet the weighted zeroth and
first moments on its transverse unit circle vanish.
Its quadratic moment is the nonzero form in (4).
The distance quadratics $g_b$ of (4) have no common
zeros with $h$ on the conic.

Use a local binary quadratic parametrization $Z(a)$ of
the conic, with parameter zero at our center on the
compactification. Use the spatial coordinates $(a,w)$
of page 13 of #mc, also in its moving frames for the
perturbed arrays. They tend holomorphically to the
original coordinates, which give the conic at $w=0$.
At infinity read the projective chart by normalizing
the last entry to one, so it gives $(Y,y,1)$. This is
a regular chart through the point at infinity, and
$h(Z(a))$ has a double zero there. In fact the conic
is then a physical line and the linear coordinate $h$
in a quadratic parametrization has its two zeros at the
point at infinity. At a finite point it is nonzero.

On the punctured disk in $a$, continue the square root
of $h$ from one real side. Use the same determination
for the physical differential in (6), that is, the
sign of $sqrt(Y)$ corresponding to the chosen chart.
Along the limiting conic this is single-valued.
On compact subannuli, in a sufficiently thin tube,
the moving square roots are likewise well defined by
closeness to the limiting ones. Only the *limiting*
frame is used to evaluate the order at zero.

#pagebreak()
= Normalization of a perturbed factor

For clarity we may take arrays having every root regular.
There is no restriction on their approach rates. In the
moving chart solve $partial_w V_j=0$ on the sheet near
$w=0$ on compact subannuli, by (4). Write $v_(j)(a)$ for
the resulting potential. Here is the specific conclusion
from #mc used in this proof.

Along a subsequence there is a scale $T_j>0$, independent
of the point of evaluation, with
$
      frac(v_(j)(a),T_j) -> f(a)=sqrt(h(Z(a))) frac(A_(*)(a),B_(*)(a)),         quad (12)
$
locally uniformly on the punctured disk, with $f$ nonconstant.
Indeed the three extra coordinates of each quartet and
the relative motions of their comparison conics give
the first comparison (12) there. If constant, the common
null-line pattern gives its second scale (13) and limit
(16). Neither exact persistence case can occur. Common
comparison conics with zero extra coordinates give an
arc of roots. At zero second scale the four-node
recurrence gives a persistent arc by page 17 there.
Either contradicts global regularity near a fixed short
real segment away from our center. The nonconstancy
argument uses independent radical continuations of the
*limiting expressions*, as on pages 15 and 20 to 22 there.

The estimates of those comparisons hold here on every
compact subannulus. Indeed the scaled coordinate limits
are taken once in finite-dimensional data. On any such
compact set the same Taylor expansions (8), (11) and
(14) of that note have bounded remainders, all $g_b$
and $h$ stay nonzero, and (4) has bounded inverse after
shrinking the punctured disk. Its determinant has an
isolated zero at worst. These are precisely the local
bounds used for the implicit graphs and the convergence
in the two comparisons. Bounds may deteriorate toward
the center. No continuation of a rate of convergence
from a real segment is being used.

#pagebreak()
= Order at the missing point

For $B_*$ use the square of the determinant of (4)
in the first comparison, or the cube of the mixed
coefficient sum in the second. Both $A_*$ and $B_*$
are sums of polynomially many rational functions times
radical products of polynomial degree, regular at zero.
Indeed after clearing these indicated denominators the
two formulas use a bounded number of products of sums
over groups, with linear forms evaluated at $Z(a)$
and powers of $g_b$. All $g_b$ are nonzero at zero.
Writing $h$ for $h(Z(a))$, we have
$
 f'=frac(h' A_* B_*+2h(A_*' B_*-A_* B_*'),
                            2 sqrt(h) B_*^2).
$
The numerator is nonzero as a germ. Its order is
polynomial by page five, since a product of radicals
is locally a single radical. This proves the claimed
meromorphic upper order bound also at infinity.

It remains to change the two equations from the moving
transverse derivatives to the fixed rows $A_j$. Write
$R_j=M_j (partial_a V_j,partial_w V_j)^top$ in the moving
chart, interpreting the derivative tuple as three entries.
The matrices and their inverses converge locally uniformly
near the punctured conic. The limiting matrix $M(a)$ at
$w=0$ is a holomorphic matrix, invertible through zero. At infinity this follows by
cancelling the simple zero of $sqrt(Y)$ against the
simple zeros of the vectors on page ten. The coordinate
change itself has invertible derivative there.

Let $D(a)$ be the transverse two by two block of the
matrix taking the three derivative entries to $(A,B)$,
meaning the first two rows and last two columns.
It too is invertible through zero. Indeed the covectors
of the two transverse coordinates annihilate the conic
tangent at the center, exactly the subspace selected
on page ten.

#pagebreak()
= Changing the graph and finishing the count

At fixed $a$ on a compact subannulus, the two graphs
differ by $O(T_j)$ in $w$. Indeed the moving transverse
graph has $A_j=O(T_j)$ by (12) and Cauchy's formula.
The limiting transverse derivative of $A$ is $D$ times
the invertible transverse Hessian, since the mixed
derivatives vanish on the conic of roots. Apply the
uniform implicit function theorem there.

Consequently on the graph $A_j=0$ the ratio
$frac(partial_a V_j,T_j)$ still tends to $f'$. The change
in the numerator is $o(T_j)$ by the same vanishing
mixed derivatives. Eliminate the two transverse
derivatives from the three rows using $D$. The limit
of $frac(B_j,T_j)$ is $f'$ times the Schur complement, a
holomorphic unit through zero by page 14. Finally pass
from $a$ to $t$ on this graph. The limiting change
$t=ell(y(a,0))$ has nonzero derivative at zero.
Its inverse $a=a(t)$ is approached locally uniformly
on compact subannuli, by the implicit function theorem.
This proves (10) with $g=f compose a$, absorbing the
unit from the derivative of the change of variable.

If no pair of neighborhoods in (1) works, take arrays
approaching the original data with too many isolated
roots approaching the center. At infinity use exteriors
of balls of radii tending to infinity. By #sp applied
in disjoint small balls about a finite selection, a
further arbitrarily small change gives an array with
every root regular retaining at least the selected
count in those balls together. This uses the better
of two motions in the aggregate. Thus we may use the
sequences on pages seven and 13. Equations (9) to (11)
bound the selected counts by one absolute polynomial,
a contradiction. This completes the local theorem.

#pagebreak()
= Three branches through the same point

For a rectangular box take the eight sites
$
 (sigma_1 a,sigma_2 b,sigma_3 c), quad
                 q=sigma_1 sigma_2 sigma_3
$
with $a,b,c>0$ and all independent signs in ${-1,1}$.
The same construction works with any number of such
boxes, each scaled in charge by its own positive
constant, and generic side lengths. In each box there
are no three collinear and no five coplanar, since a
plane with one nonzero coordinate coefficient contains
at most one vertex per choice of the other two signs.
Across boxes forbid collinear triples and coplanar
quadruples with a singleton box by varying its free
vertex. Five points with no singleton box from more
than one box split as three and two. The plane of the
three cannot generically contain even the first of the
other two. This proves the required exclusions.

By oddness in each coordinate all three axes are
critical. The potential at zero and $G$ at infinity
both start with a positive multiple of $y_1 y_2 y_3$,
by the cubic term of the binomial expansion. The marks
are the three axes, since the three coordinate lines
in the projective plane meet the null conic in six
distinct simple points. All marks pass with ordinary
double points and exact lines.

For completeness there are no further rank-zero
points on these axes. On the first axis the mixed
derivative in the last two coordinates from one box
up to its positive charge scale is
$
  12 b c sum_(sigma=plus.minus 1)
          frac(sigma,((t-sigma a)^2+b^2+c^2)^(5/2)).
$
For $t!=0$ its sign is the sign of $t$. Permute coordinates
for the other axes. Thus (1) holds in a neighborhood
of the three entire axes including infinity, even for
arbitrary small changes destroying all the reflections.

#pagebreak()
= Arbitrarily many changes of transverse scale

Here is a separate family, at a finite point or at
infinity as desired. For any $d>=3$ choose the vertical
axis $c(s)=s e_3$ and prescribe
$
     h_d=0, quad h_(m-1)=h_m+d-m+2
                               quad (3<=m<=d),
$
with $h_0=h_1=infinity$. Prescribe
$
 H_(m h_m)(w)=frac((w_1+ii w_2)^m+(w_1-ii w_2)^m,2)
                              quad (2<=m<=d).
$
The only mark is vertical. Indeed the leading form is
$H_(d 0)$, and even at infinity its zeros on the null
conic have nonzero third coordinate and nonzero gradient
with vanishing third component.

The $d-2$ ties occur successively between degrees $m$
and $m-1$. On each edge change complex variables to
$u=w_1+ii w_2$, $v=w_1-ii w_2$. Its polynomial is
$F(u)+F(v)$ with
$
 F(u)=frac(u^m+u^(m-1),2) .
$
The critical arguments are zero and $-(m-1)/m$.
Their values are zero and a nonzero real number.
Thus (3) holds, including at critical points of the
complexified polynomial.

One can even replace the positive integer gaps
$d-m+2$ by arbitrary strictly increasing integers
above one in that order. The construction below uses
$O((h_2+2)^2)$ sites. With the displayed gaps this is
$O(d^4)$. The spatial estimate (1) costs a polynomial
in that number even when the perturbed roots occupy
widely separated intervening scales.

#pagebreak()
= Prescribing the jets by physical charges

Use quartets at heights $H$ and radii $R>0$ about the
vertical axis. At four distinct angles $theta_i$ choose
the unique relation up to scale
$
         sum_i q_i=0, quad sum_i q_i exp(ii theta_i)=0 .
$
All entries are nonzero by affine independence of
any three circle points. Each quartet has vanishing
potential and gradient on the whole axis.

For $N=h_2+2$ we can prescribe freely the two real
coefficients of the highest angular mode in every
$H_(m j)$, $2<=m<=N$, $0<=j<=N-m$. Indeed up to fixed
nonzero constants the complex entry of one quartet is
$
  sum_i q_i exp(ii m theta_i) dot
          R^m [s^j] D(s)^(-m-1/2),
$
where $[s^j]$ means coefficient extraction and
$
 D(s)=cases(
   R^2+(s-H)^2 & "at the finite origin",
   1-2 H s+(R^2+H^2)s^2 & "at infinity".
 )
$
This follows by the binomial expansion. Any use of
$w dot w$ lowers angular frequency at the given degree.

To check spanning, fix $H,R$ and suppose a real linear
functional vanishes on the entries of every quartet.
Its trigonometric polynomial in the angle uses only
frequencies two through $N$. Yet its values annihilate
every four-point relation. Interpolating by an affine
function of cosine and sine at three fixed angles and
varying a fourth proves it vanishes identically.
For fixed $m$ the remaining functions of $H,R$ for
different $j$ are independent. They are homogeneous of
distinct degrees $-m-1-j$ at a finite point or $m+j$
at infinity. None is identically zero, by dividing out
$R^m$ and taking $H=1$ and $R$ tending to zero.

#pagebreak()
= Exclusions and limitations

There are $b=N(N-1)$ real entries in that interpolation.
Use $b+1$ generic quartets. Every $b$ of the columns
span by the preceding argument and real analyticity,
taking the four angles as labeled, with their order
adjustable by permutation. Equivalently choose the
weights by signed minors, analytic even at repeated
angles. Distinct heights and generic angles ensure
no three collinear or five concyclic. Indeed a mixed
triple is handled by varying a singleton freely.
A set of five with a singleton is generically
noncoplanar by fixing three noncollinear others.
For three and two the different heights suffice.
The one free coefficient in the interpolation avoids
zero strengths in every group because deleting any
one column leaves a basis.

Set the highest modes below each prescribed $h_m$
to zero and those at $h_m$ as on page 17. This
prescribes the *full* indicated forms. To check it,
write $H_(m)(s,w)=sum_j s^j H_(m j)(w)$. Then
$
              Delta_w H_m=-partial_s^2 H_(m-2).
$
The right side vanishes through order $h_m$ by
induction, since $h_(m-2)>h_m+2$ where needed.
So through this order the degree $m$ forms are
harmonic in the two transverse variables and are
fixed by their highest modes.

== Scope of the test

If an edge has a nonzero critical point of value zero,
(8) may need another centering. An exact critical curve
outside the conic class also need not give (12).
The theorem makes no claim that all angular tests can
be passed. A finite-order estimate on one original array
alone would give no bound for arrays far from it, or a
uniform radius of applicability at growing $n$. In
particular the centers of #sh need not even be rank-zero
equilibria. Summing over arbitrary small-Hessian balls
and the unrestricted Polynomial Maxwell count remain
open.

#pagebreak()
= An open family with a global polynomial count

In the box example on page 16 let $m>=1$, $n=8m$.
Fix $a,b,c>0$, distinct real $d_j$ and positive charge
scales $l_j$, $1<=j<=m$. Take box parameters
$
 (a_j,b_j,c_j)=(a+delta d_j,b,c)+o(delta)
$
with $delta>0$ tending to zero. Assume the exclusions on
page one, possible with arbitrarily small changes of the
parameters by page 16. For each sufficiently small $delta$
the entire array has an open neighborhood in the space
of all positions and strengths on which the number of
isolated roots in *all* space is at most $C n^C$, with
absolute constants. The threshold for $delta$ and sizes
of the neighborhoods need not be uniform.

To see the confinement, consider the positive octant,
using reflection to cover the others. In that octant
the potential of one box with side parameters $a,b,c$
and unit scale is
$
 frac(8,sqrt(pi)) integral_0^infinity t^(-1/2)
       e^(-t(r^2+R^2)) product_(i=1)^3 sinh(2t A_i x_i) dif t ,
$
where $A=(a,b,c)$, $r=norm(x)$ and $R=norm(A)$. This
is the Gamma integral summed over the signs. Off the
sites one can differentiate locally under the integral
by exponential decay. On a coordinate plane outside
the axes the corresponding normal derivative is
strictly positive when the other coordinates are
positive. In the open octant, the partial derivative in coordinate $i$ is
positive for $x_i<=A_i$, since
$
            A_i cosh(2t A_i x_i)> x_i sinh(2t A_i x_i).
$
Both conclusions pass to positive sums where the
corresponding inequalities hold for all boxes.

#pagebreak()
= What happens at the eight corners

In the same integral substitute $t=u/r$ at fixed
direction. The dependence on radius is now through
$
              r^(-1/2) exp(-u(r+R^2/r)).
$
Its derivative is negative for $r>=R$. Thus a root
off the axes must have every absolute coordinate
greater than the corresponding minimum side parameter,
and radius less than the maximum box radius. It is
within $O(delta)$ of one of the eight original corners,
by bounding each squared coordinate from above using
the other two lower bounds.

Rescale by $delta$ about each corner and multiply the
potential by $delta$. Up to one overall sign its limit
is the potential of $m$ positive charges $l_j$ at the
distinct collinear positions $(plus.minus d_j,0,0)$,
with a common sign choice in their first coordinate.
Convergence with all derivatives holds on compact sets
off those sites. There are no roots sufficiently close
to the moving poles, by dominance of the corresponding
one term against a uniformly bounded remainder in the
rescaled gradient.

For this collinear limit every root is axial, by taking
the perpendicular component. There is one in each gap
and none beyond the extremes, by the strictly positive
axial second derivative and the two limits at a gap's
endpoints. Both transverse eigenvalues are minus half
the axial eigenvalue. These $m-1$ roots are simple.
Thus for sufficiently small $delta$ there are exactly
$m-1$ roots at each corner, all simple, by compactness
in the rescaled coordinates and the implicit function
theorem.

Now fix that array. Its full critical locus consists
of the axes and the $8(m-1)$ simple roots. The latter
persist uniquely. The axes including infinity have the
neighborhood estimate on page 16. Outside these open
sets and small pole balls compactness excludes any
more roots for sufficiently small changes. The pole
balls are again harmless by dominance.

#pagebreak()
= When the edge test fails on an exact mirror

One failed edge can lead to many *different* critical
curves with the same tangent. Here is an example and
a weaker count through the failure. Work at a finite
origin in coordinates $(s,v,u)$. Use the vertical axis
$s$ and reflection in $u=0$. For arbitrary integers
$d>=3$, $h>=3$, take a real polynomial $F$ of degree
$d$ with $F(0)=0$ such that $F'$ has $d-1$ distinct
real roots, one zero, and their critical values are
distinct. Take the other roots positive. Such choices
exist since each equality of critical values is a
proper polynomial condition on the roots. For any
given pair one can collapse all other roots onto one
endpoint of the pair to get a nonzero integral between
the endpoints, keeping the zero root at an endpoint
if necessary by translating all roots.

We will have $V$ odd in $u$, a critical $s$ axis,
and first weighted form at weights $(1,h,h)$ given by
$
 s^(h d) frac(F((v+ii u)/s^h)-F((v-ii u)/s^h),2 ii).
                                                               quad (13)
$
The terms in (13) have transverse degrees two through
$d$, all present by the choice of $F'$. The single tie
in (2) occurs at $lambda=h$ for this axis. The only
projective mark is vertical by the same leading
gradient calculation as on page 17.

Let $n=2N$ denote the site count of these examples.
One can take arbitrarily large $N$. For sufficiently
nearby arrays the count of isolated roots near the
origin is at most
$
                  C n^C + C n^2 2^(n/2).                      quad (14)
$
We include this result because an iteration confined
to conics cannot resolve even all exact branches here.

#pagebreak()
= Realizing the edge with a reflection

On each horizontal circle use two reflected pairs,
at two freely chosen distinct $v$ coordinates, each
in the open diameter. Use opposite strengths within
each pair, with the two scales chosen to cancel the
$u$ moment, all strengths nonzero. This gives the
relations on page 18. On the unit circle put
$v=cos theta$, $u=sin theta$. Reflection leaves just
sine coefficients. They span all the required highest
modes with this parity through ordinary degree
$h(d-2)+2$, by the same argument as on page 18.
Indeed a combination of $sin(m theta)$ for $m>=2$
annihilating all these pairs of pairs must be a
multiple of $sin theta$. Divide by $sin theta$
on $(0,pi)$ and vary the two arguments independently.
The independence in heights and radii is unchanged.

Prescribe these sine coefficients to realize (13),
with all lower ones zero at each transverse degree.
The Laplacian argument on page 19 gives the full
forms, since the successive gaps are $h>=3$.
Use as many generic quartets as desired beyond the
dimension of the span. The same deletion and free
coefficient argument keeps every charge nonzero.
To check incidences, heights are distinct and a
singleton in one group is freely variable in space
on an open set. Three in one group and two in a
second cannot be coplanar. This verifies the
exclusions on page one also with the reflection.

On the mirror the only equation is $partial_u V=0$.
Substitute $v=s^h z$ and divide by $s^(h(d-1))$.
The equation is analytic in $s,z$ and starts with
$F'(z)=0$. Thus there is a real analytic branch
$
           v=s^h (a+O(s)), quad u=0
$
for each root $a$ of $F'$. The one for $a=0$ is the
straight axis. Every other branch has contact order
$h$ with the axis, impossible for a circle or a
different line.

#pagebreak()
= Separating the sheets on the punctured disk

The only critical points of $D_h$ of value zero are
$(v,u)=(a,0)$ for the roots of $F'$. Indeed in the
two independent complex variables $v plus.minus ii u$
both arguments must be critical for $F$ with the same
value. All these critical points are simple by simplicity
of the roots of $F'$. Each corresponding branch from
page 23 is the unique sheet of $A=0$ with this leading
term. After substituting $(v,u)=s^h z$ in the two
projected equations and dividing by $s^(h(d-1))$,
the initial map is an invertible linear image of
$grad D_(h)(z)$ by page ten. The axial derivative has
strictly higher order. The implicit function theorem
gives the assertion and the sheets are simple over
$t$ away from zero.

Consequently all other sheets have the bounds on
pages eight to ten. Use the circle argument for the
straight axis. For each remaining critical sheet use
#mm on a punctured disk. Here are the details of the
order estimate at the omitted point.

The pair hypotheses of that note follow from our
incidence exclusions. On a punctured real segment
the normal equation on the mirror has a simple zero
in $v$ by page 23. Indeed $partial_v partial_u V$
on each branch starts with $s^(h(d-2)) F''(a)$, so the
transverse Hessian stays invertible on a small complex
punctured disk by oddness in $u$.
The branch has projected degree at least three, hence
greater than $10 000 N$ for $N>=40 025$ by (6) of #mc.
For bounded $N$ the claim follows directly by one-site
splitting and Bézout on the regular lifts, enlarging
the absolute constant.

As on pages nine to eleven of #mm compare each nearby
array with the one retaining cancellation across the
mirror determined by its first pair. For globally
regular arrays the difference has positive norm since
a real arc would otherwise persist. Normalize by this
norm and take a subsequential limiting velocity $b$.
Its first variation $K$ on the mirror is nonconstant
on every designated nonconic arc by the rigidity lemma
of that note.

#pagebreak()
= One deformation for all the derivative orders

On compact subannuli the reduced derivative divided by
the comparison norm tends to the derivative of $K$ along
the branch. Indeed the comparison has zero reduced
derivative by persistence of the simple normal equation.
Integrate the parameter derivative between the comparison
and the perturbed array. The transverse stationary
coordinates drop out of the first variation as in (10)
of #mm. This works holomorphically on the subannulus
where the transverse block is invertible. Changing to
$A=0$ costs the unit on page 15, since the limiting
tangent at zero is still axial. Thus (11) applies with
the new derivative orders included. For this use one
can keep $s$ as parameter and subtract the exact branch
from the two transverse coordinates.

Write $D$ for the normal equation on the mirror.
The order sum of the derivatives of $K$ along the
nonconic branches is at most $C N^2 2^N$. Indeed on
the local mirror sheet put
$
           J=partial_v D partial_s K-partial_s D partial_v K .
$
Along each such branch $J$ is the derivative in $s$
of the restriction times $partial_v D$, nonzero
as a germ. Its order bounds the required order.
Using one radical per pair on the plane, both $D$
and $K$ are sums of linear forms in $(1,s,v,s^2+v^2)$
divided by cubed radicals, by (3) and (8) of #mm.
Clearing the respective denominators of $D$ and
$J-tau$ therefore gives two polynomials of degree
$O(N)$, with $N$ additional quadratic equations
for the radicals. For instance fifth powers of
all radicals clear each differentiated sum.

For small generic nonzero $tau$ the zeros of $J-tau$
on each branch account for its order by Rouché.
They are off the origin and isolated on $D=0$ by
simplicity there. Apply affine Bézout once to these
distinct points. This proves (14), even if $J$ vanishes
on the whole straight branch at $tau=0$. For a generic
sharpening we next move the order calculation to a
smaller array.

#pagebreak()
= A polynomial count through failed edges

Keep $d,h,F$ on page 22 and set
$
 L=sum_(m=2)^d (1+h(d-m)), quad
 N_0=2 max(20 013,L+1).
$
Use $N/2$ quartets as on page 23 with $N>=N_0$ even,
so $n=2N$. The sites can be chosen so that the following
holds. Impose only the $L$ linear conditions prescribing
the highest sine modes of $H_(m j)$ for $2<=m<=d$,
$0<=j<=h(d-m)$, as required in (13). Use one strength
scale per quartet. These conditions ensure (13) by the
same Laplacian argument. There is a nonempty Zariski
open subset of the resulting real affine space of scales
on which all charges are nonzero and the local bound
(14) improves to
$
                            C n^C 2^(N_0).                    quad (15)
$
In particular the bound is polynomial when $h d^2=O(log n)$
and subexponential when $h d^2=o(n)$. The constants in
(15) are absolute. We describe the site choice and the
minor condition proving this. The open subset is dense
in that affine space. There is no size restriction on
the scales beyond membership.

For each base array in this subset the conclusion concerns
*every* sufficiently small motion of its sites and charges,
with no equations on the motions. The neighborhood still
depends on the base array. The conclusion can hold even
when neither (3) nor an iteration using critical conics
can account for all the branches.

The idea is to test the order of a general variation on
all the nonlinear branches at once, first with some
strengths set to zero. Extra pairs contribute independent
functions even in this test. We need no continuity of
the degree of an algebraic curve.

#pagebreak()
= Independent functions on a smaller array

Choose $N_0/2$ core quartets and their nonzero scales by
page 23. They can enforce the indicated $L$ conditions
by the spanning argument, using just these $L$ rows.
Take one projected nonconic curve $C$ through the origin
from page 24 for each nonzero root of $F'$, allowing
repetitions. In the mirror plane write
$
 r_i^2=g_i=(s-H_i)^2+v^2-2a_i v+R_i^2
$
for each reflected pair at height $H_i$, radius $R_i$ and
second coordinate $a_i in (-R_i,R_i)$. Write $Z=(1,s,v,s^2+v^2)$.
By the rigidity lemma of #mm on the core, the functions
$
            1, quad Z_j/r_i^3 quad (2<=i<=N_0, 1<=j<=4)
                                                               quad (16)
$
are linearly independent as analytic germs on each designated
branch, using the positive radicals. Indeed a constant
combination forces common coefficient forms after dividing
by the nonzero normal weights. The omitted first pair
forces that form to be zero. Real independence implies
complex independence since the germs are real on real
parameters.

Add the remaining quartets in generic positions. Then
(16) remains independent with $N$ in place of $N_0$,
still on the *core* branches. To see this, pass to the
compact normalization of the core lift of each branch,
including the core radicals. For every new pair require
a simple zero of its $g_i$ in the finite chart there,
shared with no other new pair and away from poles.
Such a zero reverses just this radical by continuation,
so its coefficient form would have to vanish identically
on $C$. A nonzero form cannot do so since a plane section
of the mirror quadric has degree two.

#pagebreak()
= The choice of positions and the Wronskian

Indeed the homogeneous distance forms of the new pairs
range over an open subset of real projective three-space
by varying $H_i,a_i,R_i$. A generic hyperplane meets
each $C$ in simple smooth points away from any fixed
finite exceptional set, including infinity and branch
values of the finite map of normalizations. Hyperplanes
through a fixed point have dimension two and those
containing a varying tangent line have dimension at
most two as well. Avoid also the finitely many points
where $v=0$ in the affine chart. This last avoidance
ensures that the two new pairs in the *same* quartet
cannot share a zero, by subtraction of their equations.
Thus the requirements on page 27 hold simultaneously by
successive generic choices, retaining the site exclusions
as on page 23.

The enlarged list has length $b=1+4(N-1)$. Its Wronskian
in $s$ is nonzero as a germ on every designated branch.
Remove a factor $r_i^(-3)$ from each nonconstant column.
The remaining determinant is a rational function of
$s,v$ and the $N_0$ core radicals alone, with numerator
and denominator degrees at most $C n^C$.

Indeed on a punctured branch use
$
    v'=-frac(partial_s D,partial_v D)
$
for the core equation $D$ on page 25. Its denominator
after clearing is nonzero there. Differentiate the core
radicals by $r_i'=g_i'/(2r_i)$. After removing the
column factors, the recurrence on a column is ordinary
differentiation in these variables followed by adding
$-3 g_i'/(2g_i)$ times the entry. All vector field
coefficients and these extra multipliers have a common
denominator of polynomial degree by the formulas, with
polynomial numerator degrees. Each differentiation
increases its required power by at most two and adds
at most a polynomial to the numerator degree. Taking
the determinant preserves polynomial cost.

#pagebreak()
= Transferring the finite list of jets

Bound the order of the Wronskian by the order of that
numerator, since the column radicals are units. As on
page 25 replace its zero equation by a small generic
level. Together with the cleared core normal equation
and $N_0$ quadratic equations this costs
$C n^C 2^(N_0)$ by affine Bézout. The intersections on
each punctured branch are isolated, by the nonzero
transverse derivative and the nonconstant numerator
if its order is positive. Thus the same bound holds
for the Wronskian order. By column replacement as on
page five, the jets of (16) enlarged through pair $N$
are independent through order
$
                   B=ceil(C n^C 2^(N_0))
$
for a sufficiently large absolute $C$.

Now use the full affine space of strength scales on
page 26. It includes the test point with all extra
scales zero. For every scale vector there are the same
designated implicit branches on page 23, with the same
initial parameters $a$. Every fixed Taylor coefficient
on these branches is polynomial in the scales, since
the normalized implicit equation has fixed nonzero
derivative $F''(a)$ at the initial point. This applies
also to all the functions in the enlarged (16), with
*unweighted* columns, since every initial radical is
fixed and nonzero. Require full column rank through
order $B$ on every branch. This is Zariski open and
holds at the test point. It meets the locus of nonzero
scales by surjectivity of the core interpolation, since
one may vary the extra scales freely and compensate
in the core.

For any such base configuration the first variation
$K$ on page 24 belongs to the span of these columns,
since its velocity fixes the first pair. The estimate
on the order of $K-K(0)$ bounds the derivative order
in (11) on each nonconic branch. Summing over at most
$d-2$ branches proves (15). No estimate of this quality
for the omitted scales follows by density.
