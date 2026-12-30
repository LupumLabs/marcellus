#set document(title: "Counting complex zeros in one packet on a curve")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ca = link("maxwell-carriers.typ")[carrier argument]
#let co = link("maxwell-complex-coarea.typ")[complex coarea]
#let ct = link("maxwell-contacts.typ")[contact conics]
#let pr = link("maxwell-profile.typ")[profile argument]
#let ti = link("maxwell-tiers.typ")[tier argument]
#let deg = math.op("deg")
#let ord = math.op("ord")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let arg = math.op("arg")
#let ii = math.upright("i")

= Complex zeros in one packet

On a complex curve take a sum of terms, each a
meromorphic function times a product of square roots.
For each root prescribe an open half-plane through
zero. We call the list a *packet*. Count the isolated
zeros with all roots in the indicated half-planes.

*Result.* On any compact Riemann surface the count,
including multiplicity, is polynomial in the number
of terms, the degrees of the data and the genus.
There is no lower bound on the sizes of nonzero
coefficients or on any separations.

For real arcs one can use Wronskians and Rolle's
theorem as in the #ca. Here we need a count in the
whole complex region. We estimate the winding
along the packet cuts. We can use ordinary complex
Wronskians throughout, since the angular variation
of a plane curve is controlled by that of its tangent.
One list of meromorphic functions controls all
the boundary arcs belonging to the same cut.

== Applications

+ On the conic of two simultaneous Coulomb contacts
  the remaining force condition has at most $O(n^5)$
  zeros in one packet for $n$ sites. We use arbitrary
  strengths and give the nonvanishing condition below.
  We also bound logarithmic areas on a scalar field
  surface for arbitrary distinct real sites.
+ In $d$ variables, if all but one equation together
  use only $s$ independent radical parities after row
  factors are removed, the cost is $4^s$ times a
  polynomial for fixed $d$. This includes cases
  with all labels in the final equation.

These are deterministic paper estimates. The last
page discusses the dimension step left open.

#pagebreak()
= Data on a compact curve

Let $X$ be a compact connected Riemann surface of
genus $g$. For a meromorphic function use as degree
the degree of its polar divisor, zero for constants.
Take nonzero meromorphic functions $Q_1,...,Q_n$
and fix unit complex numbers $alpha_i$. Use
$
 r_i^2=Q_i, quad Re(alpha_i r_i)>0, \
 F=sum_(j=1)^M h_j u_j, quad
       u_j=product_(i=1)^n r_i^(gamma_(j i)), quad
                         gamma_(j i) in {0,1}.
$
The $h_j$ are meromorphic on $X$. Even and negative
integer powers of roots can be absorbed in them by
first taking parity. Define
$
 D=sum_i deg Q_i, quad
 P=max_j (h_j)_infinity, quad Pi=deg P, quad A=1+D+Pi .
$
The maximum of the polar divisors is pointwise in
the orders. Use zero divisor for a zero coefficient.
We work away from zeros and poles of the $Q_i$.
Where the packet exists it gives just one local
choice of all radicals. Coefficient poles are
omitted, or removable singularities of the sum
there can be filled in.

*Theorem.* The isolated zeros of $F$ in this packet
have total complex multiplicity at most
$
                       200 (M+1)^3 A(A+g).                    quad (1)
$
A branch on which $F$ vanishes identically contributes
no isolated zeros. For a half-open convention one
may include equality in the real part test when the
imaginary part is positive. Indeed any finite sample
then satisfies strict tests after sufficiently small
rotations of the half-planes in the appropriate sense.
Leaving $l$ roots free costs at most $2^l$, using
two complementary half-open choices for each.

#pagebreak()
= Winding on an interval

For a complex-valued real analytic function $f$
on a neighborhood of a closed real interval, not
identically zero, put
$
   L(f)=integral_(f!=0) abs(dif arg f)
          +pi sum_(f=0) ord f .                               quad (2)
$
Both terms are on the open interval. At an isolated
zero the order is that of the real parameter Taylor
series. For products, $L(f h)<=L(f)+L(h)$. For a
reciprocal with no zeros of $f$ we have
$L(1/f)=L(f)$.

If $f$ is nonconstant then
$
                         L(f)<=pi+L(f').                      quad (3)
$
Indeed $L(f)$ is the integral for $0<=theta<pi$ of the
number of zeros with multiplicities of
$
                         Im(e^(-ii theta) f).
$
To see this, at each zero of $f$ the projected order
is unchanged outside one exceptional angle modulo
$pi$. On the rest, split the argument into monotone
pieces and change variables modulo $pi$. The angular
derivative extends real analytically through each
zero by removing its real power factor. Thus there
are finitely many pieces unless the direction is
constant modulo $pi$, which gives zero variation.
At almost every angle all crossings away from the
zeros of $f$ are simple. The same applies to $f'$.
Real Rolle with multiplicities now gives (3).

This estimate uses absolute angular variation even
though at the end we only need the net winding on
closed contours. Counting zeros in (2) avoids a new
interval cut for every zero of an intermediate sum.

#pagebreak()
= A meromorphic coordinate on the boundary

Let $a$ be a nonconstant meromorphic function on $X$
of degree $delta$. We use a circle about zero or
a ray from zero, in each case without zero and
infinity, denoted by $C$. Assume $a$ has no branch
values on $C$. For any nonzero meromorphic $b$ of
degree $e$, on any disjoint collection of arcs in
$a^(-1)(C)$ avoiding zeros and poles of $b$,
$
                 sum_"arcs" integral abs(dif arg b)
                                <=2 pi delta e .               quad (4)
$
Also a second such contour for $b$, meeting the
first transversely at regular points, has at most
$2 delta e$ intersections there. The assertion
includes contours for two different levels of
the same function.

To prove both statements take the conjugate surface
$overline(X)$ and conjugate map $overline(a)$ on it.
On the product use the relation
$
                 overline(a)(y)=sigma(a(x))
$
where $sigma(z)=R^2/z$ for a circle of radius $R$,
and $sigma(z)=e^(-2ii phi) z$ for a ray of angle
$phi$. This is an equality of sphere-valued maps.
Use the normalization of the resulting compact
curve, allowing disconnected components. Its maps
to either factor have total degree $delta$.
Indeed either projection has finite fibers and at
a generic point gives $delta$ distinct regular
points. Equivalently one can construct the surface
over the common sphere away from the branch values
and complete the finite covering at those values
by the usual local power maps.

The arc in question maps into the curve by pairing
a point with its conjugate. On these arcs the
product relation is smooth and the lift to the
normalization is unique.

#pagebreak()
= Counting the projected crossings

On that normalization write $b_1,b_2$ for the
pullbacks of $b,overline(b)$ from the two factors.
Each has polar degree $delta e$ in total. A second
ray condition implies $b_1/b_2=e^(2ii theta)$, and
a second circle condition gives $b_1 b_2=R'^2$
for its radius $R'$. Each function has total polar
degree at most $2 delta e$.

At a transverse intersection the corresponding
function has nonzero derivative on the real arc.
Indeed it is there the phase squared or modulus
squared of $b$. Thus constant components cannot
contribute, and the degree bound proves the claim.
For (4) integrate the count of crossings with a
line through zero over angles modulo $pi$ as on
page three. The ratio test works for both rays of
the line together. Constant directions contribute
zero variation. This also proves the estimate for
any subarcs by restriction.

== The cuts to be used

Pick a meromorphic function $H$ with polar divisor
exactly $P$, a generic constant linear combination
of the $h_j$. At each pole avoid cancellation in
the leading coefficient, a finite list of proper
linear exclusions. When $Pi=0$ omit this function.

For each nonconstant $Q_i$ take the inverse images
of two circles and two rays, and for $H$ use one
circle. These are our contours. Their degrees
$delta$, counted once per contour, sum to
$
                          4D+Pi<=4A .                         quad (5)
$
The allowed levels can be chosen in arbitrary
nonempty open intervals. We choose regular levels
with pairwise transverse intersections and no
triple intersections. They may also avoid any
prescribed finite list of points with the given
coordinate finite and nonzero.

#pagebreak()
= Preparing the region

For the generic choices just used, apply Sard's
theorem to each list of up to three level functions
on their open domains. They are moduli or local
arguments of meromorphic functions away from zeros
and poles. Use countably many charts if necessary.
For three levels every value in the image is
critical. Each contour also avoids all nonzero
finite branch values by the choice of its level.

It suffices to count any finite choice of isolated
zeros. We can first replace $F$ by $F-c$ for a
small generic constant $c$. This adds at most one
term and does not enlarge $P$. In small disjoint
disks about the sample the count persists by
Rouché's theorem, including at removable points.
We may avoid all coefficient poles at the new
zeros by excluding finitely many values.

Moreover no continued germ of the new sum is
identically zero and its zeros on all choices
of radicals project to a finite set. Indeed on
the complement of the zeros and poles of $Q_i$
the radicals have a finite unramified cover.
It completes over the excluded points by local
power maps. The radicals are meromorphic there
by their equations. On each compact component
avoid an identically constant value. We continue
to call the new sum $F$.

For each nonconstant $Q_i$ keep the open annulus
between its chosen circles, removing a closed
narrow wedge about the forbidden ray
$
                    alpha_i^2 Q_i in RR_(<0) .
$
Use the two chosen rays as the wedge edges.
Constant $Q_i$ either make the packet impossible
or need no cut. Keep also $abs(H)$ below its
chosen large radius when present. Choose all
levels to retain the new sample, avoiding on
the boundary every zero on the radical cover.
All choices still admit the generic requirements.

#pagebreak()
= Boundary arcs and one flag

The retained region has compact closure inside
the packet domain, with holomorphic $F$ near it.
Its piecewise smooth boundary consists of arcs of
the contours in (5). Cut at every intersection,
also cutting each uncut circle component once.
Each regular ray or circle has at most $delta$
components in its inverse image, by the covering
degree. Thus the number of arcs used is at most
$
               sum delta+4 sum_(i<j) delta_i delta_j
                               <=40 A^2 .                    quad (6)
$
Here the indices denote contours. Their pairwise
intersection count was proved on page five.
Each crossing makes at most two further pieces,
one per contour. For rays we use only the
bounded pieces retained by the annulus cuts. If the region is the whole compact surface,
$F$ is constant and there are no isolated zeros.

On each arc choose a real parameter $t$ so that
the coordinate $a$ of its contour traces a straight
ray at constant speed or a circle at constant
angular speed, in either orientation. Over all arcs
of one contour the total $L(a')$ is at most
$2pi delta$. Indeed on a circle the total angle
traveled is at most $delta$ full turns,
and on a ray $a'$ is constant.

Fix any regular base point for the radicals away
from the coefficient poles and choose a maximal
independent list of the germs of the terms of $F$,
over the constants. Call these terms $f_1,...,f_p$,
where $1<=p<=M+1$, relabeling $h_j,u_j$ as needed.
This same list works on every arc. Analytic
continuation on the punctured connected surface
preserves independence and span and any other
choice of radicals multiplies each term by a sign.

#pagebreak()
= Meromorphic Wronskians

For the coordinate $a$ of a contour write
$partial_a f=(dif f)/(dif a)$, and put
$
 W_0=1, quad
 W_k=det [ partial_a^l f_j ]_(0<=l<k,1<=j<=k), \
                       B_(k,a)=frac(W_k,product_(j<=k) u_j).
$
All $W_k$ for $1<=k<=p$ are nonzero as germs.
Indeed constant column operations at an ordinary
point produce distinct leading Taylor orders, giving
a nonzero Vandermonde determinant in the leading
Wronskian coefficient.

The functions $B_(k,a)$ are meromorphic on $X$.
After dividing each column by its radical factor
the entries are generated from $h_j$ by
$
    c mapsto frac(dif c+c omega_j,dif a), quad
         omega_j=1/2 sum_i gamma_(j i) frac(dif Q_i,Q_i) .
$
Let $S$ be the reduced union of the zeros and poles
of the $Q_i$ and the poles of the $h_j$. Use the
divisor
$
                     E=S+2(dif a)_0 .
$
At derivative order $l$ the polar divisor is bounded
by $P+l E$. Each differentiation can add one at a
pole, $omega_j$ has only simple poles in $S$, and a
zero of $dif a$ of order $m>=1$ can cost at most
$m+1<=2m$ there including the differentiation.
A pole of $dif a$ does not increase the bound.

The zero divisor of $dif a$ has degree at most
$2g-2+2delta$ by the canonical degree formula, since
its poles have degree at most $2delta$. Hence
$
 deg B_(k,a)<=k Pi+binom(k,2)(Pi+2 D+4g+4delta)
                              <=4k^2(A+g).                    quad (7)
$

#pagebreak()
= Variation on the contours

We require all boundary arcs of each contour to
avoid the zeros and poles of its $B_(k,a)$.
The finite sets for this requirement are available
before choosing levels, since the coordinate
functions and the germ list are already fixed.
In particular no $W_k$ vanishes or has a pole
on such an arc.

For this contour (4) and (7) give
$
       sum_"arcs" L(W_k)
          <= 2pi delta deg B_(k,a) + pi k delta D
          <=9pi k^2 delta (A+g).                              quad (8)
$
Indeed each radical in the $k$ removed factors
has half the angular derivative of its square.
Only the local orders of derivatives and the
meromorphic degrees matter in this estimate.

On any one arc let $m<=p$ be least with $F$ in
the constant span of the first $m$ columns there.
For $1<=k<=m$ use
$
            U_k=W(f_1,...,f_(k-1),F), quad R_k=U_k/W_k ,
$
where the Wronskian is in the same coordinate $a$.
Then $R_m$ is a nonzero constant, and for $k<m$
$
   frac(d R_k,d t)=a'(t)
          frac(W_(k-1) W_(k+1),W_k^2) R_(k+1) .              quad (9)
$
Indeed differentiation in $a$ of either determinant
changes just its last row. The complementary minor
identity on $U_(k+1)$ with the last two rows and
columns distinguished gives
$
           W_k partial_a U_k-U_k partial_a W_k
                       =W_(k-1) U_(k+1) .
$
This is also the ratio identity in the #ca.
All $U_k$ here are nonzero as germs by minimality,
so (9) allows (3) at each required step.

#pagebreak()
= The count

Since $F=W_1 R_1$, iterating (3) on (9) gives
on the arc
$
         L(F)<= p pi+p L(a')+5 sum_(k=1)^p L(W_k) .
$
Each Wronskian appears at most twice as a numerator
factor and at most to the second power in a
denominator in the iteration, with one further
allowance for $W_1$. This estimate is uniform
in the last index $m$ needed on the arc.

Summing (8) using (5), and using (6) and page
seven for the two other costs, bounds the total
absolute variation by
$
    40 pi p A^2+8 pi p A + 180 pi p^3 A(A+g) .
$
By the argument principle the number of interior
zeros counted with multiplicity is at most this
quantity divided by $2pi$. Interior holes just
use the opposite boundary orientation. With
$p<=M+1$ this proves (1).

The proof allowed arbitrary finite samples and
so does not require a separation parameter for
zeros approaching a cut. The argument has also
allowed arbitrary changes of sign on continuing
the individual terms to the comparison arcs.
Only *one* lift was used at each point of the
retained region.

== A sphere

For example in one complex variable take nonzero
polynomials $Q_i$ of degrees at most $b>=1$ and
rational coefficients $h_j$ of numerator and
denominator degrees at most $b$. On the projective
line use $g=0$, $D<=n b$ and $Pi<=M b$. The count
in any one packet is at most
$
               200 (M+1)^3 (1+(n+M)b)^2 .
$
This includes repeated or proportional radicands
and arbitrary products of distinct radicals per term.

#pagebreak()
= Two Coulomb contacts

Take $n>=3$ distinct real sites $p_i$ in dimension
three. Translate to put $p_1=0$, and write $b_i=p_i$.
Suppose every four distinct columns among
$
                P_i=(1,b_i,norm(b_i)^2), quad P_infinity=(0,0,1)
$
are independent. No size bound on the minors is
required. Use the bilinear dot product. On the
projective quadric $h w=y dot y$ write
$
        g_i=w-2 b_i dot y+h norm(b_i)^2, quad g_1=w .
$
For $i,j$ distinct, both different from one, use
the conic $X$ cut out on the quadric by $g_i=g_j=0$.
In the chart $w=1$ this reads
$
 z=y, quad u=z dot z=h, quad
 G_s=1-2 b_s dot z+u norm(b_s)^2, quad G_i=G_j=0 .
$
For the exterior labels $s!=i,j$ use roots $v_s^2=G_s$
with $v_1=1$, omitting zeros of these squared
distances. Put
$
 d_s=z-u b_s, quad C_s=(d_s,z times b_s), \
       W=C_i and C_j and sum_(s!=i,j) q_s frac(C_s,v_s^3) .     quad (10)
$
Here $and$ denotes exterior product. This is the
remaining condition of the #pr and #ti after allowing
arbitrary coefficients on the two contact columns.

*Application.* For arbitrary complex exterior strengths,
at least one nonzero, $W$ has at most $O(n^5)$ zeros
in one packet. Count multiplicity by the minimum
order of the entries. This includes $u=0$.
When all exterior strengths vanish the list is
identically zero and has no isolated zeros.

#pagebreak()
= Geometry of the restriction

Recall the #ct. For the polar form
$
   B((h,y,w),(h',y',w'))=h w'+w h'-2 y dot y'
$
the two site columns are null vectors with nonzero
pairing. Thus the orthogonal complement of their
span is nondegenerate of dimension three, cutting
out a smooth conic of genus zero. The Gram
determinant of any three distinct site columns,
allowing infinity, is twice the product of the
three off-diagonal entries, hence nonzero. Thus
each additional linear form $g_s$ cuts the conic
at two simple points. For infinity the form is $h$.

The pairs for different labels are disjoint. For
example, through three finite sites there is a
circle since no three sites are collinear, by
independence with infinity. For its center $c$,
radius $R$ and unit normal $e$, the two contacts
in $h=1$ are
$
                            x=c plus.minus ii R e .
$
Indeed these give zero squared distance to all three
sites. A further real site giving zero distance
would belong to the circle by real and imaginary
parts. Four columns on one circle are dependent
since the squared norm there is affine on the
plane. The same two points have $h!=0$, which
also excludes a coincidence with the infinity pair.

At $u!=0$ the two vectors $d_i,d_j$ are independent.
They are null with nonzero pairing
$-frac(u^2 norm(b_i-b_j)^2,2)$. At $u=0$ the two first
blocks agree and equal $z!=0$. The second blocks
differ since $z$ is null and cannot be parallel
to the real nonzero vector $b_i-b_j$. Thus the
two augmented columns are independent everywhere
in this chart, proving the span interpretation
of (10).

#pagebreak()
= A nonzero scalar on every branch

Use the entry of $W$ from the first three rows.
Subtracting the third column from the first two
in each determinant gives
$
 det(d_i,d_j,d_s)=u^2 L_(s)(z,u), \
 L_(s)(y,h)=det(b_i-b_s,b_j-b_s,y-h b_s).
$
Thus the entry is $u^2 T$, with
$
                        T=sum_(s!=i,j) q_s frac(L_(s)(z,u),v_s^3) .
$
If $q_s!=0$ for some $s!=1,i,j$, continue any branch
to a punctured neighborhood of a zero of $g_s$ on
the conic. Such continuation is possible since only
finitely many points are omitted. This zero has
$h w!=0$, and the numerator $L_s$ is nonzero there.
Indeed in the ordinary chart $h=1$ the last column
$x-b_s$ has nonzero normal component to the plane
of the three sites, by page twelve. Thus this one
term is unbounded while the others stay bounded.
No branch can be identically zero. If only the
anchor has nonzero strength, use $L_1$ at a
contact with $g_1=0$ in the same way to see that
$L_1$ is not identically zero on $X$.

On $X$ the functions $G_s=g_s/g_1$ have degree
at most two. The coefficients of $v_s$ in $T$
are the homogeneous quotients
$
                         q_s frac(g_1 L_(s)(y,h),g_s^2) .
$
These have degree at most four. Thus (1) gives
$O(n^5)$ for $T$. Multiplication by $u^2$ adds
at most four to the total order. Common zeros of
$W$ with their stated multiplicities are bounded
by this scalar count.

#pagebreak()
= The ordinary distance chart

In the chart $h=1$ write $x=y$ and use instead
$r_s^2=(x-b_s) dot (x-b_s)=g_s$ for $s!=i,j$.
Here the conic is given by the two vanishing
squared distances to $b_i,b_j$. Take the equation
$
  det(x-b_i,x-b_j,sum_(s!=i,j) q_s frac(x-b_s,r_s^3))=0 .
$
It measures the tangential component of the exterior
force. Indeed the first two vectors are independent
normals to the two levels, and their cross product
spans the tangent line. The scalar is
$
                  sum_(s!=i,j) q_s frac(L_(s)(x,1),r_s^3).
$
This time each nonzero exterior coefficient has
its own simple pair of radical contacts, including
the anchor. In homogeneous coordinates the radicands
are $g_s/h$ and the coefficients of the radicals
are $frac(q_s h L_s,g_s^2)$. We get the same $O(n^5)$
bound in a packet for these *ordinary* roots, with
the same convention on zero exterior data. In
particular changing the normalization used for
the test does not require one packet of ordinary
roots to be one packet of ratios.

There are $O(n^2)$ choices of the two labels. In
either formulation one may use different packets
for different pairs at total cost $O(n^7)$ for one
per pair.

This calculation concerns the exact contact and
the restricted equation. At a genuine off-site
solution neither of the two squared distances
vanishes. Passing an extremely small value of (10)
at nearby arguments to a zero on the conic would
require additional control.

#pagebreak()
= Several rows with few independent parities

Let $d>=2$, $n,b,M>=1$ be integers. On $CC^d$ take
nonzero polynomials $Q_i$ of degrees at most $b$,
$1<=i<=n$. Use the radicals and one packet of page
two. Take $d$ equations
$
         F_a=sum_(j=1)^(M_a) h_(a j) r^(gamma_(a j))=0 ,
              quad 1<=M_a<=M, quad gamma_(a j) in {0,1}^n .
$
The $h_(a j)$ are rational functions of the base
coordinates of numerator and denominator degrees
at most $b$. Work off every denominator zero
and off the zeros of the $Q_i$.

For each of the first $d-1$ rows pick one listed
parity $gamma_(a 1)$. Let $s$ be the dimension over
$bb(F)_2$ of the *joint* span of the differences
$
             gamma_(a j)-gamma_(a 1) quad (1<=a<d).
$
There is no parity condition on the last row.
Set $B=b(M+n(s+1)+1)$.

*Theorem.* The sum of local intersection multiplicities
of the isolated solutions in the packet is at most
$
 200 (d+2) (M+1)^3 B^2 4^s (2B)^(2(d-1)) .               quad (11)
$
In particular this is subexponential in $n$ for fixed
$d$, polynomial $b,M$ and $s=o(n)$. The choice of
exceptional row is arbitrary. One can also apply
the theorem after any row operations giving such
a system and preserving the local ideals in the
open set in question, counting the new term and
degree bounds.

We first consider simple solutions. We only need to
control local branches of the first $d-1$ equations
through these solutions, even if there are also
components of larger dimension.

#pagebreak()
= A cover of degree at most $2^s$

Multiply each of the first $d-1$ rows by its
selected radical monomial. This is a unit in the
open set. After replacing squares by $Q_i$, each
new parity belongs to the indicated span and
the coefficient numerators have degrees at most
$b+n b$. Fix a basis $w_1,...,w_s$ of that span
using binary representatives. Introduce variables
$
             v_l=r^(w_l), quad
             v_l^2=product_i Q_i^(w_(l i)) .                 quad (12)
$
For a binary vector $gamma$ in the span write
$gamma=sum_l epsilon_l w_l$ modulo two, with binary
$epsilon_l$. Then
$
 r^gamma=frac(product_l v_l^(epsilon_l),
                  product_i Q_i^(m_i)), quad
 m_i=frac(sum_l epsilon_l w_(l i)-gamma_i,2) .
$
Here $0<=m_i<=s$. Clearing the original denominators
in each row and the common product $product_i Q_i^s$
gives polynomial equations with degrees in the base
variables at most $B$ and total degree in the
$v_l$ at most $s$.

Off the excluded loci the auxiliary equations
(12) give a local graph over the base for each
choice. In the graph agreeing with a selected simple
solution our cleared rows are the original first
$d-1$ rows times units. Those rows have independent
derivatives. Their common zero set is therefore
a smooth curve near the point, projecting locally
isomorphically to a smooth curve germ downstairs.

Use only irreducible curve components of this
polynomial system containing such germs. Each has
a curve as its image closure since projection is
finite by the monic equations (12). Use the compact
normalization $Y_j$ of each such curve upstairs.
Write $e_j$ for the degree of its projection to the
base, counting the degree onto the image times
the projective degree of that image.

#pagebreak()
= Degrees over the base

We claim
$
                         sum_j e_j<=2^s (2B)^(d-1) .          quad (13)
$
On $Y_j$ denote the base coordinates by $x_i$ and
at each point $p$ write $a_p$ for their maximum
pole order, zero if they are regular. Some $x_i$
has a pole at each point at infinity by (12). A
generic affine linear function in $x$ has exactly
these pole orders. Its zeros are the intersections
with a generic hyperplane in the base, so
$
                        e_j=sum_(p in Y_j) a_p .
$
Indeed the projection is a finite covering of its
image curve away from finitely many exceptions,
by the local form of maps of normalizations. A
generic hyperplane is transverse and misses all
exceptions. It gives $e_j$ distinct points on our
affine curve upstairs, avoiding intersections with
other components and having full row rank and
all $v_l!=0$. The last conditions hold on a nonempty
open part of that curve, so exclude only finitely
many further points and images.

Put $K=n b$ and substitute $v_l=t_l^K$. Each chosen
point now gives $K^s$ distinct simple isolated
points since all $v_l$ are nonzero. Equations (12)
have become polynomials of degree at most $2K$
and the other rows have degree at most
$B+s K<=2B$. The slicing equation is linear.
Affine Bézout for isolated solutions therefore gives
$
            K^s sum_j e_j <= (2K)^s (2B)^(d-1).
$
One may equally preserve these simple points under
a generic perturbation of the equations of the
stated degrees and use projective Bézout.

#pagebreak()
= A linear genus estimate

On $Y_j$ we claim
$
                          g_j<=1+d B e_j .                    quad (14)
$
In all $d+s$ coordinates $y=(x,v)$ take the signed
maximal minors $J_i$ of the Jacobian of the $d+s-1$
polynomial equations before the power substitution.
Generically the rows have full rank on this curve.
Thus $J$ gives a nonzero meromorphic tangent field
on the normalization. In a local parameter $t$ write
$
                    J_(i)(y(t))=H(t) frac(dif y_i,dif t)
$
for all $i$, with the same meromorphic multiplier,
since both vectors span the tangent generically.

At a finite point with $J!=0$ the curve is smooth,
and some coordinate has nonzero derivative. If
$J=0$, let $m$ be the least positive vanishing
order among the nonconstant coordinates after
subtracting their values at this point. All $J_i$
vanish to order at least $m$, by polynomiality.
Using a coordinate of order $m$ shows that $H$ is
regular here too. Thus there are no finite poles
of the tangent field $H partial_t$.

At infinity the pole orders of the $v_l$ are at
most $K a_p$ by (12). Give the base variables weight
one and the $v_l$ weight $K$. The auxiliary equations
have weight at most $2K$ and the other rows weight
at most $2B$. Every minor has weight at most
$
                      2K s+2B(d-1)<=2d B .
$
It therefore has pole order at most $2d B a_p$.
Use a base coordinate of pole order $a_p$. Its
derivative has a pole, so the same upper bound
holds for $H$. Summing gives total pole degree
at most $2d B e_j$. The divisor of a meromorphic
tangent field has degree $2-2g_j$, proving (14).

#pagebreak()
= The last row and multiplicities

On $Y_j$ each radicand and each coefficient of the
last row has meromorphic degree at most $b e_j$.
Indeed both numerator and denominator lie in the
space of functions with poles bounded by the same
divisor $sum_p b a_p [p]$. Their quotient has
degree at most that divisor's degree, by counting
zeros of a generic linear combination. None of
the denominators or radicands vanishes identically
on a component used here. Hence
$
             A<=1+b(n+M)e_j<=B e_j, quad
             A+g_j<=(d+2)B e_j .
$
Every selected simple solution lifts to a smooth
point of one of our curves by (12). On this germ
the last equation has a simple zero by independence
of the $d$ rows, so (1) counts it. We may discard
the requirement that the chosen radicals reproduce
the auxiliary $v_l$ elsewhere on the normalization.
Each simple point fixes one lift to this system
by the packet, and there is only one branch there.
A branch with identically zero final equation
cannot contain such a simple solution. Summing (1)
and using $sum_j e_j^2<=(sum_j e_j)^2$ proves (11)
for simple solutions.

For any finite list of isolated solutions take
small disjoint closed balls inside the packet
domain, with no other solutions on them. Divide
each row by its first listed radical monomial
and take a generic small constant shift of each
quotient. This just subtracts a constant from the
corresponding coefficient, preserving all degree
and parity bounds. The quotient map is holomorphic
on the balls. Its boundary values stay off zero
under small shifts, and regular values are dense.
By conservation of local complex intersection
number, equivalently the local degree with every
regular inverse image counted positively, each
multiplicity is recovered by these simple points.
This gives (11) without a regularity hypothesis.

#pagebreak()
= Fixing two levels

In the chart $w=1$ one can also fix any two levels
$
                        G_i=alpha, quad G_j=beta
$
with $i,j$ distinct and different from the anchor.
For *all* distinct real sites, without four-column
independence, the following counts in one packet
are $O(n^5)$.

+ Count the isolated zeros of (10) on this restriction.
  One may instead take just one scalar entry.
+ If $alpha beta!=0$, count isolated zeros of the
  full field, or any one of its entries, on the
  restriction. Here include the contact labels
  in the field and in the packet.

The field may use either the first three rows or
the augmented columns. Omit the zeros of all
radicands in use. Work on the reduced curve and
count by the orders on its normalized branches,
using the minimum over the entries. A branch
where the whole list vanishes contributes no
isolated zeros.

Indeed the two linear equations on projective
space are $g_i=alpha w$ and $g_j=beta w$.
They are independent because the vectors
$(b_i,norm(b_i)^2)$ and $(b_j,norm(b_j)^2)$
are independent for distinct real nonzero $b_i,b_j$.
Their plane cannot lie on the smooth quadric.
Otherwise a three-dimensional totally isotropic
subspace would lie in its two-dimensional orthogonal
complement. Thus we have a conic, possibly reducible
or double. Use its smooth conic or at most two
lines, discarding components entirely excluded by
the chart or the radicands.

#pagebreak()
= The count on the fixed levels

On each such component the $G_s$ have degrees
at most two. Write
$
                  D_s=(y-h b_s,y times b_s) .
$
Each entry of the field has coefficient of $v_s$
given by the corresponding entry of
$
                  q_s frac(w D_s,g_s^2).
$
For the exterior product (10) the coefficient is
$
                q_s frac(D_i and D_j and D_s,w g_s^2).
$
The degrees of these functions are at most six.
For a vector use a constant linear combination
of the entries preserving the minimum order at
each of a finite sample of zeros on the branches.
This needs only finitely many proper linear
exclusions on the combination. Now apply (1).
This proves both counts.

In particular any isolated zero of the full field
in the three-dimensional open set lying on these
two levels is counted at least once in the second
bound. This gives a bound on its presence, without
a comparison of its three-variable multiplicity
to that on the restricted curve.

Under the independence on page eleven, (10)
with at least one exterior strength nonzero still
has no identically zero branch for *all sufficiently
small* $alpha,beta$. Indeed smoothness of the
conic, the simple and disjoint intersections with
the exterior hyperplanes including $w=0$ and
$h=0$, and nonvanishing of each $L_s$ at its
intersections with $g_s=0$ persist by continuity
and compactness. The determinant identity on
page thirteen is algebraic in $z,u$ and does not
use the vanishing levels. Its proof of nonvanishing
applies unchanged. This neighborhood can depend
on the sites, independently of the strengths.

#pagebreak()
= Area on a hypersurface in a packet

In $d>=2$ dimensions let $F$ be just one row with
the data of page fifteen. Let $S$ be the smooth part
of its reduced zero hypersurface in the open packet,
omitting any open component on which the row is
identically zero. For an ambient holomorphic map
$R=(R_1,...,R_(d-1))$ write
$
                  abs(dif R_j)^2=frac(ii,2)
                         dif R_j and overline(dif R_j).
$
Suppose each fiber in the ambient packet has at
most $N$ isolated intersections with $F=0$.
The area formula for every nonnegative Borel $f$
then gives
$
 integral_S f(R) thin abs(dif R_1)^2 and dots.c and abs(dif R_(d-1))^2
        <= N integral_(CC^(d-1)) f(w) dif V(w),                 quad (15)
$
where $V$ is ordinary Euclidean volume. Indeed
where the differential on $S$ is invertible each
preimage is an isolated intersection. Elsewhere
the pulled-back volume vanishes. Use the ordinary
change of variables on countably many injective
patches with a disjoint measurable subdivision.

For coordinate projections one can use
$
                   N=200 (M+1)^3(1+(n+M)b)^2
$
by the sphere estimate on each affine line. Lines
where an excluded polynomial vanishes identically
give no points. Summing over the $d$ coordinate
projections gives complex hypersurface volume
at most $d N (pi r^2)^(d-1)$ in any polydisk
of radius $r$, by expanding Euclidean volume
on each complex tangent hyperplane as the sum
of these pulled-back volumes. More generally for
ambient rational maps of degrees at most $b$
off their poles, use (11) with $s=0$ for the
equations $R_j=w_j$ and the row $F$.

#pagebreak()
= Logarithmic areas for Coulomb rows

In the setting of pages twenty and twenty-one
take one scalar field entry or one scalar entry
of (10) for $F$. Use $R=(G_i,G_j)$ on its surface
$S$. For any real intervals $I_i,I_j$ of finite
length, on the part where both $G_l$ are nonzero
and $log abs(G_l) in I_l$, formula (15) gives
$
 integral abs(dif log G_i)^2 and abs(dif log G_j)^2
                    <= C n^5 abs(I_i) abs(I_j) .
$
Here $abs(I_l)$ denotes length. Indeed use
$f(w)=abs(w_1 w_2)^(-2)$ on the product of the
indicated annuli and zero elsewhere. Each planar
logarithmic area is $2pi$ times the length of
the interval. The estimate does not depend on
the offsets of the intervals.

The same result holds in the ordinary chart
for the squared distances $Q_i,Q_j$ instead of
$G_i,G_j$. Take a scalar field entry there, or the
scalar determinant on page fourteen. Fixing the
two levels gives $g_i=alpha h$ and $g_j=beta h$,
again independent since the coefficient of $w$
is one in each and $b_i!=b_j$. The coefficients
of the radicals have homogeneous expressions
$
       q_s frac(h (y-h b_s),g_s^2), quad
       q_s frac(h L_s,g_s^2)
$
respectively, using the indicated component in the
vector expression. The argument on the same
types of conics gives $N=O(n^5)$ again.

These are deterministic integral bounds for one
row. In the #co argument the curve is defined by several
rows and the area bound uses a random perturbation
of the strengths. Formula (15) alone does not
extend that argument to a fixed system of strengths.

#pagebreak()
= Scope of the dimension step

The estimate uses two different kinds of information.
On a curve we pay for meromorphic degrees on the
base and for its genus, irrespective of the degree
of the full radical cover. To obtain that curve
from several equations we do pay for a cover.
Only parities in the rows defining the curve
enter that payment.

For instance, if each of the first $d-1$ rows
uses a common monomial times products of a fixed
list of $s$ radical monomials, these rows meet the
rank hypothesis with rank at most $s$. The final
row may use all $n$ individual radicals independently.
Conversely a single row using all the individual
radicals separately already contributes $n-1$
independent differences. In this case (11) does
not improve the usual count from lifting all signs.

In dimension two the curve estimate also bounds
the number of intersections of a single row with
a *given* algebraic curve of bounded degree, at
isolated intersections in a packet. One pulls back
to the normalization, counting by orders on its
branches. It does not yet bound the angular variation
of a second row on the packet boundary of the
first row's own zero curve with a subexponential
cost for unrestricted rank. The estimate (4)
on that curve would charge degrees on the whole
curve, including other sign choices.

Similarly the exact restriction on pages eleven
through fourteen costs no strength margin. It
does not give a uniform lower bound on a surrounding
contour, or a bound on how many nearby off-contact
solutions can approach the restriction. Those
issues remain for an application to a moving
parameter as in #co.
