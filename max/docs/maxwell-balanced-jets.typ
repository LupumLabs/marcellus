#set document(title: "Transverse separation from a quadratic test on harmonic jets")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let fp = link("maxwell-folded-priority.typ")[one variable test]
#let bpr = link("https://arxiv.org/pdf/math/0603256#page=7")[Basu, Pollack and Roy, Theorem 5.1]
#let cp = link("maxwell-complex-planes.typ")[complex plane estimates]
#let tensor = $⊗$
#let deg = math.op("deg")
#let avg = math.op("Avg")

= Two centers at the same precision

At a suitable scale the size of a holomorphic
field on balls singles out a group of nearby
zeros in one transverse variable. This is
the mechanism of the #fp. We give a test in
*two* transverse variables. It uses the same
three bounds on concentric balls and one
quadratic expression in the Taylor coefficients.

The test is large at a real center for a real
harmonic field attaining the required size.
Averaging over planes proves this assertion
without a discriminant or a lower bound on
a large minor. The test continues to complex
centers. A lower bound on it forces separation
there, even without harmonicity.

The argument uses the harmonic measure of
two small disks in a line. If they are at
the wrong separation, mixed coefficients
with many slots along the line must be
small. A skew matrix in the quadratic test
forces those slots to occur.

We also show how to replace the centers in
a chart by points on finitely many algebraic
curves. Precision in this approximation is
chosen *after* the separation estimate.
All results here are on paper.

#pagebreak()
= A scale and a field

Take $n$ sufficiently large, $ell=log(n+2)$
and fixed $A>=1$. Use
$
 ell^4<=b<=n^A, quad 10<=mu<=n^A, quad
                   Lambda=mu b, quad abs(H)<=n^A , \
             epsilon=10^(-7), quad eta=10^(-4) .
$
Use the Hermitian norm in $CC^3$ and the
maximum norm for a field $F$ of at most
$n^A$ holomorphic components. At a center
$Z$ put
$
       M_f (Z)=max_(norm(h)<=e^(-f)) norm(F(Z+h)).
$
Require holomorphy on a neighborhood of the
balls in use. Say $Z$ satisfies the three
bounds if
$
    log M_(x b)(Z)<=-H-Lambda log x+epsilon Lambda
                  quad (x=0.99,1,1.01).                      quad (1)
$
The convention is $log 0=-infinity$. These
are upper comparisons with
$log M_f+Lambda log f$ near its maximum.

Write $T_m$ for the order $m$ symmetric Taylor
tensor of a single component at the indicated
point, so its homogeneous polynomial is
$T_m [h,...,h]$. This includes division of the
derivative by $m!$. We use the orders
$
                   0.96 mu<=m<=1.04 mu .                    quad (2)
$
There need be no prior choice of an order or
component. In particular an empty interval
of integer orders will simply exclude the
real launch on page four.

#pagebreak()
= The quadratic expression

Use real unit normals $u$ and
$A_u h=u times h$, extended complex linearly.
Put $p=2 floor(m/2)$ and let $I$ be the
three by three identity matrix. For a Taylor
tensor define
$
  B_u (T_m)= T_m^top
      lr((A_u^(tensor p) tensor I^(tensor (m-p)))) T_m .    quad (3)
$
Here the transpose indicates a bilinear
contraction in the standard coordinate basis.
There is one matrix per slot, with zero or
one final identity. This is holomorphic in
the jet. There is no complex conjugation.

Use the score
$
 S_u (Z)=H+frac(1,2) log max
                e^(-2m b) abs(B_u (T_m (Z+h))) ,             quad (4)
$
taking the maximum over the components, (2)
and $norm(h)<=e^(-b)$. An empty maximum
before taking the log is zero. We include
these translations to give the score a
useful modulus of continuity.

Fix an orthonormal real frame with last
axis $u$ and write $Z=(y,t)$ in this frame,
$y in CC^2$. Our upper bounds are always
on balls in the *three* variables, including
when we compare two positions in one
$t$ fiber. The two centers must use the
same field on their common neighborhood.

#pagebreak()
= The separation theorem

*Theorem 1.* At any center satisfying (1),
$
                       S_u (Z)<=2epsilon Lambda .            quad (5)
$
There is a list of polynomially many real
unit normals, fixed before seeing the field,
with the following property. Suppose at $Z$
the Taylor tensors are real and trace free
in each component, and
$
                         M_b (Z)>=e^(-H) .                  quad (6)
$
Then some normal on the list satisfies
$S_u (Z)>=-epsilon Lambda$.

For any real unit normal $u$ suppose (1)
holds at $Z$ and
$
                       S_u (Z)>=-10^(-4) Lambda .             quad (7)
$
Throughout the annulus in the same $t$ fiber
$
       e^(-(1+eta)b)<=norm(Z'-Z)<=e^(-(1-eta)b)
$
one has
$
            log M_(1.01 b)(Z')> -H-0.0096 Lambda .            quad (8)
$
In particular no other center satisfying (1)
can lie in that annulus. Its own score would
not be needed in the comparison.

The real assertion uses (1) as well as (6).
The trace condition means contraction of any
two slots with $I$ gives zero. It holds for
the Taylor tensors of each real harmonic
function. For example all six components
of the inverted Coulomb field are harmonic
as in the #cp, and on the real positive
sheet their tensors are real for real charges.

#pagebreak()
= The cost of translation

For each $m$ and component use Cauchy on a
polydisk of radius $e^(-b)/4$ about $Z+h$
in any orthonormal coordinates. The polydisk
lies within $2e^(-b)$ of $Z$. By convexity
of log suprema in log radius and (1) at
$b,0.99b$,
$
      log M_(b-log 2)(Z)<=-H+epsilon Lambda+O(mu).
$
One may take the convexity on every complex
line through $Z$ and then the supremum. Thus
every entry of $e^(-m b) T_m (Z+h)$ costs at
most $exp(-H+epsilon Lambda+O(mu))$ in modulus.
In fact tensor entries in those coordinates
are polynomial coefficients divided by
multinomial coefficients. Since even a sum
of $9^m$ such products in (3) costs
$exp(O(mu))$ beyond their size, this proves
(5). Here and below $mu+ell=o(epsilon Lambda)$
uniformly.

For the real assertion take a component
attaining (6). At the center scale its
order $k$ homogeneous polynomial by $e^(-k b)$.
Its supremum on the unit ball has log at most
$
  -H+epsilon Lambda+
  min(-Lambda log 0.99-0.01k b, \
                    -Lambda log 1.01+0.01k b)
$
by Cauchy on lines. For $k$ outside (2) this
is at most $-H-0.00029 Lambda$. Above the
interval the bounds decrease geometrically
in modulus. Below it there are $O(mu)$ terms.

#pagebreak()
= Averaging on the sphere

Consequently some order in (2) for this
component has
$
           e^(-m b) norm(T_m)>=e^(-H)/(4mu) ,                quad (9)
$
using Euclidean tensor norm, which bounds
the supremum on the unit ball. We claim
for real symmetric trace free $T_m$ that
$
     avg_u B_u (T_m)=
                   frac((-1)^(p/2),p+1) norm(T_m)^2 .        quad (10)
$
Use probability area on the real unit sphere.

Indeed the moment of $p$ coordinates of $u$
is the sum of products of Kronecker deltas
for all pairings divided by $(p+1)!!$, the
product of odd integers up to $p+1$. This
follows by comparing on repeated vectors,
since $u$ projected to a real unit vector
is uniform on $[-1,1]$. For each paired
group of slots the two skew matrices give
$
 sum_(a=1)^3 (A_(e_a))_(i j) (A_(e_a))_(k l)
                     =delta_(i k) delta_(j l)-delta_(i l) delta_(j k).
$
The first term traces slots in a single
tensor and vanishes. The second interchanges
two indices between the tensors with a minus
sign. By symmetry every pairing gives
$(-1)^(p/2) norm(T_m)^2$, including the last
identity slot if present. There are $(p-1)!!$
pairings, proving (10).

Use a grid of $2 ceil(2mu)+1$ equally spaced
angles per variable in the usual two spherical
angles, both ranging over a full turn. Formula
(3) is a trigonometric polynomial of degrees
at most $p$. Finite Fourier inversion bounds
its maximum by the grid size times the largest
grid value in modulus. Now (9), (10) give
the claimed lower bound in (4) even with $h=0$.

#pagebreak()
= Two inner disks

Suppose now (1) holds at $Z$ but (8) fails
at a point of the annulus. Use unitary
coordinates based at $Z$ with first basis
vector $v$ along $Z'-Z$, second in the same
transverse plane, last $u$. Write the
coordinate displacements as $(s,w)$ with
$w in CC^2$. Thus $Z'$ has coordinates
$(a,0)$ with positive $a=norm(Z'-Z)$.

Put
$
        R=e^(-0.99 b)/2, quad r=e^(-1.01 b)/2 .
$
For any component and two-index $alpha$,
write $l=abs(alpha)$ for total degree
and consider
$
        f(s)=e^(-b l) [w^alpha] F(s,w)
$
in these coordinates, using the indicated
component. For $l<=0.7mu$, put $q=l/mu$.
Cauchy in $w$ gives the bounds
$
 log abs(f)<=-H+Lambda U quad "on" abs(s)<=R, \
 log abs(f)<=-H+Lambda V quad "on" abs(s)<=r
                          " or " abs(s-a)<=r, \
 U=0.0101-0.01q, quad V=-0.00959+0.01q .                     quad (11)
$
Indeed use polydisk radii $R$ and $r$
respectively. The losses $l log 2$ are
$o(epsilon Lambda)$ and
$-log 0.99<0.010051$, $log 1.01>0.00995$.
In particular $U>V$. We will gain a fixed
fraction of $Lambda$ at the intermediate
scale by using *both* inner bounds.

#pagebreak()
= The intermediate estimate

Remove the two closed inner disks from
the outer disk. On the remainder put
$
 beta(s)=frac(log(R^2/4)-log abs(s(s-a)),
                    log(R^2/4)-log(r a/2)).
$
This is harmonic. On the outer boundary
$abs(s(s-a))>=R^2/4$, giving $beta<=0$.
On the two inner boundaries it is at
least $r a/2$, so $beta<=1$. The disks are
disjoint and strictly inside since
$r/a+a/R=o(1)$. For $abs(s)<=2e^(-b)$ in
the remainder,
$
     beta(s)>=frac((0.02-eta)b-O(1),(0.03+eta)b+O(1))>0.65 .
$
Use $a<=e^(-(1-eta)b)$ in the numerator
and $a>=e^(-(1+eta)b)$ in the denominator.

Thus the maximum principle with harmonic
upper bound
$
                -H+Lambda (U-(U-V)beta(s))
$
gives for $abs(s)<=2e^(-b)$
$
        log abs(f)<=-H-0.00059 Lambda .                     quad (12)
$
Indeed $0.35U+0.65V<=-0.0005985$ for
$q<=0.7$. Inside the inner disks use (11)
directly. This is where the separation
interval matters. The second disk has
capacity comparable to that of the first
at the intermediate radius even if the
two centers are much closer to each
other than to the outer circle.

#pagebreak()
= Slots along the line

Scale *all* variables by $e^(-b)$ and use
ordinary Taylor coefficients of the resulting
series about zero. If $l<=0.7mu$ then (12)
and Cauchy give log bound
$
                      -H-0.00059 Lambda-k log 2
$
for the coefficient with first variable degree
$k$ and $w$ degree $l$. For total degree $j$
above $1.07mu$ use the outer bound of (1)
on a polydisk of radius $R$. This gives
$
         -H+0.010051 Lambda+epsilon Lambda
                               -j (0.01b-log 2) .
$
The latter is at most $-H-0.00062 Lambda$
for large $n$ and continues to decrease
by at least $0.009b$ per order.

Now translate in the scaled variables by
any vector of norm at most one. Consider
an entry of the scaled order $m$ tensor
with at least $0.42mu$ slots in direction
$v$. It receives contributions only from
monomials having first degree at least
$0.42mu$. Up to total degree $1.07mu$ this
leaves $l<=0.65mu$. Above this degree
the outer estimate suffices.

At total degree $j$ the number of terms and
binomial losses together cost at most
$(j+2)^2 2^j$. Translated tensor entries
are again bounded by polynomial coefficients.
Summing the bounds, every such entry has
log modulus at most
$
                     -H-0.00055 Lambda .                    quad (13)
$
The $O(mu)$ losses are negligible and
the high series still decays geometrically.

#pagebreak()
= Contraction in a complex basis

The first and second basis vectors need
not be real. If the unitary change of
basis has columns in the matrix $D$, each
matrix $A_u$ in (3) becomes
$
                           D^* A_u overline(D)
$
in contracting the Taylor entries in that
basis. This follows by writing each old
covariant entry in terms of the new ones
using the inverse basis change. The matrix
is still skew symmetric, and supported on
the first two rows and columns since the
last basis vector is $u$. The last identity
matrix if present becomes $D^* overline(D)$.
All entries of the new matrices have modulus
at most one.

Thus in every nonzero term of (3) there are
at least $p$ first slots *between* the two
tensors. At least one tensor uses at least
$
               p/2>=(0.96mu-1)/2>=0.42mu
$
such slots. Use (13) for it, and page five
for the other. The sum of at most $9^m$
products gives
$
               S_u (Z)<=-0.00025 Lambda ,
$
contradicting (7). This completes Theorem 1.
Only the contraction test has been continued
from the real data. A complex harmonic
tensor itself may have zero contraction
for every plane, for instance a power of
a single null linear form of order at least
two.

#pagebreak()
= A regularity estimate

On a holomorphic chart the function
$
             U_u=max(S_u,-0.001 Lambda)
$
is continuous and plurisubharmonic wherever
the closed balls in (4) are allowed. This
follows by maximizing a continuous family of
holomorphic log moduli clipped from below.
Suppose $Z$ satisfies (1). For
$norm(h)<=e^(-b)/10$ one has
$
    abs(U_u (Z+h)-U_u (Z))<=n^C e^b norm(h) .               quad (14)
$
Here and below $C$ may change and depends
only on $A$.

In fact consider the maximum over the
orders and components in (4), allowing
translations by a vector of norm at most
$rho$ and keeping the same weights $e^(-2m b)$.
Apply the clipping after taking half the log
and adding $H$. The resulting value as a
function of $log rho$ is convex nondecreasing
by the same line argument as on page five.
At $rho=2e^(-b)$ its upper bound is still
$2epsilon Lambda$, using $3e^(-b)$ in that
argument. Thus on
$0.8e^(-b)<=rho<=1.2e^(-b)$ the slopes cost
at most $C Lambda$. Inclusion between balls
of radii $e^(-b) plus.minus norm(h)$ gives (14).

The use of translation before taking the log
permits this estimate without a division by
a possibly very small contraction. It also
allows the test to be large for a complex
tensor whose contraction vanishes at the
center itself.

#pagebreak()
= Curves recording the centers

Use a single chart with
$
   norm(Z_0)<=n^A, quad ell<=K<=b/10, quad
                            d_0=e^(-K).
$
Assume holomorphy and $log norm(F)<=n^A$
throughout the ball of radius $10d_0$ about
$Z_0$. No assumptions on $F$ outside this
chart are required. Fix one normal $u$ and
the associated coordinates on page three.
Work in $norm(Z-Z_0)<=d_0$. Use as centers
all positions satisfying (1) and (7).

*Theorem 2.* There is a finite algebraic
model over $t$ of polynomial degree and
fiber size such that every center has a
model point $(y',t)$ with
$
                   norm(y-y')<e^(-(1+0.9eta)b) .            quad (15)
$
One may take the model to be the product
in the fiber of the root sets of two monic
polynomials in the respective coordinates
of $y$. Their total degrees are at most
$n^C$ and coefficient moduli at most
$exp(n^C)$. Extra model points are allowed.

The theorem uses no consistent selection of
the close point. Its use is to supply branches
on projection disks. The exclusion of
intermediate distances between *centers*
in Theorem 1 allows one to make assignments
there even with the extra points.

#pagebreak()
= A polynomial list of tests

Put $r_*=e^(-(1+0.9eta)b)$. We construct a
vector polynomial $Q$ in $(y,t)$ such that
at every center $Z$
$
      norm(Q(Z))<=e^(-H-0.0099 Lambda), \
      norm(Q(Z'))>=e^(-H-0.00965 Lambda)
                    quad "if" norm(Z'-Z)=r_*                quad (16)
$
in its $t$ fiber. Use Euclidean norm on the
vector $Q$. The number, degrees and log upper
bounds on coefficient moduli are polynomial.

Indeed take the Taylor polynomial of the
field at $Z_0$ on the ball of radius $4d_0$,
to error $e^(-n^(4A+4))$. A polynomial
degree suffices by Cauchy on complex lines,
with the stated coefficient bounds by
$K<=n^A$ and translation. Expand that
polynomial at $Z'$ in the displacement
$e^(-1.01b) h$. Use all monomial coefficients
in $h$ as $Q(Z')$. This is also the definition
at $Z$. At $Z$ a coefficient of degree $j$
has modulus bounded by
$
     3^(j/2) exp(-H-Lambda log 1.01+2epsilon Lambda)
$
by Cauchy on the inscribed polydisk. To
deal with the factor $3^(j/2)$ at high orders,
for $j>2mu$ use (1) at $0.99b$ instead.
This gives the better bound
$
       3^(j/2) exp(-H+0.010052 Lambda-0.02b j).
$
The errors in the polynomial approximation
are absorbed on both balls. This proves
the central estimate with room to spare.
On the sphere in (16) the sum of the moduli
dominates the polynomial supremum on the
unit ball in $h$, so (8) gives the lower
bound since $ell=o(Lambda)$.

#pagebreak()
= Projecting the tests

Consider any sphere $norm(y'-y)=r_*$ at
fixed $t$ on which $Q(y',t)$ never vanishes.
We claim that a polynomial list of linear
maps $L$ to $CC^2$ of norm at most two can
be fixed for the chart such that on each
such sphere some one map satisfies
$
                  norm(L Q)>=n^(-C) norm(Q) .               quad (17)
$
The exponent is fixed after $Q$'s complexity
bound, independently of its coefficients.
Pad $Q$ by zero to at least two components
if necessary.

Take two independent uniform complex unit
rows. At a fixed unit vector the probability
that the image has norm below $delta$ is at
most $n^C delta^4$ by the planar densities
of the individual row evaluations. The map
$Q/norm(Q)$ of one sphere has a net of
radius $delta$ with at most $n^C delta^(-3)$
points for $0<delta<1$.

Here is a dimension check for the net.
Grid each real coordinate of this normalized
vector on $[-1,1]$ at mesh $delta/n^C$, fine
enough for diameter at most $delta$ in the
full space. The levels pull back to polynomial
inequalities on the real three-sphere, by
testing the numerator sign then squaring.
Their number is at most $n^C / delta$ and
their degrees are polynomial. Use two
stereographic charts in three variables.
The first inequality of #bpr bounds the
number of realizable words for $s$ tests
of degree at most $D$ by $C s^3 D^C$ here,
including grid equalities. This gives the
stated size. Keep one image per word.
This avoids a dimension cost in the power
of $delta$ even with many test components.

#pagebreak()
= One list for all spheres

By the net estimate and the row norm bound,
for $delta=n^(-C)$ sufficiently small the
probability of failure with threshold $delta$
on any one sphere is at most $1/4$.
To get (17) simultaneously we include
the short sampling argument.

On any list of $2k$ pairs of rows the possible
sets of failures, varying the sphere, number
at most
$
                             (k n)^C .
$
Indeed for fixed rows the failure condition
uses the real center variables and one
quantifier over $y'$ in the sphere. It is
given by polynomial tests of polynomial
degree. Fixed dimensional real quantifier
elimination followed by the sign condition
bound gives the assertion. The number of
components of $Q$ does not enter the number
of variables of this test. Restrict throughout
to spheres on which $Q$ has no zero.

Take $k$ independent pairs of rows. If some
sphere has all $k$ failures, then with
conditional probability at least $1/2$ a
second independent sample of size $k$ adds
at most $k/2$ failures on that sphere by
Markov's inequality. The events are measurable
by the same semialgebraic descriptions.
Conversely, after randomly splitting a combined
sample into two halves, for each set of at most
$3k/2$ failures the probability they include
the entire first half is at most $(3/4)^k$.
The union bound therefore gives
$
                         2(k n)^C (3/4)^k
$
for the original probability. Taking $k=n$
for large $n$ proves the existence of a list
as required.

#pagebreak()
= Zeros in the fiber

Use the list of (17) and fix
$D=1+deg Q$, taking degree at least zero
by convention. For each map take the pair
of polynomials in $y$ and $t$
$
                   L Q+sigma (y_1^D,y_2^D) ,                quad (18)
$
where $sigma=exp(-n^B)$ with $B$ a sufficiently
large fixed constant. We use a single $B$
large enough that the added terms on the
working region and its $r_*$ enlargement are
bounded by $exp(-n^(3A+3))$.

At a center use (16) and take a map which
works on its sphere. The norm of (18) on
the sphere is strictly larger than twice
its norm at the center for sufficiently
large $n$, by (17) and $ell=o(Lambda)$.
The pair has a zero inside. Indeed subtract
its central value first. This gives a zero
at the center, isolated since the leading
forms in $y$ have no common projective zero.
Every fiber for these fixed $t$ and any
constant target is bounded, hence finite.
The local degree at every zero is positive.
Move the target back to zero on the straight
line, keeping the sphere free of solutions.
Invariance of degree proves the claim.
No perturbation estimate for the location
of an individual multiple zero is needed.

For one pair the quotient over $CC[t]$
by (18) has basis $y_1^i y_2^j$ with
$0<=i,j<D$. In fact after dividing by
$sigma$ the leading monomials in a graded
order in $y$ are relatively prime. Reducing
an overlap in either order gives the same
remainder by first replacing both powers in
the product and then reducing lower degrees.

#pagebreak()
= Finite polynomials and stability

Use the characteristic polynomials of
multiplication by each $y_i$ in this basis.
At a zero in the fiber, evaluation gives
a nonzero left eigenvector, so the values
of the coordinates are roots. The degrees
and coefficient log bounds are polynomial.
Indeed reducing any basis element times a
coordinate decreases the total $y$ degree
in each replacement, with at most $2D$
steps along any path. The branching at
each step is polynomial with coefficient
log costs $n^C$ even after division by
$sigma$. Determinant expansion preserves
these types of bounds. For each coordinate
multiply the monic polynomials over the
whole list of maps. This proves Theorem 2,
including when there are no centers, in
which case a constant model point suffices.

For later use the resulting root sets have
a uniform continuity estimate. Fix any
$B_1>=1$. For $abs(t)<=2n^A$ and changes
$abs(Delta t)<=e^(-V)$ with $V=n^C$ large
enough after $B_1$, every root stays within
$
                           e^(-n^(B_1))                       quad (19)
$
of some root at the initial fiber. This
holds also in reverse, and a continuous
branch over such a disk has oscillation at
most the bound times twice the degree.
Indeed all roots are bounded by $exp(n^C)$
from the coefficients. A changed root
evaluated in the initial monic polynomial
has residual at most $exp(n^C-V)$ with
the exponent in $n^C$ fixed before choosing
$V$. Factor the monic polynomial to obtain
(19). For a continuous branch use the
connected groups of overlapping disks of
that radius. The same estimates apply to
the two coordinates separately.
