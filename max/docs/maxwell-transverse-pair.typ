#set document(title: "One pair of equations for transverse Coulomb jets")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.75pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let prof = link("maxwell-profile.typ")[jet profile estimate]
#let plane = link("maxwell-harmonic-planes.typ")[transverse plane estimate]
#let jets = link("maxwell-weighted-jets.typ")[weighted jets]
#let dis = math.op("dist")
#let deg = math.op("deg")
#let ii = math.upright("i")
#let poly = math.op("poly")

= One pair of equations for transverse jets

Suppose a list of holomorphic functions in
three variables has a large minor in a matrix of
Taylor coefficients in the first two variables.
Use one test at each point of interest. The
minor need not be the same from point to point.

We construct two fixed polynomial combinations
of the functions. Around *every* tested point
they define a finite map in the two transverse
variables, over a common small ball of target
values. The number of sheets is bounded by a
polynomial in the order and list size alone.
The map may have branch points. We give bounds
for its inverse images that remain valid through
those points.

In particular one can move to a small regular
level of the pair. The same transverse cylinders
still work, with the same degree. This provides
an alternative to changing the scalar equations
as a profile passes through different bands
in the #prof.

== Application

The input test is just the one used on the
strong Coulomb graph in #jets. In that example
the graph can have exponentially many sheets.
The precision of the construction depends on
the *logarithm* of their number. The degrees of
the multipliers and of the finite maps do not
depend on the number of sheets at all.

We prove this local assertion on paper. It does
not by itself transfer a sign weight or count
the equilibria of the original field.

#pagebreak()
= Charts and Taylor matrices

Let $p>=2$ be an integer and $A>=1$ a real
number. Use integers
$
  1<=K, quad K(K+6)<=Q<=p, quad 1<=ell<=p,
  quad N_Q=binom(Q+2,2).
$
Take at most $exp(A)$ complex coordinate charts
in three variables
$
              (y,t)=(y_1,y_2,t) .
$
One can simply use a disjoint collection of
open sets in $CC^3$. In each chart use a list
$u=(u_1,...,u_ell)$ of holomorphic functions
and a set of centers $E$. Write $z=(y,t)$ for
a center in the chosen coordinates. Assume
$norm(z)_infinity<=exp(A)$ and that its closed
polydisk of radius $exp(-A)$ is in the chart,
with $norm(u)_infinity<=exp(A)$ there. The
functions may differ between charts.

At each center require a minor of size $N_Q-K$
and modulus at least $exp(-A)$ in the matrix
whose columns are the coefficients through
total degree $Q$ in $w=(w_1,w_2)$ of
$
          w^alpha u_(l)(y+w,t), quad
           abs(alpha)<=Q, quad 1<=l<=ell .                   quad (1)
$
Use ordinary monomial coefficients including
the constant term. The matrix has $N_Q$ rows.

The minor condition is imposed only on $E$.
In particular no minor test is required along the
whole boundary of the cylinder to be constructed.
The centers themselves need not be zeros of $u$.
We use maximum norms for polydisks and coefficient
sizes. Euclidean norms in the finite dimensional
estimates give the same conclusions.

#pagebreak()
= The uniform pair

*Theorem.* Set $D=K+4$. There are complex
polynomials $A_(i l)$ in one variable, with
coefficients of modulus at most one, such that
the same pair
$
          g_i=sum_(l=1)^ell A_(i l)(y_i) u_l,
     quad deg A_(1 l)<=4, quad deg A_(2 l)<=16 D              quad (2)
$
works in all charts as follows. There is an
absolute $C$ with the following properties,
writing $delta=exp(-p^C A)$.

Each $z=(y,t) in E$ has a closed cylinder
$
    abs(w_1)<=s, quad abs(w_2)<=r, quad abs(tau)<=b ,
    quad delta<=s,r,b<=exp(-A)/4                            quad (3)
$
in the variables $(y+w,t+tau)$. On the
$w$ boundary, meaning equality for at least
one of the first two constraints, we have
$
                      norm(g)_infinity>=10delta .
$
On $abs(w_1)=s$ we also have $abs(g_1)>=10delta$.
Both bounds hold on the full closed $tau$ disk.

For each $tau$ in this disk there are at most
$p^C$ solutions of $g=0$ in the rectangle,
counted with complex multiplicity. Their number
is constant in $tau$ and may be zero. On each
slice with $w_2,tau$ fixed there are at most
$D$ zeros of $g_1$ in the first disk counted
with multiplicity.

These two counts, including multiplicities, are
unchanged by a perturbation of either or both
equations holomorphic on a neighborhood of (3)
and of maximum norm at most $2delta$ there.
The locations of the zeros can change.

#pagebreak()
= Inverse images and precision

Take a perturbed pair $h$ as on page three,
with perturbation of maximum norm at most
$delta$. Use
$h(w,tau)$ for its values on (3). If $m_0$
is the transverse count there, then for
$norm(lambda)_infinity<delta$ the $m_0$ solutions
of $h(w,tau)=lambda$ have monic characteristic
polynomials
$
  product_(h(v,tau)=lambda) (X-L(v))                          quad (4)
$
for every complex linear form $L$ on $CC^2$.
Count all solutions in the rectangle with
multiplicity. The coefficients are holomorphic
in $(lambda,tau)$ in the indicated open disks.
Write $S_tau$ for the set of roots at $lambda=0$.
Then, with an absolute $C'$,
$
  norm(h(w,tau))_infinity >= exp(-p^(C') A)
      min(1,dis(w,S_tau))^(p^(C')) .                          quad (5)
$
Use one for the last factor if the fiber is
empty. This holds throughout (3).

We will write $P$ for bounds of the form $p^c A$
with possibly different absolute exponents $c$.
Call a lower bound *visible* if it is at least
$exp(-P)$. The powers of $p$ can be enlarged at
each of a fixed number of stages. When a scale
is chosen after a bound $P$, it can be made
larger than any fixed polynomial in $p$ times
that bound, still with linear dependence on $A$.

Thus earlier visible margins can be imposed on
the chart data by increasing $A$ at the start.
One can make all three radii smaller than a
prescribed $exp(-P)$ in the same way. The
degree bound will never use $A$.

#pagebreak()
= Polynomials from the input test

At a center and for $i=1,2$, there is a
one-variable polynomial $p_i$ of degree at most
$K$, of maximum coefficient modulus one, with
$
 p_(i)(w_i)=sum_(l=1)^ell B_(l)(w) u_(l)(y+w,t)+E_(i)(w), \
      abs(E_(i)(w))<=exp(P) norm(w)_infinity^(Q+1)
                  quad (norm(w)_infinity<=exp(-A)/4).         quad (6)
$
The $B_l$ may depend on the center and $i$,
have degree at most $Q$, and have coefficients
bounded by $exp(P)$.

In fact, the $N_Q-K$ columns of the input
minor span a space having nontrivial intersection
with the span of the $K+1$ monomials in $w_i$.
Take the normalized polynomial in this
intersection. The coefficients expressing it
in the chosen columns have the claimed bound by
Cramer's rule. Here all entries are bounded by
$exp((Q+1)A)$ by Cauchy's estimate and the
matrix sizes are polynomial in $p$. This gives
equality through order $Q$. The error bound
follows from Cauchy on a smaller polydisk and
the geometric series, allowing for the number
of terms at each order.

In particular on the $w_1$ line some $u_l$
has a coefficient through order $K$ of modulus
at least $exp(-P)$. Indeed use (6) for $i=1$
at $w_2=0$ and compare the coefficient of
modulus one. We use (6) for $i=2$ later with
*both* variables moving. The possibly different
multipliers on its right will be harmless.

#pagebreak()
= Circles with a lower bound

For a nonzero polynomial $q$ of degree at most
$d$ in one variable and $0<rho<=1/8$, there
is a radius $s in [rho,2rho]$ such that on
$abs(w)=s$ one has
$
 abs(q(w))>= norm(q)_"coeff"
                (frac(rho,C(d+1)))^d .                       quad (7)
$
Here and below $C$ in intermediate inequalities
is an absolute constant. To see this factor the
polynomial with leading coefficient $a$ and
roots $alpha_j$. Its maximum coefficient modulus
is bounded by
$
               2^d abs(a) product_j max(1, abs(alpha_j)).
$
Avoid intervals of radius $rho/(10(d+1))$ about
the root moduli when choosing $s$. This handles
roots of modulus at most one. Each larger root
gives a factor at least half its modulus.

We also use $k+1$ real points of $[rho/8,rho/4]$
at mutual distances at least $rho/(C(k+d+2))$,
all satisfying (7) with $C(d+1)$ replaced by
$C(k+d+2)$. Choose them successively, avoiding
the same enlarged list of root moduli and all
previously chosen points with this last spacing.

For a holomorphic function on a disk of visible
radius, bounded by $exp(P)$ and with a visible
coefficient through degree $d<=poly(p)$, truncate
at degree $d$. Cauchy bounds the tail on the
above circles by $exp(P) rho^(d+1)$. Thus for
$rho=exp(-Lambda)$ with $Lambda=p^c A$ and $c$
sufficiently large we obtain a circle with
modulus at least $exp(-P) rho^d$ and at most
$d$ zeros inside, by (7) and Rouché. The $P$ in
the last lower bound can be fixed before $Lambda$.

#pagebreak()
= The first equation

Choose all coefficients of the first multipliers
in (2) independently, uniformly on the complex
unit disk. At each fixed center, the contribution
of the label found on page five to the first
$D+1$ coefficients of
$
                      g_1(y_1+w,y_2,t)
$
is a linear map of five complex coefficients.
It has least singular value at least $exp(-P)$,
uniformly at the centers.

Indeed let $a$ be any polynomial of degree at
most four with coefficient norm one. The translated
polynomial $a(y_1+w)$ has coefficient norm at least
$exp(-P)$ by translating back, since $abs(y_1)<=e^A$.
On a circle of radius between $rho$ and $2rho$
it has modulus at least $exp(-P)rho^4$ by (7).
On that very circle the supremum of the indicated
$u_l$ is at least $exp(-P)rho^K$ by its coefficient
bound. Hence the product has supremum at least
$exp(-P)rho^D$. The Taylor tail after order $D$
is bounded by $exp(P)rho^(D+1)$ with these $P$
chosen independently of $rho$. Use sufficiently
small visible $rho$ as on page six. This proves
the singular value assertion by bounding the sum
of the first $D+1$ terms by $(D+1)$ times the
maximum coefficient modulus.

For a parameter $B$ the probability that all
these coefficients of $g_1$ have modulus below
$2exp(-B)$ at the center is at most
$
                         exp(P-10 B).
$
Condition on all other labels. The allowed vectors
of the five coefficients lie in a ball of radius
$exp(P-B)$ by the singular value bound, giving
the assertion by ten-dimensional volume.

#pagebreak()
= Uniformity and the first disks

To replace the fixed center by all centers,
use a net drawn from $E$ in each chart. A net of
spacing $exp(-B-P)$ needs at most $exp(6B+P')$
points in total with $P'$ another bound of our
convention. This follows by packing in the six
real coordinates and using the bound on chart
count. Choose $P$ large enough that the jets
move by at most $exp(-B)$ from a net point to
its neighbors, by Cauchy's estimate on the
buffered charts and (2). These bounds are
independent of $B$. Taking $B=p^c A$ with $c$
large enough, page seven gives positive
probability of success on the net. Fix such
a first equation. At every center it has a
visible coefficient through degree $D$ in $w_1$.

Now choose
$
            rho=exp(-Lambda), quad R=rho^(D+1),
               quad Lambda=p^c A
$
with a new sufficiently large absolute $c$.
At each center choose the circle of page six
for $g_1$, of radius $s in [rho,2rho]$ in $w_1$.
It gives a lower bound $exp(-P)rho^D$ on that
circle. The same lower bound with factor $1/2$
holds for
$
                   abs(w_2), abs(tau)<= 2R ,
$
by the first derivative bounds $exp(P)$ since
$R=rho^(D+1)$. The number $d<=D$ of zeros
of $g_1$ inside the circle, counted with
multiplicity, is constant in these two variables.
Call these zeros the first roots. We allow $d=0$.

These choices give a full bidisk of parameters
for taking a product over the first roots,
without any separation requirement on the roots.

#pagebreak()
= Sampling the second equation

Put $k=16 D$. At each fixed center, apply the
real point version of (7) to $p_2$ of (6) with
scale $rho R$. This gives $k+1$ shifts $a_j$
in $[rho R/8,rho R/4]$ with mutual distances
at least $rho R/(C(k+K+2))$. For all these shifts,
$
                  abs(p_2(a_j))>=exp(-P)(rho R)^K .
$
Here $P$ can be fixed before $Lambda$. On
$abs(w_1)<=s$ at $w_2=a_j$ we have
$
 abs(E_2(w))<=exp(P) rho^(Q+1), quad
                 (rho R)^K=rho^(K(D+2)) .
$
Since $Q>=K(D+2)$ the error is at most half the
lower bound, by taking $Lambda$ sufficiently
large on page eight. The coefficient estimate
in (6) thus gives
$
              norm(u(y_1+w_1,y_2+a_j,t))_infinity
                                      >=exp(-P) .            quad (8)
$
Here and below $P$ may absorb polynomial multiples
of $Lambda$. In particular (8) holds at *every*
first root for these shifts. This step is why
we used the full Taylor matrix in two variables.

Choose the second multipliers in (2) independently
with all coefficients uniform in the complex unit
disk, now of degree at most $k$. We want some
one shift at which all $d$ values of $g_2$ on
the first roots have modulus at least $exp(-B')$.
The empty list succeeds automatically. For a
nonempty list we give the probability estimate
next.

#pagebreak()
= The interpolation probability

Specify a first root at each shift. These roots
are fixed before sampling the second equation.
The linear map from the coefficients of the
second multipliers to the $k+1$ resulting
values of $g_2$ has a right inverse of norm
at most $exp(P)$.

Indeed for arbitrary requested values, at each
shift choose a label attaining (8), set its
multiplier value to the requested value divided
by that component, and set the other multiplier
values to zero at this shift. Interpolate
separately in each label at nodes $y_2+a_j$.
They have size at most $exp(P)$ and mutual
distances at least $exp(-P)$. Lagrange
interpolation thus gives the asserted linear
right inverse, since $k<=poly(p)$.

It follows that the probability all the specified
values have modulus below $exp(-B')$ is at most
$
                  exp(P-2(k+1) B') .
$
For example the product of the $k+1$ singular
values is at least $exp(-P)$. By Cauchy–Binet
some square submatrix has determinant of modulus
at least $exp(-P)$ since the number of columns
is polynomial in $p$. Condition on the remaining
coefficients, then use the squared determinant
for complex volume.

If there is no successful shift, at each shift
we can specify a first root giving such a small
value. There are at most $D^(k+1)$ choices,
absorbed by increasing $P$. This proves the
same probability bound for failure at the fixed
center. The constants in it are independent
of $B'$.

#pagebreak()
= A product over the first roots

In the bidisk of page eight form
$
  H(w_2,tau)=
  product_(abs(w_1)<s, g_1=0) g_2(y+w,t+tau),                 quad (9)
$
with multiplicities and with value one if
$d=0$. This is holomorphic, bounded by $exp(P)$.
Indeed the power sums of the $d$ values on the
right, up to power $d$, are given by the contour
integrals
$
       frac(1,2 pi ii) integral_(abs(w_1)=s)
          g_2^j frac(partial_(w_1) g_1,g_1) dif w_1 .
$
Use the residue theorem and Newton's identities.
This argument applies also to families of pairs
depending holomorphically on extra parameters
as long as the contour is free of first zeros.

On success at a center, the product (9) has
modulus at least $exp(-D B')$ at $(a_j,0)$ for
some $j$. Fix this shift and use the same
radius $s$ in coordinates relative to a nearby
center. For displacements up to a visible
radius about the original center, the first
boundary lower bound on page eight holds with
one more factor of $1/2$, by Cauchy and that
visible margin. The number $d$ is unchanged
and the product stays bounded by $exp(P)$.
We allow centers here to move in a complex
neighborhood, using the original chart and
keeping $s$ and the offset $a_j$ fixed. Thus
by (9) and Cauchy the product changes at this
offset by at most $exp(P)$ times the distance
moved. This bound does not depend on $B'$.
Individual first roots need not be Lipschitz.

#pagebreak()
= Fixing the second equation

Take a new net from the centers with spacing
$exp(-D B'-P)$, with $P$ sufficiently large for
the preceding bounds. Its size is at most
$exp(6 D B'+P')$ for some $P'$ independent
of $B'$. At these net points use the circles
and shifts just constructed. Since
$
                  2(k+1)>6D ,
$
page ten lets us fix a second equation with
success at every net point, taking $B'=p^c A$
for a sufficiently large absolute $c$.
Page eleven gives at every center a radius $s$
and a shift $a_j$ with
$
       abs(H(a_j,0))>=exp(-D B')/2, quad
                          abs(a_j)<=rho R/4 .                 quad (10)
$
Use the first circle inherited from the net
point, now relative to that center. It works
on the entire bidisk of page eight and has the
same visible lower bound up to the fixed loss.

For each center apply the Taylor expansion
to $H(R X,0)$ on $abs(X)<=1$. It has a visible
coefficient through an order $D'<=poly(p)$.
Indeed the bound $exp(P)$ on the disk gives
a tail after order $D'$ for $abs(X)<=rho/4$
bounded by
$
                 2 exp(P) exp(-(D'+1) Lambda).
$
It suffices to take
$
               D'=ceil(frac(P+D B'+10,Lambda)) .
$
This is polynomial in $p$ *independently* of
$A$, as $P,B',Lambda$ are all powers of $p$
times $A$. Comparing with (10) and summing
the first $D'+1$ terms proves the assertion.

#pagebreak()
= Closing the transverse rectangle

Apply page six with a fresh small visible scale
to $H(R X,0)$ using order $D'$. We obtain
a circle $abs(w_2)=r$ of visible radius
$r<R/2$ on which $abs(H(w_2,0))$ has a visible
lower bound. There are at most $D'$ zeros inside
with multiplicities. By Cauchy and the product
bound, both conclusions hold, up to a factor
two on the lower bound, for $abs(tau)<=b$ with
a visible $0<b<R/2$. All choices are uniform
in the sense of page four.

On $abs(w_1)=s$ we already have the first
lower bound. To check the other face put
$abs(w_2)=r$ and fix $tau$ in its disk.
Writing $alpha_j$ for the first roots,
$
                 g_1=U(w_1) product_(j=1)^(d) (w_1-alpha_j)
$
with $U$ nonvanishing on the closed first disk.
It has a visible lower bound by the minimum
modulus principle, since the product is bounded
above on the circle and $abs(g_1)$ is bounded
below there. For $d=0$ this suffices.

At each first root the second equation has
modulus at least $exp(-P)$, by (9), since every
other factor is bounded by $exp(P)$ and $d<=D$.
By the derivative bound for $g_2$ this remains
true with a factor of $1/2$ within some visible
distance of the roots. Outside those disks
the product formula for $g_1$ gives a visible
lower bound. This proves the boundary claims
of page three after taking $C$ sufficiently
large in the definition of $delta$. The same
$C$ can impose the required lower bounds for
the radii, all of which have been chosen before
this last step.

#pagebreak()
= The number of sheets

At fixed $tau$ the common zeros are finite.
Indeed $H$ is nonzero on the second circle,
each projected common zero is a root of $H$,
and above it there are at most $D$ first roots.
The same assertions hold for the perturbed
systems on page three, with the same count
of zeros of the product on the second disk.

To see this, interpolate linearly from the
original pair to the perturbation. The first
circle stays free of first zeros for all
$w_2,tau$ under consideration, so (9) continues
throughout by the integral formula. Its value
on the second circle is nonzero by the joint
boundary estimate, so the argument principle
preserves its count. The same holds when $tau$
moves through the given disk.

In particular there are at most $D D'$ distinct
solutions for every such system. The bound
holds for the sum of multiplicities as well.
For the original pair take an arbitrarily small
generic constant change in the two outputs.
By Sard's theorem the perturbed zeros can all
be taken regular. Their count is the sum of
local multiplicities before perturbation, by
conservation of local holomorphic degree. Use
here the standard complex multiplicity at an
isolated zero, equivalently this local degree.
The total degree on the rectangle is unchanged
throughout the above homotopies, since no
zero crosses the boundary. This proves the
theorem, including the perturbations at the
closed size threshold. The separate count
for $g_1$ follows directly
by the one-variable argument principle.

One may also choose a common arbitrarily small
regular value for the maps from three variables
to two, by Sard's theorem on all the charts.
Only the vertical degrees are bounded here.
Even in the algebraic case the global curve
of the two equations may have many more
components or sheets over the same $t$.

#pagebreak()
= Characteristic polynomials

We give details for (4) and (5). For fixed
$h$ as on page four consider
$
                     (w,tau) mapsto (h(w,tau),tau)
$
over $norm(lambda)_infinity<delta$, $abs(tau)<b$,
using the interior of the rectangle. This is
a proper finite map there, by the boundary
gap, compactness of the closed rectangle and
page fourteen for $h-lambda$. Every fiber has
the same count $m_0$ with multiplicity.

For clarity, if $m_0>0$, the critical values
are a proper analytic set by the proper mapping
theorem and Sard's theorem. Off this set the
coefficients in (4) are holomorphic symmetric
functions on the finite covering. For $L$ of
norm one they are bounded by $exp(P)$ since
the roots are bounded and $m_0<=poly(p)$. They
extend holomorphically by removable singularities.
Their values agree with the multiplicity rule
also on the critical set by conservation of
number in disjoint small neighborhoods of the
fiber points. The case $m_0=0$ gives the constant
one. Scaling gives the assertion for arbitrary
$L$.

The same argument at a fixed $tau$ also works
for $abs(tau)=b$. For $norm(lambda)_infinity<=
delta/2$ it gives, writing $P_(L)(X,lambda)$ for
(4) at that $tau$,
$
 abs(P_(L)(X,lambda)-P_(L)(X,0))
               <=exp(P) norm(lambda)_infinity .              quad (11)
$
Use $abs(X)<=2$ and $L$ of norm one. Indeed
Cauchy in the target variables costs only a
factor $C/delta$, and evaluating in $X$ costs
at most a further $exp(P)$. There is no division
by the derivative at a root.

#pagebreak()
= Distance to a complete fiber

Take $lambda=h(w,tau)$. The case
$norm(lambda)_infinity>delta/2$ already gives
(5) by the scale convention. Otherwise the
fiber is nonempty, and we may choose a form
$L$ of norm one such that for every $v in S_tau$,
$
               abs(L(w-v)) >= frac(norm(w-v),C(m_0+1)).
$
For example choose two coefficients independently
uniform in the complex unit disk. For a fixed
nonzero difference of vectors, condition on the
coefficient outside a largest coordinate.
The probability of a value of modulus below
$norm(w-v)/(10(m_0+1))$ is at most
$2/(100(m_0+1)^2)$. Take a union bound and
normalize, losing at most a factor $sqrt(2)$.

Now $P_(L)(L(w),lambda)=0$ while
$
 abs(P_(L)(L(w),0)) >=
       (frac(dis(w,S_tau),C(m_0+1)))^(m_0).
$
Together with (11) this proves (5), since
$m_0<=p^C$. The proof gives also a product
bound using the distances with multiplicity
and controls perturbations about any target
in the inner half of the target polydisk, by
the same Cauchy estimate.

In particular when $h$ is small at the center
of the rectangle, one finds a zero nearby in
the same transverse fiber. The factor lost
in the logarithmic precision is polynomial
in $p$. This assertion requires no separation
within the fiber. At a multiple point the
choice of a nearby zero need not vary as a
single holomorphic function.

#pagebreak()
= Using the pair on the strong graph

Here is one application of the hypotheses.
Use the normalized strong graph on page four
of #jets, with $m$ strong labels and $L<=H$.
In a fixed real orthonormal frame write the
three complex coordinates as $(y_1,y_2,t)$.
Take a list $u$ of the type on page four of
the #prof. This is either the strong field $f$
or the six components formed using one weak
label $o$, namely
$
                  G_o^2 f, quad d_o times f .
$
Here $G_o$ is its squared distance ratio and
$d_o$ is the numerator vector in the normalized
field. Inversion is included, since the graph
is given directly in these three coordinates.

Work on $norm(A_0)<=2$ in (5) of #jets.
If the norm of the list of minors in (1) of
size $N_Q-K$ is at least $exp(-J)$, one of
them is at least $exp(-J-poly(p))$. Indeed
the number of entries of (1) is polynomial
in $p$, so the logarithm of the number of
minors is polynomial as well. We use the
Euclidean norm on that list.

One can take
$
                   A=C(m+H+J)+p^C
$
for $J>=1$. The chart radii on the strong
graph are at least $exp(-C H)$ and the bounds
on these functions are $exp(C H)$ there, as on
page four of #jets. Cover the bounded base by
a grid of mesh $exp(-C' H)$ small compared with
those radii and use all $2^(m-1)$ sign choices
on each occupied box. Their total logarithmic
count is $O(m+H)$. Taking buffered boxes gives
the hypotheses on page two.

#pagebreak()
= Cost of the choices

The pair is fixed for this test region, allowing
all the different maximizing minors. The
multipliers in (2) are polynomials in shared
coordinates. Thus the two equations are globally
defined on the strong graph for a given list
and frame. If $u$ is uniformly small on a subset
of $norm(A_0)<=2$, so is $g$ there with a
factor at most $exp(P)$ by (2). Choosing a
constant target for $g$ adds at most the size
of the target to that estimate.

When the frame can be chosen at each starting
point, a polynomial number of frames suffices
with a polynomial loss in the minor bound.
Indeed at a fixed point and for any fixed minor
its value is a polynomial in the frame entries
of degree at most $Q N_Q$, by substituting the
frame into the Taylor coefficients. Complete
an ordered orthonormal two-frame to a rotation
and use three Euler angles. Each rotation entry
has trigonometric degree at most one in each
angle separately. On the product grid of
$2Q N_Q+1$ equally spaced angles per coordinate
one can recover all Fourier coefficients of the
minor by discrete Fourier inversion. Its maximum
modulus over rotations is therefore at most the
grid size times its maximum on the grid.

For example use $Q=10^6(K+2)^2$ and $K$ as
on page four of the #prof. The input minor at
the physical starts comes from the #plane.
A choice among the two types of list, the
possible omitted labels and this frame grid
is enough. The resulting assertion is uniform
through the complex regions passing the chosen
test, even for very small derivatives of the
field at the real start.

#pagebreak()
= Why allow nonconstant multipliers

The following abstract example satisfies the
input test with a minor of modulus one. Use
$K>=1$ and two charts with centers
$y=0$, $abs(t)<=1$. In the first and second
chart respectively take
$
       u=(y_1^K,y_2,t y_2), quad
       u=(y_1^K,t y_2,y_2).
$
One may take all of $CC^3$ as each chart and
$A=2$. The size bounds hold on the specified
buffers. At every center the columns of (1)
include all monomials through degree $Q$
except
$
             {w_1^j : 0<=j<K} .
$
Indeed use the first component and the component
equal to $y_2$, with monomial multipliers.
This verifies the minor test.

No single pair of constant linear combinations
works at every center of these charts. Take the
three columns $a,b,c$ of its two by three matrix.
The resulting system has coefficient columns
$a$ and $b+t c$ on the two monomials in the
first chart, and $a$ and $t b+c$ in the second.
The determinants are
$
            alpha+t beta, quad t alpha+beta ,
$
where $alpha=det(a,b)$ and $beta=det(a,c)$.
At least one vanishes somewhere in $abs(t)<=1$.
The transverse system there has a nonisolated
zero at the center.

Now take $g_1=u_1$ and $g_2=u_2+y_2 u_3$.
The latter is $y_2(1+t y_2)$ or $y_2(t+y_2)$,
so both fibers are finite. The second chart
also illustrates a collision. On $t=0$ the
intersection at the origin has multiplicity
$2K$, and on the $y_1$ axis the residual has
size $abs(y_1)^K$. A distance estimate of the
form (5) for this pair needs exponent at least
$K$ even at this single center.
