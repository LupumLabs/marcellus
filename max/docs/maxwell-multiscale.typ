#set document(title: "Multiscale jet tests and almost critical Coulomb curves")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ad = link("maxwell-adaptive.typ")[directional test]
#let pack = link("maxwell-harmonic-packing.typ")[harmonic packing proof]
#let pr = link("maxwell-profile.typ")[profile argument]
#let ch = link("maxwell-conditioning.typ")[conditioning charts]
#let con = link("maxwell-hierarchies.typ")[local degree argument]
#let ii = math.upright("i")
#let im = math.op("Im")
#let re = math.op("Re")
#let grad = math.nabla
#let pp = "../proofs/Max/Hypotheses/PolyMax/"

= Multiscale jet tests and almost critical curves

Take $n>=1$ distinct real sites $p_i$ in three dimensions,
with nonzero real strengths of either sign. Write
$
 d_i (x)=norm(x-p_i), quad d(x)=min_i d_i (x), \
 F(x)=sum_i q_i (x-p_i) d_i (x)^(-3).
$
Count zeros away from the sites. There is no separation,
height, or regularity hypothesis.

We give a polynomial counting criterion using real jets.
It can detect coalescing groups of roots even when no root
is well conditioned at the scale of observation. It allows
additional equations using a bounded number of radicals per
term. Each equation can be normalized separately after
arbitrary cancellations.

There is a converse geometric constraint. Apart from
polynomially many exceptions, at *every* allowed scale the
field must have two projections cutting out a complex curve
of transverse degree $O(n^2)$ near the root. Above every
parameter in a disk this curve must come extremely close
to satisfying the remaining equation, and simultaneously
all the additional equations in their own normalizations.
The branches are those of the physical field near the real
root. There is no summation over complex distance signs.

These are paper proofs. The main open issue is to count
roots along the resulting nearly critical curves.

#pagebreak()
= Equations and their cost

Fix integers $D>=3$, $1<=k<=n$. Use the space $cal(H)$
of real linear combinations of terms
$
 P(x) product_i d_i (x)^(a_i)
           product_(i<j)(d_i (x)+d_j (x))^(-b_(i j)),       quad (1)
$
where $P$ is a polynomial of degree at most $D$ and
$a_i,b_(i j)$ are integers with $abs(a_i)<=D$ and
$0<=b_(i j)<=D$. At most $k$ labels occur in each term.
A pair with positive exponent uses both labels.

Let $S$ be any set of zeros. Use any fixed subspace
$cal(G) subset.eq cal(H)$ containing the components of $F$
and vanishing on $S$. For instance take the full space
of tests in (1) vanishing on $S$, or just the three
field equations and some low-cost algebraic consequences.
For $g in cal(G)$ use
$
          M_g (x,R)=max_(norm(y-x)<=R, y in RR^3) abs(g(y)).
$
The denominator is positive for $g!=0$ by real analyticity
on the connected complement of the sites. All norms of
vectors and matrices are Euclidean and induced operator
norms, including on complex spaces.

Use a real parameter $L>=1$ and integer $s>=1$. Our cost is
polynomial in
$
        N=n+D+s+ceil(L)+sum_(j=0)^k binom(n,j).
$
In particular it is polynomial in $n$ for fixed $k$ and
polynomial $D,s,L$. For $k=o(n)$ the cost is subexponential
whenever $D,s,L=exp(o(n))$, by the binomial estimate.

There is no cost for the number of summands with a given
set of labels or the size of their coefficients. The proof
groups terms according to the parity of the powers of the
radicals after clearing denominators. An appendix allows
finer precision, depending on the extent to which the sites
cluster as seen from the root.

#pagebreak()
= The real test

Use the range of radii
$
       e^(-L) d(x)/1000 <= R <= d(x)/1000 .                quad (2)
$
Write $b_h=binom(h+3,3)$. At a point $x in S$ choose
such an $R$ and an order $1<=h<=s$. Take a list of at most
$dim cal(H)$ nonzero $g in cal(G)$. For each, form the columns
of Taylor coefficients through order $h$ of
$
        u^alpha frac(g(x+R u),M_g (x,R)),
          quad abs(alpha)<=h.
$
Use ordinary monomial coefficients with respect to
the three real coordinates of $u$, including the constant.
Concatenate the columns for all the tests into a single
matrix with $b_h$ rows.

*Theorem A.* The number of points where this matrix
has at least $b_h-h$ singular values at least $exp(-L)$
is at most $C N^C$. All choices in the test, including
the list of functions, can vary independently at each
counted point. Here and throughout $C$ denotes an absolute
constant allowed to increase between uses.

This is a Macaulay matrix as in the #pr, in a local
normalization. If $h=1$ the nonzero part is just a
Jacobian. With constant projections of $F$ this includes
the #ad on (2) up to constant changes of $L$.
Indeed if $R norm(J^top v)>=exp(-L) M_(v dot F)(x,R)$
for every unit $v$, where $J=D F(x)$ is invertible, use a
left singular frame. The three normalized gradients are
orthogonal and have the required lower length. Larger $h$
can measure a whole cluster by its limiting multiplicity.
No bound on the inverse derivative at an individual zero
is required.

#pagebreak()
= The obstruction at all scales

*Theorem B.* Outside one exceptional subset of $S$ of size
at most $C N^C$, the following holds for *every* $R$ in (2).
There are real orthogonal coordinates $(t,u)$, one plus
two, centered at $x$, a real matrix $B$ of rank two with
three columns, and lengths
$
       R N^(-C) exp(-C n^7) <= a <= b <= R/10 .
$
Complexify the coordinates and write $z=x+(t,u)$ in this
frame. On $abs(t)<=a$ the two equations $B F(z)=0$ have
no zero at $norm(u)=b$, and have a fixed number $m$ of
solutions in $norm(u)<b$ counted with complex multiplicity,
$
                            1<=m<=C n^2 .
$
For every $abs(t)<=a$ at least one of these solutions has
$
     abs(g(z)) <= exp(-L) M_g (x,R)
                              quad "for every" g in cal(G).  quad (3)
$
The selected solution can depend on $t$. When $m=1$
this is one holomorphic graph, real on the real interval.
We make no such selection claim when $m>1$.

Moreover the same exceptional set suffices to ensure that
from each remaining $x$ a continuous complex path reaches
distance $d(x)/N^C$ while satisfying (3) simultaneously
for *all* $R$ in (2). One can require the path to remain
inside this distance. Thus a failure to find a nearly
critical curve, or even just a barrier to such a path,
at one of the scales is enough to charge the zero to the
polynomial budget. The theorem only requires the actual
field components among the tests for the final step from
a path to a curve.

#pagebreak()
= Consequences for large counts

For any chosen fixed polynomial budgets and fixed $k$, a
polynomial bound for just the isolated roots exhibiting the
obstruction of Theorem B implies a polynomial bound for all
isolated roots, by taking $S$ to be the isolated locus. One
may instead restrict to globally regular arrays by
#link(pp+"Challenge/Bound.lean")[the one-site reduction].
With $k=o(n)$ and subexponential budgets the analogous
implication holds for a subexponential count.

For instance suppose some arrays have at least $2^(alpha n)$
regular roots for fixed $alpha>0$. Use $k=o(n)$, $D=s=n$
and $L=exp(c n)$ for sufficiently small $c>0$ depending
only on $alpha$. At all but a vanishing fraction of these
roots (3) then gives *doubly exponentially small* relative
values at every permitted scale on a curve of polynomial
transverse degree. The same conclusion covers the entire
space of (1) vanishing on these roots. Increasing $D$ and
$s$ to $exp(c n)$ is also allowed.

*Strategy.* The proof first establishes a growth estimate
for arbitrary linear combinations of (1). A Laurent expansion
and a varying Gram matrix then give a rational approximation
to an entire normalized vector system on each distance gap,
no matter how many octaves it spans. We prove a total degree
bound for roots trapped in compact complex sublevel components,
including those with very irregular boundaries. No separation
of the roots inside a component is needed. Escape from these
components gives the paths. Interpolating at finitely many
points of one path proves Theorem A. For Theorem B we
use a transverse disk from the #pack and holomorphic
products over its fibers.

We use $P$ below for a bound $C N^C$ with absolute constants,
possibly different in different estimates. In choosing the
precision, we distinguish costs that precede this choice from
polynomial costs in the chosen precision.

#pagebreak()
= Growth after arbitrary cancellation

Near real points take the positive local branches of the
radicals. More generally, on a complex ball use branches
with no zero of any $Q_i=(z-p_i) dot (z-p_i)$ or of any
$d_i+d_j$, writing $d_i$ also for the continued square root.
Here the dot product is bilinear. All tests are holomorphic.

With one common nonzero real polynomial $A$ we have
$
       A g=sum_(abs(I)<=k) P_I product_(i in I) d_i,
      quad deg A, deg P_I <= C n^2 D .  quad (4)
$
Indeed use
$
        A=product_i Q_i^D product_(i<j) (Q_i-Q_j)^D ,
$
rationalize each inverse sum by $d_i-d_j$, and reduce all
powers of each distance by parity. Distinct sites ensure
$Q_i-Q_j$ is a nonzero affine function. Only labels of the
original term can occur in the radical left over. This
also gives $dim cal(H)<=P$. We only use (4) for bounds,
and never assume $A$ has no zeros.

We claim on such a ball that
$
          sup_(B(z,2r)) abs(g) <= exp(P)
                             sup_(B(z,r)) abs(g)  quad (5)
$
whenever the complex ball $B(z,4r)$ is available. The bound
has no dependence on the sites or on any coefficient.
It suffices to prove the corresponding one-variable estimate
on complex lines, with radii one and two. We may assume
$A$ is not identically zero on the line. Generic directions
have this property by the Taylor expansion of $A$ at the
center, and the rest follow by continuity.

The next two pages give details, since uniformity for
nearly dependent radical terms is essential here.

#pagebreak()
= A univariate flag

On one such line take an independent sublist $f_1,...,f_m$
of the summands on the right of (4) spanning them, over the
complex constants. Write $f_j=P_j rho_j$ with $rho_j$ a
product of square roots of polynomials of degree at most two
with no zeros on the disk of radius four. The case of zero
span is immediate. All initial Wronskians $W_i$ are nonzero
as functions, with $W_0=1$. Indeed for any independent
list use constant column operations to obtain distinct
Taylor orders at zero. The determinant of the initial
terms has nonzero leading coefficient by Vandermonde.

Each $W_i$ is a rational function of degree at most $P$
times $product_(j<=i) rho_j$. This follows by factoring
the radicals from the columns. After $l$ differentiations,
the rational multiplier of $rho_j$ has denominator dividing
$(product Q_i)^l$ in the line variable, with numerator
degree at most $C n^2 D + C n l$. Use rowwise clearing in
the determinant. Constant restricted quadratics cause no
change to the bound.

For a holomorphic $f$ write $W(f_1,...,f_j,f)$ for the
Wronskian appending it. The successive pivots can be taken
as
$
 w_1=f_1, quad w_j=frac(W_j W_(j-2),W_(j-1)^2)
                                               quad (2<=j<=m).
$
Start with $h_0=A g$ and put
$
              h_j=(h_(j-1)/w_j)' .
$
Then $h_m=0$. To verify the pivots, under division by a
first function $f_1$ followed by differentiation, the
Wronskian of the next $l$ transformed functions is
$W_(l+1)/f_1^(l+1)$. Factor out $f_1$ using the triangular
product rule on derivative rows and expand along the new
constant first column. Iteration gives the formula above.

#pagebreak()
= Uniform propagation of the flag

The zeros and poles of the rational factors in these
Wronskians, the zeros of $A$ and the zeros of the restricted
quadratics form a set of size at most $P$. All exponents
in their factorizations are bounded by $P$. Choose a radius
in $[1/4,1/2]$, another in $[2,5/2]$, and a radial segment
joining those circles so that the circles and segment stay
at distance at least $delta>=1/P$ from this set. Indeed
each point removes length $O(delta)$ from each radius
interval and $O(delta)$ in angles for the segment.
Use $delta<=1/10$.

Let $t_0$ be the inner end of the segment. Divide each
$w_j$ by its value at $t_0$, adjusting the $h_j$ recursively.
They still terminate in zero. On the segment and outer
circle, and on $abs(t-t_0)<=delta/2$, every normalized pivot
and its inverse have modulus at most $exp(P)$. Factor each
rational function and take moduli of the radical products.
The ratios of the distances to each zero or pole at the
points being compared are between $c delta$ and $C/delta$.
This also bounds the ratio of the maximum of $abs(A)$ on
the small disk to its minimum on the outer circle by $exp(P)$.

Cauchy estimates on $m$ nested disks at $t_0$, losing
$delta/(4m)$ per step, bound every $abs(h_j (t_0))$ by
$exp(P) sup abs(A g)$ on the small disk. Integrate the
recursion backwards, starting with $h_m=0$, along the
segment and outer circle. Each step costs at most $exp(P)$
since the path length is bounded. There are only $m<=P$
steps. Divide by $A$ on the outer circle and use the preceding
ratio bound. The maximum principle proves (5).

#pagebreak()
= Real norms and small scales

At a real center we can replace the smaller supremum in
(5) by the real one at the expense of changing $P$. We
record the details for balls of radius $r<=d(x)/1000$.
The complex ball of radius $d(x)/5$ is available. Indeed
every $Q_i$ is within $0.44 d_i (x)^2$ of its positive
central value, and the continued roots have positive
real parts.

Iterate (5) to compare the complex maximum at radius $64r$
with that at $r$, at cost $exp(P)$. Write $M$ for the latter
complex maximum. On the complex cube of coordinate radii
$r/8$, truncate in total degree at $j>=1$. By Cauchy in
one radial complex variable the error there is at most
$
                 C exp(P) (sqrt(3)/512)^j M.
$
Indeed the cube lies in the complex ball of radius
$sqrt(3) r/8$.

On this cube the polynomial costs at most $(2e)^(3j)$
times its maximum on the real cube, by interpolating in
each variable separately. In one variable use $j+1$ equally
spaced real nodes. After scaling the interval to $[-1,1]$
the basis modulus sum on the unit disk is at most
$(2j)^j/j!$ by the product formula. Thus the cost on the
error is at most
$
       C exp(P) ((2 e)^3 sqrt(3)/512)^j M.
$
The ratio is strictly below one. By (5), $M$ is at most
$exp(P)$ times the maximum on the smaller complex cube.
Hence taking $j$ a sufficiently large polynomial in $N$
absorbs the error and gives
$
           sup_(B_CC (x,2r)) abs(g)<=exp(P) M_g (x,r).     quad (6)
$

#pagebreak()
= From local growth to a global chart

Thus decreasing the real radius in $M_g$ by a factor between
$1$ and $exp(L)$ costs at most $exp(P)$ by iteration.
This observation will allow the simultaneous choice in (2).

Use the following version of the #ch. A box has a real center
$c$ and length $t=d(c)$. It is enough to cover points within
$t/1000$ of $c$. A shell has center $c$ at a site and a fixed
partition into inner and outer sites. Put
$
      U=max_"inner" norm(p_i-c), quad
      V=min_"outer" norm(p_i-c)
$
with $V=infinity$ for the empty outer list. It covers points
$x$ with
$
               20 U < t=norm(x-c) < V/20 .
$
Include $c$ among the inner sites. We have $d(x) asymp t$
on both kinds of pieces. In fact on the shell
$19t/20<=d(x)<=t$.

There are $O(n^2)$ such pieces covering the complement of
the sites. Take a nearest site $c$ and $t=d(x)$. If some
other site has distance $l$ from $c$ between $t/20$ and
$20t$, the points assigned to this pair lie within
$20 l$ of $c$ with clearance at least $l/20$. Pack them
by a maximal $l/20000$-separated set of box centers.
Otherwise use the shell with the indicated split, one of
at most $n$ prefixes per center. Ties are included in the
first case when on a boundary.

#pagebreak()
= Continuing around a gap

Take finitely many orthonormal frames so that all unit
directions are covered by the parametrizations
$
 omega(y)=frac((2 y_1,2 y_2,1-y dot y),1+y dot y)
$
in those frames with $norm(y)<1/1000$. On a shell use
$z=c+w omega(y)$, $w$ complex, and put $b_0=1/128$. The
functions of $(w,y)$ are single-valued and holomorphic on
$
       6U<abs(w)<V/6, quad norm(y)<1/16 .
$
Indeed $omega dot omega=1$ and $norm(omega)<1.2$ there.
For an inner label use
$
 d_i (z)=w sqrt(1-2 omega(y) dot (p_i-c)/w+Q_i (c)/w^2),
$
where the expression under the square root is within
$1/2$ of one. For an outer label divide $Q_i (z)$ by
$Q_i (c)$ instead and take the positive choice at one.
Two inner radicals cannot sum to zero, nor can two outer
ones. An outer radical is strictly larger in modulus than
an inner radical. These conventions extend the physical
branches at positive real $w$ with real $y$.

Let $x$ be covered in this frame with $t=norm(x-c)$.
Put $M_g=M_g (x,d(x)/1000)$. On
$
   t/2<=abs(w)<=2t, quad abs(y_i)<=2 b_0
$
we have the bound $exp(P) M_g$ for $abs(g(z))$. Start
with (6) and propagate (5) along curves changing the
radius, angle of $w$, and $y$ one at a time. The image
paths have length $O(t)$ and at each point a complex ball
of radius $c_0 t$ is available for an absolute $c_0>0$,
by the same strict estimates on the quadratics and sums.
Thus only an absolute number of applications is needed.
The continued branches agree successively by the formulas
above.

#pagebreak()
= One coefficient matrix for all radial scales

Expand on the shell in a Laurent series in $w$ and a
Taylor series in $y$, writing the summands as
$
       c_(j alpha)(g) w^j (y/b_0)^alpha, quad j in ZZ .
$
The coefficients are real by conjugation, and independent
of the radius in the whole annulus by Cauchy's formula.
For a box instead take $y=(z-c)/t$ in three coordinates
and just $j=0$. The same bound on the polydisk
$abs(y_i)<=2 b_0$ follows from (5) and (6). In either case
$
      abs(c_(j alpha)(g)) t^j
             <= exp(P) M_g 2^(-abs(j)-abs(alpha)).  quad (7)
$
Take a real basis of $cal(G)$. Write $f$ for the column of
its values and $f_m$ for the corresponding truncations with
$abs(j)+abs(alpha)<=m$. Define $C_m (t)$ to have rows
$
                t^j c_(j alpha)
$
in this basis. If $g=v^top f$, let $g_m=v^top f_m$.
On $abs(y_i)<=b_0$ and $0.99<=abs(w)/t<=1.01$, (7) gives
$
          abs(g-g_m)<=exp(P-c_1 m) M_g .  quad (8)
$
Omit the condition on $w$ for a box. These sets contain
the real ball defining $M_g$. Indeed in the shell the
change of length is at most $t/1000$, the direction
changes by at most $2/1000$, and the inverse of the
stated parametrization divides the first two components
by one plus the third. The box estimate is immediate.

For all $m>=P_0$, with $P_0$ a sufficiently large polynomial
in $N$, the coefficient norm satisfies
$
        exp(-P) M_g <= norm(C_m (t)v) <= exp(P) M_g .  quad (9)
$
For the lower bound use (8) only at the fixed coarse
order $P_0$, so its error is at most $M_g/2$. Its values
on the defining ball are at most $exp(C P_0)$ times the
coarse coefficient norm. This norm can only increase
under further truncation. The upper bound follows from (7).

#pagebreak()
= A holomorphic normalization

Take $m>=P_0$. On a shell use the complex parameter domain
$
  16 U < abs(w) < V/16, quad abs(arg w)<1/(100 m),
                quad abs(y_i)<b_0/2 .  quad (10)
$
For boxes use the last inequalities alone. These are
injective holomorphic charts with holomorphic inverse.
On shells recover $w$ by the square root of the bilinear
square about $c$ with positive real part and then recover
$y$ as above. About every covered real point the image
contains a complex ball of radius $c_2 d(x)/m$ for a fixed
$c_2>0$. Indeed on the ball of radius $c_2 t/m$ about it
the ratio $w/t$ differs from one by $O(c_2/m)$, and the
change in $y$ is also $O(c_2/m)$.

Use $C=C_m (w)$ on a shell, $C=C_m (t)$ on a box, and
set
$
       A=C(C^top C)^(-1), quad h=A f, quad h_m=A f_m .
$
All transposes are ordinary. These are holomorphic on
(10). To see this, at $r=abs(w)$ let $C_*=C_m (r)$ and
write $C_*=U_* S_*$ with $U_*$ real isometric and
$S_*=(C_*^top C_*)^(1/2)$ positive definite. Here (9)
applies with the reference point of radius $r$ and $y=0$.
The proof of (7)–(9) works throughout $16U<r<V/16$
since $r/2>6U$ and $2r<V/6$ and all the margins used there
remain absolute. The same holds for a box, with $r=t$.

The rows of $C$ differ from those of $C_*$ just by unit
phases $exp(ii j arg w)$, assembled into a diagonal matrix
$E$, or $E=I$ in a box. Thus
$
    A=E U_* (U_*^top E^2 U_*)^(-1) S_*^(-1).
$
The matrix being inverted in parentheses is within $1/10$
of the identity in norm.

#pagebreak()
= Error bounds and size of the rational test

For any complex column $v$ of length $dim cal(G)$ we have
$
       norm(A v) asymp norm(S_*^(-1) v).
$
In particular (8) at the reference radius $r$ and (9)
give everywhere on (10)
$
                 norm(h-h_m)<=exp(P-c_1 m) .  quad (11)
$
Indeed the norm on the right of the comparison with
$v=f-f_m$ is the supremum of $abs(u^top (f-f_m))$
for $norm(C_* u)<=1$. It is enough to use real $u$ and
pay a factor two. The comparison in (9) removes the
choice of basis.

Near a covered point $x$, on the image ball of radius
$c_2 d(x)/m$ just described, every $g in cal(G)$ satisfies
$
       abs(g(z)) <= exp(P) norm(h) M_g (x,d(x)/1000).
                                                            quad (12)
$
Indeed $C^top h=f$ and the norm $norm(C u)$ for $g=u^top f$
is within an absolute factor of $norm(C_m (t)u)$ because
$abs(w)/t=1+O(c_2/m)$. Apply (9).

There are $O((m+1)^3)$ rows of $C$. All components of
$h_m$ are rational functions of three complex variables,
of degree at most a polynomial in $N,m$, with one common
denominator nonzero on (10). Clear Laurent powers of $w$
and use determinants. The parameter domains are defined
by a bounded number of strict real polynomial inequalities
of bounded degree, since the sector condition is given by
two linear inequalities. In boxes the normalization is
constant.

In (11) and (12) all occurrences of $P$ are independent
of $m$. We next need a projection to three equations
with a cost polynomial in $m$ even though the size of the
domain is unrestricted.

#pagebreak()
= Projection on one boundary

Let $H$ be a holomorphic rational map of three complex
variables into $CC^l$ on an open domain like (10).
Let the common denominator have no zero there and the
degrees of denominator and numerators be at most $p>=2$.
For any $tau>0$ there is a level $lambda in (tau,2tau)$
and a complex linear map $T:CC^l -> CC^3$ with
$norm(T)<=1$ such that
$
      norm(T H)>=lambda/(p l)^C
                        quad "on" quad norm(H)=lambda.  quad (13)
$
This step does not approximate the map.

Use Sard's theorem to choose a regular level of the
squared norm. If empty there is nothing to prove.
After clearing the squared denominator this is a smooth
real hypersurface $Z$ in the domain, given by a single
equation $P=0$ of degree at most $2p$.

The image $H(Z)/lambda$ has an $eta$-net on the unit
sphere of cardinality at most
$
                (p l)^C eta^(-5), quad 0<eta<1.  quad (14)
$
To prove this it suffices to bound the size of any
finite $eta$-separated list by the displayed expression.
Cut the real and imaginary parts of each coordinate
on the sphere at a grid of spacing $eta/(4 sqrt(l))$.
A small shift misses the finite list. Distinct samples
are distinguished by strict signs. The pulled-back cuts
are given by $O(l^(3/2)/eta)$ polynomials of degree at
most $2p$ after clearing a positive denominator.

We justify the exponent five in (14) directly. A cost
$eta^(-6)$ would not give the projection estimate by the
argument below.

#pagebreak()
= Bounding the number of signs on the hypersurface

Choose one preimage per sample. There is a bounded open
set $Omega$ containing these preimages with closure
inside the domain, described by a bounded number of
strict polynomial inequalities of bounded degree.
For instance tighten each defining inequality by a
small positive constant and add a large ball constraint.
Let $W$ be the product of all cut polynomials and the
polynomials defining $Omega$. Its degree is at most
$
                   C p l^(3/2)/eta .
$
Each selected preimage is in a different connected
component of $Z ∩ Omega ∩ {W!=0}$. On the relative
boundary of each in $Z$, $W=0$, since this open subset
of a manifold is locally connected. The closures are
compact.

There must be a critical point of $W+v dot z$ on $Z$
in each selected component, with $z$ here denoting the
six real coordinates, for every sufficiently small real
$v$. Maximize the absolute value on the closure, using
nonvanishing at the selected sample. Generic $v$ gives
nondegenerate critical points. Indeed in local coordinates
on $Z$ the derivative equations are submersive in $v$,
so apply Sard to the projection of their zero manifold
onto the parameter space.

On a chart where $partial_i P!=0$, the equations are $P=0$
and
$
 (partial_i P)(partial_j W+v_j)
     -(partial_j P)(partial_i W+v_i)=0 quad (j!=i).
$
The latter five are the tangential derivatives times a
unit. Each selected critical point is a simple zero of
the square system, also over the complex numbers after
complexifying these six real variables. Bézout gives the
bound
$
          6 dot 2p (2p + deg W + 1)^5 .
$
This proves (14), including when a cut polynomial has
multiple factors or there are other components outside
the domain.

#pagebreak()
= From three projections to a root count

Take $T$ with three independent rows of independent
uniform complex disk entries, divided by $sqrt(3l)$.
Then $norm(T)<=1$. For a unit vector $u$, a coordinate
has modulus at least $1/sqrt(l)$. Condition in each row
on all other entries. Comparing areas of disks gives
$
            "Prob"(norm(T u)<=2 eta) <= (C l eta)^6 .
$
Thus (14) lets us avoid all such events on the net with
$eta=(p l)^(-C)$ for a sufficiently large absolute
exponent. Contraction gives (13) on the whole level.

Return to $H=h_m$ in one chart. Use the precision
$
     T_0=(C_3 N)^100, quad tau=exp(-T_0),
                      quad m=ceil(T_0^2).  quad (15)
$
Here and below the sufficiently large absolute constant
$C_3$ can absorb all fixed polynomial exponents arising
from degrees or list sizes *outside* exponentials. For
clarity on powers inside exponentials, the next page
records explicit overestimates for (5)–(12). In particular
(11) is less than $tau/(2(p l)^C)$ for the $p,l$ here.

On every relatively compact component of the open set
$norm(h_m)<lambda$ in the parameter domain, $T h$ and
$T h_m$ have the same degree at zero, by the boundary
homotopy from (11), (13). Every such component has
boundary in the indicated level. By the #con the degree
counts zeros positively and they are finite in the
component. Indeed a positive-dimensional complex zero
set compactly contained in the domain is impossible.
Every point of $S$ in the chart is a zero of $T h$ and
satisfies $norm(h_m)<lambda$.

The sum of these degrees is at most $p^3$. For any
finite collection of components take a common small
regular target for $T h_m$, preserving all their degrees.
Every counted preimage is a simple polynomial intersection
after clearing the common denominator. Apply affine
Bézout, then take the supremum.

#pagebreak()
= Precision bookkeeping

Here are bounds sufficient for (15). In (4) the degrees
are $O(N^3)$ and the number of terms at most $N$.
The dimension of $cal(H)$ is $O(N^10)$, using the
coefficient count in three variables. On a line the
list length in the flag is at most $N$, since the
summands use whole polynomial coefficients. The rational
factor of each Wronskian has numerator and denominator
degrees $O(N^4)$ by the rowwise clearing. The zeros to
avoid number $O(N^5)$, counting repetitions. Including
radical exponents gives the same bound on the total
number of factors with absolute multiplicities.

Take $delta=c N^(-5)$ on the line. The normalized pivots
and reciprocals cost at most $exp(C N^6)$ by the product
estimates. Using at most $N$ derivative or integration
steps in each direction gives $exp(C N^7)$ in (5).
All propagations by a fixed number of complex balls
preserve this form of bound. So do the interpolation
for (6), taking $j=ceil(C N^7)$, and (7)–(9) taking
$P_0=ceil(C N^7)$ with enlarged constants. Thus each
$P$ in the exponents of (11) and (12) can be taken
as $C N^7$. Iterating to compare the norms for all
radii (2) costs $exp(C N^8)$.

As a result, except for at most $C N^C$ points counted
on relatively compact components over all charts,
each $x in S$ has a continuous path in complex space
starting at it and reaching distance $c_2 d(x)/(2m)$,
on which
$
       abs(g(z)) <= exp(-T_0/2) M_g (x,R)                  quad (16)
$
for all the tests and all $R$ in (2). Indeed use any
covering chart. The open component of $norm(h_m)<lambda$
containing the point is path connected. If it stayed in
the stated closed ball in the image it would be relatively
compact by (10) and continuity of the inverse. Stop the
path on first exit and apply (11), (12).

#pagebreak()
= The finite-jet criterion

Suppose (16) holds, and take any $R,h$ and list in
Theorem A. Let $J$ be its matrix. In complex coordinates
$u=(z-x)/R$ stop the path at radius
$
                         r=exp(-(C_3 N)^20).
$
It reaches this radius by (15). Every normalized test
on the complex unit ball in these coordinates has norm
at most $exp(C N^7)$ by (6). Each column polynomial of
$J$ therefore has absolute value at most
$
               exp(-T_0/2)+exp(C N^7) r^(h+1)
$
at all points of the stopped path. This follows from
(16) and the Taylor tail, using the complex radial
variable along the corresponding unit vector.

Choose $h+1$ points $u_i$ there with
$norm(u_i)=i r/h$, $0<=i<=h$. Let $E$ be the
$(h+1) times b_h$ matrix of monomial evaluations at
these points. It has a right inverse of norm at most
$
                     (C h/r)^h (h+1).
$
Indeed, for each $i$ take the product over $j!=i$ of
complex affine functions vanishing at $u_j$ and equal
to one at $u_i$, using the normalized Hermitian pairing
against their difference in the coefficient vector.
Each factor has coefficient sum at most $C h/r$ by
the spacing. These products give the columns of a
right inverse.

If the singular value condition holds, the output space
of $J$ has a subspace of dimension $b_h-h$ on which
$J^*$ is bounded below by $exp(-L)$. It meets the
$(h+1)$-dimensional range of $E^*$ nontrivially. Thus
$
  norm(E J)>=frac(exp(-L),(h+1)(C h/r)^h).
$
But all dimensions are polynomial in $N$, so the earlier
entry bound contradicts this by (15) and the choice
of $r$. This proves Theorem A.

#pagebreak()
= The transverse cylinder

We now prove the rest of Theorem B at a point with (16).
Write
$
   R_* =c_4 R/m^2, quad
   M=max_(norm(z-x)<=R_*, z in RR^3) norm(F(z))
$
with $c_4$ sufficiently small. Use the dominant form and
good frame in the #pack, pages six to ten, centered at
$x$ with observation scale $R_*$. Here are the precise
consequences needed. There are
$
 e^(-C n^6) R_* <= b <= R_*, quad
 e^(-C n^7) M <= W <= C M,
$
an orthogonal real frame, a real matrix $B$ with two
independent rows and $norm(B)<=C$, and an integer
$1<=k_*<=C n$. In the complex coordinates
$z=x+b(t,u)$ of that frame let
$
                   Phi(t,u)=B F(z)/W .
$
On $abs(t)<=a_0$, $norm(u)=1$, for
$a_0=exp(-C_5 n^7)$ with $C_5$ sufficiently large,
$
      norm(Phi(t,u))>=4 a_0, quad
      deg(Phi(t,dot.c), B_CC (0,1),0)=k_*^2.              quad (17)
$
The degree uses the real orientation on $CC^2$.

To check the input, the field is the gradient of a harmonic
function near this real ball. At a root its constant
Taylor term is zero. The frequency parameter in the cited
proof is $O(n)$ by
#link(pp+"Angular.lean")[#raw("Angular.field_doubling")]
on a ball of radius $8R_*$ with clearance at least
$32R_*$. The field is nonzero somewhere there by
analyticity and blowup at any site. All constants are
independent of $m,R$ and the strengths.

#pagebreak()
= The fiber degree and its products

Take $K=C n$ throughout the cited estimates, even if
a smaller bound is available for this particular ball.
The dominant-form step gives a dilation
$b/R_*$ and a normalizing size $W/M$ as above. In the
unit variables the normalized field is within
$exp(-C_6 n^5)$ of a homogeneous gradient of degree
$k_*$ on the complex ball of radius two, with the
constant in this error chosen large compared with the
constant in the good frame estimate. Its projected pair
on the transverse plane has norm at least
$exp(-C_7 n^5)$ on the complex unit sphere. The frame
can be orthonormalized on the plane since the bound
is for unit vectors in its image. The pair stays
nonvanishing under the straight homotopy also for
$abs(t)<=a_0$, by the coefficient bounds there.
The degree of the homogeneous binary pair is $k_*^2$,
giving (17). All we need is one good frame at each
point and scale.

Thus $Phi(t,u)=v$ has $l=k_*^2$ solutions in the
transverse ball, with multiplicity, whenever
$abs(t)<a_0$ and $norm(v)<2a_0$. We will take products
of holomorphic functions over those solutions. They are
holomorphic in the parameters. One justification is
to use local degree to see that these products are
continuous, grouping nearby solutions in disjoint
balls around the original ones. The map
$(t,u) mapsto (t,Phi(t,u))$ above the indicated open
target is proper with finite fibers by (17) and
compactness of the closed transverse ball. Its critical
values form a proper analytic subset by the proper
mapping theorem and Sard's theorem. Off this set use
the inverse sections. The removable singularity theorem
gives holomorphicity throughout. This reasoning does not
require a lower bound on branch separation.

For all $abs(t),norm(u)<=1$, the complex field values
and the tests satisfy
$
   norm(F(z))/W <=exp(C N^9), quad
   abs(g(z))<=exp(C N^7) M_g (x,R) .                      quad (18)
$
For the first bound apply (6) componentwise at $R_*$
and use $b<=R_*$. The second follows at $R$.

#pagebreak()
= Replacing approximate transverse zeros by exact ones

Use the initial segment of the path in (16) until
$abs(t)=a_0/16$ or $norm(u)=1$. It must reach one
of these faces because the cylinder lies strictly
inside the reached distance. Along it
$
                       norm(Phi(t,u))<=exp(-T_0/3).
$
Indeed compare $M_g (x,R)$ with $M_g (x,R_*)$ by
(6) for the three components, paying at most
$exp(C N^7 log(2m/c_4))$, and then use the lower bound
on $W$. Thus the path first reaches the longitudinal
face by (17).

For any $(t,p)$ of this segment take the $l$ points
$u_j$ of the transverse zero fiber at $t$. Choose a
complex linear form $a$ of norm at most one on $CC^2$
such that
$
       abs(a(u_j-p))>=c norm(u_j-p)/sqrt(l)
$
for every $j$. For example take independent uniform
complex disk coefficients scaled by $1/sqrt(2)$.
For each nonzero difference, condition on all but
a coefficient with corresponding coordinate of the
difference of largest modulus, then use the disk area
bound and a union bound.

The holomorphic product
$
                 product_(Phi(t,u)=v) a(u-p)
$
as a function of $v$ is at most $2^l$ in modulus
and vanishes at $v=Phi(t,p)$. Its value at zero is
therefore at most $C 2^l exp(-T_0/3)/a_0$ by Cauchy
on the line through these parameters. Taking an
$l$th root gives, for some $j$,
$
                 norm(u_j-p)<=exp(-T_0/(4 l)).
$
Estimate (18) for the tests extends to a ball of radius
two in the scaled variables by (6) and the choice of
$R_*$. By Cauchy their simultaneous upper bound at
this $u_j$ is consequently
$
                  exp(-T_0/(5l)) M_g (x,R).  quad (19)
$

#pagebreak()
= Filling a disk in the longitudinal coordinate

In this step allow complex linear combinations of tests
with real and imaginary parts of norm at most one in
$M_g (x,R)$. Fix such a combination $g$. Use the product
$
         H(t)=product_(Phi(t,u)=0) g(x+b(t,u))
$
over the $l$ points with multiplicities. By (18) it has
modulus at most $exp(C l N^7)$ on $abs(t)<a_0$. By
(19) it has modulus at most $exp(-T_0/(6l))$ on a set
meeting every circle about zero out to radius $a_0/16$.

It follows that
$
   abs(H(t))<=exp(-(C_3 N)^35) quad (abs(t)<=a_0/16).
$
Indeed take $J=ceil((C_3 N)^40)$ interpolation points with
equally spaced moduli between $a_0/32$ and $a_0/16$ in the
small-value set. The Lagrange basis has total modulus at
most $J(C J)^J$ on the target disk by the radial spacing.
The interpolation error from the Cauchy integral formula
on $abs(t)=a_0/2$ is at most
$C exp(C l N^7)(2/7)^J$, using the ratio of the products
of distances to the nodes at the target and on the contour.
Both contributions satisfy the required bound by (15).

This single-product estimate implies the simultaneous
conclusion. If at a particular $t$ every fiber point failed
(3), select one real witness per point of norm one with
value larger in modulus than $exp(-L)$. Take their
linear combination with independent uniform complex disk
coefficients divided by $l$. The combined test is allowed.
With positive probability its modulus exceeds
$c exp(-L) l^(-3/2)$ at every point, by the same conditioning
argument as on the preceding page. Its product violates
the last estimate. Hence one point passes all tests.

Returning to physical lengths take $a=b a_0/16$. Together
with (15), (16) and (17), this proves Theorem B.

#pagebreak()
= When a single graph suffices

Here is a variant for use away from high-order points.
Keep the same exceptional set. Take $R$ as in (2) and
$M=max_(norm(y-x)<=R) norm(F(y))$ on the real ball.
Suppose
$
                 R norm(D F(x))>=exp(-L) M.  quad (20)
$
It is enough to check the *largest* singular value.
In the single-graph variant of Theorem B at this scale,
replace both length bounds by the lower bound
$
                         c R exp(-L)/m^2
$
where here $m=ceil(T_0^2)$ as in (15). The frame may
be chosen by diagonalizing $D F(x)$, with the two
largest absolute eigenvalues used for the transverse
equations.

Indeed, symmetry and trace zero imply that the second
singular value is at least half the largest. The second
derivatives of $F$ have norm at most $C M/R^2$ on
a small fixed complex fraction of the ball. This follows
by extending the Poisson kernel componentwise as on
page six of the #pack, and applying Cauchy. On scale
$b=c R exp(-L)/m^2$ divide the projected field by
$b norm(D F(x))$. On $abs(t)<=1/4$, $norm(u)<=1$ the
result is within $1/10$ of the invertible transverse
linear block with least singular value at least $1/2$,
taking $c$ small enough. The boundary comparison gives
degree one, and the previous argument applies with
$a_0=1/16$ since the normalization loses at most
$C m^2 exp(2 L)$ relative to $M$. This gives (3)
over the entire indicated disk.

In particular a polynomial bound on the vanishing
order alone would not directly finish this approach.
It is the relative size of the residual on a complex
disk that the obstruction controls.

#pagebreak()
= A cluster missed by constant directions

The extra tests and the use of higher jets are independent
features. The following small example uses both. Write
$X=(x,y,z)$ and take unit positive charges at
$plus.minus e_1$ and unit negative charges at
$plus.minus e_2$, with field $F_0$. The whole third axis
is critical. Add four charges with field $epsilon H_s$,
where $H_s$ has unit charges at $plus.minus 2e_3$ and
charges $-27(1+s)/8$ at $plus.minus 3e_3$. Here $s$ is
a local parameter, and we take the jet order three.

On the third axis near zero the only nonzero component
that can remain in $H_s$ is
$
  -z/2 ((1-z^2/4)^(-2)-(1+s)(1-z^2/9)^(-2)).
$
At $s=0$ its order is three, and for all small $s>0$
it has three simple zeros near zero converging to zero.
Indeed the bracket is $-s$ at zero with derivative in
$z^2$ tending to $5/18$. These give regular field zeros
for $epsilon>0$ sufficiently small. The other two
derivatives tend to $-6,6$ as $(s,epsilon) -> 0$,
with mixed derivatives zero there on the axis by
reflection symmetry.

On any fixed small ball about zero every unit constant
projection of $F_0$ has maximum absolute value bounded
below by a common positive constant. Otherwise take a
limit projection and continue to a pole, approaching it
in the direction of the projection. Thus at any of the
three roots the #ad fails for every fixed positive
threshold and every radius in (2) for fixed $L$ as
$s,epsilon -> 0^+$. Even the order-three matrices using
only normalized constant projections lose the required
singular value. In the limit every column vanishes on
the third axis, leaving at least four independent
missing monomials through degree three.

#pagebreak()
= A divided difference in the test space

Write $r_i$ for the four distances at the first two axes,
labelled by $+1,-1,+2,-2$, and $f_i=r_i^(-3)$. We have
$
 F_0 = X(f_(+1)-f_(+2)+f_(-1)-f_(-2)) \
       +e_1 (f_(-1)-f_(+1))+e_2 (f_(+2)-f_(-2)).
$
In each difference use
$
     f_i-f_j=(r_j^2-r_i^2)
           frac(r_i^2+r_i r_j+r_j^2,r_i^3 r_j^3 (r_i+r_j)).
$
The first factor is linear in $x,y$. This writes
$F_0=x A_1+y A_2$ with analytic columns made of terms
using at most two labels each. Put $U=A_1 times A_2$,
using the vector cross product. For the total field
$F=F_0+epsilon H_s$, use the three tests
$
        F_1, quad F_2, quad
        epsilon^(-1) U dot F = U dot H_s .
$
They vanish at every equilibrium of $F$, and all are
in (1) with $k=5$, $D=12$. The expression on the right
stays analytic and bounded on a fixed neighborhood as
$epsilon$ tends to zero.

At zero $U=-36 e_3$. In the limit $s=epsilon=0$ the first
two tests generate $x,y$ in the truncated Taylor ring
through order three. The two by two coefficient matrix
from the factorization has invertible constant term.
Modulo these generators the last test is a nonzero
multiple of $z^3$. Thus the matrix has rank $b_3-3$.
All three normalizing maxima are positive at the limit
for a fixed small radius, for example $R=1/2000$. By
continuity Theorem A accepts all three roots together
for one fixed sufficiently large $L$, independently of
the two small parameters and their relative rate.

#pagebreak()
= What is still missing

The example distinguishes the two improvements concretely.
With order one alone *even the larger test space* at fixed
$D,k,L$ cannot accept the three coalescing points for
arbitrarily small parameters. Indeed in this example the
sites are fixed. All tests normalized on these balls belong
to a bounded subset of one finite-dimensional space of
analytic functions on a neighborhood of zero, by norm
equivalence on a smaller fixed ball. They vanish at the
three axial zeros. Their first derivatives in the third
direction tend uniformly to zero there by Rolle and the
uniform second derivative bound. This proves the claim.

In general, the analytic power of the test comes from
controlling formulas after cancellations even if the
denominators in (4) vanish on the entire limiting set.
It is the number of labels occurring together in a term,
through the number of square-root parities, that costs
the most. Allowing all subsets makes our bound exponential.

For the unrestricted problem the residual alternatives
are simultaneous. On each of the cylinders one must
estimate actual zeros of the remaining component along a
finite analytic family, or otherwise exclude the near
vanishing of every normalized consequence of the allowed
size. The theorem does not bound that intrinsic oscillation.
Even on a smooth graph it can be quadratic in the number
of sites, as in the #link("maxwell-intrinsic.typ")[two-polynomial
construction]. Nor does the path condition force another
real zero. The path and the transverse solutions may be
complex. Counting full branches this close to the common
zero set, across different roots and scales without paying
for the same sites repeatedly, remains open.


#pagebreak()
= Appendix · Precision from several clusters

There is a strengthening of both the count and the
obstruction. Let $1<=a<n$. At $x$ let $rho_a (x)$ be the
least $0<rho<=1$ such that the sites satisfying
$
                      d_i (x) < d(x)/rho
$
can be covered by $a$ closed balls of radius $rho d(x)$.
The centers are arbitrary. This minimum exists by finiteness
and compactness, is positive by distinctness, and is at most
one by the strict inequality. Set
$
     ell(x)=1+log(frac(1,rho_a (x))), quad Z=N+2^a .
$

*Theorem C.* In Theorems A and B replace $L$ in the radius,
singular value and residual tests by $L ell(x)$. Replace $N$
in the conclusions by $Z$. These statements hold with
absolute constants. In particular the counts cost at most
$
                         C 2^(C a) N^C.
$
Any choice up to a given maximum $a$ is allowed at each
point, by monotonicity. There is no dependence on how small
$rho_a$ is. This is a polynomial cost for $a=O(log n)$
with the earlier polynomial budgets, and subexponential
for $a=o(n)$ with the earlier subexponential budgets.

The estimate pays for the number of visible groups and
allows a power of their relative spread as precision.
For example take a single group inside a ball of radius
$u$ around the nearest site, with all other sites at
distance at least $v$ from $x$. One can use
$rho=max(u/d(x),d(x)/v)$ when below one. Several groups
can be at very different distances. No constancy of sign
or bound on the total charge of a group is required.

#pagebreak()
= What has to be approximated

Work again on the boxes and shells, with scale $t$.
Use $K=C_8 Z$ rounded up, with $C_8$ a sufficiently large
absolute constant. Write
$
                T=K^100, quad m=K^200 .
$
Points with $ell(x)<=K^10$ are covered directly by
Theorems A and B with $L K^10$ as precision parameter.
Their count and the new exceptional set size are polynomial
in $Z$, and the lengths still have the asserted lower bounds.
Consider deeper points.

We retain the Laurent coefficient matrix $C_m$ from (9)
and the normalization from (10). It is enough to keep this
normalization to the old precision. The *equations* need
much more accurate approximants.

To explain the idea, continue the equations on complex
lines. The branch points for each tight group lie in
two tiny disks centered at the branch points for one
representative. Outside the disks only one sign per group
can change. Take the corresponding even and odd parts and
remove one representative radical in each odd group. We
can then use ordinary single-valued Cauchy integrals.
High powers of the representative quadratics suppress the
contribution of the tiny disks. Their exponents will
increase geometrically with the distance of the group.

One other step handles the pair sums in (1). Before
continuing, multiply each equation by the same product
$
         Pi(z)= product_i d_i (z)^D
                      product_(i<j)(d_i (z)+d_j (z))^D .
$
Now $Pi g$ is polynomial in the coordinates and the radicals,
even on the other sheets. Expanding it directly could cost
exponentially many parities. We estimate its continuation
using (4) instead.

#pagebreak()
= Charts and the line direction

In a shell retain the notation $c,w,y$ of (10), now
writing $t=abs(w)$ also at complex points. Use an angular
net fine enough to place each covered real point at
$norm(y)<K^(-30)$ in a frame, and restrict (10) to
$abs(y_i)<2K^(-30)$. Use boxes covering only the points
within $K^(-30)t$ of their centers, with the same last
restriction in the box coordinates. These refinements
cost a polynomial in $K$ by packing as on page ten.
The coefficient matrices themselves use the original
full expansion ranges. The complex ball around a covered
point of radius $c_2 d(x)/m$ still fits, reducing the
absolute constant if needed.

Write $z_*=c+t omega(0)$ on a shell, $z_*=c$ on a box.
Our complex chart points are within $K^(-25)t$ of
$z_*$. The estimates below will hold for
$norm(z-z_*)<=K^(-20)t$. Put
$
 D_i=t+norm(p_i-c), quad M_g=M_g (z_*,d(z_*)/1000).
$
In particular $d_i (z_*) asymp D_i$ by the original box
and shell conditions. The constants in $asymp$ are absolute.

We use a fixed unit real direction $v$ on each chart,
with
$
  abs(v dot (p_i-p_j))>=K^(-2) norm(p_i-p_j) quad(i!=j).
$
Require also that the distance of $v$ to a plane containing
$p_i-c$ and, on a shell, $omega(0)$, be at least $K^(-2)$
for every $i$. Such a direction exists by the uniform
distribution of one coordinate on the unit two-sphere
and a union bound.

#pagebreak()
= Locating the groups once per chart

Take any of the at most $n+1$ values
$V in {norm(p_i-c)} union {infinity}$ with $V>0$.
This $V$ is separate from the original shell bound.
When finite, fix $R_0 in (V/4,V/2)$ at distance at least
$V/(100n)$ from every $norm(p_i-c)$, by interval lengths.
For $V=infinity$ put $R_0=infinity$. Call the sites with
$norm(p_i-c)<R_0$ near and the others far.

Partition the near labels by connected components of the
graph joining pairs up to some common distance threshold.
There are only polynomially many choices, since the graph
changes at pair distances. Use cases with $1<=b<=a$
nonempty groups. Let $H$ be their maximum diameter,
possibly zero. Pick one site per group and order the groups
by increasing distance of their representatives to $c$.
Write $a_j$ for the label of representative $j$, $1<=j<=b$.

Set
$
               theta(t)=H/t+t/V,
$
using $t/infinity=0$. It is positive since $a<n$.
Restrict the parameter domain further by
$
 theta(t)&<exp(-K^9), \
 max_("near" i) norm(p_i-c)&<t/theta(t)^2, \
 min_("different groups" i,j) norm(p_i-p_j)
                 &>K^16 theta(t) t.                       quad (21)
$
Omit the last inequality when there is one group. These
conditions use only a bounded number of real polynomial
inequalities of bounded degree. On a shell use
$t=abs(w)>0$ and square comparisons of positive terms.
We only use these domains to count at points covered
with room in all three inequalities.

#pagebreak()
= Coverage at the claimed depth

For a deep real $x$ write $rho=rho_a (x)$. In an original
covering chart take $V$ to be the smallest site distance
from $c$ strictly larger than $d(x)/(2rho)$, or infinity
if none. Thus every near site satisfies
$norm(p_i-c)<=d(x)/(2rho)$, hence $d_i (x)<d(x)/rho$.
The nearest site is near since $R_0$ is large compared
to $t$. Also $t/V<=C rho$.

Start at distance threshold $h_0=4 rho t$. There are at
most $a$ groups, since labels in one covering ball are
joined. Increase the threshold successively by a factor
$K^40$. Within $a$ increases the partition must stay
unchanged on some step, say from $h_j$ to $K^40 h_j$.
Then $H<=n h_j$ and the separation between groups
exceeds $K^40 h_j$. It follows that
$
      theta(t)<=C n K^(40a) rho, quad
      log(1/theta(t))>=ell(x)/2 .                          quad (22)
$
Here we used $ell(x)>K^10$. These choices satisfy (21)
with room for at least a factor two in each inequality.
In particular $theta(t)^2$ is much smaller than $rho$.
They still hold on the complex ball of radius
$c_2 d(x)/m$ about the point.

From now on work throughout a domain (21), abbreviating
$theta=theta(t)$. Write
$
      Pi_0=product_i D_i^D product_(i<j)(D_i+D_j)^D .
$
On the indicated ball around $z_*$, the physical branch
of $Pi$ has modulus between $exp(plus.minus C N^3) Pi_0$,
meaning the lower and upper bounds with the two signs.
This follows from the distance comparisons at $z_*$ and
the small complex displacement.

#pagebreak()
= Holes in a complex line

On $z+zeta v$ the two branch points for site $i$ are
$
  xi_i^plus.minus = v dot (p_i-z)
          plus.minus ii sqrt(P_v (p_i-z) dot P_v (p_i-z)),
$
where $P_v$ projects orthogonally to the plane perpendicular
to $v$. The square root is positive at $z_*$.
There it is at least $c K^(-2) D_i$. Throughout
$norm(z-z_*)<=K^(-20)t$ its real part is still at least
$c' K^(-2) D_i$ by continuation near that positive value.
Each branch point has modulus comparable to $D_i$.

On the same choice of sign, the distance between the
points for labels $i,j$ is between
$
        c K^(-2) norm(p_i-p_j) quad "and"
        quad C K^2 norm(p_i-p_j).
$
For the upper bound subtract the squares in the formula.
For the lower bound use the real parts at $z_*$ and
the choice of $v$. The difference of the square roots
changes by at most $C K^6 K^(-20) norm(p_i-p_j)$.
Indeed the derivative of each is the projected difference
vector up to sign divided by its square root. Subtract
these fractions, using the upper bound on the difference
of the roots and $D_i,D_j>=t$.

For each near group take two disks centered at its
representative branch points, with radii chosen in
$
               [K^4 theta t, 2 K^4 theta t].
$
By (21) these holes are disjoint, each contains all
the corresponding branch points of its group well inside
the half-radius, and zero lies outside. For finite $R_0$
all holes are strictly inside $abs(zeta)<R_0$ with
margin $c R_0/n$ and every far branch point lies outside
with the same margin. Indeed at $z_*$ the branch point
moduli are $d_i (z_*)$, differing from $norm(p_i-c)$ by
at most $t$, and $t/R_0<=4 theta$.

#pagebreak()
= Single-valued parts

Write $G=Pi g$ and let $G_sigma$ use one common sign
$sigma_j in {plus.minus 1}$ on the distances of each near group,
starting from the physical branches at $z$, leaving the far
labels unchanged. On the line put
$
 G_I=2^(-b) sum_sigma (product_(j in I) sigma_j) G_sigma,
       quad L_I=product_(j in I) d_(a_j)
$
for subsets $I$ of the groups. The sum of the $G_I$ is $G$.
On the disk out to $R_0$ with the holes removed,
$G_I/L_I$ is single-valued and holomorphic. Indeed every
loop winds equally around all the branch points inside any
one hole, so all sign changes are whole group flips. The
character and $L_I$ change by the same sign.

For finite $R_0$ the branches on the outer circle can be
defined uniformly also for $norm(Z'-c)<=K^(-20) R_0$ in
place of $z$. All the quadratics there have modulus at least
$
           c K^(-2) (R_0+norm(p_i-c))^2
$
since their roots at $c$ have modulus $norm(p_i-c)$, and by
the choice of $R_0$. Thus at positive $zeta=R_0$ take
the positive choice for $Z'=c$ and continue. The branches
return after a turn since each site has two or zero
enclosed branch points. This agrees with the continuation
from $z$ along the positive axis, by the formula on the
preceding page and continuity from $z_*$. It is important
that the outer data, including the signs used in $G_I$,
do not depend on the chart scale $t$.

If $R_0=infinity$ these assertions apply on every sufficiently
large circle. In that case every label is near.


#pagebreak()
= Cost of continuing to the holes

Here are the bounds we use, simultaneously for any one
test $g$. We may choose the hole radii separately for each
test and point. The first estimate is on those circles.
The second uses $Z'$ in the larger ball on the preceding
page and $R'=R_0$ when finite, or any sufficiently large
$R'$ if $R_0=infinity$.
$
 abs(G_sigma (z+zeta v))&<=theta^(-K^9) Pi_0 M_g, \
 abs(G_sigma (Z'+zeta v))&<=(R'/t)^(K^9) Pi_0 M_g
            quad (abs(zeta)=R').                          quad (23)
$
In the first line use any continuations from the region
outside the holes.

We detail why arbitrarily bad cancellation among labels
does not affect (23). Write $J=A g$ with $A$ from (4),
and put
$
 E_(i j)&=abs(norm(p_i-c)^2-norm(p_j-c)^2)
                               +t norm(p_i-p_j), \
 A_0&= product_i D_i^(2D) product_(i<j) E_(i j)^D .
$
On the physical branch for $abs(zeta)<=K^(-20)t$,
$
            abs(J(z+zeta v))<=exp(C N^7) A_0 M_g
$
by (6) and the elementary upper bounds on $A$.
We first propagate this estimate on the line. Use
pages seven and eight on (4), with the variable
$zeta/t$, without assuming a large disk of analyticity.
The Wronskian factorizations still hold locally and
continue along every path avoiding the branch points
and the rational zeros and poles. Dependencies among
the initial terms continue too, so one initial flag
suffices on all the sheets reached in this way.

#pagebreak()
= Quantitative paths for the flag

In units of $t$ there are $O(N^5)$ exceptional points,
including zeros of $A$ since no difference of quadratics
is constant on the line. Choose the start in
$[K^(-22),2K^(-22)]$, and the hole radii within their
allowed ranges, avoiding these points by at least
$K^10 theta^2$. This is possible by lengths. For the
outer estimate take also two circles just to either side
of radius $R'/t$, within $K^(-5) R'/t$, with this avoidance.
They remain in the region of the outer branches.

Paths to any selected hole boundary can be taken of
length and maximum modulus at most $K^8 theta^(-2)$
in these units, staying at least $theta^2$ from the
exceptional set. Indeed all the holes lie at radius
at most $C theta^(-2)$ by (21). Take segments and
detour along disk boundaries. The additional disks
of radius $theta^2$ about exceptional points can first
be merged on overlap, replacing each intersecting pair
by one disk containing both of radius the sum. Their
total radius is $O(N^5 theta^2)$, too small to bridge
the chosen margins. Disks inside holes need no further
attention. Routes stay inside the outer radius when
finite by its margin. To obtain any prescribed group
flips insert trips to and around one hole for each
such group. This adds only a polynomial factor already
allowed in the bound.

The same proof gives length and modulus at most
$K^8 R'/t$ to the two outer circles, with access also
to all group flips. In both arguments one can take
paths within the disk containing all the endpoints and
holes, enlarged by the total diameter of the additional
disks. This avoids crossing any far branch points.

#pagebreak()
= Passing to the polynomial product

Normalize the pivots at the chosen start. On the initial
disk of radius $theta^2/2$ there and along the paths,
each ratio of distances to a rational zero or pole or
a branch point is bounded above and below by powers
of $theta$ for the hole paths, and of $R'/t$ for the
outer paths. These powers are absolute since
$R'/t>=1/(4 theta)$ in the latter case.
Use the $O(N^5)$ factors with multiplicities, Cauchy on
nested disks at the start, then integrate the recursion
as on page eight. This bounds $abs(J)/(A_0 M_g)$ by
$
          theta^(-K^7) quad "or" quad (R'/t)^(K^7),
$
respectively. We have absorbed the initial $exp(C N^7)$
and at most $N$ path length factors. The bounds are
trivial for an identically zero test.

On the holes, $abs(A)>=theta^(K^6) A_0$. In fact each
quadratic is a product of two distances to its roots.
If $D_i$ is much larger than $t+abs(zeta)$ then both are
comparable to $D_i$. Otherwise use the avoided distance
and $t+abs(zeta)<=C theta^(-2)t$.
For the affine differences use slope of modulus at least
$2 K^(-2) norm(p_i-p_j)$. When the value at $c$
dominates $C (t+abs(zeta)) norm(p_i-p_j)$ use that
value directly, and otherwise use the avoided distance
again. Each comparison thus costs only a bounded power
of $theta^(-1)$ even at almost coincident labels.
Also $abs(Pi)<=theta^(-K^6) Pi_0$ on any such sheet
by the upper bounds on distances. Since $A G=Pi J$
on every sheet we have the first bound in (23).

#pagebreak()
= The bound on the outer Taylor domain

First use the maximum principle between the two outer
circles to obtain the bound on $J$ at radius $R'$.
The argument up to this point applies to every
$norm(z-z_*)<=K^(-20)t$. The choices of the two
slightly varied circles and of the holes can depend
on $z$, but the outer branches are the same by the
description after (22).

Fix $abs(zeta)=R'$. Continue in the three variables
of $Z'$ instead. The larger ball of radius
$10 K^(-20) R'$ about $c$ is available for $J$.
Indeed no $Q_i$ vanishes by the same outer estimate,
and (4) needs no condition on the pair sums.
Consequently (5) for $J$, with its $(4)$ representation
but no divisor, costs at most $exp(C N^7)$ per doubling.
Doubling $O(log(R'/t))$ times, starting at $z_*$,
bounds $abs(J)$ on the ball of radius $2 K^(-20) R'$
about $c$ by
$
                    (R'/t)^(K^8) A_0 M_g.
$

To remove $A$ at any required $Z'$, use a circle centered
there in direction $v$, with radius in
$[K^(-23) R',2K^(-23) R']$, avoiding each affine root
by $K^(-28) R'$, by lengths. On it
$abs(A)>=K^(-C N^3) A_0$ by the slope comparison just
given and the outer quadratic estimates. Also
$abs(Pi)<=(R'/t)^(K^6) Pi_0$. The function $G$ is
holomorphic through the disk, so the maximum principle
gives the second line of (23). No small denominator
bound on a pair sum was assumed.

#pagebreak()
= Suppression of the inner integrals

Use the polynomial
$
    B(z)=product_(j=1)^b Q_(a_j)(z)^(e_j), quad
    e_j=m 16^j, quad E=sum_j e_j<= K^205 .
$
For each subset of groups $I$, apply the Cauchy formula to
$B G_I/L_I$ on the line, on the disk of radius $R'$
with the chosen holes removed. Recover $G(z)$ by multiplying
each identity by $frac(L_(I)(z),B(z))$ and adding.

Consider either hole at group $j$. On its boundary
$abs(zeta) asymp D_(a_j)$. The corresponding quadratic has
one factor of modulus at most $2K^4 theta t$, the other
at most $C D_(a_j)$. Thus
$
 abs(frac(Q_(a_j)(z+zeta v),Q_(a_j)(z)))<=C K^4 theta .
$
For earlier representatives the analogous ratio is at
most $C theta^(-4)$ by (21). For later ones it is at
most an absolute constant by the ordering. Hence
$
 abs(frac(B(z+zeta v),B(z)))
    <= C^E (K^4 theta)^(e_j) theta^(-4 sum_(i<j) e_i)
    <=theta^(e_j/2).
$
Here $sum_(i<j)e_i<e_j/15$, and $log(1/theta)>K^9$
absorbs $C^E$ since $E/e_j<=K^5$.

The inverse radical ratios $abs(frac(L_(I)(z),L_(I)(z+zeta v)))$
are at most $theta^(-K^4)$ by separation from the roots
and (21). By (23), after restoring the factors and
summing over all holes and subsets, the contribution
of the inner integrals has modulus at most
$
                       theta^(m/3) Pi_0 M_g.
$
The integrals use $dif zeta/(2 pi ii zeta)$, whose
absolute integral on each hole boundary is bounded.

#pagebreak()
= Ordinary polynomials from the outer integrals

For finite $R_0$ consider the functions of $Z'$
$
  J_I (Z')=frac(1,2 pi ii) integral_(abs(zeta)=R_0)
       frac(B G_I,L_I)(Z'+zeta v) frac(dif zeta,zeta).
$
They are holomorphic on the ball of radius $K^(-20)R_0$
about $c$. For every fixed chart point $z$ we have the
uniform estimate
$
     abs(frac(L_I (z), B(z)) J_I (Z'))
             <= (R_0/t)^(K^210) Pi_0 M_g .
$
Indeed use (23) and the outer quadratic bounds for each
factor. In particular a quadratic divided by its value at
$z$ costs at most $C(R_0/t)^2$.

Truncate $J_I$ in the three variables at $c$ to total
degree $K^230$, obtaining $P_I^*$. The error at $z$
after restoring $frac(L_(I)(z),B(z))$ is at most
$
       C (R_0/t)^(K^210) (2 K^20 t/R_0)^(K^230) Pi_0 M_g
$
by the one-variable Cauchy estimate along the radius,
since $norm(z-c)<=2t$. This is at most
$theta^m Pi_0 M_g$ by (21). When $R_0=infinity$ take
a sufficiently large circle instead. On any bounded ball
of $Z'$ the integrals are independent of its radius once
it is large enough. All branch points are enclosed, the
branches match by the positive real ray convention, and
one deforms through the annulus. The estimate as the
radius grows shows the resulting entire functions are
already polynomials of degree at most $K^230$.

Consequently one linear construction gives an algebraic
approximant valid throughout the chart, namely
$
  tilde(G)(z)=sum_I frac(L_(I)(z),B(z)) P_I^* (z), quad
  abs(tilde(G)-Pi g)<=theta^(m/4) Pi_0 M_g .                 quad (24)
$


#pagebreak()
= Using the original normalization

In $Pi_0$ replace $t$ by $w$ on shells and denote this
holomorphic nonvanishing function by $pi_0$. On boxes
take $pi_0=Pi_0$. Throughout the parameter domain its
modulus is between $exp(plus.minus C N^3) Pi_0$ by the
sector restriction. For the basis $f$ from page twelve
write $tilde(G)_f$ for the column of approximants (24).
With $A_m=C(C^top C)^(-1)$ as on page thirteen, set
$
         h=frac(Pi,pi_0) A_m f, quad
         h_*=frac(1,pi_0) A_m tilde(G)_f .
$
The analytic map $h$ vanishes at every selected root.
Exactly the dual norm argument for (11), using (9)
at $z_*$ and (24) for every real combination, gives
$
              norm(h-h_*)<=theta(t)^(m/5) .                 quad (25)
$
This is where we use a common multiplier $Pi$ before
continuing the equations. In (12) we simply lose another
factor $exp(C N^3)$ when using the present $h$.

In the chart coordinates $h_*$ is rational in three
variables and the $b$ representative radicals. The
degrees and number of components are bounded by a
polynomial in $K$, with a common nonvanishing denominator.
Indeed $2^b<=K$, $E<=K^205$ and (24) uses the same
denominator $B$ throughout. Composition with the shell
parametrization costs bounded degree per degree of the
polynomials. There is no degree cost from other radicals
in this approximant.

#pagebreak()
= Projection with an algebraic graph

Use the real valued weight $w_0=theta(t)^(2T)$ and
a regular level
$
                norm(h_*)=lambda w_0, quad 1<lambda<2.
$
Use Sard on $norm(h_*)^2/w_0^2$. The weight is a
positive rational function of the six real coordinates
of degree polynomial in $K$ since $t^2=abs(w)^2$
on shells. A complex linear map $P$ to three coordinates
with norm at most one satisfies
$
                norm(P h_*)>=K^(-C) w_0                    quad (26)
$
everywhere on the level, for a suitable choice of $P$.

Here are details on the cost of the radicals in that
assertion. Use the same sphere net as for (13), now
on $h_* /(lambda w_0)$. On the chosen graph of $b$
radicals, the level equation and cuts can be cleared
to real polynomials of degree polynomial in $K$.
There are $2b$ additional real equations of *bounded*
degree for the graph. Their Jacobian in those coordinates
is invertible because the radicals are nonzero. The
chosen graph is single-valued over the domain, so use
the same compact subsets, connected components and
linear perturbations of the product of cuts as on page
sixteen, with the perturbations in the six base variables.

In the critical point equations take the six partial
derivatives along this graph, differentiating the radical
equations implicitly. These are rational derivatives,
with a common denominator of degree $O(b+1)$ by the
determinant formula. Consequently there are five
equations of degree at most $K^C/eta$ besides the level
equation of degree at most $K^C$ and the $2b$ graph
equations. The argument for simple zeros still applies
since the graph equations are nonsingular vertically.

#pagebreak()
= Counting or escaping

The Bézout bound for the net is therefore
$
                   C^(2b) K^C eta^(-5).
$
Since $C^(2b)$ is polynomial in $K$, the same random
projection to three complex coordinates proves (26).

On the open set $norm(h_*)<lambda w_0$, argue by degree
on the relatively compact components. The weight is
used only on the boundary. Both $P h_*$ and $P h$ are
holomorphic and (25) is small enough for the boundary
homotopy by (26). Each counted root belongs to the open
set by (25). For a small regular target the preimages
of $P h_*$ satisfy three equations of degree polynomial
in $K$ and $b$ complex graph equations of bounded degree.
Again the preimages are simple in this enlarged system.
The sum of the topological degrees on relatively compact
components is thus at most $C^b K^C$.

There are polynomially many charts in $K$, including the
choices of near labels and partitions. Thus outside one
exceptional set of polynomial size in $K$, use a chart
selected by (22) and escape as on page eighteen. Up to
first exit from the ball of radius $c_2 d(x)/(2m)$ we
have
$
       norm(h)<=3 theta(t)^(2T).
$
Throughout this ball the log of the inverse of $theta(t)$
differs from its value at the original point by $O(1/m)$
by the formula before (21). Passing back to $g$ uses (12)
with the extra factor noted after (25). Reducing the real
observation radius as far as required costs at most
$exp(C N^8 ell(x))$ by (6). Hence the same path, for
all tests and all requested radii, satisfies
$
       abs(g(z))<=exp(-T ell(x)/2) M_g (x,R).                quad (27)
$

#pagebreak()
= The last interpolation at variable depth

Write $l_0=ell(x)$. To deduce Theorem A with the new
threshold from (27), stop the rescaled path at
$r=exp(-K^20 l_0)$. In the argument on page nineteen
the tail relative to $r^h$ gains this full extra factor
$r$, whereas the lower singular value need only be
$exp(-L l_0)$. The path error divided by $r^h$ remains
at most $exp(-T l_0/3)$ since $h<=s$. All other factors
are absorbed as before.

For Theorem B use the same cylinder from pages twenty
and twenty-one with the present $m$. Its bounds are
unchanged upon replacing $N$ by $Z$. The argument
through (19) now uses $T l_0$ in place of $T_0$, since
the new error is as in (27). In the last interpolation
on page twenty-three use
$
                     J=ceil(K^40 l_0)
$
nodes. Here one must keep the factorials in the
Lagrange basis bound because $l_0$ is unbounded.
Numbering from zero, the denominator for node $i$ is
at least
$
              (a_0/(32 J))^(J-1) i! (J-1-i)! .
$
The sum of the basis moduli is thus at most $C^J$
by the same spacing estimate. The Cauchy error still
has the factor $(2/7)^J$. Together they bound the
product by $exp(-K^35 l_0)$, which gives the simultaneous
conclusion at precision $exp(-L l_0)$ by the linear
combination argument there. This completes Theorem C.

The new gain concerns precision near clustered data.
If sites are well spread at the observed scale the
factor $ell(x)$ can stay small. Even in a large gap
the method still leaves the intrinsic oscillation on
the almost critical curves open.
