#set document(title: "Uniform scalar fibers and successive Coulomb rows")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let ap = link("maxwell-ambient-packing.typ")[ambient packing theorem]
#let uf = link("maxwell-uniform-fibers.typ")[uniform fiber theorem]
#let lp = link("maxwell-local-packing.typ")[local packing proof]
#let ds = link("maxwell-deep-suppression.typ")[suppression theorem]
#let dp = link("maxwell-distance-priority.typ")[distance selection argument]
#let pp = math.bb("P")
#let card = math.op("card")
#let diam = math.op("diam")

= Uniform fibers for successive rows

We give a simultaneous version of the
#uf for zero, one and two rows of the
Coulomb field. Three projections suffice
on a chart at all centers and scales. They
are polynomials of degree at most three
in the position, roots and individual
contributions. They agree across charts.

Consider first a component of degree $d$
for one row over two projection variables.
On replacing one projection by a second
field equation we count at most $C n d$
solutions in the smaller windows specified
below. This uses the *actual* first degree,
with multiplicity. A corresponding estimate
holds at the first step starting from the
open graph. No estimate for a transverse
derivative is imposed, including at contacts
of high order.

The main geometric input tests jets of the
same order as the dimension to be projected.
A thin fiber of large diameter gives many
jets satisfying nearly the same number of
conditions as their real dimension. Counting
near solutions and using the length gives
a uniform estimate.

These are paper results. We also give the
logarithmic estimates from this construction
and distinguish the upper counts from the
additional input needed for a sign test. We prove
a degree allocation and a logarithmic gain
at each individual central lift on the
normalization of a slice.

#pagebreak()
= Data

Use pages two and three of the #uf, with
$n$ sufficiently large and
$X>=L>=ell=log(n+2)$. Take real sites in
the unit ball in dimension three with
least singular value at least $e^(-L)$ on
every four distinct columns among
$
              (1,p_i,norm(p_i)^2), quad (0,0,1)
$
with zero middle block at infinity. Use
complex $0<abs(q_i)<=e^L$ and $abs(q_1)>=e^(-L)$.
Take a list $I$ including $1$. With bilinear
products and Hermitian norms set
$
  z in CC^3, quad b_i=p_i-p_1, quad u=z dot z, \
  G_i=1-2b_i dot z+norm(b_i)^2 u=v_i^2!=0, \
  C_i=(z-u b_i,z times b_i), quad W_i=q_i C_i/v_i^3, \
  Xi=(z,(v_i,W_i)_(i in I)), quad
              H=sum_(i in I) W_i, quad P=A H .
$
Allow either sign at each root. Fix the two
unit rows of $A$ on the event of the #ap.
Write $P_1,P_2$ for the entries.

For $J subset.eq I without {1}$ of size at
most three, use $xi$ consisting of $z$ and
the blocks indexed by $J$. The other blocks
will be called ordinary. Choose $xi_0$ on
the open graph, with
$
      norm(xi_0)<=e^X, quad abs(G_i (z_0))>=e^(-X)
                              quad (i in I without J).
$
Fix the ordinary branches on the position
ball of radius $100 R$ at $z_0$, where
$R=e^(-B_0 X)$ with $B_0$ sufficiently large
absolute. The chart $cal(C)$ uses
$norm(xi-xi_0)<=R$. Use $a cal(C)$ for the
enlargement by factor $a<=10$.

#pagebreak()
= Three projections

Let $V(Xi)$ list all monomials of positive
degree at most three in the individual
coordinates, using each monomial once.
With $h_0>=X$ and $e^(-h_0)<=eta<=1$, put
$
   (x,s,t)=(u_1,u_2,u_3), quad
        u_i=U_i z+eta U'_i V(Xi) .                            quad (1)
$
Here all six rows are independent uniform
complex unit rows on the respective spaces.
Use the same polynomials on the entire open
graph. The number of features is polynomial
in $n$. Values and first derivatives in $Xi$
cost $e^(C X)$ on $10 cal(C)$.

For $m=0,1,2$ put
$
   T_m=(u_(m+1),...,u_3), quad P^([m])=(P_1,...,P_m), \
                       F_m=(T_m,P^([m])).
$
Use maximum norm for target boxes and
drop empty blocks from all tests. Fix
a sufficiently large absolute $b>B_0$ and
a constant $kappa>=1$. Choose $B$ sufficiently
large in terms of these and $C_1$ sufficiently
large afterwards. Use
$
   h>=h_0, quad Delta_h=e^(-B h), quad a_h=e^(-C_1 n h).
$
Constants $C$ may change, allowing dependence
on $b,kappa$. Polynomial exponents below
can be taken absolute.

*Theorem 1.* For each chart with probability
at least $1-e^(-kappa h_0)$ we have, for
every $m,h$ and every $tau in CC^(3-m)$,
a cover of
$
          norm(T_m-tau)_infinity<=10 Delta_h, quad
          norm(P^([m]))_infinity<=10 a_h                     quad (2)
$
on $2 cal(C)$ by $(n h)^C$ balls in $Xi$
of radii $e^(-8 b h)$.

#pagebreak()
= Degrees

On the full open graph use the preimage
under $F_m$ of the box
$
   norm(T_m-tau)_infinity<4 Delta_h, quad
                norm(P^([m]))_infinity<4 a_h .               quad (3)
$
Use connected components of that open set.
As on pages seventeen through twenty of the
#uf, chain components at distance less than
$e^(-b h)$ in $Xi$ and call the union of
one class a cluster.

On the same event, a component meeting
$cal(C)$ has diameter at most $e^(-7 b h)$
and is finite proper over (3). In fact, on
each cluster meeting $cal(C)$ the map is
finite proper, and
$
  diam <= C n^m e^(-b h), quad
                 1<="total degree"<=C n^m .                 quad (4)
$
All degrees include local multiplicities.
They are unchanged over the box with $4$
replaced by $1$ if the projections and
the rows are perturbed holomorphically
on neighborhoods of the closures by at
most $Delta_h$ and $a_h$ respectively.

For a center $Q$ in a good chart with
$norm(P^([m])(Q))_infinity<a_h$ put
$D_(m,h)(Q)$ equal to the degree of the
cluster containing it for $tau=T_(m)(Q)$.
For a fixed $m$, the comparisons (15)
of the #uf still apply, using the maximum
difference of the entries of $T_m$ in place
of the difference of the scalar parameter.
In particular monotone changes of scale
as specified there cost at most $log(C n^m)$
in total log degree increases.

#pagebreak()
= Successive rows

*Theorem 2.* Fix $m=0$ or $1$.
For a sufficiently large constant $K$,
let $h'>=K h$. Take $Q,Q'$ in good charts
for the same projections and open graph,
with
$
 norm(P^([m])(Q))_infinity<a_h, quad
 norm(P^([m+1])(Q'))_infinity<a_(h'), \
                norm(Xi(Q)-Xi(Q'))<Delta_h^3 .
$
Then
$
                 D_(m+1,h')(Q') <= C n D_(m,h)(Q).           quad (5)
$
Thus even a large number of small components
at the second precision can be charged to
the degree at the first precision if they
lie near the specified center. We give
an aggregate version with a precise window.

Let $E$ be one component or cluster from
(3) meeting the good chart and let $d$ be
its degree. Split $tau=(w_*,theta)$ with
$w=u_(m+1)$ the variable to be replaced.
Fix
$
  norm(T_(m+1)-theta)_infinity<2 Delta_h, quad
            norm(P^([m+1]))_infinity < a_(K h)                quad (6)
$
as *target values* of $F_(m+1)$. For any
$abs(w_0-w_*)<=Delta_h$, there are at most
$C n d$ solutions of this target in $E$ with
$
                       abs(w-w_0)<=Delta_h^3 .                quad (7)
$
The bound includes multiplicities. The
outer $Delta_h$ and inner $Delta_h^3$ have
different uses. The gain in Jensen's formula
will come from a circle at the intervening
scale $Delta_h^2$.

#pagebreak()
= A uniform estimate by jets

We prove the projection estimate we need
in fixed complex dimension $p$. Let $k$ be
one, two or three and let $Y$ be a smooth
complex algebraic set of dimension $k$ on
a Zariski open subset of $CC^p$. The point
coordinates are $xi$. Use independent
polynomial equations there, allowing charts
with a choice of nonsingular minors. Take a
semialgebraic portion in a ball of radius
$H_0>=2$. Suppose description complexities
and degrees are bounded by $D>=2$, including
the algebraic data. Here complexity uses
the number of tests and polynomial degrees
in fixed real dimension, as in the #lp with
its formula (16).

Use a polynomial lifting $Z(xi)$ consisting
of the original coordinates and at most $D$
others of degrees at most $D$. On a convex
neighborhood of the portion
require its values and derivatives through
order $k+1$ bounded by $H_0$. Use (1) with
$Xi$ replaced by $Z$ and $z$ a sublist of
the original coordinates. Use any $k$ of the
independent rows as $T$, with $0<eta<=1$.

*Lemma.* Fix $0<rho,sigma<1/2$. With
probability at least $1-sigma$, simultaneously
for every target $beta in CC^k$, the set
$
                   norm(T-beta)_infinity<=delta              quad (8)
$
in this portion is covered in $Z$ by $D^C$
balls of radius $rho$, if
$
               0<delta<=(eta rho sigma/(D H_0))^C .
$
Use a sufficiently large fixed exponent
depending only on the dimension bounds.
We may enlarge $D$ to cover fixed auxiliary
data. No lower bound for a Jacobian minor
occurs.

#pagebreak()
= A contracted arc

Put $M=D H_0/(eta rho)>=2$. Consider the
projection of the points in (8) to a real
or imaginary part of an original coordinate
$xi_j$. It is a union of $D^C$ intervals
and points by fixed dimensional real
cylindrical decomposition. If each such
interval is shorter than
$
                         l=rho/(C D^C H_0)
$
in all the projections, we already have
the required cover. Indeed use the products
of the intervals and points in the fixed number of
real coordinates, then the Lipschitz bound
for the lift.

Suppose then an interval has length at
least $l$. There is a choice $xi(q)$ with $k$
continuous derivatives on a subinterval
of length at least
$l/D^C$, satisfying (8), with the indicated
real coordinate equal to $q$. Moreover
we can arrange
$
 norm(xi^((j)) (q))<=M^C, quad norm((T compose xi)^((j)) (q))<=M^C delta
                 quad(1<=j<=k).                              quad (9)
$
Here $T$ in the composition includes the
lift. All constants are independent of the
row values and of $beta$.

#pagebreak()
= Arc estimates

For the long interval order the real
coordinates starting with $q$ in cylindrical
decomposition. Select sections successively,
using defining graphs or midpoints between
adjacent graphs in a band. The relevant
sets are bounded.
Some open interval of length at least
$l/D^C$ permits one such choice. Its graph
has complexity $D^C$. Add the fixed number
of entries of $T$ to the list of functions
along it. The lifted entries can be written
as polynomials of degree $D^C$ in fixed
dimension, regardless of their coefficients.

A semialgebraic function of one variable of
this complexity is smooth off $D^C$ points
after splitting into arcs. This follows by
taking square-free polynomial equations
over the rational function field for its
graph sections and splitting at exceptional
leading coefficients, discriminants and
section endpoints. Derivatives to any fixed
order on those arcs have complexity $D^C$
by implicit differentiation. Split further
so derivatives through order $k$ are monotone,
using signs of the next derivatives.
We retain length at least $l/D^C$ after
adjusting the exponent.

On a middle subinterval a monotone derivative
is bounded in absolute value by a constant
times the oscillation of the function divided
by interval length. Use the secants on either
side. Iterate for the next derivatives on
successively smaller middle subintervals.
The position coordinates are bounded and
the oscillations of each entry of $T$ are at
most $2delta$. This gives (9) with remaining
interval length at least $M^(-C)$.

#pagebreak()
= The dimension of the jet space

Use the complex $k$-jet of $xi(q)$, reparametrized
so the $j$-th coordinate is $xi_(j)(q)+w$
through order $k$ in a formal variable $w$.
Indeed the original complex derivative of
that coordinate has modulus at least one,
including when $q$ was its imaginary part.
The change is obtained by inversion of a
truncated series and preserves (9) up to
a power of $M$. The real path satisfies the
holomorphic equations of $Y$ identically,
so its complex Taylor coefficients through
order $k$ satisfy their jet equations. These
are holomorphic jets on $Y$. This also
follows by writing a local holomorphic graph
at the point.

The normalized jets have complex dimension
at most
$
                       k+k(k-1)=k^2 .                        quad (10)
$
Indeed the nonzero derivative of $xi_j$ on
the tangent space permits using it as one
of $k$ complex coordinates on $Y$. Once
the base point is fixed, only the coefficients
of the other $k-1$ coordinates to order $k$
are free. This count does not require
uniform sizes for those local coordinate
systems.

#pagebreak()
= A net and a probability bound

Keep only normalized jets over the portion
with coefficients bounded by $M^C$ as above.
This set is described by $D^C$ tests of
degrees at most $D^C$ in bounded dimension.
Use the jet equations and the open rank
conditions. At each center their solutions
are genuine jets by the implicit function
theorem on a nonsingular minor. By (10)
and (16) of the #lp, for $0<epsilon<1$ it
has an $epsilon$-net of size at most
$
                        M^C epsilon^(-2k^2)
$
with centers in the set. The net can be
chosen before sampling the rows. Take one
for each allowed coordinate $j$.

At a fixed net center test the Taylor
coefficients of orders one through $k$
of each projected component, in the
normalized variable. Require all to have
modulus at most $M^(C_2) epsilon$, with $C_2$
a sufficiently large fixed exponent. For
one row condition on $U_i$ in (1). Among
the feature columns are
$
                        xi_j,xi_j^2,...,xi_j^k .
$
The square minor of Taylor coefficients
there is triangular with diagonal one.
Thus the map on the random row $U'_i$ to
the $k$ coefficients has product of its
$k$ singular values at least $eta^k$, by
Cauchy–Binet. In dimension $N>k$, the first
$k$ complex entries of a uniform unit row
have joint density bounded by $C N^k$ by
the sphere slice formula. Unitary invariance
and the minor bound give probability
$M^C epsilon^(2k)$, allowing a fixed
translation from the conditioned term.
Here $N<=D^C$ after increasing $D$ and we
have more than $k$ features in the applications.

#pagebreak()
= All target values at once

The rows are independent. Thus the expected
number of net points passing the test is at
most $M^C$, by cancellation of the powers of
$epsilon$. For a long interval as on page
seven, the normalized jets there have all
tested coefficients at most $M^C delta$.
The coefficient maps on the bounded jets
have Lipschitz bound $M^C$ in their ambient
coordinates, using the polynomial lift with
its derivative bounds through order $k+1$.
For $delta<=epsilon$ we can therefore choose
$C_2$ so every net point used to cover the
arc passes the test.

The original coordinate $q$ ranges over an
interval of length at least $M^(-C)$.
Consequently at least
$
                        M^(-C)/epsilon
$
distinct net points are needed, increasing
the exponent if necessary. This holds even
if the target in (8) depends on the rows.
Markov's inequality bounds the probability
of any such interval by $M^C epsilon$.
Taking $epsilon=sigma M^(-C)$ with a large
enough exponent proves the lemma.

For example, on a surface the normalization
is $v_j=1$, $a_j=0$ for first and second
derivatives $v,a$. For a scalar coordinate
function $T_i$ the two conditions are on
$
                 d T_i (v), quad
         d T_i (a)+d^2 T_i (v,v) .
$
The quadratic feature is important to this
test even if the original jet had zero
acceleration. In dimension three we also
use the third coefficient. The proof allows
arbitrarily high order of tangency at an
individual point, since the test for a
large exceptional fiber needs a long arc.

#pagebreak()
= Approximating all the fibers

Work now on $2 cal(C)$ and let $l=floor(h)$,
$l>=floor(h_0)>=X/2$. Choose a large fixed
constant $c$ and take $h'=4c l$. For
$m=1,2$ use the approximation on pages ten
through twelve of the #uf, with $m$ field
rows. We specify the changes.

The open graph in $xi$ has just the added
equations
$
             v_i^2=G_i, quad v_i^3 W_i=q_i C_i quad(i in J)
$
on the nonzero set. Taylor approximate every
ordinary block and the ordinary sum of the
field at $z_0$ to degree $ceil(C c n l/X)$.
On $4 cal(C)$ the error is at most
$e^(-C_3 n h')$ for a sufficiently large
$C_3$ by increasing the Taylor degree
constant. This follows as in the #uf from
the bounds $e^(C X)$ on the ordinary functions
on a ball larger in radius by $e^(c_0 X)$
for an absolute $c_0>0$. Take a small
constant shift of the approximated rows,
of size less than this error allowance, giving
a regular value on the open graph.

All points of $2 cal(C)$ with
$
           norm(P^([m]))_infinity <= e^(-C_3 n h')            quad (11)
$
are within $e^(-h')$ in $xi$ of the resulting
smooth algebraic locus of dimension $3-m$.
Indeed apply Theorem 3 of the #ap at each
such point with chart parameter $2 X$ and
precision parameter $h'$. Its cylinder lies
in $4 cal(C)$ and we can use the given branches.
The target and perturbation are within the
allowances on pages five and six there.
For $m=1$ use the first finite map there and
keep both of its projection coordinates fixed.

#pagebreak()
= Applying the lemma

For $m=0$ use the open graph itself without
any test or change in $xi$. In all cases
take the polynomial lift consisting of the
original $xi$ coordinates and the inserted
ordinary Taylor blocks, ordered as in $Xi$.
Use the portion of the algebraic locus on
$3 cal(C)$ in $xi$. We may take
$
                 D<=(C c n l)^C, quad H_0=e^(C X) .
$
For the bounds on the lift use Cauchy on
the larger ball in the ordinary variables.
These bounds hold on a convex neighborhood
in $xi$, since the exceptional blocks remain
free coordinates in the lift. All degree and
dimension requirements for the lemma hold
with absolute powers. The lifts of the nearby
points approximate the true $Xi$ within
$e^(-2 c l)$ by the ordinary derivative bounds,
taking $c$ large.

Apply the lemma with $k=3-m$ and
$
       rho=e^(-30 b l), quad sigma=e^(-(2 kappa+5)l) .
$
The rows are those of $T_m$. The right hand
threshold for $delta$ in the lemma is at least
$e^(-c l)$ for $c$ sufficiently large after
$b,kappa$, for large $n$. Indeed the powers
of $D$ are absolute, $eta>=e^(-2l)$ and
$X<=2l$. Changes in (1) from the approximation
cost at most $e^(C X)e^(-2 c l)$. Take
$B>2c$ large and $C_1$ large enough that
(2) implies (11) where needed. Thus (8)
with $delta=e^(-c l)$ covers the approximants.
Summing over $l$ and $m$ costs at most
$e^(-kappa h_0)$. This proves the covering
claim of Theorem 1.

#pagebreak()
= Stability of the degree bounds

We check the use of the #uf with nonlinear
projections. Enlarge the covering balls of
(2) by a factor two to open balls in the
full space. The components of their union
that meet (2) on $(3/2) cal(C)$ have diameters
at most $e^(-7 b h)$ by the number of balls.
They stay away from the edge of the chart
enlargement. In particular a path on the
open graph in (3) starting on $(3/2) cal(C)$
stays in one of these open groups on
$2 cal(C)$. A change of ordinary sign is
impossible at such small distance. The
closures on the graph are compact by the
argument on page fifteen of the #uf, even
at a vertex since bounded $W_i$ prevents a
limit $v_i=0$ for fixed nonzero charge.

It follows by properness and finiteness
as on pages fifteen through seventeen there
that the components meeting $(3/2) cal(C)$
have positive degrees constant over (3).
Homotopy over its smaller box under the
perturbations of page four is allowed by
the factor four. One can count over all
these components using a single Taylor
approximation on $2 cal(C)$. Use degrees
$
                  ceil(C h/X), quad ceil(C n h/X)
$
for the ordinary coordinates in (1) and
for the field respectively. After the
degree-three polynomial substitution the
first equations still have degree $O(h/X)$.
Errors are inside the allowances by increasing
the constants, since the substitutions cost
$e^(C X)$ on this set. Counting at the central
target gives at most
$
                          C n^m (h/X)^3                       quad (12)
$
in total by Bézout with the fixed graph
equations. Their exceptional variable
derivatives have diagonal $2v_i,v_i^3$ in
triangular order, so local multiplicity agrees.

#pagebreak()
= Changes of center

The chain argument of pages eighteen and
nineteen of the #uf now applies with (12).
A chain out of $cal(C)$ stays within
$e^(-b h/2)$ of its starting point, since
even with the count (12) the sum of diameters
and jumps on a chain without repetitions is
smaller than that distance. Until a first
such displacement all visited components
meet $(3/2) cal(C)$, allowing a last jump
with room to spare.

We can therefore count a full cluster using
Taylor approximation at the starting point.
Use degree $C$ for ordinary blocks in (1)
and $C n$ for the field because the ratio
of the working radius to an available radius
of convergence is at most $e^(-b h/3)$.
This proves the degree in (4). The chain
estimate with this count proves the diameter.

For the recentering assertion, a finer scale
larger by at least one gives a smaller box
in (3) contained in the original box if
the centers change in $T_m$ by at most the
original $Delta_h$. A fine component stays
inside a coarse component and every fine
jump is permitted at the coarse scale. When
the centers are within $e^(-b h)/2$ in $Xi$
and satisfy their respective field tests the
two are in the same coarse cluster. Count
at a common target in the fine box to compare
degrees. Two steps give (15) of the #uf
with these replacements. This proves
Theorem 1.

The same estimates for weighted visits and
menus on pages twenty-one through twenty-six
of that paper apply without change. Their
only projection input is one simultaneous
failure bound per coarse chart. In particular
the row count $m$ can now change during the
visits without enlarging that bound.

#pagebreak()
= A product in the next variable

Use the data of Theorem 2. Write
$
   T_(m+1)=theta', quad P^([m])=p, quad P_(m+1)=nu
$
for the target in (6). Fix $theta',p$ and
let $w$ vary on $abs(w-w_*)<4 Delta_h$. Take
the $d$ points $Y$ of the $F_m$ fiber there
on $E$, with local degrees, and put
$
               R(w)=product_Y (P_(m+1)(Y)-nu).              quad (13)
$
The product is jointly holomorphic in the
targets including $w$ on the indicated open
ranges. Indeed away from the branch values
it is symmetric and holomorphic, and extends
across the branch set by local boundedness.
The formula with multiplicities follows by
continuity of the multiset for a finite
proper map, using local degrees.

Where $R$ has isolated zeros their orders
give exactly the total multiplicity for the
new target, grouped by $w$. To see this take
a small closed disk around such a zero
avoiding all others, with nonzero boundary
values. The full solution set over that disk
is finite. The same count by local degrees
applies for nearby targets by compactness and
preservation of the boundary gap. Perturb
the new target off the critical values of
$F_(m+1)$ and the image under this map of
the critical locus of $F_m$ in $E$. The latter
locus has positive complex codimension by
finiteness, so its image has measure zero
by local smooth bounds. For these generic
values every contributing local factor has a
simple zero by using $F_m$ as coordinates and
the nonsingular new derivative. Zeros at the
same $w$ add. The argument principle for (13)
gives the asserted equality on passing back.

#pagebreak()
= Excluding the small factors

Throughout the disk of (13),
$log abs(R)<=C X d$ by the bounds on the
graph in $2 cal(C)$. Let $l=K h$ with $K$
a large constant. If any one factor of (13)
has modulus at most $a_l$, then the point
$Y$ lies in (2) for $m+1$ at scale $l$ with
target $theta'$. Indeed all its field rows
through $m+1$ have modulus at most $2a_l$.
It is within $2 cal(C)$ by the cluster bound.

Consequently such $w$ lie in at most
$(n l)^C$ disks of radii at most
$e^(-7 b l)$, by projecting the covering
balls to $u_(m+1)$ with derivative bound
$e^(C X)$. Take $K$ so large that the sum
of those radii is less than $Delta_h^3/100$.
Some circle of radius
$
               Delta_h^2<=rho<=2 Delta_h^2
$
about *any* $w_0$ as in Theorem 2 misses all
these disks. In particular on that circle
$
                        log abs(R)>=-C_1 n K h d .            quad (14)
$
This excludes identity and establishes the
needed lower bound for every fixed target,
including values at ramification.

For a function $f$ on a circle about $w_0$
write $A_(f)(r)$ for its mean at radius $r$.
Jensen gives
$
 A_(log abs(R))(Delta_h)-A_(log abs(R))(rho)
          >= N log(Delta_h/rho)
$
with $N$ the number of zeros within radius
$Delta_h^3$. This follows by accounting for
all the zero orders inside $rho$, and works
also at a central zero. Since the rightmost
log is at least $B h-log 2$, (14) proves the
bound $N<=C n d$. Taking the lower circle
only a constant factor inside the larger one
would lose a factor of order $h$ here.

#pagebreak()
= Degree in a smaller cluster

Use $w_*=u_(m+1)(Q)$, $theta=T_(m+1)(Q)$ in
(3) for the degree $D_(m,h)(Q)$. If $h'>=K h$
take the cluster at $Q'$ for the next row.
The difference of positions in $Xi$ between
its points and $Q$ is at most
$
                     Delta_h^3+C n^(m+1)e^(-b h').
$
By the derivative cost $e^(C X)$ and the
choices of constants this gives change in
every projection less than $Delta_h/2$,
and the change in $w$ from the value at
$Q'$ is less than $Delta_h^3$. The first
$m$ rows in the whole fine cluster are
smaller than $4 a_(h')$. Hence the cluster
is contained in (3) at the coarse scale.
Its points all lie in the same coarse
cluster as $Q$ by the jump tolerance there.

Now count in the fine cluster at the central
projection values and zero field targets.
These are allowed in (6). Use $w_0=u_(m+1)(Q')$.
All counted points lie in (7), so the degree
inequality (5) follows. This completes
Theorem 2.

The same argument can count several disjoint
smaller open sets together when they map
properly onto a common target range. It is
enough that the selected target satisfies
(6) and that the solutions lie in the same
coarse $E$ and window (7). No choice of
ordering for the roots or of analytic single
branches over the window is needed. Notice
also that $h'$ has only a lower bound relative
to $h$. The factor in (5) has no dependence
on the ratio $h'/h$.

#pagebreak()
= Logarithmic estimates for a component

Keep the notation of (13). The function
$
        U=sum_Y log abs(P_(m+1)(Y)-nu)=log abs(R)
$
is plurisubharmonic in the targets. For
$T>0$ so is the continuous version
$
         U_T=sum_Y max(-T,log abs(P_(m+1)(Y)-nu)).
$
Indeed one can sum on ordinary branches,
then use local boundedness and continuity
through the branch values. Both functions
have upper bound $C X d$. For $U_T$ one
can compare two sublists of a common fiber.
If they differ in at most $epsilon d$ entries,
counting removals and insertions, their sums
differ by at most
$
                          epsilon d(T+C X).                  quad (15)
$
This does not require that a small factor
in one list is matched by any nearby factor
in the other. Truncation here is on each
logarithm separately.

For either function and any $f>=B h$ take
the maximum over $abs(w-w_0)<=e^(-f)$. This
is again plurisubharmonic, including in
$w_0$ on the interior of its allowed range,
by translation and compact maximization.
For $U$ use the log of the maximum modulus,
finite by (14). The circle means are also
plurisubharmonic, as averages over translates.
For $U$ truncate as above and pass down by
monotone convergence, using nonidentity at
every target and the local upper bound.

At $f=2 B h-log 2$ the maxima are at least
$-C_1 n K h d$ by (14). The means at this
scale satisfy the same bound by monotonicity
in radius. These statements require (6),
including the small target values in earlier
field rows.

#pagebreak()
= A cost per small factor

Here we can remove the factor $d$ from the
cost of detecting *one* small value. Use
the comparison on page seventeen with a
circle centered at $w_0$ of radius $R_2$ between
$Delta_h^3/2$ and $Delta_h^3$. Such a circle
is available by the same exclusions. Put
$
         T_*=C_1 n K h, quad f_*=-log R_2 .
$
On this circle and on a circle of radius
between $Delta_h^2$ and $2 Delta_h^2$ we have
$U=U_(T_*)$ because every single factor
has modulus at least $e^(-T_*)$.

Write $A(f)$ for the circle mean of $U$ at
radius $e^(-f)$ and $N(f)$ for the number
of zeros of (13) in that disk. For every
$f>=f_*$ we have
$
 integral_(f_*)^f N(l) dif l
       &=A(f_*)-A(f) \
       &>= A_(U_(T_*)-U)(e^(-f)).                            quad (16)
$
Here on the last line the argument is a
radius as on page seventeen. Indeed Jensen
gives the equality and the mean of $U_(T_*)$
there is at most $A(f_*)$ by monotonicity
and the equality on the first comparison
circle. Since $3 B h<=f_*<=3 B h+log 2$,
the lower limit can also be replaced by
$3 B h$ in the inequality, keeping $f>=f_*$,
by nonnegativity of the count.

In particular for a single central point
with a factor of modulus at most $e^(-T)$,
we will get log mass at least $T-T_*$ from
the indicated scales, regardless of the other
factors. Taking a common truncation *after*
adding the logarithms would lose this conclusion.

#pagebreak()
= The central comparison

Use $f_*$ from page twenty. The averaging
in (16) is on actual fibers, including all
local degrees. Since the difference of
logarithms is nonnegative, large factors
elsewhere in the fiber cannot offset the
contribution of one small value.

At the center, passage to the limit gives
$
  integral_(f_*)^infinity N(l) dif l
       >= sum_Y (-T_*-log abs(P_(m+1)(Y)-nu))_+               quad (17)
$
in the central fiber. Here the right side
can be infinite. This argument uses that
$U_(T_*)$ at the center is at most its mean
on the first comparison circle. The latter
equals the mean of $U$ there and is at most
$A(f_*)$. This proves (17) and applies to
any number of simultaneous small values.

The same proof at the center also allows the
difference of the two means for $U_T$, with
$T>=T_*$, replacing the limiting central
value by $U_(T)(w_0)$. It gives the same sum
with the depths capped at $T$. The difference
of truncated means need not count the zeros.

There is an individual Green function version
on the curve through each central point. We
give it together with a way to apportion the
degree bound among the central lifts. This
keeps track of ramification separately from
multiplicity of the curve itself.

#pagebreak()
= Normalization on a slice

In $E$ fix $theta',p$ as on page sixteen.
Over the open disk of $w$ values take the
normalization of the reduced curve thus
obtained. Write $pi$ for its projection
to $w$. In this argument reuse $J$ for the
function $P_(m+1)-nu$ on the surface.
The slice has pure dimension one. Indeed
two equations in the smooth threefold
give dimension at least one and finiteness
over $w$ gives the upper bound. The reduced
normalization is again finite proper over
the disk. Work inside a slightly smaller
disk containing all circles used below.

Give each connected normalized component
a constant positive integer weight $e$.
At a smooth slice point unramified over
$w$, take the local degree of $F_m$ in the
threefold. It stays constant along that
branch by conservation of local degree
as $w$ varies. This defines $e$ since the
exceptional points are discrete and removing
them does not disconnect a component.
Over any $w$ use each normalized point $Y$
with multiplicity $e(Y) r_Y$ where $r_Y$ is
its ramification index for $pi$. The sums
at points with several branches give the
original local degrees, again by taking
nearby ordinary values. In particular the
sum of these weights in a fiber is $d$.

On this curve $J$ has no identically zero
component by (14). A zero $Z$ of $J$ with
order $m_Z$ contributes $e(Z)m_Z$ to the
order of (13) downstairs. Indeed a local
coordinate at $Z$ gives $pi-pi(Z)$ equal to
its $r_Z$-th power, so multiplying a zero of
order $m_Z$ over all these sheets gives order
$m_Z$. Raise to the weight $e(Z)$ and add.

#pagebreak()
= Individual Green pressures

As on page twenty take $R_1,R_2$ with
$
 Delta_h^2<=R_1<=2 Delta_h^2, quad
           Delta_h^3/2<=R_2<=Delta_h^3 .
$
Choose both circles avoiding the small-factor
disks and branch values. Write $S_i$ for the preimage
of the open disk about $w_0$ of radius $R_i$.
These are interiors of compact bordered
surfaces with smooth boundary. Let $g_(i)(Y,Z)$
be their positive Green functions with unit
log poles, extended by zero between distinct
components. For each central point $Y$ on
the normalization put
$
       B_(i)(Y)=integral_(partial S_i) log abs(J) dif omega_Y^i ,
$
using harmonic measure in its component.
Then
$
  -T_*<=B_(i)(Y)<=C X, \
  sum_(Z in S_i:J(Z)=0) m_Z g_(i)(Y,Z)
                      = B_(i)(Y)-log abs(J(Y)).              quad (18)
$
This follows by removing the logarithmic
singularities of $log abs(J)$, leaving the
harmonic extension of its boundary values.
The identity is in extended values at a zero.

For any fixed $Z$ over this disk, off the
central fiber,
$
       sum_(pi(Y)=w_0) r_Y g_(i)(Y,Z)
                   =log frac(R_i,abs(pi(Z)-w_0)) .
$
Indeed the right side as a function of $Z$
has the indicated poles and boundary values.
Thus the individual log mass for $S_2$ at
one $Y$ is already bounded above by the
whole inner Jensen mass in (17), without
any division by $d$. To sum (18) over all
central points use the weights $e(Y) r_Y$
and the zero count on the preceding page.

#pagebreak()
= Allocating the degree

For inner zeros $Z in S_2$ and central $Y$
define
$
       lambda_(Y Z)=frac(g_(1)(Y,Z)-g_(2)(Y,Z),log(R_1/R_2)).
$
At $Y=Z$ take the regular difference by
canceling the two identical logarithmic
singularities in a common local coordinate.
By comparison and the Green identity on
page twenty-three,
$
       lambda_(Y Z)>=0, quad
         sum_(pi(Y)=w_0) r_Y lambda_(Y Z)=1 .                quad (19)
$
The identity extends by continuity at central
zeros. For each fixed $Y$,
$
            sum_(Z in S_2:J(Z)=0) m_Z lambda_(Y Z)<=C n .    quad (20)
$
Indeed subtract (18) for the two radii.
The result before division is bounded above
by $T_*+C X$, whereas every zero outside the
inner disk contributes a nonnegative term.
At a central zero perform the subtraction
at nearby points in the inner surface,
where the same Green formulas hold, and
pass to the limit. The denominator is at least $B h$.

Thus we can allocate inner multiplicities
using nonnegative weights, with cost $C n$
per central point before multiplying by
$e(Y)r_Y$. The weights are zero between
distinct outer components and the component
weight $e$ is constant within each one.
Consequently the total after this
multiplication is the actual inner degree
count, including multiplicities of the
slice.

The allocation in (19) uses a *difference*
of two Green functions. We do not assert
the same degree bound with $g_2$ divided by
its disk comparison, nor any compatibility
of the allocations as the slices vary.

#pagebreak()
= Arbitrary strength ratios

For the #ds with polynomial site margins put
$X=C ell$, take
$
 ell^100<=r<=n^(1/250), quad
       I={i:-log abs(q_i)<n r^20}
$
after normalizing the largest charge to
modulus one at the anchor. On the large
connected sets there at
$g>=exp(n/r^4)$ its conclusion gives
$norm(P)<=sqrt(2) e^(-n r)$ on the retained
list. As on page twenty-four of the #uf
we can use the chart net and take $h_0=X$.
With
$
                h_0<=h<=r/(4 C_1 K)
$
the successive tests above are available
with $T=n r/2$ at the center. In both steps
take the remaining projection values at $Q$
and $nu=0$. When $m=1$ take $p=P_(1)(Q)$,
so (6) holds in either case. The point $Q$
itself is then in the central fiber. By (17)
the log mass from $3 B h$ onwards is at
least $n r/4$ in *each* step, with no
factor for the first degree. This also holds
for the individual Green pressure (18) at
any normalized point over $Q$.

These estimates use no lower bounds on
the individual squares other than being
nonzero. The model still uses the ambient
coordinates at the retained poles. The
results apply to any of the good charts
covering a motion as in the #uf, with the
limitations on projection-dependent laws
on pages twenty-five and twenty-six there.

The mass argument is local. The component
used in (13) and even the set of relevant
factors can change when the center moves.
The estimates do not assert the global
budget of the #dp. We discuss the possible
size of this difference next.

#pagebreak()
= A polynomial comparison

We give a limitation of a lower bound for
the absolute log depth of the product.
This is a triangular polynomial
example, with no Coulomb claim. Use independent
coordinates $(x,s,t)$ in three complex variables
with the identity projections. Let
$
 A_0=log(n+2), quad A_0^2<=r<=n^(1/250), quad
 H_0=A_(0)(r/A_0)^4, \
 l_i=min(H_0,A_(0)(n/i)^(4/3)), quad b_i=e^(-l_i)
                         quad(1<=i<=n).
$
Use the pair
$
  P_1=product_(i=1)^n (x-b_i), quad
  Q(x)=product_(i=1)^n (x+b_i), quad P_2=s^n+Q(x) .
$
The center is $(b_1,0,0)$. There $P_1=0$ and
$
                -log abs(P_2) asymp n r .                     quad (21)
$
Indeed write
$
         d(v)=card {i:l_i>=v}, quad
            T_i=sum_j min(l_i,l_j)=integral_0^(l_i) d(v) dif v.
$
Then
$
          T_i-n log 2 <= -log Q(b_i) <= T_i .
$
On $A_0<=v<=H_0$ we have
$d(v)=floor(n(A_0/v)^(3/4))$. It is comparable
to the unrounded expression throughout, since
$n(A_0/H_0)^(3/4)=n(A_0/r)^3$ tends to infinity.
Integrating gives $T_1 asymp n A_0^(3/4)H_0^(1/4)=n r$,
proving (21). We could multiply both rows
by a fixed sufficiently small constant to
bound them on the unit polydisk, with bounded
additive changes in the individual logarithms.

#pagebreak()
= Covers in the example

Both finite maps in the example are proper
globally by monicity in succession. Their
degrees are $n$ and $n^2$. They also have
the thin fiber covers of (2) with the same
form of scales, for large fixed constants
$B,C_1$ after $b$. For the scalar row this
follows from
$
           abs(P_1)<=epsilon quad ==> quad
                  min_i abs(x-b_i)<=epsilon^(1/n).
$
Take $epsilon=10e^(-C_1 n h)$, $h>=A_0$.
If $abs(P_2)<=epsilon$ as well, first consider
$abs(Q(x))<=sqrt(epsilon)$. Then
$abs(s)<=(2sqrt(epsilon))^(1/n)$.
Otherwise there is some $i$ with
$
             frac(abs(x-b_i),abs(x+b_i))<=epsilon^(1/(2n))
                                          =delta ,
$
by multiplying these ratios. Thus
$abs(x-b_i)<=3delta b_i$ and
$
              Q(x)/Q(b_i)=1+O(n delta).
$
Indeed each relative error in a factor is
at most $3delta$. Consequently
$s^n/(-Q(b_i))=1+O(n delta)$ and $s$ is within
$C delta$ of one of the $n$ roots of $-Q(b_i)$
by taking the near-one branch of the $n$-th
root of the ratio. Here $Q(b_i)<=1$.

This gives the pair cover with $O(n^2)$
balls, since the last coordinate $t$ is
specified to accuracy $10 Delta_h$.
There is no dependence in the covers on
the separation of distinct $b_i$. A cluster
of $d$ scalar roots has exactly $n d$ pair
solutions over a fixed $t$ and zero fields
when all $s$ are allowed, with multiplicity.

#pagebreak()
= Log pressure at every resolution

Consider the scalar cluster through the
center with threshold $e^(-b h)$ for chaining.
Write $d$ for its degree and $J$ for the
multiset of indices in its zero fiber.
Then $d$ includes all the indices with
$l_i>=2 b h$ when this range is nonempty.
In fact the corresponding points in the
central fiber differ in $x$ from $b_1$ by
less than $e^(-b h)$. For the product of
the next row at the center we claim
$
                sum_(i in J) -log Q(b_i)<= C n h d             quad (22)
$
at every $h>=A_0$, with $C$ allowed to depend
on $b$.

If $2 b h>=H_0$, use $T_i<=n H_0$. Otherwise
$d>=c n(A_0/(2 b h))^(3/4)$. By the count on
page twenty-six
$
         T_i<=C n A_0^(3/4) l_i^(1/4)
                       <=C n A_(0)(n/i)^(1/3).
$
The largest $d$ of these upper bounds sum to
at most $C n A_0 d (n/d)^(1/3)<=C n h d$.
This proves (22), also for any sublist with
the indicated size lower bound.

The depth at a *single* point in (21) can
therefore be much larger than $n h$, while
the total log pressure at the center fails
to exceed the scale $n h d$ by a growing
factor at every choice of $h$. In particular
that gain cannot follow just from the
uniform projection covers, scalar degree
and the known central factor. This is why the
relative estimates (16) through (20) use
truncation or harmonic measure.
There is no obstruction to sign selection
inferred from these polynomials.
