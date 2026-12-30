#set document(title: "Projection disks for a transverse Coulomb pair")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let jets = link("maxwell-weighted-jets.typ")[weighted jets]
#let pair = link("maxwell-transverse-pair.typ")[transverse pair]
#let deep = link("maxwell-deep-rank.typ")[deep rank estimate]
#let levels = link("maxwell-green-levels.typ")[Green level estimate]
#let grad = math.nabla

= Projection disks for a transverse pair

In three complex variables consider a curve
defined by two equations. Project onto the last
coordinate $t$. We want disks over which we can
follow individual points of the fibers, keeping
track of pairs that are very close together.

For the equations in the #pair we allow one
small affine perturbation. We give a disk cover
for this one algebraic model and bound the area
of its part selected by the strong signs. The
estimates serve different purposes.

+ The disk count may pay for the global algebraic
  degree. Even so it will be small compared with
  the inverse of the distance at which two roots
  are considered close. The cover works without
  any lower bound on distances between distinct
  critical values.
+ In the area bound we avoid the global degree.
  Only this smaller cost should enter a Dirichlet
  integral such as the one in the #levels.

For the regular part we use disks missing
a finite exceptional set in the projection. We
add to the set the projections of points where
a coordinate or a difference of two coordinates
takes prescribed values. A grid of *fixed size*
at each fine distance suffices for the difference
test. On the final disks near the exceptional set
we use local finite maps instead. A group of roots
can then have extremely small diameter even if
there is no continuous ordering of the roots.

These are paper estimates on the auxiliary curve.
We do not assign a weight to the actual equilibria
here.

#pagebreak()
= Data on the strong graph

Use $n>=4$ sites $p_i$ in the real unit ball and
$1<=m<=n$, $H>=L>=log(n+2)$. Require least singular
value at least $exp(-L)$ for each list of four
distinct columns among $(1,p_i,norm(p_i)^2)$ and
$(0,0,1)$. Take $exp(-H)<=abs(q_s)<=1$ for $s<=m$.
Weak strengths play no role. As in #jets put
$
 b_i=p_i-p_1, quad G_i=1-2 b_i dot z+norm(b_i)^2 z dot z, \
 d_i=z-(z dot z)b_i, quad f=sum_(s<=m) q_s d_s/v_s^3, \
 v_1=1, quad v_s^2=G_s!=0 quad(2<=s<=m).
$
Write $Z=(z,v_2,...,v_m)$ for this smooth strong
graph, with the complex bilinear dot product in
$G_i,d_i$ and Hermitian norms on complex vectors.
In a fixed real orthonormal frame put
$z=(y_1,y_2,t)=(y,t)$. Use the functions
$
 A_0=(z/R_0,(1/(R_1 G_s))_(s<=m)), \
 W=product_(s<=m)
    (abs(frac(1+v_s/v_(s'),2))^2+n^(-4))^(1/2)                quad (1)
$
with the cycle, successor $s'$ and constants
$R_0=exp(C L), R_1=exp(C' H)$ of #jets.
Take
$
                   B>=B_0=m^(2/3) L+H .
$
On $norm(A_0)<=3$ one has the bounds from pages
four and five there,
$
            sum_("strong signs") W^2<=exp(C B_0), quad
                norm(grad log W)<=exp(C H) .                 quad (2)
$
The first is at fixed $z$. The derivative uses
the local $z$ coordinates. Their branch disks
have radius at least $exp(-C H)$, with bounds
$exp(C H)$ through two derivatives for $f$,
$A_0$, $v_s$ and all $G_j$. For these last local
bounds it suffices to stay on the same branches
on slightly smaller disks.

#pagebreak()
= Test region and the model

Use the #pair on this graph, with Taylor
parameters $p,Q,K$ as there and list $u$ either
$f$ or the six components of $G_o^2 f,d_o times f$
for one weak label $o$. Test the points
$
 E={Z : norm(A_0)<=5/2, quad norm(chi)>=exp(-J)} ,             quad (3)
$
where $J>=1$ and $chi$ is the vector of minors
in (1) of that result of size $N_Q-K$.
A subset of this region may be used as well.
Take the fixed equations $g=(g_1,g_2)$
of the #pair. Its use up to $5/2$ instead of
$2$ is justified by the same chart estimates
up to $3$ on page two.

Use $A$ here for a bound for the *final*
logarithmic costs of that result. We may take
$
                 A=p^C (n+H+J)
$
with a sufficiently large absolute $C$, or any
larger number. In particular the local cylinders
there have all radii at least $exp(-A)$, their
degrees are at most $A$ and the lower bound in
(5) there holds with prefactor $exp(-A)$ and
exponent $A$. We may require the radii at most
$exp(-C' H)$ with $C'$ as large as needed for
the branch disks. The conclusions apply for
perturbations of norm at most $exp(-A)$ on
the buffered charts, after enlarging $A$.
There $g$ and its derivatives through order two
are bounded by $exp(A)$ by the multiplier degrees
and page two.

*Model.* For every $U>=A$ one can choose a single
pair $h$ obtained by adding complex affine functions
of $z$ to $g$, with the perturbation bounded by
$exp(-U)$ on these charts. The algebraic curve
$
                        cal(C)={Z:h(Z)=0}
$
is smooth, with no component on which $t$ is
constant. We allow the empty curve. This choice
has all the properties on the next two pages.

#pagebreak()
= Area and disk bounds

*Area.* Put
$
       cal(R)={Z in cal(C):norm(A_0)<=2, W>=exp(-B)}.
$
With ordinary conformally invariant Dirichlet
integrals we have
$
 integral_(cal(R)) (
       norm(grad Z)^2 +norm(grad A_0)^2
                      +sum_(j=1)^n norm(grad G_j)^2 )
                     <= exp(C(B+log U)).                    quad (4)
$
For a vector, sum over the components. This
also bounds the area of the selected curve in
$Z$ coordinates. The same assertion holds
if the unsmoothed cyclic product in the #deep
is used with its modulus in place of $W$,
since this only shrinks the selected set.

*Projection disks.* Let $A_1>=A$ and $P>=C A_1$
with a sufficiently large absolute $C$.
There is a finite family of open disks $D$ in
the complex $t$ plane such that
$
     {abs(t)<=3R_0} subset union_D frac(1,3)D, quad
                   sharp {D} <=exp(P/10) .                   quad (5)
$
The enlarged disks $2D$ have bounded overlap,
by an absolute constant. Disk multiples are
concentric. The radii $r_D$ satisfy
$
                exp(-P^C)<=r_D<=exp(-A_1) .
$
In fact their number is at most
$exp(C A_1)(1+P)^C$. These assertions do not
charge for the height of the coefficients of
the model or for the size of $U$.

The disks are regular or terminal, as specified
on page five. All assertions on a disk apply
throughout its double. The same model works
for all the choices of $A_1,P$. Only the cover
depends on these choices.

#pagebreak()
= What holds over a disk

*Regular.* Over $2D$ the entire model splits
into finitely many individual holomorphic
branches. A branch which meets $norm(A_0)<=5/2$
there has oscillation at most $exp(-A_1)$ in
$Z$ on $2D$. In particular the point of the
branch over the disk center can be used to
check any coarser size restriction with the
corresponding margin.

For any two branches, use the distance $d$
between them over a common $t$, in $Z$ or just
in $y$, using either Euclidean or maximum norm.
Simultaneously for every real $1<=a<=16$,
$
 d<=e^(-a P) " somewhere" &==> d<=e^(-(a-0.1)P) " throughout", \
 d>=e^(-a P) " somewhere" &==> d>=e^(-(a+0.1)P) " throughout".
                                                               quad (6)
$
In particular the changes from exponents $7.9$
to $7.5$, $6.5$ to $6$, $9$ to $8$ and, for
separation, $2$ to $3$, are allowed.

*Terminal.* Take any center in (3) projecting
to $2D$, whether or not on the curve. Use the
whole local transverse rectangle from page three
on the same strong branches. Its $t$ disk covers
$2D$. Inside the rectangle the points of the
model over $2D$ can be partitioned into groups
of diameter at most
$
                            exp(-40P)
$
in $Z$. Each group has the same positive count
with multiplicity over every $t$ in $2D$. Thus
every root there is close to a root above the
disk center, and conversely. These are local
assertions simultaneously at every tested
center. There is no assertion of an individual
holomorphic ordering on these disks.

#pagebreak()
= Choosing one smooth curve

Add affine functions with the eight complex
coefficients independent and uniform in disks
of radius $exp(-3U)$ about zero. The size
conclusion on page three follows from the
bounds on $z$, increasing the lower bound on
$A$ by the allowed absolute choice. We first
check what holds with probability one.

Let $M$ denote the eight-dimensional complex
coefficient space. On the product of the strong
graph with $M$ the two equations $h=0$ cut out
a smooth submanifold because the two constant
terms are free. Sard's theorem applied to its
projection to $M$ gives smoothness of the
curve, with independent differential rows,
for almost every parameter. Indeed surjectivity
of this projection derivative means variations
in the two constant terms can be compensated
by changes in $z$.

To treat vertical tangencies write
$
                      J_y=frac(partial h,partial y).
$
In the same product use $h=0$ and $det J_y=0$
on the open set where $J_y$ has rank one.
This is smooth of codimension three. Independently
of the values at a point, the two slopes in
each row can change $J_y$ arbitrarily, by
adjusting the constant terms. The derivative
of the determinant is nonzero at rank one.
At rank zero the full derivative in three
variables could not have rank two.

Thus for almost every parameter these critical
points of the projection to $t$ form a discrete
set, by Sard's theorem again. They are finite
since the equations are algebraic on the open
graph. This rules out vertical components. In
the following we choose the perturbation in
this full measure set with one more estimate.

#pagebreak()
= A derivative bound for the model

With positive probability, throughout
$cal(C) inter {norm(A_0)<=2}$ we have
$
         norm(dif h_1 ∧ dif h_2)>=exp(-C U) ,             quad (7)
$
in the three $z$ coordinates. The minor that attains this bound up to a fixed
factor may vary from point to point.

At any fixed point of the strong graph with
$norm(A_0)<=2$ the
joint density of the two values and their
six complex first derivatives is at most
$exp(C U)$. The affine parameter map to them
has determinant one up to sign. The derivatives
are bounded by $exp(C U)$. For $0<epsilon<1$
the probability both the norm of the values
and the norm of the wedge are at most
$2epsilon$ is bounded by
$
                         exp(C U) epsilon^8 .
$
The values cost a volume factor $O(epsilon^4)$.
Fix the first row of norm $r>0$. The projection
of the second row orthogonal to the first has
norm at most $2epsilon/r$. In this complex two-plane
the volume cost is at most $C(epsilon/r)^4$,
and the parallel component costs at most
$exp(C U)$. The integral of $r^(-4)$ over the
first row ball in three complex dimensions
is at most $exp(C U)$, as claimed.

Before sampling, cover $norm(A_0)<=2$ on the
whole strong graph by the branch charts of
page two and take nets from this region of
spacing $epsilon exp(-C_1 U)$, with $C_1$
large for the bounds on two derivatives.
They cost at most $epsilon^(-6) exp(C U)$
points in total, allowing $2^(m-1)$ sign choices
and using $m<=A<=U$. If (7) fails with threshold
$epsilon$, some net point satisfies both
smallness tests. Take $epsilon=exp(-C_2 U)$
with $C_2$ sufficiently large and sum the
probabilities to prove (7). Fix this model.

#pagebreak()
= Area on the selected signs

We adapt pages seven and eight of the #deep.
Cover the $z$ range by boxes of diameter
$exp(-C_3 H)$, so each occupied box fits in
the concentric quarter of a branch chart
centered at one of its points. We need at most
$exp(C H)$ boxes. Continue all strong branches
over each box. By (2), for each sign choice used
in $cal(R)$ in the box we have
$
                         W>=exp(-B)/2
$
at the chosen base point, for $C_3$ sufficiently
large. Indeed $log W$ has derivative bound
$exp(C H)$, and the box stays in $norm(A_0)<=3$
since $A_0$ has the same derivative bound and
is independent of the strong signs. Thus at
most $exp(C B)$ sign choices are used in the
box, by the first inequality in (2).

On each such branch partition the selected
curve by a largest absolute two-column minor
of $D h$, breaking ties by index. Project to
the omitted coordinate. The minor has modulus
at least $exp(-C U)$ by (7), and both slopes
in the other two coordinates have modulus at
most one by Cramer's rule.

In a fixed fiber of this projection the assigned
points are regular zeros of two equations in two
variables with inverse derivative norm at most
$exp(C U)$ by cofactors. They have disjoint
balls in this complex two-plane,
of radius $exp(-C_4 U)$. Indeed in twice that
ball, after multiplying by the inverse at the
center, the derivative differs from identity
by at most $1/4$. Use the second derivative bound
$exp(C U)$ and take $C_4$ sufficiently large.
The same choices work in every box and fiber.

#pagebreak()
= Polynomial cost per fiber

On the half ball of the chart approximate $h$
by Taylor polynomials of degree $C_5 U$ rounded
up, keeping errors through the first derivative
at most
$
                          exp(-C_6 U) .
$
Here $C_6$ can be arbitrarily large before
choosing $C_5$. For clarity, the original chart
is a ball of radius $exp(-C H)$ with the bounds
$exp(C U)$ on the two equations. Use the Taylor
series on lines to estimate the tail by a
geometric series on its concentric three-quarter
ball, then Cauchy for the first derivatives
on the half ball.

Take $C_4$ also large enough that the disjoint
balls on page eight are in this half ball.
For $C_6$ sufficiently large each such root gives
a regular root of the polynomial pair in its
own ball in the same projection fiber. Indeed
use the contraction with the same inverse,
since the new derivative after multiplication
differs from identity by less than $1/2$ and
the displaced value at the center is less than
half the radius. Thus at most $C U^2$ assigned
roots occur per fiber by ordinary Bézout, which
bounds the isolated regular roots also when
there are other components.

Apply the area formula using these projections.
Their ranges have area at most $exp(C H)$,
and the two slopes are bounded by one. The
derivatives of $v_s,A_0,G_j$ in the projection
coordinate are bounded by $exp(C H)$ by page
two. Summing the conformally invariant integrals
over the boxes, signs, choices of minor and
the indicated functions proves (4), since
$log n<=H<=B$. The quantitative full derivative
bound is used only to obtain this smaller area
estimate.

#pagebreak()
= Algebraic cost for the projection

We now work with *all* strong branches simultaneously
and allow a larger cost. Set $d=exp(C A)$ for an
adjustable upper bound. The total degree of the
projective closures of the components of $cal(C)$
is at most $d$. Indeed in $m+2$ affine variables
there are $m-1$ quadratics for the radicals and
two equations of degree at most $C(n+p)$ after
clearing the common denominator
$
                         product_(s=2)^m v_s^3 .
$
Use the formulas of page two and the degrees
in (2) of the #pair. Bézout gives the bound
$2^(m-1) C(n+p)^2$ for these curve components
on the open graph. Equivalently intersect them
by a generic hyperplane and count isolated
solutions on that graph, so that extra components
outside it need no control.

The number of critical points for $t$ on
$cal(C)$ is also at most $d$ after increasing
$C$. They are finite by page six. The equation
$det J_y=0$ on the graph can be cleared to
polynomial degree at most $C(n+p)$, since
differentiation of a radical uses
$2v_s dif v_s=dif G_s$. Use Bézout again.

Pass to the compact normalizations of the
projective curve components. The open smooth
curve omits at most $d$ points there, allowing
another change of $C$. Indeed every omitted
point lies over the hyperplane at infinity or
over a hyperplane $v_s=0$ in the affine chart.
No component is contained in any such hyperplane,
and its pullback divisor has degree the component
degree. In particular different branches at
one omitted point cause no extra cost beyond
this estimate.

#pagebreak()
= Marking values of coordinates and differences

The coordinate $t$ on each compact normalization
is a nonconstant meromorphic function. Delete
from the complex plane the finite projections
of the omitted points and the critical values
of $t$ on the open curve. Outside the resulting
exceptional set we have a finite unramified
covering, since the compact maps are proper.
Its degree is at most $exp(C A)$ by the same
degree bound, or by a generic fiber.

We may mark more exceptional values as follows.
For each affine coordinate of $Z$ and any
specified complex number $a$, mark all the
projections where this coordinate equals $a$
on components where it is nonconstant. This
adds at most $exp(C A)$ points per test. It
leaves open the possibility of constant
coordinates, which will need no control.

The same cost suffices for testing a difference
of two values of a coordinate over the same $t$.
Use two systems of page ten and one linear
equation equating $t$, on the product of the
open curves. Away from the already deleted
values this gives a finite covering of the
$t$ plane there. On its curve components of
nonconstant difference add the linear equation
$
                    Z_j-tilde(Z)_j=a .
$
Projection of these solutions costs at most
$exp(C A)$ by Bézout, counting isolated
intersections on the open covering as before.
Every local pair of branches occurs on this
covering, including a branch paired with itself.
A difference constant on its component has
zero oscillation.

These estimates involve only degrees. Even
very small nonzero $a$, and very large ratios
between the coefficients of the equations, cost
nothing further in the number of tests.

#pagebreak()
= Oscillation from a finite grid

Here is the analytic fact we use to place the
marks. For $R>=1$ and $0<epsilon<=1/2$ there
is a grid of at most
$
                      C (R/epsilon)^2
$
complex numbers with the following property.
Let $F$ be holomorphic on the disk of radius
four about zero and either constant or omitting
all the grid values. If $abs(F)<=R$ at one
point of the concentric disk of radius two,
then on that smaller disk its oscillation is
at most $epsilon$.

Indeed use a square lattice of mesh
$eta=c epsilon$ restricted to $abs(w)<=R+2$,
with $c$ a small absolute constant. At a point
$z$ of the smaller disk with $abs(F(z))<=R+1$,
choose a lattice point $a$ within $eta$ of the
value. For nonconstant $F$ the function
$
                     frac(F(z+zeta)-a,eta)
$
on $abs(zeta)<1$ omits zero and one and has
modulus at most one at the center. Its derivative
there is bounded by an absolute constant, by
Montel's theorem. Indeed a sequence violating
this has a spherically convergent subsequence.
The bound at zero gives a finite limit there,
so convergence is locally Euclidean near zero
and Cauchy bounds the derivatives.

Thus $abs(F'(z))<=C eta$ while $abs(F(z))<=R+1$.
Integrate on straight segments starting at
the indicated point. Since their lengths are
at most four, no segment can leave this value
range for small enough $c$, and the triangle
inequality gives the asserted oscillation.
The statement applies after affine rescaling
of the source disk. In particular for $R=1$
and fixed $epsilon$ only a fixed number of
omissions are needed.

#pagebreak()
= Placing the marks

Choose $R=exp(C H)$ large enough that at
$norm(A_0)<=5/2$ all the coordinates of $Z$
have modulus at most $R$. For each coordinate
use page twelve with this $R$ and
$
                        epsilon=exp(-A_1)/(10n) .
$
Add the marks of page eleven at all grid
values. Then on any disk $D$ whose fourfold
enlargement misses all marks the covering splits
over $4D$, and every branch meeting the stated
region over $2D$ has oscillation at most
$exp(-A_1)$ there, using all coordinates together.

For the differences take every multiple $b$ of
$1/100$ from $1/2$ through $17$. Apply page
twelve with $R=1$, $epsilon=1/2$ to each function
$
                       e^(b P)(Z_j-tilde(Z)_j) .
$
Mark the corresponding differences at the grid
values multiplied by $e^(-b P)$. The total
exceptional set $Sigma$, including the initial
deletions, has cardinality at most $exp(C A_1)$,
independently of $P$. This follows from the
bounds on pages ten to twelve and $A_1>=A$.

Over a disk avoiding $Sigma$ as above, suppose
a pair has distance at most $e^(-a P)$ at one
point of $2D$, using either coordinate list
of page five. Round $a$ down to a grid exponent
$b$. Every scaled difference on the list is then
bounded by two throughout $2D$. Thus throughout
$2D$,
$
                  d<=2 sqrt(n+2) e^(-b P)
                         < e^(-(a-0.05)P) .
$
Here $P>=C A_1$ and we can use the same argument
through $a=16.5$. This gives the first assertion
of (6). Its stronger displayed form with $a+0.1$
in place of $a$ also gives the second by
contradiction.

#pagebreak()
= A stopped Whitney decomposition

Use a square grid in the $t$ plane of side
$l_0=exp(-A_1)/10$. Retain all closed squares
meeting $abs(t)<=3R_0$, with disjoint interiors.
Subdivide a retained square of side $l$ into
four equal squares if its center is within
$200l$ of $Sigma$, stopping in any event at
the first dyadic side
$
                     l_min<=exp(-T), quad T=1000 A^2 P .
$
For each final square take the disk $D$ about
its center of radius $4l$. Call it regular if
its center is farther than $200l$ from $Sigma$,
terminal otherwise. For a regular disk $4D$
misses $Sigma$. All terminal squares have side
$l_min$. If $Sigma$ is empty use just the original
squares.

The concentric thirds cover the initial squares,
and the radius bounds of page four follow
from $A<=P$ and $l_min>exp(-T)/2$. The initial number of squares is
at most $exp(C A_1)$. At any one level the
number subdivided is at most $C sharp Sigma$
by lattice packing. There are $O(1+T)$ levels,
so the total satisfies (5), taking $C$ large
enough in $P>=C A_1$.

To check overlap suppose two double disks meet
and the larger side $l$ exceeds the smaller
$l'$. The larger square is regular, while the
parent of the smaller one had to be subdivided.
The distance from the smaller center to $Sigma$
is therefore at most $402 l'$. The two centers
are within $8(l+l')$. Thus
$
                    200l<=402l'+8(l+l'),
$
so $l/l'<=2$ by dyadic spacing. At any point
there are at most two contributing levels, and
at most $17^2$ centers per level in a square of
side $16l$ at spacing $l$. Thus the double disks
have overlap at most $578$.

#pagebreak()
= Terminal fibers

Take a terminal disk and the cylinder of a
tested center projecting to $2D$. The whole
$2D$ lies inside its $t$ disk, since its
diameter is at most $16exp(-T)$ and the available
radius is at least $exp(-A)$.
Use the same rectangle in $y$ for all these
fibers, with the same strong branches.

Take any root in it over $t_1 in 2D$. At the
same $y$ over $t_2 in 2D$ the value of the
perturbed pair has norm at most
$
                        exp(C A-T) ,
$
by page three and the diameter. Here one can
use $C=10$ by enlarging the initial $A$.
The bound (5) of the #pair applied in the
second fiber gives a root there at distance at
most
$
                    exp((11A-T)/A) < exp(-60 P)
$
in $y$. This works in both directions, with
no assumption on the multiplicities of the
two roots. In particular if any one fiber is
empty then all are empty.

Otherwise, in the $y$ plane of two complex
coordinates take the union of open balls of
radius $exp(-50P)$ about all distinct roots
over the disk center. Every root over $2D$
in this rectangle has $y$ in that union. Use
its connected components to define the groups.
The root count in each component is constant
with multiplicity, since throughout $2D$
there are no roots on its boundary or on the
rectangle boundary. This follows from local
conservation of holomorphic degree, or by
isolating the finite fiber in small disjoint
balls and using compactness of the rectangle.
Each group is nonempty over the disk center.

#pagebreak()
= Diameter and scope

There are at most $A$ balls in the last union
by the local degree bound. A chain of overlapping
balls gives diameter at most $2A exp(-50P)$
in $y$ for each group. The $t$ diameter is at
most $16 exp(-T)$ and the map to the coordinates
of $Z$ in this chart has derivative at most
$exp(C H)$. Use the convexity of the cylinder
and $P>=C A_1$ to obtain the diameter
$exp(-40P)$ claimed on page five. This completes
the disk proof. The argument works unchanged
on any disk of radius $exp(-T)$ about the
projection of the tested center. It gives
matching with multiplicities to within
$exp(-40P)$ there by matching within the groups.

In particular the representative in a terminal
group can be fixed at the center of the disk.
A group can contain several roots with the same
projection. The proof used the finite-map
estimate on the *entire* rectangle, including
roots which do not themselves belong to (3).
If a tested point has other model roots within
$exp(-2P)$ over the same $t$ on the same local
strong branches, they belong to the rectangle
because its radii are at least $exp(-A)$.

== Dependence on the constants

The affine perturbation is fixed before the disk
construction. Its coefficients can be as small
as desired, at the cost $O(log U)$ in the
logarithm of the area bound. The disk count
uses the global degree and the size of a
coordinate grid at accuracy
of order $exp(-A_1)/n$. The much finer pair
tests use only finitely many additional values
per coordinate difference. At the last scale
the subdivision depth uses polynomial multiples
of $P$, with no cost for separating the critical
values of the perturbed curve.

There is no bound here on how far a zero of
the full Coulomb system follows one particular
model branch. Such a statement would require
a separate comparison with those equations.
