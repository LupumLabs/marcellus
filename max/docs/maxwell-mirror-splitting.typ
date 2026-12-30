#set document(title: "Sharp local splitting on a Coulomb mirror")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let mm = link("maxwell-mirror-motion.typ")[mirror motion]
#let mw = link("maxwell-mirror-wronskians.typ")[mirror Wronskians]
#let rt = link("maxwell-rational-tubes.typ")[rational tubes]
#let sh = link("maxwell-small-hessian.typ")[small Hessians]
#let ct = link("maxwell-contact.typ")[smooth curve construction]
#let dist = math.op("dist")
#let grad = math.nabla

= Sharp local splitting on a Coulomb mirror

Take $n=2N$ sites in three dimensions, reflected
in pairs across a plane and carrying opposite
strengths within each pair. Each equilibrium on
the mirror where the Hessian of the potential has
rank two lies on a smooth arc of equilibria.
We count isolated roots born near a single point
when the sites and strengths change.

On an arc of high projected degree, outside a
discrete set of points, the sharp local number is
$
                            4N-5 .
$
For sites in two fixed parallel planes at equal
distances from the mirror the sharp number is
$3N-1$ under a nonconcyclicity hypothesis.
With the sites fixed the number is $N-1$.
In each case the number is attained either by
simple real roots or as the complex multiplicity
of a single real root with Hessian of rank two.

We use the first variations of #mm. The relevant
Wronskian at the starting point certifies the
upper bound and lets us prescribe successive
Taylor coefficients independently.

== A limitation for rational approximation

We give examples with inverse polynomial margins
in which the remaining scalar equation on the
implicit graph is arbitrarily small, yet the
graph stays quantitatively far from rational arcs.
The conclusion holds simultaneously through an
exponential range of degrees. It already holds for
fixed sites in two planes.

These are paper results. They address the local
mechanism in #rt and #sh. The counts here are
linear, so the examples are compatible with the
exceptional *count* in the tube theorem.
Page twenty-four rules out the low-field tube
condition itself on the stated scales.

#pagebreak()
= Base array and allowed motions

Use a plane mirror or a sphere mirror as in #mm.
Thus the sites $p_i,p'_i$ are exchanged by
reflection in a plane or inversion in a sphere
$S$. Take $N>=4$. The $2N$ sites are distinct and finite.
Write
$
 norm(X-p'_i)=kappa_i norm(X-p_i) quad (X in S),
      quad q'_i=-kappa_i q_i, quad q_i!=0 ,
$
with $kappa_i>0$. No two whole pairs lie on a
line and no three whole pairs lie on a circle.
Write $V$ for the sum of the charges divided by
the distances. Use positive distances on the
real locus and local analytic continuations
of these branches.

On $S$ the potential vanishes. Consider a real
analytic arc of equilibria where the normal
derivative on $S$ has a simple zero, equivalently
the spatial Hessian has rank two. As in #mm
take its degree after adjoining $X dot X$, using
the irreducible complex projective closure.
Require degree greater than $10 000 N$.

Use any one of the following classes of nearby
real arrays, with the given number $K$.

+ *Free motion.* Allow arbitrary site and strength
  changes. Set $K=4N-4$.
+ *Two planes.* Take a plane mirror with sites
  on two fixed planes parallel to it, one on
  each side at the same distance. Suppose no
  nonzero polynomial $a(x^2+y^2)+b x+c y+d$
  vanishes on all the projected sites in
  orthonormal mirror coordinates. Keep each
  site in its plane and vary strengths freely.
  Set $K=3N$.
+ *Fixed sites.* Vary the strengths freely at
  the original sites. Set $K=N$.

For example four projected sites not on a line
or circle suffice in the second class.

#pagebreak()
= The local theorem

*Theorem 1.* Outside a discrete subset of the
base arc, each point has neighborhoods in space
and in the chosen class of arrays such that at
most
$
                           K-1                                 quad (1)
$
isolated critical points of the potential occur
in the spatial neighborhood for each array
in the parameter neighborhood. We count complex
zeros with their local multiplicities, on the
local sheets through the physical lifts.

In arbitrarily small neighborhoods of the point
and of the array one can attain (1) with $K-1$
distinct simple real roots. Alternatively one
can attain it with one real root of multiplicity
$K-1$ and Hessian of rank two.

We give the proof on pages four to eight.
The exceptional subset is the zero set of a
Wronskian on the base arc. At each point outside
this set the bound holds for *all* allowed small
motions, even motions tangent to exact families
of equilibrium arcs to very high order. The
neighborhoods can depend on the array and point.

This result gives no estimate of the number
of Wronskian zeros. The #mw give methods of
controlling totals on larger sets with additional
tests. The local proof below also gives a lower bound
from any subfamily of first variations whose
derivatives have nonzero Wronskian at the point.

Theorem 2 on pages nine and ten gives simultaneous
examples for all three classes. The initial
sites occupy two parallel planes separated by
a fixed positive distance. The equilibrium
points lie away from both planes.
The upper bound holds there on quantitative scales,
as shown on pages twenty-two and twenty-three.

#pagebreak()
= Independent first variations

Write $r_i=norm(X-p_i)$ on the arc. The rigidity
lemma on page five of #mm gives the following
description of the first variations of $V$,
restricted to this arc. They can be written as
$
                      sum_i c_i M_i/r_i^3 ,
$
with $c_i!=0$ fixed for each pair. The $M_i$ are
linear forms in the homogeneous coordinates
$[1:X:X dot X]$ on the mirror, modulo the defining
linear form of the mirror. This space of forms
has dimension four. Varying the primed member
alone, with its strength, realizes all four
coordinates bijectively for each $i$, as on
page nine of #mm. The expression is constant
along the arc only if *all* $M_i$ are the same.
In that case it is zero there.

For free motion take just the variations of
the primed members other than the first.
Since $M_1=0$ there is no kernel modulo constants.
For fixed sites vary the primed strengths. Then
$M_i$ is proportional to the squared distance
form of the corresponding site on the mirror.
For different $i$ these forms are nonproportional
by the incidence discussion on page four of #mm.
So again the only common form is zero, which
requires every strength change to vanish.

For two planes put the mirror at $z=0$ and
the sites at $(a_i,b_i,plus.minus h)$ where $h>0$.
Set
$
        Q_(i)(x,y)=(x-a_i)^2+(y-b_i)^2+h^2 .
$
The primed horizontal motions and strength change
give the three independent forms
$Q_i,x-a_i,y-b_i$ at each label, up to nonzero
scalar factors. This follows directly by
differentiating the potential.

#pagebreak()
= The Wronskian and the parameter coordinates

A common form in the two-plane case is
$
           M=a(x^2+y^2)+b x+c y+d .
$
Its coefficient on each $Q_i$ must be $a$, so
$M(a_i,b_i)=a h^2$ for all $i$. The projection
hypothesis applied to $M-a h^2$ gives $M=0$.
Thus in each class we have specified exactly $K$
variations independent modulo constants.

In any regular analytic parameter $t$ on the
arc, take the Wronskian of the $K$ derivatives
of the restricted variations. It is not identically
zero. Indeed for independent analytic germs
one can pass by constant linear operations to
a basis with distinct first orders. The leading
Wronskian coefficient is then a nonzero multiple
of a Vandermonde. Independence on any subarc
follows by analytic continuation. A regular
change of parameter preserves nonvanishing
at each point, by the triangular chain rule.
This proves discreteness of the exceptional set.

Use the indicated variations as parameter
coordinates $v in RR^K$ measuring deviation from
a comparison array, and let $s$ denote the
remaining coordinates. The comparison array
has $v=0$ with the same $s$.

+ For two planes keep the unprimed sites and
  strengths and generate the primed members by
  reflection and cancellation. Use actual minus
  comparison for the primed planar coordinates
  and strengths.
+ For fixed sites do the same with only strength
  changes, using the original mirror.
+ For free motion fix the unprimed data and
  the entire first pair of the nearby array.
  As in (9) of #mm these determine a nearby
  mirror and hence the remaining comparison
  members. Take differences in the remaining
  primed data.

#pagebreak()
= A scalar analytic equation

These coordinates are smooth near the array.
For the free case the new mirror is determined
by the ratio of distances to the first pair
being the negative ratio of the corresponding
strengths, in the same order. The formula of #mm
extends across the plane case. Thus the comparison
depends only on $s$, and at fixed $s$ the
coordinates $v$ are ordinary translations.

Fix a point with nonzero Wronskian. Use local
linear coordinates $(t,z)$, now with $z$ a pair
of transverse coordinates, centered at the point
and with the two by two Hessian block in $z$
invertible. Such a block exists by real symmetry
and rank two. The coordinate $t$ is a regular
parameter along the arc since a tangent with
zero $t$ component would violate invertibility.

Use $V(t,z;s,v)$ for the nearby potential. The
equations $partial_z V=0$ give an analytic graph
$z=z(t;s,v)$ over a common complex disk, by the
implicit function theorem. Put
$
    f(t;s,v)=frac(dif,dif t) V(t,z(t;s,v);s,v) .                 quad (2)
$
The graph is unique in a neighborhood, and (2)
equals the partial derivative in $t$ evaluated on
the graph. It vanishes identically for every
nearby comparison array. Indeed the simple
normal zero persists on the varying mirror and
gives an arc in the graph, as on page eleven
of #mm. We may shrink the neighborhoods throughout.

At the original $s=s_0,v=0$, the first derivatives
of $f$ in $v$ are precisely the $K$ functions
used for the Wronskian. Differentiating the
potential on the graph omits the derivative of
its transverse coordinates by stationarity.
One then differentiates in $t$.

#pagebreak()
= The upper bound

At the chosen point the linear map
$
   v mapsto ([t^j] partial_v f(t;s_0,0) v)_(0<=j<K)
$
is invertible, by the Wronskian after division
of rows by factorials. Hence for a real unit
vector $w$ the holomorphic function
$
                    partial_v f(t;s_0,0) w
$
is nonzero as a germ and has order at most $K-1$.

If the upper bound fails, choose arrays tending
to the base with more than $K-1$ isolated zeros
counted with multiplicity in shrinking complex
neighborhoods of the point. On the graph each
isolated zero is a zero of (2) with the same order,
since the transverse equations complete $t$
to regular coordinates. In particular $v!=0$ on the sequence.

Pass to a subsequence with $v/norm(v)->w$.
Dividing (2) by $norm(v)$ gives locally uniform
convergence to the displayed function, by
integrating the $v$ derivative from $(s,0)$ to
$(s,v)$. The term at $(s,0)$ is zero for every
$s$. On a small circle about zero on which
the limiting function has no zero and enclosing
only its possible zero at the origin, Rouché
gives at most $K-1$ zeros inside. This contradicts
the choice of the sequence.

The argument uses the deviation from the
comparison even when the change in $s$ is much
larger. At an exceptional point the same proof
would give the maximum order of a nonzero
derivative combination there. Such a maximum
is finite by finite dimension and independence,
but the proof has supplied no uniform estimate
of it at the exceptional points.

#pagebreak()
= Attaining both counts

Keep $s=s_0$. The inverse function theorem applied
to the first $K$ Taylor coefficients of (2) lets
us prescribe any sufficiently small real list
$u=(u_0,...,u_(K-1))$. Uniformly on a smaller disk
we have
$
        f(t;s_0,v(u))=sum_(j=0)^(K-1) u_j t^j
                               +O(norm(u) abs(t)^K) .          quad (3)
$
Indeed $norm(v(u))=O(norm(u))$, the function
on the original disk is $O(norm(v))$ by the
integral used on page seven, and we can apply
Cauchy's estimate to the tail. All constants
here may depend on the chosen array and point.

For the single root use the coefficients of
$lambda t^(K-1)$ with arbitrarily small nonzero
real $lambda$. The root is at $t=0$, possibly
with a small transverse displacement. The order
is exactly $K-1$. Since the transverse Hessian
block is invertible and the reduced equation
has zero derivative there, the full Hessian
has rank two, using $K>=4$.

For the split case fix distinct real numbers
$xi_1,...,xi_(K-1)$ in $(-1,1)$ and use the
coefficients of
$
             lambda product_(j=1)^(K-1)(t-epsilon xi_j).
$
Take $0<epsilon<1$. In (3) put $t=epsilon x$
and divide by $lambda epsilon^(K-1)$. On bounded
$x$ disks the error is $O(epsilon)$ uniformly
for small $lambda$. The simple real roots persist,
one in each of disjoint small disks about the $xi_j$,
by Rouché and conjugation symmetry. They are simple
zeros of the full system. This proves Theorem 1.

#pagebreak()
= Simultaneous examples with uniform margins

Hereafter $X=(x,y,z)$ and the two fixed planes
are $z=plus.minus 1/2$. Write $F=-grad V$, with
components $F_x,F_y,F_z$.
A degree-$d$ rational arc has the meaning in
#rt, with each of the three coordinate degrees
at most $d$ and no poles on the compact
parameter interval.

*Theorem 2.* There are absolute $C>=1,r_0>0$
such that for every sufficiently large $N$ there
is a base array on the two planes, with $n=2N$
and a mirror arc through the origin, having
the following properties.

For each of the three classes in Theorem 1,
for every $eta>0$, one can make an arbitrarily
small change in that class and realize either
alternative of Theorem 1 arbitrarily near zero.
All the indicated roots in the chosen alternative
obey the graph conditions on page ten,
simultaneously for this $eta$. The base array
has rational sites and strengths with $O(n)$
bits per numerator and denominator. We make
no such claim for the changes.

At the base array and after the changes, all
sites are in the unit ball and
$
                   n^(-C)<=abs(q)<=1
$
for each strength $q$. Pair distances and
triangle double areas are at least $n^(-C)$.
Among any five columns
$
                 (1,p,p dot p)
$
of lifted sites some four by four minor has
modulus at least $n^(-C)$. Each indicated root
has distance to every site and second singular
value of $D F$ at least $1/C$. These last two
bounds hold also at the base point.

#pagebreak()
= Scalar flatness and rational distance

At each indicated root $X_0=(x_0,y_0,z_0)$
the unique largest absolute two by two minor of
$D F$ uses rows and columns $y,z$. The graph
of the two equations $F_y=F_z=0$ has form
$
                Gamma(t)=(x_0+t,Y(t),Z(t)), quad
                Gamma(0)=X_0 .
$
It is holomorphic through $abs(t)<=128 r_0$
with an absolute size bound. Its remaining
scalar satisfies
$
               sup_(abs(t)<=128r_0) abs(F_(x)(Gamma(t)))<eta .
$
Nevertheless, for every $0<r<=r_0$ and integer
$1<=d<=2^(N-5)$, put $J_d=binom(4d+2,2)$.
For every degree-$d$ rational arc $A$,
$
    sup_(t in [-r,r]) dist(Gamma(t),A)
           >=exp(-(n d)^C) r^(J_d-1) .                       quad (4)
$
In particular this lower bound holds for the
Hausdorff distance. The same lower bound applies
to any set whose projection to $x,y$ lies on a
nonzero polynomial of degree at most $4d$.

One can take $eta$ smaller than any prescribed
positive function of $n$. Thus very small scalar
values alone cannot generally force a rational
approximation at a logarithmic precision beyond
the cost in (4). The solitary root has
exact order $K-1$ in the scalar equation, proportional
to the number of sites. We do not exclude implications from
orders growing faster than that, or bounds on
the number of exceptional graphs.

We prove the assertion by choosing the base
array first. The changes can then be as small
as necessary for each fixed $n$, without any
additional condition on $r$.

#pagebreak()
= Parameters of a mirror through zero

Place the sites at $(a_i,b_i,plus.minus h)$ with
$h=1/2$ and strengths $c_i,-c_i$ in that order.
On the mirror set
$
      Q_(i)(x,y)=(x-a_i)^2+(y-b_i)^2+h^2 ,
      quad H=sum_i c_i Q_i^(-3/2) .
$
Thus $V_z=H$ there, since $2h=1$. Write
$R_i=sqrt(Q_(i)(0,0))$. Use independent real
coordinates $s_i,t_i$ with $s_i^2+t_i^2<1$,
writing
$
     (a_i,b_i,R_i)=frac(h,1-s_i^2-t_i^2)
                   (2s_i,2t_i,1+s_i^2+t_i^2).
$
These parametrize the entire projection plane,
since $s_i=a_i/(R_i+h)$ and $t_i=b_i/(R_i+h)$.
All expressions are rational. Choose all $c_i$
except $c_2$ independently and set
$
               c_2=-R_2^3 sum_(i!=2)c_i/R_i^3 .
$
Then $H(0,0)=0$.

Where $H_(y)(0,0)!=0$ write the mirror graph
as $y=g(x)$ through zero, with positive radicals.
Its Taylor coefficients are rational functions
of the independent coordinates by implicit
differentiation. We need two sorts of square
matrices to be invertible.

+ For $e=4d$ at every degree of page ten, use
  the coefficients of $x^j$ for $0<=j<J_d$
  of the functions
  $
                   x^p g(x)^q, quad p+q<=e .                 quad (5)
  $
+ In each motion class use the matrix on
  page seven with $t=x$. Both sorts of matrices
  use the base array.

#pagebreak()
= High degree by sign continuation

We show existence over the reals before imposing
bit bounds. The following is a version of the
argument on page five of the #ct. First allow
the origin to move along the graph. Start with
$a_1=a_2=0$, $b_1=-b_2=b>0$, and
$c_1=1,c_2=-1$, all other strengths zero. Then
$y=0$ solves $H=0$ and
$
         H_(y)(x,0)=Lambda(x)=6 b (x^2+b^2+h^2)^(-5/2).
$
Give the remaining labels strengths
$epsilon w_i$, with projected positions so
that the quadratics $Q_(i)(x,0)$ for $i>=3$ and
$Q_(1)(x,0)$ are all distinct. They are monic with
simple nonreal roots, hence their root sets
are disjoint. Choose nonzero real $w_i$ so the
$2^(N-2)$ signed sums of $w_i/R_i^3$ for $i>=3$
are distinct, by avoiding finitely many proper
hyperplanes.

The derivative of the graph in $epsilon$ at zero is
$
                k(x)=-frac(1,Lambda(x))
                    sum_(i>=3) w_i Q_(i)(x,0)^(-3/2) .
$
It satisfies no nonzero polynomial relation in
$x,k$ of total degree at most $e_*=4 dot 2^(N-5)$.
For if it did, divide out the largest common
power of $x$ in the polynomial. Continue around
one root of each selected quadratic, avoiding all
others, then return to zero. This realizes every
change of sign for $i>=3$ independently, with
$Lambda$ unchanged. The nonzero specialization
at $x=0$ would have at least $2^(N-2)>e_*$
distinct roots, a contradiction.

#pagebreak()
= Choosing a common center

The monomials in $x,k$ through degree $e_*$
are therefore independent on every small real
interval. Their evaluation vectors span the
full space, so a square matrix of values at
a finite list of points is invertible. With
$g_epsilon$ the graph just varied, $g_epsilon/epsilon$
tends to $k$ there. Thus the corresponding
monomials in $x,g_epsilon$ stay independent
for sufficiently small nonzero $epsilon$, by
rescaling columns. This condition persists
under small perturbations. We can require
distinct projected sites, four not on a line
or circle, and no three collinear, keeping the
plane reflection and nonzero strengths.

Take $N$ sufficiently large that $e_*>10 000 N$.
The projected degree in Theorem 1 is then above
its threshold. Indeed projection of an
algebraic curve to the coordinate plane cannot
increase degree, by cutting with a generic
line. A lower degree would give a forbidden
plane polynomial. The graph here is algebraic
as a germ since the radicals are algebraic
and the defining function has nonzero
$y$ derivative. The incidence assumptions
of Theorem 1 hold since two whole pairs are
not collinear and three whole pairs do not
lie in a plane.

Use the three Wronskians on page five together
with the ordinary Wronskians in (5). Every one
is nonzero as an analytic germ, so one can choose
a point avoiding their zeros simultaneously.
Translate the plane coordinates to use that
point as origin. This preserves the ranks for
(5) by the invertible translation on polynomials
of each degree. The first variation ranks are
unchanged, as are the radical signs.
The resulting data belong
to the parametrization on page eleven. In
particular none of the required determinants
is the zero rational function.

#pagebreak()
= Degrees of the coefficient tests

We record the size estimates because a high
determinant rank without a lower bound would
give less control of approximation. Use the
independent variables on page eleven, and
denote by $P_0$ a common nonzero polynomial
denominator of their basic rational expressions
and of $frac(1,H_(y)(0,0))$. It can have degree polynomial
in $n$ and integer coefficients with polynomially
many bits, and can be taken nonvanishing wherever
the parametrization is used with $H_y!=0$.
Indeed only sums of $O(n)$ terms of bounded degree,
the substitution for $c_2$, and finitely many
more rational operations on those sums are
needed. Include $1/R_i$ among the expressions.

For clarity, at Taylor order $j$ in $x,y$,
coefficients of
$
                 H, quad Q_i^(-1/2), quad Q_i^(-3/2)
$
have denominators dividing $P_0^(C(j+1))$,
after enlarging $P_0$ by fixed integer factors.
Their numerators have degree at most
$(j+1)n^C$. Use the binomial series in
$(Q_i-R_i^2)/R_i^2$. Its rational binomial
coefficients for these powers have denominators
dividing $4^l$ in order $l$, by the central
binomial formula. At most $j$ factors occur.

To substitute the graph, write the equation as
$
             y=Psi(x,y)=y-frac(H(x,y),H_(y)(0,0)).
$
The constant and pure linear term in $y$ vanish.
For a coefficient of $x^j$ in $g$ with $j>=1$,
iterate the coefficient recursion. Each term
is a product of coefficients of $Psi$ indexed
by a rooted ordered tree. A node for $x^p y^q$
has $q$ children, and the sum of the $p$ is $j$.

#pagebreak()
= Controlling denominators and degrees

Every node with zero or one child has $p>=1$.
There are at most $j$ such nodes, and the
number with at least two children is less than
the number of leaves. Hence the total size is
at most $2j$ and the sum of the $q$ is less
than $2j$. The estimates on page fourteen give
the same bounds with a larger $C$ for the
coefficients of $g$. Indeed all products use
the common denominator raised to powers $O(j)$.
The number of terms does not affect the
denominator or degree estimate.

The same reasoning applies after substitution
in the distance powers, or in (5). A coefficient
of order $j$ uses total orders $O(j+1)$ before
and after substitution, as follows by expanding
the outer series first. For first variations of
the potential one needs only the distance
powers times constants or linear polynomials
in $x,y$, with the basic rational coefficients.
One derivative costs one extra order.

Thus each required matrix through order $J$
has a common polynomial denominator dividing
$P_0^(C(J+1))$ and numerator degrees at most
$(J+1)n^C$. The determinant numerator has
degree at most $(n(J+1))^C$. Here and below
absolute constants in powers can increase.

Taking the product of all determinant
numerators, with $J<=max(4N,J_(2^(N-5)))$,
still gives degree at most $2^(C n)$.
The product is nonzero by page thirteen.
This last statement is over the independent
real coordinates. It will let us impose all
these conditions in a small box chosen just
for the geometric estimates.

#pagebreak()
= A box for the geometric margins

Keep the projection coordinates bounded by
$1/2$ in Euclidean norm. Take the first two
close to $(0,1/4),(0,-1/4)$ respectively,
in sufficiently small fixed open boxes inside
this disk. Use small fixed open boxes for all
other projections as well, with no need for
disjointness. We can work in rational boxes
in $s_i,t_i$ with those properties and with
$1-s_i^2-t_i^2$ uniformly positive.

Take $c_1$ near $1/4$ and all free $c_i$ for
$i>=3$ in $(n^(-2),2n^(-2))$. Then $c_2$ is
close to $-1/4$ by its formula and the total
of all absolute strengths is bounded by an
absolute constant. For large $N$ the points
in the boxes have
$
             H_(y)(0,0)>=c_*, quad
             abs(H_(x)(0,0))<= frac(H_(y)(0,0),4)                      quad (6)
$
with $c_*>0$ absolute. Indeed this holds at the
indicated first positions with the remaining
strengths zero and it persists by uniform bounds
on the individual first derivatives per unit
strength.

Choose a preliminary rational point of these
boxes with $O(log n)$ bits, keeping a fixed
fraction of the widths as clearance. Require
distinct projections, no three collinear, and
no four on a circle. For each forbidden equality
use a nonzero polynomial after clearing the
coordinate denominators, of bounded degree.
The product has polynomial degree. A grid with
more choices per coordinate than this degree
suffices, since successive univariate interpolation
precludes identical vanishing on the grid.

#pagebreak()
= Making both choices at once

At the preliminary point the separation and
incidence requirements on page nine hold with
inverse polynomial margins. Indeed no three
sites are collinear, and in any five at least
three lie in one of the two planes. If there
is a site in the other plane, those three and
the additional site are affinely independent.
If all are in one plane then four lifted sites
are independent by nonconcyclicity. Each nonzero
minor of these fixed sizes, and each nonzero
coordinate used for a distance or cross product,
has the desired lower bound by rationality with
$O(log n)$ bits.

All these bounds persist with a fixed loss
on a box of inverse polynomial widths about
the preliminary point. This uses only first
derivative bounds on the basic rational data
and fixed-size minors in the original boxes.
Take a finer rational grid in that smaller box,
with more than $2^(C n)$ choices per coordinate
for the exponent on page fifteen. By the same
interpolation argument all required determinant
numerators can now be made nonzero at once.

One precision detail concerns $c_2$, since it
is a sum of many rational terms. The independent
entries and the resulting site coordinates need
only $O(n)$ bits, and the *dependent strength*
$c_2$ by the displayed sum on page eleven has
the a priori bound $O(n^2)$ bits. To obtain
$O(n)$ bits for every strength, use the following
equivalent final grid.

Keep the fine site positions just chosen.
Replace the free strength parameters by
$w_i=c_i/R_i^3$ for $i!=2$, a diagonal change
by fixed nonzero rational factors with bounded
values and inverses. Then $w_2=-sum_(i!=2)w_i$.
Use a common denominator of $O(n)$ bits on the
new grid. The detailed argument follows.

#pagebreak()
= Bit size and a jet lower bound

For the fixed sites the determinant product
numerator remains nonzero as a polynomial in
the strengths since it was nonzero at our fine
point. After the diagonal change it has the
same degree bound. In each free $w_i$ interval
induced by the small box, take more than this
many rational points with a common power of two
as denominator. This costs $O(n)$ bits since
the widths are at least inverse polynomial.
The sum defining $w_2$ costs only $O(log n)$
additional bits, and multiplication by $R_i^3$
now gives the claimed bits for every strength.
Choose a point avoiding the product zero set.
As on page thirteen, (5) at the largest degree
forces the required degree. The other three
matrices give the nonvanishing Wronskians of Theorem 1.

For any individual $d$ in the range of page ten,
all entries of (5) have a common integer denominator
of at most $(n d)^C$ bits, by pages fourteen
and fifteen. Indeed at rational arguments of
$O(n)$ bits the fixed $P_0$ has numerator and
denominator of polynomial bit size. To clear
the polynomial numerators as well, take a
common multiple of the input denominators
and raise it to the stated degree bound. The
integer denominator estimate follows. Hence
the nonzero determinant in (5) has modulus at
least $exp(-(n d)^C)$.

All entries are also bounded by $exp((n d)^C)$.
For example use the implicit function theorem
and Cauchy on a fixed disk, possible by (6)
and the absolute bounds on heights and the sum
of the strength moduli. By cofactors, any
polynomial $P(x,y)$ of degree at most $4d$,
normalized to maximum coefficient modulus one,
therefore satisfies
$
      max_(0<=j<J_d) abs([x^j] P(x,g(x)))
                                       >=exp(-(n d)^C).       quad (7)
$
Only a polynomial in the individual $d$ appears
in this exponent despite the grid choice through
exponentially large degree.

#pagebreak()
= Stability under the splittings

At the origin the base Hessian is
$
        mat(0,0,H_x;0,0,H_y;H_x,H_y,0).
$
This follows from oddness of $V$ in $z$ and
$V_z=H$ on the mirror. Thus (6) gives the unique
largest minor asserted on page ten and a fixed
lower bound on the second singular value. The
inverse of the $y,z$ block has bounded norm.

For all sufficiently small changes there are
uniform bounds for the potential and its first
three derivatives on a fixed complex ball
about the origin. Indeed the sites are a fixed
distance away, the squared distances have
positive real parts bounded below on that ball,
we take principal square roots and the sum of
strength moduli stays bounded.
The allowable size of a change can depend on
$n$. Solving $F_y=F_z=0$ gives a holomorphic
graph over a fixed smaller disk with uniform
bounds and uniqueness in a fixed box. For
example multiply by the inverse of the original
transverse derivative and contract on a small
transverse ball where the resulting derivative
differs from identity by at most $1/2$.
Take the longitudinal radius and perturbation
sufficiently small for the value at the
transverse center to be less than half the
transverse radius.

Choose $r_0>0$ absolutely small so the graph
covers $abs(x)<=256r_0$. On the base graph
$(x,g(x),0)$ the remaining component $F_x$ is
identically zero. Hence for roots close to zero the graphs
recentered as on page ten have the required
small scalar on $abs(t)<=128 r_0$ by continuity.
The minor and geometric bounds persist by
taking the changes sufficiently small. We
apply page eight within these neighborhoods.

#pagebreak()
= A lower bound on each real interval

By further restricting the changes and root
positions, (7) holds with a factor $1/2$ on
the right for
$
                      f(t)=P(x_0+t,Y(t)).
$
Indeed the matrices of coefficients vary
continuously by holomorphic continuation on
the common disk. There are only finitely many
$d$ for the chosen $n$. This step is uniform
over all normalized $P$ and requires no choice
of the final interval radius $r$.

Put $J=J_d$. The supremum of $f$ on the disk
of radius $R=64r_0<=1$ is at most $exp((n d)^C)$
by the coordinate bounds. Choose $A>=1$ of size
at most $(n d)^(C')$ so the Taylor polynomial
$T$ of order $J-1$ has some coefficient of
modulus at least $e^(-A)$ and
$
             abs(f-T)<=e^A l^J quad (abs(t)<=l<=r_0).
$
For the tail use the geometric series with
Cauchy's bound, absorbing $2R^(-J)$ into $e^A$.

On $[-l,l]$ one has
$
     sup abs(T)>=e^(-A) l^(J-1)/B, quad B=(4J)^(2J).
$
Indeed interpolate $T(l t)$ on $J$ equally
spaced points of $[-1,1]$. Each Lagrange
polynomial has coefficient sum in absolute value
at most $2^(J-1) J^(J-1)$ by the spacing, and
the scaled coefficient has modulus at least
$e^(-A) l^(J-1)$. Take $l=r e^(-2A)/(2B)$.
The tail is then at most half the last lower
bound. Since $J=O(d^2)$, it follows that
$
           sup_([-r,r]) abs(f)>=exp(-(n d)^C) r^(J-1)
$
after increasing the absolute exponent.

#pagebreak()
= The rational approximation cost

For any rational arc as on page nine, its first
two coordinates lie on a nonzero polynomial
of degree at most $4d$. Indeed substitute the
coordinates in all the monomials of (5), now in
two independent variables. After multiplying
by the product of the two denominators each
raised to $4d$, the results are univariate
polynomials of degree at most $8d^2$. But
$
                     J_d=8d^2+6d+1>8d^2+1.
$
A linear dependence gives the desired polynomial.
This argument does not constrain the coefficients
of the approximant, its speed or any complex
poles of the parametrization.

Normalize this polynomial as in (7). On the
unit neighborhood of the projection of the
real graph its first derivatives are bounded
by $exp((n d)^C)$ directly from the monomials.
If the left side of (4) is less than $1/2$,
comparison to a nearest point of the arc gives
$
   abs(f(t))<=exp((n d)^C) dist(Gamma(t),A)
                       quad (-r<=t<=r).
$
The same inequality follows for any set in the
polynomial zero condition by taking an infimum.
Page twenty gives (4) with a larger absolute
exponent. For a larger distance the result holds
already, by $r_0<=1$. This finishes Theorem 2.

Thus even for two fixed planes a rational tube
at arbitrarily deep precision cannot be deduced
point by point from the small scalar and the
geometric bounds. In these examples the local
count is instead controlled by the first
variation on the limiting mirror. The argument
does not show that every very flat critical
graph must be near a mirror or another family
with a bounded local count.

#pagebreak()
= Quantitative neighborhoods

*Corollary.* For the base arrays constructed in
Theorem 2, the upper bounds of Theorem 1 hold
on balls about the origin and the original array
both of radius $exp(-n^C)$ for an absolute $C$,
using Euclidean distance. This concerns all
allowed motions in each class, independently
of the smallness requested on page ten.

Indeed the matrix on page seven for each class
has entries with a common integer denominator
of polynomial bit length, by the same proof as
for (7) with $J=K$. Its entries are bounded by
$exp(n^C)$ by Cauchy on the disk of page nineteen
applied to the explicit first variations. Thus for
each real unit vector $w$ some Taylor coefficient
of $partial_v f(t;s_0,0) w$ of order less than $K$
has modulus at least $exp(-n^C)$ by cofactors.

We give details of uniformity in the comparison.
For free motion use (9) of #mm and its reflection
formula on page three. The first charges have
absolute value bounded below and the first sites
have unit separation. Hence the defining form of
the nearby mirror can be chosen with bounded
coefficients and negative square bounded away
from zero, using the original plane equation
$z=0$. The reflected null vector before division
has first coordinate one at the base array,
and this remains close to one. Its inverse square
root gives the distance ratio, using the positive branch
near one. Thus each comparison coordinate is
real analytic with uniformly bounded derivatives
of the first two orders on a fixed small box.
Indeed the formulas involve boundedly many inputs
in compact sets with these denominator margins.
The other classes have linear comparisons.

#pagebreak()
= Excluding a cluster of size $K$

Consequently the coordinates $(s,v)$ and their
inverse have polynomial first and second
derivative bounds, allowing for the number of
entries. On a ball of inverse polynomial radius
around $(s_0,0)$, the graph and scalar (2) are
real analytic in these parameters on a common
fixed complex $t$ disk, with polynomial bounds
on two parameter derivatives. Use page nineteen,
taking each charge change at most $1/n$ to
control the sum of moduli. For the derivatives,
differentiate the implicit equations twice,
using the bounded transverse inverse and the
bounds on the potential derivatives there.
The identity $f(t;s,0)=0$ holds throughout this
parameter ball by real analytic continuation
from page six.

For $v!=0$, divide by $norm(v)$ as on page seven.
The resulting function $L$ is bounded by $n^C$
on the disk and differs from the variation for
$w=v/norm(v)$ by at most
$
                  n^C (norm(s-s_0)+norm(v)).
$
By Cauchy and page twenty-two, for sufficiently
large absolute $B$ the ball of arrays of radius
$exp(-n^B)$ therefore gives some coefficient
of $L$ below order $K$ of modulus at least
$exp(-n^C)$, increasing $C$ if necessary.

If $K$ zeros lie in $abs(t)<=rho$ with orders
counted, divide by the monic product of their
linear factors. For $rho$ less than half a
fixed interior disk radius, the quotient is
bounded by $n^C C^K$ there by the maximum
principle. Its coefficients through order $K$
obey the same bound with larger $C$. The product
has coefficients below order $K$ bounded by
$2^K rho$ for $rho<1$, so those of $L$ are
bounded by $n^C C^K rho$. This is impossible
for $rho=exp(-n^B)$ with sufficiently large $B$.
For $v=0$ there are no isolated zeros. The
regular transverse equations give the corollary.

#pagebreak()
= Excluding low-field tubes directly

*Corollary.* With the examples and indicated
roots of Theorem 2, take $r,d$ as on page ten.
For every degree-$d$ rational arc $A$ disjoint
from the sites, of diameter at least $r$, one has
$
    max(dist(X_0,A),sup_A norm(F))>=exp(-(n d)^C) r^(J_d-1) .
$
This addresses the tube condition itself in #rt.
No control of the speed on the arc is needed.

Indeed (4) holds also on either $[0,r]$ or
$[-r,0]$ alone. On page twenty interpolate on
$[0,1]$ or $[-1,0]$ instead, retaining the bound
there since the spacing is at least $1/J$.
Put $tau$ equal to the maximum on the left.
It suffices to treat $tau<=c r$ for a sufficiently
small absolute $c>0$. Start at a point of the arc
within $tau$ of $X_0$ and follow it to its first
exit at distance $r/2$ from $X_0$. This is possible
by the diameter and continuity.

Take $r_0$ smaller if necessary so the entire
segment just followed lies in the contraction
box of page nineteen. At every point $P$ of this
segment put $t=x(P)-x_0$. Then
$
            norm(P-Gamma(t))<=C tau .
$
Indeed the residual of the transverse fixed point
equations is at most $C tau$ and the contraction
constant is at most one half. On this interval
$Gamma$ has bounded derivative by Cauchy. Thus
at the exit $abs(t)>=c' r$ for an absolute $c'>c$.
By continuity the projection covers all of
$[tau,c' r]$ up to sign. For the missing initial
interval of length $tau$ compare to the starting
point using the same derivative bound. This puts
a one-sided graph segment of length $c' r$ in
the $C tau$ neighborhood of $A$. The one-sided
form of (4) proves the corollary, absorbing
the factor $(c')^(J_d-1)$ in the exponent.
