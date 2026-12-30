#set document(title: "Counting vanishing Coulomb Hessians and nearby equilibria")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let an = link("maxwell-annulus.typ")[annulus argument]
#let lc = link("maxwell-logarithmic-contacts.typ")[logarithmic contact argument]
#let cc = link("maxwell-contact-classification.typ")[contact classification]
#let rt = link("maxwell-rational-tubes.typ")[rational tubes]
#let PP = math.bb("P")
#let av = math.op("Avg")
#let ord = math.op("ord")
#let rank = math.op("rank")
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")
#let grad = math.nabla

= How often can the entire Hessian vanish?

Take $n>=1$ distinct real sites $p_i$ in three dimensions
and nonzero signed real charges $q_i$. Put
$
   V(x)=sum_i frac(q_i,norm(x-p_i)), quad F= -grad V,
                     quad T=D^2 V .
$
Count all off-site points where the full Hessian $T$
vanishes. They need not be equilibria. At an equilibrium
this is the rank-zero case for $D F$.

*Finiteness.* If no three sites are collinear and no six
concyclic, the complex lifted set $T=0$ is finite, allowing
all choices of nonzero square roots of the squared distances.
The same holds for nonzero complex charges.

*Counting theorem.* Normalize by similarity and common
rescaling so that $norm(p_i)<=1$ and
$exp(-L)<=abs(q_i)<=1$ with $L>=1$. Suppose pair distances
and triangle double areas are at least $exp(-L)$. In every
five columns
$
                  (1,p_i,p_i dot p_i)
$
require some four by four minor of modulus at least
$exp(-L)$. Then
$
          sum_(x : T(x)=0) (ord_x T)^3
               <= exp(C n^(2/3) (L+log n)).                   quad (1)
$
Here the sum is on the physical real sheet, using positive
distances. The order is the minimum Taylor order among the
matrix entries. The constant is absolute.

In particular (1) is subexponential for $L=o(n^(1/3))$.
There is no arithmetic height condition, or any test of
the charges against four-site resonances. Arbitrarily close
and exact concyclic quartets are allowed.

#pagebreak()
= Better orders and local births

One may replace $n^(2/3)$ in (1) by $kappa>=1$ whenever
there is a cyclic order of the sites with at most $kappa$
edges crossing each range
$
    {i : abs((x-p_i) dot (x-p_i))<=s},
                 quad x in CC^3, quad s>=0 .                 quad (2)
$
Each crossing has one endpoint in the range. The dot
product is bilinear. By page four of the #an such an
order exists with $kappa=O(n^(2/3))$, adding the closing
edge. On boundedly many rationally parametrized curves
of bounded degree $kappa$ is bounded. Order the sites on
each parameter line and concatenate. After squaring and
clearing denominators each range uses one polynomial
inequality of bounded degree on that line. Thus we have
a polynomial count on such carriers if $L=O(log n)$.

Here is a local consequence for *arbitrary perturbations*
of the charges and sites. At a rank-zero equilibrium
let $k>=2$ be the order of the field and write
$
    V(x+y)=V(x)+P_(k+1)(y)+P_(k+2)(y)+dots
$
with homogeneous terms. Keep points where $P_(k+2)$ is
nonzero at every complex projective singularity of
$P_(k+1)=0$. This includes smooth tangent curves. Near
all the kept points together, sufficiently small
perturbations have at most the bound in (1), with the
same crossing improvement and adjusted constant, for
*all* equilibria in those neighborhoods. The neighborhoods
are array dependent. We give a more general criterion
including later homogeneous corrections at the end.

These are paper proofs. The local result complements the
rank-two analysis in #cc and #rt. It does not cover all
rank-zero germs, or roots that only have small Hessian.

#pagebreak()
= Why take a projection?

For a complex lift write
$
 d_i=x-p_i, quad Q_i=d_i dot d_i=r_i^2!=0, \
 S(v)=v v^top-frac(v dot v,3) I, quad
           T=3 sum_i frac(q_i S(d_i),r_i^5).
$
Use the five-dimensional space $E$ of symmetric trace-free
three by three complex matrices. All norms in complex
coordinates are Hermitian. For a complex linear map
$Pi:E->CC^3$ consider the three equations
$
          sum_i frac(a_i Pi S(d_i),r_i^5)=0,                  quad (3)
$
with variable strengths $a_i$.

Any projection retains all points where $T=0$ at $a=q$.
At a finite nonreal contact with four labels, the four
leading symmetric tensors are independent. The projection
can therefore arrange a *generic* dependence between
their three-dimensional images, even for a completely
resonant configuration of the original charges.

We will make this choice quantitatively and simultaneously
at all contacts. We must also keep the equation usable
near isolated distance divisors, their vertices, pairs
of divisors and spatial infinity. The rest of the proof
adapts the #lc from inverse cubes to inverse fifth powers.
We do the subtraction also for exact contacts, without
having to move the sites. This preserves the given
crossing bound.

#pagebreak()
= Independence before projection

For $v!=0$ the tensor $S(v)$ is nonzero, by the rank
of $v v^top$. For a nonzero null vector $v$, meaning
$v dot v=0$, it is just $v v^top$. Any five or fewer
such tensors from distinct projective null directions
are independent. Indeed the directions lie on a smooth
plane conic. For a chosen point, the product of two
linear forms can vanish at the other at most four points
without vanishing there, by grouping the others in
pairs or singletons. Evaluate that quadratic on the
rank-one matrices.

We first prove finiteness. If the lifted zero set were
infinite, take an irreducible curve in it, using inverse
radicals to express the nonzero conditions algebraically.
On its compact normalization the projection
$
                       [1:x:x dot x]
$
extends to a nonconstant map to the quadric
$h w=y dot y$ in coordinates $[h:y:w]$. Indeed fixed
positions have only finitely many lifts. Every distance
form
$
             g_i=w-2p_i dot y+h p_i dot p_i
$
must vanish somewhere. It does not vanish identically,
and a nowhere zero form would put this projective curve
in an affine chart, hence force constancy.

Use a local frame and put $Y_i=y-h p_i$. On a punctured
branch multiply the equation for $T$ by the common
factor for this frame change. The resulting equation is
$
          sum_i lambda_i S(Y_i)=0, quad
          lambda_i=frac(q_i,R_i^5), quad R_i^2=g_i.           quad (4)
$
Here the square roots use one common choice for the
frame factor since $g_i=h Q_i$. Relative signs agree
with the given lift.

#pagebreak()
= No such contact for the full Hessian

At a finite real contact $x$ is one of the sites. Its
term cannot stay bounded. In fact
$norm(S(v))>=c norm(v)^2$ by compactness on the Hermitian
unit sphere, and $norm(v)^2>=abs(v dot v)$. All other
terms stay bounded. At a finite nonreal contact the
incident sites lie on the circle centered at $re x$ with
normal $im x$ and radius $norm(im x)$. Their limiting
$d_i$ are nonzero null vectors in distinct projective
directions, since a difference of two sites is not null.
There are at most five such sites, so the corresponding
columns remain independent, again impossible in (4).

At $h=0$, a contact requires $y!=0$ and $y dot y=0$.
The incident labels satisfy $2p dot y=w$, a real line,
so there are at most two. One is impossible by
$S(y)!=0$. For two labels $i,j$ write $b=p_j-p_i$.
For any label $l$ put $b_l=p_l-p_i$ and
$
       S(Y_l)= S(Y_i)+h C_l, \
       C_l= -2 S(Y_i,b_l)+h S(b_l),                          quad (5)
$
using the symmetric bilinear polarization of $S$.
The limiting $S(y)$ and $S(y,b)$ are independent.
Indeed $y dot b=0$, and the symmetric products of
$y$ with $y$ and with the independent $b$ are independent.

Take a bounded linear functional killing $S(Y_i)$ and
taking value one on $C_j$. Apply it to (4) and divide
by $h$ before taking the limit. Then $lambda_j$ is
bounded by the other, nonincident terms, impossible.
This proves the finiteness assertion, including contacts
at infinity in null directions.

#pagebreak()
= Uniform scales for the projected equations

Assume the hypotheses of (1) from now on. Put
$
             M=L+log(n+2), quad P=exp(O(M)).
$
The letter $P$ denotes upper bounds with adjustable
absolute constants. A lower bound $1/P$ has the
corresponding meaning. Products of a bounded number
of such losses, sums of polynomially many, and fixed
positive powers incur only these costs. A product of $n$
such losses need not do so. We may assume $n$ sufficiently
large. For bounded $n$, finiteness and a generic projection
as justified below give a constant bound by Bézout,
including for one or two sites.

Normalize $(h,y,w)=frac((1,x,x dot x),norm((1,x,x dot x)))$,
so $h>0$. Use (4) with the columns projected by $Pi$,
and $a_i$ in place of $q_i$, allowing
$
               frac(abs(q_i),4n)<=abs(a_i)<=4n abs(q_i).
$
Write
$
           U_i=Pi S(Y_i), quad D_l=Pi C_l
$
with $i$ fixed for the differences in (5).
In order to force a quartet whenever some $abs(g_i)$
is very small, we shall require the following three
properties of $Pi$, with $norm(Pi)<=1$.

+ For all complex $v$,
  $norm(Pi S(v))>=norm(v)^2/P$.
+ At every exact two-label contact of $i,j$, including
  $h=0$ in the compact normalized frame, the two columns
  $U_i,D_j$ have least singular value at least $1/P$.
+ At every exact three-label contact, the three $U_i$
  have least singular value at least $1/P$.

#pagebreak()
= Why the three conditions are generic

For fixed data each exact failure of independence is
contained in a proper complex algebraic set of projections.

For the first, the possible directions $[v]$ have
dimension two and killing a specified nonzero $S(v)$
costs three independent linear equations on $Pi$.
For the second, in projective coordinates the common
contact set has dimension at most one. In the affine
chart it is a plane section of one squared-distance cone
by the perpendicular bisector plane, and at infinity
there are only two points. Indeed $y$ is null perpendicular
to the real chord and $w=2p_i dot y$. Before projection the
columns in the second test are independent at every such
point. This follows from (5) and the two distinct null
directions at $h!=0$, and from the infinity calculation
on page five at $h=0$. Making their images dependent
has codimension two, by the rank-one condition on a
three by two matrix. Scaling the frame does not change
dependence. Thus the union over the possible points
still has smaller dimension.

For the third test three noncollinear sites give just two
contacts. At infinity $y$ would be a null multiple of a
real unit normal, impossible. In the finite chart $h=1$
the points are
$
         x_0=b plus.minus ii R e
$
for the circumcenter $b$, circumradius $R$, and a unit
normal $e$ to the triangle. The unprojected columns are
independent by page four. Their image determinant is
therefore a nonzero polynomial in $Pi$. These dimension
arguments use only fixed sizes, independent of $n$.

#pagebreak()
= A fourth test depending on the given strengths

For a quartet put its labels locally in order $1,2,3,4$.
Work at either contact $x_0$ of the first three, and
write
$
   u_i=x_0-p_i, quad Delta=Q_(4)(x_0), quad B_i=Pi S(u_i).
$
We impose this test whenever $abs(Delta)<=exp(-C_0 M)$
for a sufficiently large absolute $C_0$. In these tests
the four unprojected tensors are independent. Also every
three of the $u_i$ are independent, with determinant of
modulus at least $1/P$. Indeed at $Delta=0$ the first
claim follows from page four. For the second the three
sites are noncollinear and $x_0$ is outside their plane.
These fixed-size statements persist with the specified
cost by the compact semialgebraic argument below. One
can also move the fourth site onto the circle at cost
$O(P abs(Delta))$ by its normal and radial coordinates.

Normalize two kernel columns of coefficients by
$
       u_4+sum_(i=1)^3 c_i u_i=0, quad
       B_4+sum_(i=1)^3 b_i B_i=0 .
$
Require all three-column determinants among the $B_i$
bounded below in modulus by $1/P$, and
$
 abs(1+sum_(i=1)^3 c_i z_i^2) >= 1/P
 quad "for all" quad z_i^5=frac(q_i,q_4 b_i).                 quad (6)
$
All $b_i,c_i$ and their reciprocals then have size at
most $P$. This test is generic. The four projected
columns can be prescribed arbitrarily, so $b_i$ can be
chosen independently and nonzero. After fixing the
other two, varying the first excludes only finitely
many values for equality to zero in (6). We do *not*
require (6) along complex variations of the strengths.

#pagebreak()
= Quantifying simultaneous genericity

We give details for the $1/P$ margins in the tests.
All individual tests use fixed numbers of real variables
and fixed semialgebraic formulas, with complex coordinates
read in real pairs. Put $s=exp(-M)$. Compact data conditions
use powers of $s$ as lower bounds, taking $C_0$ integral.
The following facts justify uniformity.

+ A positive semialgebraic minimum on such compact sets
  is bounded below by a positive power of $s$ for small
  $s$. This is the one-variable semialgebraic growth
  theorem after taking the minimum. The same applies to
  a threshold for a strict condition persisting near a
  closed contact set. Indeed minimize the absolute contact
  defects on the complementary closed failure set at
  fixed $s$. For page eight first take half the positive
  minimum at exact contacts, then obtain the threshold.
+ For a projection in a fixed real cube inside the unit
  ball, use the minimum of the test margins for *one*
  test tuple at a time. These functions can be taken
  lower semicontinuous in the data and projection, since
  contact sets have closed graphs in compact spaces.
  An empty minimum can use the cap one. In the quartet
  test take the minimum with the absolute determinants,
  assigning zero at a failed determinant. Else the
  fifth-root lists vary continuously up to permutation.
+ Each such function has a strictly positive supremum
  on every subcube of positive side length for fixed
  data by genericity. Uniformly over subcubes of side
  $s^8$ and admissible data this supremum is at least
  a power of $s$. Indeed it is lower semicontinuous by
  pulling each cube back to a fixed cube and taking the
  supremum. Now apply the first fact.

#pagebreak()
= The volume loss

For each tuple the set of projections failing half
the last bound has measure $O(s^8)$. Here is a direct
justification. Such a set contains no cube of side $s^8$.
Its complement inside the fixed projection cube, enlarged
by distance $2s^8$ in the maximum norm, covers the cube.
The enlargement increases measure by $O(s^8)$. In fact
enlarge in one coordinate at a time. Each coordinate
fiber is a union of a uniformly bounded number of
intervals and points, including after each of the
earlier enlargements, by fixed semialgebraic complexity.
Apply the one-dimensional estimate and Fubini successively.

Thus even after taking all $O(n^4)$ tuples a positive
measure of projections remains. We may also require
finitely many Zariski open dense conditions on $Pi$.
The resulting bounds persist when all tested distance
moduli in the first three tests are sufficiently small
of size $1/P$ in place of zero. Indeed take closed
conditions on the margins at exact contacts if they
vary continuously, or use the following explicit
compactness detail.

For a pair, after a Euclidean motion its affine contact
conic is given by
$
                   x_1=0, quad x_2^2+x_3^2=-d^2/4
$
for chord length $d>0$. In homogeneous coordinates the
relation is $y_1=0$, $w=-d^2 h/4$ with
$y_2^2+y_3^2=-d^2 h^2/4$. The projective conic, with
all unit representatives, thus varies continuously by
an invertible linear coordinate change. Translations act
linearly in the five coordinates, followed by normalization.
The three-site contacts vary continuously too. Hence
the second and third test minima at exact contacts
are continuous in the parameters, taking all unit
representatives, which leaves the singular values the
same. The fixed-size compact estimates therefore apply.

#pagebreak()
= Four small distances are necessary

Suppose $d=min_i abs(g_i)$ is below a sufficiently small
$1/P$ at a solution of (3). The fourth smallest modulus
is at most $P d$. To see this fix a small threshold
$1/P$ for the near-contact versions of the tests.

If at least three moduli are below that threshold,
use the three smallest columns $U_i$ in the equation
$sum_i lambda_i U_i=0$, with $a$ in place of $q$ in
(4). Each of their coefficients is bounded by $P$ times
the fourth smallest modulus to power $-5/2$, whereas
one has size at least $d^(-5/2)/P$. The columns outside
the triple have size at most $P$ by normalization.

If just two, say $i,j$, are below the threshold, write
the equation in the form
$
   (sum_l lambda_l) U_i + h sum_l lambda_l D_l=0 .
$
The second test gives a bounded functional of norm
at most $P$ killing $U_i$ and taking value one on
$D_j$. Apply it and divide by $h$. Thus $abs(lambda_j)<=P$
from the remaining labels, since $D_i=0$. The displayed
equation then gives $abs(lambda_i)<=P$ as well. This is
impossible for $d$ sufficiently small. This exact division
by $h$ is needed, since the two original columns can be
arbitrarily close near spatial infinity.

If only one label $i$ is below threshold, all other
terms are bounded by $P$. But
$
    norm(lambda_i U_i)>=frac(norm(Y_i)^2,P d^(5/2)).
$
For $h$ bounded below use $Y_i dot Y_i=h g_i$. For
small $h$ the vector $y$ has norm bounded below by a
constant, since $abs(w)$ would otherwise be close to
one and $g_i$ could not be small. Thus $Y_i$ has the
same lower bound up to constants. Both contradict small
enough $d$.

#pagebreak()
= Locating the quartet

Three small moduli force $h>=1/P$. This follows from
the absence of triple contacts at infinity and the same
fixed-size argument as on page nine. Therefore four
moduli at most $P d$ give $abs(Q_i)<=P d$ in the finite
chart for those labels, ordered as on page eight.
Subtract the first three squared-distance equations
to find that the projection onto the triangle plane is
within $P d$ of its circumcenter. The normal coordinate
satisfies $z^2=-R^2+O(P d)$, where $R$ and its reciprocal
are bounded by $P$. Hence at one of the two contacts
$
         norm(x-x_0)<=P d, quad abs(Delta)<=P d .             quad (7)
$
We take $d$ small enough that the fourth test applies.

At most four labels can have squared distances below a
sufficiently small $1/P$ here. Otherwise the five-site
minor condition fails, by the exact description of
contacts on page five and fixed-size compactness. Indeed
on a real circle all the lifted columns lie in a space
of dimension at most three. The same lower bound holds
for all exterior distance moduli at $x_0$, adjusting
thresholds. Thus for sufficiently small $d$ the quartet
and choice of contact are unique and locally constant.
Real physical lifts are excluded from this region by
the nonreal normal coordinate.

Next we record algebraic qualifications for counting
on the complex fibers and continuing in all the strengths.

#pagebreak()
= Generic finiteness at the target

On the off-divisor radical graph the equation (3) at
fixed strengths is linear in the entries of $Pi$. At
the finitely many zeros of the full tensor it holds
identically. Away from them it costs three independent
linear equations. The graph has dimension three by
the square-root equations. Hence the incidence has
dimension at most that of the projection space. For
generic $Pi$ the fiber is finite, by dimension of fibers
or elimination. This applies at the prescribed $q$,
even if the full tensor has highly multiple zeros.

The algebraic cost for any isolated complex intersections
of (3) on the graph, with local multiplicities, is
$
                            2^n (n+1)^C .                    quad (8)
$
Use the radical equations of degree two and multiply
the three projected equations by $product_i r_i^5$.
They have degree at most $5n+2$. Apply the affine
Bézout inequality for isolated intersections as on
page six of the
#link("maxwell-potential-cuts.typ")[potential cut argument].
Clearing these denominators changes no local multiplicity
on the open set. In particular the finite count bound
for bounded $n$ uses only the finiteness theorem and
this projection argument.

At an isolated solution the three projected functions
are holomorphic in $x$ with the chosen local signs.
If each vanishes to order at least $m$, the local
multiplicity is at least $m^3$. Indeed perturb their
degree-$m$ terms slightly so they have no common
projective zero. The resulting local multiplicity at
the point is $m^3$, by deformation to those initial
forms on a sufficiently small sphere and homogeneous
Bézout. Conservation of local number on an original
isolating ball gives the lower bound. In particular
this applies with $m=ord_x T$ at every physical point
we seek to count.

#pagebreak()
= Simple solutions at generic strengths

For $n>=7$ at each point of the radical graph the
tensors $S(d_i)$ span at least three dimensions.
There are at least four distinct projective directions
among the $d_i$ since no line contains three sites.
The direction argument also holds over the complex
numbers, as a complex line through two real sites has
just their real joining line as its real points.

Two nonproportional vectors have independent traceless
squares. A relation between their ordinary squares giving
a multiple of the identity would have rank at most two,
so that multiple would be zero. Three distinct directions
have independent ordinary squares by quadratic interpolation.
Dependence of their traceless squares would therefore
give a nonzero multiple of the identity in their span.
Writing the three vectors as the columns of a matrix
$D$, we get $D A D^top=I$ for invertible diagonal $A$.
Thus they form an orthogonal basis for the bilinear dot
product. Not every triple of four directions can have
this property. This proves the span claim.

Vary $(Pi,a)$ together. On the incidence where the full
tensor is nonzero, the three equations have independent
differentials in $Pi$. Where the full tensor vanishes,
the incidence with just $(x,r,a)$ has dimension at most
$n$, by the span claim and linearity in $a$. For each
such point, failure of the projected strength derivative
to be onto is a proper algebraic condition on $Pi$.
The bad part therefore projects to a lower-dimensional
subset of the joint parameter space. On the remaining
smooth incidence, the dimension equals the parameter
dimension. Generic fibers are finite and simple, by
Sard and constructibility, or generic smoothness.

Consequently for generic fixed $Pi$ these conclusions
hold for $a$ in a nonempty Zariski open set. We take
such a $Pi$ along with all preceding conditions.

#pagebreak()
= Branches and the original fiber

Shrink the good set of strengths so that the number of
solutions of (3) is constant there, all strengths are
nonzero, and for every listed exact quartet the quantity
in (6) is nonzero with $a$ in place of $q$. Here we
can include all quartets tested on page eight. These
last exclusions are proper by varying one strength.
For the constant count use constructibility of the sets
with each number of solutions, or generic finiteness and
separability. Intersect over all sign translates. The
correspondence
$
                (a,r) mapsto (sigma a,sigma r)
$
for coordinate signs $sigma$ preserves (3). We may use
the uniform upper bound (8) for the good fibers, with
no need to know their exact size.

Locally on the good set all solutions are holomorphic
branches by the implicit function theorem. They exhaust
the fiber by the constant count. On any coordinate line
through a good input only finitely many values are
excluded.

At the end take a good $a^0$ sufficiently close to the
original $q$ so (6) still holds with a halved bound for
all its choices. In the annulus argument we allow
$
            frac(1,2n)<abs(a_i/a_i^0)<2n ,
$
which stays inside our original size bounds for close
enough $a^0$. Every isolated physical solution of the
projected system at $q$ contributes its local multiplicity
in nearby simple complex solutions. Indeed choose
disjoint small balls in the radical graph, using position
coordinates, about the selected points. On their boundaries
the projected equations have no common zero. Holomorphic
local number is conserved under small perturbations by
invariance of Brouwer degree and positivity of local
multiplicity. The same principle was used on page
thirteen.

#pagebreak()
= Disks at the contact

Use one quartet as in (7), and one of the $2^(n-4)$
tuples of exterior radicals at $x_0$. Continue these as
holomorphic germs $r_(l)(x)$ on a ball of radius $1/P$,
with their moduli and reciprocals bounded by $P$.
Use the inverse chart $X$ to
$
               x mapsto (Q_(1)(x),Q_(2)(x),Q_(3)(x))
$
at $x_0$, with derivatives bounded by $P$ on an
inverse-size ball by the determinant on page eight.
Put
$
   t=r_4, quad r_i=t w_i quad(i<=3), quad w_4=1,
      quad x=X(t^2 w_1^2,t^2 w_2^2,t^2 w_3^2).
$
Multiplication by $t^5$ in (3) gives
$
 sum_(i=1)^4 frac(a_i Pi S(d_i),w_i^5)
       +t^5 sum_(l " exterior") frac(a_l Pi S(d_l),r_l^5)=0 .
                                                               quad (9)
$
At zero take all $125$ choices of
$
                     (w_i^0)^5=frac(a_i,a_4 b_i)
                             quad(i<=3).
$
Their entries and reciprocals are bounded by $P$, with
distinct lists separated by $1/P$. The derivative columns
in $w$ are $-5 a_i B_i/(w_i^0)^6$, with inverse matrix
bounded by $P$ by design. Thus each list continues
uniquely near its initial value as
$
                 w_(i)(t)=w_i^0+O(P abs(t)^2)
$
on a common disk of radius $r_0=1/P$. All implicit
radii here can be taken uniformly. The inverse derivative
times the initial error is $O(P abs(t)^2)$ and second
derivatives are bounded by $P$ in small inverse-size
balls before solving. Contract there with the inverse
frozen at the center, reducing the disk radius if needed.

#pagebreak()
= The radial equation and exact circles

The last scalar equation on each disk is
$
 cal(R)(t)&=Q_(4)(X(t^2 w_(1)(t)^2,t^2 w_(2)(t)^2,t^2 w_(3)(t)^2))-t^2 \
          &=Delta-t^2 H(a)+ O(P abs(t)^4), \
 H(a)&=1+sum_(i=1)^3 c_i (w_i^0)^2 .                          quad (10)
$
This uses $D(Q_4 compose X)(0)=-(c_1,c_2,c_3)$. In
particular it is the *geometric* coefficients $c_i$
which occur here, while the projected coefficients
$b_i$ set the initial fifth roots. Define
$
    R(t)=cases(cal(R)(t) &"if " Delta!=0,
                 frac(cal(R)(t),t^2) &"if " Delta=0).
$
At every good input $R(0)!=0$ in both cases. In the
second case $R(0)=-H(a)$ can become arbitrarily small
along strength variation.

Every sufficiently small-$d$ lift belongs to exactly
one disk description. Indeed $abs(t)^2$ lies between
$d$ and $P d$, and the ratios $w_i$ and reciprocals are
bounded by $P$. Equation (9) then gives
$
                   a_i/w_i^5=a_4 b_i+O(P abs(t)^2)
$
by inversion of the three center columns and (7).
This puts the ratios in exactly one uniqueness ball.
Conversely every disk zero of $R$ gives a lift, since
$t!=0$, and these zeros are simple at good inputs by
the invertible substitutions and implicit eliminations.
We need distinctness across disks only for sufficiently
small roots. Both signs of $r_4$ are included by the
coordinate $t$.

#pagebreak()
= A biased cyclic test

Take an ordering of crossing bound $kappa$ as in (2)
and orient its cycle. We may assume $1<=kappa<=n$.
With $1-2/n<=beta<=1-1/n$ put
$
     Y=product_(i arrow.r j) frac(1+beta frac(r_i,r_j),2),
     quad K=kappa M, quad U_0=(4K+log abs(Y))_+.
$
At $Y=0$ assign $U_0=0$. At a physical lift the
arithmetic-geometric mean gives
$Y>=beta^(n/2)$ by cancellation of the ratios. Thus
$U_0>=2$ for large $n$. On holomorphic branches this
test is continuous and subharmonic.

For any subset $E'$ of the edges write $Y_(E')$ for
the corresponding subproduct. If the endpoints on these
edges have $abs(Q_i)$ in $[u,v]$ with $u>0$, then
$
             av_sigma abs(Y_(E')(sigma r))^2
              <=2^(1-abs(E')) (v/u)^kappa .                 quad (11)
$
Indeed the edge signs from independent vertex signs
are independent on a proper subset. The full cycle costs
a factor two for conditioning on product one. Each
independent average is
$
      frac(1+beta^2 abs(Q_i/Q_j),4)
                <=frac(1,2) max(1,abs(Q_i/Q_j)).
$
Integrate the number of edges descending through a
threshold against $dif s/s$ from $u$ to $v$, using (2).
This gives (11) and the same estimate at the contact
centers on exterior edges. A common normalization to
$g_i$ makes no difference.

#pagebreak()
= Bias, collar and enabling

Fix one $beta$ in the above interval so that
$
                      abs(1+beta z)>=n^(-12)
$
for every exterior-edge ratio $z$ at a tested contact
center, with both signs, and every internal-edge ratio
$w_i^0/w_j^0$ at $a^0$, for all lists. This entails
$O(n^5)$ tests. Each forbidden interval has length at
most $4 n^(-12)$ since an exclusion requires $abs(z)>1/2$.

Fix $tau=1/P$ sufficiently small that all solutions with
$d<=2 tau$ are covered by the preceding analysis and
all physical solutions lie outside it. List the tested
contacts with $abs(Delta)<=2 P_0 tau$, with $P_0$ from
(7) fixed before $tau$. This includes every center
needed for $d<=2 tau$.

On such a lift let $Y_("out")$ be the product for the
edges exterior to the quartet and $Y_("out")^0$ its
value at the corresponding center and sign tuple.
By (7) and the chosen bias
$
           abs(log abs(Y_("out"))-log abs(Y_("out")^0))<=1 .
$
Indeed each factor varies by $O(P tau)$, and we sum
relative errors using the center lower bound. On the
collar $tau/2<=d<=2 tau$ the remaining at most eight
factors have size at most $P$ by the bounds on $g_i$.

Enable just those exterior tuples at a listed contact
for which
$
                  abs(Y_("out")^0)>=exp(-C_1 K)
$
with a sufficiently large fixed $C_1$. Enable all $125$
disks for each such tuple. On every disabled tuple the
collar already has $U_0=0$. This choice varies with
neither the complex strengths nor the internal lists.

#pagebreak()
= Two sign averages

On good complex fibers, change $U_0$ to $U$ by setting
it equal to zero for $d<tau$ on disabled tuples. This
is still continuous and subharmonic on the holomorphic
branches. The exterior choices and contact are locally
constant for $d<2 tau$ and the definitions agree on the
collar. We have the bounds
$
 N_("disk")<=exp(O(K)), \
 av_sigma (T_("out")(sigma a)+N_("in")(sigma a))
                  <=exp(O(K)).                               quad (12)
$
Here $N_("disk")$ counts enabled disks, $N_("in")$ counts
enabled lifts with $d<tau$, and $T_("out")$ sums $U$ for
$d>=tau$.

In fact at least $n-8$ edges are exterior. Their endpoint
squared distances at the center are between $1/P$ and $P$.
By (11) and the enabling threshold, at most the fraction
$2^(-n) exp(O(K))$ of exterior assignments are enabled.
Multiplying by the total number of tuples and centers
proves the first bound. For each lift changing signs
of $a$ samples exactly the uniform sign choices on the
radicals. Thus for an inner lift the enabled event has
at most the same probability.

On an outer lift the ratio of largest to smallest squared
distance modulus is at most $P$ by the definition of $d$.
Use $U<=exp(8K) abs(Y)^2$ and (11) on the full cycle.
The sign average is again at most $2^(-n) exp(O(K))$
per lift. The uniform bound (8) on the number of lifts
now proves (12).

#pagebreak()
= Subtract before comparison

Write $b$ for the number of directed edges entering
the current quartet from outside. It lies between one
and four. On a disk at a corresponding inner lift
$
                    U<=b log frac(r_0,abs(t))+P
$
since each entering factor costs at most $P/abs(t)$
and all others at most $P$ individually. We absorb a
sum of $O(n M)$ in the additive $P$ here. Summing the
logarithm on a disk by Jensen gives
$
  sum_(R(t)=0, abs(t)<r_0) log frac(r_0,abs(t))
             <= log frac(1,abs(R(0)))+O(M)
$
by (10). This also bounds the sum restricted to inner
lifts, by nonnegativity. Take increasing radii if needed.

Define on good inputs
$
    J(a)=sum_("enabled disks") b log frac(1,abs(R(0))),
     quad T_(0)(a)=sum_("lifts") U, \
                   W(a)=max(0,T_(0)(a)-J(a)).
$
For exact circles the sum includes every fifth-root list,
so $J$ is single valued and locally pluriharmonic by
(10). The other summands in $J$ are constant. Therefore
$W$ is continuous and separately subharmonic on the good
set. We have
$
 W<= T_("out")+P (N_("in")+N_("disk")), quad
                  av_sigma W(sigma a)<=exp(O(K))
$
by Jensen and (12). We need no bound on the number
of roots per individual disk or the absolute values of
the subtracted logarithms along the annuli.

#pagebreak()
= A lower bound at the initial input

We claim the inner sum of $U$ at $a^0$ is at least
$
                         J(a^0)-exp(O(K)).
$
Exact circles cost only $O(M)$ in $J$ per enabled disk
at this input by (6). For $Delta!=0$ the term is
$b log(1/abs(Delta))$, which may be arbitrarily large.

When $abs(Delta)$ is below a sufficiently small $1/P$,
(6) and (10) give two zeros of $R$ with
$
                        abs(t)<=P sqrt(abs(Delta)).
$
For instance apply Rouché on the circle of radius
$2 sqrt(abs(Delta)/abs(H(a^0)))$, shrinking the admissible
$abs(Delta)$ to absorb the fourth-order remainder.
These are inner lifts, distinct also across disks,
by taking that threshold small enough. They are simple
by goodness. At each such point on an enabled disk the
entering factors have modulus at least $1/(P abs(t))$,
the leaving factors at least $1/4$, and the internal
factors at least $1/P$ by the bias and continuation
estimate. The exterior product has modulus at least
$exp(-C_1 K-1)$. Hence the two contributions together
are at least
$
                     b log frac(1,abs(Delta))-O(K) .
$
The maximum with zero only helps this lower bound. For
larger $abs(Delta)$ the loss per disk of ignoring its
inner sum is at most $O(M)$. Adding gives the claim.
In particular
$
               T_("out")(a^0)<=W(a^0)+exp(O(K)).
$

#pagebreak()
= Removing the sign averages

Recall the elementary annulus comparison from #an.
If $f>=0$ is continuous on $1/n<=abs(z)<=n$, subharmonic
in the interior, allowing finitely many exceptional
points away from $1,-1$, and
$
                       f(z)+f(-z)<=2D
$
off the exceptions, then $f(1)<=(1+4/(n+1))D$.
Indeed on the right half-annulus majorize the mean
of $f(z)$ and $f(overline(z))$ by
$
           D re (1+frac(2z,n+z)+frac(2,1+n z)).
$
The boundary inequalities follow by pairing on the
imaginary axis and the upper bound $2D$ on the two
circles. Each fraction has nonnegative real part,
and one has real part one on each circle. To treat
punctures enlarge the exceptions by reflection and
negation and add to the subharmonic side a small
positive multiple of $log(abs(z-z_0)/(3n))$ for each
exception $z_0$. Now use the maximum principle and
let the multiple tend to zero.

Apply this to the average of $W$ over the first $j-1$
signs with $z=a_j/a_j^0$, starting at $j=n$ and descending.
At each step hold the last entries at their initial
values and allow the earlier ones in the closed annuli.
For any good evaluation at one, the coordinate line has
only finitely many exceptions, common to all sign choices.
The paired bound is the previous estimate. Thus
$
              W(a^0)<=(1+4/(n+1))^n exp(O(K))<=exp(O(K)).
$
This bounds $T_("out")(a^0)$ as required. Every selected
physical lift at $q$ has $U_0>=2$ and $d>2 tau$, hence
nearby simple lifts each contribute at least one to this
outer sum. This passage is uniform in the bias by compactness
of its whole interval. All thresholds were uniform for
$a^0$ sufficiently close. Pages thirteen and fifteen now
give (1), with the crossing improvement.

#pagebreak()
= Quantifying local births

Return to a rank-zero equilibrium $x$. Write $k>=2$
for the order of $F$, finite since the potential cannot
be locally constant. By real analyticity this would make
it constant on the entire connected complement of the
sites, impossible near any pole. Thus
$
                            ord_x T=k-1 .
$

Here is a more general local criterion. Suppose that
for some $l>=1$,
$
       V(x+y)-V(x)=P_(k+1)(y)+P_(k+1+l)(y)
                                  +O(norm(y)^(k+2+l)),
$
with homogeneous terms, and that
$
     grad P_(k+1)(v)=0, quad v in CC^3, quad v!=0
                 ==> P_(k+1+l)(v)!=0 .                        quad (13)
$
The implication is understood with all three hypotheses
on the left. If the leading plane curve is smooth, take
$l=1$, even if the next form vanishes. When $l>1$ the
intervening terms are required to vanish identically.

In a sufficiently small punctured *complex* neighborhood
on the positive local sheet we have
$
                     norm(F(x+y))>=c_x norm(y)^(k+l)          quad (14)
$
with $c_x>0$. To prove it suppose the ratio tends to zero
on some sequence. The local physical lift and its norm
conditions in real and imaginary coordinates are
semialgebraic. By real semialgebraic curve selection and
one-variable Puiseux parametrization, after a power
substitution we may use
$
           y=t^m v(t), quad m>=1, quad v(0)!=0
$
with $t>0$ real and $v$ analytic at zero, keeping the
ratio tending to zero. For example apply curve selection
to the graph of the ratio with the limiting value zero.

#pagebreak()
= The radial term cannot be cancelled

Divide the gradient by $t^(m k)$ along this arc. We have
$
    grad P_(k+1)(v(t))+t^(m l) grad P_(k+1+l)(v(t))=o(t^(m l)).
$
The leading gradient thus has size $O(t^(m l))$, in
particular it vanishes at $v(0)$. By Euler's identity
the leading form vanishes at $v(0)$ too. By differentiating
it along $v(t)$ and integrating, its size is
$O(t^(m l+1))$. Pairing the displayed equation with
$v(t)$ using the bilinear dot product and applying Euler
again now forces $P_(k+1+l)(v(0))=0$. This contradicts
(13) and proves (14).

Truncate the field at degree $k+l$. On sufficiently small
spheres its remainder is smaller than the right side of
(14). The straight homotopy therefore preserves local
degree. Both germs have an isolated complex zero at the
center by (14), so the complex multiplicity of the field
is at most $(k+l)^3$ by Bézout for the truncation.
If the leading curve is smooth the same reasoning with
the leading field alone gives exactly $k^3$.

For any fixed $A>=1$, keep all rank-zero equilibria
with (13) and $l<=A k$. The sum of their complex
multiplicities is at most
$
    (2+2 A)^3 sum_(x:T(x)=0) (ord_x T)^3
           <=(2+2 A)^3 exp(C kappa M).
$
Indeed $k<=2(k-1)$ and we sum only over physical centers.
Use disjoint small isolating balls on the positive local
sheets of these finitely many points. Local conservation
of number under *arbitrary* sufficiently small changes
of the sites and charges gives the same upper bound
on all real births in the balls, also counting complex
multiplicity on these sheets. The perturbations need
not preserve a carrier. In particular the original
coefficient entering the bound is the original crossing
budget, even if it changes discontinuously.

#pagebreak()
= Three checks on the scope

*The six-site threshold is real.* Put alternating $+1,-1$
charges on a regular hexagon on the unit circle in a
plane. At every point of its normal axis the distances
are equal. All weighted angular moments through degree
two vanish by the geometric series, so $F=T=0$ on the
whole axis. There is no collinear triple. The geometric
finiteness assertion cannot simply allow six on a circle.

*The correction criterion can be needed even at four
charges.* Use the four equal unit charges at the unit
vectors with coordinates $plus.minus 1/sqrt(3)$ whose
coordinate product is positive. The sum of the vertices
is zero and their second moment matrix is $(4/3) I$.
Thus $F=T=0$ at the origin. In the series of
$(1-2 p dot y+y dot y)^(-1/2)$ the summed cubic is a
nonzero multiple of $y_1 y_2 y_3$, by the signs of the
four products. Its projective singularities are the
three coordinate points. On each coordinate unit vector
the quartic contribution of each site is
$
              frac(35/9-30/3+3,8)=-frac(7,18).
$
Thus (13) holds even though the leading gradient alone
has three whole complex lines of zeros.

*Isolation cannot be inferred from the Hessian count.*
Use two unit squares in parallel planes at heights
$+1,-1$, centered on the same normal axis, with
corresponding vertices on vertical lines. Alternate
the signs on each square, with strengths on the second
the negatives of the corresponding ones on the first.
The entire normal axis consists of equilibria. At
zero the Hessians cancel, since only their in-plane
blocks can be nonzero on the axis and these blocks have
opposite signs. A line through two vertices in one
plane stays there, so there is no collinear triple.
Any five include three vertices in one plane and cannot
be concyclic. Thus even (1) allows nonisolated critical
points with $T=0$. The local birth argument requires
more than this condition.
