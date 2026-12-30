#set document(title: "Counting quartic crossings through resonant contacts")
#set page(paper: "us-letter", margin: (x: 0.80in, y: 0.70in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let turns = link("maxwell-projective-turns.typ")[the turn argument]
#let arcs = link("maxwell-projective-resonance.typ")[the arc theorem]
#let logs = link("maxwell-logarithmic-contacts.typ")[the logarithmic contact argument]
#let ann = link("maxwell-annulus.typ")[the annulus comparison]
#let curves = link("maxwell-contact-classification.typ")[the contact classification]
#let masks = link("maxwell-contact-masks.typ")[integer masks]
#let denom = link("maxwell-carrier-weights.typ")[denominator weights]
#let surf = link("maxwell-contact-surface.typ")[contact interpolation]
#let stacks = link("maxwell-conformal.typ")[the triangle stacks]
#let near = link("maxwell-near-circles.typ")[fractional covers]
#let av = math.op("Avg")
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")
#let ord = math.op("ord")

= Quartic crossings through resonance

Fix increasing real nodes $t_1,...,t_n$ and nonzero signed
strengths $q_j$. On the strictly positive real quartics
$
 Q=T^4+A T^3+x_2 T^2+x_1 T+x_0
$
consider the curve and the cut
$
 sum_j frac(q_j (1,t_j,t_j^2),Q(t_j)^(3/2))=0,
 quad A=A_* .                                               quad (1)
$
For the parabola $(t,t^2,0)$ the physical cut is $A_*=0$.
On its open part $4x_0>x_1^2+(1-x_2)^2$ each solution
gives two equilibria off the plane, and these exhaust them.

We give a polynomial count for families allowing exact or
arbitrarily close resonances at *every* label. The test uses
products of ratios of node evaluations. A ratio can have
order zero at every dangerous quartet, yet take a negative
value at one of them. Subtracting this value removes a pole
without losing any of the independent signs in the count.

We also give a version for arbitrary spatial configurations
under stated conditions, then a different proof for signed
stacks of triangles. On those stacks the only monomial of
order zero at all the displayed contacts is the constant one.
The second proof uses the actual inverse cubes on each level
and needs no lower bound on the spread of the levels.

These are paper results. Neither count is uniform over
arbitrary configurations.

#pagebreak()
= Which quartets require a test?

Fix $C,B>=1$ and assume
$
 abs(t_i)<=n^C, quad t_(i+1)-t_i>=n^(-C), quad
           n^(-C)<=abs(q_i)<=1 .                              quad (2)
$
A common rescaling of strengths is allowed. Take $n>=4$,
since otherwise (1) is empty by Vandermonde independence.
For a quartet $I$, put
$
 Q_I=product_(i in I)(T-t_i), quad
 xi_i=frac(1,(Q_I)'(t_i)), quad h=max I, \
 Delta_I=A_*+sum_(i in I)t_i, quad
 H_I=sum_(i in I) xi_i w_i^2, quad
 w_h=1, quad w_i^3=frac(q_i xi_h,q_h xi_i).                   quad (3)
$
Use all 27 lists of cube roots. Include in a list $cal(B)$
every quartet with
$
 abs(Delta_I)<exp(-n^B), quad abs(H_I)<exp(-n^B)
                    quad "for some list".                    quad (4)
$
Extra quartets may be included. Write $L_j=Q(t_j)$ and use
$L_j (I)=Q_I (t_j)$ at the contact. For a vector $v$ on the
labels and a subset $E$ let $v(E)=sum_(i in E)v_i$.

Choose a real vector $w$ on the labels of total sum zero,
unrelated to the local cube roots in (3). Require
$w(I)>=0$ for all $I in cal(B)$. For each such $I$ either
$w(I)>=4$ or supply an integer row $v_I$ with
$
 sum_j v_(I j)=0, quad v_(I j)=0 quad (j in I),
 quad v_I (J)=0 quad (J in cal(B)), \
 W_I (L)=product_(j in.not I)L_j^(v_(I j)),
 quad k_I=W_I (L(I))<0 .                                    quad (5)
$
In particular $w=0$ is allowed. The factor used for this row
will be $(W_I-k_I)/(1-k_I)$, a convex combination of $W_I$
and one. Denote the set of supplied rows by their indices
$cal(D) subset.eq cal(B)$.

#pagebreak()
= The cost of the rows

Let $K$ be an upper bound for
$
          abs(w(E))+sum_(I in cal(D)) abs(v_I (E))             quad (6)
$
over all prefixes $E$ of the label order. We allow $K$ to
grow with $n$.

*Theorem 1.* Under (2) through (6) the number of strictly
positive solutions of (1), with complex local multiplicities
on the positive lifts, is at most
$
                       n^(O_(C,B)(1+K)).                     quad (7)
$
In particular the entire fiber is finite. At bounded $K$ this
bounds by a polynomial the sum of the orders of crossings
on all the regular arcs of #arcs, including tangencies.
At $K=o(frac(n,log n))$ it gives a subexponential count.

A simple certificate of (6) is to write the rows as sums
of differences of coordinate vectors. Count the intervals
between paired labels covering any one gap, adding over
*all* rows and using absolute coefficients. This bound
also works for $w$ itself. For instance a disjoint collection
of listed quartets interleaved with unused labels can often be
handled just with $w$. Give weight four to a chosen label of
each quartet and minus four to a distinct unused neighbor.

Suppose instead that the list consists of a partition into
quartets. Then $w(I)>=0$ forces every $w(I)=0$. Moreover,
using only equal contact loads as in #masks would lose
at least $n/4-1$ signs. Indeed over the field of two elements
all the differences of the masks must lie in the common
kernel of $n/4$ independent rows. Our use of (5) imposes
no such rank loss.

The next construction realizes a partition with $K<=3$.
All the tests, including the numerical bounds in (4),
refer to the initial data alone.

#pagebreak()
= Every label at resonance

Take $n=12m$. Make $m$ blocks, each of three quartets.
In a quartet use one node in each of four short disjoint
intervals about $-4,-1,1,4$, and require the four nodes
to sum to zero. We call the intervals columns. In each
of the first three columns order the blocks consecutively.
Within a block arrange the three entries in each column
so that a different quartet is the median in each of these
three columns.

Choose the fourth entry in each quartet by the sum rule.
We can have inverse polynomial gaps, with all other four-node
sums separated from zero by an inverse polynomial as well.
For example use a common grid of mesh $n^(-10)$, and in
each of the first three columns use disjoint slots of length
$c/n$ in the prescribed order, for a small fixed $c>0$.
Choose the first three entries independently from their
grid slots. Keep these columns sufficiently narrow for the
computed entries to lie in the fourth interval. Every
unwanted equality has a nonzero coefficient on some
independent entry. For a sum this follows by looking at
a partially selected quartet. By conditioning on the
other entries and taking a union bound over $O(n^4)$
equalities we can avoid all of them for large $n$.

For a quartet $I$ let $J,U$ be the other two in its block.
Take a column $a$ where $I$ is median and another $b$
among the first three where it is extreme. With the column
as second index write
$
               W_I=frac(L_(J a)L_(U b),L_(U a)L_(J b)).
$
This has zero order on every quartet of the partition.
At $Q_I$ the evaluations in column $a$ have opposite
signs and those in column $b$ have the same sign. The two
intervals used by each row stay in its own block in their
respective columns, so (6) holds with $K=3$ and $w=0$.

#pagebreak()
= The physical cut and two controls

Take $A_*=0$, $Q_*=T^4+T^2+1$. In each quartet choose
$
                     abs(q_i)=abs(xi_i) Q_* (t_i)^(3/2)
$
up to common normalization. All signs are free. Choosing
the real cube roots gives $w_i^2=frac(Q_* (t_i),Q_* (t_h))$ in
(3). Thus $H_I=0$ by interpolation of $Q_*-Q_I$. With
signs given by $xi_i$ we even have a physical solution
at $Q_*$, by the same interpolation on degrees zero
through two. The two corresponding positions are
$(0,0,plus.minus 1)$. The estimates persist if the nodes
are moved independently by at most $exp(-n^2)$ and the
magnitudes are retained or changed by this much, since
we can simply keep the original partition as $cal(B)$.
In particular the nonzero gaps in (3) may be arbitrarily
small, independently from quartet to quartet. The strength
condition in (2) may use a slightly larger $C$.

For comparison take $t=(-2,-1,1/5,1,3)$ and
$q_i=frac(t_i Q_* (t_i)^(3/2),D'(t_i))$, $D=product_j (T-t_j)$.
The smallest absolute quartet sum is $1/5$, so an empty
list suffices at level zero. The calculation in #turns at
$s=sum_i frac(q_i t_i^3,Q(t_i)^(3/2))=1$ gives
$
                 A'(s)=0, quad A''(s)=
                 frac(1+1\/alpha,alpha)(-6/5)(29/5-1),
                 quad alpha=3/2 .
$
At $alpha=3\/2$ this is $-32\/5$. The crossing costs two. No monotonicity of $A$ is used.

For the constant example on $-2,-1,1,2$ use the odd
strengths of #turns. These are proportional to the
preceding construction with one quartet and signs given
by $xi_i$. The entire line $Q_I+u(Q_*-Q_I)$ near $u=1$
solves the equations. The only quartet has $w(I)=0$
for any zero-sum vector and there are no exterior labels
for (5). This case fails the test.

#pagebreak()
= Spatial configurations

Now let $p_i$ affinely span $RR^3$ with $norm(p_i)<=1$.
Use $n^(-C)<=abs(q_i)<=1$ and require pair separations
and triangle areas at least $n^(-C)$. Put
$
 L_i (x)=(x-p_i) dot (x-p_i), quad
      F(x)=sum_i frac(q_i (x-p_i),norm(x-p_i)^3)
$
using the bilinear dot product for complex $x$ in $L_i$.
At either common zero $x_I$ of three distance squares,
assume at most one further label has $abs(L_i (x_I))<n^(-C)$.
These two centers are the circumcenter plus or minus $ii$
times the circumradius times a real unit normal.

In each quartet order by label, temporarily calling the
entries $1,2,3,4$. Use the centers of the first three.
At each set $L_j (I)=L_j (x_I)$ and
$
 Delta_I=L_4 (I), quad sum_(i=1)^4 C_i (x_I-p_i)=0, quad C_4=1, \
 H_I=1+sum_(i=1)^3 C_i w_i^2, quad
                         w_i^3=frac(q_i,q_4 C_i).              quad (8)
$
Use the second line only at sufficiently small defects,
where the $C_i$ have polynomial upper and inverse bounds
by #logs. In applying (4) first check the defect inequality,
then test the cube choices. Optional extra spatial quartets
must also satisfy the defect inequality. Conjugate centers give
the same decision. Take $n$ sufficiently large depending on $C,B$.

Use the same rules for $w,v_I$ as before with the last
condition in (5) replaced by
$
               k_I=W_I (L(I)), quad re k_I<=abs(k_I)/2 .
$
Here $k_I!=0$ by the exterior margin. Each conjugate pair
of centers uses the same row, and we will use both
conjugate factors.

#pagebreak()
= Which subsets enter the spatial cost?

In (6) now test all sets of the following two kinds,
at arbitrary $x in CC^3$, $s>=0$ and angular intervals $J subset.eq (-pi,pi]$,
$
  {j:abs(L_j (x))<=s}, quad
  {j:L_j (x)!=0, arg L_j (x) in J}.                             quad (9)
$

*Theorem 2.* Under these hypotheses the number of
off-site equilibria of the one spatial field $F$, counted
with complex multiplicity at positive lifts, is at most
$
                  n^(O_(C,B)(n^(2/3)+K)).                    quad (10)
$
There is no test on the actual equilibrium positions.
In particular this is subexponential if $K=o(frac(n,log n))$.

For example one can instead use any order of low crossing
number for (9) and give a bound on (6) over prefixes.
If each set in (9) has at most $M$ crossings and the prefix
bound is $K_0$, take $K=(M+1)K_0$ by adding over runs.
There exists a cyclic order with $M=O(n^(2/3))$ by
the low crossing argument in #ann. Indeed each range
has bounded polynomial description in the three real
site coordinates, including the additional angular
ranges. The same $O(j^3)$ bound on the number of membership
patterns of $j$ queries applies, followed by matching
and shortcutting as on page six of #masks.

The following proof treats both theorems. The cost in
the logarithm will be
$
 L=(K+M)log n,
$
using $M=50$ for quartics and $M>=1$ an upper bound of
order $n^(2/3)$ for the chosen spatial cycle. For quartics
use the increasing order closed into a cycle. Both types
of ranges for the $L_i$ have boundedly many runs by the
degrees of $abs(Q(t))^2-s^2$ and the real polynomials testing the bounding rays.
Thus (6) on such ranges holds up to an absolute factor.

#pagebreak()
= No physical point lies on a complex curve

Use nonzero radicals $r_i^2=L_i$ in both problems, and
$1\/r_i^3$ in the field equations. Fix all the data.
If there were a positive lift on a positive-dimensional
component, take an irreducible curve through that point
and use its compact normalization. The projected position
is nonconstant because the radical choices are finite.
Use homogeneous coefficients of the quartic at fixed $A_*$
or $[1:x:x dot x]$ on the spatial quadric, and denote by
$g_i$ the homogeneous linear sections giving $L_i$.
Each has the same positive zero degree $e$.

We use the boundary computation on pages seven and eight of
#turns and pages three and four of #curves. At any zero
of any section exactly a quartet vanishes and the four
orders agree, say with value $a$. The point is finite,
at the indicated center, and $Delta_I=H_I=0$ for one list.
Indeed a largest-order group must support a relation on
the force columns. At a finite spatial contact the
incident sites lie on a circle and every three columns
are independent. The stated margins exclude any fifth.
At infinity a quartic of reduced degree cannot vanish
at four nodes, and in space the null direction excludes
a triple and then a two-site relation. The ratios of the
radicals give the cube equations. For space, the exact
identity $sum C_i L_i=0$ at a concyclic quartet, valid
as functions of position, gives the last equation $H_I=0$.

Summing $a w(I)$ over these contacts gives
$e sum_i w_i=0$. Hence $w(I)=0$ at each. Take one of
them. Its row $v_I$ makes $W_I$ meromorphic with divisor
zero on the curve, since its order is $a v_I (J)$ at any
contact and the common frame cancels. It is therefore
constant. But its value $k_I$ at this contact is outside
the positive ray, whereas it is positive at the given
lift. This proves isolation even at singular points.

#pagebreak()
= Keeping the sites and the level fixed

Vary the strengths to complex $b_i$ with
$1/(2n)<abs(b_i/q_i)<2n$. On a sign-invariant Zariski
open dense set of good strengths all lifts are simple
and number a constant $D<=2^n n^(O(1))$. Indeed in the
three position or coefficient variables the distance
cover is smooth away from zero radicals. Strengths move
the three equations independently by affine span or
Vandermonde. The universal incidence is smooth of the
dimension of strength space. Generic smoothness and
constructibility give the assertion as in #turns, even
if a generic fiber is empty. With variables $1/r_i$ the
multihomogeneous bound uses
$(2X+2Y)^n (X+3Y)^3$ at $X^3Y^n$. Discard also strengths
with any vanishing $H_I$ at the relevant contacts for
any cube list. These are proper algebraic exclusions by
variation of one entry. Intersect over all sign translates.

Choose good $b^0$ arbitrarily close to $q$. At every
unlisted quartet with $abs(Delta_I)<exp(-n^B)$ keep
$abs(H_I)>=exp(-n^B)/2$ for every list by continuity.
This is required only at $b^0$. Use closed annuli
$1/n<=abs(b_i/b_i^0)<=n$ inside the preceding range.
Every finite selection of positive lifts contributes
its full multiplicity in disjoint small neighborhoods
at all sufficiently nearby good inputs, by conservation
of number. No movement of the sites is needed.

Use $P$ for polynomial upper bounds, increasing as
necessary. We can assume $K<=n$, since beyond that the
degree bound suffices. In particular the entries of all
the rows and of $w$ are polynomially bounded. For quartics
subtract consecutive prefixes. In space each singleton
is a range by testing at a site. There are at most $n^4$
rows.

#pagebreak()
= The input from the contact disks

Write $d=min_i abs(L_i)/S$, where $S$ is the largest
absolute quartic coefficient including one, or the norm
of $(1,x,x dot x)$ in space. All $abs(L_i)/S<=P$.
We use the following estimates of #turns, pages fourteen
through sixteen, and #logs, pages four through seven.
For a sufficiently small inverse power $tau$ of $n$ every
lift with $d<=2 tau$ has a unique quartet and center with
$
 abs(Delta_I)<=P d, quad d<=abs(L_i)<=P d quad(i in I).
$
The coefficient or position distance to the center is
at most $P d$, and outside evaluations at the center
have polynomial upper and inverse bounds. These records
are locally constant in this region, which has no
positive physical lifts. In the quartic case use the
negative value at the midpoint of the last two roots
of $Q_I$, of modulus at least $1/P$.

List the centers with $abs(Delta_I)<=P_0 tau$, with
fixed $P_0$ large enough for this estimate. For each
choice of analytic exterior radicals there are 27 disks
in $z=r_h$, using $h=4$ in space. They have a common
inverse polynomial radius $r_0$. On them the inside
$r_i/z$ have polynomial upper and inverse bounds.
The remaining equation is holomorphic and has the form
$
 R(z)=Delta_I plus.minus H_I z^2+O(P abs(z)^4).              quad (11)
$
Here $H_I$ uses $b$ and the sign depends on the scalar
equation chosen. For (1) use $A_*-A(Q)$, solving the
three moments with $A$ free before this cut. These
estimates follow by solving the force equations multiplied
by $z^3$ for the three remaining radical ratios. They
hold also when $Delta_I=0$, with $z=0$ then excluded
from the lifts. All lifts in the small region are recovered
uniquely. Nonzero zeros sufficiently near zero give
distinct such lifts. A zero with $abs(z)<exp(-n)$
certainly has this property for large $n$.

#pagebreak()
= Ratios on the outer region

Take as correcting factor
$
 G=product_i abs(r_i)^(w_i)
         product_(I in cal(D)) abs(frac(W_I-k_I,1-k_I))^2 ,     quad (12)
$
using both conjugate factors in space, each squared.
A row is used even when $w(I)>=4$ if supplied. We claim
on $d>=tau/2$ that
$
               log G<=O(L), quad
         log G>=-O(L) quad "at positive lifts".              quad (13)
$
All factors ignore common scaling of the radicals.

Indeed the logarithms of $abs(L_i)/S$ range over an
interval of length $O(log n)$. Integrating (6) on their
threshold sets gives
$
 abs(sum_i w_i log abs(r_i))
       +sum_I abs(log abs(W_I)) <= O(K log n).
$
We need the phases also for complex $k_I$. For the
principal arguments of $L_i$ use the identity
$
 arg L_i = integral_0^pi
  (bold(1)_(arg L_i>u)-bold(1)_(arg L_i< -u)) dif u .
$
The sector predicates can be tested using the two bounding
rays. These are the angular tests of (9). This gives $sum_I abs(arg W_I)<=O(K)$ by reducing
the sums modulo $2 pi$.

For $W=e^(u+ii v)$ the triangle inequality gives
$
 abs(frac(W-k,1-k))<=1+2 abs(W-1)
             <=exp(O(abs(u)+abs(v)))
$
since $abs(1-k)>=1/2$. At $W>0$ the logarithm of
this factor has derivative in $u$ bounded by two,
using $abs(W-k)>=W/2$. At $u=0$ on that ray the
logarithm is zero. This proves (13).

#pagebreak()
= A sign test and a collar

Use the cycle chosen above and set
$
 Y=product_(i arrow.r j) frac(1+beta r_i/r_j,2), quad
 U_0=(D_1 L+log abs(Y)+log G)_+ ,
$
with $1-2/n<=beta<=1-1/n$. Take $D_1$ a sufficiently
large fixed constant. Use value zero when a factor
vanishes. By (13) and $abs(Y)>=beta^(n/2)$ at positive
lifts, $U_0>=2$ there. In the outer region
$U_0<=exp(O(L))abs(Y)^2$. The function is continuous
and subharmonic on local holomorphic branches, by
the logarithms of moduli and harmonicity of terms
from nonzero denominators.

Writing $Y_E$ for the product on any subset of the edges,
at $d>=tau/2$ we have
$
 av_sigma abs(Y_E (sigma r))^2 <=2^(1-abs(E)) exp(O(L)) .        quad (14)
$
Indeed edge signs are independent up to one parity
condition. The independent squared mean is at most
$max(1,abs(L_i/L_j))/2$, and the sum of absolute log
differences is $O(M log n)$ by integrating crossings.
This also works at a center on the exterior edges, those
with both endpoints off its quartet. Ignore the other
edges in the integral and integrate only between
exterior modulus bounds.

Choose a single $beta$ so all exterior factors at all
listed centers have modulus at least $n^(-12)$ for
either relative sign. One tests $O(n^5)$ numbers and
each forbidden interval has length $O(n^(-12))$. One
may test the preliminary list before shrinking $tau$.
The logarithm of the exterior product modulus then varies
by at most one in $d<=2 tau$, using the continued exterior
signs. Indeed the change per factor is at most $P tau$
by the disk bounds with powers fixed before shrinking.

#pagebreak()
= The inner modifications

At a center enable the exterior tuples for which
$
                  abs(Y_"out"(0))>=exp(-D_2 L),
$
where $Y_"out"$ is the exterior product.
Choose $D_2$ sufficiently large after fixing $tau$.
By (13) and the collar bound just proved, $U_0=0$ for the
other tuples on $tau/2<=d<=2 tau$, since the at most
eight missing factors cost only $O(log n)$ there.
The enabled fraction is at most $2^(-n)exp(O(L))$ by
(14). Thus the total number of enabled disks is at most
$exp(O(L))$, including all centers and cube choices.

Use $U=U_0$ outside $d<tau$. Inside use $U=0$ on disabled
tuples. On an enabled inner lift write $s=log(1/abs(z))$,
and let $b_I$ be the number of edges entering the quartet
from outside. For $I in cal(B)$ keep $U=U_0$. In this case
$
                          U<=P .                               quad (15)
$
Indeed
$
 log abs(Y)<=b_I s+P, quad
 sum_i w_i log abs(r_i)<=-w(I)s+P .
$
In these additive errors we allow polynomially many
logarithms with polynomial coefficients. Every row of
(5) has zero total on $I$, so its monomial has logarithmic
modulus bounded above by $P$. For the row assigned to
this very quartet, if present, the factor in (12)
before squaring is bounded by $P abs(z)^2$ at its own
center's disk. In fact all labels in it are exterior,
and dividing $W_I$ by $k_I$ gives a product of powers of
$1+O(P abs(z)^2)$, of polynomial total exponent in
absolute value. Shrink $tau$ beforehand for this estimate.
Also $abs(k_I/(1-k_I))<=2$. This gains $4s$ after squaring.
The other conjugate factor costs at most $P$ in logarithms.
Since $b_I<=4$, (15) follows.

#pagebreak()
= A floor for the remaining disks

For a disk at $I in.not cal(B)$
define a nonnegative slope
$
 p_I=max(0,b_I-w(I)+4 sum_(J in cal(D)) m_J (-v_J (I))_+),
$
where $m_J=1$ for quartics and $m_J=2$ for spatial
sites. The same rough estimates give $U_0<=p_I s+P$
on enabled inner lifts because
$
                 log abs(W_J)=-2 v_J (I) s + O(P).
$
There is no lower bound from this calculation. Even a
factor of order zero could vanish on the disk.

On these lifts use instead
$
 U=max(U_0,p_I (s-n)_+), quad
          0<=U-p_I (s-n)_+<=P .                              quad (16)
$
The upper bound absorbs $n p_I$, which is polynomial.
Here $z=r_h$ is a nonzero radical, so $s$ is harmonic
on local branches. The floor vanishes on the collar
where $s=O(log n)$. The tuple and center are locally
constant there. Thus all modifications give a continuous
subharmonic test on local branches. Compare the radial
floors of #surf. We allow a crude upper slope here since
we never need a matching lower estimate for the
uncorrected test.

For each enabled disk in (16), its total floor is $p_I$
times
$
 Y_R=sum_(R(z)=0, 0<abs(z)<rho) log frac(rho,abs(z)),
                       quad rho=exp(-n).
$
These nonzero zeros are all distinct inner lifts on
good inputs, by the disk coordinates. We emphasize the
omission of the origin even when the incidence is exact.

#pagebreak()
= The logarithm to subtract

For each disk in (16) put
$
 c_R=cases(Delta_I & Delta_I!=0, H_I & Delta_I=0).
$
Then
$
 Y_R<=log frac(1,abs(c_R))+P quad "throughout the annuli",
 \ Y_R>=log frac(1,abs(c_R))-P quad "at" b^0 .              quad (17)
$
Hereafter polynomial bounds may also depend on $B$.
The first inequality follows from Jensen on radius
$rho$, dividing $R$ by $z^2$ at an exact incidence.
The resulting constant term there is $plus.minus H_I$,
nonzero at good inputs, and the disk function is
polynomially bounded in either case by (11).

For the second inequality nonnegativity suffices unless
$0<abs(Delta_I)<exp(-n^B)$. In that case
$abs([z^2]R)>=exp(-n^B)/2$ at $b^0$. Some point on
$abs(z)=rho/2$ has $abs(R)>=rho^2 exp(-n^B)/8$ by
Cauchy's estimate. Normalize $R$ by a polynomial upper
bound on the disk. Its nonpositive log modulus at
that point is at most one third of the circular mean
of this logarithm at $rho$, by the Poisson inequality
and the lower density $1/3$. The mean is therefore at
least $-P$. Jensen gives (17). Boundary zeros are
allowed by the logarithmic integral formula or by
limits. In particular the error does not use an upper
bound on $log(1/abs(Delta_I))$.

Set
$
 J=sum_("disks in" (16)) p_I log frac(1,abs(c_R)).
$
It is locally pluriharmonic on good inputs. The enabled
exterior tuples are fixed, and continuation can only
permute the complete sets of cube choices. The correction
for an exact incidence is allowed to vary with the
strengths. No division by a slope occurs, including
when a positive slope is arbitrarily small.

#pagebreak()
= Recovering the count

Let $T$ sum $U$ over the $D$ simple lifts at good inputs,
$T_"out"$ the part on $d>=tau$, and $N_"in"$ the number
of enabled inner lifts. Put $Z=(T-J)_+$. By (15) through (17)
$
 Z<=T_"out"+P N_"in"+exp(O(L)).
$
Flipping strengths and radicals together permutes the
fibers without changing positions. Hence (14), the bound
on $U_0$ outside and the enabled fraction inside give
$
                       av_sigma Z(sigma b)<=exp(O(L))
$
throughout the annuli, since $D<=2^n P$. This pays for
the actual number of inner lifts only after averaging.
The constant errors per disk were summed just over enabled
disks.

On good inputs $Z$ is continuous, nonnegative and separately
subharmonic. We recall the step of #ann. When the pair mean
of $f(z),f(-z)$ on $1/R<=abs(z)<=R$ is bounded by $H$,
for such a function with finitely many punctures, one has
$f(1)<=(1+4/(R+1))H$ at good $1,-1$. On the right
half-annulus compare the mean of $f(z),f(overline(z))$ with
$
           H re(1+frac(2z,R+z)+frac(2,1+R z)).
$
The majorant is at least $H$ on the imaginary boundary
and $2H$ on the two circular arcs. Boundedness by $2H$
allows the punctures and their reflections by removability.
Use this on each remaining sign average, with
$z=b_i/b_i^0$ and $R=n$. Each line through a good input has
finitely many exclusions. Removing all signs costs at most
$exp(4)$.

Thus $Z(b^0)<=exp(O(L))$. The floors and the lower bound
in (17) give $T_"out"(b^0)<=Z(b^0)+exp(O(L))$. Every selected
positive lift has $d>2 tau$ and test at least two. Nearby
lifts contribute at least one by continuity. Conservation
of number proves (7) and (10).

#pagebreak()
= A full-rank family

The preceding monomials cannot treat all contacts even
in some regular arrangements. Here is a different argument
using two charges at a time.

Let $n=3m$ with sites in aligned equilateral triangles
$
              p_(l a)=(s_l u_a,z_l), quad 1<=l<=m,
                       quad a=1,2,3 ,
$
where $s_l>0$, heights are distinct and $u_a$ are the
vertices of a regular triangle on the horizontal unit
circle. Keep the spatial size, separation, triangle and
five-site bounds of Theorem 2. Assume that except for
$
          (l a,l b,j a,j b), quad a!=b, quad l!=j ,          quad (18)
$
every quartet has $abs(Delta_I)>=n^(-C)$. In each triangle
assume the three charges all have the same sign. Different
triangles may have opposite signs and all magnitudes in
the allowed range may vary independently.

*Theorem 3.* There is $D_0=D_0 (C)$ such that for all
sufficiently large $n$, even after arbitrary individual
site displacements by at most $n^(-D_0 n)$, the entire off-site
equilibrium count with complex multiplicities at positive
lifts is bounded by
$
             exp(O_(C)(frac(n (log log n)^2, log n))).              quad (19)
$
No spread condition on the levels is used. In particular
they may all be in a square of side $n^(-A)$ in the parameter
plane for fixed $A>0$ with correspondingly adjusted $C$.

The quartets (18) are concyclic. Their parallel edges have
a common perpendicular bisector in their plane. The
dependence is proportional to $(s_j,-s_j,-s_l,s_l)$.
Thus equal absolute strengths on each level give $H_I=0$
for one cube list. If $v$ has zero sum on each such quartet,
then $y_l=v_(l a)+v_(l b)$ satisfies $y_l+y_j=0$ on
all distinct levels. Hence $y_l=0$ for $m>=3$, and all
three pair sums give $v=0$. Each label occurs equally often,
so a zero-sum $w$ nonnegative on those quartets also vanishes.

#pagebreak()
= Geometry of the stacks

The hypotheses are nonempty even with the indicated
clustering. For instance choose all $s_l,z_l$ independently
on a rational grid of polynomial spacing in a small square
around $(1/2,1/4)$, with at least $n^8$ choices for each
coordinate. We may shrink this square in advance by any
fixed inverse power of $n$. We can have all radii and all
heights distinct. A line through two sites meets a singleton
level's prescribed vertical line at most once, since the
horizontal positions are distinct. Conditioning on the
other heights handles all triples involving different levels.

For a quartet with a singleton level, three noncollinear
sites determine a circle, meeting that same vertical line
at most twice. A quartet on two levels with two labels
each and nonparallel edges cannot be coplanar. Five
concyclic sites would contain a quartet outside (18).
Union bounds therefore give the exact incidences required.
All nonzero margins are inverse polynomial by the
fixed-size rational Gram formulas on the last page of
#masks. In particular the squares of the contact defects
in modulus are rational of polynomial height. This gives
the claimed arrays with a suitable $C$.

After the displacements the defects of (18) may be
zero or arbitrarily small, with no lower bound relative
to the displacement. We use the original mirrors as
local charts and interpolate corrections at the new
contact centers. The interpolation costs $n^(O_(C)(n))$
and accounts for the displacement scale in the theorem.
On the exact stack the corrections vanish.

#pagebreak()
= Perturbed mirror planes

Use $p_i^0$ for original positions, $p_i$ for the perturbed
ones and $epsilon<=n^(-D_0 n)$ for the largest displacement.
We will take $D_0=D_0 (C)$ large enough. Use $L_i$ for
the new squared distances, $Z=(1,x,x dot x)$, $S=norm(Z)$
and $d=min_i abs(L_i)\/S$. Keep the strengths $q_i$ and
vary the complex coefficients $A_i$ over
$
          1/(2 log n)<=abs(A_i/q_i)<=2 log n .
$
The estimates for $d$ on page ten apply with relaxed
margins. Indeed the center of each triple and every
evaluation there move by at most $P epsilon$, by the
Gram formulas. In considering $d$ sufficiently small,
we may reorder the four small labels as we wish by (3)
in #logs. For (18) use $a<b$, $l<j$ and centers at
the triple $(l a,l b,j a)$.

Write $H_(a b)=(u_a-u_b) dot x_"hor"$ and
$t_(a b)=abs(H_(a b))/S$. Then
$
 L_(l a)-L_(l b)=-2s_l H_(a b)+O(epsilon S).
$
At a deep contact of type $a,b$ we therefore have
$t_(a b)<=P (d+epsilon)$ since $s_l>=1/P$. The other
two $t$ values are at least $1/P$ by the exterior
margin on the third vertex of this triangle. Here
$S<=P$. Choose a fixed $D$ large enough that $d<n^(-D)$
always gives such a contact of type (18), with all
exterior $abs(L_i)/S>=n^(-D)$. All physical lifts have
$d>=n^(-D)$.

Choose a sufficiently small inverse power $eta$ after $D$.
In $t_(a b)<=2eta$ only type $a,b$ is possible at this
depth. Thus if $c$ is the third vertex index, $L_*=L_(1 c)$
has $abs(L_*)/S>=n^(-D)$ throughout this tube on the lifts.

#pagebreak()
= Interpolation in one tube

At the two chosen centers for each pair of levels of
type $a,b$, we can prescribe arbitrary complex values of
modulus at most $P epsilon$ by a polynomial of degree at
most $m$ in the five coordinates $Z/L_*$. On lifts in the
tube its modulus is at most $epsilon n^(O_(C)(n))$,
and the same bound holds for its first derivatives in
$x$ on inverse polynomial balls about all these centers.

To interpolate at one center $x_I$ use
$
                 product_(k in.not {l,j}) frac(L_(k a),L_*) .
$
Every other pair of levels includes one of those $k$,
and its defining triple includes $k a$. The product
thus vanishes there. At $x_I$ every factor has modulus
and reciprocal at most $P$ by the exterior margin.
Multiply by one further affine linear polynomial in
$Z/L_*$ separating the two conjugate centers, and
normalize to take value one at $x_I$. For instance
subtract the chosen coordinate of the conjugate
center. Some coordinate difference has modulus at least
$1/P$, since $x$ is recovered by division by the first
coordinate and the two centers are separated by twice a
circumradius. Every $L_i$ is linear in $Z$, so expansion
and summation cost $n^(O_(C)(n))$. This proves the claim
since the arguments have polynomial size, also on
smaller balls around all centers.

Use such a polynomial $f$ taking values
$-frac(H_(a b)(x_I),L_* (x_I))$ and put
$
                H'_(a b)=H_(a b)+L_* f(Z/L_*).
$
These prescribed values have the required bound because
the original centers lay on the mirror. Then
$abs(H'_(a b)-H_(a b))/S<=epsilon n^(O_(C)(n))$ in the
tube. On deep lifts there,
$
                    abs(H'_(a b))<=P d ,
$
by the zero at the chosen center, the derivative bound
and the position estimate on page ten. Here and below
take $D_0$ large enough to absorb the displayed costs.

#pagebreak()
= Correcting the pair sums

At each center of type $a,b$ take the coefficients $C_i$
in (8) for the specified order. For each level $k$ interpolate
a polynomial $f_k$ taking value zero unless $k$ is incident,
in which case prescribe
$
                  -1-frac(C_(k b),C_(k a)).
$
This costs only $P epsilon$ in the prescribed values by
the original affine relation and the inverse matrix bounds
for each perturbed triple. In the tube let
$
 B_(a b)=product_(k=1)^m frac(
 abs(A_(k a) (1+f_k (Z/L_*))
          +A_(k b) (r_(k a)/r_(k b))^3),
 max(abs(q_(k a)),abs(q_(k b)))) .
$
At levels with both normalized squared moduli at least
$n^(-D)$ the factors are at most $6 log n$, since the
two squared distances are close in relative error
by the mirror identity and the choice of $eta$.
At a physical lift at $q$ they are each at least
$1/2$ by the common sign on the level and
$abs(f_k)<=epsilon n^(O_(C)(n))$. These statements hold
for $eta$ small and $D_0$ large, depending only on $C$.

At $d<n^(-D)$ the two incident levels each give at most
$P d$. In fact writing $lambda_i=A_i/r_i^3$, we have
$
            frac(lambda_(k b),lambda_(k a))
                   =frac(C_(k b),C_(k a))+O(P d) .
$
Divide the force equation by $lambda_(k a)$ and solve for
the remaining three ratios. The exterior terms after
division cost $O(P d^(3/2))$, and the three-column inverse
and the remaining force column differ from their center
values by $O(P d)$. The interpolant also differs from
its center value by $O(P d)$. Thus the stated factor bound
follows from the prescribed cancellation. This step uses
the common input on the entire lift.

#pagebreak()
= Two nested collars

Write $R=(product_i abs(L_i))^(1\/n)$,
$G=abs(H_(a b))/R$, and $G'=abs(H'_(a b))/R$.
Set $E=exp(-C_0 n log log n)$ with $C_0$ a sufficiently
large constant. Compare
$
 O_(a b)=G^4, quad I_(a b)=max(delta (G')^3,E B_(a b)^2).
$
Use the first expression for $t_(a b)>=eta$, the second
for $t_(a b)<=eta'$, and their maximum in between,
calling this function $U_(a b)$. Here $delta$ and
$eta'<eta$ are inverse powers of $n$ chosen in that order.

At $t_(a b)=eta$, $G>=eta/P$ and $G'/G$ is between $1/2$
and two. Thus the first expression dominates for
sufficiently small $delta$, using the uniform bound
$B_(a b)<=P (6 log n)^m$. At $t_(a b)=eta'$ we still
have the same ratio bounds. Also $G<=P eta'$ with a power
independent of the choice of fixed exponent in $eta'$,
for sufficiently large $n$. Indeed at a deep lift
$d>=eta'/P$ by the mirror estimate and the smallness
of $epsilon$, and
$
                     R/S>=d^(4/n)/P
$
by the four small labels and the exterior bounds.
Here $(eta')^(-4/n)<=2$ for large $n$. At other lifts
$R/S>=n^(-D)$. Hence choosing $eta'$ sufficiently small
makes the second expression dominate on this inner
interface. Both comparisons may be taken strict.
This proves continuity of the gluing. The thresholds
involving $S$ are used only to select the expressions.

Locally each expression is a maximum of absolute values
of holomorphic functions, using local branches for
nonzero denominators. Consequently products of the
$U_(a b)$ and their positive powers are subharmonic
on each holomorphic disk in the incidence.

#pagebreak()
= Decay at every contact

Put $U=product_(a<b) U_(a b)$.
At physical lifts of the initial strengths
$
                      U>=exp(-O_(C)(n log log n)),
$
using the physical factor bounds in the tubes and the
threshold elsewhere. At all complex lifts with $d>=n^(-F)$
we have $U<=P$ for any fixed sufficiently large $F$.
Fix $F>D$ so large that $d<n^(-F)$ puts the matching
pair inside its inner interface, with neither of the
other two pairs in its tube. Then
$
                  U<=P d^(3-44/n).                           quad (20)
$
Indeed $R>=d^(4/n)/P$, so the matched factor is bounded
by $P d^(3-12/n)$ using $abs(H'_(a b))<=P d$ and the
bound $E B_(a b)^2<=P d^4$ from the two incident levels.
The other two factors are at most $P d^(-16/n)$ each.

This proves complex isolation of every positive lift.
On the compact normalization of a hypothetical curve
through it, $U$ is bounded subharmonic off the finitely
many punctures, so it extends subharmonically by upper
limits and is constant. At some puncture there is a zero
of one of the distance sections, as on page eight. There
$d$ tends to zero, so the constant is zero by (20),
contradicting the physical lower bound.

We may now count using generic strengths arbitrarily
near $q$ with sites fixed, including the perturbed sites.
If the perturbed sites fail to span, first move them by an
arbitrarily small amount to get full span. Conservation
of number still applies. Allow twice the displacement
bound in all the preceding estimates.

On the annuli the product $U$ does not change when one
simultaneously flips any strengths and corresponding
radicals. Indeed the complex quantity inside the
absolute value at a level changes just by the sign
of its $a$ entry, regardless of the $b$ sign.

#pagebreak()
= The fractional power and the signs

Use the spatial cycle for (9) and $Y$ of page twelve,
say with $beta=1-1/n$. Now use
$
        p=32 frac(log log n, log n), quad
                       T=(abs(Y) U)^p .
$
It is continuous and subharmonic on local branches.
Indeed products of the maxima are maxima of the
products, and a positive power of a holomorphic modulus
is subharmonic. At the given positive lifts it is at
least $exp(-O_(C)(frac(n (log log n)^2, log n)))$.

At $d<n^(-F)$ omit all edges
incident to the contact quartet, at most eight.
Their absolute product is at most $P d^(-2)$ because
at most four enter from outside and the four small
squared moduli are comparable up to powers of $n$.
Thus (20) pays for these omissions for all large $n$.
At $d>=n^(-F)$ keep the entire cycle.

On the kept edges, summing over edges $j arrow.r k$,
$
 sum (abs(log abs(L_j/L_k))+abs(arg(L_j/L_k)))
                       <= O_(C)(n^(2/3) log n).                 quad (21)
$
Indeed integrate crossings of modulus thresholds between
the retained normalized bounds and of angular intervals
as on page eleven. For arguments use
$abs(arg(L_j/L_k))<=abs(arg L_j-arg L_k)$.
Consequently all but $O_(C)(n^(5/6) log n)$ kept edges
have summand at most $n^(-1/6)$. On each such edge
one relative sign yields a factor of $Y$ bounded by
$O(n^(-1/6))$ since the ratio of squared radii is that
close to one. After the power $p$ this is at most
$(log n)^(-4)$ for large $n$. The larger of the two factors
in absolute value is bounded after powering by
$exp(p abs(log abs(L_j/L_k))/2)$, on every kept edge.

#pagebreak()
= Summing the stack estimate

Independence up to the one parity constraint
now gives
$
 av_sigma T(sigma A,x,sigma r)
 &<=2^(-n) exp(O_(C)(n^(5/6) log n+n/(log n)^4
                        + p n^(2/3) log n)) \
 &<=2^(-n) exp(O_(C)(frac(n,log n))).
$
Each ordinary kept edge contributes at most half its
upper bound from (21) times $1+(log n)^(-4)$. Each
exceptional edge loses that half. The polynomial costs,
including the compensation on the omitted edges, enter
only once, and the parity constraint costs at most two.

Sum over the at most $2^n P$ simple lifts. Apply the
comparison on page sixteen around good inputs arbitrarily
close to $q$, with $R=log n$. Removing all the sign
averages costs at most $exp(4n/(log n))$. Conservation
of number at the isolated positive lifts and the stated
lower bound on $T$ prove (19).

The full-rank example thus permits a subexponential
count for clustered levels, even when all three families
of contacts occur at once. The gain uses the two
inverse cubes for the *same* variable input in each
pair. Their corrected sum is small relative to either pole
at a contact. It is large relative to the larger term
on the physical sheet because of the signs. Opposite
signs of equal magnitude can give zero on the mirror,
so this argument does not recover the independent
within-level signs allowed under spread assumptions
in #stacks and #near.

For the original quartic question, a balanced collection
of contacts need not admit (5). On the constant line in
the last section of #arcs the exterior node evaluations
are equal within each of the other quartets. Every row
neutral on each quartet and supported off the chosen
one has value one there. The cost of (7) has no
dependence on the gaps in (4), but the existence and
variation of the rows remain genuine restrictions.
