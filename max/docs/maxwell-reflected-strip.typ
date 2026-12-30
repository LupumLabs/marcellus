#set document(title: "Opposite reflected charges on a parabola")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.73in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let hull = link("maxwell-distance-hull.typ")[distance hull estimate]
#let strip = link("maxwell-parabolic-strip.typ")[two-contact estimate]
#let av = math.op("Avg")
#let ii = math.upright("i")

= Opposite charges across a reflection

Place $n=2m$ sites on the parabola in reflected pairs
$
             p_(i,+)=(a_i,u_i,0), quad
             p_(i,-)=(-a_i,u_i,0), quad u_i=a_i^2,
$
with $0<a_1<...<a_m<=1$. Give them real strengths
$q_i,-q_i$, respectively. We count real roots
of the Coulomb field
$
   sum_i q_i (frac(x-p_(i,+),norm(x-p_(i,+))^3)
                     -frac(x-p_(i,-),norm(x-p_(i,-))^3))=0
$
off the plane of the sites, writing $x=(X,Y,Z)$ and
requiring $Z!=0$.

The pair sum in the #strip can vanish at *every* pair
in this problem. We instead keep opposite strengths
when varying the input near $X=0$. This leaves half
the independent sign changes. To match this loss we
count complex roots on a part of the graph where the
two choices of distance root in each pair agree near
the reflection plane. The required estimate on these
roots holds on average over nearby complex inputs.

For a class of reflected arrays with quadratically
many contact quartets we obtain a polynomial count.
No lower bound on nonzero $abs(X)$ is used. The
special form of the charges is essential to this proof.
This is a paper argument.

#pagebreak()
= Two versions of the count

Write $t_j$ for the list of all $n$ signed parameters
$plus.minus a_i$. Fix $A,B>=1$ and suppose
$
    abs(t_j-t_l)>=n^(-A) quad (j!=l), quad
                  n^(-A)<=abs(q_i)<=1 .                       quad (1)
$
Consider quartets $I$ of distinct labels with
$
                    abs(sum_(j in I)t_j)<=n^(-B).
$
Call a quartet reflected if it consists of two whole
pairs. Let $h_*$ be the largest gap of the ordered
angles $arccos t_j$ including the endpoints $0,pi$.

*Theorem.* For sufficiently large $n$, assume one
of the following conditions.

+ Every tested quartet is reflected.
+ For $C h_* log n<=delta<=1$, with $C$ sufficiently
  large depending on $A,B$, every tested quartet which
  is not reflected satisfies
  $
       min_(sigma in {plus.minus 1}^I)
             abs(sum_(j in I) sigma_j sqrt(1-t_j^2))>=delta .
  $

Then the number of isolated physical roots with
$Z!=0$ is at most
$
                     n^(O_(A,B)(1/delta)),                    quad (2)
$
using $delta=1$ in the first case, with no mesh
condition in that case. At $X!=0$ every such root is
complex isolated, and (2) counts its complex local
multiplicity as well.

On $X=0$ the last theorem of the #hull already gives
at most $m(m-1)$ isolated roots with $Z!=0$. The
restriction to isolated physical roots there matters
since the paired charges can give real curves.

#pagebreak()
= Example and plan

For examples under the first condition choose $m$
positive parameters on a grid of spacing $n^(-8)$
in $[1/4,3/4]$, avoiding every coincidence and every
zero sum on a quartet other than two opposite pairs.
Indeed each forbidden equation has some nonzero
coefficient in the free parameters. Conditioning
on the others gives probability $O(n^(-8))$ for
each equation and there are $O(n^4)$ of them.
Use $B>8$ and take, for example, $abs(q_i)=1$.
Any two opposite pairs give a four-site circle in
the site plane by the quartic distance formula.

The example at the end of the #strip gives the
second geometry with both kinds of quartet present
at every label. Here give opposite signs within
each pair, keeping the magnitudes prescribed there.
Its leading resonances persist, since the squares
of the real cube roots used in that test are unchanged.

We give the proof in three steps.

+ Near the reflection plane, two divided force rows
  give a finite family with a parameter measuring
  displacement. At parameter zero they use only $m$
  radicals, even when counted with multiplicity.
+ On this family apply Jensen's formula to one more
  row. We need a lower bound in logarithmic mean
  for the values of the last row at the central fiber.
  We obtain it by a net and independent linear
  conditions on strengths, treating the line at
  infinity separately.
+ Away from the reflection plane we have a test
  allowing all strength signs. We combine it with
  the preceding mean bound using a second annulus
  comparison with pair signs, now preserving the
  given symmetry.

#pagebreak()
= Coordinates for the three rows

Use complex positions, the bilinear square, and all
choices of nonzero radicals. The monic quartic at a
position is
$
             Q(T)=T^4+(1-2Y)T^2-2X T+D,
             quad D=X^2+Y^2+Z^2.
$
We work in independent variables $X,Y,D$. On the
open graph $r_j^2=Q(t_j)!=0$ with strengths $c_j$
the equations are
$
              sum_j frac(c_j (1,t_j,t_j^2),r_j^3)=0 .         quad (3)
$
These are equivalent to the field equations where
$Z!=0$, by invertible row operations using the last
component. The change to $X,Y,D$ is locally invertible
there and each solution gives at most two positions.

Write $P$ for bounds $n^(O_(A,B)(1))$, which may change
at each occurrence. Use
$
 S=max(1,abs(X),abs(Y),abs(D)), quad
    u=abs(X)/S, quad d=min_j abs(Q(t_j))/S .
$
This scale is equivalent up to absolute constants to
the scale in the #strip by $Z^2=D-X^2-Y^2$.
In (3) one may have $Z=0$, and the three rows still
imply the three field equations. Thus the geometric
bounds of that paper apply to all these lifts. The
proofs using $Q/S$ work with our scale directly.

We will need both independent strengths and
$
                c_(i,+)=b_i, quad c_(i,-)=-b_i .
$
Allow $1/(16n^2)<=abs(c_j/q_i)<=16n^2$ for either
label $j$ of pair $i$. These polynomial bounds
accommodate two successive comparisons on annuli
of radius $n$ and small perturbations of the inputs.

#pagebreak()
= Agreeing choices near the plane

Homogenize the position to $[h:X:Y:D]$ and set
$
 R_i&=h (u_i^2+u_i)-2 Y u_i+D, \
       r_(i,+)^2&=R_i-2 a_i X, quad
       r_(i,-)^2=R_i+2 a_i X .
$
When $abs(X)$ is sufficiently small relative to all
$abs(R_i)$ we say the signs agree if for every $i$
$
                abs(r_(i,+)/r_(i,-) - 1)<1/2 .               quad (4)
$
For these ratios only neighborhoods of $1,-1$ occur,
so agreement is both open and closed locally.
Under the paired inputs and (4) use the functions
$
 K_i &= frac(b_i,X) (r_(i,+)^(-3)-r_(i,-)^(-3)) \
     &= frac(4a_i b_i (r_(i,+)^2+r_(i,+)r_(i,-)+r_(i,-)^2),
          (r_(i,+)+r_(i,-))r_(i,+)^3 r_(i,-)^3), \
 H &=sum_i a_i b_i (r_(i,+)^(-3)+r_(i,-)^(-3)) .
$
For nonzero $X$ the three equations (3) become
$
                   sum_i K_i=sum_i u_i K_i=H=0 .             quad (5)
$
Use the second expression for $K_i$ across $X=0$.
At that plane write $r_i=r_(i,+)=r_(i,-)$, so that
$
               K_i=6a_i b_i/r_i^5, quad r_i^2=R_i .
$

We now study the first two equations of (5) for fixed
ratios $X/L=rho$, with $L$ any one of $h,Y,D$.
For the projective family impose $X=rho L$, allowing
$L=0$ too.

#pagebreak()
= A fixed boundary for the family

Normalize $max(abs(h),abs(Y),abs(D))=1$ and take
$
          tau=n^(-F), quad abs(rho)<=n^(-G), quad G>2F
$
for sufficiently large fixed $F$ and then $G$. In
this chart use the homogeneous version
$d=min_(i,plus.minus) abs(r_(i,plus.minus))^2$.
On $d>=tau/2$ the ratios in (4) are within $O(n^(F-G))$
of one of the two signs.

For signs agreeing there are *no solutions* of the first
two equations of (5) with $tau/2<=d<=2tau$.
Indeed $R_i$ is the value at $u_i$ of a quadratic with
at least one coefficient bounded below in modulus.
Three such values smaller than a suitable inverse
power of $n$ would contradict quadratic interpolation,
since the $u_i$ have inverse polynomial gaps by (1).
Thus outside at most two levels $abs(K_i)<=P$, with
powers independent of $F,G$, by page five.

On the other hand at the level realizing $d$, the
second expression on page five gives
$
                         abs(K_i)>=d^(-5/2)/P .
$
Here $a_i>=n^(-A)/2$, the two radii are close relative
to their common size, and the numerator in parentheses
is comparable to that size squared. The columns
$(1,u_i)$ at the exceptional levels have a left
inverse of polynomial norm, also independent of
$F,G$. The two equations bound the large entry by
$P$, a contradiction.

The same conclusion holds when only $abs(X)<=n^(-G)$
is given in this normalization. We also fix $F$ large
enough that every physical solution of (3) has
$d>2 tau$, by the real distance bound of the #hull.

#pagebreak()
= A finite family of two equations

For fixed $L$ and $b$ take all projective solutions
of the first two equations of (5) at $X=rho L$ with
$d>=tau$ and signs agreeing. Use projective radical
coordinates $[r_(1,+):r_(1,-):...:r_(m,-)]$. Indeed the
pair averages of their squares recover $R_i$ and hence
$h,Y,D$ linearly using three distinct levels. Imposing
all the squared equations then gives the required
cover of the projective position, without a choice of
common scale. The simultaneous sign reversal has
already been divided out. At the points we use, the
cover is locally a disjoint union of graphs over
$[h:Y:D]$ since the radicals are nonzero. This also
holds with $rho$ varying.

The selected set is proper over the open disk
$abs(rho)<n^(-G)$. In fact it is closed over compact
subdisks in projective space, and no boundary can
occur in either of the two selection conditions by
page six. It cannot meet $h=Y=D=0$, since then all
the squares would vanish. Each fiber is finite.
Indeed it is a compact complex analytic subset of the
affine chart $r_(1,+)!=0$ and therefore zero-dimensional.

Count each point with its local multiplicity for
the two equations on the smooth surface. Their
total $N$ is constant over the disk by conservation
of number. At zero the cover has projective coordinates
$[r_1:...:r_m]$ satisfying $m-3$ quadratic relations
on the squares. After clearing the fifth powers the
two further equations have degree $5(m-1)$ each.
Thus by Bézout, counting isolated intersections only,
$
                   N<=2^(m-3) (5(m-1))^2 .                   quad (6)
$
The quadrics cut a smooth surface with the indicated
scheme structure where used, since the projective
squaring map is locally invertible there.

#pagebreak()
= A product in the displacement parameter

On this family form the product $f(rho)$ of
$
                        H_*=r_(1,+)^3 H
$
over each fiber, repeating points by their two-row
multiplicities. This function is intrinsically defined
since $H_*$ is independent of the common scale.
It is holomorphic and bounded by $P^N$. We recall
the multiplicity detail.

Locally the two equations cut out a complete
intersection curve in the smooth three-dimensional
cover. Indeed the fibers are finite, so at each
point the two equations together with the parameter
minus its value give a system of parameters, hence
a regular sequence. Properness and finite fibers give
a finite analytic map. Its local algebra over the disk,
including any nilpotents, is torsion free by that
regular sequence and hence free locally over the
one-dimensional regular local ring. The determinant
of multiplication by $H_*$ is the stated product.
On a fiber the algebra is a sum of the local algebras,
and each multiplication acts by its value plus a
nilpotent on that summand.

If $f$ is not identically zero, the order of a zero
is the sum of the local multiplicities of all three
equations over it. Indeed by elementary divisors it is
the length of the cokernel, obtained by adjoining
$H_*=0$. This proof also applies to a nonreduced
two-row family. For empty fibers take $f=1$.

We will use Jensen's bound for the number of zeros in
$abs(rho)<=n^(-G)/4$. If $f(0)!=0$, the bound is
$
                 frac(N log P-log abs(f(0)),log 2)           quad (7)
$
by using radius $n^(-G)/2$. It remains to estimate
the negative logarithm on average.

#pagebreak()
= Three linear conditions at parameter zero

Let $b_i$ be independent, uniform with respect to area
in disks of radius $abs(b_i^*)/8$ centered at numbers
$b_i^*$ satisfying $1/(2n)<=abs(b_i^* /q_i)<=2n$.
All bounds below are uniform in these centers.
At $rho=0$ put
$
              M_j=sum_i frac(a_i b_i u_i^j,r_i^5)
                        quad (j=0,1,2).
$
By page five, the first two rows require $M_0=M_1=0$.
Also
$
         H=2(h M_2+(h-2Y) M_1 +D M_0).                       quad (8)
$
The coefficient $h$ may approach zero, so testing all
three moments with a fixed threshold would miss a case.

In any of the three charts normalize a largest coordinate
among $h,Y,D$ to one. For $d>=tau/2$ each row is of
polynomial norm on the bounded region $max(abs(h),abs(Y),
abs(D))<=2$. At any fixed point and any choices of the
$m$ roots, the probability that the first $s$ moments
starting with $M_0$ are all at most $v$ in modulus is
at most
$
                         P v^(2s), quad s=2,3 .               quad (9)
$
Indeed condition on all but the first $s$ inputs.
Their coefficient matrix is a Vandermonde times an
invertible diagonal. Its inverse has polynomial norm
by (1) and the upper bounds on the radicals. The disk
densities are bounded by $P$, giving (9) by volume.

On balls of a sufficiently small inverse polynomial
radius about points with $d>=tau$, continue each root
analytically. The rows and their first derivatives
are bounded by $P$ there by the formulas and the
lower bounds on $abs(R_i)$.

#pagebreak()
= The estimate near infinity

For $0<v<1$, ask whether some central fiber point
has $abs(H_*)<=v$. We show the probability is at most
$
                         2^m P v^(1/2).                      quad (10)
$
It is enough to consider $v$ below a sufficiently
small inverse polynomial, since the bound may be
increased freely by polynomial factors.

First consider $abs(h)>=v^(1/4)$ in the normalized
charts. Then (8) and $abs(r_1)^2>=tau$ give
$abs(M_2)<=P v^(3/4)$. Use a net in the two complex
coordinates with mesh a small inverse polynomial
times $v^(3/4)$. It has at most $P v^(-3)$ points
and we need only those with distance moduli at least
$tau/2$. At a nearby net point, for one of at most
$2^m$ root choices all three moments have modulus
at most $P v^(3/4)$. By (9) the probability is at
most $2^m P v^(3/2)$ after summation.

For $abs(h)<v^(1/4)$ use the chart $Y=1$ or $D=1$
and project to $h=0$. Continue the roots there and
then to a net on that line, now of mesh a small
inverse polynomial times $v^(1/4)$. Only
$P v^(-1/2)$ points are needed. Both $M_0,M_1$
have modulus at most $P v^(1/4)$ for one of the
choices at such a point. The two-row bound in (9)
gives $2^m P v^(1/2)$ in total.

This proves (10), including at actual points of the
line at infinity. The density estimate was used for
complex input disks. The same argument with real
intervals of strengths would have different powers.

#pagebreak()
= Mean count of agreeing lifts

It follows that $f(0)!=0$ almost surely. The maximum
of $log^+(1/abs(H_*))$ on the central fiber, taken as
zero on an empty fiber, has expectation $O(m+log n)$.
Indeed integrate the smaller of one and
$2^m P e^(-t/2)$ over $t>=0$ by (10).
Thus (6) and (7) give an expected bound
$
                          2^m P                              quad (11)
$
for the number of three-row intersections over
$abs(rho)<=n^(-G)/4$ in this family.

Take $eta=n^(-G)/16$. Every monic solution of (3) with
paired inputs and
$
          0<u<=2eta, quad d>=tau, quad "signs agreeing"       quad (12)
$
is accounted for by one of the three choices of $L$.
Indeed choose a largest coordinate among $1,Y,D$.
Then $abs(X/L)=u$ and the normalization in the
projective family gives exactly the monic value of
$d$ in page four. This chart recovers $rho$ and
has $h!=0,L!=0$. Thus the correspondence is locally
invertible up to the two common signs on returning to
monic lifts. We can use (11) with an extra factor six
and count multiplicities. In particular (11) holds
for (12) as well with a changed $P$.

We may also include the points at $X=0$ satisfying
the three *divided* equations (5). Their expected
number is zero by (10). Conditions (4) and (12) concern only part of the
complex cover, and (11) is an average. We next
explain how to use this bound at a given real input.

#pagebreak()
= The estimate allowing all signs

On the cycle in increasing order of all $n$ parameters
use
$
                       Y_0=product_(j arrow.r l)
                                abs((1+r_j/r_l)/2).
$
It is at least one at positive lifts. We need a function
$U_1$ on the lifts with *independent* strengths in the
range on page four, with the properties below.

+ It is continuous, nonnegative and subharmonic on
  holomorphic disks of lifts. It vanishes throughout
  $d<tau'$ for some $tau'<tau$ with $1/tau'<=n^(O_(A,B)(1/delta))$.
+ It is at least two at physical roots with $u>=eta$.
  On $eta/2<=u<=2eta$, $d>=tau$ it is at least
  $(Y_0^2-1/2)_+$, also at complex positions.
+ It is at most $n^(O_(A,B)(1/delta)) Y_0^2$ on
  $d>=tau'$.

Here $s_+=max(s,0)$. These properties follow by
a simplified version of the #strip. We give details
because the two distance cutoffs are used in a
different order here.

Use the four small labels in (6) of that paper when
$d<=2tau_1$. For $tau_1<tau$ a sufficiently small fixed
inverse power, their sum
is at most $n^(-B)$ in absolute value by the cubic
coefficient. In the reflected case $u<=P d$ by the
linear coefficient, with powers independent of $tau_1$.
In particular when every tested quartet is reflected,
this estimate holds throughout $d<=2tau_1$.

#pagebreak()
= Building the first function

In the angular case use $R,J$ of (8) and (9) of the
#strip, with its parameter $k=ceil(frac(K log n,delta))$.
In the purely reflected case take $J=1$ and instead
use $R=(product_j abs(Q(t_j)))^(1/n)$.

Use the expression
$
   W=abs(X)/R, quad
               U_1=((n^M W^4 Y_0 J)^2-1)_+                  quad (13)
$
for $u>=eta$ at $d>=tau_1$ and for $u<=eta$ at
$d>=tau'$, where $tau'$ will be chosen below. Set the
function to zero below each cutoff.
In either case $R<=O(S)$. On the interface and at
the physical positions of page twelve the angular
multiplier is at least one by (11) of that paper,
taking $G$ sufficiently large for its even-polynomial
comparison. Thus choosing $M$ large compared with
$G$ gives the two lower bounds.

For $d<=2tau_1$, a reflected quartet requires
$u<eta/2$ by choosing $tau_1$ sufficiently small
after $G$. In the angular case every other quartet
requires $u>2eta$ by the comparison on page five
of that paper. Thus at $u=eta$ and nearby on the
lifts only the common formula can occur. In
$tau_1/2<=d<=2tau_1$ and $u>=eta$ there are either
no lifts or $J<=e^(-k delta/16)$ by angular separation.
Here $W^4 Y_0<=P$ by bounded variation and $R>=d S$,
so this gives zero in (13) by taking $K$ sufficiently
large after $M$ and the exponent of $tau_1$, and
finally $C$ sufficiently large. This justifies the
outer cutoff.

#pagebreak()
= The deeper cutoff of the first function

For $u<=eta$ and $d<=2tau_1$ only reflected quartets
occur and $u<=P d$. In the angular case use (19)
of the #strip, which here reads
$
                 W^4 J<=P exp(O(k)) u^4 d^(-1/2).
$
Indeed $k h_*$ can be made sufficiently small by the
choice of $C$. In the purely reflected case
$R/S>=d^(4/n)/P$ by the exterior lower bound in
(6) there. Thus for either case, using $k=log n$
for the latter,
$
       n^M W^4 Y_0 J<= P exp(O(k)) d^(3/2),
$
by $Y_0<=P d^(-2)$ from (15) there.

We can consequently take $tau'=n^(-M'/delta)$ with
a sufficiently large constant $M'$ so that (13)
vanishes throughout $tau'/2<=d<=2tau'$ in this
region. These estimates give the stated continuity
and subharmonicity by the holomorphic moduli
calculation on page seven of the #strip.

They also give $n^M W^4 J<=n^(O_(A,B)(1/delta))$
at all positions where (13) is used. Indeed on
$d>=tau_1$ use (8) and (10) there, with
$k h_*$ small and $R>=d S$. This completes the
verification of page twelve. In particular the
first function remains bounded on all lifts in
our parameter range since $Y_0<=P max(1,d^(-2))$.
The cutoffs use the monic chart even for very large
position coordinates.

#pagebreak()
= A bound at each nearby input

For any independent strengths in the range
$1/(4n)<=abs(c_j/q_i)<=4n$ at both labels of each
pair $i$, the sum of $U_1$ on monic lifts of (3)
is at most
$
                          n^(O_(A,B)(1/delta)) .               quad (14)
$
Every lift with positive $U_1$ is isolated, and we
sum with multiplicities there.

Here are the details of applying the #ann. First
use generic complex inputs. The three rows in (3)
are independent conditions on strengths by
Vandermonde, on a smooth three-dimensional radical
graph. Hence the generic lifts are simple and finite
by generic smoothness, allowing an empty fiber.
All isolated lifts have total multiplicity at most
$
                       27 binom(n,3) 2^(n-3).
$
Indeed use inverse radicals $v_j=1/r_j$ and clear
$v_j^2 Q(t_j)=1$. With the two groups $(v_j)$ and
$(X,Y,D)$ these equations have bidegrees $(2,1)$.
The three moment equations have bidegrees $(3,0)$,
giving the claim by multihomogeneous Bézout.

Average over all independent strength signs, which
simultaneously change the corresponding radical
signs. As on page nineteen of the #strip, the average
of $Y_0^2$ on $d>=tau'$ is at most
$
                         2^(1-n) n^(O_(A,B)(1/delta)).
$
The variation bound now uses $log(1/tau')=O_(A,B)
(frac(log n,delta))$, by integration of threshold crossings.
With page twelve this proves (14) in sign average.
The comparison on the product annulus of radius $n$
costs at most $e^4$ and gives the generic bound.

#pagebreak()
= Isolation and a second test

The isolation argument of page eight of the #hull
applies also in the monic coordinates of (3).
On a curve through a lift where $U_1>0$, this bounded
subharmonic function extends over the finite excluded
set on the compact normalization. Thus it is constant.
But some ratio of the $Q(t_j)$ varies, since the
ratios determine the projective quartic and hence
the monic coefficients and the position variables.
A zero or pole forces $d$ to tend to zero and then
$U_1=0$. This proves isolation. Conservation of
number gives (14) at arbitrary inputs in the
specified range by continuity, taking generic inputs
arbitrarily close and using the slack allowed on
page four.

Now use only paired strengths $b_i,-b_i$ in (3) and
restrict to $X!=0$. In
$
                u<=eta, quad d>=tau,
                quad "signs agreeing"
$
put
$
                   U=max(U_1,(Y_0^2-1/2)_+) .                quad (15)
$
Use $U=U_1$ everywhere else. There is no boundary of
sign agreement in this region by page six. The same
page shows that no agreeing lifts in $u<=2eta$ have
$tau/2<=d<=2tau$, since the first two divided rows
hold. Finally the interface bound of page twelve
proves gluing at $u=eta$. Thus $U$ is continuous
and subharmonic on holomorphic disks in this open
problem. It is bounded above uniformly in the
parameter range, and vanishes for $d<tau'$.

At physical lifts with $X!=0$ we have $U>=1/2$.
Indeed in the inner region $d>2tau$ and the positive
radicals have agreeing signs. The same compact
curve argument proves complex isolation wherever
$U>0$, even if the curve has missing points at $X=0$.

#pagebreak()
= Summing with paired strengths

For generic $b$ let $T(b)$ be the sum of $U$ on
isolated lifts with $X!=0$ with their multiplicities.
We explain the generic set here. For a quasi-projective
family over complex inputs, the locus of points isolated
in their fibers is the open quasi-finite locus.
Remove a proper closed subset of the irreducible
input space so this locus is finite over the
remaining open set. Indeed the generic fiber is
finite, and in a projective closure its complement
in the closure of the isolated locus misses the
generic fiber. Shrink further so that the reduced
finite family is étale and the multiplicities
are locally constant. The latter follows also by
generic freeness of the finite algebra. Locally
on the base each disjoint branch of the reduction
gives a summand of the flat finite algebra and has
constant fiber length.

Apply this to the open problem (3) with paired
strengths and $X!=0$. Take the open set invariant
under all pair sign changes by finite intersection.
This argument does not require that all components
of the original family have zero-dimensional fibers.
Nonisolated lifts have zero test by page sixteen.

On this generic set the sum is locally subharmonic
in each parameter by continuation and is bounded
above in the parameter range by the degree bound
and the uniform test bound. Extend $T$ by zero on
the excluded set for purposes of integration. Smooth
multiplicatively, writing
$
          T_* (b)=bold(E)_z T((b_i z_i)_i),                  quad (16)
$
where the $z_i$ are independent uniform area points
in the disk of radius $1/8$ centered at one. Use this
function on an open neighborhood of the product
$1/(2n)<=abs(b_i/q_i)<=2n$. These are exactly the
random input disks of page nine for centers $b$ in
this product.

#pagebreak()
= The comparison after smoothing

The function $T_*$ is continuous by integration
against the normalized indicators of the moving
disks, using local boundedness of $T$. It is separately
subharmonic. For a disk in a coordinate, for almost
every $z$ the translated center in (16) is generic.
The slice has at most finitely many exceptions.
Bounded subharmonic functions extend across these
points, and their assigned values there do not affect
circle means. Integrate the submean inequality in $z$.
Also $T(b)<=T_* (b)$ at generic $b$ by successive
area submeans, using the same removability.

For a center $b$ in the product on page seventeen,
average $T_* (sigma b)$ over the $m$ pair signs. The
part from $U_1$ is bounded by (14) for *every*
input in all the averaging disks. This uses the
larger range on page four. For the other part of
(15), couple the disks using the same $z$ for
all sign choices. The lifts then correspond by common
sign changes on the two radicals in each pair, preserving
multiplicities and selection (12). On those lifts
$
                   av_sigma Y_0^2<=2^(-m) P .                 quad (17)
$
Retain just the edges between successive positive
parameters for computing the sign average. Relative
signs along that path are independent fair signs.
Each retained squared factor averages to
$(1+abs(Q(t_j)/Q(t_l)))/4$. Bound all other edges by
their maxima over signs. Total variation of logarithmic
moduli is $O_(A,B)(log n)$ since $d>=tau$, so the
$m-1$ halvings prove (17).

By (11) and (12) the expected number of lifts needed
here with multiplicities is at most $2^m P$, uniformly
in the center of the averaging disks.

#pagebreak()
= Returning to the prescribed input

By page eighteen we have throughout the product
$1/(2n)<=abs(b_i/q_i)<=2n$
$
                 av_sigma T_* (sigma b)
                    <=n^(O_(A,B)(1/delta)).
$
It is important that this estimate holds at every
center in the product. A bound just on the signs
of a single input would not suffice for the comparison.

Take any generic $b^0$ with $abs(b_i^0/q_i-1)<1/8$.
Apply the #ann to $T_*$ on the product of annuli
$1/n<=abs(b_i/b_i^0)<=n$. The cost of removing all
pair sign averages is at most $e^4$. Consequently
$
                  T(b^0)<=T_* (b^0)<=n^(O_(A,B)(1/delta)).
$
This estimate is uniform as the generic centers
approach $q$.

Take disjoint neighborhoods of any finite collection
of physical lifts at $q$ with $X!=0,Z!=0$ in monic
coordinates. They are complex isolated by page sixteen
and $U>=1/2$ there. By conservation of number the
nearby generic paired inputs retain their total local
multiplicities in the neighborhoods, where $U>=1/4$
by continuity. This proves (2) after allowing the two
signs of $Z$ and the symmetry-plane bound on page two.

The cancellation in the first two rows at $X=0$
is exact for the given inputs and throughout the
second comparison. It allows the finite family on
page seven, with a degree using only half the labels.
The proof does not give that family for independently
perturbed charges within each pair.
