#set document(title: "Complex valency and sparse motions on Coulomb mirrors")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.5pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let mm = link("maxwell-mirror-motion.typ")[mirror motion]
#let mc = link("maxwell-mirror-circles.typ")[mirror circles]
#let mw = link("maxwell-mirror-wronskians.typ")[the contact jet test]
#let ann = link("maxwell-annulus.typ")[the annulus argument]
#let grad = math.nabla
#let ord = math.op("ord")
#let ii = math.upright("i")
#let av = math.op("Avg")
#let card = math.op("card")
#let re = math.op("Re")
#let im = math.op("Im")
#let deg = math.op("deg")
#let DD = math.bb("D")

= Sparse motions on a Coulomb mirror

Reflection in a plane with opposite strengths in each
pair gives zero potential on the plane. Its normal
derivative can vanish along a curve of exponential
degree. We count isolated equilibria born near the
rank-two part of this locus.

For $N$ pairs with inverse polynomial geometric and
strength margins, allow any small motion preserving
cancellation in a common moving mirror except for $b$
pairs. The exceptional pairs can move arbitrarily.
With precise hypotheses on page nine, the bound is
$
                  exp(O(N^(2/3) log N + b)).
$
In particular it is subexponential for $b=o(N)$.
The initial strengths can be chosen arbitrarily within
the margins. No contact jet or arithmetic condition is
needed. The moving mirror may even be a sphere.

We use two estimates about complex curves.

+ On the normalization of an algebraic curve, a sum of
  radicals with specified branches has polynomially
  many isolated zeros in the union of the slit domains.
  This bounds intersections with every ordinary complex
  level of a sparse motion.
+ On a finite cover of a disk we turn a bound on the
  number of preimages of ordinary levels into a count
  of derivative zeros on a smaller disk. Here the
  degree and ramification of the cover enter as well.

The disk coordinate comes from a product of ratios.
Its poles on the selected pieces of the curve are few
enough to control both the degree and the ramification.
The argument takes place at fixed strengths.
All results here are on paper.

#pagebreak()
= Sums of powers on a slit domain

Let $X$ be a compact connected Riemann surface of genus $g$.
Take meromorphic functions $g_1,...,g_n$ and $b_1,...,b_m$
of degrees at most $d$, the degree being the total pole
order. Omit zero terms and assume no $g_i$ identically
zero. Choose a ray from zero and a branch of the logarithm
off that ray for each $g_i$. On the open set where every
$g_i$ is finite and avoids its closed ray put
$
       f=sum_(j=1)^m b_j product_(i=1)^n g_i^(alpha_(j i)),
       quad alpha_(j i) in RR, quad abs(alpha_(j i))<=a .     quad (1)
$

*Slit lemma.* Sum over *all* components of this open
set on which $f$ is not identically zero. The sum of
the orders of its zeros and poles is at most
$
                       (2+g+n+m+d+a)^C
$
for an absolute $C$. This allows zeros resulting from
cancellation at coefficient poles. No separation, height
or size hypothesis is used.

Extra cuts may be imposed by adding functions with
exponent zero. A count of isolated zeros can also just
be restricted to any smaller region. The assertion does
not count along the removed rays. Any finite selection
of points with nonzero finite radicands can be kept
off the cuts by a generic choice of rays, with the values
of the powers then interpreted in those branches.

On a plane algebraic curve of degree $D$, pass to the
compact normalization of each irreducible component.
There are at most $D$ of them, each of genus at most
$D^2$ by the plane genus formula. Rational functions
given by quotients of degree $e$ forms, with denominators
not identically zero there, have degree at most $D e$
by Bézout. Thus the cost is polynomial in $D,e,n,m,a$,
including separate counts on branches at singular points.

#pagebreak()
= Trimming the chambers

Throughout the proof of the slit lemma, polynomial
means bounded by a fixed power of $2+g+n+m+d+a$.
Poles cost at most $m d$. It suffices to bound the
total orders of any finite set of isolated zeros.
If all $g_i$ are constant, use the pole count on $X$
itself. Otherwise, for every nonconstant $g_i$ truncate
its slit plane to an open annular sector compactly
contained in that plane. Take the simultaneous inverse
image $U$, choosing the angles and radii to include the
finite selection. Constant $g_i$ require no truncation.

The parameters can be chosen independently and generically.
Use the full circles and half-lines supporting the sides
to make the following choices.

+ Avoid branch values of the corresponding $g_i$, poles
  and zeros of the nonzero coefficients, and the selected
  isolated zeros of $f$. Avoid also *all* isolated
  zeros in all the original chambers, a countable set.
+ Require transverse intersections of the inverse images
  of sides and no triple intersections on the boundary.
  For different labels apply Sard to pairs and triples
  of the corresponding angle or modulus functions with
  their real parameters. This works also if the functions
  are dependent. Use countably many local angle charts.
  For the same label the two incident sides already
  have independent parameters and meet transversely.

These exclusions have measure zero in the permitted
open parameter sets. On each component of $U$ lying
in a chamber where $f$ is nonzero as a function,
the argument principle counts zeros minus poles by
boundary variation. The closure stays in the original
open set. Entirely zero components are dropped.
A pole canceled to a regular value in the interior causes
no difficulty. We next bound the number of boundary arcs
and the absolute *net* argument change on each.

#pagebreak()
= Complexifying a boundary side

For one supporting circle or line take a fractional
linear transformation of its $g_i$ taking the support
to the real projective line. Write $u$ for the result.
Split at infinity and use $u$ as real coordinate. Before
cutting at any other sides, one side has $O(d)$ lifted
arcs by covering away from branch values.

On the conjugate Riemann surface $overline(X)$ take the
conjugate map $overline(u)$. Use the compact normalizations
of the components of
$
                  X times_(u,overline(u)) overline(X)
$
over the projective line. Over ordinary values this is
just a covering of total degree at most $d^2$. Complete
at the finitely many exceptional values by the local
power maps. Each component has polynomial genus by
Riemann–Hurwitz. Indeed there are at most $2(2g+2d)$
possible branch values by Riemann–Hurwitz on the
original maps, and ramification over each costs at most
$d^2$. Each projection to a factor has degree at most $d$.

The lifted arc $(z,overline(z))$ lies in the unramified part
of one such surface. Conjugating and exchanging factors
fixes it pointwise and preserves its component.
Every pulled back coefficient or radicand from either
factor has degree at most $d^2$. Intersections with another
supporting circle or line are zeros of a meromorphic
expression in a function and its conjugate from the
other factor, of degree $O(d^2)$. For a circle use
$g_j overline(g)_j-r^2$, for a line through zero a rotated
imaginary part. If this expression vanishes identically
there are no transverse crossings with the other side.
Endpoints and the cuts at infinity cost $O(d)$ per side.
Thus the boundary has polynomially many arcs. Tangencies
on the original slits have required no regularity assumption.

#pagebreak()
= Real bases and conjugate pairs

On each arc retain the terms $h_j$ of (1) and their
conjugates. They are nonvanishing analytic germs along
the arc. Each logarithmic derivative in $u$ extends to
a meromorphic function on the surface just constructed,
of polynomial degree. Indeed use
$
     frac(b'_j,b_j)+sum_i alpha_(j i) frac(g'_i,g_i)
$
and the analogous formula on the other factor.
For a meromorphic function $B$, differentiating by
$u$ adds to the possible poles at most the reduced
pole divisor of $B$ and the zeros of $dif u$.
The latter have polynomial degree by Riemann–Hurwitz.

Choose a real basis of the real and imaginary parts
of the terms, proceeding one pair at a time. In
the complex span, which is stable under conjugation
after each pair, drop a pair adding no rank. If it adds
two, take both real and imaginary parts. If it adds
one, take either real or imaginary part adding rank.
This also gives a real basis since real-valued functions
have the same real and complex independence.

Consider prefix Wronskians of this basis, starting
with derivative order zero. After each completed pair
the determinant is a nonzero constant times a Wronskian
of individual $h_j$ and conjugates. In the rank-one case
the new column equals a nonzero constant times the
column of $h_j$ modulo earlier columns, since the
quotient of the enlarged span has dimension one and
the class of $h_j$ is nonzero. This identity uses
constant coefficients and holds in every derivative row.
In the middle of a rank-two step the determinant is
the real part of a single such complex determinant
with a constant factor, by keeping the previous real
columns before changing their basis. None of the real
prefixes vanishes identically by the analytic Wronskian
criterion.

#pagebreak()
= Counting argument changes

Factor each individual term from its Wronskian column.
The remaining determinant is meromorphic of polynomial
degree. Indeed for a term with logarithmic derivative
$L$ iterate $B mapsto B'+L B$ from one. A common polar
divisor after $k$ steps is $k$ times the sum of the
pole divisor of $L$, its reduced support and the zero
divisor of $dif u$. Include the reduced support of the
last divisor as well. Sum the column bounds to handle
the determinant, independently of the number of summands
in its expansion.

Thus each complex product in the preceding paragraph
is a meromorphic factor times powers of radicands
from the two factors. Absorb all coefficients into the
meromorphic factor. Split at its zeros and poles, and
where its phase meets a generic ray, costing polynomially
many points by the conjugate calculation on page four.
The ray can avoid an identically constant phase modulo
$pi$. The continuous argument of the product now has
range of polynomial length, since each radicand has
argument range at most $2 pi$. Its phase derivative
is the imaginary part of its logarithmic derivative,
again meromorphic of polynomial degree using the
conjugate involution. Split at its zeros unless it
vanishes identically. The argument is monotone or
constant on every resulting piece. This bounds the
distinct real-part zeros by a polynomial whenever the
real part is not identically zero. It therefore bounds
all real prefix zero sets.

Cut there and apply Rolle. With nonvanishing initial
Wronskians, divide by the first basis function and
differentiate. The shorter initial Wronskians are the
old ones one size larger divided by powers of that
function, by the product rule. Induction gives at most
one less than the dimension many distinct zeros for
any nonzero combination on each piece. Apply this to a
generic real projection of $f$. Between its zeros the
argument changes by at most $pi$ in absolute value.
Page three proves the slit lemma.

#pagebreak()
= From valency to derivative zeros

Call a meromorphic function $p$-valent on an open set if
each finite level has at most $p$ preimages there, with
multiplicity. It suffices to test outside a finite set of
levels when no component is constant. Indeed a finite
selection of preimages persists with multiplicity for
nearby levels by Rouché, including in local coordinates
at a pole. Thus the pole count also costs at most $p$.

*Disk lemma.* Let $pi:X -> DD$ be a proper holomorphic
map of finite degree $D$ onto the unit disk, allowing
several components. Let $R$ be its total ramification
order over $abs(pi)<=3/4$. For a $p$-valent meromorphic
function $f$ on $X$ the number of zeros of $dif f$
over $abs(pi)<=1/4$, counted with order, is at most
$
                       C D (1+p+R)^2 .
$
One can drop components on which $f$ is constant before
applying the lemma.

First consider a nonconstant holomorphic $p$-valent
function $h$ on the unit disk. On any circular arc in
the disk of radius $1/4$ avoiding its derivative zeros,
the absolute net change of $arg h'$ is $O(p)$. Take
an arc traversed at most once.

Subtract $h(0)$ and rescale so the maximum modulus on
the closed disk of radius $1/8$ is one. The circular
mean of $log^+ abs(h)$ at radius $7/8$ is at most
$p log 7$. Indeed average Jensen's formula for $h-w$
over $abs(w)=1$, between the two radii. The change in
the logarithmic mean for each $w$ is at most $p log 7$
by valency. The mean over $w$ of $log abs(z-w)$ is
$log^+ abs(z)$, and one can integrate the logarithms
by subtracting a common upper bound. By the Poisson
bound and Cauchy's estimate, $abs(h')<=exp(C p)$
on the disk of radius $3/4$.

#pagebreak()
= Two argument principles

Somewhere on the disk of radius $1/8$ we have
$abs(h')>=1$ by integration on a segment. In a disk
of radius between $3/5$ and $2/3$ avoiding boundary
zeros, divide $h'$ by the finite Blaschke product of
its zeros there. The quotient has modulus at most
$exp(C p)$ by the maximum modulus principle. At
the chosen point its modulus is at least one.
Each Blaschke factor belonging to the closed radius
$1/2$ disk has modulus bounded away from one at that
point, so there are $O(p)$ such zeros, with orders.

Now divide $h'$ by just the factors from those zeros,
still taken in the larger disk. The same upper bound
holds and the quotient has a holomorphic logarithm
on the radius $1/2$ disk. The real part is bounded
above by $C p$ and is nonnegative at the chosen point.
Harnack's inequality applied to its difference from
an upper bound gives absolute size $O(p)$ on the
radius $3/8$ disk. The interior derivative estimate
and Cauchy–Riemann equations give argument change
$O(p)$ along the arc. Each removed factor contributes
$O(1)$ since linear factors have bounded argument
change on a circular arc. This proves the arc bound.

For the disk lemma choose a radius between $1/2$
and $5/8$ separated by at least $c/(1+p+R)$ from
the moduli of branch values and images of poles.
Also avoid images of zeros of $dif f$ on this circle,
possible by properness. Cover the circle by
$O(1+p+R)$ successive arcs, each in the inner quarter
of a disk avoiding those poles and branch values.
On each of its $D$ inverse sheets apply the arc
bound to $f$ as a function of $pi$. This bounds the
winding of $frac(dif f,dif pi)$ on the full inverse circle
by $O(D p(1+p+R))$. The argument principle counts its
divisor inside. Adding the divisor of $dif pi$ costs
at most $R$, and poles of $dif f$ cost at most $2p$.
This proves the lemma.

#pagebreak()
= Mirror hypotheses and theorem

Use the data of #mw on a reflection plane. Write $x=(s,v)$
and take $N>=4$ pairs with sites and charges
$
         p_i^plus.minus=(a_i,plus.minus b_i), quad
         q_i^plus.minus=plus.minus c_i/(2 b_i) .
$
Take $L>=log(N+2)$. Require
$
 norm(p_i^+)<=1, quad b_i>=e^(-L), quad
 e^(-L)<=abs(c_i)<=1, quad norm(a_i-a_j)>=e^(-L)
$
for distinct labels, and write
$
 g_i=(x-a_i) dot (x-a_i)+b_i^2, quad r_i^2=g_i, quad
 H=sum_i c_i/r_i^3 .
$
At both complex common zeros of $g_i,g_j$, called contacts,
require $abs(g_l)>=e^(-L)$ for every $l!=i,j$. Use a cyclic
order with at most $kappa$ edges crossing any range
$ {i:abs(g_i)<=t}$ for complex $x$ and real $t>=0$.
Put $K=kappa L$, taking $1<=kappa<=N$. By #ann one
can take $kappa=O(N^(2/3))$. On boundedly many rational
curves of bounded degree one can use bounded $kappa$.

*Theorem.* Take any compact subset of $H=0$ with
$grad H!=0$ on the real plane, using positive roots.
For each $0<=b<N$ there are neighborhoods of the
compact set and of the array such that every real array
in the latter retaining cancellation in one common
mirror in at least $N-b$ of the original pairs has at most
$
                           exp(C(K+b))                        quad (2)
$
isolated equilibria in the former. This includes their
local complex multiplicities on the physical branches.
Cancellation means opposite strengths under plane
reflection, or the inversion rule of #mm recalled at
the end. No size for the neighborhoods is claimed.
The constant in (2) is absolute.

#pagebreak()
= The complex curve at fixed strengths

Take the compact normalizations of the curves
$
                  r_i^2=g_i!=0, quad H=0 .
$
Use the closures of components meeting this affine
open set. The radical graph there is a smooth surface,
irreducible by independence of the square classes
from the distinct irreducible conic divisors. The sign
changes show that $H$ is not identically zero on the
surface. The curves project nontrivially onto the
position plane since the affine cover is finite.

Put $S=norm((1,s,v,s^2+v^2))$ and $d=min_i abs(g_i)/S$.
Below, $E$ denotes a bound $exp(C L)$ with the absolute
constant allowed to increase. As in #mw, pages seven and
eight, sufficiently small $d$ gives a unique pair $i,j$
of small entries, at a finite contact $x_0$. More precisely,
in a fixed order for the pair the branch has coordinate
$t=r_i$ and is given by
$
 g_i=t^2, quad g_j=t^2 w^2, quad w=r_j/t, \
 c_i+c_j/w^3+t^3 sum_(l!=i,j)c_l/r_l^3=0 .                  quad (3)
$
There are three choices $w_0^3=-c_j/c_i$ per exterior
sign tuple at $t=0$. On $abs(t)<1/E$ the implicit
solutions satisfy
$
      norm(x-x_0)<=E abs(t)^2, quad abs(w-w_0)<=E abs(t)^3,
$
and $S<=E$, $1/E<=abs(g_l)<=E$ for the exterior labels.
One can shrink that radius by further factors $1/E$.
These are genuine disks on the normalizations. In fact
the punctured solutions have $t$ as a coordinate with
unique $w$ and exterior choices locally. Every sufficiently
small $d$ is covered. The estimates use the bilinear
dot product in $g_i$ and Hermitian norms for size.

#pagebreak()
= A tangent derivative at the poles

At infinity all $abs(g_i)/S$ are bounded below by $1/E$
along these curves by page ten. Each curve has a contact.
Indeed its projected closure in the quadric coordinates
$(1,s,v,s^2+v^2)$ meets a hyperplane $g_i=0$ by positive
degree. Such a point cannot be at infinity and the
contact description applies. The normalization maps
onto that projected closure.

Consider the meromorphic tangent derivation
$
                 T=partial_v H partial_s -partial_s H partial_v
$
on the radical graph along the curve. In the coordinate
$t$ of (3), $T t$ has pole order six, with leading
coefficient of modulus between $1/E$ and $E$. Indeed
$
   T t=frac(1,2 t) (partial_v H partial_s g_i
                         -partial_s H partial_v g_i).
$
The $i$ term drops out. The $j$ term inside the parentheses is
$-3 c_j/(2 r_j^5)$ times the Jacobian of $(g_i,g_j)$.
At the contact this Jacobian has modulus between $1/E$
and $E$, by transversality with the quantitative bounds
on page seven of #mw. Exterior terms are bounded.
In particular $H$ is reduced on these components, since
it has a nonzero differential on every small punctured
contact disk.

Away from contacts the derivation has no poles on the
normalizations. At a finite singular point take a local
parameter and let $m$ be the smaller of the orders of
the two coordinate increments, allowing infinity.
The two derivatives of $H$ vanish to order at least $m$.
Dividing the corresponding component of the vector
field by a coordinate derivative of order $m-1$ suffices.
At infinity use a coordinate with a pole. Its derivative
has a pole too, whereas the field components are bounded
since $abs(g_i)>=S/E$ and $norm(x)<=S$.

#pagebreak()
= A meromorphic sign test

For the order on page nine put
$
          Y=product_(i arrow.r j) frac(1+beta r_i/r_j,2),
              quad 1-2/N<=beta<=1-1/N .
$
Choose $beta$ with $abs(1+beta z)>=N^(-12)$ for all
ratios at contacts of two exterior radicals in either
sign, and for all $w_0,1/w_0$ in (3). Only polynomially
many intervals need be removed. There are $O(N^4)$
tests and each removes length at most $4 N^(-12)$
since failure requires $abs(z)>=1/2$. We may assume
$N$ sufficiently large by the uniform estimate of #mc
for bounded $N$.

For any set $I$ of retained edges of the cycle write
$Y_I$ for their product. If the squared distance moduli
of the incident labels are in $[u,v]$, $u>0$, then
$
 abs(Y_I) &<= exp(C kappa log(v/u)), \
 av_sigma abs(Y_I (sigma r))^2
     &<= 2^(1-card I) exp(C kappa log(v/u)).                 quad (4)
$
Use independent uniform changes of radical signs.
On each edge the modulus is at most
$max(1,abs(r_i\/r_j))$ and the mean square is at most
$max(1,abs(g_i\/g_j))\/2$. Edge signs are independent
except for conditioning their product to one on the
whole cycle. To bound the product of the maxima,
integrate the crossing bound over the interval with
measure $dif t/t$.

At each contact $Y$ has a pole of exact order $b_*$
equal to the number of edges entering the pair from
outside, one or two. Indeed the equal-order factors
are nonzero by the choice of $beta$. All other
factors have a nonzero leading coefficient too.
At infinity $Y$ stays bounded by (4). Thus it is
nonconstant on every component by page eleven.

#pagebreak()
= Selecting a proper cover

Set $lambda=exp(-4 K)$ and take all components of
$abs(Y)>lambda$ meeting $d>=tau$, where
$tau=exp(-C_0 L)$ for a sufficiently large absolute
$C_0$. Extend $d$ to the compact curve using normalized
projective coordinates. Every physical point is included,
since $d>=1/E$ there and
$
          abs(Y)>=beta^(N/2)>=e^(-2)
$
by the arithmetic-geometric mean and telescoping. For the
first bound use the heights on a bounded ball and growth
of the real quadratics outside. On this union
$
                        pi=lambda/Y
$
is a proper finite map to $DD$. This follows from
compactness and nonconstancy. Physical points have
$abs(pi)<1/4$.

On $d<=2 tau$ use (3). By taking $C_0$ large, the
log modulus of the product on edges with both ends
exterior differs by at most one from its value at the
center. Indeed the bias bounds each denominator in
the relative change from below by a power of $N^(-1)$
and the absolute changes are $O(E d)$. The same
comparison holds on edges within the pair by (3).
At $d=tau$ the at most four remaining edge factors
involving either label have product of modulus at most
$exp(C L)$, now with $C$ allowed to depend on $C_0$.

Consequently, at any point of the selected union with
$d<tau$, the center value of the exterior product
has modulus at least $exp(-C_1 K)$ for an absolute
$C_1$. Indeed follow a path within the component until
$d=tau$. The contact disk and exterior choices are
fixed up to that time. By (4) applied at the center
there are at most $exp(C K)$ such exterior sign tuples
per contact. Include three internal choices and both
centers for all pairs. Counting the poles of $Y$ with
their orders now bounds the total degree by
$
                              D<=exp(C K) .                    quad (5)
$

#pagebreak()
= Ramification from the same poles

Write $W=T Y$. On a selected disk at a pole of $Y$,
$
       pi=A t^(b_*) (1+O(t)), quad W=B t^(-7-b_*) (1+O(t)).
$
Both $A,B$ and their inverses have moduli at most
$exp(C K)$ by pages eleven to thirteen. Use (4) and the
lower bound on the exterior product there, the bias on
the internal edge if present, and the exterior margins
on the entering edges. There are no other poles of $W$.

Over $abs(pi)=7/8$ one has $abs(W)<=exp(N^C L)$.
For $d>=tau$ differentiate the product directly.
All ratios and their first partial derivatives are
bounded by $exp(C L)$ since $norm(x)<=S$ and
$abs(g_i)>=tau S$. The coefficients of $T$ obey
the same bounds. For $d<tau$ the entering edge factors
have modulus at least $1/(E abs(t))$ after fixing
$C_0$ large. Those leaving have modulus at least
$1/4$. Thus $abs(Y)>=exp(-C K) abs(t)^(-b_*)$.
The level of $pi$ forces $abs(t)>=exp(-C K)$, which
suffices in the differentiated formulas.

Form the product of $W$ over each fiber of $pi$,
using repetitions. It is meromorphic on the disk
by the local power maps. At zero each pole above it
contributes pole order $7+b_*$ and absolute leading
coefficient $abs(B)^(b_*) abs(A)^(7+b_*)$.
Remove these poles by multiplying by the corresponding
power of the disk variable. The log modulus at zero
is at least $-C D K$ and the upper bound on the
radius $7/8$ circle is $D N^C L$ for the log modulus.
Jensen bounds the total zero order over $abs(pi)<=3/4$
by $exp(C K)$. Away from zero the zeros counted are
exactly those of $W$ with their orders. Since $T$
has no poles there and $Y=lambda/pi$, this pays for
all ramification away from zero in this region.
At zero add at most $D$. Hence $R<=exp(C K)$.

#pagebreak()
= A list of sign chambers

At finite points other than contacts in the selected
union, choose a common ray avoiding all the $g_i$.
Two distinct rays per label would suffice if chosen
independently. To avoid an exponential list, choose
among $N+1$ prescribed distinct rays and use argument
in the corresponding interval of length $2 pi$.
The sign tuple specifies the $r_i$ relative to the
resulting square roots.

*Claim.* For each of these cuts, at most $exp(C K)$
sign tuples are needed as the point varies off the cut.

For $d>=tau$ use the whole cycle. For $d<tau$ specify
the pair and use just the edges between exterior
labels. In each case all the incident $g_i/S$ have
moduli between $exp(-C L)$ and $C$, and the modulus
of the retained product is at least $exp(-C K)$ by
page thirteen. At a single position (4) bounds the
number of tuples by $exp(C K)$ even if we halve this
lower bound. At most four edges were removed.

To see that this also suffices over all positions,
divide the real and imaginary coordinates of the
normalized radicands into bins of width at most
$exp(-C_2 K)$, with $C_2$ large. Distinguish the
two sides of the line containing the cut. There are
only $exp(C K)$ simultaneous patterns. Indeed take the
four real coordinates of $x$ and the extra real variable
$S$ as independent. The bin tests are polynomial sign
tests of bounded degree, $exp(C K)$ in number. After
mapping to the fixed list of monomials of degree at
most two, use the polynomial bound for faces of an
arrangement of hyperplanes in fixed dimension.
Equivalently induct on the number of hyperplanes and
the dimension, counting newly cut faces by the
arrangement on the last hyperplane.

#pagebreak()
= Levels of a sparse function

In each pattern choose one representative in the
region under consideration. Only labels incident to retained
edges enter the comparison. On the chosen side of
the cut line their normalized roots vary by at most
$exp(C L-C_2 K)$ within the pattern by differentiation
along the short joining segments. These stay away
from zero and use the same branch up to continuous
extension to the side. The ratios obey the same
estimate with an increased $C$. No retained factor
of a successful product has modulus below $exp(-C K)$,
by (4) applied after deleting that factor. Thus the
relative errors can be made smaller than $1/(4 N)$
by $C_2$. The same sign tuple gives at least half the
lower bound at the representative. This proves the claim.

Let $B$ be a set of at most $b$ labels. Take any
meromorphic function of the following form on the curve,
with complex linear forms $M_i$,
$
             f=sum_(i in B) frac(M_i (1,s,v,s^2+v^2),r_i^3).
                                                               quad (6)
$
On the selected union drop components where it is
constant. Then $f$ has valency at most $exp(C(K+b))$.

Indeed for a generic complex level $f=w$ the possible
positions are on a plane curve of degree at most
$C(1+b)2^b$. Multiply $f-w$ by $product_(i in B) r_i^3$
and multiply the resulting expressions over the signs
on $B$. The product is even in the radicals. Substitute
the $g_i$ for their squares. The resulting polynomial
is nonzero for generic $w$ by its leading coefficient
in $w$. Remove any components lying entirely on a
distance divisor. None of the remaining components
is the projected image of a component of $H=0$ for
generic $w$. Indeed at one fixed ordinary point of
each of those images only finitely many values of
$w$ can work.

#pagebreak()
= The derivative count

Apply the slit lemma to the normalization of each
remaining plane component and each cut and tuple on
page fifteen. The equation to test is just
$
              sum_i c_i sigma_i g_i^(-3/2)=0 .
$
Here $sigma_i$ is the chosen sign and the powers use
the indicated logarithms. There is no chamber of
identical vanishing. Such an arc would give a common
projected component with $H=0$ by analytic continuation
and algebraicity. The number of zeros on these
normalizations is at most $exp(C(K+b))$ in total.

A generic level avoids the finitely many contacts,
points at infinity and singular points on the original
curves, and the critical values of the nonconstant
restrictions of $f$. At any other point, the position
and radical signs determine a unique point of the
original normalization. Each counted preimage is simple
and costs at least one of the preceding zeros, even at
a singular point of the auxiliary plane curve.
This proves the asserted valency by page seven.

By (5), the ramification estimate and the disk lemma,
the number of zeros of $dif f$ on nonconstant
components over $abs(pi)<=1/4$ is at most
$
                          exp(C(K+b))                         quad (7)
$
with multiplicities. This holds in particular at
all physical points on such components.

The same argument applies to a quotient of polynomials
of degree $e$ in position and at most $b$ radicals,
at an extra factor $(1+e)^C$. Use a denominator
not identically zero on the radical surface and on
any component being counted. Remove common base divisors
before using the level test, as detailed next.

#pagebreak()
= Rational functions and base points

Here are details to include the possibility that a
different sign of the denominator vanishes identically
on an image being counted. Use the surface with just
the selected radicals, keeping all those radicals
nonzero. This surface is smooth and irreducible for
the same reason as on page ten. The projection to the
corresponding open part of the position plane is finite.
Write the quotient as $P/Q$. The curve cut out by
$P-w Q=0$ has degree at most $2^b max(1,e)$ in the
affine coordinates with those radicals, by Bézout.
Use generic $w$, and discard components in $Q=0$.
The sum of the degrees of the projected closures
is bounded by the same quantity by taking general
linear slices.

No remaining component can project to the same curve
as an original component for generic $w$. Over each
such image the selected radical cover has only finitely
many curve components. On a component where $Q$ is
not identically zero only one $w$ could work, while
the others have been discarded. On the original curves
being counted one can avoid points with $Q=0$ by
genericity of $w$. Thus the preceding slit argument
proves the stated extension. It also gives an alternative
proof for (6).

As a consequence one can count derivative zeros of a
rational function of position alone with polynomial
dependence on its degree and no dependence on the
height of its coefficients. The exponential in $b$
in (7) comes from using the entire projected level
curve. For a dense motion this estimate can be worse
than the original algebraic count. The argument gives
no reduction in the number of radicals needed by an
arbitrary level.

#pagebreak()
= From sparse motion to equilibria

We finish (2), using #mm and #mc. The hypotheses on
whole pairs in those notes hold. Two pairs cannot be
collinear by separation of the projections. A circle
through three whole pairs would lie in a vertical plane
and have its center on the mirror. Moving the center
by an imaginary radius along the normal to that plane
would give a forbidden triple contact.

By #mc, pages three to six, each regular real arc
for sufficiently large $N$ is either a circle or line,
or has projected degree greater than $10 000 N$ in the
quadric coordinates. The first collection already costs
a polynomial for arbitrary nearby motions by the conic
part of that note. Both parts are closed in the given
compact set by local uniqueness there and algebraicity.
We need only the high-degree part.

Suppose a sequence of nearby arrays tends to the given
one. Pass to a subsequence with the same $N-b$ pairs
retaining cancellation, and use the same one as anchor.
The convention is that a retained pair at sites $p,p'$
satisfies on the moving mirror
$
       norm(X-p')=k norm(X-p), quad q'=-k q, quad k>0 .
$
For plane reflection $k=1$. For inversion in a sphere
of center $o$ and radius $R$ take $k=R/norm(p-o)$.

The anchor determines the moving mirror by the locus
of this distance ratio. Thus it is the comparison mirror
on page ten of #mm. In the comparison array keep all
upper members and generate their partners by that mirror,
with cancelling strengths. The comparison agrees with
both members of all the retained pairs. It approaches
the original array, including when spheres tend to
the plane.

#pagebreak()
= Counting the limiting orders

Use distance $delta$ of the nearby array to its comparison
in the real array coordinates. If $delta=0$ there are no
isolated points in sufficiently small neighborhoods of
the compact high-degree part. Indeed the simple normal
equation persists on the mirror there and two independent
transverse equations have a unique local graph. Otherwise,
along a subsequence the difference divided by $delta$
converges to a unit velocity supported on the lower
members of at most $b$ pairs.

Its first variation on the original mirror has the form
(6) by differentiation of charge divided by distance.
A lower member contributes a linear combination of
$1,s,v,s^2+v^2$ divided by $r_i^3$.
A nonzero velocity of that member gives a nonzero
numerator, by its quadratic, linear and constant
coefficients in that order and $b_i>0$.
The variation is nonconstant on every high-degree
arc by the rigidity lemma on pages five to eight
of #mm, since the anchor form is zero.

In local coordinates $(t,z)$ with invertible transverse
Hessian in $z$, solve the two $z$ derivatives of the
potential for $z$. On this graph the remaining derivative
divided by $delta$ converges locally uniformly to the
derivative of (6) along the arc. Indeed subtract the zero
comparison derivative and integrate in the direction
of the difference. The first variation of the potential
on the graph has no term from varying $z$, by stationarity
in $z$. This is the holomorphic convergence on page
eleven of #mm.

Rouché now bounds the nearby isolated multiplicities
by the orders in (7). Use disjoint neighborhoods of the
finitely many limiting zeros in the compact set and
cover the remainder away from these neighborhoods by
zero-free charts. The implicit transverse block preserves
local multiplicities. If no pair of neighborhoods worked
in (2), take arrays and counted points in successively
shrinking neighborhoods and apply this subsequence
argument, a contradiction. This proves the theorem.
