#set document(title: "Logarithmic scales for the normal coefficient test")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let va = link("maxwell-visible-activity.typ")[normal coefficient test]
#let rd = link("maxwell-ruling-data.typ")[radial estimates]
#let cb = link("maxwell-convex-bands.typ")[convex band argument]
#let ep = link("maxwell-euler-probes.typ")[differential tests]
#let fp = link("maxwell-folded-priority.typ")[folded sign test]
#let pa = link("maxwell-polar-area.typ")[polar area proof]
#let am = link("maxwell-active-minors.typ")[active pole proof]
#let ii = math.upright("i")

= Closing the range of scales

The #va uses a sequence of fixed powers
of the number of charges. We give it
also when the powers on each side of
one are only separated by logarithmic
factors. This allows a field precision
of the form
$
                         exp(-n log^C n).
$

A small adjustment is needed in using
the two priorities. The lower bound on
each bonus comes from a ratio of scales
which can now have logarithm much smaller
than $log n$. We enlarge the coordinate
chart, decrease the launch thresholds,
and use a larger penalty at the radial
stage.

All estimates here are on paper. We give
the parameters and verify the changes in
the proofs, including the dependence on
the coordinate bounds, the estimates for
reading the signs and the cost of the
two iterations. The result does not cover
arbitrarily small normal coefficients.

#pagebreak()
= Statement

Use the sites, strengths, exact cone and
actual data on page two of the #va, with
the following changes. Put
$
 ell=log(n+2), quad ell^100<=r<=n^(1/250), \
                 theta=frac(250 log r,ell) .
$
In particular $0<theta<=1$ and
$1/ell=o(theta)$. Keep the polynomial
site margins and require $norm(z)<=n^B$
at the actual points with $B$ fixed.
In (1) there take
$
 e^(-ell^4)<=abs(y)<=e^(ell^4), quad
                          abs(t)<=e^(2 ell^4), \
       s_i<=X_0=n r^(-12.5) quad(i in I), \
 norm(F)<=exp(-n r^(4.5)), quad
                        abs(log abs(lambda))<=n r^(1.5).     quad (1)
$
Keep the actual square errors and angular
agreement there with a fixed sufficiently
small inverse polynomial cutoff.

As on page three there take a continuous
$-1<=h<=0$ affine in $log abs(y)$ and
$log abs(lambda)$ with polynomially
bounded real coefficients.

*Theorem.* For every input window there
is a test as in (2) there with
$
 "value" >=exp(-n/r^(4.5)) quad "on input at"
                              h>=-10^(-12) theta^2 , \
 "positive set in at most" exp(n/r^(4.5))
                      " windows and in" h> -0.01 .
$

#pagebreak()
= Precision table

In all five arguments take
$
       gamma=10^(-10) ell^(-4), quad
           K=r^(1/2), quad Lambda=frac(T,100 ell).
$
Keep all fixed numerical margins such
as $sigma,eta,kappa$ of page two of
the #fp. Use these parameters.
$
   & "Radial coarse" && r^(1.5)<=b<=n/r^(7.5), \
   & "Radial raw" && n/r^10<=b<=n r^5 , \
   & "Radial budget" && T=n r^(2.5), \
   & "Radial launch scale" && f=r^2 , \
   & "Raw derivative check" && d=n/r^5 , \
   & "Angular raw" && n r^(3.25)<=b<=n r^5 , \
   & "Angular budget" && T_a=n r^4 , \
   & "Angular launch scale" && f=n r^(3.75).
$ <scales>
For the angular test use $T_a$ for $T$
in $Lambda$. Use $X_0$ in place of
$n^(0.95)$ for the exterior clearance.
In the derivative test (4) of the #va
use $2 n r^3$ for $2 n^(1.012)$.

This amounts to using $r^(250 d)$ for
the small powers $n^d$ of exponents
$0.002,0.006,0.008$, and
$
                n r^(250(d-1))
$
for the displayed depth and precision
powers $n^d$ from $d=0.95$ to $d=1.02$.
The site count, $ell$, inverse polynomial
margins and chart polynomial degrees
are unchanged. We give details below,
including the adjustments to the bonuses.

#pagebreak()
= Geometry and chart sizes

Write $L_0=ell^4$, so $L_0=o(K)$.
In the estimates of chart sizes and
polynomial coefficients one may now pay
$exp(C L_0)$ in place of $n^C$.
The two coordinates are bounded by
$exp(2 L_0)$, with $abs(y)>=exp(-L_0)$
at the actual centers. The positions
throughout the coordinate box enlarged
by one cost at most $exp(C L_0)$ and
the squares and columns have fixed
degree in these coordinates.

At most three squares have modulus at
most $10delta$ throughout that box with
$delta=n^(-C_0)$. Indeed page five of
the #pa uses pairings divided by
$max(1,norm(z),abs(u))$ with $u=z dot z$.
Four small pairings before division are
still small after division. At actual
centers we have the ordinary polynomial
column bounds and inverse bounds of
the finite contact argument there. This
also holds at all points within
$exp(-c K)$ in the chart for any fixed
$c>0$, by (1) and polynomial dependence
on the coordinates.

Use the first range of the table for
the operators of the #rd. Replace the
constant $C_0 ell$ in $W_S$ of (7) of
the #ep by $C L_0$ large enough to
bound the log moduli on the enlarged
box. The weights and the operator
normalizations satisfy
$
       abs(W_S)+r_U b<=C(n K+b)=o(gamma Lambda).
$
Here $r_U$ is the order, and
$r^2/ell^5$ tends to infinity.

#pagebreak()
= The deletion comparisons

In (12) of the #ep take the same
$Delta=n^(-5)$. On the circle avoiding
the normalized zeros the quotient
comparison now gives
$
                 E_U (b)<=e^(C L_0) E_J (b-Delta)
$
in their notation. Indeed the normalization
of each polynomial and the wedge matrix
of page fourteen of the #rd cost at most
$exp(C L_0)$, and the avoided root and
Cauchy losses are fixed powers of $n$.
The comparison back to the original
radius costs $O(L_0)$ in log since
$T Delta=o(1)$. Insertion uses
$
                      Lambda/b>=frac(r^10,100 ell)
$
in the coarse range, so (15) there
still absorbs the fixed Taylor terms.
All losses $O(L_0)$ in the comparison
are $o(K)$, giving the same guard and
comparison for any prescribed deletion
set in (10) there.

Inversion in (17) there costs at most
$exp(C L_0)$ by the affine slopes on the
ruling. The true field in (1) is small
enough since $n r^(4.5)/T=r^2$ for the
radial test. Thus (11) of the #ep still
holds by the same calculation with
$2 gamma-200 eta log(0.99)$ in (16).
The comparison from the raw to the
coarse range costs
$
               O(b+X_0+n K)=o(gamma Lambda)
$
on the overlap and its required neighbors.
For the reverse comparison $O(L_0)$
and $O(Lambda/b)$ suffice, by Cauchy.
The closed legality convention throughout
uses the entire family at once.

#pagebreak()
= Radial data on the larger chart

In pages five through ten of the #rd
one can replace the polynomial geometric
bounds by $exp(C L_0)$, and each slope
cutoff by $exp(-C_i L_0)$ with $C_i$
sufficiently large. Indeed the plane
of $nu$ is still spanned by two real
orthogonal vectors of equal length at
least one. The same argument leaves at
most one exceptional label besides the
anchor. Translation in $y$ in the fixed
order polynomial calculation and inversion
of each diagonal still cost $exp(C L_0)$.
With the exceptional label in the block,
use $abs(X)<=exp(-C_1 L_0)/n^2$ for the
truncated inverse product. The derivative
cost through order $h<=141$ is $exp(C L_0)$
independently of the second cutoff. For the
anchor alone use the second cutoff instead.

Thus the coefficient norm of the
interpolant costs $exp(C n L_0)$, giving
$exp(-C n L_0)$ in (3) there. All
undeleted terms with $s_i<=K/2$ at
the center are holomorphic at depth
$r^2$. Hence the radial score before
the bonus at the launch scale is at
least $-C n r^2$. This uses also
$n K=O(n r^2)$ for the weight.

In (4) there the factors from $1/y$
cost $exp(C L_0)$ locally, as do those
from the polynomials in the coordinates.
To avoid the zero of $u$ on a circle,
use the slope threshold $exp(-C L_0)$
in place of $n^(-C)$. The resulting
bound $exp(C(f+L_0))$ is still $exp(C' f)$
for $f>=K$. All identities for the
Laplacian are unchanged.

#pagebreak()
= Local upper bounds for the sign test

Apply the #fp and the one-band lemma of
the #cb with the new scales. We check
the costs in some detail since an estimate
by a fixed positive power of $n$ in the
wrong place would exhaust the clearance.
Write
$
 X=X_0+n^(2/3) ell, quad J=exp(C K)
$
in the coarse range, replacing $K$ in
$J$ by $X_0$ in the raw ranges. Then
$
 X=O(X_0), quad L_0=o(K), quad
                    log J=o(b), quad log J=O(X).
$
For the last two assertions use
$K<=b/r$ in the coarse range and
$X_0<=b/r^(2.5)$ in the raw ranges.

The fixed degree expressions in (2) of
the #rd meet the analytic size bounds
of the #fp with the new $K$. Indeed
fixed powers of the inverse roots cost
$exp(C K)$ on legal charts, and the extra
coordinate cost fits this same bound.
A radius $exp(-C K)$ suffices, with
constants adjusted for enlargements.
On raw charts use $exp(-C X_0)$ in
the same way. The lower bound on $y$
is stable on both types of chart.

On pages seven through ten of the #fp
the Taylor deletion uses
$k=ceil(110 sigma Lambda/b)$. Its log
loss from the chart radius is $O(k K)$
and the rounding in $k b$ costs $O(b)$.
Thus $k b=(110 sigma+o(1)) Lambda$ and
$k K=o(gamma Lambda)$. Since $b$ dominates
$ell^5$, $T/b=o(gamma Lambda)$ as well.
These are the required precisions.

#pagebreak()
= Choosing and counting charts

On pages eleven through thirteen of the
#fp the cyclic argument at the centers
only uses polynomial bounds on the squares
at those centers. In particular the
variation of the log moduli costs
$O(n^(2/3) ell+X_0)$. The sector word
counts use fixed degrees, irrespective
of the sizes of the coefficients or
coordinate box. For the cyclic Lipschitz
estimate one may pay $exp(C L_0)$ for
derivatives of the squares, absorbed by
$J$. The cutoff coordinate map has the
same bound $J$ on its Lipschitz constants
on a chosen window. The mesh in the
larger box adds at most $exp(C L_0)$ to
the count as a factor. Thus the total
box count is $exp(O(X))$ and the number
of neighboring boxes is at most $J$.

For scalarization take $d'=ceil(ell^2)$
as on page sixteen there. In the coarse
range
$
             d'(b+L_0)=o(gamma Lambda).
$
Indeed $b/Lambda<=100 ell/r^10$. The
coefficient growth on the larger box
costs $O(d' L_0)$ in log. The circle
estimate for the difference polynomial
costs $O(d'(b+L_0))$ in log, since all
roots outside twice the enlarged radius
already give a bounded loss per normalized
factor. Thus the conditional probability
bound with exponent $c d' epsilon Lambda$
still pays for the net of size $exp(C T)$.
Here $epsilon=0.00014$ as there, and
$L_0=o(T)$. The two numerical Jensen
comparisons (15) there keep their fixed
slack.

#pagebreak()
= Analytic representatives

The local matching and projection
arguments of pages nineteen through
twenty-seven of the #fp use polynomial
log precision and upper bounds for the
local holomorphic tests. These still
hold. In particular at each near center
in range there is a value at least
$exp(-C T)$ within the disk of radius
$exp(-b+C_1+2)$ in the selected coordinate.
The holomorphic upper bound on the larger
bidisk is $exp(C T)$. Here $T$ means
the budget in that application. Thus the
root count is $O(T)$ and one may increase
the fixed power in $V=n^C$ to obtain all
the matching tolerances. In the raw
ranges the restriction $b<=C' T$ at a
near point follows as on page thirty-two
there by Cauchy, since $log J=o(b)$.

The Taylor approximation on a smaller
bidisk still takes polynomial degree for
error $e^(-V)$. The projection disk
argument uses these degrees for counts
within each box. Coordinate amplitudes
cost at most $exp(C L_0)$, absorbed by
$J$, both for covering a factor of the
coordinate range and in derivative bounds
for coefficients of fixed degree squares.
In particular $J$ still bounds the local
occupation estimate after changing $C$.
Factors from inverse stopping radii on
page twenty-six there are at most $J$.

For the attachment and cutoff arguments
all errors of the form
$
                  J^C e^(-c b)
$
remain negligible even compared with
$gamma$, for each fixed $c>0$.
This includes the displacement errors
in the boundary test.

#pagebreak()
= History costs

At representatives the squares still
have polynomial upper bounds. Indeed
their coordinates differ from those of
an actual center by $O(e^(-b))$ or less
as on pages twenty-four and twenty-nine
of the #fp, and one may pay $exp(C L_0)$
for square derivatives. In particular
the calculation on page twenty-eight
there still uses the cutoff $delta$.
The error from the mixed derivative
costs at most
$
                 e^(C L_0) sqrt(J) e^(-b/4) cal(R),
$
absorbed with $e^(-b/5)$ there. Thus
the two integrated bounds of (27) of
the #am remain $exp(C X)$ and $C n ell^2$.
To confine the upper Green level to the
local section, replace the log comparison
on page twenty-eight of the #fp by
$
               log frac(e^(C L_0),abs(t-t(q)))
$
in its free coordinate. The level
$2V+O(1)$ still suffices.

Take $l=ceil(ell sqrt(n/X))$ in counting
histories. As on page six of the #cb
the two log costs are bounded by
$
       C ell (l X+1+(1+n ell^2/l)/gamma)
       <=C ell^6 n/r^(6.25).
$
Here $X=O(n/r^(12.5))$ and all estimates
are uniform. In particular these costs
are below $n/r^5$ since $r>=ell^100$.
We use this last value for the one-band
cost. As in the #cb, changing the common
weight needs only its stated recovery,
agreement at attachments and variation
in the two coordinates.

#pagebreak()
= Bonuses and penalties

For the angular and radial priorities take
respectively the following constants in
(5) of the #cb and its input threshold.
$
 & A_a=1, && quad c_a=10^(-5) theta , \
 & A_r=10^6/theta, && quad c_r=5 dot 10^(-6) theta .
$
The argument on pages seven to ten
there still applies. Indeed for
$1<=A<=10^6/theta$ the estimates used
for the tangent interval and grid are
$
   A ell^(-2)=o(1/ell), quad A ell^(-8)=o(gamma/ell),
   quad sqrt(gamma Lambda/T)=o(ell^(-2)) .
$
The first uses $theta ell=250 log r$.
Also $gamma Lambda=o(theta T)$.
Use only grid points with $phi(h_0)>=-1$.
Every required closest point qualifies
by the bounds for $Z$ on page twelve and
$A ell^(-4)=o(1)$. Hence $abs(H)<=C T$
in (8) there even with varying $A$.
The priorities are bounded above by
$C T$ and the number of bands is
$O(ell^5)$, with polynomially many
indices in $ell$ per band since all
scale ratios are polynomial in $n$.

The bonus at either launch scale on page
three is precisely
$
            Lambda log(r^(1/2))=2 dot 10^(-5) theta T
$
using $T_a$ instead of $T$ in the angular
case. The losses at these launches are
$o(theta T)$. Indeed for the radial launch
use $n r^2=o(theta n r^(2.5))$ by page
six. For the angular launch we use
$n r^(3.75)+2 n r^3=o(theta T_a)$
when the derivative has modulus at
least $exp(-2 n r^3)$, as on page five
of the #va.

#pagebreak()
= Two priority ranges

The angular $Z$ in (3) of the #va still
has upper bound $0.001 T_a$ by the
endpoint ratios. At the lower end within
a factor two it costs at most
$
                  C X_0+Lambda log 2=o(theta T_a) .
$
At depths at least $n r^5/2$ the upper
bound uses (1) as there. Thus a winning
angular score above the launch threshold
uses interior scales. This test applies
at $Phi_a>=c_a T_a$ and its positive
set requires $h> -0.01$. The derivative
implication becomes
$
 h> -10^(-6) theta, quad Phi_a<1.5 c_a T_a \
          ==> quad norm(partial_t F)<exp(-2 n r^3).           quad (2)
$
Indeed the angular bonus minus the
losses on page eleven and the penalty
at such $h$ would otherwise exceed
$1.5 c_a T_a$. For recovery of the angular
weight the disk depths $b>=n r^(3.25)$
dominate the relative derivative costs,
at most $exp(2 n r^(1.5))$.

On the open set in (2) the radial vector
$E$ of that proof has norm at most
$exp(-n r^3)$. This supplies the upper
endpoint bound in (5) there. The coarse
endpoint through twice its smallest
depth costs $C K+Lambda log 2=o(theta T)$.
Combining page eleven here with the
upper estimates gives
$
                   10^(-5) theta T<=Z<=0.02 T .
$
Use both ranges with the overlap estimates
on page five here.

#pagebreak()
= Recovery in a radial band

For (7) of the #va we still have
$H>=0.3 Lambda$ if there is any near
point. Indeed the same convexity bound
gains $0.45 Lambda$, while half the log
radius parameter is still large enough
by page seven. The approximation (8)
there costs at most $e^(-0.28 Lambda)$
everywhere in the band, since on omitted
terms the extra log costs are
$
                O(X_0+L_0+ell)=o(Lambda) .
$
In particular $n r^(1.5)=o(Lambda)$,
so the relative comparison is valid.

Use raw precision $d=n/r^5$ in (11)
there at a coarse band. We have
$d/b>=r^(2.5)$ and $140 d=o(Lambda)$.
This supplies (10) there for the central
derivatives. For inversion on pages
eleven and twelve there the costs are
at most $exp(C(b+L_0))$ and
$b+L_0=o(Lambda)$ in the coarse range.
We get the same bound $exp(-0.2 Lambda)$
on the radial disk in (9) there.

For $b>=n r^(1.75)$ use the direct
relative bound on page thirteen there,
paying $exp(4 n r^(1.5))$. Otherwise
$b=o(Lambda)$ since $ell/r^(0.75)$
tends to zero. Thus the variation estimate
on page six here costs $exp(o(Lambda))$.
We get the relative derivative estimate
(13) there with $exp(C L_0)$ in place
of the polynomial. This fits the $J$
in (3) of the #cb.

#pagebreak()
= Closing the comparison

The free coordinate can still be changed
by $20 e^(-V)$ for a sufficiently large
polynomial $V$ since the absolute first
and second derivatives of the retained
coefficient cost at most $exp(C X_0)$
on the small neighborhoods. This gives
the required oscillation bound as on
page fourteen of the #va. Thus the
one-band estimates apply.

By page twelve here, the radial launch
condition $Phi_r>=c_r T$ holds if
$h>=-10^(-12) theta^2$. Indeed the penalty
in log units is at most $10^(-6) theta T$.
For every positive value the radial test
requires $h> -10^(-7) theta$ since
$
         0.02 T+10^6 T (3h)/(4theta)<0
                              quad "for" h<=-10^(-7) theta .
$
This gives a gap to the lower edge of
the $h$ interval in (2). Extend by zero
at this edge. Paste with the angular
test as on page fifteen of the #va,
now across
$
                       c_a T_a<=Phi_a<1.5 c_a T_a .
$
We obtain the claimed restriction on
positive values.

With the cost on page ten, either
iteration uses at most
$O(ell^5 n/r^5)$ in both logarithms.
Pasting the two costs at most their
sum plus a constant. This fits
$n/r^(4.5)$ since $ell^5=o(sqrt(r))$.
All uses of little-oh here are uniform
in the displayed range of $r$. The
fixed constants and the threshold for
$n$ may depend on the site margin and
other fixed bounds on page two.
