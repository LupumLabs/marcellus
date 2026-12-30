#set document(title: "Coulomb counts on a grid of positive inversion pairs")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let lb = link("maxwell-line-blocks.typ")[line blocks]
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let tp = link("maxwell-two-line-probe.typ")[two-line probe estimate]
#let pc = link("maxwell-plane-chart.typ")[plane chart]
#let av = math.op("Avg")
#let rr = math.cal("R")

= Two lines with positive inversion pairs

Take $n$ sites on two lines through zero, with
charges of either sign. For this first example
use perpendicular axes. On each axis a positive
parameter $a$ gives two sites with coordinates
$a,1/a$, with all other coordinates zero.
Take $m$ such pairs on the first axis and $2m$
on the second, so $n=6m$. Use the parameters
$
  1+frac(i,10m) quad (1<=i<=m), \
  2+frac(j,100m^3), quad 2+frac(j,100m^3)+m^(-B)
                               quad (1<=j<=m)
$
on the two axes respectively.

*Theorem.* For fixed $A>=1$ and sufficiently large
fixed integer $B$ depending on $A$, give the sites
arbitrary real charges
$
                         n^(-A)<=abs(q_a)<=1 .
$
Subscripts on charges refer to the actual signed
coordinate on the given line. For $m$ sufficiently
large the number of isolated equilibria in all of
space is at most
$
                            n^(O_(A,B)(1)) .                 quad (1)
$
This counts off-site zeros of the field
$sum_a q_a (X-p_a)/norm(X-p_a)^3$. It counts
*all* equilibria unless every pair satisfies
$
                      q_(1/a)=-q_a/a .                       quad (2)
$
Each pair on one axis lies on a circle with
every pair on the other axis. All $2m^2$ circles
have positive power at zero. We allow arbitrarily
small departures from (2), with no condition
on their relative sizes.

#pagebreak()
= Why use two neighboring pairs?

The last page of #lb gives an obstruction for
a positive grid. Every global polynomial test
there requires a linear loss of signs on a square
grid. The physical sphere $norm(X)^2=1$ meets
the plane in parameter space that contains the
whole grid of complex contacts. A numerator
vanishing on that plane cannot count the sphere
or positions arbitrarily close to it by that test.

We use a local calculation in the spirit of the
#pp. Near a contact we impose two of the three
equations. The remaining scalar equation may be
extremely small. We must bound it from below
somewhere on a disk, after dividing by the largest
departure from (2).

+ The contact uses one pair from each line.
  We keep a nearby second-line pair in the
  calculation. It supplies a cubic equation in
  the limit of small spacing.
+ A loop changes the cube root. Continuation
  of smallness along this loop would give two
  equations on the incident charges, forcing
  their departures from (2) to be very small
  even *after* division.
+ Two sequences of moments can then be recovered
  from a single Taylor series. The neighbor
  supplies the lower bound in this step too.

This is a paper proof. It also gives a polynomial
bound on a general grid with one line satisfying
the signed version of (2) on page three, with
no close neighbors required. We include
the case of a very small departure on one line
relative to the other. The #tp has weaker geometric
assumptions but averages a strength. All counts
here are at the prescribed input.

#pagebreak()
= General grids

Take two distinct lines in a plane in $RR^3$
through the origin with real unit directions
$e_1,e_2$. Use distinct sites, including the
origin if desired. Each nonzero site has a signed
coordinate $a$ on one line. On that line collect
sites related by $a mapsto 1/a$ into a level.
A level has one or two labels. Use at least
one two-label level on each line.

Index the levels by $l$. For a pair choose
$a_+$ with $abs(a_+)>1$ and set $a_-=1/a_+$.
For a singleton just take its coordinate $a_+$.
Write
$
  alpha_l=(a_++1/a_+)/2, quad
  mu_l=(a_+-1/a_+)/2 .
$
The level coordinates $alpha_l$ are distinct
within each line. Choose $sqrt(a)$ positive
for $a>0$ and positive imaginary for $a<0$.
Write
$
       q_(a_+)/sqrt(a_+)=d_l+b_l, \
       q_(a_-)/sqrt(a_-)=d_l-b_l ,
$
with the second left side taken as zero on a
singleton. Call a level cancelling if $d_l=0$.
This requires a pair, with the signed version
$q_(1/a)=-q_a/abs(a)$ of (2). Put
$
     sigma_1=max_(l " on line 1") abs(d_l), quad
     sigma_2=max_(l " on line 2") abs(d_l), quad
     sigma=max(sigma_1,sigma_2) .
$
The origin has no level. Its charge $q_0$ need
satisfy no cancellation condition. If absent,
set $q_0=0$.

Require that the only common products of two
distinct nonzero coordinates on the first line
and two on the second are one. This says that
every rich circle consists of two pairs, by
(21) of #lb.

#pagebreak()
= Quantitative conditions

Use sufficiently large $n$. Take fixed $A>=1$,
$L>=A$ and require

- $n^(-A)<=abs(q_a)<=1$ at every site,
  $n^(-A)<=abs(a)<=n^A$ at nonzero sites and
  $abs(mu_l)>=n^(-A)$ at pairs,
- pair distances, nonzero double triangle areas,
  and nonzero determinants of four rows
  $(1,p_a,norm(p_a)^2)$ at least $n^(-L)$
  in absolute value, using plane coordinates,
- gaps between levels $alpha_l$ on the same
  line at least $n^(-L)$.

*General theorem.* Under either of the next two
conditions the count of isolated real equilibria
is polynomial, uniformly in the charges. If
$sigma>0$ this counts all real equilibria.

+ *Neighbor condition.* On line two put the
  two-label levels in disjoint groups of two
  levels each. Within each group require
  $
                   abs(alpha_k-alpha_j)<=n^(-B_0) .           quad (3)
  $
  All other level gaps on either line must be
  at least $n^(-A)$. Here $B_0$ is a sufficiently
  large constant depending only on $A$.
+ *Imbalance condition.* After interchanging
  the lines if necessary,
  $
                   sigma_2<=exp(-n^(C_0)) sigma_1 .           quad (4)
  $
  Here $C_0$ is sufficiently large depending
  only on $A,L$. No condition (3) is needed.

The polynomial bound depends only on $A,L$.
Exact cancellation on one line is included in
(4). The neighbor condition allows the two maxima
to be equal.

#pagebreak()
= Checking the example

In the example on page one, positive products
of two parameters greater than one on the first
axis are between one and $1.1^2$. On the second
axis such products are at least four. Products
of two reciprocals obey the inverted comparison.
The remaining products are ratios within each
list of parameters. On the second axis all ratios
differ from one by at most $1/(100m^2)$ for large
$m$. On the first, a nonunit ratio differs from
one by at least $1/(11m)$. Products of two large
parameters or of two reciprocals on the first
axis are also at distance at least $1/(11m)$
from one. These comparisons exclude every
additional match.

The level function $(a+1/a)/2$ has derivative
$(1-1/a^2)/2$. Thus the gaps in (3) are comparable
to $m^(-B)$, while all other level gaps on each
axis are bounded below by an absolute multiple
of $m^(-3)$ or larger. The nonzero $abs(mu_l)$
are at least a constant times $1/m$.
Consequently the primary exponent in the general
theorem can be chosen solely in terms of the $A$
on page one. Choose $B$ larger than the resulting
$B_0$ by at least two. All remaining margins hold
for some $L=O(A+B+1)$ by clearing denominators.
This proves that the general theorem implies (1).

In what follows $P$ in estimates denotes changing
polynomial bounds in $n$ depending only on $A,L$.
Use $P_0$ for such bounds depending only on $A$.
We will choose $B_0$ using only estimates of the
second kind. Later constants may use earlier fixed
choices. Conditions on the geometry and the
strengths throughout are on the initial inputs.


#pagebreak()
= Projected equations and contacts

The #pc counts all in-plane equilibria at polynomial
cost, using parameter order on each line after a
common scaling. For other real positions write
$x$ for the planar projection and $D=norm(X)^2$.
Use $x,D$ as independent complex coordinates.
For variable strengths $q'_a$ take all lifts
$
       Q_a=D-2 p_a dot x + norm(p_a)^2=r_a^2!=0, \
           sum_a frac(q'_a,r_a^3) (1,p_a)=0 .                quad (5)
$
These are exactly the critical equations of
$sum_a q'_a/r_a$. At $D>norm(x)^2$ on the
positive lifts, (5) gives the real equilibria
with two choices of height. The coordinate change
is locally invertible there.

We use one cycle in increasing order of the signed
nonzero coordinates on each line, omitting any
origin, and the product
$
             Y=product_(a arrow.r b) abs((1+r_a/r_b)/2) .
$
Here and below estimates on (5) apply whenever
$1/2<=abs(q'_a/q_a)<=2$. For $l=1,2$ in the
next formulas let $J_l$ be all sites on line $l$,
including the origin if present. If this gives
fewer than three sites, replace $J_l$ by all sites.
Let $I_l$ consist just of the nonzero sites on
line $l$. Write
$
         M_l=max_(a in J_l) abs(Q_a), quad M=min(M_1,M_2), \
         u=abs(D-1)/M, quad
         d=min_(l=1,2) min_(a in I_l) frac(abs(Q_a),M_l) .
$
In the rest of the proof take $n>=8$, so the sites
are not all on a circle. Each $M_l$ dominates
$(1+abs(D))/P$ by interpolation on three collinear
sites or inversion of four independent rows.

#pagebreak()
= Where a ratio is small

We detail the consequences of pages seven and
eight of #lb, unaffected by our polynomial size
bound on the sites. In applying those pages one
may first scale to the unit disk. This uses a
margin $H=O_(A,L)(log n)$ and preserves ratios.
The maximum of the $abs(Q_a)$ is comparable to
$S=max(1,abs(D),norm(x))$ within factors $P$.
Either all $abs(Q_a)$ are
comparable within factors $P$, or one rich set
has smaller moduli comparable among themselves
and all others comparable to $S$. Indeed this
is (11),(12) there with all strength costs
$O(log n)$. The smaller set can be taken to
consist of the labels in one line or in one
four-site circle.

A smaller line gives $d>=1/P$ because its
$J_l$ uses its own scale. The nonzero sites on
the other line are all exterior, and only the
nonzero sites enter the inner minima.

Thus if $d$ is below a sufficiently small fixed
inverse power, there is a unique circle with
two pairs $i,j$ and
$
  S<=P, quad d/P<=abs(Q_a)<=P d quad (a " on circle"), \
  1/P<=abs(Q_b)<=P quad (b " outside"), quad
                abs(D-1)<=P d .                             quad (6)
$
Indeed both $J_l$ have an exterior site.
Three circle rows put $(D,x)$ within $P d S$
of the contact with $D=1$ by inversion.
Absorb this error to bound $S$. In particular
$d>=1/P$ on all physical solutions by site
separation. We also have on *every* lift
$
                  abs(D-1)/abs(Q_a)<=P                       quad (7)
$
at each nonzero label, using (6) or $d>=1/P$.

#pagebreak()
= Coordinates at the sphere

Near $D=1$ use
$
        s=frac(D-1,D+1), quad U=frac(2 e_1 dot x,D+1),
                 quad V=frac(2 e_2 dot x,D+1) .
$
For levels on the first line write $U_l=U$ and
on the second $U_l=V$. Define
$
 R_l=alpha_l-U_l, quad
       g_(l,plus.minus)=R_l minus.plus mu_l s, \
       r_(a_±)=sqrt(a_±) sqrt(1+D) rho_(l,±),
                  quad rho_(l,±)^2=g_(l,±).
$
Indeed $Q_(a_±)=a_± (1+D) g_(l,±)$. For a singleton
use only the plus entry. With $c_(l,±)=d_l±b_l$
and the same conventions for varied charges, put
$
   W=sum_(l,±) c_(l,±)/rho_(l,±)
                       +frac(sqrt(2) q_0,sqrt(1+s)) .
$
Use the displayed origin term on the physical
sheet, reversing its sign on the other sheet
when present. The potential is $sqrt((1-s)/2) W$.
Consequently the three equations are
$
    f_1=2 partial_U W=0, quad f_2=2 partial_V W=0, \
    g=2 partial_s W-W/(1-s)=0 .                              quad (8)
$
The two angular sums use just their respective
lines. Each is a sum of $c_(l,±)/rho_(l,±)^3$.
The first term of the radial row uses
$± mu_l c_(l,±)/rho_(l,±)^3$ and the derivative
of any origin term. The coordinates are regular
here since the two directions are independent.

In particular at a contact of a first-line pair
$i$ and a second-line pair $j$, the three
coordinates are $s=0,U=alpha_i,V=alpha_j$.

#pagebreak()
= Real roots on the sphere

At $s=0$ and $D>norm(x)^2$ one has
$-1<U,V<1$. At every pair the two physical
$rho$ agree by the choice of the square roots of
the signed parameters. Each angular sum reduces to
$
                sum_l 2d_l (alpha_l-U_l)^(-3/2)
$
on its own line with those branches. It is
identically zero just for a completely cancelling
line. Otherwise it has at most $n-1$ distinct zeros
in the indicated interval.

Indeed the functions $abs(alpha_l-u)^(-p)$ for
$p=3/2$ or $5/2$ form a Chebyshev system there.
Every initial Wronskian is nonzero by taking out
row factors $p(p+1) dots (p+k-1)$ for derivative
$k$ and the original functions from the columns.
The determinant left is Vandermonde in
$1/(alpha_l-u)$. The zero count follows by dividing
by the first function, differentiating and using
Rolle inductively. The reduced initial Wronskians
are nonzero by the product rule and expansion on
the constant column. The fixed phases in the
physical sums give real coefficients after using
absolute values.

If one line cancels, its contribution to $g$ is
$
                  sum_l 2 mu_l b_l (alpha_l-U_l)^(-3/2) .
$
Its derivative is nontrivial with at most $n-1$
zeros. Thus when $sigma>0$ either the two angular
rows or one of them followed by $g$ gives $O(n^2)$
possibilities. If $sigma=0$, both angular rows
vanish. An isolated real point of $g=0$ on the
sphere requires both derivatives to vanish, again
giving $O(n^2)$ possibilities.

Off the sphere every physical lift is complex
isolated, for any strengths here. Indeed in #lb
take $P=h-D$ before any rescaling,
uniform label probabilities and $lambda=12$.
Its order is one at every line and circle contact,
the line losses are zero, and the circle losses
are at most four. The inequalities are strict on
circles and the polynomial is nonzero at the lift.


#pagebreak()
= Parameter disks off the sphere

Work on the algebraic open set $D!=1$ with all
radicals nonzero. At every nonzero site take
$
 q'_a=q_a z_l + gamma y_a, quad
       gamma=cases(sigma quad & "if" sigma>0, (D-1)/Q_(*) quad & "if" sigma=0).
                                                                  quad (9)
$
Here $l$ is its level, $*$ denotes one fixed
nonzero site, and the $z_l,y_a$ are independent
complex parameters. In the second case (5)
means direct substitution in the rows. In (8)
one also substitutes only after taking derivatives.
For any origin use $q'_0=q_0 z_0$ independently.
Take disks about one for $z$ and zero for $y$,
with a common sufficiently small inverse polynomial
radius to be specified, allowing twice that radius
for slack.

When $sigma=0$, use only the region
$abs(gamma)<M_*$, with $M_*$ twice a polynomial
upper bound in (7). First make the parameter
radius small enough that the strength comparison
of page six holds even up to this boundary.
Then (7) excludes the boundary on solutions.
For $sigma>0$ the strength comparison is automatic
on sufficiently small disks, since $sigma<=P_0$.
In this case
$
  d'_l=sigma D'_l, quad
          D'_l=D_l z_l + O(P_0 max_a abs(y_a)),
          quad D_l=d_l/sigma ,
$
so $abs(D'_l)<=2$ on smaller disks.

The columns of (5) in these parameters span three
dimensions everywhere on the open set. This uses
the individual $y_a$ columns and any origin
column. Each column uses at most two radicals
and rational functions of bounded degree. Hence
on a nonempty Zariski open set of parameters
the lifts are finite, simple and continue as
a full list, as on page fifteen of #lb.
The list here is taken before restricting
$abs(gamma)$ and the weight will be zero on
the discarded part.

#pagebreak()
= A weight away from the sphere

Take a narrow region $u<=eta$ with $eta$ a
small inverse power of $n$. Use
$
   W_l=lr((frac(abs(D-1),
                 product_(a in J_l) abs(Q_a)^(1/abs(J_l)))))^24,
                        quad l=1,2, \
   U_0=(Y^2 eta^(-25) max(W_1,W_2)-1/2)_+ .                 quad (10)
$
This is subharmonic on holomorphic disks and
continuous. When $u>=eta/2$ one has
$max W_l>=(eta/2)^24$, so for $n$ large
$
                     U_0 >= (2Y^2-1/2)_+ .
$
In particular this covers all physical points
in that region as $Y>=1$ by the arithmetic and
geometric means.

On the solutions the weight is zero if
$d<n^(-C)$, with a sufficiently large exponent
depending also on $eta$. In fact for small $d$
use (6). At most four edges enter the contact
from outside and on each the squared factor
is bounded by $P/d$. All other factors together
cost at most $P$ by variation on the two lines,
separately on the exterior and on the four
incident labels. Also $W_l<=P d^8$, since at
most two thirds of $J_l$ are incident. This
last fraction uses $n>=8$ for enlarged sets.

For $d>=n^(-C)$ the variation of $log abs(Q_a)$
along the two cycles is $O(log n)$, by the
within-line ratio bounds and integration of
threshold crossings as in #lb. Thus $Y<=P$ and
$
                    sum_"radical signs" Y^2<=P .             quad (11)
$
This holds at fixed positions regardless of
the equations, including the factor two for
any omitted origin. On solutions (7) and the
same contact bounds also give $W_l<=P$.
For a possible origin in the denominator, use
$abs(D-1)<=P abs(D)$ by the line or circle
comparison on page seven.

#pagebreak()
= Agreeing signs and the collar

Take $tau=n^(-F)$ and $tau_-=n^(-F')$, with
$F$ large and $F'$ larger, then $eta$ sufficiently
small compared to both. In
$
                    u<=2eta, quad d>=tau_-/2
$
retain for the inner weight only lifts with
$
      abs(frac(r_(a_+)/sqrt(a_+),r_(a_-)/sqrt(a_-))-1)<1/2
                              quad "on every pair."          quad (12)
$
This agreement has no boundary there. Indeed
$Q_(a_+)/a_+-Q_(a_-)/a_-$ is a multiple of
$D-1$ of size at most $P abs(D-1)$, so the
squared ratio differs from one by $O(P eta/tau_-)$.
Physical lifts satisfy (12).

On the subregion $d<=2tau$ use (6) and (8).
Let $i,j$ denote the incident levels on the
first and second lines. Then
$
    d/P<=abs(R_i),abs(R_j)<=P d, quad abs(s)<=P eta ,
$
with all exterior moduli at least $1/P$.
On $tau/2<=d<=2tau$ the angular rows imply
$
         abs(d'_i),abs(d'_j)<=P(tau^(3/2)+eta/tau) .         quad (13)
$
Indeed on either line only its incident pair
can have small denominators. Multiply by a
cube of one incident $rho$, use agreement and
bound the exterior contribution by $P tau^(3/2)$.

Fix a large $K$. For $sigma>0$ this excludes
the collar if $max(abs(d_i),abs(d_j))>=n^(-K)$,
upon choosing the parameter radius small and
then $F$ large. At all other contacts
$abs(b_i),abs(b_j)>=1/P_0$. The scalar work
below is for these latter contacts.

#pagebreak()
= Exact cancellation

Suppose $sigma=0$. All levels are pairs. In
this case the agreeing collar
$u<=2eta$, $tau/2<=d<=2tau$ is absent, for
$D!=1$ and small enough disks in (9).

Indeed use the second-line angular row. At
its incident pair choose $R_j^(1/2)$ with
the sign of the agreeing roots. The contribution
of the common multiplier $z_j$, divided by $s$,
is
$
    3 z_j mu_j b_j R_j^(-5/2)
                      (1+O(P eta^2/tau^2)) .
$
This follows by Taylor expansion of the difference
of the two inverse cubes. The other common
multipliers contribute at most $P$ after division.
The constants are independent of the collar
powers. The extra terms from $y_a$ after division
are at most
$
           P tau^(-5/2) max_a abs(y_a)
$
since $abs(gamma/s)=abs((D+1)/Q_(*))<=P/tau$.
Thus the incident term dominates. Here choose
$F$ sufficiently large, the parameter radius
sufficiently small and then $eta$ small.
The same proof works with exact cancellation
on the second line alone if one uses the
variable multiplier from (9) in that situation.

For these excluded collars we can turn off
the inner weight at $d=tau$. This uses no
estimate on distances between real roots
and the sphere. In particular asking for
$D!=1$ when taking the generic algebraic
list causes no loss in our target, since the
sphere itself was treated on page nine.

Until we assemble the weight, suppose $sigma>0$
and focus on the remaining contacts of page
twelve, with both incident $abs(d_l)<n^(-K)$.

#pagebreak()
= Solving two rows near a contact

Use the variables
$
       R_j=t^2, quad s=t^2 x, quad R_i=t^2 w^2 .              quad (14)
$
Here $x$ denotes a scalar in this chart only.
The internal $rho$ are
$
   t sqrt(1 minus.plus mu_j x), quad
   t w sqrt(1 minus.plus mu_i x/w^2)
$
using powers with value one at $x=0$.
Choose the exterior roots at $t=0$ independently
per level with agreement, also choosing a sign
for any origin. Exterior $R_l$ equal their central
values $h_l$ plus $t^2$ on line two and $t^2w^2$
on line one. Here $h_l$ is $alpha_l-alpha_j$ or
$alpha_l-alpha_i$ respectively.

Write $A_l=mu_l b_l$ for each level. Take all
three choices
$
                         w_*^3=-A_i/A_j .
$
With primed coefficients substitute (14) into
$
           t^3 f_2=0, quad t^3 g=0                           quad (15)
$
and solve for $x,w$ near $0,w_*$. Indeed at
$t=0$ with zero incident $d_l$ and the original
odd coefficients the leading rows there are
$
       3 A_j x+O(P_0 x^2), quad
               2A_j+2 A_i/w^3+O(P_0 x^2) .
$
The triangular derivative has inverse norm
bounded by $P_0$. After taking $K$ large,
contraction gives unique small graphs holomorphic
on inverse polynomial disks in $t$ and the
parameters. On such disks all quantities in
(15) and the remaining row $t^3 f_1$ are
polynomially bounded. This follows by first
keeping the exterior denominators away from
zero and $w$ near $w_*$, then using Cauchy
bounds to make the derivative after linear
inversion differ from the identity by at most
$1/2$. Shrink the input disks to center the map.

#pagebreak()
= What the scalar estimate must do

Every agreeing solution with $tau_-/2<=d<=2tau$
and $u<=2eta$ is accounted for in these charts.
Indeed $abs(t)^2$ is between $d/P$ and $P d$.
The sign of $t$ is determined by the plus root
at $j$. Then $abs(x)<=P eta/tau_-$ and the sign
of $w$ is determined at $i$. Both $w$ and its
inverse have polynomial bounds. The second row
of (15) puts $w$ close to one of the separated
cube roots by taking $K$ large, the parameter
radius small and $F$ large. The coordinates are
regular for $t!=0$.

On the graphs define the normalized residual
$
                         rr(t)=t^3 f_1/sigma .
$
It is holomorphic with modulus at most $P$ on
slightly smaller disks uniformly over (9).
Indeed $t^3 f_2$ at $x=0$ is $O(P sigma)$ by
agreement and the formula for $d'_l$. This row
does not involve $w$ and its derivative in $x$
stays close to $3 A_j$. Thus $abs(x)<=P sigma$.
The first-line row at $x=0$ likewise has
$t^3 f_1=O(P sigma)$, with bounded derivative
allowing the same estimate on the graph.

We will prove that at the central input on any
fixed sufficiently small inverse polynomial disk
$
                       sup abs(rr(t))>=exp(-P) .             quad (16)
$
The exponent in $P$ may depend on the disk
power. In the case of (4), choose $C_0$ after
that power. No exponent used to set the disk
will require a prior choice of $C_0$.

All chart sizes described here can be set
before the final choices of $F,F'$ and $eta$.
The smaller disk for (16) will be specified
in the counting argument.


#pagebreak()
= A large difference between the lines

First consider (4), with $sigma>0$. At the
central input the second-line row as on page
fifteen gives $abs(x)<=P sigma_2$. For line
one define
$
   E_(1)(z)=sum_(l " on line 1", l!=i)
                   D_l (h_l+z)^(-3/2) ,
$
where each power uses the chart root. Use
$E_(2)$ analogously, omitting $j$. These sums
use the exterior levels only. By evaluating the
first-line row at $x=0$,
$
 rr(t)=frac(2D_i,w(t)^3)+2t^3 E_(1)(t^2 w(t)^2)
                                +O(P sigma_2/sigma) .
$
Here $w$ is still evaluated on the actual graph.
Thus if $rr$ has modulus at most $e^(-N)$
on the test disk with $N$ a sufficiently large
power of $n$, and $n^(C_0)>=N$, then $D_i$
is at most $P e^(-N)$ in modulus. On its
boundary $E_(1)(t^2w(t)^2)$ is also bounded by
$P e^(-N)$. The maximum principle gives this on
the disk. Its arguments cover an inverse
polynomial disk about zero by Rouché's theorem,
since $w$ is a unit with inverse bounded by $P$.

Thus all the first-line $D_l$ are tiny, a
contradiction to $sigma=sigma_1$. Indeed the
first $n$ Taylor coefficients of $E_(1)$ are
bounded by $exp(-N+P)$ by Cauchy's inequality.
They are moments at the distinct nodes $1/h_l$
with weights $D_l h_l^(-3/2)$, multiplied by
$binom(-3/2,p)$ in order $p$. The nodes are
bounded by $P$ with gaps at least $1/P$ and
the binomial factors have modulus at least one.
Lagrange interpolation therefore costs at most
$exp(P)$. This proves (16) in this case.

#pagebreak()
= The nearest exterior level

Now assume (3). Denote by $k$ the neighbor of
$j$ and set $h=alpha_k-alpha_j!=0$. In this part
we must allow $1/abs(h)$ to be much larger than
the powers of $n$ in $P_0$. Every other exterior
$abs(h_l)$ lies between $1/P_0$ and $P_0$.
The contact indices obey $abs(d_i),abs(d_j)<n^(-K)$.
All estimates in this part are at the central
input.

Suppose $abs(rr)<=e^(-N)$ on the test disk,
with $N$ a sufficiently large power of $n$.
We claim
$
           abs(d_k)<=P_(0)(n^(-K)+abs(h)^(3/2)) .             quad (17)
$
At $t=0$ put $x_0=x(0)$ and $w_0=w(0)$.
Then $abs(x_0)<=P_0 n^(-K)$, $w_0=w_*+O(P_0 n^(-K))$.
The equations (15) have no linear terms in $t$
at fixed $x,w$. Write $x_3,w_3$ for the cubic
Taylor coefficients of the solutions. In the
second-line row put
$
       J(x)=sum_(±) frac(d_j±b_j,(1 minus.plus mu_j x)^(3/2)) .
$
It gives
$
          J'(x_0) x_3 = -2d_k h^(-3/2) + O(P_0) .           quad (18)
$
Indeed only the exterior angular terms contribute
explicit cubic coefficients, and the powers use
the chart signs. The radial row also has explicit
cubic coefficient at most $P_0 abs(h)^(-3/2)$
in modulus. Its explicit quadratic coefficient
does not enter the cubic equation since the
graphs have zero linear terms. Inverting the
two-row derivative at zero gives
$
             abs(x_3)+abs(w_3)<=P_0 abs(h)^(-3/2) .
$

#pagebreak()
= A strong odd coefficient

The remaining row $t^3 f_1$ has internal part
$
   I(x,w)=sum_(±) frac(d_i±b_i,(w^2 minus.plus mu_i x)^(3/2)) ,
$
using roots near $w$. At $x_0,w_0$ we have
$
   abs(I_x)>=1/P_0, quad abs(I_w)<=P_0 n^(-K) ,
$
by the leading terms $2d_i/w^3+3A_i x/w^5$.
The exterior contributes an explicit cubic
coefficient bounded by $P_0$. By Cauchy's bound
on $sigma rr$,
$
      abs(I_x x_3+I_w w_3)<=P_0+P e^(-N) .
$
Combine with (18) to obtain (17), absorbing
$P e^(-N)$ into one. In particular
$
               1/P_0<=abs(A_k)<=P_0
$
by the strength and $mu_k$ margins, taking
$B_0,K$ sufficiently large. Here and in the
next step the required lower bounds on $B_0$
involve only $P_0$. The power $K$ may be chosen
later and larger.

Choose the sign of $sqrt(h)$ prescribed in the
chart. Introduce
$
 v=frac(t,sqrt(h+t^2)), quad
 t=frac(sqrt(h) v,sqrt(1-v^2)), quad b=A_k/A_j .
$
The second square root is one at zero. The
ratio $b$ is nonzero real since $j,k$ have
the same sign of site parameters. Indeed their
level coordinates are close, and each lies
in $(-infinity,-1]$ or $[1,infinity)$ according
to that sign. Thus $abs(b)$ and its reciprocal
are bounded by $P_0$.

We continue the two equations even when the
original chart for $t$ no longer suffices.
The point is to change the limiting choice
of $w$ without changing the incident charges.

#pagebreak()
= A loop for the cube root

Choose a nonreal root $rho^3=-1/b$. Write
$zeta=v/rho$. Start at zero, take the real
segment to $1-r$, circle $1$ once at radius
$r=1/100$, then reverse the segment. The three
functions
$
     1-v^2=1-rho^2 zeta^2, quad
     1+b v^5=1-rho^2 zeta^5, quad
     1+b v^3=1-zeta^3
$
are bounded above by $P_0$ and bounded below
in modulus by an absolute positive constant.
Indeed $rho^2$ has argument $±2pi/3$. The
first two estimates persist on the whole
disk $abs(zeta-1)<=2r$ since the powers of
$zeta$ there have arguments of modulus less
than $1/4$. Thus $sqrt(1-v^2)$ returns to its
initial choice.

We can use a chain of $O_(A)(log n)$ overlapping
disks with the same bounds. More explicitly use
radii a sufficiently small fixed multiple of
$
       min(r,abs(zeta)+min(1,abs(rho)^(-1)))
$
at centers on the path. Choose the multiple
so fourfold enlargements have the bounds.
On the segment, at distances at least
$min(1,abs(rho)^(-1))$ from zero the argument
comparison persists in a small relative disk.
At smaller distances the powers multiplied
by $rho^2$ have uniformly bounded variation
on the proposed enlargements, as small as
needed by the choice of multiple. A step of
one eighth the current radius gives the stated
length by geometric growth up to fixed size.
The last function has one simple zero inside
the loop and none on the enlarged disks.
Consequently the continuation of
$
               w^3=frac(-A_i,A_j (1+b v^3))                  quad (19)
$
returns to a different cube root at zero.
Both $w$ here and its reciprocal are bounded
by $P_0$ on these disks.


#pagebreak()
= Continuation of the actual equations

On these disks we have
$
   abs(t)<=P_0 abs(h)^(1/2), quad
        sqrt(h+t^2)=frac(sqrt(h),sqrt(1-v^2)) .
$
Use this second root in the $k$ terms of (15).
For example its two radicals have further
factors $sqrt(1 minus.plus mu_k v^2 x)$. Thus
the contribution of $k$ to $t^3 f_2$ is
$
      v^3 sum_(±) frac(d_k±b_k,
                           (1 minus.plus mu_k v^2 x)^(3/2)).
$
All other exterior terms except the origin
use roots of
$
      h_l+t^2 (a minus.plus mu_l x), quad a=1 " or " w^2 .
$
These are obtained by small relative changes
from their fixed signs, since their $abs(h_l)$
are at least $1/P_0$. The origin term is
regular. For $x$ small and $w$ near the continued
root in (19), all expressions in (15) are
holomorphic with bounds $P_0$, including their
first two derivatives in $x,w$, on balls of
radius $1/P_0$.

At $x=0$ and the comparison root (19), the
angular row has modulus at most
$P_(0)(n^(-K)+abs(h)^(3/2))$ by (17), and derivative
in $x$ equal to
$
                  3A_(j)(1+b v^5)+O(P_0 abs(h)^(5/2)) .
$
The radial row differs from
$
             2 A_i/w^3+2 A_(j)(1+b v^3)
$
by at most $P_0 abs(h)$ there, also for the
$w$ derivative. Indeed $t^3 W/(1-s)$ costs
at most $P_0 abs(t)^2$ and the remaining exterior
terms cost at most $P_0 abs(t)^3$. The two-row
derivative therefore has inverse norm at most
$P_0$.

#pagebreak()
= Returning to the contact

Uniform contraction gives unique solutions near
the comparison roots on every enlarged disk.
Specifically use inverse derivative at the
comparison point to make the nonlinear part
Lipschitz with constant at most $1/2$ on balls
of radius $1/P_0$, less than a tenth of the
root separation. The errors at the centers are
absorbed there for $B_0,K$ large, and the
solutions differ from the comparison points
by at most $P_(0)(n^(-K)+abs(h))$. They agree
under continuation on overlaps by uniqueness.
On returning to zero, the root $w_1$ now lies
near a different cube root. All exterior signs
return since the only nontrivial exterior square
root used $sqrt(1-v^2)$, and $x(0)=x_0$ is
unchanged by uniqueness in the angular row.

We still have $abs(x)<=P_0 sigma$ by evaluation
of $t^3 f_2$ at zero displacement as on page
fifteen, with the factors $v^3$ bounded by
$P_0$. Hence $abs(rr)<=P_0$ on the chain. Its
modulus on the starting disk of a sufficiently
small inverse polynomial radius in $zeta$ is at
most $e^(-N)$ by hypothesis, shrinking for the
map from $zeta$ to $t$ if necessary.

For clarity, let $M_0$ bound the modulus on
the enlarged disks. A bound $M_0 e^(-a)$ on
one disk propagates to $M_0 e^(-c a)$ on the
next with an absolute $c>0$. Use the three-circle
theorem from half the next radius, lying in the
first disk, to four times that radius. Consecutive
radii have ratio close to one. To start, increasing
from the small disk about zero costs an additional
factor $O(log n)$ in the negative exponent by
the same theorem. We conclude at the returned
center
$
                         abs(rr)<=P exp(-N/P) .               quad (20)
$

#pagebreak()
= Removing the two incident even terms

At $t=0$ on both graphs the residual is given
by $I(x_0,w_a)/sigma$, $a=0,1$. Thus
$
  abs(2d_i+3 A_i x_0/w_a^2)
               <= P exp(-N/P) sigma + P_0 abs(x_0)^2 .
$
The numbers $1/w_a^2$ have difference bounded
below in modulus by $1/P_0$ since they are near
distinct squared cube-root choices. Subtract
and absorb the quadratic error by the original
smallness of $x_0$. Also $J(x_0)=0$ with
$J(0)=2d_j$. Hence
$
        abs(x_0)+abs(d_i)+abs(d_j)
                                 <= P exp(-N/P) sigma .
$
This comparison was made before dividing even
the smallest of the two coefficients by the
largest even amplitude.

For the remaining calculation set $d_i=d_j=0$,
keeping $sigma$ and the exterior data unchanged.
The choice of $K$ and the initial charts did
not use these quantities except through upper
bounds. On the original small disk the change
in (15), and then in its solution and in the
unnormalized first-line row, costs at most
$P exp(-N/P) sigma$ by uniform contraction.
Thus for the new graphs on that disk
$
                        abs(rr)<=P exp(-N/P) .                quad (21)
$
No further continuation is needed.

These new data still have some $abs(D_l)=1$
on the exterior. The coefficient $A_k$ is
unchanged and so is its lower bound.
We will use the difference of the two parities
in the original disk parameter to reach a
contradiction. In particular no assumption on
the signs of the exterior charges is necessary.

#pagebreak()
= The first odd change of the ratio

Continue to use the new data. Since the
incident even parts vanish,
$
      x(t)=O(t^3), quad w(t)=w_*+theta t^3+O(t^4) .
$
Indeed the first equation of (15) has value
$O(t^3)$ at $x=0$. In the radial equation the
two internal inverse cubes have no linear term
in $x$, and the remaining internal term from
$W$ is $O(t^2 x)$. Exterior terms start in order
three. The equation for $theta$ has coefficient
$-6 A_i/w_*^4$, and constant term
$
     2 A_k h^(-3/2)-2 d_k h^(-1/2)+O(P_0).
$
This includes any signed origin in the error.
The first term dominates by (3), the $P_0$
lower bound on $abs(A_k)$ and the upper bound
on $abs(d_k)$. Thus $1/P<=abs(theta)<=P$.

Use the exterior sums $E_(1),E_(2)$ of page
sixteen. Subtract the values of the angular
rows at zero displacement at fixed $t,w$.
This gives exact identities on the graph
$
    t^3 f_1 &= 2 sigma t^3 E_(1)(t^2 w^2)+x C_(1)(t), \
    t^3 f_2 &= 2 sigma t^3 E_(2)(t^2)+x C_(2)(t), \
    C_(1)(t)&=3 A_i w^(-5)+O(t^5), \
    C_(2)(t)&=3 A_j+O(t^5) .
$
Here the divided differences in $x$ are analytic
by integration of the derivative. The internal
remainders in them are $O(x^2)$ since the
angular terms are odd. The exterior changes have
factors $t^3$ and $t^2 x$. The quantities and
$1/C_2$ are bounded by $P$ on a possibly smaller
fixed inverse polynomial disk.

#pagebreak()
= The two moments

Eliminate $x$ to obtain
$
    frac(rr(t),2 t^3)= E_(1)(t^2w^2)
                           -frac(C_(1)(t),C_(2)(t)) E_(2)(t^2).
$
The right side is analytic. Write $m_(a,p)$
for the coefficient of order $p$ in $E_(a)$
and set $c=A_i/(A_j w_*^5)$. Take coefficients
of $t^(2p)$ and $t^(2p+3)$ on the right.
The new moments $m_(1,p),m_(2,p)$ have matrix
$
    mat(w_*^(2p), -c ;
      2p w_*^(2p) theta/w_*, 5c theta/w_*).
$
No higher moments contribute since $w$ and
$C_1/C_2$ have zero linear terms. The determinant
is $(2p+5) c theta w_*^(2p)/w_*$, nonzero with
inverse bounded by $exp(P)$ through $p=n$.

All earlier moments in these two equations
have coefficients at most $exp(P)$ by Cauchy's
bound, since powers of $w$ up to $2n$ cost
at most $P^(2n)$. The left sides cost at most
$exp(-N/P+P)$ by (21), taking coefficients
three orders later in $rr$. Iterating the linear
solve at most $n$ times costs at most $exp(P)$,
including all sums over earlier terms. Thus
$
             max_(a=1,2, 0<=p<n) abs(m_(a,p))
                              <=exp(-N/P+P).
$
Interpolation as on page sixteen contradicts
the normalized exterior maximum. This proves
(16) under (3).

All inverse polynomial radii in this argument
can be reduced by fixed powers. The transfer
in (20) then still divides $N$ by at most a
polynomial. Choosing $N$ last as a sufficiently
large fixed power is therefore legitimate.


#pagebreak()
= Attaching the inner weight

We give the remaining counting details, following
the smooth cutoff and Jensen argument of #pp.
Begin with $U_0$ on page eleven. In $u<=eta$,
$d>=2tau$ on agreeing signs take the maximum
of $U_0$ and
$
                        V_1=(log Y+1/4)_+ .
$
Set $V_1=0$ where $Y=0$. At a contact with
an excluded collar on pages twelve or thirteen
use this formula down to $d=tau$, with no
inner weight below. At each other contact take
the maximum using
$
       V_1=(log Y+1/4-M_(0)(log n) chi(abs(t)/r_*))_+
                                                              quad (22)
$
down to $d=tau_-$, with no inner weight below.
Here $M_0$ is a large fixed constant and $chi$
is smooth between zero and one, one on $[0,1]$
and zero on $[2,infinity)$. Include the same
zero convention at $Y=0$. Elsewhere use just
$U_0$. Denote the resulting weight by $Z$ and
remember the zero extension on page ten.

Choose $r_*$ a sufficiently small inverse power
after $F$, so the modification vanishes near
$d=2tau$ by page fifteen. Take $F'$ sufficiently
large afterwards so $chi=1$ near $d=tau_-$.
There $Y<=P$ by the ratio bound at that fixed
cut, so $M_0$ can be taken large enough that
(22) vanishes. Finally take $eta$ sufficiently
small. Near $u=eta$ the outer term dominates
the inner since
$log y+1/4<=2y^2-1/2$ for $y>0$.

Thus $Z$ is continuous on the solutions over
the parameter disks, is at least $1/4$ at all
physical off-plane roots with $D!=1$ at the
initial input, and is uniformly bounded by $P$.

#pagebreak()
= Pointwise sums and the error

For the pointwise majorant use $P Y^2$ where
$d>=n^(-C)$ and zero elsewhere, with $C$ large
after the choices on page twenty-five.
This dominates $Z$ on solutions and has sum
at most $P$ over all signs at every position
by (11). The formula on positions off the
solutions need not make any choice of chart.

Take the ordinary Laplacian times area along
a holomorphic disk of solutions and write
$abs(dif t)^2$ for $abs(t')^2$ times area.
The negative part of the Laplacian of $Z$ is
bounded on the charts using (22) by
$
    C (log n) r_*^(-2) abs(dif t)^2
        bold(1)_(r_*<=abs(t)<=2 r_*, Y>=e^(-1/4)) ,          quad (23)
$
and is zero elsewhere. Indeed the maximum
of the local terms becomes subharmonic upon
adding a sufficiently large multiple of
$(log n) abs(t/r_*)^2$ throughout the transition.
Only the indicated closed subset can carry a
negative part. This also handles ties of the
terms, by the same argument on smaller open
sets. The sign and cutoff boundaries have been
handled on pages twelve and twenty-five.

Only polynomially many charts can contribute
to (23), even over the union of the parameter
disks. For each contact discard all edges
meeting one of the four incident labels. The
remaining edges form a forest since each cycle
had incident labels. They number at least
$n-9$, allowing an omitted origin. On the band
any subproduct of cycle factors is at most $P$
by variation as in (11). Thus when $Y>=e^(-1/4)$
only a bounded number of remaining factors can
be below $1/n$. Discard those too. The number
of possible deletion patterns is polynomial.

#pagebreak()
= Counting charts

The product on the final forest is at least
$1/P$. Replace the exterior roots by their
values at the contact, choosing the uniquely
nearby signs. This changes the product by
at most a factor two. Indeed by (6) and the
linear system for the contact, each retained
linear factor changes by at most $P tau$, with
power independent of $F$. For this we take
$F$ large enough to make this error at most
$n^(-3)$, then use the lower bound $1/n$.

At the center the exterior $abs(Q_a)$ are
between $1/P$ and $P$ by the geometry.
The variation of their logs on the forest
is $O(log n)$ by the quadratic restrictions
to the two lines. Under independent signs
the relative signs are independent on a
forest. The mean square of the product is
therefore at most $2^(-n) P$ as in (11).
Among all choices of exterior signs at most
$P$ can have product at least $1/P$, by
Markov's inequality. It is harmless to count
even signs failing (12) here.

This yields a polynomial list, including the
choice of contact and cube root. It works
simultaneously for all parameters. In (14)
the lifted signs on the exterior are exactly
determined by the contact values and the chart
choices. For the origin the same conclusion
holds by continuation of its square root.

For every chart on this list, (16) applies
on $abs(t)<=r_* / 2$. The estimate persists with
a possibly larger $P$ at all sufficiently close
parameter centers by continuity. We need no
lower bound on the size of this neighborhood.
Only the *upper* bound on $rr$ must hold on
the full parameter disks, as proved on page
fifteen.

#pagebreak()
= Jensen in the input

Take a good center $b^0$ sufficiently close to
the original parameter choice. Vary the full
list along $b^0+zeta v$ with $abs(zeta)<=2$,
taking all coordinates of $v$ of modulus at
most one quarter the input radius. The sum
$T(zeta)$ of $Z$ over the good fibers is
continuous outside finitely many exceptional
values and bounded by the generic algebraic
count times $P$. Off the exceptions,
$
                    Delta T>=-nu ,
$
where $nu$ is obtained by adding (23) on
the branches. We claim
$
      integral_(abs(zeta)<1) log frac(2,abs(zeta)) dif nu
                                                    <=P .    quad (24)
$
There is no error at all in the exact case
of page thirteen.

On a chart use $rr(t,zeta)$ from page fifteen.
For each $t$ in the band except the discrete
zeros at the center, Jensen's formula gives
$
  sum_(abs(zeta)<=1, rr(t,zeta)=0)
       log frac(2,abs(zeta))
                      <= log frac(P,abs(rr(t,0))) .
$
For given $t,zeta$ there is at most one lift
in that chart by (15). Thus integrating in $t$
with plane area covers the integral on the
branches with measure $abs(dif t)^2$. This is
ordinary change of variables on a countable
partition off critical points. Branches constant
in $t$ contribute zero. By (16) there is a point
in the half disk with $abs(rr(t,0))>=exp(-P)$.
On each circle of the band the Poisson density
from that point is at least $1/3$ relative to
uniform measure. The nonnegative logarithm
on the right has circle mean at most $P$ by
the submean inequality for $log abs(rr)$.
The area cost is therefore at most $P r_*^2$.
This proves (24) by (23) and the chart count.

#pagebreak()
= Returning to the prescribed charges

Add to $T$ on the unit disk the nonpositive
function
$
        frac(1,2pi) integral log frac(abs(zeta-w),2) dif nu(w)
$
using the measure restricted in (24). The sum
is subharmonic off the exceptional values.
Indeed near each good input the density of
$nu$ is locally bounded by (23) on the finite
list of branches, giving a continuous potential
there. The sum extends subharmonically across
the exceptions by boundedness above. Apply the
circle submean inequality and discard the
nonpositive summand on the circles. At the
center its absolute value is at most $P$ by
(24). Letting the radii increase to one gives
$
          T(0)<=av_(abs(zeta)=1) T(zeta)+P ,
$
by boundedness and continuity at good boundary
values.

Average over independent uniform area choices
of the coordinates of $v$ in the disks on
page twenty-eight. The joint distribution is
invariant under common rotations. Thus the
remaining mean is bounded by the #pa, Theorem 1,
with three equations, bounded degrees and
boundedly many radicals per column as on page
ten. The parameters have bounded size, their
area densities are at most $P$ and the pointwise
majorant has sum at most $P$ by page twenty-six.
The expected trace is at most $P$.

Finally the physical off-plane points with
$D!=1$ are complex isolated by page nine.
Conservation of number in disjoint neighborhoods
of any finite selection and continuity of the
weight transfer the estimate back from good
centers, including the factor two for the heights.
This bounds even the local complex multiplicities
of these selected points. Adding the counts in
the site plane and on the sphere proves the
general theorem.

#pagebreak()
= Order of constants and limitations

Here is the dependence on the choices made in
the proof.

+ Under (3) take $B_0$ large in terms of the
  $P_0$ bounds on pages seventeen through
  twenty-three. These use just the strength and
  coordinate bounds, the nonzero $mu$ bounds
  at pairs, and level gaps except the ones in
  (3). For the exterior of $i,j,k$ the only gaps
  used in this step are from $i$ on line one
  and from $j$ on line two.
+ With the geometry fixed through $A,L$, set
  $K$ large enough for these same calculations
  and the chart contraction at zero. Set the
  chart sizes and input radius, making the
  latter sufficiently small for (13) to exclude
  all the indicated contacts and for all strength
  comparisons. In the case $sigma=0$ enforce
  also the boundary condition on page ten.
+ Take $F$ sufficiently large for contact
  localization, chart coverage, the collar
  exclusions and the exterior sign estimate.
  Next take $r_*$ sufficiently small, then $F'$
  large, $M_0$ large and $eta$ sufficiently
  small. All radii use fixed inverse powers of
  $n$. Set the lower bound cost in (16) last,
  choosing $C_0$ in (4) after the disk powers.

The neighbor argument depends on one exterior
pair with a much smaller gap than all other
exterior levels measured from the incident
levels on their respective lines. The proof
does not control arbitrary distributions of
the folded coordinates in the comparable
amplitude case. It also requires the stated
exclusion of other matched products. No general
deterministic bound of this size for all
two-line configurations is implied.
