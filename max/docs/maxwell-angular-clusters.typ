#set document(title: "Moving angular zeros on a Coulomb curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ab = link("maxwell-angular-blocks.typ")[angular block estimate]
#let an = link("maxwell-angular-normalization.typ")[normalized angular estimate]
#let ii = math.upright("i")
#let dist = math.op("dist")
#let pr = math.op("Pr")
#let card = math.op("card")
#let EE = math.bb("E")

= Moving angular zeros

In the #an the angular model uses one zero
per site in a disk. The proof asks for the
gaps between the zeros to exceed the modeling
error by a polynomial factor. We give a
replacement allowing an arbitrary number of
close pairs, even coincident zeros, and clouds
much smaller than that error.

The new hypothesis is on the *corrected* zeros
obtained by fixing the two remaining coordinates
of the graph. It controls the cancellation
between an angular difference and a moving
correction. A sufficient test involves only
the sites. We keep the four-column margin and
give examples with many coincident pairs.

The main device is to run planar Brownian
motion in successive overlapping disks, using
a different holomorphic coordinate for each.
The choice is by distance to a nearby zero.
We lose a short initial part of each disk
crossing in the comparison of laws. We show
how to keep intermediate tests of the field
despite these losses.

We prove a subexponential packet estimate for
the entire stopped law up to any prescribed
inverse power of the site count. The visits
we bound are to the moving zeros, at higher
resolution than the original angular model.
We do not assume a lower bound on the distance
of the launch from the zeros.

These results are on paper. We write AB for
the #ab and AN for the #an. We do not obtain
an unrestricted count of real equilibria.

#pagebreak()
= Data

Use AN pages two and three with the following
changes. Fix $A,M,C_0>=1$, $E>=5$, put
$epsilon=n^(-E)$, $ell=log(n+2)$, $p=(0,0,1)$,
and take the same real sites
$
 b_1=0, quad c_i=p+epsilon a_i, quad b_i=c_i/norm(c_i)^2
$
for $2<=i<=n$, with $a_i$ in the fixed
small closed ball about $(-8,0,15)$ of AB.
All four distinct columns among
$
             (1,b_l,norm(b_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-C_0)$.
The middle block in the last column is zero.
Keep the real charges $q_1=1$,
$e^(-n^A)<=abs(q_i)<=1$.

Use the holomorphic data on a Riemann surface
$
 s=z dot z, quad v_l^2=1-2 b_l dot z+norm(b_l)^2 s!=0,
 quad v_1=1, \
 H=sum_(l=1)^n frac(q_l,v_l^3)
                 (z-s b_l,z times b_l).
$
Products are complex bilinear and norms
Hermitian. The chart uses
$
 phi(t)=(1-t^2,ii(1+t^2),2t), quad e=(1,-ii,0), \
 z=p+R(phi(t)+h e), quad S=2R h/epsilon^2, quad Y=(R,S).
$
The bounds throughout are
$
 abs(t)<=1, quad 1/2<=abs(R)<=2, quad abs(S)<=1, \
 norm(H)<=exp(-n^(A+2)).                                   quad (1)
$
Thus $epsilon S$ is the $u$ of AN.

#pagebreak()
= The two angular positions

Write
$
 P_(i)(t)=-phi(t) dot a_i, \
 D_(i)(t,Y)=P_(i)(t)+epsilon S+
       frac(epsilon,2R)(norm(a_i)^2-epsilon S e dot a_i).
$
We have $norm(c_i)^2 v_i^2=2 R epsilon D_i$.
For each $i>=2$, $P_i$ has one simple zero
$alpha_i$ within $1/100$ of $1/4$ and another
near $-4$. Use the same fixed small ball as
in AB, shrinking it if needed.

The unique nearby zero of $D_i$ is denoted by
$A_(i)(Y)$, near $alpha_i$. Put
$
   D_(i)(t,Y)=(t-A_(i)(Y)) F_(i)(t,Y), \
   L_(i j)=abs(alpha_i-alpha_j)+epsilon norm(a_i-a_j).
$
These zeros are holomorphic on a fixed
enlargement of the range of $Y$. Indeed the
constant term changes by $O(epsilon)$, so
use the separated simple roots. The $F_i$
are affine in $t$, with bounded coefficients
and bounded inverses for $abs(t)<=2$, also
on a small enlargement. Their zeros stay
within $1/2$ of $-4$.

Fix $c_*>0$ and $0<=delta<1/2$. Replace the
angular gap in AN by
$
 abs(A_(i)(Y)-A_(j)(Y))>= c_* n^(-delta) L_(i j)
                quad (2<=i<j<=n).                          quad (2)
$
Require this along the motion. In fact the
proof only needs it at the starts of certain
successive windows. No distinctness of the
$alpha_i$ is imposed.

#pagebreak()
= The bound

Use Brownian motion in a smooth conformal
metric, from any one point with $abs(t)<=1/2$,
stopping at an almost surely finite time at
or before first reaching $abs(t)=1$. Require
(1), (2) through stopping. Put
$
    P=C_0+4, quad r=n^(-P-2), quad
    0<beta<(1-2delta)/10 .
$
Here $beta$ is fixed. All estimates use
sufficiently large $n$, uniformly with the
fixed parameters and the site ball.

*Theorem.* With error in probability at most
$n^(-M)$ the number of distinct moving zeros
visited to distance $r/2$ is at most
$
                        n^(2delta+10beta) .                 quad (3)
$
A visit to label $i$ means $abs(t-A_(i)(Y))<=r/2$
at some time through the stop. Also there is
a list of at most
$
                         exp(n^(2delta+10beta))              quad (4)
$
packets covering the stopped law with the
same error, one open half-plane bounded by
a line through zero per $v_l$ in each packet. The list may use the launch
and works for every allowed stopping rule.

Thus for $delta=0$ we can use any fixed
positive exponent on $n$ in (3), (4). The
moving zeros are distinct by (2). Two sites
with the same $alpha_i$ may give two separate
visits in (3). No approach to a larger disk
about their shared original position counts
as two visits in this definition. We do not
bound the number of labels whose original,
uncorrected positions are near the path.

#pagebreak()
= Freezing the other coordinates

Use successive windows of motion from a
starting value $Y_0$ up to the first time
$
                 norm(Y-Y_0)>=n^(-delta-4beta)
$
or the stop. Here $Y_0$ is reset at each
window. With failure probability $o(n^(-M))$
there are at most
$
                       C n^(2delta+8beta) ell^2             quad (5)
$
windows. Indeed, conditionally from each
restart the expected remaining number of
full displacements is at most
$C n^(2delta+8beta)$. Use the martingale
square identity on the bounded holomorphic
coordinates of $Y$, first with a finite
number of displacements. Iterate Markov's
inequality in blocks of twice this bound.

Fix one window, allowing further stopping.
Use throughout the notation
$
   lambda_i=A_(i)(Y_0), quad Delta_i=A_(i)(Y)-lambda_i,
         quad xi=n^(-4beta).
$
By (2) we have
$
        abs(lambda_i-lambda_j)>= n^(-P+2).                  quad (6)
$
Indeed the margin bounds $norm(b_i-b_j)$
below by $c n^(-C_0)$ by subtraction of
columns. Inversion gives the same lower
bound for $norm(c_i-c_j)$.

Within the window,
$
 abs(Delta_i)<=C epsilon norm(Y-Y_0), \
 abs(Delta_i-Delta_j)<=C xi abs(lambda_i-lambda_j).           quad (7)
$
For the second bound the $Y$ derivative of
$A_i-alpha_i$ has Lipschitz constant
$C epsilon$ in $a_i$ by the simple root
formula on a fixed enlargement. Apply (2).
The proof also works on a fixed multiple
of the window size.

#pagebreak()
= A planar walk

Use a reference planar Brownian motion from
the angular point at the beginning of the
window. In the plane take steps from $v$
with
$
 d=min_i abs(v-lambda_i), quad
       i " a nearest label, breaking ties by index".
$
Here $v$ without subscript denotes a virtual
position, unrelated to the roots $v_l$.

+ If $d>r$, run to the boundary of the disk
  about $v$ of radius $d/4$. Call this an
  ordinary step. Put $eta=n^(-2beta)$.
  In its record discard the initial path
  up to the first hit of radius $eta d$,
  keeping the hit and the rest of the path.
+ If $d<=r$, run to distance $2r$ from
  $lambda_i$. Call this a trial at $i$.
  Record the planar endpoint and the
  continuation to it of the square root of
  $v-lambda_i$, using the moving planar point
  in place of $v$.

Use the endpoint of either step as the next
$v$. For bookkeeping stop the walk at the
first step endpoint of modulus at least two.
All steps lie within the disk of radius three.
Almost surely the walk avoids the marked
points $lambda_i$, since its initial point
is different from them by nonvanishing of
the $v_i$ on the surface. The steps end
in finite number almost surely. Otherwise
the Brownian motion would stay in a bounded
disk or make infinitely many moves of
distance at least $r/4$ in bounded time.

All the square roots of $v-lambda_i$ can be
continued from their initial choices with
these data. Indeed the omitted ordinary
prefix lies in a disk free of zeros, and
each trial can affect only its own label.

#pagebreak()
= Steps on the surface

Use the same rule to choose a step and
nearest label $i$, but take the step in
the holomorphic coordinate
$
                         V_i=t-Delta_i .
$
Use disks determined by the recorded $v$,
even if the initial point in $V_i$ differs
from $v$. At the beginning of the window
take $v=t$ exactly. In subsequent steps the
initial position satisfies
$
                        abs(V_i-v)<=C xi d .                quad (8)
$
To see this, let $j$ be the label used in the
preceding step. We have $v=V_j$ there. After
a trial at $j$ it is still nearest by (6).
After an ordinary step with starting distance
$d'$ we have $d>=3d'/4$ and
$abs(v-lambda_j)<=5d'/4$. Thus
$abs(lambda_i-lambda_j)<=3d$, so use (7).

The choice of roots in each coordinate is
consistent. Put
$
             rho=sqrt(2 R), quad
     y_l=frac(norm(c_l) v_l,rho sqrt(epsilon))
                       quad (l>=2).
$
Continue $rho$ and use a fixed holomorphic
root of $F_l$ on the window's small parameter
neighborhood for $abs(t)<=2$. One exists by
the unit bound on a simply connected product
of disks. Then $y_l/sqrt(F_l)$ is a root
of $t-A_(l)(Y)$.

On a step at $i$,
$
       t-A_(l)(Y)=V_i-lambda_l+Delta_i-Delta_l.                quad (9)
$
At $l=i$ this is exact without any correction.
For every other label the relative correction
is $O(xi)$, as we check next.

#pagebreak()
= Keeping the signs

On an ordinary step,
$
   abs(V_i-lambda_l)>=3 abs(v-lambda_l)/4, \
   abs(lambda_i-lambda_l)<=2 abs(v-lambda_l).
$
On a trial at $i$, $abs(V_i-lambda_l)$ for
$l!=i$ is at least half $abs(lambda_i-lambda_l)$
by (6). This proves the relative bound by
(7). Use the root near one of each ratio
to compare the actual and planar lifts.

At a switch also use the short segment from
$v$ to $V_i$ of (8). The identifications agree.
Indeed the displacement in the segment and
the two corrections of (9) are all small
relative to $abs(v-lambda_l)$, so all use
the same local determination of the root.
This proves consistency from one recorded
piece to the next. In particular signs at
retained ordinary points agree with those
of the reference model evaluated in the
step coordinate. There is no ambiguity from
the deleted prefix.

The actual motion may stop before completing
a step. Every visit in (3) occurs during a
trial at that label, possibly incomplete.
Indeed the lower bounds above and (9) give
$abs(t-A_(l)(Y))>r/2$ on ordinary steps and
on trials at other labels.

Before any fixed cap on the step count, an
infinite sequence need not be considered.
In fact even without a cap infinitely many
completed steps in a finite window are
impossible by continuity, since on each
one some $V_i$ changes by at least $r/5$,
and there are finitely many coordinates.

#pagebreak()
= The law ratio

Given the entire surface past at a step, its
record on survival to completion is dominated
by the reference kernel times
$
                         exp(C xi/eta).
$
As in AB pages eight to ten, a holomorphic
coordinate follows a planar Brownian motion
up to change of clock and stopping. Extend
by independent planar motion if necessary,
with zero clock for a constant coordinate.
For an ordinary step compare the laws on
the first circle of radius $eta d$. By (8)
the disk Poisson densities have ratio at
most $exp(C xi/eta)$. The remaining path
to radius $d/4$ has the ordinary planar law
from the given point in this extension.
Restricting to survival can only decrease
the measure.

For a trial the lifted exit laws in the
extension are disk Poisson laws in the
root coordinate normalized to radius one.
By (8) and the root identification the
starting lifts differ by $O(xi)$ there,
and stay in a fixed compact subdisk. Use
the Poisson bound $exp(C xi)$ on their
density ratio.

Consequently for events recorded through
completed steps, including events at the
start of the next step, we may use twice
the reference probability up to
$
                     N=ceil(n^beta ell^5)                    quad (10)
$
steps. Indeed the reference kernel depends
only on the recorded past, so successive
domination costs at most $exp(C N xi/eta)<=2$.
We may absorb at a decision from the records.
The actual endpoint $v$ stays within
$1+O(epsilon)$ in modulus, so the outer stop
of the reference walk does not exclude any
such records.

#pagebreak()
= Controlling the number of steps

In one window aim to exclude $k=ceil(n^beta)$
distinct trial labels with error $o(n^(-M-5))$.
We may stop counting at entry to the trial
of the $k$th distinct label. First we show
that except for this much error the cap
(10) will suffice up to that decision or
the window end, whichever comes first.

In the free law consider any prefix through
step endpoints, with at most $k$ distinct
trial labels. Each approach to a marked
point within $r/2$ occurred in a trial there.
So with error $o(n^(-M-5))$ the number of
visited occupied dyadic squares for that
prefix is at most
$
                            C k ell^2 .                      quad (11)
$
Use sizes down to $r/10$ up to a factor of
two and the factor ten enlargement as on AB
page eleven. The estimate there applies to
the entire free planar path, including the
small unrecorded parts, stopped for instance
after $N$ steps or on entry to the $k$th
distinct trial or at the outer stop. If
desired for all prefixes with at most $k$
distinct labels at once, stop where the
next distinct trial would begin and use
$k+2$ in that estimate. An initial point
inside a disk of radius $r$ is allowed in
the attempt argument there.

For an ordinary step pick a dyadic side
between $d$ and $2d$, using a sufficiently
large starting square. The square of that
side assigned the nearest label is visited.
At a trial use a side between $r$ and $2r$.
Thus (11) bounds the number of different
squares to which we charge steps.

#pagebreak()
= Visits to one square

For a fixed square of side $a$ every step
charged to it starts within $3a$ of its
center and ends within $6a$, having moved
at least $a/8$. In the free walk each such
step has conditional expected duration
at least $c a^2$ by the Brownian square
identity. During the step the path is
within $6a$ of the center.

Uniformly from any point in the disk of
radius three, expected occupation of this
last neighborhood until leaving the disk
of radius four is at most
$
                      C a^2 (1+log^+(1/a)).
$
For instance integrate the disk Green
kernel, bounded above by a constant times
one plus the positive log of inverse distance
to the starting point. Hence the expected
number of steps charged to this square
is $O(ell)$, also conditionally on any
past up to a step endpoint. Use summation
of the duration lower bounds with the
charging decision made before the step.
Iterating Markov's inequality gives a tail
at $C ell^2$ smaller than any prescribed
inverse power of $n$ by choosing $C$.

There are at most $C n ell$ occupied squares.
Combining the tails and (11) gives at most
$C k ell^4$ steps, below (10) for large $n$.
This proves the desired estimate for reaching
the cap before a decision, applying the law
ratio on page nine. Although the free
argument uses whole paths, the number of
steps and the distinct trial labels are
decided by the records.

#pagebreak()
= Selecting a spatial scale

For the rest of a window use the tree in AN
pages six and seven with the points $lambda_i$
and the lower gap scale $n^(-P)$ from (6).
The tree has sides
$
    l_j=2^(-floor(j theta log_2 n)), quad
             0<=j<=ceil(P/theta)
$
with $theta>0$ a sufficiently small fixed
constant. Only occupied squares are kept.
The number of nodes is $O(n)$. At each level
use the threshold
$
                        T_j=n^beta/ell^(2+10j).
$
Count distinct trial labels up to the $k$th
one, including that last entry. Some internal
node will have reached $ceil(T_j)$, with no
child reaching $ceil(T_(j+1))$, since even
the last threshold tends to infinity.

Fix one internal node. We will bound this
event before the cap with error $o(n^(-M-6))$.
Do the selection of AN on completing the
trial of the $floor(T_j/2)$th distinct label
in the node. Write $w$ for its center. Reject
the history if a child already reached its
threshold. Set
$
             a=l_j, quad a'=l_(j+1), quad h_*=a'/100 .
$
Discard the first trial label of the window
from the selection, if present. Also discard
those within $4 h_*$ of $w$. Any disk of
radius $3 a'$ meets boundedly many children
so we discard $O(1+T_(j+1))$ labels. At least
$T_j/3$ remain.

#pagebreak()
= Circles and missing prefixes

Use $b$ independent random test radii in
$[h_*,2h_*]$ about $w$. Use disjoint intervals
of lengths $h_(*)/(3b)$ with mutual gaps at
least $h_(*)/(3b)$, in increasing order.
In each take normalized length after removing
radii that would come within $8r$ of any
$lambda_i$. This leaves at least half the
interval for large $n$ since $n r=o(h_*)$.
The integer $b$ will be fixed independently
of $n$.

The event at this node forces travel beyond
these circles after selection and by entry
to the last counted trial. Indeed the child
bounds require another label outside distance
$4 h_*$. We can join up the search records
to a continuous path in the virtual plane.
Within each missing prefix use any path in
the closed disk of radius $eta d$ from the
starting $v$ to the retained point, and in
a trial use the disk of radius $2r$.
No trial disk meets any test circle.

Reject as unavailable any test radius whose
circle meets a missing prefix disk on the
steps under consideration. For a prefix disk
that matters,
$
      d<=abs(v-w), quad abs(v-w)<=2 h_*+eta d,
$
so $d<=3h_*$. The total length of unavailable
radii is at most $6 eta h_* N$. Conditional
on the walk to the counting decision, at any
given subset of $j'$ of the $b$ draws the
probability they are all unavailable is at
most $(C(b) eta N)^(j')$. The radii are
auxiliary, with no effect on the walk.

#pagebreak()
= Information at a test

For each available test circle use the
first hit after selection. This is recorded,
as a point $v'$ on an ordinary step with
label $i$, in the coordinate $V_i$. Every
filling of the prefixes gives that same hit.
At this point the actual angular coordinate
on survival is
$
                         t=v'+Delta_(i)(Y).                   quad (12)
$
In particular the *virtual* hit $v'$ suffices
once $Y$ is allowed to vary in its window.
The step label is known too.

The free estimates can use first hits of
*all* the circles by the actual planar
Brownian path in the comparison, filling
the prefixes by their Brownian law. All are
reached after selection in this free law,
allowing continuation beyond the counting
decision. Condition on the test radii after
the selection, before the next step. The
angular density at each first hit is bounded
by $C(b)$ against normalized length, given
the past to the preceding hit or through
selection. Use the Poisson kernel as on
AN page seven. We will bound the chances
of many unavailable circles and of many
bad hits separately. No such density estimate
conditional on availability is being used.

From the choice of the nearest label at
the beginning of the ordinary step, for
all $l>=2$ we have
$
      abs(lambda_l-lambda_i)<=C abs(v'-lambda_l) .
$
Consequently at an actual hit,
$
       t-A_(l)(Y)=(v'-lambda_l)(1+O(xi))
$
by (7), (12). Here $abs(v'-lambda_l)>=8r$.
This holds for the whole allowed parameter
window in (12), with no use of the field.

#pagebreak()
= Trial signs

Here is the sign law at a hit chosen on the
basis of the exterior data. In the free walk
reveal all steps except the trials, including
the ordinary prefixes if desired, and the
planar entrance and exit points of every
trial. Omit trial durations. All the choices
of which label to use and whether to do a
trial depend only on these exterior data.
We can extend the data up to the outer stop.

In a trial entered at distance at least
$3r/4$, both parities of the trial have
conditional probability at least an absolute
$c>0$. Indeed in the root disk use the two
Poisson densities at the lifts of the exit
point, with starting radius at most
$1/sqrt(2)$ in the unit disk. The trials
are conditionally independent by the strong
Markov property and disintegration, just as
on AB page fifteen. After an ordinary step
the new distance is at least $3r/4$, and
immediately after a trial it equals $2r$.
The initial label was discarded to allow
even a very close launch.

No other label can acquire parity uncertainty
from a trial. Combining repetitions up to a
chosen hit after selection, the retained
labels thus have independent signs with
both probabilities at least $c$, also given
the signs on all other labels. The choices
of hit below are from the exterior data and
independent test radii.

For the actual law comparison we only use
tests at available circles before the node
decision. Those tests require only the
retained records, including the trial lifts,
and the auxiliary draws. They are necessary
conditions for the original motion. The free
sign argument does not condition on survival.

#pagebreak()
= The angular and field tests

At a test hit write
$
  Q_l=D_(l)(v',Y_0), quad Q_l=(v'-lambda_l) F_(l)(v',Y_0).
$
Use (12) on an ordinary step of label $i$.
By pages five and fourteen,
$
          D_(l)(t,Y)=Q_(l)(1+O(xi)), quad abs(Q_l)>=c r .       quad (13)
$
Indeed the unit factors in page three vary
by $O(epsilon norm(Y-Y_0))$. The roots in
this comparison use proximity and the fixed
analytic roots of those factors, so
$y_l=sigma_l sqrt(D_l)$ for the signs of
the records, with any fixed root convention
at $Q_l$. The common $rho$ has no restriction
on its continuation sign.

Use the field notation on AN page eight,
writing its vector $Y$ as $Y_"field"$ to avoid
the chart parameter here. Its tests hold with
$
                abs(lambda)+abs(X)<= n^B,
             quad B=100(E+P+A+M+10).
$
Here $lambda$ without subscript is the scalar
from the field. Indeed all $abs(v_l)$ at hits
are at least $c sqrt(epsilon r)$. The potential
estimate AN (6) has error probability
$o(n^(-M-6))$ for a window. Apply the martingale
estimate there over this window, with the
reference value taken at its start.
At any point all except possibly one of
the $D_l$ have inverse polynomial lower
bounds by (2) and (6) here, while that
remaining term is controlled by (1) as in
AB page fourteen. Thus $abs(sum_l q_l/v_l)$
is polynomially bounded throughout.

For retained labels $l$ in the selection
we shall use
$
   c n^(-theta)<=abs(Q_l/a)<=C .
$
This follows from $4 h_*<abs(lambda_l-w)<=sqrt(2)a$
as on AN page seven.

#pagebreak()
= Parameters when the coordinate changes

To apply the field and potential arguments
we must not add an extra angular unknown.
We verify the analytic chart needed for both
cases. Fix a recorded hit $v'$ and its step
label $i$. Put $d_*=v'-lambda_i$. Then
$t-d_*=A_(i)(Y)$ so that
$
                         D_(i)(t-d_*,Y)=0 .
$
Since $s=1+2rho^2 t+rho^4 h$, we have
$
 h=frac(s-1-2rho^2 t,rho^4), quad
 S=frac(s-1-2rho^2 t,epsilon^2 rho^2).
$
Multiplying the equation for $D_i$ by
$epsilon$ gives
$
 &epsilon P_(i)(t-d_*)+frac(epsilon^2 norm(a_i)^2,rho^2) \
 &quad +lr((1-epsilon frac(e dot a_i,rho^2)))
              frac(s-1-2rho^2 t,rho^2)=0 .                  quad (14)
$
Its $t$ derivative at bounded $t$ is
$-2+O(epsilon)$ for $1<=abs(rho)<=2$.
Thus $t$ is the unique bounded solution
locally in $rho,s$, with uniformly bounded
first derivatives. More precisely at each
admissible center the implicit solution is
holomorphic on a bidisk of fixed small
radius, by the uniform derivative and
second derivative bounds. Two bounded
solutions coincide by subtracting (14).

The displayed formulas now give bounded
derivatives for $h,z$, and $O(n^(2E))$
derivatives for $S$. In particular at fixed
$s$ differentiation in $rho$ uses a tangent
to that square level. These are the only
derivative properties of this chart needed
for the potential tests.

#pagebreak()
= Applying the two cases

With the retained labels use AN page nine.
The same dichotomy holds with $T_j$ here.
In either case take $s=tau mu$ in its dyadic
bands starting at $tau_0=exp(-n^(A+1))$, and
on the innermost band use $s=tau_0 mu$.
At a fixed test point use $(rho,mu)$ in (14).

On bidisks of radius $n^(-B)$ about admissible
points we keep the uniform upper and inverse
bounds for $rho$, and on the bands other
than the innermost for $mu$. The $Y$ displacement
from the center is $O(n^(2E-B))$, much smaller
than the window size, so (13) persists by the
same argument. Equation (14) uses the same
nearby zero by continuity. Here admissibility
means the indicated band, the chart bounds
and (12) within the window. It need not use
the signs or the field constraint. After
freezing $s=0$ in the second system of AN page
eleven, allow a further displacement
$C n^(2E) tau_0$ in $Y$.

In the separated case the common target
value and gradient test of AB (28) follows
exactly as on AN page nine. In particular,
with $U=sum_l q_l/v_l$ and $X$ of AN page
eight,
$
 U=s(X-lambda)+O(norm(H)), \
 dif U=(lambda-X) dif s/2+O(norm(H)) dot dif z
$
still hold on the chart at the hit by (14).
On the innermost band the derivative in
$mu$ is at most $n^C tau_0$. All these bounds
are independent of the step label.

#pagebreak()
= Separated choices and column systems

For the separated case apply AN page ten
with chart radius $n^(-B)$, derivative bound
$n^(2B) omega_i$ and
$
                  C_5=D_1=100(P_0+B+10).
$
These bounds follow by Cauchy and (13), with
the same $omega_i=abs(q_i)/sqrt(epsilon a)$
for selected labels. The number of charts
is still polynomial. The Taylor degree
$ceil(n^(A+2))$ and the nested count are
unchanged. Thus at the first available hit
the number of successful selected bit lists
is at most $n^C$ given the exterior data
and other signs, with exponent fixed before
choosing $D_0$ in $k_0=ceil(D_0 ell)$.
Choose $D_0$ so $n^C (1-c)^(k_0)=o(n^(-M-6))$.
The probability of no available hit will
be treated below.

In the dyadic case use the two systems of
AN pages eleven and twelve. Here $l=4$ in
the bands $abs(s)>=tau_0$ and $l=3$ on the
innermost band. We keep (7), (8), (9) of
AN with $t$ given by (12). These are pointwise
equations or site rank bounds, independent
of the choice of angular coordinate.
Freezing $s=0$ costs at most $n^C tau_0$
before scaling, by the derivative bounds of
page seventeen and the inverse polynomial
bounds at the tests. The scaled error is
still negligible for any fixed polynomial
accuracy. We therefore have $2l-2$ real
unknowns, using $rho,mu,lambda$ or
$rho,lambda$ in the respective systems.

#pagebreak()
= Blocks and angular powers

For the dyadic case set
$
 J=ceil(1000 B), quad L=ceil(J/beta), \
 D=binom(2L+5,3), quad m=ceil(200(J+5)D/beta), \
 K=(P+5)L.
$
Use the block extraction of AN pages
thirteen to fifteen on the monomials of
degree at most $2L+2$ in $a_i$. Use these
$D,m,K$ in the maximum determinant argument
and leave its slab width $n^(-theta)$.
Here the angular positions in (12) of AN
are $lambda_i$ and the forbidden radius is
$a'$ on page twelve. The bound on the
selected population in each child is exactly
what that argument uses. The number of
disjoint blocks is $ceil(n^(beta/2))$.

We give the modifications to the uniformity
argument of AN pages sixteen to twenty. In
the matrix AN (13) use
$
        gamma_l (Q_l/a)^(-L-3/2) tilde(y)_l,                quad (15)
$
taking real and imaginary parts, with row
and factor notation there. In (15) the index $l$ runs over
labels within a block. In the coordinate $T=(v'-w)/a$ the
angular functions are
$
 Q_i/a=(T-tilde(alpha)_i) F_(i)(w+a T,Y_0),
              quad tilde(alpha)_i=(lambda_i-w)/a .
$
The normalized first zeros have gaps at
least $a'/a$, and are exterior by a factor
at least two to each normalized test circle.
At $a=0$ again the factors are linear with
distinct first zeros. When $a>0$ we need
only the first zeros to distinguish the
rows. We do not require separation of the
farther zeros.

#pagebreak()
= Independence and uniformity

Indeed the first zero for one label cannot
equal any of the farther zeros, by page
three. After reflection in the test circle
the corresponding reflected first zero is
also private to that label. The monodromy
proof on AN page seventeen uses only loops
about these two zeros per row. It applies
to the full compact family allowing
$0<=a<=1$, $w+a tilde(alpha)_i=lambda_i$,
the present fixed bounds on the site and
parameter data, and the same lower bounds
on the normalized gaps, circle radius and
rescaled real determinants as in AN.

This family is semialgebraic. In particular
one may allow the common $epsilon$ to range
from zero to a fixed small constant with
the closed bounds on $Y_0$. The designated
roots are fixed by their two disjoint disks.
Thus all the estimates (15), (16) of AN
follow with the same proof, choosing
$theta$ sufficiently small. The normalized
angular factors have powers of order $L$,
and we require also
$
                  (L+3) theta<beta/4 .
$
Take this choice after $J,L,D,m,K$ and
before fixing $b$ on page thirteen. In
particular all semialgebraic exponents in
that choice depend on fixed dimensions,
not on the number of spatial levels. The
goodness and exterior power arguments of AN
are unchanged. We obtain at each test circle
an exceptional fraction $O(n^(-c'))$ of its
normalized length per block with some
$c'>0$ independent of $b$. The estimates
use only $v'$ in the virtual plane, with no
choice of step label in the definition of a
good block.

#pagebreak()
= Finding an available good test

Use the first available test with at least
half the blocks good. For the separated case
consider every test good. In either case
the chance of having no such test on the
node event in the free comparison is
$o(n^(-M-6))$ for large enough fixed $b$.

To see this, first allow crossing on any
part of the free path after selection.
Each successive test has conditional
probability at most $C(b) n^(-c')$ of fewer
than half good blocks by page fourteen,
Markov's inequality and page twenty-one.
For any subset of $j'$ tests, failure on
all of them therefore costs at most
$(C(b) n^(-c'))^(j')$. This conditions on the
chosen radii before the first crossing.

On the other hand, for missing prefixes
condition on the trajectory, using page
thirteen. The bound for unavailability on
a given subset is at most
$
                       (C(b) eta N)^(j')
$
and $eta N<=n^(-beta/2)$ for sufficiently
large $n$. Thus a union bound over subsets
of size at least $b/2$ in either calculation
suffices. Choose $b$ after $c',beta,M$.

This argument concerns records through the
node decision, before the cap. On reaching
the node threshold with the child bounds,
all crossed circles that were available had
their first hits in those records. The
choice among these and both types of failure
can be bounded in the free law independently
of the trial parities. We may reject as
unavailable a circle meeting any omitted
disk up to the decision, regardless of when
the meeting occurred.

#pagebreak()
= Taylor errors at a good test

Apply AN pages twenty-one to twenty-three.
Keep the common choice of $l$ complex
coordinates in one system on a positive
fraction of blocks, and use the independent
signs as on page fifteen here.

In the calculation of AN (17), the angular
power now uses $Q_i/a$. The perturbation
$
                  (D_(i)(t,Y)-Q_i)/Q_i
$
is $O(n^(-4beta))$ by (13). Expand through
order $L$. After taking out the power
$(Q_i/a)^(-L-3/2)$, the degree in $a_i$ is
at most $2L+2$, since for the common $t$
given by (12) both $D_i$ and $Q_i$ have
degree at most two in the site vector.
The step label in (12) is fixed, including
when it belongs to the block. Its shift is
a single number used in all rows.

The coefficients before the row rescaling
cost at most $C n^(P L) norm(x)$ for a real
frequency $x$, since $1/a<=n^P$. Thus the
discarded directions cost $C n^(-5L) norm(x)$
before the angular power. By page twenty-one
that power is at most $C n^((L+3/2) theta)$.
The Taylor error itself is at most
$C n^(-4 beta (L+1)+2theta) norm(x)$.
Both errors fit the $O(n^(-2J) norm(x))$
of AN (17). Its lower bound follows by
the same calculation, using $(Q_i/a)^L$
on the chosen rows and $L theta<1/4$.

Consequently AN (18) holds with small ball
radius $C n^(-J)$. The frequency range for
its proof is $n^(4 C_0+5)<=norm(x)<=n^J$.

#pagebreak()
= The parameter count

Use the mesh argument of AN pages twenty-four
and twenty-five, with the following generous
bounds. At most $n^(4B+1)$ charts per band
suffice, using half disks or half bidisks
from page eighteen. The free columns of AN
(8) are bounded by $C n^(2theta)$ and have
Lipschitz constants at most $n^(2B)$ on
these smaller charts by Cauchy. For the
fixed part $Psi$ again use a bound
$exp(C n^(A+1))$ on the enlarged charts
and a Taylor approximation of error
$n^(-J)$ and degree at most $n^(A+2)$.
These follow from the analytic implicit
chart, (13), and the same band and charge
bounds as in AN. The fixed part still
depends affinely on the scalar $lambda$.

Use mesh $n^(-J-3B)$ on the $2l-2$ real
parameters and the approximated entries
of $Psi$ within the cube of radius $n^2$.
There are at most $n^(J+5B)$ threshold tests
since $abs(lambda)<=n^B$. Thus the total
cost in samples, including bands and charts,
is at most
$
          C n^((2l-2)(J+5B+A+3)+4B+1+A+1).
$
Within a record the variation costs
$O(n^(-J))$ even summing over the free
labels. By AN (18) at a sample the bound is
$
                 C n^(-2l(J-4 C_0-5)).
$
For $l=3,4$ the product is $o(n^(-M-6))$
by the choice of $J$. This uses the exterior
data and other signs as conditions, with no
free signs used to choose a mesh.

#pagebreak()
= Assembling the comparisons

In the free walk, before the cap, require
the counting decision at our node with
the child bounds. If there is an available
good test, impose the necessary field and
value tests there, allowing all the unknown
parameters. This event has probability
$o(n^(-M-6))$ by pages nineteen and
twenty-four, and absence of the test has
the same bound by page twenty-two.

All needed information for the comparison
is in the records up to the decision. For
example, the availability and goodness of a
test can be checked on those records by
first discarding the radii meeting the
missing disks, then finding the first
retained crossings. No artificial filling
of a prefix affects that decision. The free
probability estimates can use more data
as explained on pages fourteen and fifteen.
The parameter tests may be taken with closed
bounds on compact charts with finitely many
root choices, so the existential tests at
the hits are measurable.

Apply the law domination on page nine,
sum over the $O(n)$ nodes, and include the
cap error and the original potential error.
This gives at most $o(n^(-M-5))$ probability
in one window of reaching $k$ distinct trial
labels, including entry to a possibly
unfinished last trial. With that error the
number of steps used, including a last
incomplete one, is at most $N+1$ by pages
ten and eleven.

These estimates are uniform conditionally
at window starts. Sum up to the bound (5)
on windows and include its error. Thus up
to $o(n^(-M))$ probability there are at most
$C n^(2delta+9beta) ell^2$ visits counted
by distinct trial labels per window. This
proves (3).

#pagebreak()
= Recording the endpoint signs

The step bound gives a short direct recording
also when each window starts at a different
point. At each step endpoint, including a
last incomplete one, record fixed sectors
of width $pi/16$ for all $v_l^2$ at once,
using half-open sectors. This takes at most
$n^C$ choices by the polynomial sign bound
of AB page twenty-eight in the six real
coordinates of $z$. Indeed the sector tests
only need real linear tests on the squares,
which are polynomials in these coordinates.

On one ordinary step the continuous arguments
of the squares change by less than $pi/2$.
To check, for every $l>=2$ the factor
$t-A_(l)(Y)$ stays in the disk of radius
$
                (1/4+O(xi)) abs(v-lambda_l)
$
about $v-lambda_l$ by (9). Its arguments
have range less than $0.6$ radians for large
$n$. The factor $R$ has argument variation
in range $o(1)$, and $F_(l)(t,Y)$ has range
of arguments less than $0.5$ radians.
For the latter use its fixed leading
coefficient and a root within $1/2$ of
$-4$ changing by $O(epsilon)$, with $t$
within $d/4+O(epsilon)$ of $v$ and
$d<=1.4$, $abs(v)<=1+O(epsilon)$.
The same bounds hold on a trial except
for the trial label, since for the other
labels the $2r$ disk is much smaller than
the gaps in (6).

From the sector records at the two ends
the lifted sector for the endpoint root is
therefore fixed by the starting choice.
There is a unique integer turn consistent
with the argument range and the two sectors.
For a trial record the label and allow one
arbitrary further bit.

#pagebreak()
= The list

Start with the actual initial sectors and
root choices. The preceding recording uses
at most $n^C$ choices per step and leaves
each final root within one sector of width
$pi/32$, hence within one open half-plane.
It is uniform over the starting positions
of later windows.

The number of steps before the exceptional
set is removed is unrestricted. After its
removal it is bounded by
$
                    C n^(2delta+9beta) ell^7
$
by (5) and (10). Summing over record lengths
proves (4). This completes the probability
and packet estimates.

The construction allows a single corrected
position to lie very close to the angular
coordinate already at a restart. No estimate
on the logarithm of that single distance is
needed for starting the trial comparison.
The conditions involving the site geometry
are used for the spacing of different
positions, for the four-column test and for
the bounded angular factors.

We give a site criterion for (2) next.
In particular the hypothesis can hold even
when some of the uncorrected positions are
exactly identical. As required by the
four-column condition, it will not allow
three labels on one common ray of site
vectors $a_i$.

#pagebreak()
= A test on the sites alone

There are constants $0<c<C$ such that
(2) with $delta=0$ and a sufficiently small
fixed $c_*$ holds on the entire region (1)
under the following pairwise alternative.
For each $i,j$ let $d=norm(a_i-a_j)$.
Require either
$
           abs(alpha_i-alpha_j)<=c epsilon d
       quad "or" quad abs(alpha_i-alpha_j)>=C epsilon d .
                                                               quad (16)
$
For the larger gaps use the Lipschitz
estimate in the proof of (7), here for
$A_i-alpha_i$ itself.

For the smaller gaps write $a_i=b l$ with
$b=norm(a_i)$ close to $17$ and $l$ a real
unit vector. Use different such parameters
for each label. The uncorrected root
$alpha(l)$ depends only on $l$. On a
sufficiently small site ball this gives
smooth coordinates on the sphere with
Lipschitz inverse, by the rank assertion
of AB page three and homogeneity.

Put $g(l)=-phi' (alpha(l)) dot l$, the derivative
of the angular polynomial for $l$ at its
nearby root. The correction has the expansion
$
    A_i-alpha_i
      =-epsilon frac(S/b+b/(2R),g(l))
                  + O(epsilon^2).                            quad (17)
$
The error has first derivatives in $b,l$
of the same order by the simple root formula.
This follows also by dividing $D_i$ by $b$
before expanding.

#pagebreak()
= Comparing the corrections

At fixed $l$, the difference of the main
terms in (17) between radii $b,b'$ is
$
          -epsilon frac(b-b',g(l))
                       lr((1/(2R)-S/(b b'))).
$
Its modulus is at least $c_1 epsilon abs(b-b')$
because $abs(1/(2R))>=1/4$, $abs(S)<=1$ and
both radii exceed sixteen. In the small-gap
case of (16), the change in direction is at
most $C_1 c epsilon d$ by the Lipschitz
inverse, so $abs(b-b')>=d/2$ for large $n$.
The remaining change of the correction from
the direction is $O(epsilon^2 d)$, also
allowing the difference of the errors.
Choosing $c$ small gives (2).

The two alternatives leave a range of
comparable sizes. In that range the terms
can genuinely oppose. For example, for
fixed $R,S$ and a prescribed corrected
position near the middle of the site chart,
one may change $b$ and solve for $l$ to
keep that position exactly fixed. The map
of $l$ is still locally invertible by the
same argument, with the correction now
included. Thus the comparison (2) requires
more information than a lower bound on
site distances.

#pagebreak()
= Many coincident pairs

Here are arrays meeting (16) and the
four-column margin for some fixed $C_0$.
Keep eight singleton labels besides label
one, adding one more singleton if needed
for parity. Divide the rest into pairs.
Choose independent uniform unit directions
on a fixed small cap about $(-8,0,15)/17$,
one for each pair or singleton. For each
individual label choose an independent
radius uniformly near $17$. Use the resulting
vectors $a_i$ in the site ball.

The angular position is identical for the
two labels in a pair. With probability
tending to one, distinct groups have
positions separated by at least $n^(-2)$,
by the bounded density on the angular disk.
The same holds if the singleton directions
and radii are restricted to fixed smaller
open subsets. Thus (16) holds with probability
tending to one.

For the margins, multiply finite columns
other than label one by $norm(c_i)^2$ to
give
$
                          (norm(c_i)^2,c_i,1).
$
Almost surely three different $c_i$ are
not collinear, including when two come
from a pair. This settles four finite
columns including label one. It also
shows why no three site vectors $a_i$ on
one ray are allowed. For four finite columns
other than label one, affine independence of
the $c_i$ suffices. This holds almost surely
unless they form two pairs, since any
unmatched site in the four has a density
on an open set independent of the other three.

#pagebreak()
= Checking the margins

For two pairs on different directions the
four $c_i$ lie in a plane through $p$. The
lifted columns are dependent precisely if
the four positions are on a circle there.
Indeed an affine relation expressing the
square norm on the plane gives a circle,
and conversely. At the intersection $p$ of
the two lines the products of distances to
the two points on each would then agree,
by restricting the circle equation to each
unit direction. This has probability zero
by independence of the radii.

With the last column $(0,0,1)$ we need
only noncollinearity of three $b_l$. Three
of the $c_i$ are linearly independent almost
surely, also in the paired case since the
two from a pair are linearly independent
and the third has a density. This suffices
after inversion. For $b_1=0$ use the same
two-vector independence.

These checks imply inverse polynomial
margins with probability tending to one for
a sufficiently large fixed exponent. As in
AB pages thirty-nine and forty, use one
nonzero minor for each of the finitely many
types. In rational coordinates on the cap
its numerator is polynomial in the independent
variables and $epsilon$. Divide out its
lowest power of $epsilon$ and use the uniform
analytic sublevel argument there, including
zero in the remaining family. Denominators
are bounded and bounded away from zero.
Use a union bound over $O(n^4)$ choices.

#pagebreak()
= A tighter cloud and the launch

The paired directions can instead be chosen
in a shrinking cap of radius $n^(-E-6)$
about the same central direction. Use uniform
directions there, or a uniform sample in a
disk of proportional radius in rational
coordinates. Keep the singleton directions
in fixed open sets away from this cap. With
probability tending to one all the sampled
radii have pairwise gaps at least $n^(-3)$.
Hence the paired sites satisfy the smaller
gap alternative in (16) throughout the cloud.
The same margin proof works, using uniform
rational coordinates scaled by $n^(-E-6)$.
After clearing denominators we have a finite
sum of powers of $1/n$ with polynomial
coefficients, for fixed $E$, and can divide
out its first nonzero power as before.

For either choice we can arrange an actual
complex launch with $H=0$. Use the eight
singleton neighborhoods of AB pages forty
and forty-one, restricted away from the
central direction, and their full-dimensional
sampling in cap coordinates and radii. Use
$t=1/4$, $R=1$, $S=0$. In the tighter cloud
all its $D_i$ have modulus at least $c epsilon$
at launch, by the positive $epsilon norm(a_i)^2/2$
term. In the first example the random paired
directions avoid the disk of radius $n^(-2)$
in angular position about $1/4$ with probability
tending to one. Keep all unselected singleton
directions away as well.

Thus giving the unselected labels $i>=2$
magnitudes $exp(-n^A/2)$ costs only
$n^C exp(-n^A/2)$ in the launch system.
The real eight-column solve of AB gives the
remaining charges of sizes comparable to
$sqrt(epsilon)$ as there.

#pagebreak()
= What the examples test

In both cases one can start on a local
curve in two field rows through the launch,
using the same dimension argument as in AB.
One may also use the constant map for a
check on the meaning of visits. In the
tighter cloud the launch itself lies within
$n^(-2)$ of all its angular positions for
large $n$, including a number proportional
to $n$ of *distinct* positions even when
multiplicity from the pairs is ignored.
But it stays at least $c epsilon$ from the
corresponding corrected zeros. Thus the
change of the visit test cannot just be
discarded for the allowed launches.

No continuation to a distant boundary is
claimed by these examples. Nor do they
imply anything about reaching the chart
from a real launch. The theorem controls
the law on the chart, even at sign changes
among closely spaced uncorrected positions,
under (2). We finish with a contrasting
example testing that last assumption.

#pagebreak()
= Simultaneous corrected collisions

Change the construction on page thirty as
follows. For each pair select its independent
unit direction $l$, angular position
$alpha=alpha(l)$ and individual radii $b$
as there, with fixed small ranges. Let
$
       phi(alpha)=E_1+ii E_2, quad m=norm(E_1),
                     quad f=E_1/m .
$
The two real vectors $E_1,E_2$ are perpendicular
to $l$, orthogonal to each other and of the
same positive norm. This follows from the
null square of $phi$ and $phi(alpha) dot l=0$.

Use the individual site vector
$
             b sqrt(1-(epsilon b/(2m))^2) l
                       +frac(epsilon b^2,2m) f .            quad (18)
$
Its norm is $b$ and its product with
$phi(alpha)$ is $epsilon b^2/2$. In particular
the two corrected zeros in each pair agree
exactly at $Y=(1,0)$ by page three. This is
simultaneous for every pair. Take the same
eight or nine singleton sites as before,
without the change (18).

The construction remains within the fixed
site ball by taking the ranges in its interior.
One may choose the paired direction cap
at a fixed small distance from the central
direction, so that $1/4$ is separated from
all the common corrected positions. Each
such position uses the original direction
of the pair, before the change (18).
The uncorrected zeros for the new site
vectors in a pair are different almost
surely, since their unit directions differ.

#pagebreak()
= Checking the colliding example

We detail why the margin still holds for
some fixed $C_0$ with probability tending
to one. Use rational coordinates for the
random directions with bounded densities on
small disks as before. The site vectors
$a_i$ given by (18) are real analytic in
the random data and in $epsilon$ near zero,
and reduce to $b l$ at zero.

For four finite labels other than one the
rows $(norm(c_i)^2,c_i,1)$ are obtained from
$
                         (norm(a_i)^2,a_i,1)
$
by a common invertible column operation with
inverse of norm $O(epsilon^(-2))$, by expanding
$c_i=p+epsilon a_i$. At zero the latter rows
have full rank generically by the circle
and affine tests of pages thirty and
thirty-one, applied to the radii and
directions without translation. When label
one is included it suffices to use the
three remaining rows $(a_i,1)$ in the same
way, by projecting away the first entry
before the affine column operation.

With the last column included, use linear
independence of three $c_i$ or two when
label one is included. For three, subtract
the first vector from the others and divide
the differences by $epsilon$. At zero the
resulting three vectors are $p$ and two
differences of the sampled radial vectors.
These are linearly independent generically.
With two from a pair this uses the independent
third direction and that $p$ is not on the
first line. With no pair the three vectors
sample open sets independently before taking
differences. For two $c_i$ just use $p$ and
one difference in the same way.

#pagebreak()
= What remains at a collision

Thus in each case a minor of a transformed
matrix has an analytic limit nonzero for
some data at $epsilon=0$. Its sublevel
probability at a small width is bounded by
a fixed power of that width, uniformly for
small $epsilon$, by the argument on AB page
thirty-nine. The analytic parameter ranges
may be taken connected with compact closures.
There are finitely many types, and all
changes of scale cost at most fixed powers
of $n$. A union bound again gives the
four-column margin.

At $t=1/4$, $R=1$, $S=0$, the $D_i$ at
paired labels are bounded away from zero
by the choice of cap on page thirty-four.
The same singleton solve gives allowable
charges with $H=0$. In particular there
are actual complex launches in (1) with
the four-column margin at which (2) fails
at linearly many disjoint pairs, even if
one asks for (2) only at the beginning
of the first window.

This example obstructs deducing (2) simply
from the margin and pointwise field equations.
It gives no lower bound on the number of
packets needed in a motion. At corrected
collisions the proof would have to account
for joint turns or replace the step comparison.
A high probability packet estimate under
the four-column margin alone in this chart
remains open here.
