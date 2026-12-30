#set document(title: "Sign transfer and Green exclusion from a quadratic jet")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let bj = link("maxwell-balanced-jets.typ")[quadratic jet test]
#let fp = link("maxwell-folded-priority.typ")[one variable proof]
#let am = link("maxwell-active-minors.typ")[active pole proof]
#let dp = link("maxwell-distance-priority.typ")[distance argument]
#let gl = link("maxwell-green-levels.typ")[Green level proof]
#let gc = link("maxwell-green-charts.typ")[Green domain estimates]
#let pa = link("maxwell-polar-area.typ")[polar area proof]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let ct = link("maxwell-contact-transfers.typ")[contact transfers]
#let grad = math.nabla
#let diam = math.op("diam")

= A sign test at high Taylor orders

The #bj gives separation of centers in a
plane from a quadratic expression in the
coefficients of a holomorphic field. Here
we turn this into control of square root
directions. The logarithmic cost depends
on the sizes of the charts and the number
of labels. Any fixed polynomial growth of
the Taylor order is allowed.

There is a price in the hypotheses. We need
an upper bound on the field on three balls
at *each* point being tested. When this
holds, one comparison at a real harmonic
launch forces a short list of possible exit
packets with significant total probability.
The packet conclusion applies also to
roots omitted in computing the field.

On the polar curve this excludes such a
launch on any large connected set sufficiently
high in the Green function of all the
physical marks. The field for the test can
come from any one chosen subset of charges.
We give the resulting necessary condition
for a large count, including the possibility
of a complex center with large field on a
slightly different ball. The results are on
paper.

#pagebreak()
= Positions and roots

Take $n$ sufficiently large and $ell=log(n+2)$.
Use changing constants $C$ depending only on
the fixed bounds on degrees and exponents.
Take
$
 ell<=K<=n, quad X=K+n^(2/3) ell, \
            E=C (X+sqrt(n X) ell) ell .                      quad (1)
$
On a compact metrizable space take continuous
data $Z in CC^3$, $norm(Z)<=n^C$, and at most
$n$ continuous nonzero roots $v_i$ with
$
                            v_i^2=G_i (Z).
$
Use the Hermitian norm in space. The $G_i$ are
polynomials of fixed degree and polynomially
bounded coefficients. For $delta=n^(-C_0)$,
with fixed $C_0>=1$, at most three values
$abs(G_i)$ are below $10delta$ at a
given point. A test disk is a continuous
map from the open unit disk into this space
with $Z$ holomorphic.

On a list $I$ of retained labels suppose
$
                  abs(G_i)>=e^(-K) quad(i in I).
$
Use a fixed cyclic order on $I$ with at most
$C n^(2/3)$ crossings of each modulus threshold
for $abs(G_i)$ at each position. For instance
one may take a cycle on all labels and
shortcut the omitted labels. There is no
positive uniform lower bound required on
$abs(G_i)$ outside $I$.

A window prescribes a direction for every
$v_i$ with angular tolerance $pi/5$. We use
circular distance for angles.

#pagebreak()
= Three comparisons

Use a vector $F$ of polynomially many
holomorphic functions of $Z$ on the local
sheets with the retained roots. At each
actual position require extension on this
sheet over a ball of radius $e^(-C K)$
with $log norm(F)<=n^C$, using maximum norm.
Take the radius small enough for all retained
roots to continue. The extensions must agree
on overlaps on the same retained sheet. This
is automatic for a single holomorphic formula
on the retained graph.

As in the #bj take fixed numbers
$
      K ell^4<=b<=n^C, quad 10<=mu<=n^C, quad
           Lambda=mu b, quad abs(H)<=n^C , \
               epsilon=10^(-7), quad gamma=10^(-6) .
$
Require at every actual point
$
 log M_(x b)<=-H-Lambda log x+epsilon Lambda
                         quad(x=0.99,1,1.01),                 quad (2)
$
where $M_f$ is the supremum of field norm on
the ball of radius $e^(-f)$ about the point
on its sheet. We mean the ball in the full
three complex variables.

Use the normal list of Theorem 1 of the #bj
and the scores $S_u$ of (4) there. Put
$
                         S=max_u S_u .
$
In computing each $S_u$ use the given field
in the same sheet. Neither those tests nor
the sheet identification use omitted signs.
The roles of (2) are to bound $S$ and to
exclude competitors of a point with high
score in the corresponding transverse plane.

#pagebreak()
= Sign transfer

*Theorem 1.* For any input window there is
a continuous function $0<=U<=1$ on this space,
subharmonic on all test disks, with
$
  U>=e^(-E) quad "in the window at" S>=-gamma Lambda/2 .
                                                                  quad (3)
$
Its positive set lies in $S> -20gamma Lambda$
and is covered by at most $e^E$ output windows.
In particular (3) applies in the window when
the Taylor tensors are real and trace free,
and
$
                          M_b>=e^(-H) .                      quad (4)
$
This follows from the real assertion of the
#bj. There is no regularity requirement on a
zero of the tested field, nor need that field
vanish at the start. On a compact bordered
Riemann surface with $Z$ holomorphic on the
interior, the output windows have total exit
probability at least $e^(-E)$ from every launch
in (3), by the submean inequality.

We use the surface proof in the #am, in the
form of the #fp on the retained graph. The
new inputs are the exclusion of competing
centers and the supply of polynomial models.
We have two transverse coordinates. There can
be arbitrary extra roots of the models, even
between nearby centers. The equivalence
relation on witnesses below does not use
their number.

We first fix one $u$ and prove (3) when its
own score qualifies. Write $Z=(y,t)$ as on
page three of the #bj, with $t$ normal to
the plane. Take $J=e^(C K)$ in the rest of
this proof, with changing $C$. Then
$log J=o(b)$ uniformly.

#pagebreak()
= Choosing the sheets

On the retained list take unit phases
$alpha_i$ and use the cyclic product
$
 W=product_(i arrow.r l)
     lr((abs(frac(1+frac(alpha_i v_i,alpha_l v_l),2))^2+
                                    n^(-4)))^(1/2) ,
$
using one for an empty product. Its log is
plurisubharmonic on the retained graph.
On local charts this log and the embedding
$
                         Z'=(Z,(v_i)_(i in I))
$
are Lipschitz with bound $J$ by the root lower
bounds, after decreasing chart sizes to keep
relative changes small.

Pages eleven and twelve of the #fp give
$log W<=C_1 X$. Also the bound
$
                         log W>=-C_2 X                       quad (5)
$
restricts the retained signs to $exp(C X)$
windows for every fixed $C_2$. Indeed the total
variation of $log abs(v_i)$ on the cycle is
$O(n^(2/3) ell+K)$, using the crossings down
to $10delta$ then the three exceptions. In
the cycle expansion the rounded neighbor
cosines and the reference sectors have
polynomially many possible words. As there,
these are fixed degree sign tests, now in
six real variables. Also polynomially many
choices of phases suffice so that at any
point of the input window some choice gives
$
                      abs(arg(alpha_i v_i))<=1/n
                                  quad(i in I).
$
Use the simultaneous fine sectors of the
squares, lifting on the prescribed arcs.
For that choice $log W>=-C/n$ by multiplying
the geometric mean bounds around the cycle.
Fix one choice and require this phase
accuracy for launches.

#pagebreak()
= The local score

Use $C_1>=1$ from (5). Define
$
 h=1+frac(max(S_u,-0.001 Lambda),Lambda)
             +frac(gamma,100C_1 X) (log W-C_1 X) .           quad (6)
$
On the local sheets this is continuous
plurisubharmonic. At actual points it is
at most $1+0.2gamma$ by page five and (5)
of the #bj. At launches it is at least
$1-0.52gamma$. On displacements of size
$e^(-b)/10$ or less from an actual point
the change is at most $J e^b$ times the
displacement by (14) there.

Take as centers all actual projections to
the retained graph where
$
                            h>=1-12gamma .
$
These form a compact set and satisfy (5)
with some fixed $C_2$ for the lower bound
on $log W$. They satisfy (7) of the #bj by
$12gamma<10^(-4)$. At each of them its
separation theorem applies with *any*
second point in the same local field chart
having the inner estimate in (2).

Take a maximal $sigma$-separated net of
centers in $Z'$ with $sigma=e^(-C_3 K)$.
Choose $C_3$ large enough that balls of
radius $2000sigma$ in the base stay in
the chart and continue every retained root
with small relative change. By increasing
$C_3$ the continued roots can be made to
change by at most $e^(-2K)$ in absolute
value on such a ball. A point of the graph
within $100sigma$ in $Z'$ therefore has
exactly those branches.

#pagebreak()
= Charts and polynomials

Use a chart at each net point, applying it
within $10sigma$ and considering net points
within $50sigma$ neighbors. There are at
most $exp(C X)$ net points. In one window
the distance in $Z'$ is bounded by $J$ times
that in $Z$ by factoring differences of
squares. Use (5) and a mesh of size
$sigma/(10J)$ in six real variables.
At most $J$ net points occur in any ball
of radius $100sigma$ in $Z'$, since the
retained signs are then fixed locally as
on page six. Enlarge the factor 100 there
to 200 when comparing to one such net point.

At each net point use Theorem 2 of the #bj
on the base ball of radius $20sigma$ with
the given field on its sheet. In that theorem
use $-log(20sigma)$ in place of its $K$, allowed
by the choice of $b$ and $C_3$. We obtain a
polynomial list of points with multiplicity
in each $t$ fiber, from two monic polynomials.
Every center in range is within
$
           e^(-(1+0.9eta)b), quad eta=10^(-4)
$
of some such point in that fiber. Set
$
     kappa=10^(-6), quad R_l=e^(-(1+l kappa)b) .
$
Throughout choose $V=n^C$ large enough after
all polynomial and chart bounds. By (19) of
the #bj for changes in $t$ up to $100e^(-V)$
each coordinate root changes as a set by
at most $e^(-100b)$ in Hausdorff distance.
A continuous branch stays within $e^(-90b)$
of its initial value on such disks. The
bounds are uniform over all charts.

#pagebreak()
= Witness neighborhoods

Take as witnesses the union, on the retained
sheets, of the open balls in $Z$ of radii
$4e^(-V)$ about the centers on page six.
At each witness in range of a chart, some
polynomial point in that chart at the same
$t$ is within $R_(50)$ in $y$ by page seven.
Indeed the center giving this witness still
lies well inside the $20sigma$ ball and on
the same determinations.

Suppose two points at the same $t$ with
matching determinations, one a witness, the
other a witness or actual point, are within
$5R_(-3)$ in $y$. Then in fact
$
                       norm(Delta y)<R_(30) .                quad (7)
$
Matching means continuation by short
segments, with the same local chart on
several such segments by $5R_(-3)<<sigma$.

To see (7) take the center giving the first
witness. Use its $t$ and keep the $y$ of
the second point. This changes the latter
from an actual position by at most $20e^(-V)$
in the base, on the same local sheet. Thus
the inner bound on $log M_(1.01b)$ there is
at most $-H-0.0096 Lambda$. Indeed (2) gives
strict slack, and changing the arguments
in the suprema costs $exp(n^C-V)$ in absolute
field error by Cauchy on the chart, before
the final choice of $V$. Apply (8) of the
#bj to the first center. The outer radius
$e^(-(1-eta)b)$ exceeds the possible separation.
Thus the new distance from the center is
below $e^(-(1+eta)b)$. Returning to the
original points proves (7).

#pagebreak()
= One surface

Identify witnesses over the same $t$ with
matching determinations and $y$ distance
at most $R_(-3)$. This is transitive by (7).
The quotient is a Riemann surface with local
coordinate $t$, by pages twenty-one and
twenty-two of the #fp. Indeed one can move
either witness at fixed $y$ on changing $t$
slightly. By the strict gain, saturations of
open sets are open and small neighborhoods
give coordinate disks. Second countability
passes through an open quotient. The relation
is closed within the witness space by (7)
and continuation on common charts, giving
the Hausdorff property.

The fiber size is at most $exp(C X)$. In
a chart, two witnesses using the same close
polynomial point are equivalent, by page
eight. Use the polynomial cost per chart
and the net count.

Let $K_0,K_1$ be the images of the closed
balls of radii $2e^(-V),e^(-V)$ respectively
about the centers on their sheets. They
are compact and $K_1$ lies in the interior
of $K_0$. As there, take a relatively compact
domain $O$, possibly disconnected, with
analytic boundary containing $K_1$ and
with closure in the interior of $K_0$.
If there are no launches take the zero
function from the start. Over a disk of
radius $e^(-V)$ every class in $K_1$ has a
section in $K_0$ given by fixed $y$.
For a launch use its own $y$ so the section
lies in $K_1$.

We will evaluate (6) on representatives of
these classes. There is no need for a
holomorphic section on the whole surface.

#pagebreak()
= Disks of regularity

On each chart cover the needed $t$ disk
of radius $12sigma$ by the concentric thirds
of disks $D$ with radii $r_D$ between
$e^(-2V)$ and $e^(-C_4 K)$. Choose $C_4$
large after $C_3$. As on pages twenty and
twenty-one of the #am, one can use at most
$J$ disks per chart with bounded overlap of
the doubles there, as follows.

+ On regular disks all polynomial coordinate
  roots for this and neighboring charts
  split on $4D$. On $2D$ each branch of
  polynomially bounded size somewhere has
  oscillation below $e^(-C_4 K)$, using the
  fixed polynomial bound on the positions
  enlarged by two. Each coordinate difference
  of any two branches, divided by $R_l$ for
  $l=3,4,5$, has oscillation below $1/4$ on
  $2D$ if of modulus at most two somewhere.
+ On terminal disks $r_D<=e^(-V)/100$.

For the regular disks mark branch values
of the square free curves and the values of
the projection at which any tested function
takes one of a grid of values, omitting
constant functions. This uses the construction
on pages twelve and thirteen of the #dp,
with a finer fixed factor in the grids for
the stated oscillations. Apply it separately
in the two coordinates including the
differences on fiber products. Polynomial
degree, $J$ neighbors and grid sizes at most
$J$ give at most $J$ marks. Stop subdivision
at side $e^(-V)/1000$ as in the #am. The
number of scales is polynomial, already
allowed in $J$.

#pagebreak()
= Assigning blocks of points

Over the center of each disk group the
polynomial points of its chart in blocks
using edges of $y$ length at most $R_5$.
To a witness in chart range over $D$ assign
a block. Start with any polynomial point
within $R_(50)$, then follow its two branches
to the disk center, using the close matches
of page seven on terminal disks.

By (7) equivalent witnesses in range assign
the same block. Indeed at the original $t$
the two polynomial points are within $2R_(30)$.
On a regular disk their continued difference
has norm less than $R_5$ at the disk center
by the two coordinate oscillation estimates.
The same follows at once on terminal disks.
This covers all choices of polynomial matches.
Assignments are locally constant on the
part of the surface with a witness in range.
For example along a section with fixed $y$,
any sequence of nearby choices has a
subsequence limiting to a polynomial point
at distance at most $R_(50)$. The same
comparison, valid also with closed tolerance,
puts the choices in the original block.
Use continuous branches in the regular case
and the small root groups in the terminal case.

Select any one point per assigned block, using
its holomorphic branches on $2D$, or its
constant central value on a terminal disk.
Write $Z_D=(y_D,t)$ for the representative.
At each assignment, for *every* witness of
its class,
$
                         norm(y_D-y)<=R_4 .                  quad (8)
$
Each chain has polynomial length, each edge
still has length at most $2R_5$, and (7) also
compares to witnesses outside the chart range.
This is why extra polynomial points do not
produce a cost in the scale $b$.

#pagebreak()
= Evaluating the representatives

The representative stays on the chart over
$2D$ by the oscillation estimate, once its
block has been used. Continue all retained
roots there from the chart. In the embedded
coordinates write this holomorphic map as
$Z'_D$. Its oscillation is below $sigma/100$
by the choice of $C_4$. At any assignment
it is within $J R_4$ of each corresponding
embedded witness. On the overlap of any two
assignments $D,D'$ put $rho=min(r_D,r_(D'))$.
Then
$
  norm(partial_t Z'_D-partial_t Z'_(D'))<=J R_3/rho .         quad (9)
$
Indeed consider a disk of radius $rho/4$
about the common parameter. When both
assignments are regular, the difference
estimates at $R_3$ in the smaller disk
apply to both charts, which are neighbors.
By (8) at the common point they give a bound
$2R_3$ on the difference in $y$ throughout
the small disk. If either is terminal the
regular branch, if used, moves by at most
$e^(-90b)$ on the small disk by page seven.
Thus the difference bound still holds.
Both lift on common retained sheets, so
Cauchy proves (9).

On assignments (6) at $Z'_D$ is continuous
subharmonic in the surface coordinate, and
differs from the value at any witness by at
most $e^(-3 kappa b)$. Use (8), the estimate
on page six from an actual center within
$4 e^(-V)$ of the witness and $log J=o(b)$.
This evaluation only requires the field on
an open neighborhood of the assigned points.

#pagebreak()
= Costs on the surface

On the interior of $K_0$ apply the smooth
averaging of pages twenty-four through
twenty-six of the #am to $Z'_D$. We spell
out the inputs for its two different costs.
Use bumps in $(t,Z'_D)$ supported on $2D/3$
within $4sigma$ of the chart center and one
on $D/3$ within $2sigma$. Use also enlarged
bumps $xi_D$ supported over $D$ within
$7sigma$, one over $(5/6)D$ within $5sigma$.
Here distances to the center use only $Z'_D$.
These extend by zero, using the assignment
range $10sigma$ and (8) with compact witnesses
in the definition of $K_0$. At least one
original bump is one by the net and the
cover by thirds. At most $J$ contribute.

Write $p_D$ for the original bumps normalized
to sum to one. Use
$
 Z'_* =sum_D p_D Z'_D, quad
       Z_*=sum_D p_D Z_D, quad cal(R)=sum_D xi_D/r_D^2 .
$
On $O$, for the positive Green function $g_q$
at any $q in O$, one has
$
 norm(partial_(overline(t)) Z'_*)^2+norm(Delta Z'_*)
                               <=e^(-b/2) cal(R), \
                   norm(grad Z'_*)^2<=J cal(R), \
        integral_O cal(R)<=exp(C X), quad
                         integral_O g_q cal(R)<=J .          quad (10)
$
Indeed the derivative estimates are (21)
there by (8), (9) here, subtracting one
representative in derivatives of the weights.
Use $J R_3<=e^(-b/2)$. The area estimate uses
the fiber and disk counts as in (22) there.

#pagebreak()
= Occupation and boundary values

For the last estimate of (10), use their (23).
Stop flat Brownian motion in $t$ upon each
$sigma$ displacement of $Z'_*$, or on exit.
The contributing disks in one interval belong
to a fixed list of at most $J$ determined
at its start. Indeed (8) and the supports
keep the relevant net points within $10sigma$
of the initial $Z'_*$. Each disk costs at
most a polynomial in expected occupation
divided by radius squared, by the logarithmic
potential there and $r_D>=e^(-2V)$. The
squared displacement estimate of page
twenty-six there gives for total expected
occupation $M$ of $cal(R)$
$
                       M<=J(1+e^(-b/2) M) .
$
Absorb the second term as $log J=o(b)$.

Use $U_*=sum_D p_D h(Z'_D)$, bounded by
$1.5$ on $overline(O)$ by pages six and
twelve. Take continuous boundary data
$0<=B<=1$, equal to one at $U_*>=1-3gamma$,
zero at $U_*<=1-5gamma$. At any launch
class $q$,
$
                        integral B dif omega_q>=gamma         quad (11)
$
in harmonic measure on the surface. In fact
page twenty-seven there applies. At a bump
equal to one keep its subharmonic evaluation
until displacement $r_D/2$ in $t$ or exit.
The representative stays in range with
$xi_D=1$ by page twelve, using compact
witnesses at a possible first loss. The
expected number of switches is at most $J$
by (10). The total comparison loss is at
most $2J e^(-3 kappa b)=o(1)$. The initial
value bound $U_*(q)>=1-0.53gamma$ therefore
gives (11).

#pagebreak()
= Sign selection on the surface

Use $hat(G)_i=G_i (Z_*)$ for *all* labels.
They are polynomially bounded. They agree
to within $J R_4$ with their values at
any witness and to within $2J R_4$ with the
values at an actual center supplying that
witness. Thus at most three are below
$delta$ in modulus. Their simultaneous
sectors cost a polynomial by the fixed
degree sign conditions on the six real
coordinates of $Z_*$.

By pages twenty-eight through thirty-one
of the #am, (10) and (11) give a continuous
function $0<=U'<=1$ on all square root
choices above $overline(O)$, bounded above
by $B$ on the boundary. It is invariant under
sign changes at $abs(hat(G)_i)<=delta/4$
and subharmonic in local evaluations on $O$.
At launch classes with input angles within
$pi/4$ wherever $abs(hat(G)_i)>delta$ it is
at least $e^(-E)$. Its positive set takes
at most $e^E$ lists of directions at tolerance
$pi/8$ where $abs(hat(G)_i)>delta$.

For the error estimates of that construction
use (10) as their (21) through (23). The
Laplacian of each $hat(G)_i$ and the squared
norm of its antiholomorphic derivative are
bounded by $e^(-b/5) cal(R)$ as in their
(25), by polynomial derivative bounds and
$log J=o(b)$. Thus the majorant for the
Laplacians of squared changes in cutoff
directions has area integral at most
$exp(C X)$ and Green integral at most
$C n ell^2$ by their (26), (27). This step
only uses the squares above $delta/5$ and
allows them to vanish elsewhere.

#pagebreak()
= Attaching actual points

For clarity the upper Green level needed on
page thirty of the #am is available at every
launch class. The comparison
$
                 g_q<=log frac(n^C,abs(t-t(q)))
$
holds by the maximum principle, allowing
extra poles on the right. Thus a regular
upper level between $2V$ and $2V+1$ lies in
the section of page nine with fixed $y$,
by connectedness and local uniqueness. The
squares vary by less than $delta/100$ there
by (8). Their use of the #gl employs
$O(l X)$ levels and $O(1+n ell^2/l)$ penalty
with $l=ceil(ell sqrt(n/X))$, giving (1)
after the logarithmic recording costs.

Attach an actual point to a class in
$overline(O)$ if over the same $t$ it has
retained determinations matching a witness
and
$
                         norm(Delta y)<=R_2 .
$
By (7) the relation has strict slack with
every equivalent witness, also using twice
the attachment tolerance. It is unique by
the definition of the quotient. It is closed
by compactness of the witnesses giving
$K_0$ and the slack. Interior attachments
persist locally by taking a section with
fixed witness $y$, and are holomorphic on
test disks there since $t$ is the coordinate.

Throughout an attachment the score (6) at
the actual point is within $o(1)$ of $U_*$
by (7), (8) and the estimate on page six.
It is at least $1-13gamma$, using the original
center of the witness as well. At a boundary
attachment $B=0$. Otherwise $U_*>1-5gamma$
and the actual point itself is a center,
whose class belongs to $K_1 subset O$.

#pagebreak()
= Returning to all signs

At an attachment each actual square is within
$delta/1000$ of $hat(G)_i$ by (7), (8). Use
the root of $hat(G)_i$ closest in angle to
$v_i$ wherever $abs(hat(G)_i)>=delta/5$.
The angle error is below $1/100$ and the
choice is continuous there. At squared
modulus below $delta/4$ the choices no
longer affect $U'$.

Use $U'$ with these signs on interior
attachments and zero elsewhere. Exactly
as on page thirty-three of the #am, this
gives a continuous function by compactness,
closedness of attachment and $B=0$ on
attached boundary points. Subharmonicity
holds on test disks by local evaluation
where attached to the interior and by
nonnegativity at zero. The input and output
angular bounds of page fifteen give the
required bounds for actual windows, adding
polynomially many choices of exceptional
labels and their directions. The lower
bound at launches holds since they give
their own attachments.

On the positive set the lower bound for
(6) at attachments gives $S_u> -20gamma Lambda$,
since the contribution of $log W-C_1 X$ is
nonpositive. Take the maximum over the
polynomially many phase and normal choices,
absorbing their count in (1). This proves
Theorem 1.

The three comparisons were used throughout
the actual region. In particular a point
newly attached in a different chart has
its own inner bound in (2). This is the
only comparison needed *at that point* to
obtain the strict slack in (7).

#pagebreak()
= On the polar curve

Here is a consequence with no restriction
on the strengths of the individual charges.
Use real sites $p_i$ in the real unit ball of
dimension three, with four-column margin at
least $(n+2)^(-A)$ for fixed $A>=1$ as on
page two of the #ee, including infinity. Use
nonzero charges $abs(q_i)<=abs(q_1)=1$.
Write
$
 z in CC^3, quad b_i=p_i-p_1, quad
                 G_i=1-2b_i dot z+norm(b_i)^2 z dot z , \
 v_i^2=G_i!=0, quad v_1=1, quad
                 C_i=(z-(z dot z)b_i,z times b_i), \
                 cal(H)=sum_i q_i C_i/v_i^3 .
$
Use bilinear products in these formulas.

Take the normalized curve cut by the two
polar rows on $cal(H)$ of the #pa and
$Omega={norm(cal(H))<r}$ at regular $1<r<2$.
Use $g$ equal to the sum of its positive
Green functions in $Omega$ with unit poles
at the physical marks. We take one such
mark for each off-site real equilibrium $x$
with $v_i>0$ and
$
                      z=frac(x-p_1,norm(x-p_1)^2).
$
As in the #ee, we may also use nonzero
complex charges in this setup, counting
real equilibrium positions.

For any chosen retained list $I$ use
$Z=z$ and the actual roots on a closed
component on the next page. Require
$abs(G_i)>=e^(-K)$ on $I$. The rest of page
two holds by the polynomial bounds and
finite contacts of the #pa, and the order
on page five of the #ct.

#pagebreak()
= Green exclusion

Use a lower regular level $a>=0$, taking
$V=Omega$ at zero, $V={g>a}$ otherwise.
Let $D$ be any component of $V$. Use any
data as on page three satisfying (2) on
$overline(D)$, with $I$ as on page eighteen.
Fix $m>=1$ and take $a'>a$ with
$
               frac(a'-a,1+a)>=exp(10 E) .                  quad (12)
$
As always take $n$ sufficiently large for
the fixed bounds, now including $m$.

*Theorem 2.* For every connected set
$T subset D$ with
$
            g>=a' quad "on" T, quad diam z(T)>=e^(-n^m),
$
we have
$
                 S< -gamma Lambda/3 quad "on" T .             quad (13)
$
In particular if the chosen field has real
trace free Taylor tensors at any point of
$T$, then $M_b<e^(-H)$ there.

Indeed by Theorem 1 at any point of $D$
with $S>=-gamma Lambda/2$, some packet of
open half-planes has exit probability at
least $e^(-2E)$ from that point in $V$.
Take its own input window and embed each
output window in a packet. By (3) and (5)
of the #ee, those of these points with
$g>=a'$ project into balls with sum of
radii at most
$
                            exp(-exp(6 E)) .
$
Here the polynomial factor in (3) there
and $2^n$ in (5) there are absorbed using
(12) and $E>=n^(2/3)$.

#pagebreak()
= Moving the launch

Suppose (13) fails at a point $Q$. Choose
the corresponding normal $u$. Take $C$ larger than $m$ and the fixed
polynomial bounds of the test. Then
$overline(T)$ is a compact connected subset
of $D$ since $a'>a$ and the upper level
is compact inside $V$. The inequalities
and field charts apply there. Take the
component of $Q$ in its intersection with
the *closed* spatial ball of radius
$e^(-n^C)$. This component meets the sphere.
Otherwise compactness and the description
of components by clopen neighborhoods in
a compact space supply a relatively clopen
set containing it and missing the sphere.
This set is also clopen in $overline(T)$,
a contradiction to connectedness and the
diameter bound. This argument works even
with repeated spatial coordinates.

All retained roots on this connected
piece agree with the local chart at $Q$.
Indeed none can change determination in
such a ball by the root lower bounds.
By (14) of the #bj the whole piece
satisfies $S>=-gamma Lambda/2$.
Since $g>=a'$ throughout, the distances to
$z(Q)$ on this piece cover a full interval of length
$e^(-n^C)$. This exceeds twice the sum
of radii on that page, proving (13).

#pagebreak()
= Growth away from real marks

For real charges we may in particular take
the partial field
$
                     F=sum_(i in I) q_i C_i/v_i^3
$
with any list satisfying the retained depth
bound on $overline(D)$. Its local charts
and log upper bound follow by the polynomial
formulas, and at a physical mark it is real
harmonic componentwise as in the #bj.
These assertions also hold with *different*
real coefficients of modulus at most one
supported on $I$. The polar curve and marks
continue to use the original charges.

Put $a'=a+(1+a) exp(10 E)$. Apart from at
most
$
                        (1+a) exp(12 E)                      quad (14)
$
marks we have the following implication,
simultaneously for these fields and all
parameters within the fixed bounds. Use
the lower component $D$ of the mark $P$.
If $M_b (P)>0$ has $abs(log M_b (P))<=n^C$,
then for some $Q in overline(D)$ and some
$x in {0.99,1,1.01}$,
$
      log M_(x b)(Q)>log M_b (P)
                          -Lambda log x+epsilon Lambda .       quad (15)
$
Here the parameters $K$ and hence $E$ in
the exceptional count are fixed, with the
constant in $E$ chosen uniformly for all
the data bounds. For example with
$K=O(n^(2/3)ell)$ the cost $E$ is at most
$C n^(5/6) ell^(5/2)$. If $a=0$ then only
lists with the required clearance on the
whole original component are allowed.

#pagebreak()
= The exceptional count

Take a regular level between $a'$ and $2a'$.
Use $m=1$ in Theorem 2 on each component
above this level of diameter at least $e^(-n)$.
If (15) fails at a mark there, take
$H=-log M_b (P)$. We have exactly (2) on
the whole lower component, and (4) at that
mark. This is impossible by Theorem 2.
Using different data at different marks
does not enlarge the exception.

On a smaller component with a mark, all
but at most one of the $G_i$ there stay
near a positive real value in relative
terms. At the mark this follows from
inverse polynomial separation of the
inverted sites $b_i/norm(b_i)^2$ for
$i!=1$, as on page three of the #am.
The bound elsewhere follows by the
diameter and the polynomial derivative
bounds on the squares. Thus those roots
remain in right half-planes by continuation.
Over all such components the exit positions
are covered by $O(n)$ packets, allowing
four half-planes for the exceptional root.
The sum of exit measures from the marks
on each packet is at most $(1+2a')n^C$
by (1) of the #ee or (5) of the #gc at
the regular level. This proves (14).

Inequality (15) only asserts growth in the
supremum on some complex ball, with its
radius allowed to change. It does not force
growth of the field at the center of that
ball. Nor does the real test imply that a
complex maximizer has a large quadratic
contraction. These distinctions leave the
unrestricted count open.
