#set document(title: "Shearing a transverse harmonic test")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let tw = link("maxwell-transverse-width.typ")[transverse width theorem]
#let tt = link("maxwell-tilted-tubes.typ")[tilted tests]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let deg = math.op("deg")
#let card = math.op("card")
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= Shearing the test at axial contact

Consider at most $n$ real positions $a_i$
of norm at most one in three dimensions.
Use positive weights $w_i$ of sum one.
Write
$
    M_j=sup_(z dot z=0,norm(z)=1)
                  abs(sum_i w_i (z dot a_i)^j)
$
with complex bilinear product and
Hermitian norm. The goal is to find
integers
$
             1<=j=o(n), quad M_j>=exp(-o(n log n)).         quad (1)
$

The #tw treats shrinking tubes using
a count condition with a logarithm
sensitive to very small distances.
Here, at widths bounded by a fixed power
below $1/sqrt(n)$, we use *only weak
limits* for a sufficient count condition.
In particular, it suffices that over
almost every point of the axis the
limiting transverse count has no atoms
after rescaling to the tube width.
There is no rate condition.

We also give a necessary geometric
condition for failure. At a set of axial
contacts of positive length, a certain
transverse set must have a polygonal
convex hull, possibly a segment or a
point. Each vertex carries an atom of
the limiting count at the active weight
level. This is a paper proof.

#pagebreak()
= Lists and limiting counts

Fix $C,C'>=1$, $c,gamma>0$ and
$0<epsilon<1/2$. In orthonormal coordinates
allowed to move with $n$ use a tube list
$
 a_i=(t_i,h Y_i), quad norm(Y_i)<=C, quad
             1/n<=h=h_n<=n^(-1/2-epsilon).                  quad (2)
$
For each remaining label allow either
$w_i<=exp(-gamma n log n)$ or distance
at most $n^(-gamma)$ to one of a fixed
finite number of moving centers
$(c_l,0)$, $c_l in [-1,1]$, including zero.
Assume that somewhere in either list
$
                  abs(t_i)>=c, quad w_i>=exp(-C' n)         quad (3)
$
at each large $n$, using axial coordinate
$t_i$ throughout.

Put $s_i=w_i^(1/n)$. For each subsequential
weak limit
$
          Xi=lim frac(1,n) sum_("tube" i) delta_((t_i,Y_i,s_i))  quad (4)
$
write $xi$ for its axial marginal. At
Lebesgue almost every $b$, use the finite
measure $mu_b$ defined by
$
   frac(1,r) integral phi(frac(t-b,r),Y,s) dif Xi
        -> integral phi(u,Y,s) dif u dif mu_(b)(Y,s)            quad (5)
$
as $r arrow.b 0$, on continuous compactly
supported tests. It includes the density
of the axial count. Indeed take the
Lebesgue derivatives of the axial measures
obtained with a countable dense family of
continuous tests on the compact mark space,
including one. The derivative for one
bounds the resulting positive functional.
Representation by a measure and interval
approximation in $u$ give (5).

#pagebreak()
= A sufficient condition

*Theorem.* Under (2) and (3) with the
allowed extra list, conclusion (1)
holds if for every limit (4) the measure
$mu_b$ has no point mass with $s>0$
for Lebesgue almost every $b$.

Thus a nonatomic transverse marginal
suffices. So does a singular axial count,
which has $mu_b=0$ almost everywhere.
The exceptional null set may depend on
the limit. No separation or individual
lower weight bound is required beyond
(3). Both $Y$ and the weight root $s$
matter in the joint version.

For example take $h=n^(-2/3)$,
$m=ceil(log log(n+10))$, $J=floor(n/(2m))$,
and
$
 t_j=frac(j,2J), quad Y_l=(cos frac(2 pi l,m),sin frac(2 pi l,m))
$
on the full $J$ by $m$ grid, $1<=j<=J$,
$1<=l<=m$. The count limit in $t,Y$
is the product of length on $[0,1/2]$
and uniform probability on the circle.
All weight choices subject to (3) and
the normalization are allowed, as are
the indicated extra labels.

The grid converges very slowly to this
transverse distribution. The theorem
still applies if its coordinates in
$t,Y$ are changed by any uniform $o(1)$
preserving the bounds in (2) for some
fixed $C$, the unit ball and (3).

#pagebreak()
= Why the slow grid matters

For a particular choice use on the grid
$
                    w_(j,l)=exp(-n(1+t_j))
$
and put the remaining mass near zero as
allowed. These data give (3). The example
can have exact cancellation of all the
positive harmonic moments through degree
$floor(sqrt(n)/3)$ by the sphere construction
on page five of the #tw.

In the displayed coordinates the test
(6) there fails. In any fixed sufficiently
short axial window of radius $u$ in the
interior, restrict to one $l$. A weight
root interval of radius $u$ can include
this whole row segment since $exp(-1-t)$
is Lipschitz with constant one. Its
contribution to the logarithmic test
with fixed small radius $r$ and center
$Y_l$ is at least
$
                    frac(c_0,m) log(r n h)
$
for a fixed $c_0>0$ at large $n$. This
tends to infinity.

The count in the #tt also need not hold.
For these weights the first restriction
in (6) there can be met on the whole
grid by one affine function. On one row
the axial spacing is comparable to $m/n$,
so groups of diameter $o(1/n)$ cannot merge
neighbors. A ball of radius $sqrt(h/n)$
on that row can contain order
$sqrt(n h)/m$ labels. A cylinder parallel
to the axis can count them all at every
positive radius. This contradicts the
uniform bound in (7) there as its relative
radius goes to zero. Distinct transverse
locations at the same axial position
also preclude the graph test there.

#pagebreak()
= The obstruction under failure

Assume failure of (1) and take a
subsequence with
$
          M_j<=exp(-eta n log n) quad (1<=j<=eta n)         quad (6)
$
for some $0<eta<=1$. Otherwise taking
$eta$ down to zero slowly proves (1).
Also take limits of the centers and (4).
Fix $0<kappa<epsilon/4$, put
$d_n=n^(-kappa)$ and take a Hausdorff
limit $K$ of the compact lists of marks
$
 (t_i,Y_i,s_i,exp(P_i)), quad
 P_i=frac(1,n) sum_("tube" j)
                   log sqrt((t_i-t_j)^2+d_n^2)             quad (7)
$
over tube labels. Write
$
 H(t)=max {log s:(t,Y,s,w) in K}, quad
          P(t)=integral log abs(t-x) dif xi(x)
$
with $log 0=-infinity$ and empty maximum
$-infinity$. The last coordinate in (7)
is bounded and its limiting values at $t$
are at most $exp(P(t))$, by truncating
the log from below before passing to
the limit.

*Necessary condition.* There is a set of
$b$ of positive length with $H(b),P(b)$
finite such that
$
 cal(K)_b={Y:(b,Y,exp(H(b)),exp(P(b))) in K}                  quad (8)
$
is nonempty and has convex hull a
polygon, allowing a single point or a
segment. Each vertex $Z$ satisfies
$
                      mu_(b)({(Z,exp(H(b)))})>=c_b>0,         quad (9)
$
with the same lower bound at that $b$.
In particular the sufficient condition
on page three gives a contradiction.
We now prove this stronger obstruction.

#pagebreak()
= Ingredients from the axial argument

We record the inputs to be used from
the #ac, citing pages there. They use
only the unmarked projection of $K$
onto its first three coordinates.
The scalar part through page twenty-four
still works under (2). Indeed the
projection $t_i+ii h (Y_i)_1$ tends
uniformly to the real axis on the tube,
has vanishing moment bounds from (6)
after the fixed norm cost and works in
the same rectangles as on pages six
and seven there. If no finite $H$ occurs
away from the limiting centers, the
finite support argument on page four
there already contradicts (6). We can
therefore use the nonempty tube lists
and the limit above.

As on pages four through seventeen there,
take small positive fixed masses at the
centers and in the energy problem, of
sum less than $eta/16$. There is a log
potential $v$ and a constant $A$ with
$
       H+v<=A, quad H(b)+v(b)=A                             quad (10)
$
on a contact set of positive length,
the inequality holding everywhere.
At almost every point of this set in a
suitable smaller interval, $H(b),v(b)$
are finite, $v$ is differentiable and
the estimates (18), (19) there hold at
each fixed dyadic $M>=4$ with finite
density $rho$. Work away from all the
limiting centers. In particular $b!=0$.

Use only such $b$ where (5) also holds,
and where $xi$ has finite upper linear
density. This gives $P(b)>-infinity$
by log integrability at $b$. Write
$p=mu_(b)(1)$ for the total mass on the
mark space.

#pagebreak()
= Scales at a fixed contact

We may take, for each $b$ after excluding
another null set, the stages of (20) on
page seventeen of the #ac. Thus dyadic
$M->infinity$ and $D->0$ satisfy
$
 M D->0, quad delta=D/M, quad R=n delta,
$
with the shell sum $B_(M,D)(b)$ there
tending to zero and the error in (18)
there $o(delta)$ on $abs(x-b)<=M D$.
Indeed (14) there and Fatou give
$
 liminf_(M->infinity) liminf_(D arrow.b 0) B_(M,D)(b)=0
$
almost everywhere on the chosen interval.
For each such $M$ in a subsequence one
may still choose $D$ arbitrarily small.
We also avoid $b$ for which $b±W delta$
is an atom of $xi$ for any positive
integer $W$ and dyadic $delta$.

At each stage we choose $n$ sufficiently
large along the subsequence, after $M,D$.
In particular every fixed negative power
of $n$ can be made smaller than any fixed
positive power of $delta$, and we require
$D log n->infinity$. We require Hausdorff
errors in (7) to be $o(delta^2)$. For
$u_i=(t_i-b)/delta$ we also require
$
      frac(1,R) sum_("tube" i) delta_((u_i,Y_i,s_i))
                 -> dif u times mu_b                        quad (11)
$
against continuous compactly supported
tests, by (4) and (5). This can be imposed
by diagonal selection on a countable
dense family including local cutoffs.
Further weak convergence estimates at
fixed stages are specified below. No
selection has to be uniform in $b$.

#pagebreak()
= The starting polynomial

Use the polynomial $g_0=p_n P_"app"$
of pages eighteen through twenty-three
of the #ac. Here $P_"app"$ denotes the
polynomial called $P$ there. Write
$
      W_0=exp(n(A+pi rho D)), quad
                  u=frac(t-b,delta).
$
We record slightly more of the decay
provided by that construction. Call a
tube label near for $abs(t_i-b)<=M D$.
There is a fixed $a>0$ such that
$
 frac(w_i g_(0)(t_i),W_0)
   <=exp(o(R)-2a R log(1+u_i^2))                            quad (12)
$
on near labels. On other tube labels,
uniformly for $abs(z-t_i)<=D/4$,
$
 frac(w_i abs(g_(0)(z)),W_0)
       <=exp(-n D-2a R log(1+u_i^2)).                       quad (13)
$
On near labels $g_(0)(t_i)>0$ and
$
 abs(g_(0)(t_i+z))<=2 g_(0)(t_i) exp(C_1 n abs(z))
                         quad (abs(z)<=D/4).                quad (14)
$
Also the ratio in (12) is $exp(o(R))$
whenever $abs(t_i-b)=o(delta)$ and
$log s_i=H(b)+o(delta)$, by (31) there.

The degree of $g_0$ is at most $eta n/3$,
its coefficient sum at most $exp(O(n))$.
At each center $c_l$ it has a factor
$(t-c_l)^(k_l)$ with $k_l$ even and at
least $a' n$ for a fixed $a'>0$.

#pagebreak()
= Checking the extra decay

In the notation of the #ac the last
entire factor on page twenty-one there
is
$
  cal(D)(u)^q, quad q=floor(a_0 R), quad
  cal(D)(u)=frac(sin(u+ii) sin(u-ii),(1+u^2) sinh(1)^2)
$
with removable singularities and fixed
$a_0>0$. For real $u$ we have
$
           cal(D)(u)<=(1+u^2)^(-c_0)
$
with $c_0>0$. Indeed its numerator equals
$sin^2 u+sinh(1)^2$, giving strict
inequality below one away from zero, a
strict quadratic drop at zero and the
bound $O(1/u^2)$ at infinity. This gives
(12) by pages nineteen and twenty-one
there with $a$ sufficiently small.

For (13) use the proof of (28) on page
twenty-two there. The real decay on
remote shells already comes from the
other factors $f_0$, and near a center
from the fixed roots. Keep the displayed
extra real decay from $cal(D)^q$. The
growth cost at complex displacements is
as in (27) there. In using the Taylor
approximation, the discarded error
$exp(-c' n)$ is negligible compared with
the real product $f(t_i)>=exp(-o(n))$,
including the extra decay. This gives
(13) with room to spare. Estimate (14)
is exactly (29) there.

Finally on $abs(z-b)<=3 r delta$ with
small fixed $r>0$,
$
 frac(log abs(g_(0)(z)),n)>=v(b)+pi rho D-O(r delta)-o(delta).
                                                               quad (15)
$
For $p_n$ use (21), (22) there and the
gradient bound on page eighteen. For
the entire product take the analytic log
near zero of each $cal(D)$ factor. The
sum of the exponents divided by the
corresponding radii is $O(n)$, and the
Taylor error is negligible here too.

#pagebreak()
= An additional set of polynomial roots

Choose a large fixed integer $W$ with
$a log(1+(W/2)^2)>4$. Let $I$ consist of
the tube labels with $abs(u_i)<=W$.
By (11) its size is $O(R)$. For small
fixed $lambda>0$ put
$
  J(u)=integral_(-W)^W log abs(u-v) dif v.
$
The polynomial $Q$ will realize on the
real interval $[-2,2]$ the log weight
$
 frac(log Q(t),R)=-lambda p J(0)
 + frac(lambda,R) sum_(i in I) log frac(
              sqrt((t-t_i)^2+d_n^2),delta)+o(1).           quad (16)
$
Use the positive scalar factor
$exp(-lambda p R J(0))$. Sort the positions
in $I$ and take a pair of roots at
$t_i±ii d_n$ each time $floor(lambda j/2)$
increases, where $j$ is the index in the
sorted list starting at one. Normalize
each quadratic factor by $delta^2$ in
the denominator. The discrepancy of
counts of roots on any initial segment
from $lambda$ times the size is bounded
by two. Summation by parts gives (16)
uniformly since the logarithm has supremum
in modulus and total variation $O(log n)$
and $log n=o(R)$.

The real polynomial $Q$ is positive on
the real axis. Its degree is $O(R)$ and
its coefficient sum at most
$exp(O(R(1+log(1/delta))))=exp(o(n))$.
For real $t$ and any complex $z$ we have
$
        abs(Q(t+z))<=Q(t) exp(C_2 n^(1+kappa) abs(z))         quad (17)
$
by comparison of distances to the roots.

#pagebreak()
= The new upper bound

On bounded $u$ intervals (16) gives
uniformly
$
 frac(log Q(t),R)<=lambda p (J(u)-J(0))+o(1).
$
Indeed the rescaled counts in $I$ tend
to $p dif u$ on $[-W,W]$. Along any
converging sequence of arguments,
truncate the log kernel from below,
use $d_n/delta->0$ and then let the
truncation decrease. The function $J$
is continuous. It is minimal at zero
since its derivative off $±W$ is
$log abs((u+W)/(u-W))$. Near zero its
increment is $O(u^2)$. For $abs(u)>=2W$
the direct upper bound from (16) is
$O(lambda (1+log abs(u)))+o(1)$.

We may therefore take a fixed $lambda>0$
so small that
$
       log Q(t)<=a R log(1+u^2)+o(R)
$
uniformly on $[-2,2]$. Put $g=g_0 Q$.
On the near labels we get
$
   frac(w_i g(t_i),W_0)<=
             exp(o(R)-a R log(1+u_i^2)).                    quad (18)
$
On all other tube labels, for
$abs(z-t_i)<=D n^(-2kappa)$ we have
$
 frac(w_i abs(g(z)),W_0)
       <=exp(-n D/2-a R log(1+u_i^2))                       quad (19)
$
by (13) and (17), since the additional
growth costs $o(n D)$ in the log.
The coefficient bound for $g$ is still
$exp(O(n))$, and its degree is at most
$eta n/2$ eventually.

#pagebreak()
= The new maximum is attained in scale

We claim
$
               W_1=max_("tube" i) w_i g(t_i)=W_0 exp(o(R)).
                                                               quad (20)
$
Suppose instead on a subsequence the
maximum were at most $W_0 exp(-a_1 R)$
for fixed $a_1>0$. Use the projection
$z_i=t_i+ii (X_i)_1$ where $X_i=h Y_i$
on the tube, and define
$
        F(z)=sum_i frac(w_i,z-z_i)-frac(1,z).
$
For $abs(z)<=3$ at distance at least
$n^(-3)$ from all positions of poles,
including zero, we have
$
                   abs(g(z) F(z))<=W_0 exp(-a_1 R+o(R)).
                                                               quad (21)
$
Indeed the divided difference argument
of page six of the #ac bounds the error
in replacing $g(z)$ by $g(z_i)$ in the
sum and $g(0)=0$ at zero by
$exp(-eta n log n+O(n))$, by (6). The
extras contribute at most $exp(-c' n log n)$
for some $c'>0$ by their weights or the
fixed center factors, with bounded
translations costing $exp(O(n))$.

On near labels (14), (17) and the
assumed bound for $w_i g(t_i)$ give
(21) since $n^(1+kappa) h=o(R)$. On
other tube labels use (19), as
$h=o(D n^(-2kappa))$ and $n D/R=M->infinity$.
The powers of $n$ from the distances and
number of terms cost $exp(o(R))$.

We will enclose a tube label of weight
$exp(n H(b)+o(R))$ approaching $b$ within
$o(delta)$ axially. Such a label exists
by the Hausdorff approximation in (7).

#pagebreak()
= A small rectangle

Take fixed small $r>0$. In coordinates
$z=b+delta (u+ii v)$ take horizontal sides
at $v=±r$ and vertical sides at some
$u_- in [-2r,-r]$, $u_+ in [r,2r]$.
These can be chosen so that the pole
distances for (21) hold and
$
                    log abs(Q(z))>=-o(R)
$
on the boundary.

In fact on horizontal sides the log
divided by $R$ tends uniformly to
$
 lambda p ( integral_(-W)^W log abs(u+ii v-x) dif x-J(0))>=0
$
by the root selection, $d_n/delta->0$
and $J(u)>=J(0)$. The same proof uses
the real parts of the roots on the
vertical sides for a lower bound, replacing
each distance by the horizontal distance
alone. This lower bound for the normalized
log converges in $L^1$ in $u$ on the two
side intervals to $lambda p (J(u)-J(0))$.
Indeed the rescaled root counts divided
by $R$ converge there as measures on
$[-W,W]$ to $lambda p dif x$, by discrepancy
and (11), and truncation of the log below
$log s$ costs $O(s)$ in $L^1$. This allows
the stated choices. Horizontal sides
are clear of all poles from the tube
and from the shrinking center balls for
large $n$. To handle arbitrary tiny-weight
extras we can move the heights by $o(1)$
in these scaled coordinates. Excluded
lengths on each choice interval are
$O(n^(-2)/delta)=o(1)$.

Now (15), (21) and (10) bound the contour
integral of $F$ in modulus by
$
       exp(n H(b)-a_1 R+O(r R)+o(R)).
$
For small $r$ this contradicts positivity
of residues inside and the enclosed
label of page twelve. This proves (20).

#pagebreak()
= Which limits survive

Retain the near labels with
$
                         w_i g(t_i)>=W_1 exp(-R).           quad (22)
$
By (18) and the choice of $W$,
$abs(u_i)<=W/2$ there. Any limiting marks
of retained labels have $t=b$ and
$log s=H(b)$. For the latter, the
normalized log of $g_(0)(t_i)$ tends to
$v(b)$ uniformly on this window by the
construction on pages eight and nine.
On retained labels $log Q(t_i)=O(R)$
by (12), (18), (20), (22) and the upper
bound for $Q$. Therefore (10) gives
the assertion.

In fact the retained labels also have
$
                          P_i -> P(b).                       quad (23)
$
The contribution in (7) from $I$ is
$O(delta (1+abs(log delta)))$ by (16)
and $log Q(t_i)=O(R)$. At each fixed stage
we require the contribution from outside
$I$ to differ by $o(delta)$ from
$
    integral_(abs(x-b)>W delta) log abs(t_i-x) dif xi(x).
$
This can be done uniformly for
$abs(t_i-b)<=W delta/2$ by weak convergence,
the absence of boundary atoms and the
fixed positive gap at that stage. The
integral tends uniformly to $P(b)$, since
the difference of log kernels is
$O(delta/abs(x-b))$ there and
$xi([b-s,b+s])=O(s)$. Integrate on dyadic
shells and use the same density bound
for the omitted integral at $b$.

It follows that (8) is nonempty by the
maximizer in (20), which is near by (19).
All retained transverse positions approach
this compact set in distance.

#pagebreak()
= Every active point can be used

For any $Z in cal(K)_b$ take matching
labels $i_*$ by the Hausdorff selection.
At these labels
$
 abs(t_*-b)=o(delta^2), quad
 log s_*=H(b)+o(delta^2), quad P_*=P(b)+o(delta^2),
$
using stars for their data. In the
outside integral of page fourteen we
can now replace $t_*$ by $b$ at cost
$o(delta)$ by the same shell bound.
In subtracting it from (7) also require
$
  (card I)/n=xi([b-W delta,b+W delta])+o(delta^2)
$
by weak convergence at fixed stages.
We obtain
$
 frac(1,R) sum_(i in I)
    log frac(sqrt((t_i-t_*)^2+d_n^2),delta) ->p J(0).        quad (24)
$
Indeed the corresponding integral
$
 frac(1,delta) integral_(abs(x-b)<=W delta)
                   log frac(abs(x-b),delta) dif xi(x)
$
has that limit by (5), using the upper
linear density at $b$ to control the
integrable log tail uniformly by
truncation. Thus (16) and page eight give
$
                 frac(w_* g(t_*),W_1)=exp(-o(R)).           quad (25)
$
In particular the matching label is
retained.

A further consequence of (24) is uniform
integrability of the negative log there.
The truncated sums converge by (11) and
$u_*->0$. The difference of the truncated
and untruncated limits tends to zero
as the truncation goes down. This is
the reason for using the last mark in
(7), even though it is absent in the
sufficient condition.

#pagebreak()
= A rotation on the scale of contact

Fix transverse orthonormal directions
and a point $Z$ of (8) maximizing the
first coordinate. Use the matching label
of page fifteen. For $1<=tau<=2$ rotate
about the axial point $b$ in the plane
of $t$ and the second transverse direction.
With $sin phi=tau h/delta$ and $cos phi>0$
the new coordinates on tube labels are
$
 t'_i &=b+cos phi (t_i-b)+sin phi h (Y_i)_2, \
 Y'_i &=((Y_i)_1, cos phi (Y_i)_2-tau u_i).
$
Thus the physical transverse coordinate
is $X'_i=h Y'_i$. Throughout the tube
$
 abs(t'_i-t_i)<=C_3 h^2/delta^2, quad
                     norm(Y'_i)<=C_3 (1+abs(u_i)).           quad (26)
$
For retained labels $Y'_i$ stay bounded,
their first coordinates are at most
$Re Z+o(1)$ and $Y'_*->Z$, using complex
notation for the transverse plane. All
these facts hold uniformly in $tau$.

The displacement on the axis is so
small that on all near labels
$
                       g(t'_i)=(1+o(1)) g(t_i).
$
Indeed $n^(1+kappa) h^2/delta^2=o(1)$
by (2). The assertion follows by Cauchy's
estimate on disks of radius $n^(-1-kappa)$
about $t_i$ using (14), (17). It is
important that this rotation acts on the
harmonic test itself. In the selection
(22) we do not change any label or any
weight as $tau$ varies.

#pagebreak()
= Derivative vectors

Set
$
 B=n^(2kappa), quad J_1=floor(n D/8), quad L=B n h .
$
Here
$
   L->infinity, quad L^2=o(R), quad L/delta=o(R)
$
by (2) and the choices on page seven.
For tube labels use
$
 v_(i,j)=frac(w_i g^((j))(t'_i),W_1 (B n)^j), quad
                 v_i=(v_(i,j))_(j=0)^(J_1).
$
Use zero beyond the polynomial degree.
For $0<=j<=2 J_1$ we have
$
 abs(v_(i,j))<=
 cases(
   2^(-j) v_(i,0) quad & "near",
   2^(-j) e^(-n D/3) (1+u_i^2)^(-a R) quad & "otherwise".
 )                                                            quad (27)
$
For $j>0$ take Cauchy radius $3j/(B n)$
so with (26) we are inside
the disk of (19) about $t_i$. On the
near list (14) and (17) give a growth
factor at most $2 exp(o(1)+o(j))$ relative
to $g(t_i)$. To obtain the factor $2^(-j)$
also at $j=1$, use the same estimate with
leading constant $1+o(1)$ as justified on
the next page. The factorial and radius
give at most $3^(-j)$ after normalization.
On the other list (19), (20) give room
for (27). The case $j=0$ follows directly
from positivity on the near list and
(19) elsewhere.

#pagebreak()
= Useful margins

For clarity, the factor two in (14) can
be replaced by $1+o(1)$. On the near list
the factors of $p_n$ have bounded
normalized log gradient throughout the
indicated disks by page eighteen of the
#ac. The entire product for the other
factor satisfies (27) there in the
notation of that proof. Replacing it by
its polynomial costs relative error
$o(1)$ in that upper estimate since the
denominator on the real axis is at least
$exp(-o(n))$.

For all derivative indices the crude
bound $abs(v_(i,j))<=exp(O(n))$ holds by
the coefficient estimate on page eleven,
$abs(t'_i)<=2$, (20) and the normalization
of derivatives. The first coordinates
on the near list are positive and bounded,
and $norm(v_i)<=2 v_(i,0)$ by (27).
Off the retained list, for every tube
label we have the joint estimate
$
 norm(v_i)<=exp(-c_4 R)
                        (1+u_i^2)^(-a R/2)                  quad (28)
$
for some fixed $c_4>0$. On the near list
combine (18) and the failure of (22) by
geometric mean, using (20) and page
sixteen. On the other list use (27).

These bounds are uniform in the choice
of the transverse frame and $tau$. Our
large derivative normalization $B$ has
two functions. It permits the small
height of the roots in (16), and it keeps
the cost $L^2$ of the logarithmic estimate
below the available scale $R$. We use
the fixed exponent gap in (2) here.

#pagebreak()
= Harmonic lifting in rotated coordinates

Use the shift $S$ on indices $0,...,J_1$
given by $(S v)_j=v_(j+1)$ with zero at
the end, and put $T=L^2 S^2$. Define
$
 U_l^±(Y)=Y_±^l sum_(k>=0)
   frac(l! (-T/4)^k norm(Y)^(2k),k! (l+k)!), quad Y_±=Y_1±ii Y_2 .
$
For some fixed $a_2,c_5>0$ we claim
$
 norm(sum_("retained" i) U_l^±(Y'_i) v_i)<=exp(-c_5 R)
                               quad (0<=l<=a_2 R).           quad (29)
$
This time the other labels can have
unbounded rescaled positions. We keep
their decay in (28) until they are removed.

For $0<=j<=J_1$ use the harmonic polynomial
in the rotated physical coordinates
$
 H_(j,l)=frac((X'_±/h)^l,(B n)^j)
     sum_(k>=0) frac(l! (-1/4)^k norm(X')^(2k),k! (l+k)!)
                                      g^((j+2k))(t').
$
As on page twenty-six of the #ac the
transverse Laplacian at index $k>=1$
cancels the second axial derivative at
$k-1$. The degree is at most
$deg(g)+l<=eta n$. In coordinates
$(t'-c_r,X')$ at each listed center,
including $c_0=0$, the minimum degree
is at least $k_r-j+l>=a'n/2$.

In all these systems the sum of moduli
of coefficients is at most $n^l exp(O(n))$.
Indeed translations are bounded, each
derivative costs at most $n$ in the
coefficients and the remaining $n^(2k)$
is summed against $O(1)^k/(k!)^2$.
Also $1/h<=n$.

#pagebreak()
= The translation at the origin

The last coefficient estimate still
holds in the original coordinates,
by the bounded affine change. Each
homogeneous component there is harmonic.
By (9) of the #at and (6) the sum with
weights of all positive degree parts
costs at most $exp(-c' n log n)$ with
$c'>0$, using $l=O(R)=o(n)$. Indeed the
additional norm factor in degree $m$ is
at most $(2m+1) 2^(m/2)$.

The original origin in the new physical
coordinates has norm $O(h/delta)$. Thus
the constant term has the same small
bound after changing $c'$, by the minimum
degree on page nineteen. In fact even
all original terms of degrees below
$a'n/4$ have this coefficient bound.
Expanding after the translation uses
at least $a'n/4$ factors of the small
displacement and at most $exp(O(n))$
in additional combinatorial cost.
Here $h/delta<=n^(-1/3)$ eventually.

An extra label near an original center
$(c_r,0)$ is now within
$O(n^(-gamma)+h/delta)$ of that same
numerical center in the new coordinates.
The minimum degree there again suffices.
Extra labels of tiny weight can be
removed by the coefficient sum alone.
Consequently
$
         abs(sum_("tube" i) frac(w_i H_(j,l)(a_i),W_1))
                             <=exp(-c' n log n)             quad (30)
$
for a fixed $c'>0$, since $1/W_1<=exp(O(n))$.

In this argument one must use the
translated polynomials, even though the
physical rotation angle tends to zero.
Evaluating a high degree test only
before that change would not give (30)
at the required precision.

#pagebreak()
= Cutting the series

The contribution of label $i$ inside
(30) is exactly
$
 (Y'_i)_±^l sum_(k>=0)
       frac(l! (-L^2/4)^k norm(Y'_i)^(2k),k! (l+k)!)
                                           v_(i,j+2k).
$
Cut it off at $j+2k<=J_1$. The part
$J_1<j+2k<=2 J_1$ costs at most
$
 C' norm(Y'_i)^l 2^(-J_1)
                         exp(L norm(Y'_i))
$
per label by (27) and the factorials.
In fact this bound improves to
$
 C' norm(Y'_i)^l 2^(-J_1)
                    exp(o(R)) (1+u_i^2)^(-a R)
                   exp(L norm(Y'_i))
$
by (18), (20), (26) and (27). Thus
for sufficiently small fixed $a_2$ the
cost is $exp(-c' n D)$, since
$L norm(Y'_i)=O(L/delta)=o(R)$ and
$R=o(n D)$.

For $j+2k>2 J_1$ we have $k>J_1/2$.
Here
$
 (C'/delta)^l<=exp(o(n)), quad
              frac(J_1 delta,L)>=n^(1/3)
$
eventually. By the crude bound on page
eighteen and $k!>=(k/e)^k$ this part
costs $exp(O(n)-c' n D log n)<=exp(-n)$.

After cutting off, remove all nonretained
tube labels. Each costs at most
$
 C' norm(Y'_i)^l exp(L norm(Y'_i)) norm(v_i)
$
so (26) and (28) give $exp(-c' R)$,
reducing $a_2$ if necessary. Polynomial
costs in $n$ are negligible. This proves
(29).

#pagebreak()
= The transverse field

Choose $C_0>=2$ so all retained positions
and $Z$ have norm at most $C_0$ for every
frame and shear. Write
$
 G(z)=frac(1,2 pi) sum_(k>=0)
       frac((-T/4)^k abs(z)^(2k),(k!)^2)
                        (log abs(z)-sum_(j=1)^k 1/j),
$
using complex transverse coordinates and
$dz=(partial_x-ii partial_y)/2$. Define
$
 U(z)=sum_("retained" i) G(z-Y'_i) v_i, quad
                  F=(U,L^(-1) dz U).
$
The field construction of pages fifteen
and sixteen of the #tw applies with our
$L$ and the retained list. In particular
on fixed bounded sets away from disks
of radius $n^(-3)$ about the poles,
$
 norm(F)<=exp(o(R)).
$
Indeed $G,dz G$ have bounds
$exp(O(L))(1+1/abs(z))$ there as kernels,
and the vectors are bounded. Also for
some fixed $c_6>0$,
$
    norm(F)<=exp(-c_6 R) quad (4 C_0<=abs(z)<=5 C_0).          quad (31)
$
To see this, on the annulus the expansion
into the functions $U_l^±$ has matrix
coefficients of norm at most
$exp(O(L))(2 C_0)^(-l)$, by the bidisk
expansion there. Through $a_2 R$ use (29).
Beyond it, each angular sum has norm at
most $n C_0^l exp(O(L))$ by the factorial
bounds. This gives (31) since
$L+log n=o(R)$.

In contrast with continuation at arbitrary
thresholds, only one fixed rate on the
annulus has been established here.

#pagebreak()
= Propagating to a supporting line

Put
$
                 V=log norm((F,exp(-n))).
$
On each fixed disk use pages seventeen
and eighteen of the #tw. There is a
continuous correction of size
$O(L+L^2)=o(R)$ making $V$ subharmonic
away from the poles. On the disk of
radius $d$ and center $z_0$, further add
$
                 sum_P log frac(abs(z-P),2d)
$
over distinct poles $P$ inside it for a
subharmonic extension at the poles.
These statements use $norm(T)<=L^2$,
reality of $U$ and the positive first
coordinates of the $v_i$. The correction
size for fixed disks is uniform in the
frame and shear. The extra pole logs
are accounted for separately.

Rotate notation so the exposing coordinate
is real. Fix $0<r<1/10$ and write $x_*=Re Z$.
We have on the bounded region
$
     abs(z-Z)<=3r, quad Re z>=x_*+r
$
the improved estimate
$
                         V<=-c_7 r R+o(R)                    quad (32)
$
with $c_7>0$ independent of $r$, frame
and shear. Here $r$ is fixed before the
limit in $n$. To prove this use the
rectangle
$
   x_*+r/2<=x<=4 C_0, quad abs(y)<=2 C_0
$
for $z=x+ii y$. All the poles have
$x<=x_*+o(1)$ by page sixteen, so (31)
bounds $V$ by $-c_6 R+o(R)$ on the right
and elsewhere on the rectangle the bound
$o(R)$ from page twenty-two suffices.

#pagebreak()
= A linear gain

Use the harmonic function
$
 H_(0)(z)=frac(
   sinh(lambda_0 (x-x_*-r/2)) cos(lambda_0 y),
   sinh(6 lambda_0 C_0)),
                quad lambda_0=frac(pi,4 C_0).
$
It vanishes on the three sides other
than the right, and is between zero and
one on the rectangle. Apply the maximum
principle with the continuous correction
on a disk containing the rectangle.
This gives
$
                       V<=-c_6 R H_0+o(R).
$
On the region of (32) the cosine stays
bounded below by a positive constant,
while the hyperbolic sine in the numerator
is at least $lambda_0 r/2$. This proves
(32).

On the disk of radius $4r$ about $Z$,
let $cal(P)$ be its distinct poles.
For some $c_8>0$ with the same uniformity
we get
$
 V(z)+sum_(P in cal(P)) log frac(abs(z-P),8r)
          <=-c_8 r R+o(R) quad (abs(z-Z)<=r/2).             quad (33)
$
Indeed choose a circle about $Z$ with
radius in $[2r,3r]$ avoiding the disks
of radius $n^(-3)$ about all poles.
Apply the correction with pole logs on
the larger disk. On the circle these
logs are nonpositive. On the arc where
$Re(z-Z)>=abs(z-Z)/2$ use (32), and
elsewhere the upper bound $o(R)$. The
arc occupies one third of the circle
and the normalized Poisson kernel on
the inner disk is at least $3/5$. This
gives (33) after removing the continuous
correction.

#pagebreak()
= The resulting log cost

Put $Z_n=Y'_*$ for the matching label.
Pages twenty-one and twenty-two of the
#tw give
$
       max_(abs(z-Z_n)=s) V(z)>=-o(R)
$
for almost every
$a_3/(2L)<=s<=a_3/L$ with fixed small
absolute $a_3>0$. Indeed on the disk of
radius $2 a_3/L$, $norm(db F)<=L norm(F)$
off its poles. A continuous matrix within
$1/10$ of the identity makes the field
meromorphic by the contraction argument
there. Taking the first coordinate of
the second block and scaling by $4 pi L$,
the real part of each residue is at
least $4/5$ times the sum of first
coordinates of the vectors there by
(27). The label at $Z_n$ contributes at
least $exp(-o(R))$ by (25) and page
sixteen. Integration gives the bound.

These circles lie inside the region
of (33) for large $n$. Use (33) at a
maximum, bound the distance to $P$ below
by $abs(abs(P-Z_n)-s)$ and average in
$s$. As in (21) of the #tw, a pole costs
at most
$
                 log^+ frac(C_7 r,abs(P-Z_n)+1/L)
$
for an absolute $C_7$, by log integrability
on the scaled radius interval. Counting
labels can only increase this bound.
Consequently
$
 c_8 r<=o(1)+frac(1,R) sum_("retained" i)
                log^+ frac(C_7 r,norm(Y'_i-Y'_*)+1/L).     quad (34)
$
This holds for every $1<=tau<=2$,
uniformly in that parameter, for each
fixed frame and $r$. In particular our
use of meromorphic coordinates is on
shrinking disks only.

#pagebreak()
= Averaging the shear

Write $e_2$ for the second transverse
direction and set
$
  y_i=Y_i-Y_*, quad x_i=u_i-u_* .
$
Here $Y_*$ is the unrotated mark of the
matching label. In (34) replace
$Y'_i-Y'_*$ by
$
                      y_i-tau x_i e_2.
$
The error is $O(h^2/delta^2)=o(1/L)$
uniformly by the rotation formula and
(2), so doubling $C_7$ suffices. Write
$C_8=2 C_7$.

We claim that the sum on the right,
after integrating $tau$ from one to two,
is uniformly integrable at its log
singularities, with normalization $1/R$.
For real $x$, vector $y$, $0<d<1$ and
$0<r'<1$, we use
$
 integral_1^2 log^+ frac(r',norm(y-tau x e_2)+d) dif tau
           <= C_9+log^+ frac(1,abs(x)+d).                    quad (35)
$
If $abs(x)<=d$ this is direct. Otherwise
use just the second coordinate and
scale by $abs(x)$, applying the bounded
integral of $log^+(1/abs(u))$ over the
whole line. For $abs(x)>=s>0$ the sharper
bound $2 r'/s$ follows by ignoring $d$
and integrating on the line after the
same change of variables.

Thus the excess above any cutoff $B_0$
in the averaged log test is at most
$2 C_8 r exp(-B_0)/s$ per label with
$abs(x_i)>=s$, using $r'=C_8 r exp(-B_0)$
and $B_0$ sufficiently large. We must
control the complementary range even
when $x_i=0$.

#pagebreak()
= The microscopic cutoff

For $abs(x_i)<=1/4$ we have
$
 log^+ frac(1,abs(x_i)+1/L)
 <= C_10 (1+log^+ frac(1,
                     sqrt(x_i^2+(d_n/delta)^2))).           quad (36)
$
Indeed $log L<=log n$ and
$log(delta/d_n)>=(kappa/2) log n$
eventually. For $abs(x_i)>=d_n/delta$
compare denominators with $abs(x_i)$.
Below this value the cutoff log on the
right suffices with a constant depending
only on $kappa$.

All retained labels are in $I$. Therefore
(24), its uniform integrability consequence
and (11) show
$
 lim_(s arrow.b 0) limsup_n frac(1,R)
   sum_(i in I, abs(x_i)<=s)
         (1+log^+ frac(1,abs(x_i)+1/L))=0.                  quad (37)
$
Indeed for a fixed truncation on the
right of (36) the count tends to zero
after normalization and the two limits,
since $u_*->0$ and length has no atom at
zero. Now (35) and the cutoff estimate
for $abs(x_i)>=s$ give the claimed
uniform integrability in the sums with
$s$ fixed first and $B_0$ sent to infinity,
then $s$ down to zero.

The changes of coordinates at one fixed
$s$ or one log cutoff do not select
a new maximizing label. The chosen
matching labels have (24) on the whole
sequence of stages, and (34) holds for
the same list at every shear. This
allows both the average and the limit
with no hypothesis on microscopic
spacing.

#pagebreak()
= The count on a supporting line

Take a weak limit of the retained counts
in (11), with the same normalization,
along a further subsequence. This finite
measure is supported on $abs(u)<=W/2$,
$s=exp(H(b))$ and $Y in cal(K)_b$ by
page fourteen. It is dominated by
$dif u times mu_b$ restricted to
$Y in cal(K)_b$ and $s=exp(H(b))$.
Use (34) integrated in $tau$ with the
replacement on page twenty-six. For
each fixed log cutoff the integrand
converges uniformly as a function of
$(u,Y,tau)$ on this bounded set, using
$Y_*->Z$, $u_*->0$ and $1/L->0$. Then
remove the cutoff by (37) and page
twenty-six, and use the domination.
Writing $s_b=exp(H(b))$ gives
$
 c_8 r <= integral_(Y in cal(K)_b,s=s_b) integral_1^2 integral_RR
    log^+ frac(C_8 r,norm(Y-Z-tau u e_2))
                        dif u dif tau dif mu_(b)(Y,s).
$
The integral on the real line is zero
unless $abs(Re(Y-Z))<=C_8 r$. Otherwise
it is bounded by $2 C_8 r/tau$, by
using just the second coordinate.
Consequently, for every fixed frame
and every maximizing $Z$, letting $r$
tend to zero gives
$
   mu_(b)({(Y,s_b):Y in cal(K)_b, Re Y=Re Z})>=frac(c_8,2 C_8).               quad (38)
$

All the constants in this last bound
can be chosen independently of the
frame. They may depend on $b$ and the
previously chosen scales and parameters.
The auxiliary subsequence for the
retained count does not affect $mu_b$
or (8).

#pagebreak()
= From supporting lines to vertices

In the transverse plane let $m$ be the
finite measure obtained from $mu_b$ by
restriction to $s=s_b$ and projection
onto $Y$. Remove its countably many
point masses, obtaining a nonatomic
measure. Only countably many lines
can have positive mass for this remainder.
Indeed distinct lines meet in a null
set and the measure is finite.

Exclude the directions perpendicular to
these lines and those perpendicular to
differences of distinct atoms of $m$.
For each remaining unit direction, (38)
implies that the supporting line of (8)
with this normal contains a single atom
of $m$ of mass at least
$c_b=c_8/(2 C_8)$. Thus on a dense set of
directions the support function of the
convex hull takes one of the finitely
many values given by dot products with
the atoms of mass at least $c_b$.

By (38) these atoms can be taken in (8).
Hence the support function agrees on that dense
set with the maximum of the dot products
over the finite set of these atoms in
(8). By continuity and separation the
convex hull is exactly their convex hull.
This proves (9), including the cases of
a segment and a singleton.

The proof applies at every contact left
after the null exclusions on pages six
and seven. This completes the necessary
condition and the theorem.

#pagebreak()
= Transfer and limits

The theorem and obstruction apply also to
the chosen positive list in the bounded
number case of #aj under the separation
and weight hypotheses there. Indeed that
proof supplies its (7) on the chosen list
in every fixed high range up to $eta n$
under failure of (1) for the whole list.
Use the Laurent subtraction (15) there
in the scalar estimates, including (21)
here. All polynomials used in those
estimates have a zero at zero of order
at least a fixed positive multiple of $n$.
The same contours avoid zero.

In the harmonic test use the high range
starting below $a'n/4$. Lower coefficients
are negligible by page twenty, and the
factor $n^l exp(O(n))$ does not affect
the high range argument since $l=o(n)$.
The limiting counts and marks are taken
on the chosen list only.

For the #sl apply (1) at its inverse
positions with weights proportional to
$q_i/d_i$ on the positive list. If the
normalizing sum is at least
$exp(-o(n log n))$, (1) supplies the
moment assumption at
$E=c_0 n log(n+2)$ for fixed $c_0>0$.
The other hypotheses of that theorem
remain necessary for this application.

An atom on a supporting line is a genuine
limit of the estimate on page twenty-eight.
At $Y=Z$ the real integral there equals
$2 C_8 r/tau$, precisely of linear order
in $r$. That estimate leaves room for
sufficiently large atoms. We have not removed the remaining
case of concentration at the vertices,
or proved (1) for general positions.