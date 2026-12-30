#set document(title: "A weighted rank bound with large groups of Coulomb charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.35pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let green = link("maxwell-green-corridor.typ")[Green corridor argument]
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let core = link("maxwell-weak-core.typ")[weak core estimate]
#let prof = link("maxwell-profile.typ")[jet profile estimate]
#let pref = "../proofs/Max/Hypotheses/PolyMax/"
#let dist = link(pref+"Annulus/Distance.lean")[marked distance estimate]
#let split = link(pref+"Splitting/Strength.lean")[strength regularization]
#let tr = math.op("Tr")
#let avg = math.op("Avg")
#let ord = math.op("ord")

= A weighted rank bound for two large groups

Take $n>=4$ distinct real sites in the unit ball in $RR^3$,
with nonzero real strengths of either sign. Normalize
$abs(q_1)=max_i abs(q_i)=1$. Require least singular value
at least $exp(-L)$ for the matrix of any four distinct
columns among
$
       (1,p_i,norm(p_i)^2), quad (0,0,1), quad L>=log n.
$
Let $H,J>=L$. Write
$
      F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3), quad
      B=m^(2/3)L+H+J , quad T=n L+B .
$
*Theorem.* There is an absolute constant $C$ such that
for any $1<=m<=n$, if
$
     abs(q_i)>=exp(-H) &quad (i<=m), \
     abs(q_j)<=exp(-C T) &quad (j>m),
                                                    quad (1)
$
the number of isolated off-site zeros with
$
              norm(D F(x))>=exp(-J)                 quad (2)
$
is at most
$
                       exp(C sqrt(T B)) . quad (3)
$
Use operator norm. The entire derivative is tested, with
no condition on its smallest singular value.

In particular for $L=O(log n)$ and $H,J=o(n/(log n))$ the
bound is subexponential, even when *both* groups have
positive density. When $H,J=O(log n)$ the bound is
$exp(O(n^(5/6) log n))$. The derivative condition is
essential to the proof. The #prof allows arbitrary
derivative degeneracy but has polynomial losses in $m$.

#pagebreak()
= Two uses of a weight

Call the first $m$ labels strong, the others weak. In
the #green the weak strengths vary on annuli while the
strong ones stay fixed. A harmonic weight selects the
desired signs on a complex auxiliary curve. The number
of strong labels enters through two exponential costs.

+ Even after recovering all the weak signs, a generic
  algebraic bound for the complex solutions still includes
  a factor $2^m$.
+ The area estimate for a curve of strong solutions can
  cost another factor exponential in $m$. Its logarithm
  enters the width of the strip used for the harmonic
  weight.

Use the cyclic product from the #core on the strong
labels. At physical roots it is at least one. On the curve
we use only a part where this product has substantial
modulus. This bounds the number of choices of the strong
sheets over a single point. Uniform inverse estimates
turn the pointwise bound into a bound for the area.

After transferring the harmonic weight to actual solutions,
we use the cyclic product a second time. It dominates the
sum of these weights over weak signs, up to a scale cost.
The product alone can be averaged in the strong signs by
the annulus comparison. There is no need to vary the
auxiliary curves as the strong strengths change.

We give the details, using the surface estimates in the
#green. All constants denoted by $C,c$ are positive and
absolute, and may change. Write $C_*$ for the sufficiently
large constant in the weak bound of (1), chosen last.
We may suppose there is a weak label. For $m=n$ the
ordinary cyclic estimate below is sufficient.

#pagebreak()
= The graph and its bounds

Start with affinely spanning sites and generic strengths,
as on page three of the #ann. On complex lifts use
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
               sum_i a_i (x-p_i)/r_i^3=0,
$
with the bilinear dot product. Keep Euclidean Hermitian
norms. For now allow
$1/(2n)<abs(a_i/q_i)<2n$ for *all* labels. Use
$
 Y=(u,y,b)=(1,x,x dot x)/r_1^2, quad v_i=r_i/r_1, \
 N=u b-y dot y, quad G_i=b-2y dot p_i+u norm(p_i)^2 .
$
Thus $N=0$, $G_i=v_i^2$, $G_1=v_1=1$. Use
$
               A_0=(Y/R_0,(1/(R_1 G_i))_(i<=m)),
$
where $R_0=exp(C L)$ and $R_1=exp(C' H)$ are fixed
sufficiently large. Then $norm(A_0)<=1/100$ at every
actual complex lift over this box. Indeed at the first
label the #dist bounds all $abs(G_j)$ by $exp(C L)$.
The four-column estimate for null vectors then bounds
$norm(Y)$ by $exp(C L)$. At each strong label the same
distance argument gives $abs(G_i)>=exp(-C H)$.
See page three of the #green.

Use the strong graph of $v_i^2=G_i!=0$, $2<=i<=m$,
with $N=0,G_1=1$. Throughout $norm(A_0)<=3$ it has
local charts over the smooth three-dimensional base.
Strong square roots, and quotients by fixed powers of them,
can be differentiated in ambient $Y$ balls of radius
$exp(-C H)$ with derivative bounds $exp(C H)$ up to any
fixed order. Here and below we only need a bounded number
of orders.

#pagebreak()
= The cyclic product

Take a low-crossing order of the strong sites as on page
four of the #ann and add the closing edge. This includes
a loop when $m=1$. Write
$
       W=product_(i arrow.r j) frac(1+v_i/v_j,2).
$
The arithmetic-geometric mean inequality gives $W>=1$
at every positive real lift. On the strong graph where
$norm(A_0)<=3$, we have
$
          sum_(i arrow.r j) abs(log abs(v_i/v_j))<=C B.
                                                        quad (4)
$
Indeed at most three $abs(G_i)$ can be below $exp(-C L)$,
since $N=0$, $G_1=1$ give a null vector of norm bounded
below by an absolute constant. All moduli are at most
$exp(C L)$. Integrating the $O(m^(2/3))$ crossings at each
modulus threshold gives the estimate for logs clipped at
$-C L$. At most six edges meet the lower exceptions, costing
$O(H)$ by the bound on $A_0$.

In particular $abs(W)<=exp(C B)$ and
$
       sum_(text("strong signs")) abs(W)^2<=exp(C B)
                                                        quad (5)
$
at a fixed $Y$, keeping $v_1=1$. Cut the cycle at one
edge and bound that factor by $max(1,abs(v_i/v_j))$.
On the open path each list of relative signs occurs once,
so for a ratio $z$ the corresponding sum of squares gives
$(1+abs(z)^2)/2<=max(1,abs(z)^2)$. Apply (4).

Also $W$ has first derivative at most $exp(C B)$ in
ambient $Y$ on these branches. For each term of the
product rule, the undifferentiated factors cost at most
$exp(C B)$ by (4) and the differentiated factor costs
$exp(C H)$. On sufficiently small ambient balls use
continuity of the individual moduli to keep the same
bound, since there are at most $n$ factors.

#pagebreak()
= What suffices at fixed strong strengths

First, at any generic input with strong strengths $q_i$
and weak strengths in their box,
$
                 tr abs(W)^2 <= 2^(n-m) exp(C B). quad (6)
$
The trace sums over all complex lifts. To prove this
vary the strong coefficients as well. On the generic
set the fiber consists of at most $C n^3 2^n$ simple
holomorphic branches, and the trace is separately
subharmonic. Changing the strong signs in the strengths
is equivalent to changing the corresponding distance
signs. This averages the cyclic product over the relative
strong signs, since an overall reversal does not affect
the ratios. By (5) the mean squared modulus per lift
is at most $2^(-(m-1)) exp(C B)$. The right half-annulus
comparison of the #ann in the strong variables costs
at most $(1+4/(n+1))^m<=exp(4)$. This proves (6), including
when $m=n$. Each coordinate slice through a generic
point omits at most finitely many parameters, harmless
by boundedness. Use the sign-invariant generic set there.

Now freeze the strong strengths at $q_i$. Suppose $U$
on the remaining family of lifts is continuous, nonnegative
and subharmonic along local holomorphic branches, with
$
         sum_(text("weak signs")) U <= exp(C B) abs(W)^2
                                                        quad (7)
$
at fixed strong data, changing both weak radii and strengths
by the same signs. The trace of $U$ at $q$ is then at most
$exp(C B)$. Indeed the weak sign mean of the trace is at
most $exp(C B)$ by (7) and (6), and we apply the same
comparison in the weak variables. Boundedness before
comparison follows from the degree bound and (7).

#pagebreak()
= The local input for a curve

Write $D_i=y-u p_i$ and $f=sum_(i<=m) q_i D_i/v_i^3$.
The equation for the lift is
$
                     f+sum_(j>m) a_j D_j/v_j^3=0.
$
At a selected lift suppose we have two functions $l_1,l_2$
on the strong graph with the following properties.

+ They and their first two derivatives in local strong
  charts have bounds $exp(C H)$ for $norm(A_0)<=3$.
  They are components of $f$, with one alternative
  specified below.
+ With one coordinate $Y_s$ let $d$ be the determinant
  of the ambient derivative rows of
  $(N,G_1,l_1,l_2,Y_s)$. At the start
  $abs(d)>=exp(-C B)$ and $abs(W)>=1/2$.
+ We prescribe a list of denominators consisting of all
  weak $G_j$, except that we may replace one by a
  component of $f$. The sum at the start of
  $log(exp(C H)/abs(f_a))$ for the replacement, if used,
  and $log(exp(C L)/abs(G_j))$ for the others is at most
  $C T$. Use sufficiently large constants making the terms
  nonnegative throughout $norm(A_0)<=3$.

In fact our denominators at the start will all have
modulus at least $exp(-C B)$. Denote the list by $b_j$.
The needed small residual property, also at the start, is
$
         abs(l_1)+abs(l_2)<=exp(C' T-2C_* T/3)           quad (8)
$
on actual solutions wherever $abs(b_j)>=exp(-C_0 T)/4$
for all $j$. Here $C_0$ is a large fixed constant chosen
after the starting bounds. Then $C'$ can depend on $C_0$.
For components of $f$ with all weak $G_j$ listed this
is immediate from the equation for the lift.

#pagebreak()
= A weighted domain

Use the curve $l_1=l_2=0$, $d!=0$ on the strong graph,
with local parameter $Y_s$. The inverse derivative of the
five equations on page six at the start has norm at most
$exp(C B)$ by cofactors. Thus there is a point $P$ on
the curve with the same $Y_s$ and within
$exp(C' T-2C_* T/3)$ in $Y$, adjusting $C'$. The local
inverse exists on disks of radius $exp(-C B)$ with the
starting lower bounds retained up to constant factors.
Use the second derivative bound and contraction as on
page five of the #green.

On this curve use the holomorphic vector
$
  V=(A_0,exp(-C_1 B)/d,exp(-C_1 B)/W,
                       (exp(-C_0 T)/b_j)_j).
$
Take the component $Omega$ containing $P$ of
$norm(V)<b_0$ for a regular value $1<b_0<2$. Here $b_0$
denotes a boundary level, distinct from the listed
denominators. After choosing large absolute $C_1,C_0$
the initial disk lies inside with $norm(V)<=1/8$.
The closure is compact, since the bounds on $A_0$
bound all coordinates and the other entries exclude
all forbidden zeros. It has analytic boundary.

The harmonic measure from $P$ of $norm(A_0)>=1/2$
is at least $9/10$. Indeed use the mean of the sum
of nonnegative logarithms for the $b_j$ from page six,
which is $O(T)$ at $P$. If their entries in $V$ are
responsible for a fixed positive part of its norm,
some logarithm is at least $C_0 T/2$. Likewise for
$d,W$ use logarithms with upper size $exp(C B)$ and
sum $O(B)$ at $P$, with threshold $C_1 B/2$.
The two separate estimates give the assertion.

#pagebreak()
= Area without the degree of the curve

We claim
$
                    integral_Omega norm(nabla A_0)^2
                                   <=exp(C B). quad (9)
$
Use the ordinary conformally invariant Dirichlet integral.
Cover the range of $Y$ by at most $exp(C B)$ boxes of
diameter $exp(-C_2 B)$ for a large constant $C_2$.
In one occupied box fix the $Y$ of a point above it. All
strong square roots continue consistently over the box
from this base. For any choices of their signs over a
point of $Omega$ above the box we have
$
                         abs(W)>=exp(-C_1 B)/2 .
$
By the derivative estimate on page four the same signs
at the base give modulus at least $exp(-C_1 B)/4$
when $C_2$ is sufficiently large. Thus the number of
strong choices used in this box is at most $exp(C B)$
by (5).

For one such choice, take a point of $Omega$ realizing it
in the box. Since $abs(d)>=exp(-C_1 B)/2$, the inverse
estimate of page seven gives a chart over a disk in $Y_s$
of radius $exp(-C B)$ with derivatives bounded by $exp(C B)$.
It contains every curve point in the box on this strong
branch, by the local uniqueness radius of the same
estimate. Here $C_2$ has been chosen after this estimate.
In applying it one can ignore all the inequalities defining
$Omega$. In particular the weak denominators, which might
cost $exp(C T)$, do not enter. The chart bounds the
Dirichlet integral there by $exp(C B)$ just by integrating
the derivative bound in the parameter disk. Summing proves
(9).

Even when the whole curve has exponentially many sheets,
this argument charges only the sheets that pass the
strong test in the selected domain.

#pagebreak()
= The harmonic weight

We spell out the parameters for applying pages seven
to fifteen of the #green. Let $g$ be the positive Green
function with pole $P$, and $t=Y_s-Y_(s)(P)$ using the
coordinate of page six. The initial inverse disk has
radius $exp(-C B)$ with $norm(V)<=1/8$. Thus the conformal
coordinate at the pole can be used above Green height
$C_3 B$, by the disk comparisons there. Set
$eta=exp(-C_4 B)$. We have
$
          sum_(g>=eta/4) g ord(partial g)<=C T . quad (10)
$
Indeed apply Jensen to $log abs(2 partial g(cal(X)))-g$
for the tangent field of maximal minors with
$cal(X)t=d$. Its value at $P$ is at least $-C B$
by the starting bounds. At heights between $eta/16$
and $eta/8$ the margin in $norm(V)$ is at least $c eta$
by comparison with the Green function of a disk.
Holomorphic flow stays in the surface away from $P$
for complex times of modulus $exp(-C T)$ by the
derivative bounds, since all denominators in $V$ have
lower bounds $exp(-C T)$. As in the cited argument this
bounds the function there by $C T$ and proves (10).

Now (9) and the harmonic measure bound of page seven
give an endpoint of height between $eta$ and $2eta$
with $norm(A_0)>=1/3$ on a positive fraction of the
trajectories from $P$. In flat coordinates from $g$,
(10) gives a corridor to such an endpoint with integral
of reciprocal width at most
$
                         C(B+sqrt(T B))<=C' sqrt(T B) .
$
Indeed there are $O(B)$ dyadic height bands to height
$C_3 B+1$. The sum of heights times cone counts on these
bands is $O(T)$. These are exactly the inputs of pages
eleven and twelve of the cited argument.

#pagebreak()
= Transfer and signs

The small-circle exclusion of that argument gives
multiplicity at most $exp(C B)$ for the immersed strip
and disk. Here $log T<=C B$. On the terminal side
$norm(A_0)>=1/5$, and the harmonic weight with boundary
values supported there has size at least
$exp(-C sqrt(T B))$ on the inner half of the disk in the
pole coordinate. These conclusions use precisely (9),
(10), the initial radius and harmonic measure estimates,
as on pages thirteen to fifteen of the #green.

At an actual lift use candidates on this parametrized
corridor having the same $Y_s$ and within $exp(-C_5 T)$
in $Y$ on the same strong branches. The constant $C_5$
is large compared with earlier bounds and chosen before
$C_*$. By local inversion at the candidate there is at
most one such curve point. Moreover within this distance,
even allowing equality, all the listed denominators at
the actual point have modulus at least $exp(-C_0 T)/4$.
By (8) the distance must therefore be smaller than half
the stated threshold. The lower bound
$
                     abs(W)>=exp(-C_1 B)/4
$
also holds at the actual lift, by page four. No terminal
candidate is possible by page three.

For each weak $G_j$ in the denominator list take its
analytic square root on the parameter domain, matching
the starting signs at the pole. Test these signs on
actual lifts by transporting along the tiny displacement
to the candidate, as on page seventeen of the cited proof.
Sum the harmonic weight over matching copies. This gives
a continuous nonnegative weight, subharmonic on local
holomorphic solutions, since the only boundary crossed
has zero data. It satisfies (7) by the multiplicity bound,
the lower bound on $abs(W)$ and at most two possibilities
for one untested weak sign.

#pagebreak()
= Coverage of real points

The weight from one launch costs at most $exp(C B)$
in trace, by page five. It is at least
$exp(-C sqrt(T B))$ on the corresponding actual solutions
within $exp(-C B)$ of the starting data in the strong graph
with matching weak signs. To see this use the initial
inverse disk on page seven, whose derivatives and pole
coordinate derivatives cost at most $exp(C B)$. For
sufficiently small such displacements the new solution
and the candidate over its $Y_s$ lie in this inverse chart,
and all listed denominators retain their starting lower
bounds up to fixed factors. Equation (8) then gives the
much smaller distance of page ten. This is the covering
argument on page eighteen of the #green.

We verify the hypotheses at physical roots. First take
$
                norm(x-p_j)>=exp(-M B) quad(j>m)
$
for a large fixed $M$. Every strong distance is at least
$exp(-C H)$, by the ratio bounds on page three and site
separation. By (2) and decay of the derivative,
$norm(x)<=exp(C J)$.
All weak $G_j$ are bounded below by $exp(-C L)$
except possibly one with lower bound $exp(-C' B)$.
Indeed for $norm(x)>2$ they are comparable to one,
and on the bounded region at most one site can be close.
Thus the listed logarithms cost $O(n L+B)$.

On the positive branches the strong $f$ equals $r_1$
times the strong part of the physical field. The weak
field and derivative here have size at most
$exp(C B-C_* T)$. The derivative of the full field is
symmetric and trace free, so by (2) at least two singular
values are at least $exp(-J)/2$. Choose two components
of $f$ and $Y_s$ with $abs(d)>=exp(-C B)$ by the tangent
minor argument on page four of the cited proof.

#pagebreak()
= Near a weak pole

In that tangent argument the chart and inverse cost at most
$exp(C B)$ since $x=y/u$, with $u=1/r_1^2$. The two
normal rows of $N,G_1$ are independent with the same
bounds by evaluation on $Y$ and $norm(nabla N)>=c$.
The physical $W$ is at least one. Thus all conditions of
page six hold. By the derivative bounds on this real chart,
$exp(C B)$ boxes and tests suffice, taking a representative
of any finite list of roots per occupied box. This proves
(3) on the region of page eleven.

For clarity we check the changes near a weak site $p_i$.
Use the construction on pages twenty-two to twenty-six
of the #green with its scale $J$ replaced by $B$.
In a complex ball of radius $exp(-C L)$ about $p_i$,
take analytic branches positive at $p_i$ for all other
sites. Their distances are at least $exp(-C L)$. The
strong spatial field $F_s$ has derivatives through order
two bounded by $exp(C L)$. On any smaller ball of radius
$exp(-C' B)$ with $C'$ sufficiently large,
$
                             abs(W)>=1/2,
$
since $W>=1$ at $p_i$ and its derivatives there and
nearby cost at most $exp(C B)$ by page four.

Put $A=D F_(s)(p_i)$. If $norm(A)<exp(-3B)/100$, the field
omitting $i$ has Lipschitz constant at most $exp(-B)/10$
on the real ball of radius $exp(-M B)$. Every counted root
there has $abs(q_i)/norm(x-p_i)^3>=exp(-B)/4$. Thus at
most one exists, by the lower Lipschitz estimate for
the inverse square field on page twenty-two of the
cited argument.

#pagebreak()
= The complex shell

Otherwise take the shell $x=p_i+rho v$, $norm(v)=1$,
$v in CC^3$, of pages twenty-three and twenty-four of
the #green. Write $b=F_(s)(p_i)$. Use $rho=exp(-M_1 B)$
or $exp(-M_2 B)$ with $M>M_2>M_1$ sufficiently large
and separated. For arbitrary weak inputs and the prescribed
branches at the other sites, solutions on the shell satisfy
$
 (A+lambda I)v=-b/rho+E, quad lambda=a_i/r_i^3, \
     norm(E)<=exp(C L) rho + exp(C L-C_* T)/rho .
$
Use the first radius if $norm(b)/rho<=exp(-K B)$ there,
for large $K$ chosen before $M_1$. Otherwise take
$M_2>M_1+3K$. On this smaller shell no solution occurs
on these branches. Indeed $lambda v$ would approximate
a large real vector with tiny relative error, forcing
$abs(v dot v)>=1/2$ and hence tiny $lambda$.

On the first shell $norm((A+lambda I)v)<=2exp(-K B)$.
If $abs(v dot v)>=1/4$, use two components of $f$ as
before. The full list of weak denominators has the required
bounds, and the derivative of $F_s$ is close to $A$ with
two substantial singular values. The value of $F_s$ itself
is tiny by the field equation, giving the required minor.

Otherwise in a real orthonormal eigenbasis of $A$ two
coordinates, say the first two, have modulus at least $1/4$.
Their eigenvalues $mu_1,mu_2$ are within $8exp(-K B)$ of
$-lambda$. Thus $abs(lambda)$ and $abs(mu_3-mu_1)$ are
at least $c exp(-3B)$ by zero trace, and
$abs(v_3)<=C exp(3B-K B)$. In particular
$abs(G_i)<=exp(C B-2C_* T/3)$.

#pagebreak()
= The second local system

In that eigenbasis take
$
             l_1=G_i, quad l_2=(D_i)_1 f_3-(D_i)_3 f_1 .
$
In the list of denominators replace $G_i$ by $f_1$.
The latter has modulus at least $exp(-C B)$ at the start
by the first eigenvalue estimate and Taylor expansion.
The two rows have the required minor bound. Indeed before
normalization write $a=x-p_i$ and use the two functions
$
        a dot a, quad a_1 (F_s)_3-a_3 (F_s)_1 .
$
Their derivative minor on coordinates one and three is
$
    2rho^2 (mu_3-mu_1)(v_1^2-v_3^2)+O(rho^2 exp(-K B)),
$
since $F_s=rho A v+O(rho exp(-K B))$ and its derivative
is $A+O(exp(-K B))$. The normalizations by $r_1^2,r_1$
and the coordinate changes preserve a lower bound
$exp(-C B)$, as on page twenty-five of the #green.

To check (8) at every actual solution in its stated
range, the omitted $i$ term cancels from $l_2$, leaving
at most $exp(C T-C_* T)$. In the first component of the
field equation we have $abs(f_1)>=exp(-C_0 T)/4$.
Thus $abs(a_i (D_i)_1/v_i^3)>=exp(-C_0 T)/8$ since the
other weak terms are negligible. This bounds $abs(G_i)$
by $exp(C T-2 C_* T/3)$ as desired.

All conditions hold on the shell with $W$ bounded below
by page twelve. Only one weak sign is ignored. The choices
of shell radii and constants are made before the corridor
cutoffs and the final choice of $C_*$.

#pagebreak()
= Gluing and the count

Cover all solutions on this shell on the indicated branches
as on page twenty-six of the #green. In each of the two
cases $exp(C B)$ boxes suffice by page eleven, also allowing
the two local choices at $i$ in the first case.
Multiply the sum of their weights by $exp(C sqrt(T B))$
with a sufficiently large constant, giving a weight at
least two on every such shell solution. Take the maximum
with one inside for the specified other branches. If the
shell has no such solutions, the inside rule can be used
on its own, with value zero elsewhere. By agreement near
the shell this global weight is continuous and subharmonic
on local holomorphic solutions.

The additional one satisfies (7) with a constant factor
since only the sign at $i$ is free and $abs(W)>=1/2$ on
the selected branches in the ball. Thus after scaling the
bound (7) for the whole sum has $exp(C sqrt(T B))$ in
place of $exp(C B)$. Page five gives the same bound for
the trace. Sum over weak poles and add the count outside
their balls. This proves (3) for generic data.

For any finite set of isolated roots satisfying (2), use
the #split, #raw("Strength.regularize_in"), as on the
last page of the #green, with the open set where the
derivative norm exceeds $exp(-J)/2$ on the physical
domain. At least the same number of regular roots occur
for a nearby input, and persist for spanning generic data
with constant-factor relaxations. Normalize again if
necessary. Constant factors are absorbed by adjusting
$L,H,J$ by absolute constants and increasing the constants
in (1) and (3).

#pagebreak()
= What would still be needed

Suppose $L=A log n$ with fixed $A$ and $H=O(log n)$.
Allow any split of the labels satisfying (1), for instance
a positive fraction with polynomial magnitude ratios and
the rest at most $exp(-C' n log n)$ after normalization.

If the number of isolated equilibria is at least $exp(c n)$
along a sequence of these inputs, almost all of them
must have
$
                       norm(D F)<exp(-c' n/(log n))
$
for a sufficiently small fixed $c'>0$ depending on $c,A$.
Indeed use $J=c' n/(log n)$ and (3) to bound the count
above threshold by $exp(c n/2)$ for sufficiently large
$n$. The hypothesis on tail depth here uses a sufficiently
large $C'$ depending on $A$, so it still holds for that $J$.
This conclusion concerns the whole derivative in the fixed
normalization, including scale losses at large radii.

Neither the number below this threshold nor the number
of highly degenerate isolated zeros is bounded here by
a subexponential function. The #prof allows transverse
jets of higher order. Applying its estimates directly would
introduce high powers of the number of strong labels,
which can defeat the gain when both groups are large.
Also (1) requires a depth gap, even though the number
of labels on either side of it is unrestricted.

The surface, area and weighted transfer estimates here
are paper proofs. The cited distance and regularization
results are Lean inputs.
