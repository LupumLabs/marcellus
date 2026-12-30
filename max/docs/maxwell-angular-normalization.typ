#set document(title: "Angular turns without a distribution test")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ab = link("maxwell-angular-blocks.typ")[angular block estimate]
#let rq = link("maxwell-radial-quantiles.typ")[radial comparisons]
#let km = link("https://arxiv.org/pdf/math/9810036#page=14")[Kleinbock and Margulis, Theorem 5.2]
#let wedge = $∧$
#let ii = math.upright("i")
#let card = math.op("card")
#let dist = math.op("dist")
#let pr = math.op("Pr")
#let re = math.op("Re")

= Angular turns without a distribution test

We extend the #ab on the Coulomb graph.
That estimate assumes a distribution test on
both the angular zeros and a large set of
monomials with phases. We can drop *both*
parts in the presence of the four-column
margin of the #rq.

For every fixed $gamma>0$ we now get at most
$exp(n^gamma)$ packets up to an arbitrarily
prescribed inverse power in probability. These
are paper estimates on any motion in the
chart, including stops on the radial walls.
The result still requires a gap at the angular
zeros, a small field and a precision range for
the charges. It does not control an unrestricted
equilibrium count.

There are three changes.

+ Choose the angular scale *after* many visits.
  A finite sequence of subdivisions suffices
  even for a very clustered configuration.
+ For a lattice estimate, change coordinates
  on the monomials, discarding sufficiently
  small directions. We need lower bounds
  only for selected minors of the new rows.
+ To keep enough independent tests on the
  charges, use the value of the potential
  together with the field. Near a zero of
  the bilinear square we can lose one test
  and one unknown together.

We give the hypotheses and the changes to the
proof. Page references to the earlier argument
are to the #ab, denoted by AB.

#pagebreak()
= The angular chart

Fix $A,M,C_0>=1$, $E>=5$, $1<=Gamma<=E-3$,
and $0<beta<=1/2$. All these parameters
are constant. Put
$
 epsilon=n^(-E), quad r_0=n^(-Gamma), quad
 ell=log(n+2), quad p=(0,0,1).
$
Use AB pages two and three with this $epsilon$.
Thus $b_1=0$, and for $2<=i<=n$,
$
 c_i=p+epsilon a_i, quad b_i=c_i/norm(c_i)^2,
$
where $a_i$ are in the fixed small real ball
there about $(-8,0,15)$. Use the same real
charge bounds $q_1=1$, $e^(-n^A)<=abs(q_i)<=1$.

On a Riemann surface take the holomorphic data
$
 s=z dot z, quad v_l^2=1-2 b_l dot z+norm(b_l)^2 s!=0,
 quad v_1=1, \
 H=sum_(l=1)^n frac(q_l,v_l^3)
                 (z-s b_l,z times b_l).
$
Use complex bilinear products and Hermitian
norms. Write
$
 phi(t)=(1-t^2,ii(1+t^2),2t), quad e=(1,-ii,0), \
 z=p+R(phi(t)+h e), quad u=2R h/epsilon, quad v=epsilon/(2R), \
 P_i=-phi(t) dot a_i, quad
 D_i=P_i+u+v norm(a_i)^2-u v e dot a_i .
$
The chart and field conditions throughout are
$
 abs(t)<=1, quad 1/2<=abs(R)<=2, quad abs(u)<=epsilon, \
 norm(H)<=exp(-n^(A+2)).                                     quad (1)
$
In particular $norm(c_i)^2 v_i^2=2 R epsilon D_i$.
The two zeros of $P_i$ are $alpha_i$ near
$1/4$ and $-1/overline(alpha_i)$ near $-4$.

#pagebreak()
= The estimate

Assume
$
        abs(alpha_i-alpha_j)>=20 r_0
                        quad (2<=i<j<=n)                     quad (2)
$
and that any four distinct columns among
$
               (1,b_l,norm(b_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-C_0)$.
In the last column the middle block is
three-dimensional and zero.

Take Brownian motion as on AB page five, from
any one point with
$
        abs(t)<=1/2, quad min_i abs(t-alpha_i)>=4r_0 .
$
Stop at an almost surely finite stopping time
at or before the first hit of $abs(t)=1$,
requiring (1) through the stop.

*Theorem.* Put $k=ceil(n^beta)$. The probability
of reaching distance $r_0$ from at least $k$
distinct $alpha_i$ is at most $n^(-M)$.
There is a list of at most
$
                       exp(C k ell^2)                        quad (3)
$
packets covering the stopped law up to error
$n^(-M)$, one open half-plane per $v_l$ in
each packet. The list may depend on the launch
but works for every allowed stopping rule.
All estimates are uniform for sufficiently
large $n$, with constants allowed to depend
on the fixed parameters and site ball.

This implies the first page by taking
$beta<gamma$. Under the margin assumption,
$E=5$, $Gamma=2$ recover and strengthen both
conclusions of AB without its condition (5).
AB also treated arrays satisfying its tests
without any four-column margin.

#pagebreak()
= Two radii for a visit

Use the following closer radius for the
comparison of random signs,
$
             r=r_0 n^(-3/2), quad T_0=n^beta/ell^2 .
$
It suffices to bound $ceil(T_0)$ distinct
visits at radius $r$ by probability $o(n^(-M))$.

Indeed $t$ itself runs on a planar Brownian
path up to a change of clock and stopping.
Continue the planar path independently at a
stop. At the first visit to radius $r_0$ of
a new label allow an attempt until first
reaching radius $2r_0$ about that label.
In the continued plane the conditional chance
of reaching $r$ during this attempt is
$
                       frac(log 2,log(2r_0/r))>=c/ell .
$
No other radius $r_0$ disk can be visited
during it. Apply the conditional exponential
moment bound to $k$ attempts, filling missing
attempts by fresh bits of probability $c/ell$.
Except with probability at most $exp(-c' k/ell)$
there are at least $ceil(T_0)+1$ successes.
If $k$ labels were visited up to the stop,
at most one attempt was unfinished there.
This proves the reduction.

The same planar argument as AB pages eleven
and twelve with $r_0$ and $k$ gives (3) once
the visit estimate holds. There are $O(ell)$
scales and the extra failure probability is
$O(ell exp(-c k))$. Outside the $r_0$ disks
the correction to the model roots has
relative size $O(epsilon/r_0)=o(1)$. All
remaining root sectors are recorded as there.

#pagebreak()
= Retaining the lifted signs

Use the records from AB pages seven to ten
with radius $r$. In particular take a
continuous $rho=sqrt(2R)$ from one initial
choice, and use
$
 y_i=frac(norm(c_i) v_i,rho sqrt(epsilon)), quad
 F_(i)(t)=frac(P_(i)(t),t-alpha_i), quad xi_i=frac(D_i,F_(i)(t)).
$
The functions $F_i$ are holomorphic units
with uniform bounds and inverse bounds on
a fixed enlargement of the angular disk.
We have $y_i^2=D_i$ and
$
                  abs(xi_i-(t-alpha_i))<=C epsilon .
$
Thus at a trial from radius $r$, use $xi_i$
up to modulus $2r$, then return to $t$ on
the annulus of radii $r$ and $4r$. Keep the
lifted endpoints of these two pieces. Keep
also the $t$ paths of the searches, which
may be stopped on test circles missing the
radius $4r$ disks.

For events requiring survival to the test,
the law of these records is bounded by twice
the free planar law up to $N=ceil(n ell^3)$
completed trials and annuli. Indeed by the
two Harnack bounds of AB the ratio is at most
$
           exp(C N epsilon/r)<=2
$
for large $n$, since $E-Gamma>=3$.
The chance of reaching this many in the free
law is at most $n exp(-c ell^2)$, by the tail
argument on AB page ten. So we may discard
that part of the original law as well.
All records distinguish the signs at the
test hits by the identification of AB page
seven. We never need the full history on the
surface as a condition for sign independence.

#pagebreak()
= Choosing a node

Use a small fixed $0<theta<1/10$, to be
chosen later. Subdivide a square of side one
containing all the $alpha_i$ by dyadic grids
of sides
$
 l_j=2^(-floor(j theta log_2 n)),
       quad 0<=j<=j_* =ceil(Gamma/theta).
$
Assign points on edges consistently down the
tree and keep only occupied squares. Write
$
                     T_j=n^beta/ell^(2+10j).
$
At the last level the side is at most $2 r_0$
so each square has only one point.

For each node at level $j$ consider the number
of its distinct labels visited to radius $r$.
If this reaches $ceil(T_0)$ at the root, there
is an internal node at some $j$ reaching
$ceil(T_j)$, none of whose children reaches
$ceil(T_(j+1))$. Indeed descend while possible,
using that even the last threshold tends to
infinity. There are only $O(n)$ nodes. We
will bound this event at a fixed node with
error $o(n^(-M-1))$.

For this node put $a=l_j$, $a'=l_(j+1)$.
Use
$
 a>=r_0, quad n^(-theta)/2<=a'/a<=2 n^(-theta).
$
On completing the trial and annulus of the
$floor(T_j/2)$th distinct label from this
node make a selection of all these labels.
If a child already has too many, discard this
history from consideration. All selections
here can be made from the planar records,
with deterministic tie breaking.

#pagebreak()
= The test circles

Let $w$ be the center of the last trial disk
at selection. Put $delta=a'/100$.
Any disk of radius $3a'$ meets only a bounded
number of children. Thus at most $C T_(j+1)$
selected points can lie in such a disk.
Discard the selected points within $4delta$
of $w$, leaving at least $T_j/3$.

Choose any fixed number $b$ of test circles
about $w$, with increasing radii in
$[delta,2delta]$ and mutual gaps at least
$delta/(3b)$, all at distance at least $8r$
from every $alpha_i$. This is possible since
$
                n r=r_0 n^(-1/2)=o(delta).
$
Take first hits after selection. The event
under study forces all these hits. Indeed
at selection $abs(t-w)<=4r$ and reaching
the node threshold with the child bounds
requires visiting a new label outside the
disk of radius $4delta$. No trial or annulus
can cross a test circle. In the free law,
the conditional density at each hit against
normalized circle length given the past
through the preceding hit, or through
selection at the first step, is bounded by
$C(b)$ as on AB page thirteen.

At each test hit $abs(D_i)>=c r$ for all
labels. For *retained* labels use
$
         hat(P)_i=P_i/a, quad hat(D)_i=D_i/a .
$
There we have
$
       c n^(-theta)<=abs(hat(P)_i)<=C, quad
       abs(hat(D)_i-hat(P)_i)<=C n^(-3).                    quad (4)
$
Use $4delta<abs(alpha_i-w)<=sqrt(2) a$
and the bounds for $F_i$.

#pagebreak()
= Precision at a hit

Put
$
 x=sum_l q_l/v_l^3, quad Y=sum_l q_l b_l/v_l^3, \
 X=sum_l q_l norm(b_l)^2/v_l^3, quad U=sum_l q_l/v_l, \
 cal(B)=s U^2 .
$
By the proof of AB page fourteen at the hits
there is $lambda$ with
$
 abs(x-lambda s)+norm(Y-lambda z)<=C exp(-n^(A+2)), \
          abs(lambda)+abs(X)<= n^(4E).                       quad (5)
$
Indeed $abs(v_i)>=c sqrt(epsilon r)$ there.
Outside probability $o(n^(-M-1))$ in the
original law, throughout the motion
$
        abs(cal(B)-cal(B)_0)<=exp(-n^(A+2)/2),               quad (6)
$
using subscript zero at launch. For this
same martingale estimate as AB, all except
possibly one $D_i$ have inverse polynomial
lower bounds at any point by (2), and the
remaining $abs(q_i/v_i^3)$ is polynomially
bounded by (1) as there.

Write the signs at a hit as $y_i=sigma_i sqrt(D_i)$
by using fixed roots of $P_i$ there and their
nearby continuations. The comparison (9) of
AB, with the change on page five here, applies
to necessary conditions on the signs for (5),
(6) at a chosen hit. In the free law, condition
on the exterior data of AB page fifteen,
leaving the trials random. At that hit the
signs on the retained labels are independent
with both probabilities at least $c>0$,
also given the other signs. Our choice of
hit will depend only on the selection and
the angular points of tests up to that hit.

#pagebreak()
= Two types of selection

Fix large constants $D_0,D_1$ in the order
specified below. As on AB page fifteen
we have one of two cases for the retained
labels.

+ We can choose $k_0=ceil(D_0 ell)$ magnitudes
  decreasing by a factor at least $n^(D_1)$
  at each step.
+ We can keep at least $T_j/ell^3$ labels in
  one dyadic range $q<=abs(q_i)<=2q$.

Indeed if a greedy choice gives too few
drops, the magnitudes lie in $O(ell^2)$
dyadic intervals. These choices are made
at selection, before any test hits.

In the separated case use the first test
circle. We give details of the changes to AB
pages thirty-three to thirty-seven. Use
$
     s=1+2rho^2 t+rho^4 h, quad
     h=(s-1-2rho^2 t)/rho^4, quad tau_0=exp(-n^(A+1)).
$
For $abs(s)>=tau_0$ take dyadic bands
$s=tau mu$ starting at $tau=tau_0$ with
$1<=abs(mu)<=2$. There are $O(n^(A+1))$
bands. For the remaining values take the
innermost band $s=tau_0 mu$ with $abs(mu)<1$.

Use $V=sqrt(mu) U$ above the innermost
band and $V=U$ on that band. The value and
gradient tests of AB (28) in $rho,mu$ hold
unchanged by (5), (6). In particular
$U=s(X-lambda)+O(norm(H))$, and at fixed $s$
the $rho$ derivative is $O(norm(H))$.
This needs no lower bound on $abs(s)$.

#pagebreak()
= The separated magnitudes

Use analytic bidisks of radius $n^(-4E)$ in
$rho,mu$ centered on allowed points, keeping
$t$ fixed. The formula for $h$ on page nine
has bounded derivatives. Thus the change
of $D_i$ is $O(n^(-3E))$, much smaller than
$r$. The roots by proximity to the model
are available throughout the bidisk.
A selected summand in $V$ has modulus between
$
             c omega_i quad "and" quad C n^(theta/2) omega_i,
      quad omega_i=abs(q_i)/sqrt(epsilon a)
$
by (4). On the half bidisk its derivatives
are at most $n^(5E) omega_i$ by Cauchy.

Use the nested count of AB pages twenty-nine
to thirty-two. In the proof on AB pages
thirty-five to thirty-seven take the same
$D=ceil(n^(A+2))$ and $H_0=n^(P_0)$ with
$P_0$ sufficiently large there, increasing
the chart and separation exponents to
$
                C_5=D_1=100(P_0+E+10).
$
Thus on rescaling to radius $n^(-C_5)$
the scaled derivatives for labels of
size $omega_i<=b'$ cost at most $b'/H_0^10$
even after summing, and the largest
differing size dominates all later terms.
Taylor and generic quadratic errors are
still negligible compared with the smallest
size times $H_0^(-10)$. This verifies the
same forest hypotheses and gives at most
$n^C$ successful sign lists, with exponent
fixed before choosing $D_0$. Take $D_0$
large enough that $n^C (1-c)^(k_0)=o(n^(-M-1))$.
All subsequent work concerns the dyadic case.

#pagebreak()
= Two column systems

For $abs(s)>=tau_0$ combine (5), (6) and
$U=s(X-lambda)+O(norm(H))$ to obtain
$
   abs(X-lambda-v_0/(tau mu^(3/2)))
                     <=exp(-n^(A+1)/2), quad v_0^2=cal(B)_0/tau .
                                                               quad (7)
$
Here use either local root of $mu$ and
one of the two choices of $v_0$. Indeed
$sqrt(mu) U$ has square $cal(B)/tau$, so
one difference is bounded by the square
root of the error in that square. Even after
division by $abs(s)>=tau_0$ this suffices
for (7), since (6) has exponent $A+2$.

Thus test the vector $(x,Y,X)$ against
$
      (lambda s,lambda z,lambda+v_0/(tau mu^(3/2))).
$
Call this the first system. On the innermost
band we use only $(x,Y)$ against $(lambda s,
lambda z)$ and call this the second system.

For both systems multiply by
$
                  rho^3 (epsilon a)^(3/2)/q
$
with $q$ from the dyadic range. For each
label $i>=2$ the resulting column before
multiplication by $sigma_i$ is
$
     M_i=gamma_i hat(D)_i^(-3/2) A_i, quad
     gamma_i=q_i norm(c_i)/q, \
     A_i=(norm(c_i)^2,c_i,1)
          quad "or" quad (norm(c_i)^2,c_i),                   quad (8)
$
respectively. Use $v_i=rho sqrt(epsilon)
y_i/norm(c_i)$ to check this formula. We
use $hat(D)_i=D_i/a$ also for the other
labels contributing to the sum.

#pagebreak()
= The rank needed

In the first system any four rows $A_i$
have least singular value at least $n^(-C_0)$.
In the second any three do. Indeed the
first rows are the transposed site columns
times $norm(c_i)^2>=1$. In the second case
append the column $(0,0,1)$ to the three
site columns. Minimizing over its coefficient
proves the same bound for the projection
away from this column.

Write $l=4$ or $3$ respectively. In each
block of the chosen labels we will use the
first $l$ labels to find a set of $l$ column
indices with absolute determinant at least
$
                            c n^(-l C_0) .                   quad (9)
$
This follows by Cauchy-Binet. The corresponding
square matrix has least singular value at
least $c' n^(-l C_0)$ by the bounded entries.
There are only a bounded number of choices of
indices in either system.

Our signs give $2l$ real tests using these
indices. We have at most $2l-2$ real unknowns
since in the second case we can freeze $s=0$.
Indeed for $abs(s)<tau_0$ this changes $h$
by $O(tau_0)$ and the unscaled data and
target by at most $n^C tau_0$, keeping $rho$
and $lambda$ fixed. Use the test hit bounds
on $D_i$ on the segment to zero, and (5).
Even after scaling by up to $exp(C n^A)$
this will be negligible.

#pagebreak()
= Rescaling the real rows

Set
$
 J=ceil(1000(A+M+C_0+E+10)), quad
 D=binom(2J+5,3), \
                  m=ceil(200 (J+5) D/beta), quad K=(Gamma+5)J.
$
Here $D$ now denotes the number
of monomials in three variables of degree
at most $2J+2$. We will need blocks of
$m$ labels each. For the labels in the
dyadic range on page nine form the real row
$u_i$ of these monomials at $a_i$.

Take a fixed sufficiently small $p_*>0$
depending on $D,m$. We will restrict the
dyadic set to a subset $S$ of at least
a fixed fraction of its size. The subset
will admit the following representation
with some $1<=k'<=D$.
$
 u_i=tilde(y)_i B_*+tilde(e)_i, quad
 norm(tilde(y)_i)+norm(B_*)<=C, quad norm(tilde(e)_i)<=C n^(-K).
                                                               quad (10)
$
Here $tilde(y)_i$ is a real row of length $k'$,
and $B_*$ is a common real $k'$ by $D$
matrix. The tilde distinguishes this row
from the scalar $y_i$ used for a root.
We require
$
 card {i in S: abs(tilde(y)_i dot x')<= n^(-theta)}
                 <p_* card S, quad norm(x')=1,               quad (11)
$
with $x'$ real of length $k'$.

The constants $D,m$ precede the choice of
$theta$. The retained fraction can depend
on $theta$ and $p_*$. We will use (11)
only for choosing finitely many rows at
a time. No uniform slab bound on the
original sites is assumed.

#pagebreak()
= A maximum determinant basis

Put $h_*=n^(-K-2)$. Starting with the
whole dyadic set, on the current subset take
a square matrix $B$ of maximum absolute
determinant formed from its rows $u_i$
and the $D$ coordinate rows scaled by $h_*$.
Thus $h_*^D<=abs(det B)<=C$.
Use a singular value decomposition
$
                        B=O Sigma V^t
$
with orthogonal factors and decreasing
singular values. The rows $u_i B^(-1) O$
have norm at most $sqrt(D)$, by replacing
one row in the determinant.

Keep the first $k'$ directions with singular
values at least $n^(-K)$. At least one is
kept since the constant monomial is one.
Take $tilde(y)_i$ to be the restriction of
$u_i B^(-1) O$ to these directions, and
$B_*$ the corresponding rows of $Sigma V^t$.
This gives (10).

If (11) fails, restrict to the labels in
a witnessing slab and take a new maximizing
matrix. Its determinant is at most
$C n^(-theta) abs(det B)$. Indeed multiply
its rows by $B^(-1) O$ on the right. Their
norms are at most $sqrt(D)$ and their
projections on the slab normal padded by
zeros are at most $n^(-theta)$. For the
added coordinate rows use the inverse
singular values in the kept directions and
$h_* n^K=n^(-2)$.

Thus at most $C D K/theta$ restrictions can
occur before contradicting the determinant
lower bound. This proves (10), (11) with
a fixed retained fraction.

#pagebreak()
= Choosing separated blocks

Choose $ceil(n^(beta/2))$ disjoint blocks
of $m$ labels in $S$. Within each require
$
 abs(alpha_i-alpha_l)>=a', quad
 abs(det (tilde(y)_i)_(i in I))>=n^(-k' theta)
                          quad (card I=k').                  quad (12)
$
The gap is for distinct labels. To choose
the next row, for every subset of fewer
than $k'$ earlier rows in this block take a
unit normal to the subset and avoid the
slab of (11). There are at most $2^m$
tests, so choose $2^m p_*<1/4$. Distances
to earlier spans then prove the determinant
claim.

The forbidden disks about the earlier zeros
meet only $O(m)$ children of our node.
By selection they exclude $O(m T_(j+1))$
labels, while
$
                        card S>=c T_j/ell^3 .
$
All previously used labels cost at most
$m ceil(n^(beta/2))=o(card S)$. This proves
the availability assertions, since $j_*$
is fixed. All choices precede the test hits.

On one such block put $d=2k'$ and form the
$m$ by $d$ real matrix $W$ using real and
imaginary parts of the rows
$
                       gamma_i hat(P)_i^(-J-3/2) tilde(y)_i.      quad (13)
$
Here $1/2<=abs(gamma_i)<=4$, and either
root choice works. The estimates below are
unchanged by a reflection of any coordinate
in $RR^m$ from changing a row sign.

#pagebreak()
= Normalized angular factors

On one test circle use
$
   T=(t-w)/a, quad tilde(alpha)_i=(alpha_i-w)/a, quad
   T=r_* z', quad abs(z')=1,
$
where $delta/a<=r_*<=2delta/a$. As functions
of $T$ the factors are
$
              hat(P)_i=(T-tilde(alpha)_i) F_(i)(w+a T).                 quad (14)
$
The $tilde(alpha)_i$ have modulus at most $sqrt(2)$
and at least $2r_*$. Their mutual gaps are
at least $a'/a$ in the block. The $F_i$
are affine, uniformly bounded and separated
from zero on the fixed enlargement from AB.
In particular the first zeros of (14) are
simple, since $w+a tilde(alpha)_i=alpha_i$.

For the uniform estimates allow the common
scale $a$ to go down to zero, keeping the
normalized positions $tilde(alpha)_i$ in the data
and the equations $w+a tilde(alpha)_i=alpha_i$.
At $a>0$ all the original zeros of (14)
across the block are distinct by (12) and
the formula for the two roots on page two.
At $a=0$ the polynomials become linear with
the indicated distinct first zeros. They
all have their zeros exterior to the test
circle, with $abs(z')>=2$.

Reflect the polynomials in the unit circle
of $z'$ by conjugation after substitution
of $1/overline(z')$. The reflected zeros
are all distinct and interior, with
$abs(z')<=1/2$. A pole at the origin does
not affect loops about these zeros.

#pagebreak()
= Bounds for the maximal minors

Fix
$
                 kappa=beta/(10^4 m^2).
$
For sufficiently small fixed $theta$ all
entries of $W$, and all its maximal minors
$p_I$ and their vector norm, are at most
$n^kappa$ in absolute value at the hits.
This follows from (4), (10). On every
fixed short arc of $z'$ with analytic
choices the minors satisfy
$
        sup abs(sum_I c_I p_I)>= n^(-kappa),
                       quad sum_I c_I^2=1                   quad (15)
$
for large $n$, with real coefficients. We
use only finitely many such arcs.

Indeed as on AB page seventeen one passes
by a complex column operation to the original
and reflected powers times the real rows in
(13). Each split of a set of $d$ rows into
two groups of $k'$ contributes a nonzero term
by (12). Its character under looping around
one original and one reflected zero of each
row separately identifies both groups. The
minors are independent, also at $a=0$.

For a quantitative bound use AB page eighteen.
Impose a common lower bound $tau_*$ on $r_*$,
the normalized gaps and the real determinants
in (12), with the remaining closed
bounds on the real rows and factors from
(10), (13), and constraints of page sixteen,
including $0<=a<=1$. Use the fixed
closed site ball, and $abs(w-1/4)<=1/100$
and $r_*<=1/50$. This is a compact
semialgebraic family. On a closed subarc of
positive length the positive minimum of the
supremum is at least $c tau_*^C$ by
one-variable semialgebraic growth.

#pagebreak()
= The order of the constants

To apply this bound we may take
$tau_*=n^(-(D+1)theta)$ by (12) and page
seven. This proves (15) after decreasing
$theta$. The same choice can be made on
a finite covering by sufficiently short
arcs as in AB pages twenty and twenty-one.
Indeed fix these first in the parameter
$z'$, so their rational parameter intervals
allow enlargement by $3^m$ and the further
fixed disk enlargement of AB page eighteen.
Uniform analyticity on those disks follows
from page sixteen. The roots on a short arc
can be chosen semialgebraically as there.
There are only finitely many choices of
$k'$ between one and $D$.

Moreover every fixed bounded degree polynomial
in the minors has the goodness estimate AB
(15) on the enlarged intervals. This is
the bounded valence proof on AB pages
eighteen and nineteen. The number and degrees
of the radicals and rational factors after
parametrization are bounded in terms of
$J,m$ alone.

In particular no exponent used in choosing
$theta$ depends on the number of spatial
scales, the retained fraction in the slab
argument or the number of test hits. We
take $theta$ sufficiently small also for
$
                (J+3) theta < 1/4 .
$
All such choices are made before choosing
$b$ on page seven or fixing the large-$n$
thresholds. The constants in assertions
with $o(1)$ may use the resulting finite
number of scales.

#pagebreak()
= Lattice separation

On one block at all but $O(n^(-c))$ of
the test circle in normalized length we have
$
 &"least singular value of " W >= n^(-1), \
 &dist(l,"col" W)>=n^(-beta/8)
       quad (l in ZZ^m, 0<norm(l)<=n^(J+1)).                quad (16)
$
The first assertion follows from (15) on
one minor and its goodness estimate since
the other singular values are at most
$C n^kappa$. For the second apply the
quantitative nondivergence theorem of #km
as stated on AB page twenty.

Use the column wedge $w_*$, $N_*=norm(w_*)^2$,
and the projection $Pi$ onto the column space
at full rank. As in AB (17) take
$
 T_*=n^(beta/16)(N_* I_m-N_* Pi)
                + n^(-J-2) N_* Pi + n^(-J-3) I_m .
$
Use the contraction formula at rank loss,
so the entries of $T_*$ are polynomial in
the minors and the map remains positive
definite. All the primitive wedge norms are
good on the required intervals by page
eighteen here.

For the lower bounds take a unit simple
wedge $g_*$ of order $h$ between one and $m$.
For $h<=m-d$ use $g_* wedge w_*$. For
$h>m-d$ contract a unit complementary
wedge of order $m-h$ into $w_*$. In either
case a coordinate has a coefficient of
size at least $c(m)$ on one minor, by taking
indices disjoint from a largest coordinate,
or containing one, as on AB pages
twenty-one and twenty-two.

#pagebreak()
= Lower bounds and good hits

By (15) some point in the arc gives norm
at least $c n^(-kappa)$ in that calculation.
There $N_*>=c n^(-2 kappa)$ and the relevant
component of $g_*$ has norm at least
$c n^(-2 kappa)$, by dividing by $norm(w_*)$.
This is the component with $min(h,m-d)$
directions in the orthogonal complement
of the column space, by the same volume
identities as AB page twenty-two.

Thus the transformed wedge norm is at least
$
  c n^((beta/16) min(h,m-d)
      -(J+2) max(0,h-m+d)-2(m+1) kappa).
$
It tends to infinity by the choices of
$m,kappa$ since $d<=2D$. Integer basis
wedges have norm at least one, and replacing
Euclidean by maximum coordinate norm only
costs a fixed factor. Apply AB page twenty
with threshold $n^(-beta/32)$. A violation
of the distance bound at full rank would give
$
  norm(T_* l)<= C n^(2kappa)
                      (n^(-beta/16)+n^(-1)) < n^(-beta/32)
$
for large $n$, proving (16).

Use the first hit where at least half of the
chosen blocks satisfy (16). As on AB page
twenty-three, the conditional chance of a
bad majority at each test, given the history
through the preceding hit, is at most
$C(b) n^(-c)$ by page seven and Markov's
inequality. Choose $b$ so the chance of
failure at every test after selection is
$o(n^(-M-1))$. The exponent $c$ was obtained
independently of $b$.

#pagebreak()
= Frequencies on the selected coordinates

Freeze the good hit and exterior data. For
each system separately keep at least a fixed
fraction of the good blocks using one common
set of indices in (9), by pigeonhole. Use
these $l$ complex coordinates and condition
also on all signs outside the kept blocks.
There remain at least $c n^(beta/2)$ blocks
with independent signs as on page eight.

Take a fixed admissible parameter point
$rho,mu,lambda$, or $rho,lambda$ with $s=0$
in the second case. In that case allow the
change from freezing in (4), (8), with $h$
increased in modulus by at most $C tau_0$.
For a real vector $xi$ of length $2l$
pair it with the projected columns $M_i$
using real coordinates. In one block we have
$
     (xi dot M_i)_i=W b_*+O(n^(-2J) norm(xi)),             quad (17)
$
with
$
        norm(b_*)>= n^(-4C_0-2) norm(xi).
$
We verify both estimates since the monomial
rows have changed coordinates.

Write the pairing as a real part using
complex coefficients $zeta$ of norm $norm(xi)$.
Expand $hat(D)_i^(-3/2)$ on $hat(P)_i$ to
order $J$ as on AB page twenty-five. By (4)
the relative perturbation is $O(n^(-3+theta))$.
After taking out the power
$hat(P)_i^(-J-3/2)$, the polynomial left
in the monomials has degree at most $2J+2$.
Its value at $a_i$ is
$
 hat(P)_i^J (zeta dot A_i) (1+O(n^(-3+theta))),
$
using the chosen coordinates of $A_i$.

#pagebreak()
= Truncation and distance

Because the normalized angular factors cost
$1/a$ in their coefficients, the complex
coefficient vector of the polynomial has
norm at most
$
                  C n^(Gamma J) norm(xi).
$
Indeed there are $J$ factors from $hat(P)_i$
or $hat(D)_i-hat(P)_i$, with uniformly bounded
coefficients before dividing by $a$.

Use (10) on the polynomial evaluations. With
$K=(Gamma+5)J$ on page thirteen, the discarded
part costs at most
$C n^(-5J) norm(xi)$ before the angular
power. Applying $B_*$ to the coefficient
vector and taking the real coefficients
on the two sets of columns of $W$ gives
$b_*$. The discarded part with the angular
power and the Taylor error together are
$O(n^(-2J) norm(xi))$.

For the lower bound in (17), on at least
one of the $l$ rows used in (9) the polynomial
has absolute value at least
$
                 c n^(-J theta-l C_0) norm(xi)
$
by the singular value estimate and (4).
After discarding the small error, the row
$tilde(y)_i$ has bounded norm, which proves the
lower bound for $b_*$. This step uses the
complex polynomial value before taking
its real part.

#pagebreak()
= A small ball in either system

Put $H_*=4C_0+5$. For
$n^(H_*)<=norm(xi)<=n^J$, equations (16),
(17) give
$
   dist((xi dot M_i)_i,ZZ^m)>=n^(-beta/8)/2
$
in each kept block. Indeed the bound for
$b_*$ and the least singular value exclude
the zero vector. A closer integer point
would have norm at most $n^(J+1)$, using
(4) in (8). The error in (17) is negligible.

Write $S_*$ for the signed sum of these
projected columns over the kept blocks.
The characteristic function with phase
$pi xi dot S_*$ has modulus at most
$
           exp(-c n^(beta/2) n^(-beta/4))
$
on this frequency range by independence
and the sign probability bounds. The Fourier
smoothing of AB page twenty-six now gives
for every fixed $C'$,
$
    sup_y pr[norm(S_*-y)<=C' n^(-J)]
                   <= C n^(-2 l (J-H_*)).                  quad (18)
$
Indeed the low frequencies have volume
$O(n^(2 l H_*))$ and the exponential estimate
absorbs every fixed power. These assertions
are uniform for the indicated parameter
values.

The necessary test is
$
                   norm(S_*+Psi)<=C n^(-J),                 quad (19)
$
where $Psi$ uses all other columns, including
label one, and the subtracted target from
page eleven, with the same scaling and
projection. This follows from (5), (7) and
the freezing estimate on page twelve.

#pagebreak()
= The price of varying the parameters

Use the same bands as on page nine, including
both choices in (7). Cover the allowed points
in $rho,mu$ by concentric halves of bidisks
of radius $n^(-4E)$ about allowed points,
as on page ten. For the innermost band use
only $rho$ with $s=0$ after freezing, allowing
$abs(h)<=C n^(-2E)$ at the centers. At most
$n^(16E+1)$ charts suffice per band. Use
$abs(lambda)<=n^(4E)$ throughout.

On each enlarged chart the $D_i$ stay away
from zero by at least $c r$. In a kept block
$abs(hat(D)_i)>=c n^(-theta)$ throughout,
and the $M_i$ have Lipschitz constants at
most $n^(3E)$ by differentiation of (8).
Indeed the first derivatives of $D_i$ are
$O(n^E)$ there before dividing by $a>=r_0$.
The signs are fixed by the model at $t$.
All these estimates also apply with $s$
frozen to zero.

On each half chart approximate $Psi$ by a
polynomial in the $2l-2$ real parameters
to error $n^(-J)$ and degree at most
$n^(A+2)$. The bound on the enlarged chart
is $exp(C n^(A+1))$ by the charge bound,
the lower bound for $tau$ in (7), and
$abs(cal(B)_0)<=n^C$. Use the holomorphic
Taylor approximation as on AB page
twenty-seven, keeping the affine dependence
on $lambda$. In (7) choose the local root on
the bidisk about the center, allowing
both signs of $v_0$.

#pagebreak()
= Counting records

In (19) we only need approximated $Psi$
values in the cube of radius $n^2$, by (4)
and the bound on the free signs' columns.
Record their real entries and all parameters
at mesh $n^(-J-5E)$. There are at most
$n^(J+10E)$ threshold tests. The polynomial
sign bound on AB page twenty-eight gives
at most
$
            n^((2l-2)(J+10E+A+3))
$
joint records per chart. Choose a sample
parameter point per occupied record before
revealing the free signs. Variation in (19)
within that record costs $O(n^(-J))$, using
the Lipschitz bound for at most $n$ terms.

Thus by (18), with the chart and band counts
and both choices in (7), a probability bound
for each system is $C n^p$ where
$
 p=&(2l-2)(J+10E+A+3) +16E+1 \
     &+A+1 - 2l(J-H_*).
$
For $l=3,4$ this is less than $-M-2$ by
the choice of $J$. We have accounted also
for choosing parameters in response to
the signs.

Combining the estimate on each system with
page twenty and the separated case on page
ten gives error $o(n^(-M-1))$ per node in
the free comparison. Applying the bounded
law ratio on page five, summing over the
nodes, and allowing (6) and the trial tail
gives $o(n^(-M))$ in the original motion.
Pages four and six conclude the proof.

#pagebreak()
= Scope

The proof uses the geometry in three ways.

+ The gap (2) and the precision in (1)
  give disjoint trials and permit circles
  missing all trial disks. The scale argument
  only needs enough distinct visits to
  force travel beyond the selected cluster.
+ The original angular factors have two
  separated sets of roots, with a distinct
  first root at every label. Their reflected
  powers supply the other independent sign
  characters used for the minors.
+ The margin on the lifted real columns
  gives the frequency lower bound after
  the coordinate change. The charge cutoff
  keeps the polynomial approximation degree
  under control even when the potential
  is used as one of the equations.

Thus the estimate allows arbitrary clustering
consistent with the gap inside the prescribed
site ball. The sampling examples of AB pages
thirty-eight to forty-three supply arrays
also satisfying the four-column condition
for a sufficiently large fixed $C_0$ at
$E=5$, $Gamma=2$.

A necessary next step for using this argument
without the chart assumptions would be to
handle closely spaced or coincident angular
roots whose separation is below the modeling
error, or to find regions avoiding that
problem. The comparison of the trial laws
uses the angular gap directly.
