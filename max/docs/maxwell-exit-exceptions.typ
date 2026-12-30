#set document(title: "Where can one packet carry a large Coulomb exit probability?")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.9pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let gl = link("maxwell-green-levels.typ")[Green level construction]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let ma = link("maxwell-model-area.typ")[model area estimate]
#let sh = link("maxwell-active-shells.typ")[active shell estimates]
#let ap = link("maxwell-active-pivot.typ")[pivot estimate]
#let dr = link("maxwell-directional-ratios.typ")[directional estimates]

= Where a packet can have large mass

Suppose $n$ signed Coulomb charges in three
dimensions with inverse polynomial margins on
four site columns have $N$ real equilibria. On
the complex curve of the #pa take a high
superlevel of the sum of their Green functions.
From a point there, follow harmonic measure to
a lower level. A packet prescribes one open
half-plane for each square root.

*Result.* If $N$ is exponentially large, there
is a high component of inverse polynomial
diameter on which no single packet can carry
more than
$
                           n^C/N
$
of the exit probability to the outer boundary,
except in balls of arbitrarily small fixed
inverse polynomial total radii. Even allowing
$N^(-1/2)$ mass, the exceptional radii sum to
at most $exp(-N^(1/3))$ for large $n$.

The packet may depend on the point. In
particular a sign test for a single launch
need not persist on any neighborhood. No
regularity of the choice of test is required.
We obtain simultaneous exceptional sets for
all bounded holomorphic observables, and an
estimate at general log site margin $L$.

The proof sweeps each physical mark to the
first place where the packet becomes likely.
The estimate applies also to launches with
arbitrary complex positions and signs. All
statements here are on paper.

#pagebreak()
= Setup

Let $n>=4$, $L>=ell=log(n+2)$. Use real sites
$p_i$ of norm at most one in three dimensions.
Assume least singular value at least $e^(-L)$
for every four distinct columns among
$
                (1,p_i,norm(p_i)^2), quad (0,0,1).
$
Use nonzero real or complex strengths with
$abs(q_1)=max_i abs(q_i)=1$ and write $D_i=-log abs(q_i)$.
Count distinct off-site real zeros of
$
                   sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
As in the #gc write $b_i=p_i-p_1$, $z in CC^3$,
$u=z dot z$, and
$
    v_i^2=G_i=1-2b_i dot z+norm(b_i)^2 u!=0, quad v_1=1, \
 A_i=frac(q_i (z-u b_i),v_i^3), quad
              H=sum_i (A_i,A_i times b_i) .
$
Use bilinear products and Hermitian norms.
Work on the normalization of the polar curve
of the #pa, using two fixed rows on $H$.
Take $Omega={norm(H)<r}$ for regular $1<r<2$.
Mark one point $P$ per equilibrium, using the
positive roots and $z=(x-p_1)/norm(x-p_1)^2$.
Let $N$ count the marks.

Write $G_V (P,Q)$ for the positive Green
function in a region $V$, with logarithmic
singularity of unit weight, zero between
components. Put
$
                    g=sum_P G_Omega (P,dot).
$

#pagebreak()
= Two levels

For $F>=0$ take
$
             V=Omega, quad {g>F}, quad "or" quad
                      {norm(H)<r e^(-F)}
$
inside $Omega$, using regular boundary levels.
Use $omega_Q$ for harmonic measure in $V$.
We use two estimates for any packet $Pi$ and
any $Q in V$, with $C$ an absolute constant
allowed to increase,
$
     sum_P omega_P (Pi)<=(1+F)e^(C L), \
         sum_P G_V (P,Q)>=g(Q)-F .                         quad (1)
$
The first is (5) in the #gc, prescribing open
half-planes through zero for each $v_i$ on
$partial V$. For the second use
$
                  g<=log frac(r,norm(H))
$
on $Omega$ from the same source. Thus $g<=F$
at the boundary of $V$ and comparison gives
(1) since the singularities cancel. In
particular ${g>=F'} subset V$ whenever $F'>F$.

For simultaneous control put
$
 d(Q,R)=frac(1,2) sup_f abs(f(Q)-f(R))
$
over holomorphic scalar functions on $V$
bounded in modulus by one, allowing different
functions on different components. This is
a pseudometric of diameter at most one.
It is continuous in local coordinates by
Cauchy estimates. For example if $Phi$ is a
holomorphic vector of norm at most $M$ then
$
               norm(Phi(Q)-Phi(R))<=2M d(Q,R)              quad (2)
$
by taking a linear functional. The constant
does not depend on the number of coordinates.

#pagebreak()
= The exceptional balls

Fix $F'>F$ and $0<p<=1$. Consider every
$Q in {g>=F'}$ for which *some* packet has
$omega_Q (Pi)>=p$. Write
$
             T=frac(p (F'-F),(1+F)e^(C L)) .               quad (3)
$
Here and in (4) take $C$ sufficiently large
and absolute.

*Theorem 1.* For every $a>0$ these points
are covered by countably many open $d$ balls
of radii $r_j$ with
$
                 sum_j r_j^a <= 2^n 5^a exp(2-a T).          quad (4)
$
One may include half-open packets, with one
of the two bounding rays included and the
other excluded. In particular for $a=1$ we
can cover their projections in any one
bounded holomorphic vector by balls with sum
of radii at most
$
                      C 2^n M exp(-T)                       quad (5)
$
using (2). The same centers upstairs work
for every such vector. Every real function
of the vector of Lipschitz constant one takes
values there in intervals of total length at
most twice this last bound.

The estimate can be applied to a list of
$m$ packets of total probability at least
$h>0$ by taking $p=h/m$. The list, the means
of selecting the packets and the reason for
the probability bound can all vary arbitrarily
with $Q$. The only role of the list here is
to certify that one packet has mass at least
$p$.

#pagebreak()
= Sweeping to a probability threshold

We prove the estimate first for one fixed
boundary event $E$ in $V$ with
$
          theta(Q)=omega_Q (E), quad sum_P theta(P)<=K ,
$
where $K>0$. Here and below boundary events
are Borel. Take $0<lambda<=1$. Starting at
each mark stop at the first point in $V$
with $theta>=lambda/2$ or at exit. Stop at
once for marks already reaching the threshold.
Let $mu$ be the sum of the resulting measures
on $V$, discarding the part at exit. Then
$
                         mu(V)<=2K/lambda                   quad (6)
$
by optional stopping for the bounded harmonic
function $theta$. One can use exhaustion by
compact subdomains, keeping only the hits
before leaving each subdomain. Motion here
is Brownian for any smooth conformal metric.

For *every* $Q$ with $theta(Q)>=lambda$,
$
              sum_P G_V (P,Q)=integral_V G_V (R,Q) dif mu(R).
                                                               quad (7)
$
Indeed for each mark below threshold the
function of the first variable on the left is
harmonic and bounded up to the stop. A whole
neighborhood of $Q$ has $theta>lambda/2$, and
the Green function is continuous to the
boundary away from the pole, with value zero
there. Optional stopping gives the identity,
including the discarded exits. For a mark
at threshold or above retain its own point,
also when the value there is infinite.

This measure is independent of which $Q$ in
the high probability set is being tested.

#pagebreak()
= A single logarithmic potential

For every $R,Q in V$ we have
$
                   G_V (R,Q)<=log frac(1,d(R,Q)) .          quad (8)
$
Indeed for any $f$ as on page three compare
with $log(2/abs(f(R)-f(Q)))$ as a function
of $R$. It is nonnegative, superharmonic
and has at least the required singularity
at $Q$, with the constant case immediate.
Use infinity at zero distance. Taking the
infimum gives (8).

Assume $mu(V)>0$ and put $nu=mu/mu(V)$.
Then every $Q$ with $g(Q)>=F'$ and
$theta(Q)>=lambda$ satisfies
$
     integral_V log frac(1,d(R,Q)) dif nu(R)
                 >=frac(lambda (F'-F),2K)=t .               quad (9)
$
This follows from (1), (6), (7) and (8).
With zero mass the set is empty by (1)
and (7).

Put $r_0=exp(2/a-t)$. If $r_0<=1$, at each
such point there is a $0<s<=r_0$ with
$
                     nu(B_d (Q,s))>(s/r_0)^a .
$
Otherwise the integral of
$nu(B_d (Q,s)) dif s/s$ from zero to one
would be at most
$
        integral_0^(r_0) (s/r_0)^a frac(dif s,s)
                    +log(1/r_0)= t-1/a,
$
contrary to (9) by the layer formula. When
$r_0>1$ a single ball of radius $r_0$ suffices.

#pagebreak()
= Selecting balls and signs

From these balls for $r_0<=1$ choose a
disjoint subcollection with the fivefold
enlargements covering the set. For instance
work in successive half-open dyadic ranges
descending from $r_0$. In each choose a
maximal disjoint family also disjoint from
earlier choices. This takes finitely many
choices at each size by the mass lower bound.
Every omitted ball meets a chosen one of
at least half its radius. The triangle
inequality suffices even in a pseudometric.
Thus for the one event
$
                 sum_j r_j^a<=5^a exp(2-a t)                 quad (10)
$
by summing the masses of the disjoint balls.

To apply this just $2^n$ events suffice.
Fix the half-open right half-plane including
the positive imaginary ray. Use this or its
negative at each label. Each resulting event
obeys the first bound of (1) as well, since
one can rotate open half-planes by a common
positive angle tending to zero and take
bounded limits of the indicators.

For any one other packet the number of these
events meeting it on $partial V$ is at most
$n^C$. To see this, at label $i$ partition
the directions of $G_i$ by the squared
bounding rays of its two cuts, the packet
cut and the fixed cut. Keep the dividing
rays as separate cells. On each cell at
most one of the two fixed signs is possible
for roots belonging to the packet. This
holds on an arc by continuous choice in
the packet, and on a dividing ray by the
individual convention on that ray.

#pagebreak()
= Arbitrary packets

Only $n^C$ joint cells from page seven are
possible. Indeed the $G_i$ are fixed affine
forms of the four complex coordinates $(z,u)$.
Use signs, including zeros, of real affine
forms testing both lines and half-rays at
each label. There are $O(n)$ such forms in
eight real dimensions. The number of cells
is polynomial by the elementary hyperplane
argument on page two of the #gl. Equivalently,
choose at most eight independent equalities
defining each flat, then use the open cell
bound on that flat by inserting hyperplanes
successively. Each insertion adds at most
the number of cells on the new hyperplane.

If any packet has probability at least $p$,
one of the $2^n$ fixed events has probability
at least $lambda=p/n^C$. Apply (10) to each
fixed event with $K=(1+F)e^(C L)$ from (1).
Taking a sufficiently large constant in (3)
ensures $t>=T$, since $ell<=L$. This proves
Theorem 1.

The reduction to fixed events is only to
make the conclusion simultaneous for arbitrary
cuts. When an event is specified in advance
and has a better bound on its mass summed
over the marks, one can use (10) directly.
One can also replace $E$ by a weight between
zero and one on the outer boundary, using
its harmonic extension as $theta$. The proof
on pages five through seven uses just this
nonnegative harmonic function and the bound
on the sum of its values at the marks.

#pagebreak()
= Launches on a connected set

Let $U$ be a connected subset of ${g>=F'}$,
of diameter $d_0>0$ in some holomorphic
observable $Phi$ of norm at most $M$ on $V$.
There exists $Q in U$ with
$
     sup_Pi omega_Q (Pi)
             <=frac((1+F) e^(C L),F'-F)
                   lr((n+log frac(4M,d_0))) .                quad (11)
$
Indeed use (5) with $p$ the right side,
unless it already exceeds one. With $C$
sufficiently large relative to (3), the sum
of the diameters in the cover is less than
$d_0/4$. Distances in $Phi$ from a suitable
point of $U$ range over an interval of length
greater than $d_0/2$, by connectedness.
Outside intervals of total length $d_0/4$
every point at such a radius works. This
also proves the supremum bound when no
maximizing packet exists.

More generally, suppose every $Q$ of $U$
admits some list of at most $m$ packets with
probability at least $h>0$. It follows that
$
       F'-F<=(1+F) e^(C L) frac(m,h)
                   lr((n+log frac(4M,d_0))) .                quad (12)
$
Thus one can use different tests on disjoint
parts of a path. There is no transition cost
and no bound needed on the number of parts.
Each test must give its probability for exit
from $V$. A test up to the first departure
from its own part alone is insufficient.

#pagebreak()
= A level chosen from the count

There is a large absolute $C_1$ such that
when $N>=e^(2 C_1 L)$ one can take any regular
$F'$ with
$
         N e^(-C_1 L)<=F'<=2N e^(-C_1 L) .
$
All but at most $N/2$ marks lie in components
of ${g>F'}$ of $z$ diameter at least $e^(-C L)$.
This follows from Theorem 1 of the #gc, since
each of the large components there covers
area at least $e^(-C L)$ in one coordinate.
The same choice works with the number of a
specified subset of marks in place of $N$,
keeping *all* marks in $g$.

On any of these large components, for exit
to $partial Omega$, (11) gives
$
               sup_Pi omega_Q (Pi)<=e^(C L)/N                quad (13)
$
at some point, using $norm(z)<=e^(C L)$ by
the #pa. In fact (5) allows the excluded
$z$ radii to sum to at most $e^(-A L)$
for any fixed $A>0$, by permitting $C$ in
(13) to depend on $A$. For $L=O(ell)$ and
$N>=e^(c n)$, $c>0$ fixed, (3) instead with
$p=N^(-1/2)$ gives $T>=N^(1/2) e^(-C L)$,
so (5) gives the second claim on page one.

In (13) we have not required any regularity
of the field derivative. The assertion is
about harmonic measure from complex points.
It need not hold at all physical marks in
such a component.

#pagebreak()
= Other levels and observables

For a sequence with $L=O(ell)$ suppose
$
                    frac(F'-F,1+F)>=exp(c n)                quad (14)
$
with fixed $c>0$. Call a point of
${g>=F'}$ exceptional if it admits any
packet with harmonic measure at least
$exp(-c n/2)$ on $partial V$. By (4), with
$a=1$, we can cover all these points with
sum of $d$ radii at most
$
                         exp(-exp(c n/3))                   quad (15)
$
for large $n$. In particular, at any point
of ${g>=F'}$ outside these balls, no list of
$exp(o(n))$ packets can have total probability
$exp(-o(n))$, in the sense of sequences.

In addition to $z$, we can use the whole
vector
$
                     (z,(v_i)_i,(A_i)_i)
$
in (2), with polynomial $M$ by the #pa.
For each of polynomially many choices of
$V,F,F'$ satisfying (14) the image covers
can be used together with sum of radii at
most $exp(-exp(c n/4))$ for large $n$. This
applies for instance to many tests at slightly
different field levels.

One cannot in general compare nearby
points in $d$ just from small distance in
$z$. In particular an arbitrary preimage of
one of the small $z$ balls may carry very
different signs. The simultaneous estimate
comes from making the cover on the surface
before projecting it.

#pagebreak()
= A test allowed to vary at every point

As one consequence take (14) and a connected
set $U$ high as on page nine with $z$ diameter
at least $exp(-n^C)$. At each of its points
consider the local area test of Theorem 2 of
the #ma, for exit from the component of $V$
containing the point. Take any input directions
matching the launch. For example allow
$
          A=O(ell), quad T_"model"=O(ell), \
          B=o(n/ell^3), quad p_"model">=c_0>0, \
          q=o(n), quad r_0=O(1)
$
in the notation there, with uniform bounds.
The part of $U$ admitting the test projects
in $z$ into balls with sum of radii at most
$exp(-exp(c n/4))$. Indeed its output cost
is $exp(o(n))$ and its exit probability is
at least $exp(-o(n))$, so use (15).

Here even the *dictionary* of attainable sector
words can change at every point. We only
require the dictionary bound for each model
individually. One can also use other tests
on parts of $U$, such as Theorem 1 of the
#dr whenever it supplies these costs for
exit from the same region.

Consequently an exponentially large count
precludes a cover of the high component
by such tests, even allowing arbitrary
overlaps and exceptional sets of sufficiently
small total projected diameter. This does
not prove that good models must exist on
the other parts of the component.

#pagebreak()
= Two very weak contributions

Keep (14), $L=O(ell)$. On a connected subset
$U$ of ${g>=F'}$ of $z$ diameter at least
$exp(-n^C)$, take distinct labels $i,j$ with
$min(D_i,D_j)/ell->infinity$. Use thresholds
$
  0<=a_l=o(D_l), quad a_l<=exp(c n/5) quad (l=i,j) .
$
Then at no point of $U$ for large $n$ can we
have simultaneously
$
                       norm(A_l)>=e^(-a_l) quad (l=i,j) .     quad (16)
$
There is no upper bound on the strength
depths. For a uniform assertion over many
pairs require the hypotheses along every
sequence of selected pairs.

Indeed let $E$ consist of the points of $U$
satisfying the two inequalities with the
right sides halved. At such points
$
              -log abs(G_l)>=2D_l/3-o(D_l) quad (l=i,j)
$
by the formula for $A_l$ and the polynomial
bound on $z$. Theorem 2 of the #sh applies
from every such point, using the closure
of its component in $V$ and any matching
packet. Take $epsilon=c/4$ there. The exit
probability lower bound is a fixed positive
constant, so at least one packet has mass
at least $exp(-c n/2)$ for large $n$. All
of $E$ is therefore covered by (15).

This conclusion alone would only say that
(16) is rare. The simultaneous control in
(2) excludes it entirely, as follows.

#pagebreak()
= A connectedness argument

Let $Y$ denote the vector on page eleven.
If $Q in U$ satisfied (16), every point of
$U$ with
$
             norm(Y-Y(Q))<=1/4 exp(-exp(c n/5))
$
would belong to $E$. The diameter condition
on $z$ implies that the distances in $Y$ from
$Y(Q)$ cover the entire interval from zero
to this radius. Its length exceeds the bound
from (15) and (2) on the total length allowed
for $E$, a contradiction. The comparison uses
no chart at the start and no lower bound on
the other squared distances.

For the larger range of $a_l$ with just
$a_l=o(D_l)$, the covering conclusion for
$E$ in (15) still holds. The step excluding
an individual point requires a radius beating
the size of that cover.

== One active label

There is also a version of Theorem 2 of
the #ap requiring no comparison sets. Fix
a label $j$ and $0<=a<b$ with
$
                 a+ell=o(b), quad b=o(D_j).
$
Call a launch active if $norm(A_j)>=e^(-a)$,
and use the stop there at activity $e^(-b)$
or exit from $V$. Take any set $Lambda$
of active launches in ${g>=F'}$. Assume
the coordinate and harmonic scale conditions
(5), (6) of the #ap on these stopped motions
and launches themselves. In particular use
common polynomial scale bounds and a common
radius $R$ as there. We need no polynomial
bound on $a$.

#pagebreak()
= Removing exceptional launches

In either convention of the #ap, for some
fixed $delta>0$ and integer $m$, the launch
coordinates $zeta$ on $Lambda$ are covered
for all large $n$ by

+ at most $m$ balls of radius $R n^(-delta)$,
+ balls with sum of radii at most
  $exp(-exp(c n/4))$.

Indeed discard the launches in (15). Their
$z$ images have a cover as in (2). The map
to $zeta$ on the launches is polynomially
Lipschitz in $z$ since it is a translation
or uses $z/u$ with $abs(u)>=n^(-C)$ there.
For the latter subtract the two quotients
using the polynomial bounds on $z$ and
$1/u$ at both endpoints. Recenter each
nonempty image piece at a launch before
applying this estimate. This gives the
second allowance.

If the first allowance cannot cover the
rest, take a subsequence with ever more
launches separated by $R n^(-o(1))$.
Indeed at stage $k$ take failure for $m=k$,
$delta=1/k$ and select $k+1$ points greedily.
Theorem 1 of the #ap with $epsilon=c/4$
then supplies a launch with a packet of
mass at least $exp(-c n/2)$, contrary to
its retention. Only the assertion at the
chosen launch in that theorem is used.

Consequently any connected subset of
$Lambda$ has $zeta$ diameter at most
$2m R n^(-delta)+2 exp(-exp(c n/4))$.
These bounds leave room for many places
where no very weak term is appreciable.
They do not yet bound the number of marks
in such a component.
