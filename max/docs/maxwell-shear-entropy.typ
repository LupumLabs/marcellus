#set document(title: "Shearing the transverse field of a positive tube")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let lt = link("maxwell-log-tubes.typ")[logarithmic tube theorem]
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let ae = link("maxwell-axial-entropy.typ")[finite entropy theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let tw = link("maxwell-transverse-width.typ")[transverse width theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let card = math.op("card")
#let average = math.op("Avg")
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= Shearing a tube

Take at most $n$ points $a_i=(t_i,X_i)$
in the real unit ball in three
dimensions with positive weights
$w_i$ of sum one. The orthonormal
coordinates can vary with $n$.
Consider the null moments
$
 M_l=sup_(z dot z=0,norm(z)=1)
                      abs(sum_i w_i (z dot a_i)^l)
$
with complex bilinear product and
Hermitian norm.

*Theorem.* Use a tube list
$
       X_i=h Y_i, quad abs(Y_i)<=C, quad
             N=n h>=1, quad log N=o(log n),                 quad (1)
$
identifying the transverse plane with
$CC$. Every other label must have
weight at most $exp(-gamma n log n)$
or be within $n^(-gamma)$ of one of
a bounded number of moving centers
$(c_j,0)$ with $abs(c_j)<=1$ including
zero. Require at least one label of
either list for each large $n$ with
$
                abs(t_i)>=c, quad w_i>=exp(-C' n).
$
Take $C>=1$ and $c,C',gamma>0$ fixed.
Then there exist integers
$
                1<=l=o(n), quad M_l>=exp(-o(n log n)).       quad (2)
$

There is no further condition on the
positions, counts or relative weights.
The #lt had $(log N)^3=o(log n)$
in (1). This extension allows, for
example, $h=n^(-1+frac(1,log log n))$.
It also allows both regimes of
other axes described at the end.

#pagebreak()
= Where the gain comes from

The #lt uses a vector field in the
transverse plane, with singularities
at the projected labels. It estimates
the logarithm by propagating an
exterior bound through parallel
strips. A singularity in a strip
can cost as much as a unit in the
logarithm. We retain information on
*where* this cost occurs along the
strip.

The transverse positions are first
changed by a small rotation in space.
In units of the tube width this adds
an imaginary displacement proportional
to the axial position, up to a constant
and a factor close to one. Thus even
among the labels at similar heights,
many contribute little because the
imaginary coordinates after this
change are far apart.

We also choose the high label
differently. On each of a sequence
of smaller axial cells consider the
conditional probabilities of finer
height intervals. We follow one
sample and charge the mass of the
upper half at a split if the sample
goes into the lower half. For a positive
fraction of the samples the total
charge is small. The main estimate
uses the squared changes of
probabilities on refining the axial
cells, summed along a diagonal of
axial and transverse scales.

We first prove the selection statement
independently of all the analysis.
It needs neither a pressure function
nor a product distribution of the
labels. The rest is a paper argument
building on the #lt. We detail the
changes, including the translation
of the harmonic polynomials and the
propagation on the sides of strips.

#pagebreak()
= Data for the selection

Use at most $n$ tube labels
$
           t_i in [-1,1], quad abs(Y_i)<=C, quad
                        g_i in [0,infinity].
$
Let $E_n subset [-2,2]$ be a measurable
set of length bounded below by a fixed
positive constant. At every $x in E_n$
assume
$
   card{i:abs(t_i-x)<=r}<=C_1 n r quad (r>0)                 quad (3)
$
with fixed $C_1$. Also assume that
at least one label with $g_i=0$
is within axial distance
$d=n^(-1/3)$ of $x$.

Take integers $Q,K_+$ tending to
infinity with
$
      Q=o(log n), quad K_+=O(Q).
$
Use each integer $b$ with
$
             n^(-1/4)<=delta=2^(-b-K_+)<=n^(-1/5).
$
There are order $log n$ such integers.
For this $b$ take
$
      rho=2^(-b), quad s_l=2^(-l), quad r_l=rho s_l,
                                      quad 0<=l<=K_+.
$
Use a transverse rotation through
an angle $theta$ and a number
$1<=lambda<=2$, writing
$
        y_i+ii z_i=exp(-ii theta) Y_i, quad
                     Z_i=z_i+lambda frac(t_i-x,rho).
$
The common subtraction of $x$ in
$Z_i$ will matter only for controlling
the absolute sizes. We will select
$b,x,theta,lambda$ and one label $*$
with
$
      x in E_n, quad abs(t_*-x)<=delta/Q, quad
                            g_*<=delta/Q .                  quad (4)
$

#pagebreak()
= A sum over the diagonal

For $P>=1$ fixed use
$
   H_(P)(v)=cases(min(1,v) &quad 0<v<=P,0 &quad "otherwise"),
           quad D(u)=1/(1+abs(u))^2 .
$
*Selection lemma.* The choices can
be made so that for every fixed $P$
$
 sum_(l=0)^(K_+) frac(1,n r_l)
     sum_(i:g_i<=P r_l)
       H_(P)(frac(y_i-y_*,s_l))
       D(frac(Z_i-Z_*,s_l))->0.                              quad (5)
$
There is no axial cutoff in the inner
sum. The two factors locate the cost
within a strip and along it. Both
are needed in the proof.

For a given $P$ and any arbitrarily
small fixed $tau>0$ we will find
choices for all large $n$ giving a
bound tending to zero with $tau$.
This suffices for the assertion by
monotonicity in $P$ and diagonal
selection.

Make a probability $mu$ out of

+ mass $1/n$ per tube label at its
  axial coordinate,
+ Lebesgue measure on $E_n$, assigning
  to each point a label of zero gap
  as on page three, by a fixed order.

Normalize by their combined mass
$M$, bounded above and away from
zero. Write $T$ for the axial
coordinate of a sample and $i$ for
its assigned label. On the second
population $abs(T-t_i)<=d$. Write
$Y=Y_i$ for its actual transverse
position. In later conditional
distributions we keep both populations
even when their positions coincide.

#pagebreak()
= Sampling near the prescribed set

Use dyadic partitions $cal(F)_k$
of the axial coordinate $T$ by cells
of length $2^(-k)$ with a common
random origin uniform in $[0,1]$.
Use half-open cells throughout.
All levels used are positive for
large $n$. Take $b$ uniformly among
the allowed integers. Sample also
$theta$ uniformly on the circle and
$lambda$ uniformly on $[1,2]$,
independently of the sample of $mu$
and all other choices.

The last axial cell we will use for
choosing $x$ has level
$
           k_f=b+K_+ +ceil(log_2 Q)+4 .
$
We will require this cell of the
sample to have positive probability
from the Lebesgue population. Call
this event $A$. We can then choose
$x in E_n$ in that cell. The event
implies the regularity condition
$
   mu{abs(T'-T)<=r}<=C_2 r quad (r>=delta),                 quad (6)
$
using $T'$ for the other sample in
this measure, by (3) and the cell
size. On $A$ if the sample itself
has $g_i<=delta/Q$, it can be used
as $*$ in (4), since $d=o(delta/Q)$.

All small errors below are for fixed
auxiliary constants as $n$ tends to
infinity. We write $o(1)$ also for
errors averaged over $b$ uniformly
in the grid origins when the bound
is independent of them.

We begin with a way to bound sums
of pairs across all scales. This
will permit discarding exceptional
cases without any estimate on a
fixed color at a fixed location.


#pagebreak()
= Changes of conditional probabilities

For each $b$ take a finite partition
into colors $C$ using the same names
for all $b$, allowing empty colors.
Suppose the sum over consecutive $b$
of the probabilities of a color change
is bounded. Write
$
   p_(k,C)=PP(C | cal(F)_k)
$
for the vector of conditional
probabilities, suppressing $b$.
Use $EE$ for expectation in the
sample of $mu$. If $k=b+u$ and
$k'=k+v$ with common offsets $u,v$
and positive integer $v$, then
$
    sum_b EE sum_C (p_(k',C)-p_(k,C))^2=O(v).              quad (7)
$
This holds also for a subpartition
with a leftover color omitted.

For one step of refinement the
expectation is exactly the increase
of $EE sum_C p_(k,C)^2$ by conditional
expectation. This quantity is in
$[0,1]$ and its change on recoloring
at a fixed axial level is at most
four times the probability of a
color change. Indeed the expected
sum of absolute changes of probabilities
is at most twice that probability.
Thus summing with $k=b+u$ costs
$O(1)$ for a single step. The increase
over $v$ levels is the sum of the
one-step increases with the colors
held fixed, giving (7).

We use the same argument on auxiliary
grids as on our sampled grid. Its
bound is independent of the origin,
of the number of colors and of $u$.
In particular we can sum (7) over
$O(K_+)$ different choices with bounded
$v$ and bounded costs of recoloring
and still get $o(1)$ after averaging
in $b$.

#pagebreak()
= A bound for pairs

Let $B_b$ be any sets of second samples
with
$
        sum_b mu(B_b Delta B_(b+1))=O(1),
$
where the symbol denotes symmetric
difference and only consecutive allowed
indices are used. Take any integer
$w>=0$ with $b-w>=10$ for all the
allowed $b$, and any integer $m$.
Write
$
             R_l=2^w r_l, quad S_l=2^m s_l .
$
For two independent samples use
primes on the second. Sum
$
 sum_(l=0)^(K_+) frac(1,R_l)
   PP((6), " second in " B_b, abs(T'-T)<=R_l, \
                          S_l<=abs(Y'-Y)<2 S_l)             quad (8)
$
where (6) is required only of the
first sample. Its average in $b$ is
$
             O(average_b mu(B_b))+O(frac(1+K_+,log n)),
$
uniformly in $w,m$. Here and below
averages in $b$ use all allowed
integers.

Use auxiliary dyadic grids for the
axis and for the transverse plane.
A pair in (8) shares an axial cell
of length $8 R_l$ and a transverse
square of side $16 S_l$ with probability
bounded below by an absolute constant
over independent grid shifts. Use
shifts uniform over a coarsest cell
in each case and the same origins
over the levels, also over $b$. This
follows by bounding the chance of a
boundary in each of three coordinate
intervals by one eighth. The pair
cannot be in the same transverse
square five levels finer, since the
diagonal there is less than $S_l$.

It therefore suffices to estimate
shared cells with this later separation
for fixed grids.

#pagebreak()
= Telescoping the pair bound

Use $k_l=b+l-w-3$ for the axial
level. At level $k$ let
$
      A_(l,k)=EE sum_C p_(k,C) q_(k,C)
$
where $C$ ranges over transverse
squares of side $16 S_l$ and $q$
uses the colors $C inter B_b$,
omitting the remainder. Only finitely
many colors occur for each grid and
fixed $n$. Two samples in the same
axial cell give the product of the
conditional probabilities times the
square of the cell mass. If (6)
holds anywhere in that cell, its
mass is at most $8C_2 R_l$.
Consequently the desired sum is
bounded up to a constant by
$
      sum_l (A_(l,k_l)-A_(l+5,k_l)).
$
This telescopes in five progressions
apart from changes in axial level.
Each initial term is at most $mu(B_b)$
and the final subtractions are
nonpositive.

For fixed $l$ the difference of
$A_(l,k+5)$ from $A_(l,k)$ is
$
       EE sum_C (p_(k+5,C)-p_(k,C))
                      (q_(k+5,C)-q_(k,C))
$
by conditional expectation. At
$k=k_(l-5)$ its absolute value summed
over $b$ costs $O(1)$ by (7) and
Cauchy-Schwarz, since membership
in $B_b$ changes at bounded total
cost. Summing over $l$ and averaging
over $b$ proves (8) with the stated
bound.

This estimate can be used for all
second samples or for a population
of small average size. It allows
annuli of arbitrarily small radius
in the transverse plane.

#pagebreak()
= Rotating and shearing a pair

Take the first sample's assigned
label for $*$, provisionally without
requiring its gap bound. For a second
label $i$ from the discrete population
put
$
      U=frac(abs(T-t_i),r_l), quad
      V=frac(abs(Y_*-Y_i),s_l).
$
For $V=0$ the summand in (5) is zero.
Use the axial group $w=0$ for $U<=1$
and $w>=1$ for $2^(w-1)<U<=2^w$.
Take $m$ such that $2^m<=V<2^(m+1)$.

These indices range over geometric
progressions in the two distances.
They are chosen before the rotation
or shear. The position $x$ cancels
from the difference $Z_i-Z_*$.

For a fixed pair the expectation
over $theta,lambda$ of the two factors
in (5) is at most
$
   C_P min(1,2^m,2^(-m)) 2^(-2 max(w,m))
                       quad (abs(w-m)>c_P)       quad (9)
$
and when
$abs(w-m)<=c_P$ we can use $C_P 2^(-2w)$.
Here $c_P$ is a sufficiently large
fixed integer.

Indeed the height factor alone costs
at most $C_P min(1,V,1/V)$ in angle
average. If $U$ is much larger than
$V+1$ the imaginary displacement
in units of $s_l$ is at least $U/2$.
We used $abs(t_*-T)<=d=o(r_l)$.
If $V$ is much larger than $U+P+1$,
the height cutoff forces the imaginary
displacement to be at least $V/2$.
Both give the first bound, with
bounded cases absorbed in $C_P$.

#pagebreak()
= Summing the distant pairs

For comparable large $U,V$ integrate
$D$ first in $lambda$. The normalized
argument has slope in absolute value
at least $U/2$, giving $O(1/U)$.
The angle average of the height
factor then gives $O_(P)(2^(-2w))$.
For $w=0$ and small $V$ just use
$D<=1$. These prove the estimates on
page nine and also show for all pairs
that the $lambda$ average alone of
$D$ is at most $C_3 2^(-w)$.

In applying (8), multiply these pair
bounds by $2^w$ to account for the
normalization $1/r_l$, and allow
the bounded factor $M$ for the second
population. The resulting bounds
are summable over $w>=0$ and integer
$m$, with tails
$
           O_(P)((1+D_0)^2 2^(-D_0))
                         quad (max(w,abs(m))>D_0).           quad (10)
$
Indeed the comparable range costs
$O_(P)(2^(-w))$ per $w$. Where $m<w$
use $O_(P)(2^(-w-abs(m)))$ in the
other range, and where $m>w$ use
$O_(P)(2^(w-3m))$. These give (10)
on summation.

Use this argument until
$w=b-10$, using (8) for indices
$b>=w+10$ only, with the denominator
of the average unchanged. The proof
of (8) works over this consecutive
subrange. At $w>b-10$ instead use
the deterministic bound from
$U>2^(b-11)$ and $V<=2 C 2^l$.
Since $l<=K_+=o(log n)$ the
displacement costs $D=O(2^(-2b))$,
so even $sum_l 2^(-2b)/r_l=o(1)$.


#pagebreak()
= Discarding changing gaps

Call a sample eligible if its label
has gap at most $delta/Q$. This depends
on $b$ and includes the whole Lebesgue
population. All other contributing
second labels must lie in
$
              B_b={delta/Q<g_i<=P rho}.
$
The average probability of $B_b$ is
$O_(P)((1+K_++log Q)/log n)=o(1)$.
Indeed each label lies in the range
for at most $O_(P)(1+K_++log Q)$ levels.
Also each enters and leaves at most
once, so the total cost of changes
is bounded.

By (8) and the summation on page ten
the expectation of (5) from this
population, restricted only by (6)
for the first sample, is $o(1)$.
Here and below expectation of a cost
on an event means expectation with
its indicator. We can likewise omit
all pairs with $max(w,abs(m))>D_0$
at expected cost at most (10) plus
$o(1)$. We may restrict to event $A$
in both estimates.

For the remaining pairs
$w,abs(m)<=D_0$, we still have
to handle possibly very small positive
height differences. Put
$
                   D_1=2D_0+10.
$
Those with $0<y_i-y_*<2^(-D_1) s_l$
cost in expectation at most
$O((1+D_0)^2 2^(-D_1))$.
Use the height bound $2^(-D_1)$
and the $lambda$ average alone of $D$.
Then $2^w$ cancels as above and (8)
applies to each group.

We keep $D_0$ fixed as $n$ tends
to infinity. Later we choose it
proportional to $log(1/tau)$.

#pagebreak()
= An ordered split

Split samples first at step zero
into the eligible upper group and
the ineligible lower one. The lower
group will no longer split. The
eligible heights all lie in an
interval of length $16 C$ with left
endpoint uniformly chosen between
$-12C$ and $-4C$, independently.
For $r>=1$ split the eligible height
cells into dyadic halves at step $r$,
with larger heights in the upper
half. Empty cells cause no problem.
For fixed $r$ this is a coloring
with bounded total change as $b$
varies, since a label becomes
ineligible at most once.

Two eligible samples with
$
          2^(-D_1) s_l<=y_i-y_*<=P s_l
$
first separate at some step $r>=1$
where $*$ goes to the lower half
and $i$ goes to the upper half.
Take a fixed integer
$
               D_2=D_1+ceil(log_(2)(64 C(P+1))).
$
Then $r<=l+D_2$ by the diameter of
a cell. The probability of $r<l-D_2$
in the height grid is $O_(P)(2^(-D_2))$.
Indeed the chance of a boundary
between the heights at level $l-D_2$
when this level is positive is at most
a constant times their distance
divided by the cell length.
Otherwise the event is empty.

On the pairs kept on page eleven we
can therefore omit this early separation
at expected cost
$O_(P)((1+D_0)^2 2^(-D_2))$, again using
(8) and the $lambda$ average. This
bound uses the full random height
grid before selecting any event
involving that grid.

We follow all splits through
$R_0=K_+ +D_2$.

#pagebreak()
= Intervals of conditional ranks

At split $r$ let the axial level be
$k_r=b+r$. At level zero of the splits
we begin with a rank interval $[0,1]$.
We describe a moving interval, which
need not stay in $[0,1]$.

Just before the height split take a
sample's current parent color $C$.
Write $p$ for its conditional
probability at axial level $k_r$.
The interval then has some left
endpoint $a$ and length $p$. Subdivide
it into intervals with lengths given
by the two children's probabilities
at the same level. Put the *upper*
child first, taking the left interval,
and keep the child's interval
containing the sampled outcome in
this assignment. Thus the new left
endpoint increases by
$
  d_r=cases(
       PP(C^+ | cal(F)_(k_r)) &quad "if the sample goes lower",
       0 &quad "otherwise",
  )                                                         quad (11)
$
where $C^+$ denotes the upper child.
Use zero for the unchanged group.
Here the probability is of the
whole child, before conditioning on
the parent color.

If there is another split, refine
the axial partition by one level.
Replace the interval length by the
probability of the current color
given this finer axial cell. *Do not
move its left endpoint.* Then proceed
to the next split. The final left
endpoint is $D_*=sum_(r=0)^(R_0) d_r$.

The events used in (11) mean the
probabilities for the partition and
color at hand, evaluated in the cell
of the sample. Thus for a random
parent we evaluate each possible
child probability on the event of
that parent.

#pagebreak()
= Bias and variation on refinement

For a smooth function $phi$ of bounded
first two derivatives put
$
            F(a,p)=integral_0^1 phi(a+s p) dif s .
$
At the height split, conditionally
on the axial cell and the parent
color, the expected new $F$ equals
the old one by subdivision. The left
endpoint before this step is known
under that conditioning since all
previous cells and colors are known.

Consider the next axial refinement
with the new colors $C$. Write
$p_C,p'_C$ for the conditional
probabilities before and after, and
$delta_C=p'_C-p_C$. For the sample's
color the conditional expected change
of length given the former axial cell
and this color is
$
              frac(EE[delta_C^2 | cal(F)_(k_r)],p_C)        quad (12)
$
on $p_C>0$. Indeed weight each
finer cell by its conditional
probability times $p'_C/p_C$ and
use the zero conditional mean of
$delta_C$ given the former axial
cell alone. Thus (12) is nonnegative
and averages over colors and cells to
$
                            EE sum_C delta_C^2 .
$
The expected square change of length
also costs at most this quantity,
using $p'_C<=1$ in weighting the
square on each finer cell.

The linear term in Taylor's formula
for $F$ uses a known bounded derivative
under the conditioning of (12).
The quadratic error uses the square
change. Thus the absolute change
of the expectation of $F$ costs at
most $C_phi EE sum_C delta_C^2$.
The same bound holds with the indicator
of any event known at axial level $b$.

#pagebreak()
= Keeping the prescribed set

Let $p_k^E$ denote the conditional
probability of the Lebesgue population
at level $k$. For a fixed $a_0>0$
sufficiently small the event
$
                   B={p_b^E>=2 a_0}
$
has probability bounded below uniformly,
by the total mass of that population.
Also
$
            EE (p_(k_f)^E-p_b^E)^2
$
averages to $o(1)$ in $b$ by (7)
with $v=O(K_++log Q)=o(log n)$.
Hence $B$ implies $A$ outside an
event of probability $o(1)$.

Choose $0<tau<a_0$, and take $phi$
smooth with $0<=phi<=1$, supported
in $(0,tau)$, with integral at least
$tau/2$. Initially $F$ is at least
$tau/2$. At the end it is at most
$1_(D_*<=tau)$. Apply page fourteen
with the indicator of $B$. The total
error is $o(1)$ in the average over
$b$ by (7) summed over the $O(K_+)$
refinements. The recoloring bound
on page twelve suffices, with no
dependence on the number of colors.

It follows that for the full law
including $b$ and the random grids
and angle, the event
$
     cal(E)=A inter B inter {D_*<=tau}
                              quad "has probability" >= c_0 tau         quad (13)
$
for large $n$ and a fixed $c_0>0$.
It is independent of the shear parameter
$lambda$. On this event the sampled
label is eligible. Otherwise already
$d_0>=2a_0$ by $B$. Thus it is
available as $*$ under (4).

We still need to compare (11) to
the costs in nearby axial cells.

#pagebreak()
= Conditional entropy of a single split

Fix a height split $r>=1$. Use its
eligible parents $C$ only. At axial
level $k$ set
$
 p_C=PP(C | cal(F)_k), quad
          q_C=frac(PP(C^+ | cal(F)_k),p_C),
$
with zero in the second definition
if $p_C=0$. Define
$
       cal(H)_k=EE sum_C p_C H(q_C), quad
              H(q)=-q log q-(1-q) log(1-q)
$
with the continuous endpoint convention.
The entropy here is at most $log 2$
however fine the height grid.

For a refinement $k'>k$ denote the
corresponding quantities with primes.
Put
$
        J(u,v)=u log frac(u,v)+(1-u) log frac(1-u,1-v).
$
Omit zero numerator terms. A positive
numerator over zero gives infinity.
Then
$
    EE sum_C p'_C J(q'_C,q_C)=cal(H)_k-cal(H)_(k').          quad (14)
$
Use zero whenever $p'_C=0$. This
identity follows by expanding and
conditioning the child probabilities
on the older axial cells. Endpoint
values cause no infinite term since
an absent child stays absent.

The quantity $J(u,v)$ bounds
$(sqrt(u)-sqrt(v))^2$ from above.
Indeed $-log x>=2(1-sqrt(x))$
applied to the two ratios reversed
gives the sum of both squared changes
of square roots, also at endpoints
by limits. In particular
$
       u<=2v+2J(u,v), quad v<=2u+2J(u,v).                  quad (15)
$
This permits comparison of rare
children without dividing by a
small child probability.


#pagebreak()
= Comparing neighboring cells

When $b$ increases at fixed axial
level, the entropy on page sixteen
can only decrease. Indeed the eligible
populations shrink inside each of
the fixed parents and children. If
the probabilities of the children
are $a,b'$ then
$
    (a+b') log(a+b')-a log a-b' log b'
$
is nondecreasing in each variable by
differentiation and continuity.
Consequently the left side of (14)
summed in $b$ for $k=b+u$, $k'=k+v$
costs at most $v log 2$ by telescoping
one step at a time, as in (7).

Fix $0<=w<=D_0$ and $abs(l-r)<=D_2$
with $1<=r<=R_0$. Write
$
  R_l=2^w r_l, quad D_3=2D_2+10.
$
Use axial cells in our sampled grid.

+ $I$ is the sample's cell at level
  $b+r$, used for split $r$.
+ $J$ ranges over the at most four
  cells of length $R_l$ meeting
  $[T-R_l,T+R_l]$.
+ $H_0$ is the sample's axial cell
  of length $2^(D_3) R_l$.

The cell $I$ lies in $H_0$. The
chance over the axial grid that
some such $J$ is outside $H_0$
is $O(2^(-D_3))$ for every fixed $T$.
Dropping these bad grid cases from
the pairs costs at most
$O_(P)((1+D_0)^2 2^(-D_3))$ in expectation,
using the $lambda$ average, (6) and
(8) as on page twelve. This uses
the grid probability before restricting
to (13).

#pagebreak()
= A multiplicative comparison

For a sample in the lower half
of its eligible parent $C$ at step
$r$ write $p_J,q_J$ and so on for
the probabilities on page sixteen
in the indicated axial cells. Thus
$d_r=p_I q_I$. We abbreviate $H_0$
by $H$ in the comparisons.

When (6) holds the cells $J$ satisfy
$
        frac(mu(J),R_l)<=C_4, quad
               frac(mu(H),R_l)<=C_4 2^(D_3)
$
since their distances and sizes
are controlled about $T$. If all
$J$ lie in $H$, we claim
$
   sum_J frac(mu(J),R_l) p_J q_J
                        <=C_5 d_r+ "error"                 quad (16)
$
where $C_5$ is independent of
$D_0,D_2,D_3$. The nonnegative error
on the events in use has expectation
summed over $b$ at most a constant
depending on these parameters,
uniformly in $r,l$ and the grids.

First use
$
 p_J q_J<=4 p_H q_H
       +2 p_J J_(0)(q_J,q_H)+p_J 1_(p_J>2p_H)
$
by (15), writing $J_0$ for the function
$J$ there. For the second term after
multiplication by the cell mass over
$R_l$, bound that ratio by
$C_4 2^(D_3) mu(J)/mu(H)$. Enlarge
the sum of these errors to all cells
$J$ in $H$ at this level. Conditional
on $H$, the sample has parent $C$
with probability $p_H<=1$. Removing
that restriction in each error gives
a bound by the corresponding entropy
drop (14) times $O(2^(D_3))$ after
averaging, with depth difference $D_3$.

#pagebreak()
= Summing the comparisons

For the last term keep the probability
$p_H$ of the sampled parent. We have
$
     p_H p_J 1_(p_J>2p_H)<=2 (p_J-p_H)^2 .
$
Thus after the same enlargement we
use (7) instead. Both bounds sum
over $b$ as claimed by pages six and
seventeen, using the parent colors
with the omitted ineligible group.

For the first term in the comparison
on page eighteen use the bounded
number of $J$ and $mu(J)/R_l<=C_4$.
It remains to compare $p_H q_H$ with
$d_r$. By (15),
$
   p_H q_H<=4p_I q_I+4 p_I J_(0)(q_I,q_H)
                             +p_H 1_(p_H>2p_I).
$
For the entropy term use (14) again.
For the last term average given $I$,
keeping the probability $p_I$ of
the sampled parent and using
$
     p_I p_H 1_(p_H>2p_I)<=2(p_I-p_H)^2.
$
The axial level difference is at
most $D_3+D_2+D_0$. This proves (16).

All expected error bounds here may be
taken before the restriction to (13),
by the nonnegative upper estimates on
the events where the comparisons are
needed. For each fixed $D_0,P$, the
number of comparisons indexed by
$l,r,w$ is $O_(D_0,P)(1+K_+)$. Thus
the expected sum of the errors tends
to zero after averaging in $b$.
The coefficient of $d_r$ in (16)
used only the bounds $C_4$ and four
on the neighboring cells, together
with the fixed factors in (15).

#pagebreak()
= Finishing the selection

On (13) consider the cost remaining
in (5). We are left with pairs
such that
$
 w,abs(m)<=D_0, quad 1<=r<=R_0, quad
                  abs(r-l)<=D_2
$
and the grid condition on page
seventeen. For given $l,w,r$ we
may ignore $m$ now. The first
sample goes lower and the second
higher in the same eligible parent
at step $r$. Use the $lambda$ average
bound $C_3 2^(-w)$ on page ten and
$H_P<=1$. The mass of the discrete
population among those upper children
in the cells $J$ is bounded using
the whole law in each cell.

Consequently the expectation of the
remaining cost on (13) is bounded
by a fixed multiple of the expectation
there of the sum of (16) over
$l,w,r$. This uses
$2^(-w)/r_l=1/R_l$ and the bounded
normalization $M$. The main terms
in this sum are bounded on (13) by
$
                 C_(P)(1+D_0)^2 tau
$
since each $d_r$ is counted at most
$(2D_2+1)(D_0+1)$ times. The expected
error terms are $o(1)$.

The other costs from pages ten through
twelve and seventeen, in expectation
with indicators, total at most
$
          O_(P)((1+D_0)^2 2^(-D_0))+o(1).
$
Take $D_0=ceil(4 log_(2)(1/tau))$.
After dividing by the probability
in (13), the limsup of the conditional
mean of (5) is
$O_(P)((1+D_0)^2 tau)$. This tends to
zero with $tau$ and proves the selection
lemma, using (4) and the choice of
$x$ on page five.


#pagebreak()
= Application to the null moments

Suppose (2) fails. Passing to a
subsequence we have
$
    M_l<=exp(-eta n log n) quad (1<=l<=eta n)                quad (17)
$
for fixed $0<eta<=1$, by the diagonal
argument on page two of the #lt.
Apply pages four through eight there.
Those pages use $h=n^(-1+o(1))$,
which gives the required
$h<=d^2$ and $N^2+log n=o(n d)$ with
$d=n^(-1/3)$. They give gaps $g_i>=0$
on the tube, possibly infinite,
and $E_n$ satisfying (3) and the
zero gap condition. We use also the
exponent $0<sigma<1$ of that proof.

Take the scales of page nine there,
with a fixed integer $b_0>10/sigma$,
$
 Q&=ceil(log_(2)(2 N log n)), quad K=ceil(b_0 Q), \
 L&=2^K, quad B=L/N, \
 K_+&=K+ceil(log_2 Q), quad L_+=2^(K_+).
$
They satisfy the requirements of page
three here. All of $L,L_+,B$ are
$n^(o(1))$ with $B->infinity$.
Use (4), (5) for these parameters.
In the remainder write
$
     R=n delta, quad rho=L_+ delta, quad m_l=n r_l
                                             =n rho s_l .
$
Thus $m_0=L_+ R$ and $m_(K_+)=R$.
The index $l$ is in the *reverse*
order to the strip index on page
ten of the #lt. The fields below
will use fewer labels as $l$ increases.

We first modify the polynomial on
the axis and then rotate the
harmonic tests.

#pagebreak()
= The additional factor

Use the notation of pages fifteen
through twenty-two of the #lt,
with $d_1=delta/Q^(b_0)$, the fixed
outer radius $r_*$ there, and
$
               u=abs(t_i-x)/delta, quad
               U_0=2^(K_+ +ceil(log_2 Q)).
$
The conditions on the chosen label
needed on those pages are exactly (4).
Use the same monic polynomial $p_0$
and the same $W=exp(n A_0)$ there.
In the entire function $f$ on page
nineteen there, include one additional
factor
$
    cal(D)((t-x)/rho)^(floor(a_4 n rho)), quad
    cal(D)(z)=frac(sin(z+ii) sin(z-ii),(1+z^2) sinh(1)^2),
$
with removable singularities and
small fixed $a_4>0$. This radius
may also occur in that product.
The added exponent divided by the
radius is at most $a_4 n$. Take
$a_4$ equal to the small coefficient
of the other factors, decreasing
them together if needed.

The real bounds and the complex
growth and Taylor estimates on page
twenty there follow without change,
with constants enlarged by fixed
factors. Indeed on $[-1,1]$ the extra
negative log costs $O(a_4 n)$ by
boundedness of $rho log(1+9/rho^2)$.
At $t_*$ it costs $O(R/Q)$ by (4).
At $u>=L_+$ its negative log is
at least
$
              c_1 m_0 (1+log(u/L_+))                       quad (18)
$
for some fixed $c_1>0$, by (19)
there. We keep this gain for large
displacements of the rotated labels.

Use $G=p_0 P_0$ with $P_0$ the Taylor
polynomial of the modified $f$ through
degree $floor(eta n/8)$ at zero.

#pagebreak()
= The rotated frame

Use the transverse frame of (4).
For any point $(t,h y,h z)$ in this
frame, set
$
   a=lambda h/rho, quad c_a=(1+a^2)^(-1/2), \
   t'=c_(a)(t-a h z), quad
   X'=(h y, c_(a)(h z+a(t-x))).
$
This is a real orthogonal map followed
by translation. It preserves the
Laplacian. At tube labels write
$
       Y'_i=X'_i/h=y_i+ii c_a Z_i .
$
We have $1/2<=c_a<=1$ eventually and
$
    a<=n^(-3/4+o(1)), quad
           abs(t'_i-t_i)<=n^(-3/2+o(1)), \
              abs(Y'_i)<=C_(6)(1+u/L_+) .                    quad (19)
$
At any original center $(c_j,0)$
including zero the image differs
from that center by at most $O(a)$.

Set
$
        v_(i,j)=frac(w_i G^((j))(t'_i),W(B n)^j)
                                quad (j>=0)
$
on the tube list. These entries are
real. Call a label local if
$abs(t_i-x)<=r_*$. Decrease $r_*$
in the construction if necessary to
leave a neighborhood of the local
interval where the growth estimate
(18) of the #lt is valid. That
estimate is for $p_0$, independent
of the added factor.

At nonlocal labels use (24) of that
proof, still valid because the new
factor is at most one on the real
axis and has the indicated growth
bound. The fixed complex radius there
can absorb the change of axial
coordinate in (19). Hence
$
           abs(v_(i,j))<=exp(-c_2 n)                        quad (20)
$
for some $c_2>0$, by Cauchy's
estimate and $B->infinity$.

#pagebreak()
= Local estimates for the vectors

At local labels $v_(i,0)>0$ and the
log of this entry differs by $o(1)$
from that at the unrotated coordinate.
Indeed (18) of the #lt in both
directions costs
$
    O(n abs(t'_i-t_i)(1+u Q^(b_0))^(1-sigma))=o(1)
$
since $u=O(n^(1/4))$. The growth
bound for $f$ costs even less and
the Taylor error is exponentially
small relative to $f$ on this real
interval. We have $abs(t'_i)<=1$ by
orthogonality before translation.

It follows from (20) through (23)
of that proof that for some constants
$C_7,c_3>0$
$
 abs(v_(i,j))&<=v_(i,0)
       (frac(C_7,B)(1+u Q^(b_0))^(1-sigma))^j, \
 log v_(*,0)&>=-o(R), \
 log v_(i,0)&<=-n g_i+o(R).
$
The first bound uses Cauchy's
estimate as there at the shifted
coordinate. For $u>=1$ the last
bound can be strengthened to
$
 log v_(i,0)<=-n g_i-c_3 R (u^(1-sigma/2)+D_(0)(u))-E_i,      quad (21)
$
where $D_(0)(u)=u/Q$ up to $U_0$ and
$L_+(1+log(u/U_0))$ beyond, and
$
 E_i=cases(
     0 &quad u<L_+,
     c_1 m_0 (1+log(u/L_+)) &quad u>=L_+.
 )
$
Indeed (18) adds that much decay
to the original real bounds.
These uses require no restriction
on $Q$ beyond those on page
twenty-one. In particular the local
smoothing error relative to
$R (1+u)^(1-sigma)$ tends to zero
since $Q^(-b_0 sigma)->0$.

#pagebreak()
= Large transverse displacements

We want a field on a *fixed* disk.
Call tube labels with $u<L_+$ inner.
They are local and $abs(Y'_i)<=2 C_6$
by (19). For a small fixed
$0<a_5<c_3/4$ put
$
         J=floor(a_5 m_0), quad v_i=(v_(i,j))_(0<=j<=J).
$
By page twenty-three of the #lt the
base in the derivative bound on
page twenty-four here is at most
$
             frac(1,2) max(1,(u/U_0)^(1-sigma)).
$
Indeed $L^sigma/N>=2^(9Q)$ and
$U_0<=4 Q^2 L$. In particular on
all inner labels
$
         norm(v_i)<=2 v_(i,0)<=exp(o(R)).
$

For $0<=j<=J$ consider the sum
$
    sum_(k>=0) frac((frac(L abs(Y'_i),2))^(2k),(k!)^2)
                                      abs(v_(i,j+2k)).        quad (22)
$
For any fixed $a_6>0$ sufficiently
small and $0<=m<=a_6 m_0$ multiply
this by $abs(Y'_i)^m$. At non-inner
labels we claim the resulting cost
is at most $exp(-c_4 m_0)$ for a
fixed $c_4>0$. The same statement on
inner labels holds for the part with
$j+2k>J$.

At nonlocal labels use (20) and
the bound $exp(L abs(Y'_i))$ for the
factorial series. The additional
power costs $exp(o(n))$ since
$m_0 log n=o(n)$, by (19) and
$n delta<=n^(4/5)$. The series bound
also costs $exp(o(n))$ by (19).


#pagebreak()
= Recovering the angular sums

For local $u>=L_+$ use in (22) the
bound
$
   v_(i,0) A_i^J exp(L abs(Y'_i) A_i), quad
                A_i=max(1,(u/U_0)^(1-sigma)).
$
The last exponent is at most
$n^(1/2+o(1))=o(R)$ by $u=O(n^(1/4))$
and (19). The power $A_i^J$ is
absorbed by the $D_0$ term in (21)
when $u>U_0$ and equals one otherwise.
Finally the added power $abs(Y'_i)^m$
costs at most $exp(E_i/2)$ by (19)
when $a_6$ is sufficiently small.
This proves the claimed gain there.
For the inner tail use
$
           v_(i,0) 2^(-J) exp(2 C_6 L)(2 C_6)^m
$
and decrease $a_6$ if necessary.

Use the upper shift $S$ on the
vectors with $(S v)_j=v_(j+1)$ and
zero at the end. As on page
twenty-four of the #lt set
$
 T=L^2 S^2, quad V_m^±(Y)=Y_±^m sum_(k>=0)
              frac(m! (-T/4)^k abs(Y)^(2k),k!(m+k)!),
$
with $Y_±=Y_1±ii Y_2$ for a real
pair $Y$. We claim
$
 norm(sum_("inner " i) V_m^±(Y'_i) v_i)<=exp(-c_5 m_0)
                         quad (0<=m<=a_6 m_0)               quad (23)
$
for fixed $c_5>0$.

For this, test at the rotated and
translated coordinates the polynomials
$
     frac(((X')_±/h)^m,(B n)^j) sum_(k>=0)
     frac(m!(-1/4)^k norm(X')^(2k),k!(m+k)!)
                                      G^((j+2k))(t')
$
for $0<=j<=J$.

#pagebreak()
= Translation and low degrees

The test is harmonic by cancellation
of the transverse Laplacian with
the preceding axial second derivative
and by the rigid motion. It has
degree below $eta n$. Before the
rigid motion, in variables
$(t'-c_l,X')$, its minimum degree
is at least
$
       k_l-j+m>=frac(beta_* n,2)
$
using the center orders $k_l$ of
$p_0$ on page seventeen of the #lt,
with $beta_*>0$ fixed there. Its
absolute coefficient sum in these
variables is at most
$n^m exp(O(n))=exp(O(n))$ by the
factorials and $1/h<=n$, as on page
twenty-four there.

In variables $(t-c_l,X)$ after
composition the coefficient sum
is still $exp(O(n))$ by the bounded
affine map. The part of degree below
$frac(beta_(*) n,4)$ has absolute coefficient
sum
$
                        <=exp(-c_6 n log n)
$
for a fixed $c_6>0$. Every such term
uses at least $frac(beta_(*) n,4)$ constant
factors of size $O(a)$, by (19)
and the displacement of each center.
Since $a<=n^(-3/4+o(1))$ this beats
the exponential costs. In particular
this estimate handles the new constant
term at the origin.

The extra labels give the same type
of error by tiny weights or distance
to a center, using the shifted
coordinates in the original frame.
All remaining homogeneous parts at
zero are harmonic and of positive
degree. Apply (9) of the #at and
(17) as on page twenty-four of the
#lt. The total weighted sum on the
tube divided by $W=exp(O(n))$, with
$1/W=exp(O(n))$, still has modulus
at most $exp(-c_7 n log n)$ for a
fixed $c_7>0$.

#pagebreak()
= The transverse field

Since $h B n=L$, on an inner label
the terms with $j+2k<=J$ after
weighting and division by $W$
are those of (23) in row $j$.
The rest and all non-inner terms
are covered by (22) with the
additional power, using
$m!/(m+k)!<=1/k!$. This proves (23).

Use $C_8>=max(1,2 C_6)$ fixed.
For a sublist $I$ of the inner
labels form
$
 G_(T)(z)=frac(1,2 pi) sum_(k>=0)
     frac((-T/4)^k abs(z)^(2k),(k!)^2)
            (log abs(z)-sum_(p=1)^k 1/p), \
 U_(I)(z)=sum_(i in I) G_(T)(z-Y'_i) v_i, quad
                 F_I=(U_I,L^(-1) dz U_I).
$
The full inner field satisfies
$
         norm(F_("inner")(z))<=exp(-c_8 m_0)
                                  quad (abs(z)=5 C_8)        quad (24)
$
for some $c_8>0$. This is the exterior
expansion on page twenty-five of the
#lt, using (23) in low modes and the
geometric tail in higher modes.
Indeed the matrix coefficients in the
expansion in $V_m^±$ have norms at
most $exp(O(L))(2 C_8)^(-m)$ by
pages fifteen and sixteen of the
#tw, and our sums in all orders
cost at most $C_8^m exp(o(R))$
by page twenty-five and the series.

The kernel and first derivative
on $abs(z)<=6 C_8$ at arguments
$z-Y'_i$ have norms at most
$
             exp(O(L)) (1+1/abs(z-Y'_i))
$
away from these positions. This
and the behavior at each singularity
follow directly from the series.

#pagebreak()
= Lists with decreasing size

Fix $0<epsilon<min(c_3,c_8)/10$.
Write
$
 I_l={i " inner":v_(i,0)>=exp(-epsilon m_l)}, \
 F_l=F_(I_l), quad V_l=log norm((F_l,exp(-n))).
$
Here $V_l$ without a sign denotes a
logarithm. We have
$
   * in I_(K_+), quad card I_(K_+)=O(R), quad
                       g_i<=P r_l quad (i in I_l)            quad (25)
$
for a sufficiently large fixed $P$.
Indeed page twenty-four and (4)
give the first and last claims.
At $l=K_+$ use $u^(1-sigma/2)$ in
(21) to get $u=O(1)$ and apply (3).

Throughout $abs(z)<=6 C_8$ outside
disks of radius $n^(-4)$ at all
inner positions we have
$
        V_l<=o(R), quad
        norm(F_l-F_k)<=exp(-epsilon m_k+o(R)) quad (k>=l).
$
This follows from page twenty-eight
since $norm(v_i)<=2 v_(i,0)$ and
$L+log n=o(R)$. The difference bound
also holds starting with the full
inner field. Thus by (24)
$
          V_l<=-epsilon m_l+o(R) quad (abs(z)=5 C_8).        quad (26)
$

By page twenty-seven of the #lt
$V_l$ has a continuous correction of
size $O(L+L^2)=o(R)$ making it
subharmonic off its sources in
$abs(z)<6 C_8$. Indeed off the poles
$norm(db F_l)<=L norm(F_l)$ and
the estimate of the #tw applies.
Here and below the errors are uniform
over all the indices.

#pagebreak()
= Charges for the strips

At each distinct position $Z$ of
sources of $F_l$ we have
$
 lim_(z->Z) (z-Z) F_(l)(z)=frac(1,4 pi L)
                      (0,sum_(i in I_l,Y'_i=Z) v_i).        quad (27)
$
The sum has positive first coordinate.
Thus a further addition of
$log abs(z-Z)$ at each position gives
a continuous subharmonic extension
there by the kernel expansion.

Take $xi$ between $2 L_+^(-2)$ and
$3 L_+^(-2)$ such that the line
$
                    X(z)=Re z-y_*-xi=0
$
misses all the excluded disks. Such
a choice exists by $L_+=n^(o(1))$.
Write $t(z)=Im(z-Y'_*)$.

Use $P$ in (25) increased to be at
least $8 C_8+4$. For the same $P$
as in (5) put
$
 e_l=frac(1,m_l) sum_(i:g_i<=P r_l)
      H_(P)(frac(y_i-y_*,s_l)) D(frac(Z_i-Z_*,s_l)).
$
Thus $sum_l e_l=o(1)$. Every source
in $0<X(z)<8 C_8 s_l$ of $F_l$
has a contributing label with
$
           0<X(Y'_i)<y_i-y_*<=P s_l .
$
Moreover $t(Y'_i)=c_(a)(Z_i-Z_*)$
and $c_a>=1/2$. Consequently
$
 sum_Z min(1,frac(X(Z),s_l)) D(frac(t(Z),s_l))
                         <=4 e_l m_l                        quad (28)
$
for any subset of such distinct
source positions. There is no
multiplicity charged at a repeated
position.


#pagebreak()
= Continuing a single Green function

We need bounds on what a Green
function contributes after passage
to a smaller strip. In coordinates
$(X,t)$ let a source have coordinates
$(b',q)$, $0<b'<=8 C_8 s$. Put
$
  G_(b',q)(X,t)=frac(1,2) log
            frac((X+b')^2+(t-q)^2,(X-b')^2+(t-q)^2).
$
This is the Green function for
$X>0$ with the indicated pole,
nonnegative and zero on $X=0$.

Fix $3s/8<=d'<=s/2$ with $d'!=b'$.
Continue its data on $X=d'$
harmonically to $0<X<d'$ with
zero data on $X=0$, using the kernel
$
      K(X,t)=frac(1,2 d')
            frac(sin(pi X/d'),cosh(pi t/d')+cos(pi X/d')).
$
That is, convolve in $t$ with
$G_(b',q)(d',dot)$. Denote the result
by $U$. The formula follows by
mapping the strip to the upper
half-plane by $exp(frac(pi(t+ii X),d'))$.
On the negative half of the real
axis use the prescribed data and
on the positive half zero.
The ordinary Poisson kernel and
the derivative of the boundary
map give the stated expression.

These are continuous bounded data
for each fixed input with $b'!=d'$,
tending to zero at both ends.
Thus the extension is nonnegative
and continuous up to both sides.
We claim for $0<X<=d'/2$
$
       U(X,t)<=C_9 frac(X,s)
                  min(1,frac(b',s)) D(frac(t-q,s)).          quad (29)
$
The constant can depend on $C_8$
but is independent of the distance
from the pole to the data line.

#pagebreak()
= Bounds preserving the location

In fact the line integral of
$G_(b',q)(d',t)$ in $t$ is
$
                  pi(d'+b'-abs(d'-b')).
$
Integrate $a/(a^2+(t-q)^2)$ first in
$a$ from $abs(d'-b')$ to $d'+b'$,
or first in $t$ using nonnegativity.
For $abs(t-q)>=s$ the log formula
also gives the bound $2 d' b'/(t-q)^2$.

When $X<=d'/2$ the kernel $K$ is at
most
$
              C_(10) frac(X,s^2) D(t/s)
$
by the sine and hyperbolic cosine.
For $abs(t-q)<=2s$ use the line
integral of the data. Otherwise split
the convolution at
$abs(t'-q)=abs(t-q)/2$ with $t'$
the data coordinate. Inside use the
kernel bound at distance at least
$abs(t-q)/2$ and the line integral.
Outside use the tail estimate of the
data and the integral bound $O(X/s)$
on the kernel. Since $b'<=8 C_8 s$
this proves (29).

For the Green function itself, any
fixed rectangle
$
    0<X<C_(11) s, quad abs(t)<=C_(11) s
$
has average at most
$
                 C_(12) min(1,b'/s) D(q/s).                 quad (30)
$
For $abs(q)<2(C_(11)+1)s$ use the
same line integral at each $X$,
with $X$ in place of $d'$, ignoring
the single exceptional abscissa.
For larger $abs(q)$ use the tail
bound with $X$ in place of $d'$.
Constants may depend on $C_(11)>0$.

We will use (29) for all earlier
strips and (30) for the last one
under consideration.

#pagebreak()
= Propagation with harmonic extensions

Take $d_0=8 C_8$ and
$3 s_l/4<=d_l<=s_l$ for $1<=l<=K_+$,
with all lines $X=d_l$ missing the
excluded disks. Their choice is
possible by the scale bounds.
Write $G_l$ for the sum of the Green
functions of sources of $F_l$ in
$0<X<d_l$, one per distinct position.
Write $U_l$ for the sum of their
extensions with $s=s_l,d'=d_(l+1)$
as on page thirty-one if $l<K_+$.
Thus $U_l$ is harmonic in the next
strip and all narrower strips.

Set $p=epsilon/(100 C_8)$. We prove
for $p/2<=p_l<=p$ the estimates
$
 V_l<=-p_l m_0 d_l+sum_(k<l) U_k                             quad (31)
$
on $X=d_l$ inside the closed disk
$abs(z)<=5 C_8$. This holds initially
with $p_0=p$ since the line misses
the disk. Given (31), in
$0<X<d_l$, $abs(z)<5 C_8$ off
the sources we obtain
$
 V_l<=-p_l m_0 X+alpha_n R+sum_(k<l) U_k+G_l,               quad (32)
$
where $alpha_n>=0$ tends to zero
uniformly.

Indeed the linear upper bound on
the right side of the strip uses
(31), that on the left uses page
twenty-nine and on the circular
boundary use (26), since
$p m_0 d_l<=8 C_8 p m_l$.
The harmonic extensions and Green
functions are nonnegative throughout.
Subtracting $G_l$ after the continuous
correction of page twenty-nine
removes the singularities by (27).
Now use the maximum principle,
absorbing the errors on both sides
in $alpha_n R$.

#pagebreak()
= Changing lists

To pass from (32) to the next
line bound, note that $G_l=U_l$
on $X=d_(l+1)$. Also
$
 V_(l+1)<=log 2 + max(V_l,-epsilon m_(l+1)+alpha_n R)
$
on this line in the disk by page
twenty-nine, enlarging the common
$alpha_n$ if necessary. Since
$
       p_l m_0 d_(l+1)<=p m_(l+1)<epsilon m_(l+1),
$
we may take
$
          p_(l+1)=p_l-frac(alpha_n R+log 2,m_0 d_(l+1)).
$
The total decrease is $o(1)$ since
$m_0 d_(l+1)>=3 m_(l+1)/4$ and the
$m_l$ decrease geometrically to $R$.
This proves (31) and (32) for the
whole range for large $n$.

Use coordinates in the final disk
$
             z=Y'_*+a_7 w/L, quad abs(w)<1,
$
where $0<a_7<1/100$ is fixed.
We apply (32) at $l=K$, so
$
          s_K=1/L, quad Q R<=m_K<2 Q R.
$
For every compact subset of
$abs(w)<1$, $Re w>0$, the corresponding
points have $X$ between fixed
positive multiples of $1/L$ for
large $n$ since $xi=o(1/L)$.
Also $X<=a_7/L$ and $abs(t)<=a_7/L$.
They lie in the stated domain, apart
from the finite source set, with
$X<=d_(k+1)/2$ for every $k<K$.

This gap to the data lines is why
we can measure a pole's earlier cost
by its location along the strip,
even if a line came very close to
that pole.

#pagebreak()
= Returning to the smallest list

For $k<K$ apply (29) to each term
of $U_k$ at our points. A displacement
of the argument of $D$ by a bounded
amount changes its value by at most
a bounded factor. Thus by (28)
$
           U_k<=C_(13) frac(X,s_k) e_k m_k
                        =C_(13) X m_0 e_k.
$
These sum to $o(X m_0)$ by (5).
For $G_K$ apply (30) with $s=1/L$
and a fixed rectangle containing
the points. Its integral in the
$w$ coordinates over the compact
set costs $O(e_K m_K)=o(m_K)$ by
(28) and the constant area ratio
after rescaling.

The first term in (32) is at most
$-c_9 m_K$ with $c_9>0$ depending
on the compact set. Hence on that
set $V_K<=-c_9 m_K/2$ apart from
a set of area tending to zero.
The disks excluded on page
twenty-nine have area
$O(n^(-7) L^2)=o(1)$ and total radii
$o(1)$ in these same coordinates.
Since $m_K/R>=Q->infinity$, the
difference estimate there gives
$
                frac(V_(K_+)(z),R)<=-epsilon+o(1)           quad (33)
$
in measure on every such compact
set. The tolerance $epsilon$ is
independent of the compact set.

Here $V_(K_+)$ comes from one fixed
field for this last disk. We have
a global upper bound $o(R)$ on
this logarithm off the excluded
disks by page twenty-nine, and
(25) gives at most $O(R)$ poles.
The distinguished pole has
$v_(*,0)>=exp(-o(R))$.


#pagebreak()
= Contradiction from positive residues

We now have exactly the inputs to
pages thirty-two through thirty-five
of the #lt. On the disk of page
thirty-four here multiply $F_(K_+)$
by the continuous matrix within
$1/10$ of the identity there constructed
by the Cauchy integral. Its contraction
factor is at most $4 a_7$ by the first
derivative bound on page twenty-nine.
The result is meromorphic.

In $w$ coordinates take $4 pi a_7$
times coordinate zero of the second
block. Its residues have real part
at least $4/5$ of the corresponding
sum of $v_(i,0)$ by (27) and
$norm(v_i)<=2 v_(i,0)$, including at
coincident sources. In particular
the pole at zero has a residue with
real part at least $exp(-o(R))$.
The scalar log modulus divided by
$R$ satisfies (33) in measure and
has upper bound $o(1)$ off disks of
total radii tending to zero.

As proved there, these properties
are incompatible. In brief the
normalized logarithms converge after
selection in area and uniformly on
almost every centered circle in a
smaller disk, using the pole count
and the residue lower bound.
The limit is at most zero, is at
most $-epsilon$ in the open right
half almost everywhere and has
maximum at least zero on almost
every such circle by the residues.
Its negative Laplacian part has
no atom at zero after cancellation.
Removing this part on arbitrarily
small disks and using the Poisson
bound contradicts the circle maxima
by the averaging on page thirty-five
there.

This proves (2).

#pagebreak()
= Other axes

Under either set of hypotheses on
page two of the #aj, impose page one
here on the chosen list with its
axis and normalization. Then (2)
holds for the whole array including
the allowed complex weights on the
other lists.

Indeed under failure we may use (7)
or (8) of that proof on the chosen
list over degrees from a sufficiently
small positive multiple of $n$ through
$eta n$. In the pressure construction
on page twenty-one here, use the
high-degree scalar contour described
on page thirty-six of the #lt.
Its Laurent subtraction is permitted
by the fixed positive order divided
by $n$ at the zero center, and the
scalar errors still beat every
fixed exponential.

Use a starting multiple below
$frac(beta_(*),4)$ also in the harmonic
tests. Page twenty-seven controls
all lower terms after the rigid
motion. The remaining coefficient
cost $exp(O(n))$ is absorbed even by
$exp(-c n sqrt(log n))$ for any fixed
$c>0$, giving the same contradiction.

For example the chosen list can lie
in a tube of radius
$
                 h=frac(exp(frac(log n,log log n)),n)
$
with the witness on page one, and
the other lists on a bounded number
of tubes of radius $n^(-1/4)$ around
axes making fixed nonzero angles
with the chosen line. With total
absolute weight of the other lists
bounded by $exp(O(n))$, the conditions
of the #aj on separation and relative
width hold by using $zeta=1/8$ there.
No spacing is required along or
across any of these tubes.

#pagebreak()
= An input for sign transport

In the notation of page two of
the #sl take the inverse positions
and coefficients
$
       a_i=frac(R(p_i-p_j),d_i^2), quad c_i=frac(q_i,d_i).
$
Here $R$ denotes the exterior scale
there. If the $c_i$ are positive
with sum at least $exp(-o(n log n))$
and after division by that sum
page one here holds, we get the
moment condition (2) of that result
for every fixed
$
                  E=c' n log(n+2), quad c'>0 .
$
The same applies using the other
axes on page thirty-seven with the
normalizing sum taken on the chosen
positive list and all coefficients
divided by that same sum.

Thus on any chart satisfying the
remaining hypotheses there, including
the branch and potential conditions
throughout the motion, we obtain its
packet estimate. In particular the
common list of possible packets in
that estimate has size at most
$
                   exp(O(sqrt(n) (log(n+2))^(7/2))).
$
This is a local estimate. It does
not bound returns to the chart or
give a general count of physical
equilibria.

The proof uses $log N=o(log n)$
in two ways. In the selection the
cost of changes across the diagonal
divided by the number of available
axial levels must tend to zero.
In the analysis we used powers of
$N$ of fixed but possibly large
exponent, in particular to control
the derivative vectors on all the
required windows. No fixed positive
power of $n$ for $N$ is justified by
these arguments in general.
