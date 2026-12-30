#set document(title: "One active charge on a Coulomb Green domain")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let gj = link("maxwell-green-jets.typ")[Green jet test]
#let sh = link("maxwell-active-shells.typ")[active shell estimates]
#let pd = link("maxwell-positive-dispersion.typ")[positive dispersion argument]
#let pm = link("maxwell-positive-moments.typ")[positive moment theorem]
#let ii = math.upright("i")
#let card = math.op("card")
#let diam = math.op("diam")
#let pr = math.op("Pr")

= One active charge

A very weak charge makes a substantial
contribution to the field at a complex point
of a Coulomb distance graph. Assume there are
many choices of this point separated at the
scale of subsequent motion. At some choice,
one of the other distances can be used as a
pivot. An exit estimate for the signs follows,
with arbitrarily small fixed cost per site
in the exponent.

The selection uses the geometry of the null
cone. Two labels at which the accuracy of
the pivot would be inadequate can cause
this problem together only close to two
prescribed points. The steering step after
selection uses harmonic logarithms of the
*actual* distances. The error in comparing
them to the pivot can be as large as their
starting values, even up to subpolynomial
factors. The pivot need never grow.

We apply the estimate on Green domains of
the polar curve. A single very weak charge
can be active through only a small part of
a shell at a suitable scale. We give such
a scale for positive charges with arbitrary
strength ratios, conditional on having
exponentially many real equilibria. There
is also a local version for complex charges.

These are paper results. They leave open
passage through a shell with no active
weak charge on much of it.

#pagebreak()
= Motion and contributions

Let $n$ tend to infinity, allowing subsequences.
Use $n$ real sites $p_i$ in the unit ball of
three-space with nonzero complex strengths
normalized by $abs(q_1)=max_i abs(q_i)=1$.
Suppose each four distinct columns among
$
             (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$
for fixed $A>=1$. Write
$ell=log(n+2)$ and $D_i=-log abs(q_i)$.
Use Hermitian norms and bilinear products.

Take holomorphic motion on a compact bordered
Riemann surface with connected interior and
nonempty boundary, with the coordinates
continuous up to the boundary. Use
$
 b_i=p_i-p_1, quad u=z dot z, \
 G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 A_i=frac(q_i (z-u b_i),v_i^3), quad
               H=sum_i (A_i,A_i times b_i) .
$
Require $norm(H)<=3$ throughout. As on page
eight of the #sh, by the #pa we have
$
     norm(z)+max_i (norm(A_i)+abs(G_i))<=n^C, \
               card {i:abs(G_i)<n^(-C)}<=3 .                quad (1)
$
Throughout, polynomial bounds mean $n^C$
with fixed exponents, allowed to increase.

A packet specifies an open half-plane through
zero for each $v_i$. We study packets at exit
by harmonic measure.

#pagebreak()
= An active label

Use a label $j$ and numbers $a,b$ with
$
                0<=a<b, quad a+ell=o(b), quad b=o(D_j) .
$
Thus $j!=1$ for large $n$. A launch is active
if $norm(A_j)>=e^(-a)$. From an active launch
stop at first arrival at $norm(A_j)=e^(-b)$ or
at exit. By the argument for (R) of the #sh,
the probability of the first wall, ties included,
is
$
                 <=frac(a+C ell,b+C ell)=o(1) .              quad (2)
$
Indeed apply optional stopping to the logarithm
of a norm-one linear functional of $A_j$
attaining its norm at launch, stopping also
at modulus $e^(-b)$ for this functional.
The bounds are polynomial at the upper end
by (1). On the whole stopped motion,
$
                 abs(G_j)<=exp(-D_j/2)=n^(-omega(1))         quad (3)
$
by (1) and the definition of $A_j$. Here
$n^(-omega(1))$ denotes a quantity smaller
in modulus than every fixed inverse power.

One may prescribe an open set $V$ such that
all motions under consideration start in it
and run there up to this stop. Bounds during
the motion are required through the stop.
For example use the union of the relevant
components of $norm(A_j)>e^(-b)$, with
bounds on their closures. There is no lower
bound on the final exit value of $norm(A_j)$
required in the sign conclusion.

#pagebreak()
= Two choices of coordinates

Use either of the following conventions.
In both write $U$ for a scalar, $Z$ for a
three-vector, and $y_l$ for real sites
with positive multipliers $k_l$. In the
ordinary convention take all labels and put
$
   y_l=p_l, quad k_l=1, quad U=u, quad
                            Z=z-u b_j .
$
In the inverted convention drop label one
and take
$
  k_l=norm(b_l)^2, quad y_l=b_l/k_l, quad
                U=1, quad Z=z-y_j .
$
In either convention all quantities have
polynomial bounds, as do $1/k_l$ and
$1/norm(y_l-y_m)$ for distinct sites.
Indeed the site gaps are bounded below by
an inverse power by the column assumption,
and inversion divides the gap by the product
of the two lengths from the center.

Direct expansion gives
$
 Z dot Z=U G_j/k_j, \
 frac(G_l,k_l)=frac(G_j,k_j)-2(y_l-y_j) dot Z
                                  +norm(y_l-y_j)^2 U .       quad (4)
$
For example in the inverted convention
$G_l/k_l=(z-y_l) dot (z-y_l)$.
At a launch with $U!=0$ put
$
                             zeta=Z/U .
$
This gives $X-p_j$ for ordinary position
$X=p_1+z/u$, or $z-y_j$ in the inverted
convention. We allow $U=0$ during the
subsequent motion.

#pagebreak()
= The scale condition

Use a radius $R>0$, a complex three-vector $d$
and a real harmonic function $h$ on $V$,
continuous through the stop. Require
$R,1/R,norm(d)$ polynomially bounded and
throughout the stopped region
$
   e^(-h)<=n^C, quad
   e^(-h) (abs(U)+norm(Z-d U)/R)<=n^(o(1)) .                quad (5)
$
For a family of launches require at each
$
 abs(U)>=n^(-C), quad e^(-h) abs(U)>=n^(-o(1)) .            quad (6)
$
The bounds and all asymptotic hypotheses are
uniform. For example in the inverted convention
one can take $h=0$ when displacements from
$d$ stay at most $R n^(o(1))$.

Take $m->infinity$ active launches $Q_s$
satisfying (6), with
$
      norm(zeta(Q_s)-zeta(Q_t))>=R n^(-o(1))
                              quad (s!=t).                   quad (7)
$
There is no need for a path joining them
within the active set. It suffices for any
one real function of $zeta$ of Lipschitz
constant one to range over an interval of
length $R n^(-o(1))$ on the eligible launches.
Use a slowly growing number of equally
spaced values. In particular, radial motion
may be measured about a center other than
the site of the active charge.

#pagebreak()
= Pivot estimate

*Theorem 1.* Under (1) through (7) one can
choose a launch $Q$ among these $m$ so that
for every fixed $epsilon>0$ the following
holds for large $n$. A common list of at
most $exp(epsilon n)$ packets captures exit
probability at least
$
                              p_*>0
$
from $Q$ and from the nearby starts specified
below. The constant depends only on $epsilon$
and fixed polynomial exponents. The list can
depend on $Q$.

The nearby starts are active launches satisfying
(6) in the same setup, with
$
             norm(z-z(Q))<=exp(-n) .
$
Prescribe there the branches at $Q$ of all
$v_l$ with $abs(G_l (Q))>=n^(-C_0)$, continuing
over this ball. Here $C_0$ is any sufficiently
large fixed exponent in (1), before choosing
the other polynomial bounds in the proof.
The remaining signs may be arbitrary.

One may also use a larger value of $a$ for
these starts if it satisfies the same little
$o$ condition. The constancy of the list
requires no regularity of projection from
the surface to $z$.

The proof occupies the next several pages.
It suffices to have (5) on all stopped
motions from the specified starts, with
harmonicity until the stop and continuity
through it. In particular one can combine
different components, using the same $R,d$.

#pagebreak()
= Linear forms and bad pairs

For every label of the convention other
than $j$ put
$
   r_l=norm(y_l-y_j), quad e_l=(y_l-y_j)/r_l, \
   L_l=-frac(G_l,2k_l r_l)
       =e_l dot Z-frac(r_l,2) U-frac(G_j,2 k_j r_l) .         quad (8)
$
Use
$
      delta_(l k)=min_(sigma in {plus.minus 1})
                                      norm(e_l-sigma e_k) .
$
At a candidate $Q_s$ discard $j$, label
one and all labels with $abs(G_l)<n^(-C_0)$.
This costs at most five labels. For each
remaining one let
$
                       M_l=abs(L_l/U)
$
at this candidate. These have polynomial
upper and inverse bounds. Equations (3), (4),
(6) and (8) give
$
   zeta dot zeta=n^(-omega(1)), quad
     abs(e_l dot zeta-r_l/2)<=M_l+n^(-omega(1)) .            quad (9)
$

Write $lambda R$ for the minimum separation
in (7), capped at $R$, and put $t=lambda/ell$.
Then $1/t<=n^(o(1))$. Call an unordered pair
of remaining labels bad here if
$
               max(M_l,M_k)< t R delta_(l k) .                quad (10)
$
The threshold is relative to the difference
of the two directions up to sign. Nearly
parallel directions must be treated with
this same accuracy.

#pagebreak()
= Two possible points

Fix a pair that is bad at a candidate. Its directions
are linearly independent by (10). The projection
of $zeta$ onto their real plane, extended
complex linearly, is within $C t R$ of the real
vector $P$ in that plane determined by
$
                   e_l dot P=r_l/2, quad e_k dot P=r_k/2 .
$
Indeed the smaller singular value of these
rows on the plane is
$
           sqrt(1-abs(e_l dot e_k))=delta_(l k)/sqrt(2) .
$
In (9) the error smaller than every inverse power is smaller
than each $M_l$.

Let $N$ be a real unit normal, write
$zeta=P+E+alpha N$ with $E$ in the complex
plane and set $s=norm(P)$. Then by (9)
$
       abs((alpha-ii s)(alpha+ii s))<=C t R (s+t R) .
$
If $s>=t R$ the larger factor has modulus
at least $s$, and otherwise take a square
root of the bound. In either case
$
      min_(sigma in {plus.minus 1})
              norm(zeta-(P+sigma ii s N))<=C t R .           quad (11)
$
The constant is absolute. The linear
accuracy here also holds very close to the
vertex of the null cone.

The two points in (11) depend only on the
pair and the fixed marker $j$. Since $t R$
is at most the launch separation divided by
$ell$, any one pair can be bad at most twice
for large $n$.

#pagebreak()
= Choosing the pivot

Choose $Q$ with at most $n^2/m$ bad pairs
by averaging. From now on use the values
$M_l$ there. Discard vertices incident to
more than $n/sqrt(m)$ bad pairs, at most
$2n/sqrt(m)$ vertices. Among the remaining
vertices take a pivot $k$ minimizing $M_k$.
Discard all its bad neighbors. This costs
$o(n)$ labels in total, including the
initial discards. For each retained $l$ take
a sign $sigma_l$ attaining $delta_(l k)$,
with $sigma_k=1$. Then
$
    M_k<=M_l, quad norm(sigma_l e_l-e_k)<=M_l/(t R).          quad (12)
$
Define the complex constants
$
               B_l=e_l dot zeta(Q)-r_l/2 .
$
We have $abs(B_l)<=2 M_l$. At a variable
point of a stopped motion write
$
 L_l=e_l dot (Z-zeta(Q) U)+ B_l U-frac(G_j,2k_j r_l) .       quad (13)
$
By (5) and (6),
$
       e^(-h) norm(Z-zeta(Q) U)<=R n^(o(1)) .
$
In fact (5), (6) at $Q$ give
$norm(zeta(Q)-d)<=R n^(o(1))$. Put
$
                     f_l=e^(-h) abs(L_l) .
$
Every $log f_l$ is harmonic until the stop.
In particular we use no harmonic conjugate
and impose no condition on periods.

#pagebreak()
= What comparison gives

Equations (3), (5), (12), (13) give on all
these stopped motions
$
    e^(-h) abs(sigma_l L_l-L_k)<=n^(o(1)) M_l .              quad (14)
$
At each allowed start, including nearby ones,
$
                   n^(-o(1)) M_l<=f_l<=n^(o(1)) M_l .         quad (15)
$
Indeed $L_l/U$ varies negligibly relative to
its value at $Q$ by the polynomial bounds,
(6) and the prescribed small $z$ ball, and
$e^(-h) abs(U)$ is controlled at the start.
We have $f_k<=n^C$ everywhere through the
stop by (1) and (5).

A comparison just between the arguments
of $L_k$ and $L_l$ could fail in (14)
when $f_k$ is of order $M_l$ or smaller.
Instead we first control small values of
$f_l$ by optional stopping. The factors
$n^(o(1))$ in (14) and (15) are important
for the portion before the pivot grows
to the scale of $M_l$.

The sign record will use a fixed exponent
$beta=1/40$. For each retained label the
event of loss is that at some point through
the stop
$
                         f_l<=n^(-beta) M_l .                quad (16)
$
We show that, under a change of path law
of bounded cost, each loss has arbitrarily
small probability for large $n$.

#pagebreak()
= Forward motion in the pivot

For each start take $r=f_k$ there, and use
successive levels
$
                     R_i=r n^(i alpha)
$
for a small fixed $0<alpha<beta/10$.
End the list at the first $R_N$ above a
fixed polynomial bound for $f_k$ and all
$M_l$. Then $N<=C/alpha$ by (15).

Starting at $R_i$, run to the first of the
stop, $R_(i+1)$ and $R_(i-1)$, also using
$R_(-1)$ as defined by this formula.
Accept the stop including ties, or arrival
at the upper level. Ordinary conditional
probability of acceptance is at least $1/2$
by the bounded martingale $log f_k$, which
starts at the midpoint of its stopped range.
This includes the case of a constant pivot.
All motions use Brownian paths in a smooth
conformal metric, with almost sure finite
exit time from the bordered surface.

As on page four of the #sh, change the law
by conditioning each step on acceptance
given its starting history. The density is
the product of the acceptance indicators
divided by their conditional probabilities,
with factors one after stopping. It has
mean one and is at most $2^N$. The cost
in conditional probability on any block of
$h'$ steps, given the past, is at most
$2^(h')$. Later factors have conditional
mean one. Under this law the stop must occur
by step $N$, and the probability of the
extra wall in (2) remains $o(1)$.

#pagebreak()
= Before the relevant levels

For a retained $l$, take the index $i$ with
$
                 R_i<=M_l<R_(i+1) .
$
We have $-1<=i<N$ by (12), (15) for large
$n$, even though the initial level $r$ need
not coincide with $M_k$. Take the block of
steps starting at levels indexed from
$
                     max(0,i-1) quad "through" quad i+2 ,
$
cut short by the end of the list. If the
path stops earlier, omit the block.

Before this block, including arrival at
its initial level, $f_k<=M_l$ if any earlier
steps are needed. By (14),
$
                          f_l<=n^(o(1)) M_l .
$
Test whether $f_l$ reaches $n^(-alpha) M_l$
from above before or at this time, including
an early stop. For the ordinary law, stop on
this event or at the end of this portion,
including first rejection as an end. Optional
stopping of $log(f_l/M_l)$ and (15) give
probability at most
$
                    frac(o(log n),alpha log n)=o(1) .
$
In fact the initial value is at least
$-o(log n)$ and the upper bound is $o(log n)$.
For fixed $alpha$ the change of law over
all the steps still gives $o(1)$. When the
block starts at zero the required starting
bound follows directly from (15).

#pagebreak()
= The block of at most four steps

At entry, except for the preceding event,
$
                    f_l>=n^(-alpha) M_l .
$
During the block through the first rejection
or stop, or to its end,
$
             f_k<=n^(3alpha) M_l, quad
                          f_l<=2 n^(3alpha) M_l
$
for large $n$, by (14) and the choice of $i$.
Test for (16), stopping also on first loss.
The same logarithmic martingale bounds the
ordinary conditional loss probability by
$
                 frac(4alpha log n+log 2,beta log n) .
$
Under the changed law this costs a factor
of at most sixteen, independently of the
earlier steps.

If motion continues beyond the block, it
does so from $R_(i+3)$, hence with
$f_k>=R_(i+2)>n^alpha M_l$ for the rest
of the accepted steps. By (14) there is
then no loss. Thus the changed probability
of loss for any retained label is at most
$
                         64 alpha/beta+o(1) .
$
This bound uses only a fixed number of
steps for the main cost. In particular
it holds also for exit before a single
increase of the pivot.

Choose $0<eta<1/4$, then $alpha$ sufficiently
small. By expectation and (2), with changed
probability at least half we reach exit
without the extra wall and with at most
$eta n$ labels lost or discarded in all.
This gives ordinary probability at least
$2^(-1-ceil(C/alpha))$.

#pagebreak()
= Recording the signs

Partition the retained labels into dyadic
ranges $M<=M_l<2 M$. There are $O(log n)$.
In each range use rectangular grids for
$
                  sigma_l e_l, quad sigma_l B_l
$
in three and two real dimensions respectively,
with sides $n^(-2beta) M/R$ and $n^(-2beta) M$.
By (12) and the size of $B_l$ the number of
occupied cells in this range is at most
$
                          n^(10beta+o(1)) .
$
For two labels $l,m$ in one cell, (13) gives
throughout the stopped motion
$
          e^(-h) abs(sigma_l L_l-sigma_m L_m)
                                  <=n^(-2beta+o(1)) M .
$
If neither label was lost, the ratio of the
two signed terms stays within
$n^(-beta+o(1))$ of one throughout.

Record the lost and discarded set. For each
cell with a good label, fix a representative
$m$ by least index. Record the final direction
of $v_m$ to within $pi/8$. All other good
labels in that cell then have directions
determined to within $pi/8+o(1)$. Indeed
$v_l^2/v_m^2$ is a fixed nonzero multiple of
the indicated near-one ratio. The initial
branches are fixed to negligible angular
error for all starts. Taking continuous
square roots selects the same of the two
arcs throughout.

#pagebreak()
= Exit list

Eight choices suffice per representative and
per lost or discarded label. The resulting
windows are contained in open half-planes.
The grid and representatives, once the
exceptions are specified, are independent
of the starting point among the allowed
nearby starts. Thus the list size is at
most
$
         exp(n^(10beta+o(1)))
            sum_(h'=0)^(floor(eta n)) binom(n,h')8^(h') .
$
Since $10beta<1$, take $eta$ small enough
for the desired exponent. Together with
the probability just obtained this proves
Theorem 1.

Two features distinguish the estimate.
First, $G_l$ itself is used to control a
loss. The affine approximation in (13)
alone would give no protection against
cancellation by the pivot. Second, the
small error needed for fixing the signs
arises after grouping the coefficients.
The pivot comparison (14) never needs
such a small error.

We next transfer the estimate to a high
Green level, checking the persistence of
activity without a lower bound on the
strengths. The test will apply at complex
points and on arbitrary sign sheets of a
single component.

#pagebreak()
= Comparison across Green levels

Take the normalized polar curve and regular
domain $Omega={norm(H)<r}$, $1<r<2$, of the
#pa. Mark one point for each physical equilibrium,
as in the #gc, and take $g$ the sum of their
positive Green functions on $Omega$ with
singularities $-log abs(t)$ in local parameters.
For fixed $c>0$ use two regular levels with
$
           e^(c n)<=F_0, quad F_1>=e^(c n) F_0 .
$
Let $B_1$ be a component of $g>F_1$ and
$B_0$ the component of $g>F_0$ containing
it. Assume
$
                        diam z(B_1)>=n^(-C) .                quad (17)
$
The #gc gives $norm(H)<=2 exp(-F_i)$ on
$overline(B_i)$.

Recall the one-launch comparison (13) of
the #sh. At any $Q in B_1$ take in $B_0$
the part $W$ over the closed $z$ ball
of radius $exp(-n^K)$ about $z(Q)$, with
the prescriptions of Theorem 1 for the
ordinary branches, where $K>=1$ is any
sufficiently large fixed constant. If the
probability of exit from $B_0$ in a common
union of $M$ packets is at least $p$ from
every point of $W$, then
$
             F_1-F_0<=n^(C') (1+F_0) M/p .                  quad (18)
$
Indeed that argument only uses (17), the
two levels and the packet flux bound (5)
of the #gc. The factor $n^(C')$ includes
the log inverse radius of the ball. Thus
$M/p<=e^(c n/2)$ is impossible for large $n$.

#pagebreak()
= Persistence over the comparison ball

Suppose the launch at $Q$ satisfies
$
                  norm(A_j)>=e^(-a), quad a<=n^C
$
with $a+ell=o(D_j)$. Then throughout $W$,
for sufficiently large $C_0$ followed by
sufficiently large $K$, we have
$
                           norm(A_j)>=e^(-a)/2 .             quad (19)
$
There is no upper bound on $D_j$ needed.

Put aside the labels with $abs(G_l (Q))<
n^(-C_0)$. They include $j$ by (3). All
other $A_l$ and their first derivatives in
$z$ have polynomial bounds throughout the ball
on their prescribed branches. Thus by the
first three entries of $H$ the sum of the
put-aside $A_l$ varies within $W$ by at
most
$
               n^C (exp(-n^K)+exp(-F_0)) .                  quad (20)
$
This proves (19) if only one label was put
aside. In particular no inverse bound on the
distance to a vertex is needed in this case.

Suppose instead two or three labels are
put aside. We will recover individual vectors
from the full six entries of the field.
We need a polynomial left inverse for the
columns
$
                     T_l=(z-u b_l,z times b_l) .
$
This requires care near $u=0$ even when the
positions of the sites have good margins.

#pagebreak()
= Independence in both ranges

At points of the comparison ball with
$abs(u)>=n^(-P)$ for a fixed large $P$,
consider the ordinary position. Write $X=p_1+z/u$. Then
$
  (X-p_l) dot (X-p_m)
  =1/2 lr((frac(G_l+G_m,u)-norm(p_l-p_m)^2)) .
$
The matrix of these products has polynomial
inverse on this range. With the small terms
dropped its determinant is the negative
square of one off-diagonal entry or twice
the product of the three. Use the site gaps
and take $C_0$ sufficiently large after $P$.
The first three entries $u(X-p_l)$ therefore
suffice, using the Gram inverse.

For smaller $abs(u)$, denote one put-aside
index by $l_0$. The identities for $G_l$
give
$
    abs(1-2z dot b_(l_0))<=C n^(-P), \
    abs(z dot (b_l-b_(l_0)))<=C n^(-P)
$
on the ball. The real span $S$ of the
differences has a basis of these differences
with polynomial inverse bound. Indeed the
columns $(1,b_l)$ have a least singular
value bounded below by an inverse power,
by including the column at infinity in the
four-column hypothesis to cancel the final
row and translating. This also covers just
two labels by extension.

Thus $norm(z)$ is bounded below by a positive
constant and the projection of $z$ onto the
complexification of $S$ has norm at most
$n^C n^(-P)$ with $C$ independent of $P$.

#pagebreak()
= The small range and the comparison

For a complex linear combination write
$
       a'=sum_l lambda_l, quad b'=sum_l lambda_l b_l .
$
The combination of $T_l$ has output
$(a'z-u b',z times b')$. First set the term
$u b'$ to zero. The first block then recovers
$a'$ with bounded cost. In the second block
subtract $a' z times b_(l_0)$ to obtain the
cross product of $z$ with
$b'-a'b_(l_0)$, which belongs to the
complexification of $S$.

For a vector $w$ in this space,
$
 norm(z times w)^2=norm(z)^2 norm(w)^2
                                  -abs(overline(z) dot w)^2
                         >=c' norm(w)^2
$
by the small projection just proved, for
$P$ sufficiently large. This recovers $b'$
and hence all coefficients with polynomial
cost independent of $P$. The deleted term
has operator norm $O(n^(-P))$, absorbed
by taking $P$ large. This completes the
left inverse estimate.

The full sum of the put-aside six-entry
contributions varies by (20) as well.
Use the polynomial left inverse at $Q$.
At any point of $W$ the coefficients $q_l/v_l^3$
are polynomially bounded by (1) and the
left inverse estimate there. Replacing its
columns by those at $Q$ thus costs at most
$n^C exp(-n^K)$. Apply the left inverse
at $Q$ and multiply by the first blocks
to get (20) for each $A_l$, increasing
the polynomial. This gives (19).

#pagebreak()
= Concentration in a Green component

*Theorem 2.* Assume (17) and the Green level
conditions on page sixteen. Choose a label $j$,
parameters $a,b$ as on page three with $a<=n^C$,
and a set $Lambda subset.eq B_1$ of active
launches. In either coordinate convention
assume (5) on the stopped motions in $B_0$
from all these points and their comparison
sets $W$. Require (6) at all these starts.
Then for some fixed $delta>0$ and integer $M$
the set
$
                   {zeta(Q):Q in Lambda}
$
is covered by at most $M$ balls of radius
$R n^(-delta)$ for all large $n$.

Indeed, otherwise take a subsequence with
arbitrarily slowly growing numbers of points
as in (7). More explicitly, at stage $m$
take a failure for $M=m$, $delta=1/m$
and choose $m+1$ points successively outside
the preceding balls. Use (19) for the nearby
launches, increasing $a$ by $log 2$. Apply
Theorem 1 with $epsilon=c/4$ at the selected
point. This contradicts (18).

The statement is sequential. If the sets and
bounds are uniform over several eligible
labels or components, one may choose $M,delta$
uniformly as well, by the same subsequence
argument. A connected subset has diameter
at most $2M R n^(-delta)$ in these coordinates.
In particular no connected eligible active set for
one label can traverse a shell of relative
width $n^(-o(1))$.

#pagebreak()
= A local application in inversion coordinates

For example in the inverted convention use
$d=z_*-y_j$ and $h=0$. Fix a center $z_*$
of polynomial size. Take the union of
components of
$
                     norm(A_j)>e^(-b)
$
in $B_0$ meeting the eligible launches, and
also those meeting their comparison sets.
If its projection is within $R$ of $z_*$
then Theorem 2 confines the active launches
in $B_1$ to boundedly many balls of radius
$R n^(-delta)$ in $z$. This works with
arbitrarily small charges.

For comparison, if there is even one launch
as in this example, that union cannot be
contained in a $z$ ball of sufficiently
small inverse polynomial radius. Otherwise
on the union all labels with $abs(G_l (Q))>=
n^(-C_0)$ at this launch have fixed branches
on each path from the comparison set to
the stop, by (1) and polynomial derivative
bounds on $G_l$. The remaining at most three
labels can be covered by constantly many
packets. By (2), (19) the probability of
such an exit tends to one, contradicting
(18).

These two statements concern different
levels and different thresholds of activity.
They give no lower bound here on the ratio
of the diameter at the higher level to that
at the lower one. We next give a normalization
that does not need the diameter at the lower
level in ordinary positions.

#pagebreak()
= Positive charges and a physical scale

Suppose all charges are positive and on some
sequence at least $exp(c_0 n)$ distinct real
equilibria occur, for a fixed $c_0>0$.
We can also use this hypothesis on a specified
subset of equilibria. Keep all physical
marks in the definition of $g$. Take for
example $c=c_0/5$ and regular $F_i$ between
$exp((2i+1)c n)$ and twice that for $i=0,1$.

We will obtain, along a subsequence, a
specified equilibrium $x$ in the counted
set with a mark in $B_1$ satisfying (17).
Here and below the mark over $x$ has
$
   z=frac(x-p_1,r_1^2), quad v_i=r_i/r_1, quad
                          r_i=norm(x-p_i) .
$
Use $r_i$ now for these physical distances.
Define
$
 h_B=min(1,min_(i:q_i>=n^(-B)) r_i), \
 gamma_B=lim_(n->infinity) frac(log(1/h_B),log n)
                   quad (B=1,2,...), \
 gamma_*=sup_B gamma_B, quad rho=n^(-gamma_*) .               quad (21)
$
We take subsequences so that these limits exist
and show $gamma_*<infinity$.

*Theorem 3.* For these $x,B_1,rho$ take any
$E>0$, $0<=a<=n^C$ with $a+ell=o(E)$.
Fix any $K_n>=1$ with $K_n<=n^(o(1))$. In
ordinary positions with $norm(X-x)<=K_n rho$,
the projections $X$ of points in $B_1$ with
$norm(A_j)>=e^(-a)$ for any one fixed label
$D_j>=E$ lie in boundedly many balls of radius
$rho n^(-delta)$, for some $delta>0$, uniformly
in the label.

#pagebreak()
= Choosing the equilibrium

Theorem 1 of the #gc allows us to avoid at
most $(1+F_1)n^C$ marks and have (17). Also
avoid the $exp(n^(5/6+o(1)))$ exceptional
starts on page five of the #pd, using the
#gj. Thus we can choose $x$ in the counted
set. Take the subsequence and label set $I$
of pages five and six of the #pd. It retains
all labels or omits just the nearest, and
$
     min_(i in I) r_i>=n^(-C), quad
       {i:q_i>=n^(-B)} subset.eq I
$
eventually for every fixed $B$. For the last
assertion, when a label is omitted its distance
is smaller than every inverse power along
this subsequence, hence so is its charge by
the distance bounds at the mark. This gives
the finite upper bound in (21) after taking
a diagonal subsequence over integers $B$.
By positivity $norm(x)<=1$ and all $r_i<=2$.

For every fixed positive integer $d$ and
fixed complex null vector $v$,
$
     sum_(i in I) frac(q_i,r_i)
            lr((v dot frac(p_i-x,r_i^2)))^d=n^(-omega(1))    quad (22)
$
by (5) of the #pd. Here one may take all
such $v$ at once because the fixed-order
Taylor coefficients there are controlled.
The use of (22) below is through positivity
and even degrees.

#pagebreak()
= Trimming before choosing weights

Choose integers $B_n->infinity$ so slowly
that $h_(B_n)>=rho n^(-o(1))$, and restrict
$I$ further to $I_0={i in I:q_i>=n^(-B_n)}$.
This preserves (22), since each deleted term
is bounded for fixed $v,d$ by $n^(-B_n+O_d (1))$
up to a constant. In particular
$
                   min_(i in I_0) r_i>=rho n^(-o(1)).         quad (23)
$
The point of trimming is to ensure an upper
bound on the harmonic reference near $x$.

Use the coordinates
$
   Y=z+u p_1, quad T=1+2p_1 dot z+u norm(p_1)^2, \
   M_R=norm(lr((u,frac(Y-u x,R),
                    frac(T-2Y dot x+u norm(x)^2,R^2)))) .
$
We claim there is a harmonic $h$ on $Omega$,
continuous on its closure, with
$
                h>=log M_rho-o(ell)                           quad (24)
$
throughout, and for each $K_n<=n^(o(1))$
as in Theorem 3,
$
 h<=log abs(u)+o(ell) quad "when" quad
        u!=0, quad norm(X-x)<=K_n rho .                      quad (25)
$
In particular $h$ is a single reference
on the whole domain for this $x$, with no
branch choice in it.

#pagebreak()
= The lower bound

For fixed positive integer $B$ and fixed
$epsilon>0$ take $R=min(1,n^epsilon h_B)$
and $I'={i in I_0:r_i<=2R}$. Apply the
#pm to the positions $R(p_i-x)/r_i^2$ on
$I'$ and strengths divided by their maximum
there. This maximum is at least $n^(-B)$.
Indeed if $R=1$ all labels of $I_0$ occur,
and otherwise use a label at distance $h_B$.

As on page seven of the #pd, the hypothesis
on fixed sufficiently large even degrees $d$
follows from (22). When $R<1$, in the ratio
to the absolute radial moment the removed
part outside $2R$ costs at most
$
           n^(1+B) norm(v)^d (2 n^epsilon)^(-d-1)
$
using the same label at $h_B$. When $R=1$
nothing more was removed. The normalized
positions have lengths between $1/2$ and
a fixed power of $n$.

The resulting probability weights $w_i$
on $I'$ give, on $overline(Omega)$,
$
         h=sum_(i in I') w_i log frac(abs(G_i),r_i^2)
                   >=log M_R-o(ell) .                        quad (26)
$
Indeed the proof of (8) of the #pd applies
unchanged. The weights satisfy
$max_i w_i (1+D_i/ell)=o(1)$, since the
normalization of the strengths costs at
most $B log n$. For each fixed $eta>0$
the weight with $abs(G_i)/r_i^2<=n^(-eta) M_R$
is $o(1)$ by the form test of the #pm.

#pagebreak()
= Two-sided comparison

For clarity, the form coefficients are the
tuple in $M_R$ divided by its norm. They obey
the null relation since $Y dot Y=u T$.
The exceptional weight in the preceding
test costs $o(ell)$ in (26), using
$-log abs(G_i)<=D_i+C ell$ by the #pa
and the ordinary $C ell$ bound outside at
most three labels. For the other labels
the loss is at most $eta ell$. Let $eta$
decrease to zero.

We have
$
      log M_R>=log M_rho-2log^+ (R/rho), \
              R/rho<=n^(epsilon+gamma_*-gamma_B+o(1)) .
$
Take $B$ to infinity and $epsilon$ to zero
sufficiently slowly by diagonal choice of
the weights in (26). This gives (24). All
weights are still supported on $I_0$.
For the upper bound use the exact identity
$
         G_i=u (X-p_i) dot (X-p_i) quad (u!=0).
$
Thus in the range in (25) and on this
support
$
   frac(abs(G_i),r_i^2)<=abs(u) (1+K_n rho/r_i)^2
                                   <=abs(u) n^(o(1))
$
by (23). This proves (25). The same argument
works along every sequence $K_n$ as indicated,
without changing the weights.

#pagebreak()
= Applying the pivot

In the ordinary convention of Theorem 2
take
$
                   R=rho, quad d=x-p_j .
$
Then $Z-d U=Y-u x$. The norm $M_rho$ is
bounded below by an absolute constant.
Indeed reversing the translation and scaling
recovers $(u,z,1)$ with bounded operator
norm since $rho<=1$ and $norm(x)<=1$.
Hence (24) gives (5) throughout the whole
domain. Use, for example, $b=sqrt(E(a+ell))$
in the activity threshold.

On the launches in Theorem 3 we have
$1/u=(X-p_1) dot (X-p_1)$, so $abs(u)$ has
a polynomial inverse bound. Together with
(25) this proves (6). On the comparison
balls the same holds, since $u$ and $z/u$
then vary by at most a polynomial times
the radius and we can use $2K_n$ in (25).
Thus Theorem 2 gives Theorem 3 after
translation. For a uniform conclusion in
$j$, a violating sequence could choose one
such label at each size and give the same
contradiction.

The scale in this conclusion is tied to the
exponents of polynomially strong labels.
The estimate does not assert that all weak
sites have physical distances of this order.
The motion after launch is allowed to leave
the ordinary position chart entirely.

#pagebreak()
= A consequence for a moving active label

In the situation of Theorem 3, suppose a
connected set in $B_1$ has ordinary positions
within $K_n rho$ of $x$, with diameter at least
$rho n^(-o(1))$. For large $n$ it contains a
point where simultaneously
$
              norm(A_j)<e^(-a) quad (D_j>=E) .               quad (27)
$
Indeed no two such labels can be active at
one point of $B_1$. Otherwise (19) supplies
activity to within a factor of two throughout
the comparison set for both. Theorem 2
of the #sh applies with an input packet for
the prescribed branches and constantly many
choices of packets for the free labels.
The exit probability and list with exponent
$c/4$ contradict (18), exactly as for a
single selected pivot. This pair exclusion
uses no weights.

Consequently if the connected set were
covered by the active sets of these labels,
one label would suffice. The sets are
relatively closed, pairwise disjoint and
finite in number for each array. This would
contradict Theorem 3. This proves (27) and
allows an arbitrary rule for changing the
label from point to point.

At the point supplied by (27), take either
root $r$ of $1/u$ and put $r_i'=r v_i$.
Then
$
 norm(sum_(i:D_i<E) frac(q_i (X-p_i),(r_i')^3))
                     <=n^C e^(-a) .                          quad (28)
$
Indeed the full sum is the first block of
$H$ divided by $r$, and likewise for each
term and $A_i$. Use (1) and the Green bound.

#pagebreak()
= Ordinary exterior branches

For example take $E=B_n log n$ with $B_n$
as on page twenty-four, decreased if needed
so that $B_n<=log n$ and eventually every
label with $D_i<E$ belongs to $I_0$.
Put
$
    R'=1/20 min(rho,min_(i:D_i<E) r_i) .
$
Then $R'>=rho n^(-o(1))$ by (23).
Take $a>0$ with $ell=o(a)$ and $a=o(E)$.
If a path in $B_1$ from the physical mark
reaches $norm(X-x)=R'$, (28) holds somewhere
with
$
                       R'/2<=norm(X-x)<=R' .
$
Use the part from the last crossing of the
inner radius up to first reaching the outer.
The ordinary chart persists up to that first
hit, since $norm(z/u)>=1/sqrt(abs(u))$.

In this instance take on the ball the roots
of $(X-p_i) dot (X-p_i)$ positive at $x$ for
all $D_i<E$. The relative change of the
squares from their values at $x$ is at most
$2/20+1/400$. The prescribed roots thus
continue and realize the left hand side of
(28) by starting $r$ positive at $x$. Hence
the field of these exterior charges is smaller
than every fixed inverse power somewhere in
this complex shell.

The argument does not give the opposite
estimate for the exterior field, or force
the path to reach the test radius. It also
leaves open an exponential count with a
large high-level component on which most
of a shell passage takes place without a
substantial contribution from any one
very weak label.
