#set document(title: "Active Coulomb contacts at a quasipolynomial depth")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let dc = link("maxwell-deep-cone.typ")[deep cone proof]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let ii = math.upright("i")
#let card = math.op("card")
#let diam = math.op("diam")
#let wedge = $∧$

= How weak can an active charge be?

On the complex Coulomb curve through the
physical equilibria we consider a large
connected set where the sum of Green
functions from those equilibria is high.
Use inverse polynomial margins on the site
columns and arbitrary ratios of nonzero
strengths.

*Result.* Given any fixed $a>=1$, on the
entire set every charge with logarithmic
depth above
$
                   exp(C log^8 (n+2))
$
has field contribution smaller than
$exp(-n^a)$ in the inversion coordinates.
Here $n$ is the number of sites. The
constant can depend on $a$ and the fixed
parameters of the margins and levels.

This improves the depth threshold in
Theorem 2 of the #dc for the indicated
contribution test. It uses the sign
construction on the cone directly. We can
afford an exponential cost with a sufficiently
small rate in that construction, by the #ee.
In particular the required logarithmic depth
no longer has to exceed the cost of an
integral on the cone.

The contribution hypothesis matters. A charge
can have small squared distance and still have
a very small contribution. We give no such
exclusion for distances alone. These results
are on paper.

#pagebreak()
= Setup

Use the #pa with $n>=4$ sites $p_l$ in
the real unit ball in three dimensions.
Put $N=n+2$, $ell=log N$. Assume that every
four distinct columns among
$
                   (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $N^(-A)$,
for fixed $A>=1$. Use nonzero complex
strengths with $max_l abs(q_l)=abs(q_1)=1$,
and write $D_l=-log abs(q_l)$. Use bilinear
dot and cross products and Hermitian norms.
In the inversion coordinates set
$
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad u=z dot z, \
 G_l=1-2b_l dot z+k_l u=v_l^2!=0, quad v_1=1, \
 C_l=(z-u b_l,z times b_l), quad
 W_l=frac(q_l C_l,v_l^3), quad H=sum_l W_l .
$
Write $d_l=-log abs(G_l)$. On $norm(H)<=3$
we have
$
      norm(z)+max_l (norm(W_l)+abs(G_l))<=n^C, \
                 -C ell <= d_l <= D_l+C ell .                quad (1)
$
Moreover at most three $d_l$ exceed $C_0 ell$
for a sufficiently large constant $C_0$,
and if at least two exceed that threshold
their columns $C_l$ have least singular value
at least $n^(-C)$. These are the estimates
on pages four through six of the #pa.

Take its normalized curve cut by two fixed
linear forms on $H$, and $Omega={norm(H)<r}$
there for regular $1<r<2$. Mark one point per
physical equilibrium with positive radicals.
Use $g$ for the sum of the positive Green
functions in $Omega$ with a unit logarithmic
pole at each mark.

#pagebreak()
= The result at two levels

Let $a,m>=1$, $c>0$ be fixed. Take
$
          F>=exp(c n), quad (F'-F)/(1+F)>=exp(c n)
$
and a connected subset $U$ of $ {g>=F'}$
with $diam z(U)>=exp(-n^m)$.

*Theorem.* There is a constant $C_*$ depending
only on $A,a,m,c$ such that for every label $j$,
$
   D_j>=exp(C_* ell^8) quad ==> quad
            norm(W_j)<exp(-n^a) quad "throughout" U .        quad (2)
$
We use sufficiently large $n$ depending on the
same parameters. In particular one can take
$U$ to be any component above the upper level
having inverse polynomial diameter.

For the proof take $V={g>F}$ with regular
boundary, or use
$V={norm(H)<r e^(-F)}$ with regular boundary.
We can perturb the lower level by a bounded
amount and replace $c$ by $c/2$ to ensure
regularity and allow the upper level to be
halved below. Use the reduced $c$ from
here on. By the #gc,
$
       {g>=F'} subset V, quad norm(H)<=2e^(-F)
                            quad "on" overline(V) .
$
A packet specifies open half-planes through
zero for all $v_l$. Write $omega_Q$ for
harmonic measure on $partial V$ from $Q$.
By Theorem 1 of the #ee, all points
$Q in {g>=F'}$ having
$
                   omega_Q (Pi)>=exp(-c n/2)                quad (3)
$
for *some* packet $Pi$ project in $z$ into
balls of total radii at most
$exp(-exp(c n/4))$. The packet may vary
freely from point to point.

#pagebreak()
= A test for one launch

Put $M=n^(a+m+2)$. Use a sufficiently large
polynomial $T=n^(C_1)$ with $sqrt(T)$ much
larger than $M$, as specified below.
Throughout fix $j$ as in (2), necessarily
$j!=1$. Put
$
       y_l=b_l/k_l quad (l!=1), quad Z=z-y_j .
$
Use the three linear functions $L(Z)=
Z_h-ii Z_(h+1)$ with cyclic indices.
Their joint matrix is invertible, so one
has $abs(L(Z))>=c_1 norm(Z)$ with an
absolute $c_1>0$.

We will prove (3) for every launch
$Q in {g>=F'}$ with
$
    norm(W_j)>=e^(-M), quad abs(L(Z))>=e^(-M), \
                      d_l<=2T quad (l!=j)                    quad (4)
$
using any one of these functions $L$.
First we explain how this suffices.

The possible difficulties in reaching (4)
from a violation of (2) are the vertex $Z=0$
and another very small distance. At the
vertex every other $G_l$ has an inverse
polynomial lower bound. Indeed for
$l!=1,j$ we have $G_l=k_l (z-y_l) dot (z-y_l)$
and the gaps after inversion have polynomial
inverse bounds. In particular near the vertex
we can estimate $W_j$ simply by subtracting
the other contributions from $H$.
Near another small distance we have linear
independence instead. The next two pages
give details, including passage between
different small labels.

#pagebreak()
= When another distance is small

Use $T$ large enough for (9) of the #dc.
The entire set in $overline(V)$ where
$
          d_j>=4T, quad d_i>=T/2
                     quad "for some" i!=j                    quad (5)
$
projects in $z$ into a union of balls whose
sum of diameters is at most $exp(-sqrt(T)/4)$.
To see this take $S$ all labels except $j$
in that proof. Then $F_S=H wedge C_j$ has
norm at most $e^(-2T)$, by (1) and the
lower bound on $F$. On pages twelve through
fifteen there, for each $i$ the direction
parameter belongs to at most $exp(C n)$
disks of radius $e^(-sqrt(T))$. This assertion
is pointwise before using connectedness.
The rational formula (7) there at the exact
pair has polynomial derivatives on the
relevant disks. The error in $z$ is at most
$n^C e^(-T/2)$. Discard disks not meeting the
tested images, take balls about representative
images and sum over $i$, increasing the power
of $T$ if necessary.

On a connected subset there, each $W_l$
varies by at most
$
                       exp(-sqrt(T)/5) .                     quad (6)
$
Indeed all but at most three radicals at a
first point have $abs(G_l)>=N^(-C_0)$.
For those ordinary roots the relative variation
is tiny by the diameter bound and continuity.
The ordinary contributions vary by at most
$n^C exp(-sqrt(T)/4)$. Put the others aside.
For two or three use (1) and the left inverse
at the first point. Changes of the columns
cost at most $n^C exp(-sqrt(T)/4)$ and their
coefficients are polynomially bounded on the
set by independence. This proves (6).

#pagebreak()
= Obtaining launches

Work in the open connected component of
$ {g>F'/2}$ containing $U$. Apply (3) also
at upper level $F'/2$, as allowed on page
three. Thus it suffices to
obtain a connected set of good launches
there with $z$ diameter at least $exp(-n^C)$.
This convention allows paths even for an
arbitrary connected $U$.

Suppose $norm(W_j)>=e^(-n^a)$ at one point
of $U$. There $d_j>=2(D_j-n^a-C ell)/3$
by (1). If another $d_i>=T$, follow a path
towards a point of $U$ at $z$ distance at
least $exp(-n^m)/3$ until all such depths
are at most $T$ or $d_j=4T$. The balls on
page five preclude staying in (5) along the
whole path, and (6) precludes the second
exit since $D_j$ is much larger than $T$.
We arrive with $norm(W_j)>=e^(-n^a)/2$
and $d_i<=T$ for all $i!=j$.

If $norm(Z)<e^(-n^(a+m+1))$, move in the same
component to equality. Such a point exists
by the diameter assumption. During this
move the other terms have polynomial
derivatives by the vertex bounds, so
$norm(W_j)>=e^(-n^a)/3$ by subtraction.
The depth bounds on the others persist.
Now choose $L$ with $abs(L(Z))>=2 e^(-M)$.

From this point take a path to first $z$
displacement $e^(-C T)$ for a large fixed
$C$. All other roots have prescribed local
branches with derivative costs $e^(O(T))$.
Thus (4) holds throughout by subtraction,
contradicting the cover for (3) once the
launch test is proved.

#pagebreak()
= Parameter choices on the cone

Use the exact cone $G_j=0$. Take
$S$ all labels except $j$, with $v_l^2=G_l!=0$
for $l in S$ and $v_1=1$. Use its spinor
cover on page five of the #dc, where the
base coordinate is $w=(s,t)$ and
$
   z=y_j+(s^2-t^2,ii(s^2+t^2),2s t), \
                         Y=(1,s,t,s^2,s t,t^2) .
$
For $B subset.eq S$ put
$
                   H_B=sum_(l in B) W_l, quad
                   F_B=H_B wedge C_j .
$
Thus $F_S$ on the cone uses no term from
$j$. For $1 in B$ and $norm(F_B)<=3$ the
bounds on $z,G_l$ of (1) hold and the
coefficients $q_l/v_l^3$ for $l in B$ have
polynomial bounds, by (6) of the #dc.

Choose a large parameter $b>=2$, held fixed
as $n$ grows. In what follows constants
in $n^C$ and $C$ in upper estimates can be
taken *independent* of $b$ unless indicated.
The lower bound on $n$ can always depend on
$b$. Use
$
      J=ceil(b^2 ell^7), quad B_0=N/J, quad
                            b'=ceil(b ell^5) .               quad (7)
$
In particular $B_0$ dominates every fixed
power of $ell$ as well as $N^(2/3) ell^C$.
We will obtain on the original curve a
subharmonic function at least one at a
specified launch, with supremum and number
of output packets at most $exp(C n/b)$.

#pagebreak()
= Strength levels

Following (12) of the #dc, use a sufficiently
large fixed $c_2$, independent of $b$.
Among $J$ disjoint intervals $(R,n^(c_2) R]$
starting with $R=n^(c_2)$, with consecutive
endpoints equal, take one with at most $B_0$
of the $D_l$, $l in S$. Choose $R<=W<=2R$
so $(W,W+R/(2N)]$ is empty of them, by
subdivision. We have
$
             log R <= C b^2 ell^8, \
    I={l in S:D_l<=W}, quad
    S_0={l in S:D_l<=n^(c_2) R}, quad U_0=S without S_0, \
    card(S_0 without I)<=B_0 .
$
Thus $1 in I subset.eq S_0$. The set $I$ is
the visible list and $S_0$ the model list.
The set $U_0$ may include arbitrarily small
strengths.

Use fixed polynomial bounds $a_0>=10T$ and
$a_1>=10a_0$, large in that order, as in (13)
of the #dc. They bound the depths tested in
two different lists. We choose their powers
before $c_2$ and independently of $b$.
Work first on the graph of just the model
list over $w$ with
$
 norm(Y)<n^C, quad norm(F_(S_0))<e^(-3R), \
 d_l<2a_0 quad(l in S_0), quad
                         d_l<2a_1 quad(l in U_0) .            quad (8)
$
The omitted depths use just $G_l$ without
choosing any roots. Use a large enough
position bound for (6) of the #dc with
room for the compact sets there.

#pagebreak()
= A test retaining the contribution

Fix an input packet for the cone. On (8)
use the visible test $V_0$ from pages
eighteen through thirty of the #dc, for the
input on $I$. It is continuous nonnegative and
plurisubharmonic, at least one on the
specified packet, at most $n^C$, positive
in at most $exp(C B_0)$ visible packets and
locally Lipschitz at cost $exp(n^C R)$ on
the compact part used there.

Indeed the proof there requires only the gap
$D_l>=W+R/(2N)$ for $l in S_0 without I$,
the polynomial cutoffs with $R>=n^(c_2)$
large enough, and
$
     N^(2/3) ell + C(sqrt(N)+ell^8) ell <= C B_0 .
$
The bound for the supremum is independent
of $a_1$. The visible winding argument uses
$O(log N)$ trials in a batch, independent
of $log R$, by the exact cone derivative
estimate (19) there.

We modify the function $h$ on page thirty-two
there. For a holomorphic vector or scalar $X$
use
$
      p(X)=1/2 log frac(norm(X)^2+e^(-4P),n^(2C')) ,
$
where $P$ is a sufficiently large polynomial,
chosen below. On (8) take
$
 h=V_0-delta sum_(l in U_0) (d_l+C' ell)
                  +epsilon (p(H_(S_0))+p(L(Z))) .           quad (9)
$
Choose $C'$ so the sum has nonnegative
summands and both $p$ terms are nonpositive,
using page seven. Thus $h$ is continuous
plurisubharmonic and $h<=V_0$.

#pagebreak()
= The margins in the model

Choose $delta,epsilon>0$ inverse powers so
the two deductions in (9) are each at most
$1/4$ in modulus when
$
        max_(l in S) d_l<=3T, quad
     min(norm(H_(S_0)),abs(L(Z)))>=e^(-2M) .                quad (10)
$
Consequently $h>=1/2$ there on the visible
input packet. Choose $a_1$ so $h<0$ if any
omitted depth exceeds $a_1/4$. Choose $P$
much larger than $M$ and than the supremum
bound on $V_0$ divided by $epsilon$.
Then
$
             h>0 quad ==> quad
     min(norm(H_(S_0)),abs(L(Z)))>=e^(-P) .                 quad (11)
$
All choices are polynomial, before fixing
$c_2$ finally. The additional logarithms
have derivative costs at most $exp(n^C)$
on the compact model charts since the
retained depths are at most $2a_0$. Thus
they preserve the Lipschitz bound of page
nine with an increased power.

The model contribution $H_(S_0)$ in (9)
will be an approximation to $-W_j$ on the
original curve. On the cone it is holomorphic
and needs no information about the tiny root
of $G_j$. This is why the test can be used
on the model before transferring the omitted
signs. The other logarithm will keep the
projection to the cone regular.

#pagebreak()
= Transferring the omitted signs

We give the consequence of pages thirty
through forty-eight of the #dc with the new
parameters. On the graph of $S$ over the
exact cone consider
$
    norm(F_S)<e^(-2 T_0), quad
   d_l<3a_0/4 quad (l in S_0), quad
                         d_l<a_1/2 quad (l in U_0) .          quad (12)
$
Here $10 R<=T_0<=n^C R$ with a fixed power.
There is a nonnegative continuous
plurisubharmonic test $V'$ on (12) such that

+ $V'>=1$ on the input packet under (10),
+ $V'>0$ implies $h>0$ on projection to
  the model graph,
+ $V'<=exp(C n/b)$, and the positive set
  is in at most $exp(C n/b)$ packets for $S$.

To apply that construction one may use its
regularized log norm $f$ with any sufficiently
large regularizer exponent, for example
$10(T_0+a_0+a_1)$, so (12) gives $f< -T_0$.
The projection to (8) has the small size
required on page thirty-three there. In
particular
$
           norm(F_(S_0))<=2e^(-T_0)
$
by the omitted strength bound and $d_l<a_1/2$,
choosing $n^(c_2) R>=4T_0$.
The power in the upper bound on $T_0$ is
fixed before choosing $c_2$. We next check
the other inputs, the positive set of the
test and the uniformity in $b$.

#pagebreak()
= Dependence of the analytic construction

The transverse scalar equation is unchanged.
It is a fixed row of $F_(S_0)$ in coordinates
chosen on page thirty of the #dc. Its local
fiber valence $k_0$ is bounded by a power
of $n$ independent of the sizes of nonzero
strengths, with local lower estimates at
log cost polynomial in $n$ on the model
charts. Thus in the notation of pages
thirty-three through thirty-five there
we can take
$
       A_2=n^C R, quad P_s=1000^s P_0, quad
                 P_0=n^(C') A_2, quad 0<=s<=s_*=O(ell) .
$
Here $A_2$ includes the log Lipschitz costs
for $h$ from page ten above and the size
cutoff of that construction. Consequently
$T_0=100k_0 P_(s_*)$ is of the required size.
The mass and comparison estimates there do
not use the formula for $h$. The priority
uses its positivity, polynomial upper bound
and Lipschitz cost. In particular the number
of priority bands needed from the global
lower bound up to the launches $h>=1/2$ is
$O(ell)$.

The area bound (25) there costs $exp(C B_0)$.
Indeed among the model signs $h>0$ requires
$V_0>0$, and at most $B_0$ signs were added
to the visible list. Each packet on that
curve costs polynomial area. This also gives
(26) there with that cost. The disk bounds
are unchanged since $P_0$ can dominate all
the log algebraic degrees, which are bounded
by fixed polynomials in $n$.

#pagebreak()
= Green levels on each auxiliary surface

On pages forty-one and forty-two there,
the harmonic exit estimate uses the
subharmonic functions built from
$c_*^(-s) h^2/M_(P_s)$ where $c_*=1.005$
and $M_(P_s)$ is the positive superharmonic
mass test. This remains valid by (9) on the
required positive region. The estimate
$p>=n^(-C)$ in (27) there still holds by
the polynomial size and priority bounds.
The omitted distance functions are unchanged
and on the relevant compact sets they are
bounded below by $e^(-2a_1)$ because of
the cutoff in (8).

In the weighted Green proof on pages
forty-three through forty-seven there we
have log range $O(ell)$ for the truncated
directions, $log(4/p)<=C ell$, and
$
              log P_s<=C b^2 ell^8 <= B_0
$
for large $n$. The first estimate in (29)
there thus costs at most $C N ell^3$.
Use $b'$ from (7) for the reciprocal step
fraction. There are at most $C b' B_0$
jumps. Indeed the upper log level costs
$O(log P_s+ell)$ and the lower one $O(B_0)$
by area. The penalty budget on page forty-five
there is at most
$
                  C (1+ N ell^3/b') .
$
This uses the same tent kernels, bounded
by twice the weighted Green function divided
by $b'$ on all but the last jump. The overlap
is bounded uniformly for $b'>=2$, and the last
jump uses the unchanged bottom estimate.

#pagebreak()
= The cost through all priority bands

Recording the sectors of the squared distances
at each jump costs $O(ell)$ in the logarithm.
A wrong prediction of a root direction costs
a fixed amount of the penalty budget, except
for a bounded number per jump. Thus both the
log list size and the log cost of normalizing
the lower bound in one band are at most
$
           C (b' B_0+1+N ell^3/b') ell .
$
This includes the $O(b' B_0)$ binary choices
in the lower bound and the polynomially many
scales and sector subdivisions. As on page
forty-eight there the maxima and background
sums used to glue the bands cost at most a
fixed multiple of this in the logarithm
per band. Positive values in each pullback
require $h$ at the actual cone point to be
bounded below by an inverse polynomial by
the witness and attachment estimates.
This property is preserved under the
background sums and maxima.

The final log cost for the supremum and the
number of packets, including model signs, is
at most
$
   C (B_0 + (b' B_0+1+ N ell^3/b') ell^2)
                                 <= C n/b .                  quad (13)
$
Here (7) gives $b' B_0<=2N/(b ell^2)$ and
$N ell^3/b'<=N/(b ell^2)$. All estimates
on the preceding pages have uniform
multiplicative constants, with dependence
on $b$ in the eventual size requirement
on $n$. This proves the claims on page
eleven. We use the test *before* the
extension at the model depth walls in the
#dc, since we must still impose a condition
on $d_j$.

#pagebreak()
= Holomorphic projection to the cone

Choose
$
             J_0=exp(C_3 b^2 ell^8)
$
with a fixed $C_3$ large enough that
$
           n^(c_2) R+T_0+P+a_1<=J_0^(1/4) .
$
This is possible by page eight. We require
$D_j>=10 J_0$ in what follows, which holds
with $C_*$ sufficiently large in (2).
We have $F>=10J_0$ for large $n$.

Use the following open part of the original
curve, keeping the conditions also in
neighborhoods inside $overline(V)$,
$
        d_j>J_0, quad abs(L(Z))>e^(-2P), \
     d_l<2a_0/3 quad(l in S_0), quad
                         d_l<a_1/3 quad(l in U_0) .          quad (14)
$
Write $L(Z)=Z_h-ii Z_(h+1)$, $L'(Z)=
Z_h+ii Z_(h+1)$. Hold $L(Z)$ and $Z_(h+2)$
fixed, changing $L'(Z)$ to
$
              -Z_(h+2)^2/L(Z) .
$
Since $G_j=k_j (L L'+ Z_(h+2)^2)$, this
gives a holomorphic projection to $G_j=0$
with displacement at most $n^C e^(-J_0+2P)$.
Denote the projected position by $hat(z)$
and use hats for quantities there. Choose
$
                   hat(v)_l=v_l sqrt(hat(G)_l/G_l)
                               quad (l in S)
$
using the root near one in every factor.
These are single-valued holomorphic choices
since $d_l<=a_1$ for $l in S$ on (14).

#pagebreak()
= Bounds after projection

The changes of the retained depths and
root directions are at most $e^(-J_0/2)$,
also for $l in U_0$. Indeed all squared
distances have polynomial derivatives and
the reciprocal bounds are at most $e^(a_1)$.
Likewise all the contributions with labels
in $S$ change by at most $e^(-J_0/2)$ by
differentiation on the short segments, since
the cost $n^C e^(C a_1)$ is harmless. Thus
$
      norm(hat(F)_S)<e^(-2 T_0), quad
       norm(hat(H)_(S_0)+W_j)<=e^(-3P) .                    quad (15)
$
For the first inequality use that
$H_S wedge C_j=H wedge C_j$ at the original
point, together with the bound on $H$ and
the column estimates. For the second, the
omitted terms on (14) cost at most
$n^C exp(-n^(c_2) R+a_1)$ by page eight.
We take $c_2$ large compared with the
fixed powers in $P,a_1$.

The projected points therefore satisfy (12),
with room in each bound. This use of a
projection costs only a small part of $J_0$
in log precision even for tiny strengths.
It is essential to impose the depth cutoffs
in (14) at this step.

Over a launch (4) the hypotheses (14) hold
by $d_j>=2(D_j-M-C ell)/3$, and (15) gives
(10) for the projected point. Indeed
$L(hat(z)-y_j)=L(Z)$, the norm of the model
field is at least $e^(-M)/2$, and
$2T+1<=3T$.

#pagebreak()
= A test on the projected region

For a specified launch choose an input
packet containing its projected roots.
Use the test $V'$ on page eleven on the
spinor lift of the projection, taking the
maximum over the two choices above a
projected point. These are locally two
holomorphic sections because $L(Z)!=0$.
Thus on (14) we have a continuous
nonnegative subharmonic function $V''$,
at least one at the launch, with
$
 V''<=exp(C n/b), quad
 V''>0 quad ==> quad
           abs(L(Z))>=e^(-P), quad norm(W_j)>=e^(-2P) .       quad (16)
$
Use (11) and (15) for the implications.
In particular $d_j>=2(D_j-2P-C ell)/3$
wherever positive. Also $V''=0$ if any
omitted depth exceeds $a_1/4+1$ by (9)
and the projection error.

The positive set belongs to at most
$exp(C n/b)$ packets on the original curve.
To pass the packets from the projection,
subdivide every projected packet into
sectors of width at most $pi/8$ per root.
There are at most $n^C$ joint choices per
packet by the hyperplane tests in the #dc
on $(hat(z),hat(u))$. Use the squared
boundary rays, keeping all dividing rays
as separate cases. The angular displacement
back to the original curve is below $1/100$,
so each joint choice costs one packet for
$S$. The root at $j$ is free, costing four
half-planes.

We can extend $V''$ by zero at all walls of
(14) except the model depths. The margins
just proved keep the function zero near
each of those other walls.

#pagebreak()
= Extending past model poles

Here is the correction that allows an
unrestricted exit in $V$. On the full curve in
$overline(V)$ where $d_j>J_0$, set
$
       lambda=J_0^(-1/2), quad
       P_j=C_4 ell-log norm(W_j)
$
with $C_4$ making $P_j>=0$ by (1).
This function is superharmonic. The column
$C_j$ cannot vanish here. Indeed $z=0$
would give $G_j=1$,
while $z-u b_j=0$ with $z!=0$ forces
$z=y_j$, where $G_j=0$.

For each $i in S_0$ other than $1$ take
components of
$
                  d_j>J_0, quad d_i>a_0/2                   quad (17)
$
in $overline(V)$ meeting the positive set
of the extended $V''$. On each such component
use
$
             Z_i=exp(C_5 n/b)
                 (d_i-a_0/2-lambda P_j)_+ .                 quad (18)
$
Set it zero everywhere else. It is continuous
on $overline(V)$ and subharmonic in $V$.
Indeed $d_i$ is harmonic and the positive part
pastes at $d_i=a_0/2$. At $J_0<d_j<=2J_0$ we have
$
    P_j>=D_j-3J_0-C ell>=6 J_0,
       quad d_i<=n^(c_2) R+C ell<=2 J_0^(1/4) ,
$
so the positive part is already zero.
Components of (17) are open and relatively
closed in that set. The same wall bounds
apply to all of them, giving continuity
also at accumulation points.

#pagebreak()
= Size and packets at a model pole

Choose the constant $C_5$ in (18) larger
than the constant in the supremum bound of
(16). At a positive point of $V''$ with
$d_i>=3a_0/5$ we have $P_j<=C_4 ell+2P$
and $lambda P_j<1$. Consequently
$Z_i>=V''$ there. Take the maximum over all
$Z_i$ and zero, and include $V''$ wherever
it is defined. The domination on this strip
justifies pasting across every remaining
depth wall. We obtain a continuous
nonnegative subharmonic test $Z_*$ on
$overline(V)$, meaning subharmonicity on
the interior. Its size is at most
$exp(C n/b)$ by (18) and
$log J_0=C_3 b^2 ell^8=o(n/b)$ for fixed $b$.

Every component used in (18) satisfies (5)
by $a_0>T$ and $J_0>4T$. Thus all positions
on it stay within $exp(-sqrt(T)/4)$ of a
point of the positive set of $V''$.
All roots except at most three stay within
angle $1/100$ of those at that point by (1).
This costs at most $n^C$ packets per input
packet by the same sector subdivision as
on page seventeen, allowing the exceptional
labels and their half-planes to be chosen.
The count is over the union of components
and does not charge their number.
Consequently $Z_*>0$ uses at most
$exp(C n/b)$ packets, with $C$ independent
of $b$.

#pagebreak()
= Conclusion

At any launch (4) the function $Z_*$ built
for it is at least one. Therefore
$
    1<=integral_(partial V) Z_* dif omega_Q
                <= exp(C n/b) max_(Pi in cal(P)) omega_Q (Pi)
$
with $cal(P)$ its finite list of output
packets, increasing $C$ for the two costs.
Choose $b$ large enough that $C/b<c/2$,
then take $C_*$ in (2) large enough for
$D_j>=10J_0$. This proves (3) and completes
the contradiction on page six.

The proof uses no upper bound on any $D_l$.
The role of the very large $D_j$ can be
seen directly at the two sides of (18).
When a new model pole needs attention, the
test on the cone certifies that $W_j$ still
has appreciable size. On leaving the region
of large $d_j$ it must instead be tiny, so
the penalty in (18) dominates even the
maximum possible depth of that model pole.
The same correction would have no such
control for an unrestricted omitted pole.
Those poles are dealt with earlier by the
subtraction in (9) and the transfer of their
signs.

An unrestricted polynomial depth threshold
would require further work. In this proof
$J$ candidate intervals cost $O(J ell)$ in the logarithm
of $R$. The choice (7) keeps the packet
cost (13) at a prescribed small exponential
rate but still uses a growing $J$.

#pagebreak()
= A sparse interval gives a polynomial threshold

There are fixed $c_2,b$ as above such that
if for some $R>=n^(c_2)$ one has
$
     log R<=ell^9, quad
     card{l:R<D_l<=n^(c_2) R} <= frac(N,ceil(b^2 ell^7)),
$
then every label with
$
                          D_j >= (n^(c_2) R)^6
$
satisfies the conclusion of (2). In particular
the threshold is polynomial when $R$ is
polynomially bounded. This does not require
an empty interval, and places no upper bound
on the larger depths.

Indeed use the given $R$ on page eight.
The same $B_0$ works, and the needed estimate
$log P_s<=B_0$ on page thirteen follows from
$log R<=ell^9$ and $P_s<=n^C R$.
The latter power was fixed before $c_2$.
Take $J_0=(n^(c_2) R)^5$ on page fifteen.
All inequalities there hold for large $n$
by $T_0<=n^(c_2) R/4$ and the choices of
$P,a_1$. We still have $log J_0=o(n/b)$.
This proves the assertion.

For example suppose there are at most $k$
distinct depths outside a set of
$o(n/ell^7)$ labels, for fixed $k$.
One of the first $k+1$ intervals of page
eight contains none of those distinct
depths. Thus the conclusion holds above
a polynomial threshold depending on $k$
and the original parameters.
