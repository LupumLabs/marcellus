#set document(title: "Symmetric grids and central charges on a parabola")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let er = link("maxwell-endpoint-resonance.typ")[endpoint calculation]
#let sa = link("maxwell-single-anchor.typ")[single-site estimate]
#let pc = link("maxwell-plane-chart.typ")[in-plane estimate]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let lg = link("maxwell-logarithmic-contacts.typ")[logarithmic correction]
#let av = math.op("Avg")
#let dd = math.cal("D")

= A charge at zero

Place $n>=5$ sites at $(t_i,t_i^2,0)$ with distinct
$t_i in [-1,1]$. Give them real charges
$q_i in {-1,1}$ with arbitrary signs. Count the equilibria away
from the sites, writing $(X,Y,Z)$ for position. We
use the whole Coulomb field with inverse cubes of
the ordinary distances multiplying the displacement
vectors. Throughout, an off-plane count includes
local complex multiplicities at the positive lifts.
These are paper proofs.

*Theorem 1.* Suppose one parameter equals zero and
all gaps are at least $e^(-H)$ with $H>=log(n+2)$.
Use the $k>=1$ smallest positive parameters and let
$B$ be the sum of their squares. The number of
equilibria with $X<=0$, $Z!=0$ is at most
$
                  exp(C k H max(1,H/B)).                    quad (1)
$
All of them are complex isolated. Use reflection for
the count with $X>=0$.

For example take the whole grid $l/N$,
$-N<=l<=N$. With $H=O(log n)$ and
$k=ceil((n^2 log n)^(1/3))$, $B>=c k^3/n^2$.
Thus the total count, also using the #pc, is at most
$
                  exp(O(n^(2/3) (log n)^(4/3))) .            quad (2)
$
No condition on the potential, on nonzero $abs(X)$,
or on either endpoint is imposed. The estimate holds
with the same order for any list containing zero with
gaps at least $c/n$ and at least $k$ parameters of
each sign. Exact reflection of the list is optional.

#pagebreak()
= Without a charge at zero

For a second result use $n=2m$ parameters
$plus.minus t_i$ with $0<t_1<...<t_m<=1$. Suppose
some pair has equal charges. We allow that pair
anywhere in the list. There is still no restriction
on the signs at other pairs.

*Theorem 2.* If the positive parameters are $i/m$,
the total number of equilibria is at most
$
                   exp(O(n^(8/9) (log n)^(19/9))) .           quad (3)
$
The off-plane points are again complex isolated.
This estimate also holds when all positive parameter
gaps, including the gap from zero, are comparable
to $1/n$. Pages sixteen and seventeen give criteria
using the actual gaps. Either parameter of the
equal pair can play the role of an interior anchor.

The case where *every* pair has opposite charges
uses a different argument in
#link("maxwell-opposite-grid.typ")[the opposite-pair note].
There one can have real curves of equilibria on $X=0$.

== Why the signs matter

The #er uses a logarithmic test with a pole at a
chosen endpoint. Its cost for the contacts through
that point depends on a resonance calculation.
For real unit charges only nearly reflected quartets
can give trouble. Here we pay for all the other
contacts, including those away from the pole, by
the same calculation. On a reflected quartet it is
possible to test either a derivative at zero or a
second difference at an interior pair. This gives a
gap even on $X=0$. The interior test uses both
equal charges to suppress its own pole at the
remaining contacts through the pair.

#pagebreak()
= A common form of the correction

We give the version needed in both proofs and in the
opposite-pair note. Use complex positions with independent
coordinates $X,Y,V$, writing
$
  Q(T)=T^4+(1-2Y)T^2-2X T+V, quad Q_i=Q(t_i), \
  r_i^2=Q_i!=0, quad sum_i frac(b_i (1,t_i,t_i^2),r_i^3)=0 .   quad (4)
$
Physically $V=X^2+Y^2+Z^2$. This is the projected
off-plane problem of page six of the #er, with at most
two heights per lift and no change of multiplicities.

Use any fixed initial complex strengths of moduli between
$e^(-C H)$ and $e^(C H)$, with a fixed absolute constant.
Vary each by a complex multiplier of modulus in
$[1/(2n),2n]$, holding up to two labels fixed. Write
$P$ for bounds $exp(C H)$ that may increase. Let
$
     S=max(1,abs(X),abs(Y),abs(V)), quad u=min_i abs(Q_i)/S .
$
At sufficiently small $u$ there is a unique, locally
constant quartet $I$ with
$
   S<=P, quad abs(Q_i)<=P u quad (i in I), \
   Q=Q_I+O(P u), quad Q_I (T)=product_(l in I)(T-t_l) .       quad (5)
$
Indeed use the three columns at the smallest labels
in modulus to bound the fourth, then interpolate the
cubic difference, as on page six there. All other
moduli are at least $1/P$. The sum of the four
parameters is $O(P u)$. At physical points $u>=1/P$
by pair separation.

Choose $tau=exp(-C_0 H)$ for a sufficiently large
fixed constant, as specified in the applications.
We classify lifts with $u<=2tau$ by (5).

#pagebreak()
= Disks for a quartet

Some quartets will be cut off directly. Call the
others in this region listed. For each listed quartet
choose any reference label $j in I$. Define
$
  C_i=frac(Q'_I (t_j),Q'_I (t_i)), quad
                 Delta_I=Q'_I (t_j) sum_(i in I) t_i .
$
Take the center where $Q_i=0$ on the three remaining
labels. Then $Q_j=Delta_I$ there, by
$sum_(i in I) C_i Q_i=Delta_I$. Here
$abs(Delta_I)<=P tau$ by (5). At the center choose
a sign of every exterior radical, meaning those
outside $I$, and continue them on a ball of radius
$1/P$.

The calculation on pages ten and eleven of the
#er applies with this choice of $j$ at any index.
Use $t=r_j$, $w_i=r_i/t$ for the other three. There
are 27 disks per exterior tuple with
$
   w_i=w_i^0+O(P abs(t)^3), quad
   (w_i^0)^3=b_i/(b_j C_i), quad w_j^0=1 .
$
Each disk uses one scalar equation on $abs(t)<=r_0$,
with $r_0=1/P$ fixed uniformly,
$
           R(t)=Delta_I-L_0 t^2+O(P abs(t)^5), \
                   L_0=sum_(i in I) C_i (w_i^0)^2 .            quad (6)
$
This uses only the force rows, solving first for the
three $w_i$ as in that calculation. Before imposing
$R=0$ the three values $Q_i=t^2 w_i^2$ determine
the position. All lifts with $u<=2tau$ at the quartet
are covered uniquely by these disks and $abs(t)^2$
is between $u$ and $P u$. The center and all the
implicit estimates precede the choice of $C_0$.

#pagebreak()
= What the comparison needs

Let $H<=E<=P$. On the directed cycle of all labels
in increasing order use
$
    Y_*=product_(i arrow.r l) frac(1+beta r_i/r_l,2),
       quad 1-2/n<=beta<=1-1/n .
$
Use a test $T=(log abs(Y_*)+D)_+$, setting it zero
at logarithmic zeros. We require the following.

+ It is continuous and subharmonic on the local
  holomorphic branches, allowing direct cutoffs at
  unlisted quartets. It is zero at those quartets
  for sufficiently small $u$.
+ Outside listed interiors $u<tau$, on its positive
  set we have $u>=exp(-C E)$ and $D<=C E$. Also
  $D<=C E$ on the listed collars $tau/2<=u<=2tau$.
+ In listed interiors, on each disk use a number
  $abs(d_I)<=P$ depending only on the quartet, with
  $
          D<=d_I log(1/abs(t))+P .                           quad (7)
  $
  Require the reverse with error $P$ for
  $abs(t)<=exp(-P_1)$ with $P_1<=P$ fixed sufficiently
  large. This concerns actual lifts only.

Choose $beta$ so all exterior factors at listed centers
have modulus at least $n^(-12)$ for both relative
signs. We can also impose this for all internal factors
at the initial inputs on the limiting ratios $w_i^0$.
There are $O(n^5)$ tests, each excluding length
$O(n^(-12))$. Work with large $n$ throughout, using
the crude isolated degree bound for smaller sizes.

At an initial input take $U>=H$ such that in all
listed disks
$
    abs(L_0)>=e^(-U), quad
         abs(1+beta w_i^0/w_l^0)>=e^(-U)
                        quad "on internal edges" .           quad (8)
$
The second inequality allows $beta$ to be chosen
before the initial strengths in an averaging argument.

#pagebreak()
= Bound for the outer sum

First suppose the listed defects are all nonzero.
At an initial input satisfying (8) the sum on
isolated lifts with $u>tau$ is at most
$
                        (1+U) exp(C E) .                    quad (9)
$
Count multiplicities. We justify the comparison,
since only the listed quartets receive a correction.

At generic inputs the lifts are simple of constant
finite number at most $2^n (3n)^3$, by the argument
on page twelve of the #er. In fact any three free
labels supply three independent columns. Use a good
open set stable under all free strength sign changes.
The logarithm of the modulus of $Y_*$ is bounded
above by $C(H+log^+(1/u))$ by the crossing bound
for a quartic. The sign mean of $abs(Y_*)^2$ is at
most $2^(-n) exp(C(H+log^+(1/u)))$ by page seven
there, even holding two labels fixed. Outside the
listed interiors the positive test is at most
$exp(C E) abs(Y_*)^2$. Thus the free sign mean of
the outer sum is at most $exp(C E)$. Here and below we may
sum the outer part with $u>=tau$ as well.

At each listed center enable those exterior sign
tuples with exterior factor product of modulus at
least $exp(-C_2 E)$, for $C_2$ sufficiently large.
There are only $exp(C E)$ enabled disks in all,
by the same squared mean deleting at most eight
edges. The exterior product changes on the collar
by at most one in log modulus, by the choice of
$beta$ and (5). The remaining factors cost at most
$P$ each there. As on page thirteen there, we may
set the test to zero at $u<tau$ on disabled tuples
without changing it on the collar. Its sum over the
whole good fiber after this change will be called
$S_T$. The sign mean of the number of enabled inner
lifts is at most $exp(C E)$ by the fraction of enabled
tuples and the crude degree.

#pagebreak()
= Subtracting and returning

Let $v_I$ be the number of cycle edges entering $I$,
and set
$
 h_I=(v_I+d_I)_+, quad
     J=sum_"enabled disks" h_I log(1/abs(Delta_I)) .
$
This is independent of varying strengths, counting
all 27 disks for every enabled exterior tuple.
On its inner lifts each disk has
$
               T<= h_I log(r_0/abs(t))+P .
$
Only the entering factors can have poles and they cost
at most $P/abs(t)$ each. Here (7) is used *before*
taking the positive part, so negative $d_I$ are allowed.
Jensen applied on the whole disk to (6) bounds the sum
of $log(r_0/abs(t))$ by $log(1/abs(Delta_I))+C H$.
This proves that $(S_T-J)_+$ has free sign mean at most
$exp(C E)$ on the good inputs, by page six.

This function is bounded above near the excluded
inputs and separately subharmonic on the good set.
The #ann removes the averages at cost at most $e^4$,
using relative radii $1/n,n$ around a good input
near the initial one. Each slice through a good
input has only finitely many bad parameters.
The argument is as on page thirteen of the #lg.
Thus $(S_T-J)_+<=exp(C E)$ there.

For such good inputs (8) holds with $U$ doubled by
continuity of the finite tests. A disk with $h_I>0$
contributes at least
$
           h_I log(1/abs(Delta_I))-(1+U) P .
$
Indeed for $log(1/abs(Delta_I))<=P_2 (1+U)$ use
nonnegativity, with $P_2=exp(C_3 H)$ sufficiently
large. Otherwise (6) gives two roots inside
$abs(t)=2 sqrt(abs(Delta_I/L_0))$ by Rouché.

#pagebreak()
= Transfer and unit charges

At these two roots (7) is two-sided. The entering
factors have modulus at least $1/(P abs(t))$, the
leaving ones at least $1/4$. The exterior product
keeps its lower bound up to a factor $e$ and the
internal factors cost at most $2U+C$ each in negative
log modulus by (8). Here the choice of $P_2$ absorbs
the cubic errors in the ratios and ensures the roots
are inner. Combining these estimates proves the disk
lower bound as on page fifteen of the #er.
The disk count now gives (9) at nearby good inputs.
Isolated lifts at the initial input with $u>tau$ pass
with their multiplicities by continuity and conservation
of number, proving (9).

For real strengths in $ {-1,1}$, or sufficiently small
complex perturbations of them, we use this consequence
of page four of the #er.
Order the quartet as $a<b<c<d$ in parameter values.
If $abs(a+d)>=e^(-C_4 H)$ with fixed $C_4$ and the
sum of the four parameters is sufficiently small
compared with this margin, (8) holds with $U=C H$
after the two bias choices of page five. Indeed
the calculation using signed cube roots of $1/Q'_I$
there is independent of the reference index, up to
factors bounded above and below by powers of $P$.
For the perturbations use continuity of the finite
tests. Arbitrary complex phases have no such bound.

This estimate also gives isolation at the original
data, even before excluding zero defects. On a curve
through a tested physical point, the bounded positive
part on the branches extends to the compact
normalization. Indeed no listed contact can be
approached with $u->0$, by the nonzero constant
or quadratic term in (6). At other contacts the
direct cutoff applies. A ratio of the $Q_i$ must
vary by interpolation at five parameters. Its zero
or pole forces $u->0$, so constancy contradicts
positivity. This argument uses the test before the
exterior tuples are disabled.

#pagebreak()
= Proof with the central charge

Let $t_j=0$ and let $L$ denote the block of $k$
positive labels of Theorem 1. On real physical lifts
with $X<=0$ set
$
      q(x)=Q(sqrt(x))
        =(x-Y)^2+x+X^2+Z^2-2 X sqrt(x).
$
For $0<x<=1$,
$
            q'(x)+q(x)=(x-Y+1)^2+x+X^2+Z^2
                                  -X (2 sqrt(x)+1/sqrt(x))>=0 .
$
Thus $f=log q$ satisfies $f'>=-1$. At $Z!=0$ the
value at zero is finite, so integration from zero gives
$
      F=sum_(i in L) (log abs(Q_i/Q_j)+3 t_i^2/2)>= B/2 .
$
Use the test of page five with
$
  D=A (F-B/4), quad A=C_5 max(1,H/B), quad E=A k H .           quad (10)
$
Thus $T>=2$ at the targets by the bias lower bound
$abs(Y_*)>=beta^(n/2)>=e^(-2)$ on the positive lifts.

At a quartet in (5), order its parameters
$a<b<c<d$. Put $delta=e^(-C_4 H)$ with $C_4$
sufficiently large. List the quartets with
$abs(a+d)>=delta$ and apply the unit test on page
eight, taking $C_0$ large compared to $C_4$.
On the remaining quartets $abs(b+c)<=2delta$,
by the sum bound of (5). Such a quartet cannot
contain zero, by the gaps. It has two positive
parameters $c,d$ and two negative ones. In polynomial
coefficients there
$
        Q(T)=(T^2-c^2)(T^2-d^2)+O(P u+delta).                quad (11)
$

#pagebreak()
= The two cutoff depths at the center

If this quartet avoids $L$, the logarithm of
$(c^2-x)(d^2-x)$ has derivative
$
            -frac(1,c^2-x)-frac(1,d^2-x)<=-2
$
from zero to the largest $t_i^2$ in the block.
All positive factors there have inverse bounds $P$
fixed by the gaps. Hence $F<=-B/2+P (u+delta)$
from (11), with $P$ fixed before $C_4,C_0$.
Use $B>=e^(-2H)$. This gives $T=0$ throughout
$tau/2<=u<=2tau$, choosing $C_4$, then $C_0$ and
finally $C_5$ sufficiently large.

If the quartet meets $L$, use
$F<=log u+C k H$ since $j$ is exterior. This gives
zero on the collar at $tau_*=exp(-C_6 k H)$ by
the cyclic bound on page six, taking $C_6$ large.
Set the test to zero below the respective cutoffs.
The local constancy in (5) gives the required gluing
on the branches.

Outside the listed interiors (10) costs at most
$C E$ on the support. This follows from
$abs(Q_i/Q_j)<=P$ away from the listed interiors,
since at any remaining small quartet $j$ is exterior.
On a listed disk the two-sided estimate (7) follows
from (10), with
$
             d_I=2A (k bold(1)_(j in I)-abs(L ∩ I)).
$
Indeed each internal $Q_i$ is $t^2$ times a factor
of modulus between $1/P$ and $P$. The other moduli
have the same bounds without $t^2$. We have proved
all test estimates for (9).

#pagebreak()
= From the center to the interior case

Isolation at the original array follows from page
eight. To apply (9) perturb parameters slightly,
keeping the center fixed, avoiding all zero quartet
sums. The conditions used may be kept with fixed
slack by increasing $H$ by an absolute constant.
The lower estimate at the chosen physical points
persists with bound one at nearby complex lifts,
uniformly in $beta$ by compactness of its interval.
Each isolated point contributes at least its local
multiplicity by conservation of number. This applies
also on $X=0$ and proves (1).

We now prepare the test for Theorem 2. Assume the
positive parameters $t_i$ and their negatives, with
$t_1>=e^(-H)$ and all gaps at least $e^(-H)$, where
$H>=log(n+2)$. Index by signed labels, so $t_(-i)=-t_i$.
Take any positive label $j$ with $q_j=q_(-j)$ and
keep those two strengths fixed. Put $x_i=t_i^2$.

Choose a nonempty set $L$ of other positive indices,
with weights $w_i>=1$, $W=sum_(i in L) w_i<=P$, and
real constants $abs(c_i)<=C H$. Assume that for
some $1/P<=B<=P$ the expression
$
           F=sum_(i in L) w_i (log abs(Q_i/Q_j)+c_i)           quad (12)
$
is at least $B$ on the physical lifts with $X<=0$.
Also require $F<=0$ on each quartic
$
                 Q(T)=(T^2-x_l)(T^2-x_h)
$
for distinct positive labels $l,h$ outside $L union {j}$.

We will prove a count of off-plane points on this side
by
$
                  exp(C W H^2 max(1,H/B))                    quad (13)
$
with the same isolation conclusion. Constants can use
the fixed constants in the size bounds. This criterion
will be applied without restrictions on values of the
charges other than the pair and unit hypotheses.

#pagebreak()
= A polynomial for an interior pair

A quartet in (5) now has either two complete pairs or
four distinct absolute parameters. Indeed if a whole
pair is present the other parameters sum to $O(P u)$,
forcing the other pair by the gaps. List the quartets
without complete pairs. The unit calculation applies
since there $abs(a+d)>=e^(-H)$.

Write $s=r_(-j)/r_j$. Use $p=ceil(C_7 H)$ and choose
$c in [1/8,1/4]$ in the polynomial
$
            g(s)=1-(1-c (1+s^3)^2)^p .
$
For $C_7$ large, $abs(g(s)-1)<=epsilon=e^(-C_8 H)$
on $0<=s<=1$ with $C_8$ as large as needed below.
It vanishes at $1+s^3=0$. Its degree is $6p$ and
the coefficients have bound $P$, with leading
coefficient of modulus at least $1/P$.

At every listed center on page four where both
labels $j,-j$ are exterior, we may require
$abs(g(s))>=1/P$ on either square root choice.
Indeed $s^2$ is real and differs from one by at least
$1/P$. Otherwise $X$ would be too small, since
$Q_(-j)-Q_j=4t_j X$. For the quartet polynomial
$Q_I$, evaluating at $-a$ gives modulus at least
$1/P$ by the gaps and absence of pairs. Comparing
with its value zero at $a$ shows its linear
coefficient has modulus at least $1/P$ since the
cubic coefficient is $O(P tau)$. This persists at
the center. Consequently $abs(1+s^3)>=1/P$, using
reality of $s^2$. The constants here are independent
of $C_0$ for $C_0$ large.

#pagebreak()
= The interior cutoffs

In fact $abs(g(s))<r$ for small $r$ forces
$1-c(1+s^3)^2$ within $C r/p$ of a $p$th root of
unity by taking a logarithm near one. The excluded
length in $c$ is at most $P r$. There are only
$O(n^4)$ tests, proving the choice of $c$.

Set $A=C_9 max(1,H/B)$ and take
$
    D=A (F-B/2)+4 A W log abs(g(s)), quad E=A W H^2 .
$
At physical targets $s in [0,1]$, so $T>=2$ by
$A B>=C_9 H$ if $C_8$ and $C_9$ are large.
At a nonlisted quartet missing $j$ we have
$s=plus.minus 1+O(P u)$ by (5). The polynomial thus
has modulus at most $1+P u$. This bound follows
also by differentiating on $abs(s)<=2$. If the
quartet avoids $L$, (12) gives $F<=P u$ by the
gap bounds. Cut at $tau$ in this case. If it meets
$L$, use $F<=log u+C W H$, cutting instead at
$tau_*=exp(-C_(10) W H^2)$.

At a nonlisted quartet containing $j$ there is
a complete pair through $j$. As on page nine of the
#er, $abs(1+s^3)<=P u^(3/2)$ since the opposite
circuit coefficients are exactly negatives and the
endpoint calculation there used only the pair.
Thus $log abs(g(s))<=log u+C H$, while
$F<=W log(1/u)+C W H$. Again cut at $tau_*$.
In each case the expression vanishes on the
factor-two collar by page six. Choose $C_8,C_7$
first, then $C_0$, $C_9$, $C_(10)$ sufficiently
large in that order. The upper bound $D<=C E$ on
the outer support follows by the same estimates
and the degree of $g$ at $u>=tau$.

#pagebreak()
= The listed disks and a curvature inequality

On listed disks the contribution from (12) has the
same calculation as on page ten with weights $w_i$.
For $log abs(g(s))$ the coefficient of $log(1/abs(t))$
in (7) is $6p$ if $j in I$, zero otherwise.
Indeed when $j in I$ the other label $-j$ is exterior,
so the leading term applies for small $t$. If just
$-j$ is in $I$ use $g(0)>=1-epsilon$. If neither
is in $I$ use the lower bound at the center.
These give the two-sided bounds for $abs(t)<=exp(-P_1)$,
using the coefficient estimates, and the upper bound
throughout the inner region.

This proves (13) by pages five to eight and the
transfer of page eleven. In perturbing the parameters
keep the opposite pairs, so all listed defects can
be made nonzero. The inequalities on $F$ can be used
with slack $B/10$ by continuity on the finite list
of target and contact points. All weighted sums and
the choices of $c,beta$ are uniform for this transfer.
The lower bound at physical targets persists by
continuity on the compact intervals of choices. The
weight formulas and (12) need only be fixed at the
original data.

For the choice of blocks put
$
   dd f=(x (1-x) f')', quad f(x)=log Q(sqrt(x)).
$
At a physical target and $0<x<1$ we claim
$
                     dd f>=-2+c_*                           quad (14)
$
for an absolute $c_*>0$. On a reflected quartic use
$log abs(Q(sqrt(x)))$ away from the two roots in
$x$. There $dd f<=-2$, since for $0<=y<=1$
$
     dd log abs(x-y)=-1-frac(y(1-y),(x-y)^2).
$

#pagebreak()
= Checking physical curvature

For the logarithm of a sum of positive functions,
$dd$ gives at least the weighted average of its
values on their individual logarithms, with weights
proportional to their values. The difference is
$x(1-x)$ times the variance of the logarithmic
derivatives. Thus in (14) the terms $X^2+Z^2$ and
$-2 X sqrt(x)$ present no difficulty, omitting any
zero terms. Their logarithms give zero and $-1/2$.
It remains to use
$
                  q=(x-Y)^2+x=x^2+(1-2Y)x+Y^2 .
$
For $Y<=1/2$ apply the same inequality to the
nonnegative monomials. The logarithm of $x^k$ gives
$-k$ and the mass outside $x^2$ has a uniform lower
bound. Indeed $1-2Y>=1/2$ if $Y<=1/4$ and otherwise
$Y^2>=1/16$.

For $Y>=1/2$, expanding $(2+dd log q)q^2$ gives
$
 Y^2 (2Y^2-2Y+1)+2 Y^2 (3-2Y) x
                      +(2 Y^2-6Y+2) x^2 .
$
Its minimum on $[0,1]$ occurs at an endpoint.
This follows from concavity for $1/2<=Y<=3/2$.
For $Y>=3/2$ it suffices to check the convex case,
where its derivative at one is
$-4Y^3+10Y^2-12Y+4<0$ by differentiation.
The value at one is
$(1+(1-Y)^2)(2(Y-1/2)^2+1/2)$.
Both endpoint values are bounded below by
$c(1+Y^2)^2$, so (14) follows.

This calculation concerns the full physical range
$X<=0$, including points on the symmetry plane and
arbitrarily far from the array.

#pagebreak()
= Three choices for actual gaps

Use $f$ and the contact functions of page fourteen.
Here are ways to meet (12), using only the positive
parameters. Each comparison uses a block of consecutive
indices including $j$, with all its other labels in
$L$. Contact roots for the comparison are necessarily
outside the block.

*Interior.* Take $k$ neighbors on each side, using
a block with $x_i<1$. Let
$
    z(x)=log frac(x,1-x), quad h(x)=-log(1-x).
$
Pair the neighbors at equal index distances. Within
each pair take positive weights that interpolate
$z(x_j)$ from $z(x_i)$, rescaled so the smaller
weight is one. Use
$c_i=(2-c_* /2)(h(x_i)-h(x_j))$.
These constants satisfy the size bound if
$1-x_i>=e^(-C H)$ on the block.
In the variable $z$ the second derivative of
$f+(2-c_* /2)h$ equals
$
             x(1-x)(dd f+2-c_* /2).
$
Thus the weighted difference (12) is nonpositive
on contact functions. At physical points it is
at least
$
 B=frac(c_*,4) min_"block" x(1-x)
                  sum_(i in L) w_i (z(x_i)-z(x_j))^2 ,
$
by subtracting the corresponding quadratic.

*Near zero.* Take all predecessors and $k$ successors
with unit weights. Set $c_i=3(x_i-x_j)/2$.
The contact derivatives throughout the block are
at most $-2$, with a possible large negative value
near its upper end. We detail the effect of the
predecessors on page seventeen.

#pagebreak()
= One-sided choices

With *near zero* from page sixteen, test
$
 B=frac(1,2) sum_(i in L,i>j)(x_i-x_j)
                -4 sum_(i in L,i<j) log(x_j/x_i)>0 .
$
Indeed on contacts $f(x)+3 x/2$ is concave and
decreasing since both roots are above the block.
Its tangent line at $x_j$ gives the desired upper
bound as $sum_(i in L)(x_i-x_j)>=0$.
For the physical lower bound use $f'>=-1$ for
successors and $f'<=2/x$ for predecessors. The latter
follows from the stronger estimate
$
                  x f'(x)<=2-1/6                           quad (15)
$
on page ten of the #sa, using $t=sqrt(x)$.
Also $x_j-x_i<=log(x_j/x_i)$ for $i<j$.

*Near one.* Take $k$ predecessors and all successors
with unit weights. Set $c_i=-2 log(x_i/x_j)$ and test
$
 B=frac(1,6) sum_(i in L,i<j) log(x_j/x_i)
              -3 sum_(i in L,i>j) log(x_i/x_j)>0 .
$
For contacts $f(x)-2 log x$ is concave and increasing
as a function of $log x$. Each root $y$ lies below
the block and contributes $log(1-y/x)$, with derivative
$y/(x-y)$ in this variable. Now the tangent line gives
the upper bound by the sign of the sum of log changes.
The physical lower bound uses (15) for predecessors
and $f'>=-1$ for successors.

These two choices give (13) whenever the tested $B$
also has the required lower bound $1/P$. They apply
with nonuniform gaps, just as the interior test does.

#pagebreak()
= Bounds for nearly uniform spacing

Assume the positive gaps and the gap from zero are
between $c/n$ and $C/n$ for fixed constants. Take
$H=O(log n)$ sufficiently large for the hypotheses
and put $K=ceil((n^2 log n)^(1/3))$. Take $n$ large.

If $j>2K$ and $m-j>2K$, use the interior choice with
$k=K$. Throughout the block $x$ is comparable to
$x_j$ and $1-x$ is comparable to $1-x_j$, by the
two-sided gap bounds. The latter quantity is at
least $c K/n$ even when $t_m=1$. By the derivative
of $z$, at index distance $l$ the change of $z$ has
magnitude comparable to
$
                frac(l sqrt(x_j),n x_j (1-x_j)).
$
Hence the weights are bounded and $B>=c K^3/n^2$.
This gives (13) with exponent $O(K (log n)^2)$.

For $m-j<=2K$ use the choice near one with
$k=ceil(C_1 K)$, $C_1$ a sufficiently large fixed
constant. In that block a log change has magnitude
comparable to $l/n$. Thus $B>=c K^2/n$ and the
same bound applies.

For $j<=2K$ use the choice near zero with
$k=ceil(C_2 (n^2 K)^(1/3))$. The sum on predecessors
is $O(K)$ since $x_j/x_i<=C (j/i)^2$ and
$sum_(i=1)^j log(j/i)<=j$. On successors the sum of
the differences of squares is at least $c k^3/n^2$.
Choose $C_2$ sufficiently large to obtain $B>=K$.
Thus the exponent in (13) is
$O(n^(8/9) (log n)^(19/9))$. Reflecting gives the
same count on the other side and proves (3).
