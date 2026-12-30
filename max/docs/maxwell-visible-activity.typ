#set document(title: "Sign transport with the normal coefficient on a Coulomb cone")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let rd = link("maxwell-ruling-data.typ")[radial estimates]
#let cb = link("maxwell-convex-bands.typ")[convex band argument]
#let ep = link("maxwell-euler-probes.typ")[differential tests]
#let fp = link("maxwell-folded-priority.typ")[folded sign test]
#let ct = link("maxwell-contact-transfers.typ")[contact transfer proof]
#let wedge = $∧$

= Keeping the normal coefficient

When one squared distance is small, it
is useful to project the field equations
to the cone where that distance vanishes.
But the very quantity used to define
the edge of the region can then be lost.

At a cancellation with the distinguished
term, its scalar multiplier can sometimes
be read from the other terms on the cone.
We show how to use that scalar in a sign
test even when it is as small as
$exp(-n^(1.006))$. The projection error
must be small on this scale.

The difficulty is the variation of the
scalar among points indistinguishable
from the perspective of a transverse
equation. We first handle a large angular
derivative directly. In the other region
we use a radial equation augmented by
that derivative. The #rd bound the
variation of the scalar, once we recover
the field of the retained terms on a
whole radial disk.

This paper proof is on the exact cone.
It requires bounds on the other distance
depths and a supply of actual square roots.
The latter can come from points slightly
off the cone.

#pagebreak()
= Assumptions

Use the data of pages two and three
of the #rd. Write
$
 z=y_j+y nu(t), quad G_i=1-2b_i dot z+k_i z dot z , \
 H_I=sum_(i in I) frac(q_i C_i,v_i^3), quad
 B_j=C_j/y, quad F=H_I wedge B_j, \
          E=(F,partial_t F), quad lambda=frac(L H_I,y)
$
with $L B_j=1$ as there. Use maximum
norm on the test vectors. Require
$
  n^(-B)<=abs(y)<=n^B, quad abs(t)<=n^B, \
  G_i=v_i^2, quad s_i=-log abs(G_i)<=n^(0.95) quad(i in I), \
 norm(F)<=exp(-n^(1.018)), quad
                     abs(log abs(lambda))<=n^(1.006).        quad (1)
$
Use continuous data on a compact metrizable
space, including the roots on $I$, with
$v_1=1$. Test disks are continuous maps
from the open unit disk with holomorphic
$(y,t)$. Also use continuous nonzero
actual roots $u_i$ for all $n$ labels,
with the approximation and agreement
on page two of the #fp. In particular
$
         abs(u_i^2-G_i)<delta/10^5, quad delta=n^(-C_0)
$
for a sufficiently large fixed $C_0$.
At the distinguished label $G_j=0$.
At most three squares have modulus at
most $10delta$ on the coordinate box
enlarged by one, by page three of the #ep.
All bounds use fixed exponents.

#pagebreak()
= The sign test

Use real constants $a_0,a_1,a_2$ of
absolute value at most $n^C$ and let
$
       h=a_0+a_1 log abs(y)+a_2 log abs(lambda).
$
Assume $-1<=h<=0$ on the actual space.
A window prescribes a direction for each
$u_i$ with angular tolerance $pi/5$.

*Theorem.* For sufficiently large $n$,
for every input window there is a
continuous function into $[0,1]$,
subharmonic on every test disk, with
$
 "value" >=exp(-n^(0.982)) quad
   "in the input window at" h>=-10^(-12), \
 "positive set in at most" exp(n^(0.982))
                 " windows and in" h> -0.01 .                 quad (2)
$
In particular on a compact bordered
Riemann surface with $(y,t)$ holomorphic
inside, the output list at points above
the latter threshold carries harmonic
measure at least $exp(-n^(0.982))$ from
any interior launch covered by the first
line.

Use the #cb twice, with
$
 ell=log(n+2), quad gamma=10^(-10) ell^(-4),
                 quad Lambda=T/(100 ell)
$
in each use, specifying $T$ separately.
The roots and coordinate box meet the
common hypotheses. Take the cyclic order
from page five of the #ct restricted to
$I$. For either order of the coordinates
all squares are polynomials of fixed
degree with polynomially bounded
coefficients.

#pagebreak()
= The angular test

For the first application take $t$
as transverse variable, holding $y$
fixed. Use just the raw range, with
$
     T=n^(1.016), quad b_0=n^(1.013), quad
                    b_0<=f<=n^(1.02).
$
Use $F$ as the probe. Its bound on
local bidisks of radius $e^(-C n^(0.95))$
on the graph of the signs on $I$ is
$e^(C n^(0.95))$ for suitable constants.
Indeed continue the roots by (1) and
use (1) of the #rd. These holomorphic
functions agree on the same sheets.
With
$
 P(f)=log sup_(abs(w)<=e^(-f)) norm(F(y,t+w))
$
put
$
 Z=max lr((0,max_f (P(f)+Lambda log(f/b_0)))), \
                Phi_a=Z+T(h+h^2/4).                         quad (3)
$
Then $Z$ is continuous by the continuous
suprema before taking logs and truncation.
We have $Z<=0.001 T$ by the range and
upper bound. Near $b_0$, through $2 b_0$,
the score with bonus is $o(T)$ from above.
At $f>=n^(1.02)/2$ it is negative, by
(1) and the local derivative bounds
$exp(C n^(0.95))$ on a smaller bidisk.

Thus whenever $Phi_a>=10^(-5) T$, the
grid in the #cb can be restricted to
indices with both neighbors $0.99 b,1.01 b$
in range. Rounding down increases or
preserves $P$, and (6) there is immediate.

#pagebreak()
= A large angular derivative

All terms on $I$ are retained throughout
this application. In (8) of the #cb use
$h$ itself on the retained sheets to
model the common shift. It is locally
pluriharmonic on (2) there. In fact the
bound on $lambda$ in (1) holds up to a
factor of two on those neighborhoods,
since $b>=n^(1.013)$ and the derivatives
of $lambda$ cost at most $exp(C n^(0.95))$
on the smaller bidisk above. The resulting
Lipschitz bound for the shift is at most
$exp(2 n^(1.006))$, which suffices for (3)
there, and (4) there holds with zero
error. This checks all raw hypotheses.

Use the theorem there with $A=1$ and
$c=10^(-5)$. For each input window
we have a test with cost $n^(0.981)$
in both logarithms, valid for
$Phi_a>=10^(-5) T$ and supported where
$Phi_a>0$ for its positive values. In
particular these require $h> -0.01$
by page four.

Write $T_a=n^(1.016)$ for this fixed
$T$. We have the implication
$
 h> -10^(-6), quad Phi_a<1.5 dot 10^(-5) T_a \
       ==> quad norm(partial_t F)<exp(-2 n^(1.012)) .        quad (4)
$
Otherwise at $f=n^(1.015)$ the first
Taylor coefficient gives
$P(f)>=-f-2 n^(1.012)$ by Cauchy.
The bonus there divided by $T_a$ tends
to $2 dot 10^(-5)$, contradicting the
upper bound on $Phi_a$.

#pagebreak()
= The radial priority

Work on the open set on the left of (4).
We now take $y$ transverse with $t$ fixed.
Use the two ranges of the #ep and the
tests (2) of the #rd with the scores of
pages fourteen and fifteen there. Thus
$
  T=n^(1.01), quad b_0=n^(0.006), quad K=n^(0.002), \
  Z=max lr((0,max_(f," range")
                (P(f)+Lambda log(f/b_0)))) , \
            Phi_r=Z+10^6 T (h+h^2/4) .                      quad (5)
$
Here $P(f)$ in the first range is the
maximum of
$
                 log M_U (f)-r_U f+W_S
$
over legal tests $U$ of order $r_U$
and deletion set $S$, as in (7) of the
#ep. In the second range it is the raw
log supremum of $E$, denoted by $P^0$.

By (1) and (4) we have
$norm(E)<=exp(-n^(1.012))$. The joint
comparison on page fourteen of the
#rd applies. Thus $Z$ is continuous and
$
                     10^(-5) T<=Z<=0.02 T .                 quad (6)
$
The lower bound is (15) there. For the
upper bound use the largest bonus, at
$n^(1.02)$, and the upper bounds $C K$
for the first range, $C n^(0.95)$ for
the second. As on pages seventeen and
eighteen of the #ep, maximizers avoid
a factor $1.02$ at the two outer ends.
Take grids as on page seven of the #cb
with both neighbor scales inside the
full range.

#pagebreak()
= Radial bands and legal tests

Each score before the bonus is
nonincreasing in $f$ in its own range.
The three comparisons (6) in the #cb
hold for *every* index in our grids.
Where a scale exceeds the top of the
coarse range use the raw score one unit
below it plus $C ell$. When $0.99 b$
falls below the raw range use the larger
of the coarse score there and the raw
score at $b$, up to $o(gamma Lambda)$.
These are the two directions on pages
eighteen and nineteen of the #ep. Their
proof uses just the field and clearance
bounds on the two ranges for this step,
as on page thirty-six of the #fp.
The loss $O(Lambda/b)$ in the first
direction is also $o(gamma Lambda)$.

Take $c=5 dot 10^(-6)$ and $A=10^6$ in
the #cb. In every band the raw probe has
the same chart bounds as on page four,
now also for the first angular derivative.
In the coarse case the terms are linear
in the strengths with polynomial dependence
of fixed degree on $(y,t)$ and the inverse
roots. The individual weights satisfy
the bounds as in the #ep, including
$o(gamma Lambda)$ since $n K+n^(0.97)$
fits this estimate. The guard, comparison
and clearance are exactly the conclusions
on page fourteen of the #rd applied with
the three bounds (1) of the #cb. We can
use $C_1=0$ in (5) of the #fp.

It remains to verify recovery of $h$
at the center, at other actual points
there, and on the small model neighborhoods.
This is the main use of the derivative
in the radial tests.

#pagebreak()
= Which terms need to be read

Fix an index $b$, priority band $p$ and
weight grid point $h_0$ as on page eight
of the #cb. Write $H,psi$ for (8) there.
The following argument is on the open set
(7) there. In the raw range put $P=I$.
In the coarse range put
$
         P={i in I:D_i<H-sigma Lambda}, quad
          D_i=-log abs(q_i), quad sigma=10^(-4).
$
Again $P$ without an argument is a list.
We may assume the existence of a near
point. We claim
$
                        H>=0.3 Lambda .                     quad (7)
$
At such a point take a winning test $U$
at $b$, the vector itself in the raw case.
By (1) there and $Q(b)>=-40 gamma Lambda$,
$
 log M_U (1.01 b)-log M_U (b)
                         <=-0.009 Lambda .
$
This uses $0.01 r_U b=o(gamma Lambda)$
for the coarse tests, zero for raw.
By convexity in log radius we have
$
       log M_U (b)<=log M_U (b/2)-0.45 Lambda .
$
The first term on the right is $o(Lambda)$
from above by the chart bounds, valid
also at twice this log radius range
toward larger disks. Indeed $b/2$ still
dominates the logarithmic chart costs
$O(K)$ or $O(n^(0.95))$ in the respective
cases. Now (7) follows from the near
condition and the bounds for the shifts
and individual weights.

#pagebreak()
= The common shift

Define $H_P,F_P,E_P,lambda_P$ using
the terms on $P$. On the open set of
the band the approximation
$
               abs(lambda_P-lambda)<=e^(-0.28 Lambda)        quad (8)
$
holds at *all* actual points. Indeed for
omitted terms use $D_i>=H-sigma Lambda$
and (1), (7). It follows in particular
that throughout the band
$
      abs(lambda_P)>=exp(-2 n^(1.006)) .
$
Use as $hat(psi)$ the formula for $psi$
with $lambda$ replaced by $lambda_P$ in
$h$. This gives (4) of the #cb since
(8) is also a relative approximation to
better than any inverse polynomial. Here
we have used $n^(1.006)=o(Lambda)$, with
all the fixed power factors in (8) already
absorbed.

For the raw case we need only check the
extension and (3) there when $b>=n^(0.96)$.
The absolute derivative bounds for
$lambda_P$ can cost $exp(C n^(0.95))$.
For *relative* bounds this alone would
leave the cost $exp(2 n^(1.006))$, which
can be too large even in the raw range.
We therefore use (4) of the #rd in both
ranges.

At every near point in either range
the retained powers are holomorphic
on the disk $abs(Delta y)<=r=e^(-b)$.
In fact clearance gives
$
                   s_i<=(1-eta)b quad(i in P),
                            quad eta=10^(-5)
$
in the coarse case. In the raw case
use $s_i<=n^(0.95)$. Relative changes
of retained squares are $o(1)$ there.

#pagebreak()
= Bounds on a radial disk

We show, at each near point,
$
       sup_(abs(w)<=r/400) norm(E_P (y+w,t))
                                <=exp(-0.2 Lambda).         quad (9)
$
In the raw case this follows immediately
from (1) of the #cb at $b$ and (7).
In the coarse case we will need the
following stronger fact about the
central derivatives. For $0<=l<=140$,
$
              norm(partial_y^l E_P)<=exp(-0.28 Lambda).     quad (10)
$
To see this, also use the raw precision
$d=n^(0.98)$, *regardless of which score
is largest*. The open set (7) and the
tangent identity (9) of the #cb give
$
 P^0 (d)<=-H-psi+1.7 gamma Lambda
                              -Lambda log(d/b) .            quad (11)
$
Indeed the joint maximum bounds
$P^0 (d)+Lambda log(d/b_0)$ and the
convex function lies above its tangent.
Cauchy at this raw precision for $E$
costs at most $exp(C n^(0.98))$. Use
$d/b>=n^(0.01)$, then remove omitted
terms, whose derivatives of these orders
cost at most
$
          exp(-H+sigma Lambda+C n^(0.95))
$
in sum, by the full root bounds in (1)
and the fixed derivative orders.
Together with (7) this proves (10).

In particular large low Taylor coefficients
which a differential operator could have
discarded are separately controlled on
the near set.

#pagebreak()
= Differential information

Still in the coarse regime, choose for
$S$ all labels in $I$ at depth at least
$K$. Take the legal test using $D_S E$
as in (3) of the #rd, allowing an empty
$S$. The score bound at $b$ gives
$
          log sup_r norm(D_S E)<=-H+10^(-5) Lambda .
$
Indeed the additive losses are at most
$10^(-6) Lambda+o(Lambda)$ together with
$2 gamma Lambda$. This test already omits
the terms of $S$. On the whole disk we can
drop the remaining labels outside $P$ with
error at most
$
                 exp(-H+sigma Lambda+C K) .
$
Their squares have center modulus above
$e^(-K)$ and the test has fixed order.
Thus
$
                 sup_r norm(D_S E_P)<=e^(-0.28 Lambda).     quad (12)
$
The identity with the operator applied to
$E_P$ holds holomorphically throughout,
including zeros of squares deleted in (2)
of the #rd. In particular we need *no*
holomorphic continuation of an omitted
term in $S$.

One may still have a zero of a polynomial
$G_i$ from the operator itself very close
to the center. We give both inversions
on the next page, for an arbitrary
holomorphic input. The case of a nearby
zero and that of a more distant one use
different data.

#pagebreak()
= Inversion with or without a zero

Take a step $W=L_i (m,d) U$ of $D_S$,
with the other operation, if it precedes
this one, included in $U$. Here $m<=120$,
$d=5/2$ or $5/2+20$. On a disk of radius
$R=r$ or $r/20$, suppose $W$ has bound
$M$. Since $G_i$ is affine with slope of
modulus at least $n^(-C)$, it has one
simple zero on the line.

If the zero is within $R/10$ of the center,
expand about it. As in (17) of the #ep the
multiplier on degree $p$ is
$
       (partial_y G_i)^m product_(l=0)^(m-1)(p+d-l),
$
of modulus at least $n^(-C)$. Cauchy
on the circle of radius $R/2$ about
the zero gives bound $n^C M$ for $U$
on the concentric disk of radius $R/4$
there, hence on the disk of radius $R/20$
about the original center.

Otherwise $abs(G_i)>=e^(-C b)$ on the
disk of radius $R/20$ about the center.
Recover $G_i^d U$ there by Taylor to
order $m-1$ at the center with integral
remainder from $G_i^(d-m) W$. The needed
central derivatives are at most
$exp(-0.28 Lambda+C b)$ by (10) and the
fixed order polynomial coefficients,
since there are at most 140 derivatives
in total. After division by $G_i^d$
this bounds $U$ by
$
              e^(C b) (M+e^(-0.28 Lambda)).
$
Applying the steps in reverse order at
most twice proves (9) by (12) and
$b=o(Lambda)$ in the coarse case.

#pagebreak()
= Stability of the model weight

We check (2), (3) of the #cb. If
$b>=n^(1.007)$, use the direct relative
derivative bound of page nine. As on
page five, by the absolute derivative
bound and (8) the value of $lambda_P$
stays within half its central modulus in
(2) there. The first derivatives of the
modeled shift cost at most $exp(4 n^(1.006))$
there, which suffices.

Otherwise use (4) of the #rd with (9),
on the smaller concentric disk of radius
$r/800$. The log loss $O(b)$ is $o(Lambda)$
also in this part of the raw range. We get
$
        abs(y partial_y lambda_P+3 lambda_P/2)
                             <=e^(-0.1 Lambda) .
$
Multiply by the local power $y^(1/2)$
and integrate from the center. The
function $y^(3/2) lambda_P$ changes by
at most $n^C exp(-0.1 Lambda)$. Thus
$lambda_P$ stays within a factor of two
in modulus of its central value and
$
           abs(partial_y lambda_P/lambda_P)<=n^C             quad (13)
$
on this disk. Here we used $abs(y)>=n^(-B)$
at the center and page nine. For large
$n$ this disk contains the $y$ range
$abs(Delta y)<e^(-(1+kappa)b)$ in (2)
of the #cb.

It is important in (13) that it is the
*retained* coefficient that varies slowly.
The Lipschitz bound for just the numerical
values on actual points would not suffice
to build a test on the model.

#pagebreak()
= Changing the free coordinate

Extend also in $t$ to $abs(Delta t)<20 e^(-V)$
with $V=n^C$ as large as necessary in
the #cb. The retained squares change
by $o(1)$ in relative value throughout
this neighborhood by page nine. Thus
$lambda_P$ and its first and second
derivatives are at most $exp(C n^(0.95))$
in modulus, by the product rule and
$abs(y)>=n^(-B)$ at the center. With
$V$ large enough, the lower bound from
page thirteen persists up to another
factor of two, and (13) persists with
an increased polynomial. This gives
the desired $o(1)$ oscillation in $t$
and polynomial Lipschitz bound in $y$
for $hat(psi)$ when $b<n^(1.007)$,
allowing for all polynomial factors.

On every such neighborhood
$
      a_0+a_1 log abs(y)+a_2 log abs(lambda_P)
$
is pluriharmonic on the retained sheet,
and these formulas agree on overlaps by
their definition. The same holds after
the affine substitution in (8) there.
This verifies the model conditions in
both ranges. At any attached actual point
the agreement follows from (8) here,
with no nearness assumption.

The theorem of the #cb now gives tests
of cost $n^(0.981)$ on the open set of (4)
for every input window at
$Phi_r>=5 dot 10^(-6) T$. By (5), (6)
this includes all points there with
$h>=-10^(-12)$. Every positive value
requires $h> -10^(-7)$ by the same bounds,
since $h+h^2/4<=3h/4$ on $[-1,0]$.

#pagebreak()
= The two tests together

Use zero to extend the radial test to
$
                 Phi_a<1.5 dot 10^(-5) T_a .
$
The gap in $h$ on page fourteen ensures
continuity and subharmonicity on test
disks across this extension. Denote it
by $U_r$ for the given input. Put
$
                          d=exp(-n^(0.981)).
$
Take $W$ to be the maximum of the angular
tests of page five for that input and for
all the output windows of $U_r$. Use
$
 cases(
  max(W,d U_r) & "if" Phi_a<1.5 dot 10^(-5) T_a,
  W & "otherwise".)
$
On the overlap where $Phi_a>=10^(-5) T_a$,
we have $W>=d$ wherever $U_r>0$ by the
angular conclusion. Thus this pasting is
continuous and subharmonic on test disks.

In the input window at $h>=-10^(-12)$
the lower bound is at least $d^2$.
The list size is at most
$
                         d^(-1)+(1+d^(-1))d^(-1).
$
Each positive value requires $h> -0.01$.
These estimates prove (2).

This use of the normal coefficient does
not require assigning it a value on every
sheet of an algebraic projection. We
recover it on the local retained graph
only where the comparison needs it.
The proof does require the lower bound
in (1). A general extra harmonic function
on the actual space need not have such
a representation.
