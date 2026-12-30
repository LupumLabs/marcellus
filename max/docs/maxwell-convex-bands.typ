#set document(title: "Sign transfer with a varying boundary weight")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let fp = link("maxwell-folded-priority.typ")[folded sign test]
#let ep = link("maxwell-euler-probes.typ")[differential tests]
#let dp = link("maxwell-distance-priority.typ")[distance priority proof]
#let am = link("maxwell-active-minors.typ")[active pole proof]

= A varying weight

In the #fp a single transverse test uses
a set of retained signs depending on a
height threshold. Its dependence on the
threshold can be discontinuous. That is
why the additional weight in that test
has a small prescribed range.

We give a gluing argument for a weight
varying on the full scale of the height.
There is no need for continuous dependence
of the retained set on the threshold.
The weight only has to be recoverable on
the retained signs in the particular band
where it is used. It can be much more
sensitive to changes in the free coordinate
than in the transverse coordinate.

We add a strictly convex function of the
weight to the priority. Its tangent at a
fixed weight value uses a single threshold
on a short interval. At both ends of the
interval the tangent is low enough that
we can extend this test by zero. This
makes it possible to order all the bands
by one scalar.

We specify the hypotheses for combining
two ranges of precision as in the #ep.
A single range also works. The results
are on paper.

#pagebreak()
= The data

Keep the constants, spaces and comparisons
of pages two to six and thirty-two of the
#fp, with the changes below. In particular
the actual roots are continuous and all test
disks have holomorphic $Y=(y,t)$. Use their
windows of directions with tolerance $pi/5$.
The actual space may be relatively open in
a compact metrizable space as there. Put
$
 ell=log(n+2), quad X=n^(0.95)+n^(2/3) ell, \
 gamma=10^(-10) ell^(-4), quad
                  Lambda=frac(T,100 ell) .
$
Use either or both of these ranges.

+ Coarse. Use $T=n^(1.01)$, precision
  $n^(0.006)<=b<=n^(0.97)$ and the
  differential or other probes of pages
  three and four there. Keep $K=n^(0.002)$.
+ Raw. Use a single vector as on page
  thirty-two there, with all the signs
  on $I$ retained and with zero individual
  weight. Take $n^(0.96)<=b<=n^C$ and
  $n^(1.01)<=T<=n^C$ with fixed exponents.
  The same $T$ is used throughout a joint
  maximization.

At precision $b$ the transverse disk has
radius $e^(-b)$ in $y$. For the suprema
$M_a (d)$ at precision $d$ put
$P(d)=max_a (log M_a (d)+w_(a)(d))$,
using only legal recipes. In the
raw range this is simply a log supremum.
This notation omits the height $H$ and the
common shift $psi$ of (2) there.

#pagebreak()
= Recovering the weight in one band

First work with one range and a single
$b,H$. Use
$
          Q(d)=H+P(d)+psi, quad abs(H)<=C T .
$
Require the size and upper bounds (3), (4)
of the #fp and the local hypotheses of
page five there in the coarse case. Thus
$
    abs(psi)<=10^(-6) Lambda, \
 Q(d)<=2 gamma Lambda-Lambda log(d/b)
                       quad (d=b,0.99 b,1.01 b).             quad (1)
$
The individual weights obey the same
$o(gamma Lambda)$ size bound as there
with the new $gamma$. Near points satisfy
$Q(b)>=-40 gamma Lambda$. Retain the signs
on $P$ in the notation of page five there
in the coarse case, on $I$ in the raw case.
We distinguish the set $P$ from the score
$P(d)$ by the argument.

Use a continuous common shift $psi$ on
the actual space. In place of its model
and Lipschitz requirements on page four
there we assume the following. On the
retained graph use neighborhoods of
the near projections
$
 abs(Delta y)<e^(-(1+kappa)b), quad
                            abs(Delta t)<20 e^(-V),          quad (2)
$
on the same local sheets, $kappa=10^(-7)$.
Take $V=n^C$ sufficiently large as on pages
nine and ten there. In the raw case use
the whole near set of the vector. The next
conditions need only hold if this set of
near points is nonempty.

#pagebreak()
= One-band lemma

Require a continuous plurisubharmonic
$hat(psi)$ on the union of (2). On each
such neighborhood require
$
  "oscillation in" t <=o(1), quad
   "Lipschitz constant in" y <=J e^b ,                       quad (3)
$
where $J=exp(C K)$, or $exp(C n^(0.95))$
in the raw case. Require also
$
                     abs(hat(psi)-psi)=o(1)                 quad (4)
$
at *every* actual point whose projection
with retained signs is in that union.
All bounds are uniform. In particular
(4) includes points for which nearness
has yet to be proved. There is no
assumption on $hat(psi)$ away from
these neighborhoods.

*Lemma.* The conclusion on page six
of the #fp holds with
$
                           E=n^(0.98) .
$
Explicitly, for each input window there
is a continuous function between zero
and one, subharmonic on every test disk,
with value at least $exp(-E)$ in the input
window where $Q(b)>=0$. Its positive set
is covered by $exp(E)$ windows and lies
in $Q(b)>-20 gamma Lambda$.

We detail the changes to that proof.
Three issues are the agreement of
weights, the dependence on $gamma$ and
the increased range for $T$ in the raw
case. No limits of the common shifts for
different bands will be used.

#pagebreak()
= Agreement and pullback

In the coarse case (7) and (8) of the #fp
are unchanged. In (9) there replace the
common shift by $hat(psi)$. Use (2),
allowing ten times the thickness originally
used in $t$. By (3) this new term varies
by $o(1)$ on each neighborhood, since
$J e^(-kappa b)=o(1)$. At its center (4)
gives the comparison to the original
$Q(b)$. Thus on pages nine and ten the
same candidates compete, in the sense
that a winner anywhere on (2) is within
one log unit at the center. The guard
and agreement on overlaps apply to give
one plurisubharmonic germ with the same
$J e^b$ Lipschitz bound in $y$.

Use this germ throughout the surface
construction. The evaluation at a local
representative of a group of zeros and
at a witness have the *same* coordinate
$t$. Hence the comparison on page
twenty-seven there only uses the
Lipschitz bound in $y$. The witnesses
have moved by at most $4e^(-V)$ in $t$
from the actual centers, inside (2).

At an attachment on page twenty-nine,
the attached point has the retained signs
and lies inside (2) for the nearby center.
Use (4) here before the comparison with
its own score on page thirty. This proves
$Q(b)>=Q_("center")(b)-o(1)$ exactly as
there. Once nearness is known, the same
agreement proof gives the two-sided
comparison. Boundary vanishing and
continuity of the pullback are unchanged.

#pagebreak()
= Dependence on the parameters

For the raw case take one component
at a time as on page thirty-two of
the #fp. Every near point for a component
is near for the vector, so (2) through (4)
suffice. Again use (4) at attachments
before deducing nearness. The preceding
argument needs no Taylor deletion here.
The size $T$ need only dominate logarithmic
chart costs and have a polynomial upper
bound. In particular use $b<=C' T$ when
the component has near points, the same
matching exponents as on page thirty-three
there with this $T$, and $V$ sufficiently
large compared with all these powers.
The disk and fiber counts absorb polynomial
factors in $T$. In the raw case there is
no order $k$ or net for scalarizing a
vector in a chart.

In both cases $gamma Lambda$ still
dominates $O(T/b)$ and, for the coarse
case, $b ell^C$ for every fixed $C$. The
errors on pages seven through eighteen
there fit the same tolerances. In particular
the scalar comparison uses a fixed
$epsilon=0.00014$. The bounds (11) and
(12) there still give $log W>=-C_3 X$
at the selected centers, since the
coefficient of the cyclic log and the
permitted loss both scale with $gamma$.
In passing to boundary data the loss
$J e^(-3 kappa b)$ remains $o(gamma)$,
so (21) there still gives boundary mean
at least $gamma$.

Finally on page thirty-one of the #am
the history budget is
$O((1+n ell^2/l)/gamma)$ with
$l=ceil(ell sqrt(n/X))$. Both log costs
are $O(n^(0.975) ell^C)$, including the
factor $1/gamma$. This proves the lemma.

#pagebreak()
= A priority with two inputs

Use one or two closed precision ranges
as on page two, with endpoints between
$n^(0.006)$ and $n^C$. For each range
use its own $P(f)$. The probes and
individual weights within that range
are fixed before the choice of the band
and independent of $H,psi$. Put
$
   Z=max lr((0,max_(f," range")
                    (P(f)+Lambda log(f/b_0)))) ,
$
where $b_0$ is the smallest lower
endpoint. Assume the maximum above zero
is attained and $Z$ continuous, $Z<=C T$.

Let $-1<=h<=0$ be a continuous function
on the actual space. Take fixed $A>0$,
$0<c<1$ and set
$
   phi(h)=A(h+h^2/4), quad
                     Phi=Z+T phi(h) .                       quad (5)
$
Here $h$ can depend on all actual data.
Its use in the lemma requires a model.

In each range make a grid from its
lower endpoint with ratio $exp(gamma/10)$,
through the last term in range. Use a
sublist of these grid points such that
whenever $Phi>=c T$ at least one
maximizer rounds *down* to an included
point $b$ in its own range. Require that
this rounding does not decrease $P$.
Also require for each included point and
every actual point
$
       P(d)+Lambda log(d/b_0)<=Z+o(gamma Lambda)             quad (6)
$
at $d=b,0.99 b,1.01 b$. In this display
allow evaluation just outside the range
with the same probes.

#pagebreak()
= The tangent tests

Take priority bands
$
                p<=Phi<p+gamma Lambda
$
starting at $p=c T$ and continuing by
steps $gamma Lambda$ past the upper bound.
Use a grid of $h_0$ of mesh at most
$ell^(-4)$ on $[-1,0]$, of size $O(ell^4)$.
For each band and pair of indices $b,h_0$
work on the relative open set
$
   Phi<p+1.5 gamma Lambda, quad
                      abs(h-h_0)<ell^(-2) .                 quad (7)
$
Use the following constants and shift,
with the indicated range for $b$.
$
 H=Lambda log(b/b_0)-p+T phi(h_0)+gamma Lambda/5, \
                 psi=T phi'(h_0)(h-h_0).                    quad (8)
$
We have $abs(H)<=C T$ and
$
             abs(psi)<=A T ell^(-2)<=10^(-6) Lambda
$
for sufficiently large $n$. Also
$
 T phi(h)=T phi(h_0)+psi+T A(h-h_0)^2/4 .                   quad (9)
$
Using (6), this gives (1) because
$1.5+1/5<2$.

*Hypotheses on the bands.* For every
such choice on (7) assume the remaining
one-band conditions on pages two through
four, including the guard, clearance and
comparison in the coarse case. In
particular use the retained signs at
the fixed height (8) to model $psi$ by
(2) through (4). The estimates must be
uniform, but models need not agree
between different choices of indices.

#pagebreak()
= A sign test with a varying weight

*Theorem.* With the preceding data and
hypotheses, for each input window there
is a continuous test between zero and
one on the actual space, subharmonic on
all test disks, with
$
 "value" >=exp(-n^(0.981)) quad
         "in the input window at" Phi>=c T , \
 "positive set in at most" exp(n^(0.981))
          " windows and in" Phi>c T/2 .
$
In particular the test vanishes on walls
where $T phi(h)$ is sufficiently negative
compared with the upper bound on $Z$.

Fix one band. At every point in it take
a rounded maximizer and a closest value
$h_0$. Since $Z>0$, by (5), (8), (9) and
the loss of at most $gamma Lambda/10$
in the scale bonus, we have
$
 Q(b)>=Phi-p+gamma Lambda/10-T A ell^(-8)/4 >=0 .
$
Here $T ell^(-8)=o(gamma Lambda)$. Thus
the lower bound in the lemma applies for
some pair at every point of the input
window in the band.

In the other direction, anywhere in (7)
where the corresponding test is positive,
$
 -20gamma Lambda<Q(b)
           <= Phi-p+gamma Lambda/5-T A(h-h_0)^2/4.
$
The bound uses $b$ in range, so there
is no error from (6). Thus
$
      Phi>p-21gamma Lambda, quad
           abs(h-h_0)<=C sqrt(gamma Lambda/T)=O(ell^(-5/2)).
                                                               quad (10)
$

#pagebreak()
= Extension and gluing

Use zero outside the $h$ interval of
(7), still working on the relative open
set $Phi<p+1.5 gamma Lambda$. By (10)
this gives continuous tests, subharmonic
on test disks, with a gap to the ends
of the interval. Take the maximum for
all the pairs in this band. Their number
is polynomial in $ell$. Write $U_p$ for
the resulting test,
$
          lambda=e^(-E), quad L=e^(2E), quad E=n^(0.98).
$
We have the input bound $lambda$ on
the band, output list size at most $L$
and support of positive values above
$p-21 gamma Lambda$.

Use the descending iteration of the #dp.
After $k$ bands, take the maximum $W$
of the previous global tests for the input
and for the output windows of $U_p$,
starting with zero tests. Use
$
 cases(
    max(W,lambda^k U_p) & "if" Phi<p+1.5gamma Lambda,
    W & "otherwise".)
$
On $p+gamma Lambda<=Phi<p+1.5 gamma Lambda$,
the previous tests give $W>=lambda^k$
wherever $U_p>0$, by induction. Thus the
formula pastes and gives lower bound
$lambda^(k+1)$ in the processed bands.
The list size grows by the recurrence
$L_(k+1)<=L+(1+L)L_k$ with $L_0=0$.

There are $O(ell^5)$ bands since
$T/(gamma Lambda)=O(ell^5)$. This gives
the stated costs, and (10) gives the
claimed restriction on the positive set.
The requirement (4) at attachments
is essential to this argument. It lets
the local weight certify which actual
points the test can reach.
