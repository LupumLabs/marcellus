#set document(title: "Transferring sign tests by transverse majorities")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pair = link("maxwell-transverse-pair.typ")[transverse pair]
#let gl = link("maxwell-green-levels.typ")[Green level estimate]
#let jets = link("maxwell-weighted-jets.typ")[weighted jets]
#let prof = link("maxwell-profile.typ")[jet profile]
#let gm = link("maxwell-root-mass.typ")[root mass estimate]

= Transferring sign tests by transverse majorities

Suppose actual solutions in three complex coordinates
$(y_1,y_2,t)$ are very close in each $t$ fiber to a
model with at most $K$ nearby points. The points of
the model are counted with multiplicity. There is
no required gap between them. We want to use a sign
test on a Riemann surface to count the actual solutions.

A nearby model point need not be a holomorphic function
of $t$, even locally. We give a way to form surfaces
on which $t$ is a local coordinate. The cost comes
from $O(1+log K)$ successive comparisons. This matters
in applying the #gl when $K$ itself can be a large
power of the number of charges. In the #prof and
#jets the number of comparisons needed for the
analogous transfer could be polynomial in the
transverse order.

*Principle.* Measure the number of close points by
truncated logarithmic distances at several scales.
Use a single minimum over scales to define priority.
At a minimizing scale a large majority of the
nearby points are much closer still. One can follow
this group through changes in its membership.
A merger that destroys uniqueness is excluded by
an upper bound on the mass. A split that loses
too many points sends actual solutions into a
region already treated at a previous priority.

This is a conditional transfer theorem on paper.
We state explicitly the mass and surface estimates
it requires. We include the construction of the
surfaces, the interfaces and the cost after gluing.

#pagebreak()
= Charts and precision

Use a complex manifold of strong sheets with local
coordinates $Y=(y,t)$, $y=(y_1,y_2)$, given by one
fixed projection. Multiple strong sheets at one
coordinate value are allowed. Distances in the
coordinates use the maximum norm. Every assertion
about nearby points requires continuation on the
same local sheet.

Take
$
 K>=2, quad Q=1+log K, quad U>=1, quad A>=U+K+10 .
$
Use continuous functions $A_0$ with values in a
normed space and $0<=Gamma<=1$ with $log Gamma$
plurisubharmonic. The set
$
       cal(T)={norm(A_0)<=5/2, quad Gamma>=e^(-U/5)}
$
is compact. At its points suppose the coordinates
give sheets on polydisks of radius $e^(-A)$ and
the two functions have Lipschitz constants at most
$e^A$ there. We always take such sheets consistently,
so that chains of nearby points of total displacement
much smaller than the chart radius use the same chart.
This holds, for example, on ordinary graphs of radicals
with uniform local analytic continuations.

Let
$
  c=1.005, quad D=1000 Q, quad
  J=ceil(frac(log(10K),log c)), \
  P>=10^6 K A, quad P_s=1000^s P quad (0<=s<=J).
$
Here $J=O(Q)$ and $P_J<=K^C P$ with an absolute
constant $C$. Increasing $P$ to meet the analytic
inputs below is allowed.

The model is given by two holomorphic equations
on the strong sheets. At each point of $cal(T)$
there are at most $K$ model roots in its $t$ fiber
within distance $e^(-2A)$. Throughout the proof
roots in such a chart are counted with complex
multiplicities in the transverse coordinates.

#pagebreak()
= Local roots and logarithmic mass

Assume these roots are locally part of a finite
family over $t$ with at most $K$ members, containing
all roots close to the given point. More precisely
one can use a fixed transverse rectangle containing
the closed $e^(-2A)$ ball in its interior, within
the sheet, with no roots on the boundary on a
neighborhood in $t$. Its roots vary continuously
as a multiset. For each $s$ require a number
$V_s>=100(A+P_s)$ such that on a $t$ disk of radius
$e^(-V_s)$ the rectangle works and all the roots
can be matched to the central ones within $e^(-30 P_s)$.
We need no continuous labeling.

Such bounds follow from the cylinders of the #pair
after enlarging $A$. Indeed use the characteristic
polynomials of the two coordinates and their Cauchy
bounds. Each coordinate at a displaced point differs
from some central value by at most
$
                   (e^(C K A) abs(Delta t))^(1/K)
$
by evaluating the central polynomial there, on
a sufficiently small disk. Use products of small
disks around these possible coordinate values.
Each connected component has diameter at most
$2K$ times the displayed radius in each coordinate.
On moving from the center with a fixed radius bound
the number of roots in each component stays constant.
This gives the matching, with $V_s$ polynomial
in $K,A,P_s$.

For $Y in cal(T)$ put
$
  m_s (Y)=sum_(Y' " root") min(1,frac(log(1/norm(y-y')),P_s)), quad (1)
$
using roots in the same $t$ fiber at distance
at most $e^(-2A)$. A coincident root contributes one.
For the scalar tests assume continuous real functions
$M_s$ on $cal(T)$ with
$
                        abs(M_s-m_s)<=10^(-5).
$
Use the #gm with accuracy $10^(-6)$ for rectangles
as there, increasing $P$ to $K^C A$ if needed.
Passing to (1) costs at most $2 K A/P_s$ extra.
This choice gives plurisuperharmonicity and variation
at most $e^(-2 P_s)$ at displacements $<=e^(-5 P_s)$
in the same fiber, by (3) there.

#pagebreak()
= Actual solutions and signs

Take a metrizable family of actual solutions with continuous
projection $X=(x,t)$ to the strong sheets. Write
$Gamma(X)$ for the actual cutoff, similarly for
other projected functions. Require $norm(A_0)<=1/100$.
When $X in cal(T)$ require a model root at the same $t$
within
$
                           e^(-40 P_J).                     quad (2)
$
The family need not be a curve. We ask for
subharmonicity along local holomorphic solutions.
Equivalently for this argument one can specify
a class of test disks in the family on which the
projection and the ratios below are holomorphic.

There is a list of continuous tested weak ratios $v_j!=0$ on
the actual family with $v_j^2=G_j (X)$. Use
holomorphic $G_j$ on the strong sheets with
$
       Gamma<=abs(G_j), quad "Lipschitz constant"<=e^A
$
on the indicated charts, requiring the lower
bound on $cal(T)$. One more weak ratio can be
left untested. When summing over weak signs we
stay over the same projected point, with each
choice of signs occurring once, as when flipping
both the ratios and the corresponding strengths
in #jets. A partial sum over sign choices works too.

A sign packet here is a list of unit complex numbers
at the tested labels. To belong to the packet we
require angular distance at most $pi/5$ from these
directions for the ratios. We allow a specified
exceptional set of at most three further labels
on which the packet imposes no condition. These
exceptions can vary between packets. Each packet
therefore allows at most sixteen weak sign choices
at any one projected point.

A start for a given input packet belongs to it
and satisfies
$
                         Gamma>=e^(-U/1000).
$
The signs at real positive starts can in particular
use all directions one with no exceptions.

#pagebreak()
= The transfer theorem

In addition to the chart and mass hypotheses, use
the two analytic inputs on the surfaces constructed
below. In brief these are superharmonic descent of
a mass bound and a sign test with cost $exp(E)$,
for some $E>=log(J+1)$. The precise inputs are on pages
eleven and twelve.

*Conclusion.* For each input packet there is a
continuous nonnegative weight on actual solutions,
subharmonic along the test disks, at least one
at all its starts. Its sum over weak signs and
the number of output packets covering its positive
set are both at most
$
                            exp(C E Q) .                     quad (3)
$
The constant is absolute. On the support we have
$Gamma>=e^(-U/10)$, with support relative to
the actual family. In this theorem the two analytic
inputs are needed for one fixed model, independent
of the actual solutions in the family.

For example one can take $K$ polynomial in the
number $n$ of charges, $E=O(n^(5/6) log^C n)$.
Then (3) is subexponential. This allows polynomial
losses in the *precision* $P_J$ separate from the
exponential cost (3). We return to the intended
weight on strong signs at the end.

== The priority

Use the functions
$
 S_s=log(c^s M_s)-frac(D,U) log Gamma, quad
                     S=min_(0<=s<=J) S_s .                  quad (4)
$
We use $S_s$ only where $M_s>0$. At actual points
of $cal(T)$ every mass is between $1-10^(-5)$
and $K+10^(-5)$ by (2). Thus $S>=-0.001$ there.
At starts, using $s=0$ gives
$
                         S<=log(K+10^(-5))+Q<2 Q .
$
Give actual points outside $cal(T)$ priority value
$+infinity$. At its threshold $Gamma=e^(-U/5)$
the finite $S$ exceeds $100Q$, so all comparisons
in a bounded interval about $[0,2Q]$ are continuous
after truncating at $10 Q$.

#pagebreak()
= A near majority at a launch

Take successive bands
$
       b<=S<b+0.01, quad b in 0.01 ZZ,
                    quad -0.01<=b<=2Q .
$
Call any actual point in this band a launch,
even if it is not an original start. Choose a minimizing
$s$ in (4). Necessarily $s<J$ since
$c^J M_J>M_0$. In what follows fix this band and
scale. For any point where the formulas apply put
$
  d(Y)=e^b c^(-s) Gamma(Y)^(D/U), quad P'=P_s .
$
Thus $S_s-b=log(M_s/d)$. At the launch
$
               d<=M_s<=1.011 d, quad M_(s+1)>=d/c .
$
The second inequality uses $S_(s+1)>=b$. We will
use the same reasoning with more slack at an overlap.

At any actual point with $S>=b-0.04$ in $cal(T)$
and $M_s<=1.41 d$ we have
$
            M_(s+1)>=frac(e^(-0.04),c)d>=0.95 d .
$
In (1) the contribution of a point farther than
$e^(-20 P')$ to $m_(s+1)$ is at most $0.02$ times
its contribution to $m_s$. Consequently there are
at least
$
       m_(s+1)-0.02 m_s >= 0.92 d                            quad (5)
$
roots at distance at most $e^(-20 P')$. The errors
in the masses are allowed here since $d>=0.70$
by (2) and $M_s<=1.41 d$.

At a launch we also have
$Gamma>=e^(-U/20)$ by the bound on $S$ and the
lower bound on $M_s$. In fact throughout the proof
$S_s<=b+0.3$, $M_s>=0.99$ imply this estimate,
by $b<=2Q$ and $D=1000Q$.

#pagebreak()
= A Riemann surface of groups of roots

In the strong manifold define an open set of
*witnesses* $Y$ for this band and scale by
$
  norm(A_0)<2, quad Gamma>e^(-U/10), quad
                         S_s<b+0.30, \
  sharp {Y' " root" : norm(y'-y)<e^(-8 P')}
                                         >0.75 d(Y).        quad (6)
$
Here and below use the same $t$, continuing the
same local strong sheet. The last condition gives
at least one root, so $M_s>=0.99$ and the third
test makes sense. Openness follows from continuity
including local continuity of the finite root list.

In this set call two witnesses equivalent when
they have the same $t$ and distance at most
$e^(-2 P')$, with the usual sheet convention.
In fact even a distance at most $5 e^(-2 P')$
implies distance below $2 e^(-8 P')$. To see
this, their values of $d$ differ by a factor
between $0.999$ and $1.001$ by the Lipschitz
and lower bounds for $Gamma$, since $P'>=10^6 K A$.
If the two lists in (6) had no root in common,
their union would contribute at least $1.49d$
to $m_s$ at the first point, since each root is
within $e^(-P')$. But
$
             m_s<=e^(0.30)d+10^(-5)<1.36d
$
there, using $d>=0.70$ as on page six. Thus the
two lists intersect and the distance bound follows.
It implies transitivity.

Use the quotient $cal(W)$ by this equivalence,
with projection $t$ as chart coordinate. Write
$W_q$ for the set of witnesses $Y=(y,t)$ of
$q in cal(W)$, and $W_q^0$ for those satisfying
the additional conditions (7) below. It is
important that (6) uses the *existence* of a group
of sufficiently many roots. No member of the group
is marked or required to move continuously along
the surface.

#pagebreak()
= The quotient topology

The map to $cal(W)$ is open. Indeed a witness
can be moved slightly by varying $t$ at fixed $y$.
Any equivalent witness stays in the same class
after this common small change, by the strict
distance bound on page seven. This gives openness
of saturations of open sets. On a sufficiently
small open polydisk in (6) equivalence is exactly
equality of $t$, so the projected set gives a
coordinate disk.

The quotient is Hausdorff. Distinct classes over
one $t$ have disjoint sufficiently small projected
neighborhoods. Otherwise take representatives
arbitrarily close to two fixed witnesses in the
respective classes with the new representatives
equivalent. Their distances are below $2 e^(-8 P')$.
The limit would be on the same local sheet with
distance below $e^(-2 P')$, a contradiction.
Different $t$ values already separate classes.
The open quotient map also gives second countability.
Thus we have an unramified Riemann domain over the
$t$ plane. A witness identifies a point of this
surface, even at branch values of the model.

Use the compact parts $K_0,K_1$ given by the images
of witnesses meeting the following stronger tests.
For $K_0$ require
$
     norm(A_0)<=1.5, quad Gamma>=e^(-U/15),
                     quad S_s<=b+0.25, \
  sharp {Y' " root" : norm(y'-y)<=e^(-10 P')}
                                         >=0.80 d(Y).        quad (7)
$
For $K_1$ require
$
     norm(A_0)<=1, quad Gamma>=e^(-U/20),
                     quad S_s<=b+0.20, \
  sharp {Y' " root" : norm(y'-y)<=e^(-12 P')}
                                         >=0.85 d(Y).        quad (8)
$
Both witness sets are closed in $cal(T)$, using
the local finite families with multiplicities.
Obviously $K_1 subset op("int") K_0$ by the strict
slack. By (5) every launch represents a point
of $K_1$.

#pagebreak()
= A uniform buffer in the parameter

Every point of $K_0$ has a coordinate disk in
$cal(W)$ of radius $e^(-V_s)$ with a witness given
by keeping $y$ fixed in (7) and moving $t$. Here
we may increase $V_s$ by an absolute factor.
In fact the spatial bound and lower bound on
$Gamma$ in (6) persist with slack. The relative
change in $d$ is less than $0.001$ by the Lipschitz
bounds. The matching on page three preserves
the root count with the new distance in (6).

For the mass comparison use all roots in the
same rectangle with the matching. The truncated
logarithm in (1) is Lipschitz with constant at most
$e^(P')$. The change in the full sum is at most
$K e^(-29 P')$. On each end the cost of the roots
beyond the cutoff is at most $2 K A/P'$. Thus
$M_s$ changes by less than $0.001$, including the
errors in the assumed proxy for (1). This proves
the required comparison for $S_s$ as well.

The disk gives a section of the coordinate
projection through the point by page eight. It
is unique on this disk, since equality of two
sections is open and closed. In particular every
point of $K_0$ has this amount of room before
leaving the surface, even if the active roots in
the majority exchange roles. No bound on their
closest pair distance was used.

We will take a relatively compact smooth open
domain $Omega$ with
$
            K_1 subset Omega, quad
          overline(Omega) subset op("int") K_0 .               quad (9)
$
This can be a finite union of bordered domains.
For instance use a smooth cutoff between the two
compact parts and a regular value in the interior
of its range. We can take analytic boundary.
Approximate each smooth boundary loop in $t$
in $C^1$ by a trigonometric polynomial and lift
along the original loop by compactness and the
coordinate disks. A sufficiently close approximation
still gives disjoint embedded loops in the required
collars. When $K_1$ is empty no test is needed.

#pagebreak()
= Nearby actual points

An actual point $X=(x,t)$ is attached to
$q in overline(Omega)$ over the same $t$ when
$norm(x-y)<=e^(-3 P')$ for some $Y in W_q$.
Use the local strong sheet as before. For the
next estimate allow twice this distance. The
bound $norm(A_0)<=1/100$ at actual points and
the lower bound on $Gamma$ at witnesses give
$X in cal(T)$, with $Gamma(X)>e^(-U/10)$ by
page six and the chart estimates.

Suppose $S(X)>=b-0.04$. Compare $m_s$ at the
two points using one root rectangle. As on page
nine we have changes below $0.001$ in $M_s$
and a relative change below $0.001$ in $d$.
Thus $M_s (X)<=1.41d(X)$, and (5) applies.
The roots there and those in (6) all contribute
one each to $m_s (X)$, if counted once per
root with multiplicity. The two lists therefore
intersect. In particular $X$ is within
$2 e^(-8 P')$ of the witness. For each $Y in W_q^0$
the bound improves to
$2 e^(-10 P')$ by the same calculation, since
every other witness was already within $2 e^(-8 P')$
of the first.

Thus there is at most one attached point of the
closed domain. It varies holomorphically with $t$
whenever in the interior and attached, locally
on the actual family. Indeed the witness continues
locally by the coordinate disk construction, and
the displacement has a strict margin. The closed
attachment relation over $S>=b-0.04$ also persists
under limits. Choose witnesses in (7), take a
convergent subsequence there, and use the strict
distance bound. In particular an actual point
cannot lose its attached point in the interior by
a change of the root lists.

These facts identify precisely where a sign test
may have to be extended by zero.

#pagebreak()
= First analytic input and escape

On the domain (9) assume a continuous superharmonic
function $hat(S)$, continuous up to the boundary,
satisfying
$
           abs(hat(S)(q)-S_s (Y))<=0.005                 quad (10)
$
for $q in overline(Omega)$ and every $Y in W_q^0$. One can require (9) and (10) together,
choosing the domain after constructing a function
near $K_0$. The comparison needs to be for the
*one* fixed scale $s$, without a minimum over scales
in (10). It includes the term containing $Gamma$.

Use continuous boundary values $0<=f<=1$ equal
to one for $hat(S)<=b+0.15$ and zero for
$hat(S)>=b+0.18$. At a launch $X$ representing
$q$, we have
$
     hat(S)(q)<=b+0.02, quad
       hat(S)>=-0.01 quad "on" overline(Omega) .
$
The second bound follows from (7) since one root
contributes one to $m_s$. The first uses (8) at
the launch itself. Thus for harmonic measure
$omega_q$ at the launch
$
                integral f dif omega_q>=p, quad
                         p=frac(1,100 Q).                    quad (11)
$
Indeed if the portion with height at most $b+0.15$
has measure $a$, the boundary average of $hat(S)$
is at least $b+0.15-(b+0.16)a$. Superharmonicity
bounds this average by $b+0.02$. Since $b<=2Q$
we have $a>=p$.

This estimate is why the mass on a moving group
has to be controlled in the superharmonic direction.
No harmonic measure estimate for meeting an individual
root collision is needed.

#pagebreak()
= Second analytic input

Suppose over the same closed domain we have a
cover of signs given by square roots of continuous
nonzero functions $hat(G)_j$ for the tested
labels. For $q in overline(Omega)$ and $Y in W_q^0$ require
$
          abs(frac(hat(G)_j (q), G_j (Y))-1)<=1/1000.            quad (12)
$
Continuity suffices for this unramified cover to
have holomorphic charts from the base. At each
attached point with $S>=b-0.04$, identify signs
with actual signs by using the square root near
one of the ratio of squared values. This is
continuous on its domain. The relative error for
the squares is at most $1/100$ by page ten, (12),
the lower bound $abs(G_j)>=Gamma$ and the chart
estimates. Thus the transported directions change
by less than $0.02$ radians.

For any one input packet assume a continuous
nonnegative function $h<=1$ on this closed
cover, subharmonic in the interior, bounded on
the boundary by $f$ pulled back from the base.
Require
$
                           h>=e^(-E)                         quad (13)
$
at all interior points satisfying (11) with directions
within $pi/4$ of the packet, allowing its exceptional
labels. The positive set must lie in at most
$exp(E)$ output packets at tolerance $pi/8$, again
allowing up to three exceptions per packet.

To obtain this input from a variant of the #gl,
specify the at most three output labels below its
modulus threshold at polynomial cost in the list
size, included in $exp(E)$. For input exceptions
take a maximum over eight equally spaced directions
at each of them. Apply the estimate separately on
different components with a common output list.
The input is needed on this quotient surface.
Tests on individual model sheets would not give
(13) on the quotient.

#pagebreak()
= Pullback to the actual solutions

Work on the open set $S>b-0.04$. If the actual
point has an attachment in $Omega$, use
$
                  e^E h
$
at that attachment with the transported signs.
Use zero elsewhere. This is locally continuous
and subharmonic along the test disks on the part
with an interior attachment. The projection to
the attachment is holomorphic there on each disk
since $t$ gives the coordinate, and the transported
signs specify a continuous lift to its unramified
cover.

At an attached point of $partial Omega$, take a
witness in (7). If $f>0$ there, (10) shows that
the witness has $S_s<b+0.185$. At the actual point
we would thus have
$
             S_s<b+0.20
$
by the comparisons on page ten, with
$Gamma>=e^(-U/20)$ by page six. Also (5) holds
there. Consequently this actual point *itself*
meets (8) and is a witness of the same class.
It would give a point of $K_1 subset Omega$, a
contradiction. Therefore $f=0$ at such a boundary
attachment.

This proves continuity of the pullback extended by
zero. Indeed take limits of contributing points,
using compactness and the attachment relation on
page ten, and then the boundary condition. The
extension is subharmonic on each test disk. At
points of value zero the required local submean
inequality follows just from nonnegativity.

The function is at least one at every launch of
our scale in the input packet. Use (11) and the
angular slack from $pi/5$ to $pi/4$ in (13).
Its positive set is covered by the output packets
of page twelve with tolerance now $pi/5$ on actual
ratios. The extra untested ratio is harmless as
on page four.

#pagebreak()
= From a band to a global weight

For one band and one input packet, sum the last
functions over $0<=s<J$. This produces a weight
$U_b$ on $S>b-0.04$, at least one on the
launches in this band matching the packet. Its
pointwise upper bound, sum over weak signs and
number of covering packets are all at most
$
                         M=16J e^(2E)
$
by pages four and twelve. On the support, also
at limits within this open set, $Gamma>=e^(-U/10)$
by page ten.

Work in increasing order of $b$, for arbitrary
input packets. Suppose for every packet there is
a *global* weight with lower bound one on points
in it of priority $S<b$. Suppose the costs of
these weights in sign sum and number of covering
packets are at most $M'$, with the same support
condition. Start with zero weights since no value
of $S$ is below $-0.01$.

For the chosen packet take as background $V$ the
sum of its preceding global weight and $M$ times
the sum of the preceding global weights for the
output packets of $U_b$. Use
$
    max(V,U_b) quad "for" S>b-0.04, \
              V quad "elsewhere" .
$
On $b-0.04<S<b$, whenever $U_b>0$ the background
is at least $M$. Thus the two prescriptions agree
in the needed overlap. Priority varies continuously
there by page five. This gives a continuous global
weight subharmonic along the disks, with the same
support condition and the new lower bound through
the band. Either cost is at most
$
                          M+(1+M^2) M'.
$
There are $O(Q)$ bands, so iteration gives a bound
$exp(C Q(E+log(J+1)))$. Only a finite
tree of packet choices is used for any final input.

#pagebreak()
= Cost and strong signs

For the bound in (3) use $E>=log(J+1)$, a choice
we include in the analytic cost. Equivalently if
a smaller value is available replace $E$ in (3)
by $E+log(J+1)$. This convention is immaterial
for the #gl with $K$ polynomial in $n$. All starts
are covered by page five, proving the transfer
theorem.

Here is the connection with averaging on the
strong signs. Suppose $W$ is a nonnegative weight
with
$
        Gamma<=(W e^(-C_0 B))^(U/(R B))
$
on the trusted part, for fixed $C_0,R>0$ and
$B>=1$. Then $W>=exp(-R B/10)$ wherever our
weight has positive value. In particular the
weak sign sum for the global weight is bounded by
$
                 exp(C E Q+R B/5) W^2 .                     quad (14)
$
This is the form (8) of #jets. Using its trace
estimate (7) and removing the weak sign averages
by its annulus argument costs only $exp(C B)$
more. Those steps use the indicated whole actual
family and generic strength hypotheses there.
No averaging on signs is needed on the model
root groups themselves.

The coefficient of $-log Gamma$ in (4) depends
on $Q$ but no polynomial power of $K$. This
ensures that the escape threshold (11) still
allows the cost of (3). For $K<=n^C$ and the
area and sign estimates with $B=O(n^(2/3) log n)$
and $L=O(log n)$ in the #gl, the reciprocal $1/p$
adds only an $O(log n)$ factor to its bound,
taking $b$ there of order $L sqrt(n/B)$ when this
is large. Thus the cost in (14) remains
$exp(O(n^(5/6) log^C n))$.

#pagebreak()
= Precision and scope

The construction only uses roots in cylinders
around points passing the transverse test. A high
degree or even failure of finiteness in other
parts of the model does not affect the majority
rule. For (2) the inverse estimate of the #pair
suffices when the two equations on the actual
solution have modulus at most
$
                       exp(-C K P_J)
$
provided the inverse estimate has exponent at
most $K$, with logarithmic prefactor at most $P_J$.
One can enlarge $K$ to include both the valence
and this exponent before making the scale choices.
For example with lower bound $e^(-P_J) d^K$ in
terms of capped distance $d$ to the fiber, the
displayed smallness gives $d<=e^(-40 P_J)$ for
$C>=42$.

The same argument allows any extra tests built
into $Gamma$ obeying the bounds in the charts.
In the strong chart of #jets, examples are a
normalized transverse minor and the product of
suitably normalized tested weak squares, with the
strong weight inserted as in (13) there.
The verified lower bound on $Gamma$ at a physical
start is needed only for its chosen chart and
packet.

The cost for different frames or pairs of equations
used at different starts is separate. Their global
weights can be added, or one can take their maximum
for a finite family. Their number would enter as
an additional factor in the trace bound unless one
also controls their common output packets.

The conditional theorem does not construct the
global mass estimates, the descent in (10), or
the analytic sign tests on the new surfaces.
It isolates the transfer across singular clusters
once these inputs are available.
