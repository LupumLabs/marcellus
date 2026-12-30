#set document(title: "Omitting both Coulomb contacts at arbitrary strength depths")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pw = link("maxwell-polynomial-window.typ")[polynomial windows]
#let as2 = link("maxwell-pair-ascent.typ")[two-contact ascent]
#let td = link("maxwell-transfer-depth.typ")[depth comparison]
#let po = link("maxwell-pair-omission.typ")[pair omission theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let aw = link("maxwell-active-witnesses.typ")[active contact theorem]
#let cj = link("maxwell-contact-jets.typ")[contact jet theorem]
#let card = math.op("card")
#let diam = math.op("diam")
#let ii = math.upright("i")

= Two omissions at arbitrary depths

With inverse polynomial site margins we
remove the strength restriction in the
mechanism of the #po. At a cost of powers
of a logarithm in the required graph size
we also keep a fixed polynomial cutoff
on the logarithmic depths of both endpoints.

In particular an exponential count requires
nearly quadratically many pairs at one
potential for which *neither* charge is
needed in an approximate fit of the field.
There is a simultaneous high order obstruction
at nearly quadratically many separated
complex points. We include a version using
paths from the very same real equilibrium.

The #pw give us one deep contact and an
incoming one. If the first is still active,
we use #as2 to make the incoming one much
deeper. At each change we can afford a
larger power for the cutoff. The number
of changes is bounded independently of
these powers by the #aw.

This gives a conditional count on paper.
We do not establish sparsity of the graph.

#pagebreak()
= Data and marks

Take $n$ real sites $p_l$ in the unit ball
in three dimensions. Put $ell=log(n+2)$,
$L=A ell$ for fixed $A>=1$. Require least
singular value at least $e^(-L)$ for each
four distinct columns among
$
            (1,p_l,norm(p_l)^2), quad (0,0,1)
$
where the middle block of the last column
is zero. Take complex charges with
$
     0<abs(q_l)<=abs(q_1)=1, quad D_l=-log abs(q_l).
$
At each distinct real solution off the sites
of the first equation assign the second value,
$
  sum_l q_l frac(x-p_l,norm(x-p_l)^3)=0, quad
          w(x)=lr((sum_l frac(q_l,norm(x-p_l))))^2.
$
Use the full complex graph with bilinear
products and Hermitian norms
$
 z in CC^3, quad b_l=p_l-p_1, quad u=z dot z, \
   G_l=1-2b_l dot z+norm(b_l)^2 u=v_l^2!=0, quad v_1=1, \
   C_l=(z-u b_l,z times b_l), quad s_l=-log abs(G_l), \
   W_l=q_l C_l/v_l^3, quad H=sum_l W_l, quad
           cal(B)=u lr((sum_l q_l/v_l))^2 .
$
The mark has $z=(x-p_1)/norm(x-p_1)^2$
and all roots positive. At it $H=0$ and
$cal(B)=w(x)$. Use the cyclic order of
page nine of the #po, restricted to
sublists. Count switches of
$
   frac(v_l,sqrt(abs(G_l))) exp(-ii arg(G_l)/2),
                       quad 0<=arg(G_l)<2pi .
$

#pagebreak()
= The graph of paths

Fix $epsilon>0$, $2/3<beta<1$, $0<rho<beta$.
Write
$
 kappa=epsilon/100, quad T=n^beta, quad R=n^rho, \
 S={l:D_l<10T}, quad W={l:D_l>=10T}.
$
Use an undirected graph at each solution
$x$, with vertices $W$. Join distinct $i,j$
of depths at most $n^B$ if a continuous
path on the full graph from the mark has
$
  norm(H)+abs(cal(B)-w(x))<=exp(-exp(kappa n))              quad (1)
$
all along it, and at its endpoint
$
          s_l>=T, quad D_l-3s_l/2>=R quad(l=i,j),            quad (2)
$
with at most $C_1 T$ switches on $S$ there.
The paths can differ between edges.

*Theorem.* There are fixed $B,C_1,delta>0$
such that for all sufficiently large $n$,
putting $r=floor(delta n/ell^9)$, at all but
$exp(epsilon n/2)$ solutions every deletion
of at most $r$ vertices leaves maximum
degree greater than $r$.

Thus each such solution has more than
$delta^2 n^2/(2ell^18)$ edges. Indeed at
least $r+1$ vertices have degree at least
$r+1$ before deletion. Constants in the
proof can depend on $A,epsilon,beta,rho$
and may increase. The theorem includes
singular zeros.

#pagebreak()
= What has to vanish

In the graph on page three of the #po
restrict the endpoints to $D_i,D_j<=n^B$.
Keep the order, strength partition and tests
(2), (3) there, enlarging its constant as
needed. No bound on the other depths is
needed. The conclusion of our theorem holds
also with this graph at $w(x)$.

Indeed use the endpoint of the path.
By the geometry on page two of the #aw
we have polynomial bounds on $z,W_l$ and
$C_l$. Each of $W_i,W_j$ has norm at most
$n^C e^(-R)$. The proof on pages eight
and nine of the #po now applies. It only
needs upper bounds on $abs(G_i),abs(G_j)$
and the contributions of the two labels.
The potential is controlled by (1) and
the changes on moving to exact contacts
are the same. Only a possible third small
label gives a free column in the field fit.

Consequently the distinct real count is
$exp(o(n))$ or smaller along any sequence
for which this static graph, at each
physical value, uniformly has
$o(n^2/ell^18)$ edges for every fixed
cutoff power and test constant. It suffices
to test just one fixed $beta,rho$. For
each $epsilon$ apply the theorem with its
constants to get the count bound. We give
stronger static tests at the end.

#pagebreak()
= A high level

Use the curve, marks and Green sum $g$
on page two of the #aw. Choose regular
levels
$
 e^(kappa n)<F<2e^(kappa n), quad
 e^(4kappa n)<F'<2e^(4kappa n).
$
Work on each component $U$ of ${g>F'}$.
Its closure is compact with smooth boundary.
The #gc on pages three to five gives
throughout this closure
$
 norm(H)<=2 e^(-F'), quad
       sum_P omega_P (Pi)<=n^C (1+F')                          quad (3)
$
where the sum in the second assertion is
over *all* marks, with harmonic measure at
exit from their respective components.
Here $Pi$ prescribes an open half-plane
through zero for each root. We also have
$
 norm(z)+max_l (norm(W_l)+abs(G_l))<=n^C, \
             -C ell<=s_l<=D_l+C ell .                        quad (4)
$
At most three $s_l$ exceed $C_0 ell$ with
fixed $C_0$ large, and at a mark at most
one does, as on page five of the #td.

If $diam z(U)<e^(-n)$ and there is a mark
in $U$, all but at most one of the roots
stay within angle $1/10$ of the positive
ray by continuity and the polynomial lower
bounds at that mark. Thus $O(n)$ common
packets cover all exits of such components,
and (3) counts their marks.

#pagebreak()
= The depth of an active marker

On the remaining components the #aw
with $a=2,m=1,c=kappa/2$ gives a fixed
integer $K>=4$ with
$
        D_l>=n^K quad ==> quad norm(W_l)<e^(-n^2)            quad (5)
$
through the entire closure. Whenever two
distinct labels $i,j$ have $s_i>=T/3,s_j>=T$,
their columns have least singular value at
least $n^(-C)$ by the geometry there. Hence
$
    s_j<=X_j=2D_j/3+C_0' ell                                  quad (6)
$
by (4), for a sufficiently large fixed
$C_0'$. In particular if $j in W$ and
$
                          D_j-3s_j/2<R,                        quad (7)
$
then
$
      D_j<n^K, quad s_j>=6T, quad 0<=X_j-s_j<=C R .
$
Indeed $norm(W_j)>=n^(-C)e^(-R)$ in (7),
contradicting (5) if the depth is too large.

Condition (7) will be the only reason to
change the marker when we encounter a new
contact. Put
$
  sigma=(beta-rho)/4, quad alpha=floor(n^(2sigma)).
$
At each change we will multiply the launch
depth $s_j$ by at least $n^sigma$. Therefore
at most $2+ceil((K+1)/sigma)$ stages will
suffice. This bound uses neither the final
polynomial cutoff nor the degree allowance.

#pagebreak()
= Preserving access by a path

Each local comparison starts at $Q in U$
on the closure of a component in $U$
cut out by strict inequalities, with $Q$
in its interior. Given a continuous test
$0<=w_0<=1$, subharmonic in the interior,
with $w_0 (Q)>=e^(-n^3)$, pass to
$
 w_1=lr((w_0+e^(-P/2)(norm(z)^2-n^(C_3))
          -e^P abs(cal(B)-cal(B)(Q))^2))_+, quad P=F'/2.
$
Use $C_3$ large so $w_1<=w_0$. The test
remains subharmonic by page six of the
#pw and (3), (4). At launch it retains at
least half of $w_0 (Q)$.

Compare only on the open component of
${w_1>0}$ containing $Q$ inside the step.
Each boundary point where $w_1>0$ is on
the step boundary. It can be joined to $Q$
in $overline(U)$ with change of $cal(B)$
from launch bounded by $2e^(-P/2)$ along
the path. Indeed use a path in this open
component to a sufficiently close point,
then a chart at the boundary point, using
a half disk at exit from $U$. Positivity
controls the change up to the chart and
continuity suffices there.

We always stop at exit from $U$, including
in ties. We use at most $C ell$ steps on
each history, so concatenation gives (1)
at every positive boundary point used.

#pagebreak()
= The first marker

Count marks admitting deletion of a set
$Delta subset.eq W$, $card Delta<=r$, leaving
maximum degree at most $r$. Fix one such
set at each counted mark. We set the power
$B$ large enough for all the following
stages, and $C_1$ large enough for all
switch counts. Write
$
 h=max(L,max_(i in S) D_i), quad K_*=n^(2/3)L, \
 B_* (t)=frac(K_*+t,1+log(1+t/K_*)), \
 d=1+2r, quad B_1=K_*+T+d, \
             E_1=(B_1+L sqrt(n ell B_1))ell^2 .
$
Let $p$ be the weak label, if any, with
$s_p>C_0 ell$ at the mark. Keep it fixed.

Use the preliminary comparison on pages
eight to twelve of the #pw with $f=r$.
Use $U$ for its field domain, with field
bound $e^(-P)$, and page seven here. The
local proof uses only compactness, that
bound and (4). Use the first scale and
exponent $a_0=4+2c$ there. Unless we exit
we reach, possibly at the mark itself, a
stage launch with
$
  j in W without Delta, quad D_j<=n^(a_0), quad s_j>=2T, \
                  s_l<=n^(a_0) quad (l!=j,p).                quad (8)
$
Indeed the sum there over $W without {p}$
is at most $n^3/10$ and (4) suffices on
$S$. We allow $j=p$. All exclusions of
$p$ are ignored if it is absent.

#pagebreak()
= A stage with marker $j$

Start with (8) using $a>=a_0$ instead of
$a_0$. Take
$
 M_0=n^(a+5), quad b=3a+12, quad
        R_0 in {n^b,n^(b+c)}, quad
                  P_0={l:D_l<n^c R_0}.
$
Choose $c$ sufficiently large in terms
of $a$, then the scale so $p$ is outside
$P_0$ or has $D_p<=R_0$. The two possible
open gaps are disjoint. Write
$
 Z=W without {j,p}, quad
 lambda=sum_(l in Z)(s_l+C_5 L), quad y=s_j-lambda/M_0 ,
$
using $C_5$ of the #td. At launch $y>=1.8T$
by (8). In $P_0 inter W$ include in $J$

+ $j$, the retained $p$ if present and
  all deleted labels there,
+ the remaining neighbors of $j$ there
  in the graph of paths after deletion,
+ all labels there with $s_l>=T$ at launch.

This gives $card J<=4d$. Take
$I=P_0 without (S union J)$. At launch
$s_l<T$ on $I$, $s_l<2R_0$ on $J$.

Use the later comparison of pages eight
to eleven of the #pw with $M_0$ in place
of $n^5$, $R_0$ for its scale and the same
$Z$ at each step of this stage. This uses
no bound on the depths of neighbors
outside $P_0$.

#pagebreak()
= Changing the power

To check this application, the #td on
pages seven to nine allows a fixed polynomial
power for $M_0$. The costs written $n^C R_0$
there can have powers depending on $a$.
On page ten of the #pw clearing the new
block has degree at most $2(M_0+n)$.
Its derivatives on the retained charts
still cost $exp(n^C R_0)$ by the product
rule. On page eleven there choose the
cutoff parameter at least $10^6 M_0 R_0$
as well as meeting the earlier requirements.
This only increases a fixed power.

In particular $c$ can be chosen after
$a$, before using $log R_0=O(ell)$. Since
$P=F'/2$ exceeds all fixed powers, the
required field precision is available.
With $y_0>=1.8T$ the launch value of $y$
for a step, the step is cut out by
$
 s_l<T " on " I, quad s_l<2R_0 " on " J, \
                    y<(1+10^(-6))y_0 .
$
Use page seven here on its test. At a
positive boundary point $y>T$, hence
$
 lambda<=M_0 s_j<=M_0 (n^a+C ell)<R_0 .
$
Thus no $2R_0$ wall is possible. For $j$
use (4) and for a retained $p$ use the
scale choice. All other weak labels are
included in the sum. This controls even
the distances to the deleted labels.

#pagebreak()
= The incoming contact

Unless we exit $U$ or some $i in I$ has
$s_i=T$, we can launch again on the
increased $y$ wall. There are at most
$C ell$ steps since $y<=n^a+C ell$.
At the first incoming contact we have
$
  s_i=T, quad s_j>T, quad D_i<n^(b+2c), \
  s_l<=n^(b+2c) quad(l!=p), quad
                      D_i-3s_i/2>=8T .                       quad (9)
$
Use $lambda<R_0$ and (4). Here $i!=p,j$.
By construction $i$ is neither deleted
nor a neighbor of $j$. The path up to this
point satisfies (1) and the switch count
verified below. Hence (7) must hold for
$j$, or (2) would give an edge.

Put $X=X_j$ and consider the harmonic
function
$
                         Y=s_i+alpha(s_j-X) .
$
By (6), (7), (9), at this point
$
  Y>=T-C alpha R>=0.99T, quad X>=6T .
$
Our aim is to reach
$
                         s_i>=alpha X/2 .                   quad (10)
$
At the original launch of this stage
$s_j<=D_j+C ell<=2X$ by (4). Therefore
(10) suffices for a gain by $n^sigma$ for
large $n$, as well as $s_i>=2T$. Before
using the #as2 we first dispose of the
possible very small distance to $p$.

#pagebreak()
= Three small distances

Set $b'=b+2c+5$. If $p$ is distinct from
$j$ and present with $s_p>n^(b')$, take
a step through the incoming point in
$
   s_p>n^(b'), quad s_j>X/2, quad s_i>T/3, \
                  0.9T<Y<alpha X .
$
All inequalities hold strictly there by
(6), (7), (9) and $R=o(T)$. Use
$
                     w_0=frac(Y-0.9T,alpha X)
$
on the closure of the component and apply
page seven. The launch cost is polynomial
since $X$ has a polynomial bound. On this
closure $s_i>=Y>=0.9T$ by (6). At any
positive boundary point, either we exit
$U$, reach (10) by $s_j=X/2$ or $Y=alpha X$,
or have $s_p=n^(b')$ with $Y>=0.9T$.

Throughout the closure all $z$ stay within
$n^C e^(-T/3)$ of the incoming position.
Indeed the three differentials of
$G_p,G_j,G_i$ have a polynomial inverse
bound there by page ten of the #cj.
At the starting point Taylor expansion
then gives an inverse polynomial lower
bound on the changes in the triple on a
sufficiently small inverse polynomial
sphere. Connectedness prevents escape,
and the same linear lower bound inside
gives the stated estimate. Every exterior
square has an inverse polynomial lower
bound by the four-column margin.

#pagebreak()
= Starting the pair step

Thus in the three-distance step all roots
except the three change in angle by less
than $1/100$, since their squares stay
in small disks avoiding zero. This costs
at most $C n^(2/3)$ relative switches on
$S$ by page nine of the #po. The three
exceptional angles need only a fixed list
of windows, and all other angles can be
recorded by sectors as explained below.

If (10) has not been obtained and there
was no exit, we now have
$
  s_i>=0.9T, quad s_j>T, quad Y>=0.9T, \
                 s_l<=n^(b') quad(l!=i,j).
$
Indeed if there was no three-distance step,
use (9), and otherwise use the last wall
on page twelve and the exterior bounds.
Take
$
 B_0=b'+6, quad M=n^(b'+4), \
 Lambda=sum_(l!=i,j)(s_l+C_5 L), quad y'=Y-Lambda/M .
$
Then $y'>=0.8T$ and $D_i,D_j,X,alpha,M$
are bounded by $n^(B_0)$. Also all $s_l$
are strictly below $n^(5B_0)$ by (4) and
the last display. We may take the #as2
with its fixed integer $B_0$, field
parameter $P$ and domain $U$.

#pagebreak()
= Promoting the incoming label

At each launch with $y'=y_0'>=0.8T$
use the strict walls of the #as2,
$
 s_i>T/3, quad s_j>T, quad max_l s_l<n^(5B_0), \
                  y'<(1+10^(-6))y_0' .
$
Use page seven on the test given there.
At positive boundary points
$
 s_i>=Y>=y'>=0.8 y_0'>T/3, quad
           Lambda<=M s_i<=M(n^(B_0)+C ell)
$
by (4), (6). No upper distance wall can
occur, using (4) also for $j$. If $s_j=T$,
then $s_i>=alpha(X-T)$ gives (10).
Otherwise, unless we exit, we increase
$y'$ by the prescribed factor and can
launch again. Stop whenever (10) holds.
There are at most $C ell$ steps since
$y'<=s_i<=n^(B_0)+C ell$.

On reaching (10) start a new stage with
$i$ as marker and
$
                         a_"next"=5B_0+1 .
$
This satisfies (8) by the step bounds,
including when (10) was reached on page
twelve with $s_p$ still very large. In
that case use (4) for $i,j$ and the
exterior clearance for all labels other
than $i,j,p$. The label $i$ was in $I$,
so it is outside $Delta$.

#pagebreak()
= Uniform choices

Each change multiplies the launch depth of
the marker by at least $n^sigma$. Each
stage making a change has launch depth
at most $n^K+C ell$, by (7), (5) at the
incoming contact and (4) at launch for
that same label. This proves the stage
bound on page six. Construct the finite
sequence of powers in advance and take
$B$ larger than every power used for
a strength cutoff. The steps end in exit
from $U$ on every positive history.

The switch cost on $S$ is at most
$C B_* (h)$ per step by the #pw, the
#as2 and the three-distance estimate.
Indeed $B_* (h)>=K_*$. We have
$
         ell B_* (h)<=ell B_* (10T)<=C T
$
since $beta>2/3$ is fixed and the function
is increasing. Starting with positive roots
and adding the relative bounds thus proves
the switch assertion for $C_1$ sufficiently
large. The path and switch checks use the
same bounds up to a first attempted violation,
so the application at (9) is justified.

The stage limits, powers and step constants
are independent of $delta<=1$. The estimates
on $J$ are uniform in the deleted vertices
and in the neighbors, and $C_1$ is chosen
without needing the resulting graph. This
is important since the graph itself refers
to the allowed paths.

#pagebreak()
= Common exit windows

A window specifies one closed angular
interval of half-width $pi/5$ per root.
Per incoming window a step of the #pw
costs at most $exp(C E_1)$ output windows
for fixed sets, and gives
$w_0 (Q)>=exp(-C E_1)$. Use pages nine
and fifteen there. For clarity, joint
sector words of all $G_l$ with 32 equal
half-open sectors cost $n^C$ by linear
tests in $(1,z,u)$. At input, the sectors
and window fix the signs. At output the
sectors and signs give a window. On
$S,I$ record the relative words by their
switches, on $J$ and a single omission
use all bits, and on the remaining labels
use the common list given by that test.
For three small distances sectors suffice
as well, with the relative switches for
the whole exterior from the small rotations
on page thirteen. Their cost in the
logarithm is at most $C n^(2/3) ell$.
The launch value there is at least $n^(-C)$.

Each step of the #as2 costs at most
$exp(n/ell^3)$ windows per input and gives
$w_0 (Q)>=exp(-n/ell^3)$. Choices of labels,
deleted sets, neighbors, additional deep
labels and scales have cost at most
$exp(C d ell)$ per stage, even as the
graph varies. All other step choices are
covered by the common lists. In particular
no discretization of $w(x)$ is needed.

#pagebreak()
= The count

Since the input at the mark is fixed, all
positive exits of all counted marks have
one common list of at most $exp(E)$ windows,
$
                    E=C ell E_1+C n/ell^2 .
$
Use open half-plane packets containing the
windows strictly. At each mark the union
of these packets has exit probability at
least $exp(-E)$ after increasing $C$.

Indeed take continuous boundary data in
$[0,1]$ equal to one on the closed exit
windows and zero off the union. Compare
their harmonic extension backwards over
the bounded number of steps. At a step
with lower bound $p_*$ on the positive
boundary, compare with $p_* w_1$ on the
component on page seven. This multiplies
the bound by at least half the corresponding
launch estimate. The maximum principle
suffices on these components. There is no
selection of measurable families of tests.

Summing and using (3) bounds the number of
counted marks, including the small components
of page five, by
$
              n^C (1+F') exp(2E).
$
Since $beta<1$ and $r<=delta n/ell^9$,
$
 E<=C(ell^3 B_1+ell^(9/2) sqrt(n B_1))+o(n)
                       <=C' sqrt(delta) n+o(n).
$
Taking $delta$ sufficiently small proves
the theorem.

#pagebreak()
= The jet consequence

Suppose $5beta/6<rho<beta$. Use the graph
on pages three to seven of the #cj with
the following changes.

+ Use our unrestricted strengths with our
  cutoff $D_i,D_j<=n^B$ on the endpoints.
+ For a triple with $D_k>n^B$ require (4)
  there only for $h=i,j$, and strengthen
  the distance test in (6) there to
  $
                    norm(H_E)<=e^(-min(R,d)/2).
  $
  The $d$ here is the truncated third
  distance depth in that paper.

With a sufficiently large test constant,
our theorem holds for this static graph
at $w(x)$ as well. More precisely it
contains every path edge used in the proof
of the count when the path is required
to stay in $overline(U)$ for its large
component on page five.

To see the last qualification, define the
graph of paths using just such paths in
the normalization projected to the full
graph. For small components use the empty
graph. The same proof gives the theorem
with that restriction, by the path
construction on page seven. This ensures
that (5) is available at the endpoint
also for a possible third contact.
Take $B>=K$.

#pagebreak()
= Checking the hypotheses

Use pages eighteen to twenty of the
#cj. Their displacement to an exact pair
and then possibly a triple uses only
$s_i,s_j>=T$ for the two distances.
Their bounds on the two field terms follow
from (2). The estimate for $q_k$ uses
the column inverse and (4) here. All
exterior omitted terms have the same
bounds. At a triple with $D_k>n^B$ the
field term $W_k$ at the endpoint has norm
less than $e^(-n^2)$ by (5), so simply
omit it before moving to the triple.
The derivative bounds along the segments
then give the strengthened test.
In all cases (1) fixes the potential.

For the local path obstruction on pages
twelve to sixteen there, (1) supplies
its field and potential precision for
any fixed polynomial power. The endpoint
bounds in its (9) hold by the same
displacements, with (2) in place of the
incoming distance equality. The only
lower bound on a strength in that local
argument is for the chosen $q_h$, in
(12) there at the center of the finite
product. Here $abs(q_h)>=exp(-n^B)$ in
every required test. The upper bounds
for the other charges use only their
normalization and their stated smallness
when omitted. This proves the inclusion.

#pagebreak()
= Separated points at one value

If the real count is at least $exp(epsilon n)$,
all but $exp(epsilon n/2)$ solutions then
require at least
$
                         c n^2/ell^18
$
mutually $n^(-C)$ separated witnesses of one
of the following kinds at their potential.

+ Distinct pairs with the field and potential
  fit and every pair degeneracy of the #cj.
+ Distinct triples with its triple fit and
  degeneracies, modified as on page eighteen.
  The third strength depth exceeds $T^(2/3)$.

Indeed take one witness per edge, using
the pair for $d<=T^(2/3)$ and the triple
otherwise, and keep the more numerous kind.
At most three edges can be represented in
a ball of radius $n^(-C)$ for sufficiently
large $C$. Otherwise at least four distinct
labels have small squared distances at the
center by the polynomial bounds on positions
and derivatives, contradicting the site
margin as on page nine of the #cj.
Greedy selection proves the assertion.

One can therefore work with a separated
set and require high order degeneracy with
the two distinguished labels omitted, even
if other strengths have arbitrarily large
logarithmic depth. The number of possible
choices of signs and of third labels remains
an obstacle to a uniform count.
