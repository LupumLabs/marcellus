#set document(title: "Matching Coulomb contacts by their distance depths")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let mp = link("maxwell-marker-promotion.typ")[promotion theorem]
#let rc = link("maxwell-relative-contacts.typ")[relative contact theorem]
#let pa = link("maxwell-pair-ascent.typ")[two-contact ascent]
#let pw = link("maxwell-polynomial-window.typ")[polynomial windows]
#let td = link("maxwell-transfer-depth.typ")[depth comparison]
#let ct = link("maxwell-contact-transfers.typ")[cyclic estimates]
#let po = link("maxwell-pair-omission.typ")[pair omission theorem]
#let mt = link("maxwell-majority-transfer.typ")[majority transfer]
#let ps = link("maxwell-packet-surface.typ")[packet surface estimates]
#let aw = link("maxwell-active-witnesses.typ")[active contact theorem]
#let card = math.op("card")
#let ii = math.upright("i")
#let arg = math.op("arg")

= Matching the exceptional labels

The #mp and the #rc give nearly quadratically
many necessary contacts at one physical
value if the number of signed Coulomb
equilibria is exponential. We give a criterion
for a fixed positive fraction of *all* pairs
to pass the relative tests. We allow arbitrary
ratios of charge magnitudes, retaining inverse
polynomial margins on the site columns.

The issue is a list of labels that may have
very small distance squares while we try to
make one chosen distance smaller. The earlier
area bound charged for every sign on this
list. We add a harmonic function to the log
of a cyclic product on most of the list. It
cancels the growth at small distance squares.
A signed combination of the other depths can
now pay for the variation of the correction.

In the discrepancy alternative below we obtain
a geometric restriction. Many exceptional labels are
concentrated in a few cells of distance tests,
with very few other retained sites in those
cells. Each of the concentrated exceptional
labels can actually be reached at large depth
by a path from the same equilibrium.

This is a paper result. We do not exclude
this concentration or prove a bound on the
number of pairs passing the relative tests.

#pagebreak()
= Data

Use the data on pages two to five of the
#rc. Fix $A>=1$, $epsilon>0$, and
$
 2/3<beta<gamma<1, quad 0<eta<1-gamma, quad
                   0<rho<beta .
$
Take $n$ sites $p_l$ in the closed real unit
ball in three dimensions with every four
distinct columns among
$
         (1,p_l,norm(p_l)^2), quad (0,0,1)
$
of least singular value at least $(n+2)^(-A)$.
The last column has zero middle block.
Take complex charges with
$0<abs(q_l)<=abs(q_1)=1$. Put
$
 ell=log(n+2), quad L=A ell, quad D_l=-log abs(q_l), \
 T=n^beta, quad S={l:D_l<10T}, quad W={l:D_l>=10T}, \
       V={l:D_l<=n^1002}, quad kappa=epsilon/100 .
$
Use the cyclic order of page nine of the
#po, with deletion on sublists.

At a distinct off-site real solution $x$ of
the first equation assign the second value,
$
 sum_l frac(q_l (x-p_l),norm(x-p_l)^3)=0, quad
          w(x)=lr((sum_l frac(q_l,norm(x-p_l))))^2 .
$
Use the undirected graph on
$W$ of page six of the #rc at $w(x)$, with
all its relative tests and constants $B,B',C_1$.
Use its $R=n^rho$ and replace its $r$ by
$r'=ceil(n/ell^8)$. Thus the switch
allowances are $C_1 T$ on $S$ and
$C_1 (T+r')$ on $W inter V$, restricted to the
exterior signs tested there.

#pagebreak()
= Paths

Use the full graph of the #mp with
$
 z in CC^3, quad u=z dot z, quad b_l=p_l-p_1, \
 G_l=1-2 b_l dot z+norm(b_l)^2 u=v_l^2!=0,
                      quad v_1=1, \
 C_l=(z-u b_l,z times b_l), quad s_l=-log abs(G_l), \
 H=sum_l q_l C_l/v_l^3, quad
                 cal(B)=u lr((sum_l q_l/v_l))^2 .
$
The products are bilinear and sizes Hermitian.
The mark of $x$ has $z=(x-p_1)/norm(x-p_1)^2$
and positive roots. Paths start at that mark
and are continuous, with
$
      norm(H)+abs(cal(B)-w(x))<=exp(-exp(kappa n))            quad (1)
$
throughout. They may be constant. For some
sufficiently large fixed $C_0$ put
$
                  tau_l=min(s_l,C_0 ell).
$
These functions use only $z$. At every point
with $norm(H)<=2$,
$
    norm(z)<=n^C, quad -C ell<=s_l<=D_l+C ell , \
               card{l:s_l>C_0 ell}<=3 .
$
These are the estimates on page five of the
#mp. In particular $abs(tau_l)<=C ell$ there.

Use the signs of page three of the #rc,
$
        epsilon_l=frac(v_l,sqrt(abs(G_l))) exp(-ii(arg G_l)/2)
                 quad "with" quad 0<=arg G_l<2pi .
$
Count switches on cyclic edges. Lists of
length at most one have no switches.

#pagebreak()
= The alternative

There are fixed graph constants, a finite
set of powers $cal(A) subset (1002,B)$ and
a constant $delta_0>0$. Put
$
                    r_0=floor(delta_0 n/ell^9),
                     quad d=n/ell^10 .
$
*Theorem.* For all sufficiently large $n$,
at all but $exp(epsilon n/2)$ solutions the
following holds. For *each* deletion set
$Delta subset.eq W$ we have the data below
and the inequalities on page five. Neither
the deletion size nor the degrees in the
remaining graph are restricted.

Take a prefix $P={l:D_l<n^a}$ with $a in cal(A)$.
Use one of the following choices of a set
$A'$ and a point $Q$ on the graph.
+ $A'=Delta$ and $Q$ is the mark.
+ $A'=Delta union N_j$ where $N_j$ is the
  set of neighbors of some $j in W without Delta$
  after deletion. Here $j in P$ and $Q$ is
  reached by a path with $s_j (Q)>=1.8 T$.

In the second case every subsequent path
extends the path to $Q$, keeping $s_j>T$
after $Q$. In either case the following
points are reached by paths through $Q$.

There is a set $D_* subset.eq P inter A'$.
For each $l in D_*$ one can reach a point
with $s_l>n^gamma$. In particular
$D_l>=n^gamma-C ell$. There is also a
probability measure $mu$ supported on
at most $n+1$ reachable points. The paths
and their endpoints may differ for all
these assertions.

#pagebreak()
= Concentrated changes

Write $R_*=P without D_*$ and
$
       a_l=tau_l (Q)-integral tau_l dif mu .
$
For every $E subset.eq D_*$ of size at most
$r_0$ we have *simultaneously*
$
      sum_(l in D_* without E) a_l >
                       d+n^eta sum_(l in R_*) abs(a_l).       quad (2)
$
The measure and the launch are the same in
all these inequalities.

Thus many of the exceptional labels have
a drop of the clipped depth in the mean.
On the full reference set $R_*$ we have
$
                    sum_(l in R_*) abs(a_l)<=C n^(1-eta) ell .
$
This includes the retained deleted labels
and neighbors outside $D_*$.

*Density consequence.* Fix any $0<delta<1$
and put $r=floor(delta n)$. Suppose for
each solution with a deletion of at most
$r$ leaving maximum degree at most $r$,
there is such a deletion for which this
alternative is impossible. Then at all but
$exp(epsilon n/2)$ solutions the graph has
at least $(r+1)^2/2$ edges. Indeed more
than $r$ vertices have degree greater than
$r$, or their deletion suffices.
Below we give sufficient conditions against
(2) using only the sites, charges and candidate
graphs. The constants in the argument may
depend on the fixed parameters on page two,
and all thresholds on $n$ may increase.

The power 1002 may be increased to any
fixed larger integer, changing other constants
as in the #rc. We give the geometric consequences
first, then the proof of the theorem starting
on page nine.

#pagebreak()
= A sufficient matching condition

For a possible $P,A'$ put $J'=P inter A'$.
Ignore at most $r_0$ labels from $J'$. Match
every remaining label to some reference in
$P without J'$, using each reference at most
$n^eta$ times. If
$
 abs(sum_(l " matched") (tau_l (z)-tau_(f(l)) (z)))
                                     <=d/3                  quad (3)
$
at every $z$ used on page three, where $f(l)$
is its match, then (2) is impossible for
these $P,A'$. Indeed sum (3) at $Q$ and
in the mean. It also suffices to match just $D_*$
if that list is specified.

To check the first assertion when using
all matched labels in $J'$, move their
terms from $J' without D_*$ to the reference
side with coefficient minus one. These
labels are disjoint from the original
references, so the absolute coefficients
are still at most $n^eta$. Take $E$ to be
the ignored labels of $D_*$. This contradicts
(2). For example (3) follows if the counts
above each level of $s_l$ differ between
the matched list and the list of images,
with repetitions, by at most
$c d/ell$ for a sufficiently small constant
$c>0$. Integrate between the uniform lower
bound and $C_0 ell$.

In particular one can try (3) for just
the preliminary deletion and its unions
with one neighbor list at a time. No
simultaneous matching of the neighbor
lists is required.

#pagebreak()
= Long runs in the cyclic order

Every threshold of $s_l$ has $O(n^(2/3))$
crossings by the #ct. Hence in the order
on $P$, integrating those thresholds gives
$
      sum_(l arrow.r k) abs(tau_l-tau_k)<=C n^(2/3) ell .     quad (4)
$
Suppose all but at most $r_0$ labels of
$J'$ have a reference among their next
$floor(n^eta)$ successors. Match each of
these labels to its next reference. The multiplicities and
edge uses are at most $n^eta$. By (4),
$
  abs(sum_(l " matched") (tau_l-tau_(f(l))))
                      <=C n^(2/3+eta) ell =o(d).
$
Here $eta<1/3$. This gives (3). If the
whole list is exceptional, take it to be
a single run.

Consequently failure requires more than
$r_0$ labels in long runs, even if one
works just with $D_*$ in place of $J'$.
In fact, for *every* such low-crossing
order more than $r_0$ labels then have no
reference in the next $floor(n^eta)$ edges.
This assertion needs only the threshold
property, independently of the order used
for the graph.

For instance in the density consequence
on page five one may check the matching
or next-reference condition for the chosen
deletion. Use all candidate prefixes and
both choices of $A'$ on page four for that
deletion. If this works for each $epsilon>0$
with the corresponding constants, a count
of exponential rate forces quadratically
many pairs passing the tests at one value.

#pagebreak()
= Separation by distance tests

Under (2) there is a subset $C'$ of $P$
specified by a Boolean combination of at
most $C ell^35$ tests $abs(G_(l)(z))<=t$ at
reachable points and positive thresholds.
It satisfies
$
 card(C' inter D_*)>=r_0+c n/ell^11, quad
       card(C' inter R_*)<=C n^(1-eta) ell^11 .              quad (5)
$
Indeed put $theta=d/(10n)$. Approximate
all $a_l$ by an equal-weight sample of
$ceil(C ell^24)$ points of $mu$, keeping
$Q$ fixed. Error at most $theta/4$ works
simultaneously by Hoeffding's inequality
and a union bound, since each variable
is bounded by $C ell$. Round each clipped
depth down on a mesh of size $theta/8$,
including at $Q$, with a common lower
endpoint below all values. This costs
$O(ell^11)$ threshold tests per point
and gives estimates $hat(a)_l$ within
$theta/2$. Use $hat(a)_l>=2theta$.

All $a_l>=3theta$ are included. After
removing the $r_0$ largest on $D_*$ there
must still be at least $c d/ell$ of these,
by (2), the individual upper bound and
$3n theta<d/2$. The reference estimate
follows by page five. This proves (5).
The tests have bounded degree in the
real site coordinates. Thus the selected
set uses only polynomially many cells in
$ell$ by the sign-condition bound in the
#ct. The same crossing estimate bounds
the number of its runs by
$C n^(2/3) ell^35$, allowing one extra
for the full list.

#pagebreak()
= Localizing the comparisons

We prove the theorem by adapting pages
five to seventeen of the #mp. Count marks
admitting a deletion as on page four for
which the alternative (2) is impossible.
Fix one such deletion per mark. Use the
large Green components $U$ there with
$
        e^(4 kappa n)<F'<2e^(4 kappa n),
       quad norm(H)<=2e^(-F') " on " overline(U) .
$
The small components are counted there
without a deletion. We will return to the
sum over marks at the end.

In the preliminary step and each ordinary
step with a single marker use the following
data. They are on pages eight to eleven of
the #mp. Write $P={l:D_l<n^a}$ for that
step's retained prefix, using $a$ for the
*resulting power* of its cutoff. Use the
actual relative graph of page two here
for choosing the neighbors. Write
$
            P=S union I union J
$
as in the #pw. Thus $J$ contains $P inter A'$
and at most a fixed number of extra labels,
among them the current marker if present.
They include the possible exceptional
label $p$ from the mark if retained in a
single-marker stage. All three sets are
fixed through each such stage. There may
be one omitted label outside $P$ as there.

In every gap choice require the power $c$
of the #pw larger than 1002. The finite
sequence rule on page fifteen of the #mp
then gives the finite set $cal(A)$ of all
possible cutoff powers, independently of
the counted solutions. We check the power
costs below.

#pagebreak()
= The actual region for a step

Let $Q$ be the current launch, at the mark
for the preliminary step. In later ordinary
steps take $j$ the marker. To avoid a clash
of notation write $R_0$ for the scale
called $R$ in the #pw. Use its walls
on page nine, with the power of $M$ for
later steps from the #mp. Thus we require
$
     s_l<2R_0 " on " J, quad s_l<2T " or " s_l<T " on " I ,
$
respectively. In the single-marker case also
use its wall
$
 y<(1+10^(-6))y_0, quad y=s_j-lambda/M, quad y_0=y(Q)>=1.8T ,
$
with $lambda$ from page nine of the #mp.
Impose $s_j>T$ in this case. The new wall
cannot carry a positive stop since the
positive test will require $y>T$.

Take the open component of the step through
$Q$ in $U$, also imposing
$
             abs(cal(B)-cal(B)(Q))<e^(-F'/6) .              quad (6)
$
Write $cal(X)$ for its closure. It is compact.
As in the #mp we pass from the comparison
weight to the test on page seven there. It
vanishes at equality in (6), since positivity
requires a change at most $2e^(-F'/4)$.

We work inductively from a path to $Q$ as
on that page. Hence each point of this open
component can be reached from the mark
subject to (1), by concatenation. Indeed
the $O(ell)$ transitions cost in all at most
$C ell e^(-F'/4)$ in change of potential,
and the last open component adds at most
$e^(-F'/6)$. The bounds are strict with
slack at large $n$.

#pagebreak()
= Which labels need the correction

Put
$
 D_*={l in P inter A': sup_(cal(X)) s_l>n^gamma},
                  quad R_*=P without D_* .
$
These labels have the required individual
paths since the strict bound is attained
somewhere on the open component. The initial
marker is outside $Delta$ as in the #mp, and
$Q$ and the paths satisfy the marker conditions
of page four. In particular $s_j>T$ on each
last extension. If the same stage has already
had several steps, we only need this condition
from the *current* $Q$ on.

Since the alternative fails, no probability
on the open component can give (2). The
same holds for probabilities on $cal(X)$.
Indeed a vector of integrals of the $tau_l$
for $l in P$ is a convex combination of at
most $n+1$ evaluation vectors by compactness
and Carathéodory's theorem. Approximate these
points in the open component. Strict inequalities
in a finite list persist.

We obtain coefficients
$
  0<=b_l<=1 quad(l in D_*), quad
       sum_(l in D_*) (1-b_l)<=r_0, \
             abs(m_l)<=n^eta quad(l in R_*)
$
such that, with
$
   Phi=-sum_(l in D_*) b_l tau_l +sum_(l in R_*) m_l tau_l ,
$
we have on $cal(X)$
$
                         Phi<=Phi(Q)+d .                     quad (7)
$
The coefficients may change with the launch.

#pagebreak()
= Separation and rounding

Indeed take the compact convex hull of all
vectors $(tau_(l)(Q)-tau_(l)(X))_(l in P)$ for
$X in cal(X)$. Against such a vector $a$ use
the bilinear payoff
$
          sum_(l in D_*) b_l a_l - sum_(l in R_*) m_l a_l .
$
The minimum over the coefficient polytope
is the minimum over deletions $E$ on the
left of (2) minus the reference penalty
there. The vertices in $b$ are integral,
since two fractional entries could be
varied oppositely, and one would require
slack in the sum constraint. Thus this
minimum is at most $d$ throughout the hull.
The finite dimensional minimax theorem
gives (7).

Round both lists separately in cyclic order
by taking differences of floors of consecutive
partial sums, starting the sums at zero.
The new $b$ are zero or one and still omit
at most $r_0$ labels. The new $m$ are signed
integers of modulus at most $n^eta+1$.
Each prefix error has modulus at most one.
By summation by parts and (4), rounding
changes $Phi$ by at most $C n^(2/3) ell$,
uniformly on $cal(X)$.

Retain as $D'$ the labels with rounded
$b_l=1$, omitting all the at most three with
$s_l (Q)>C_0 ell$. Set $m_l=0$ at every additional
label of $J$ outside $A'$, at total cost
$O(n^eta ell)$ in $Phi$. These labels are
bounded in number. We have now
$
 Phi=-sum_(l in D') tau_l +sum_(l in R_*) m_l tau_l,
                  quad Phi<=Phi(Q)+2d                        quad (8)
$
on the actual region. This concludes the
use of the alternative in a local comparison.

#pagebreak()
= Additional coordinates for the model

Use the auxiliary list $A_0$ from pages
eight to eleven of the #pw including the
reciprocal blocks of the #td. The set
$
                    J_m=(P inter A') without D_*
$
has $s_l<=n^gamma$ on $cal(X)$. Include
the additional block
$
                  (e^(-n^gamma-8)/G_l)_(l in J_m).
$
Consequently on $norm(A_0)<3$ all references
with nonzero coefficient have $s_l<=C n^gamma$.
Indeed they are in $J_m$, $S$ or $I$.
Use $C_0$ of page three large enough that
on this whole spatial range at most three
depths exceed $H_0=C_0 ell$. The four-column
estimate of the #td uses no field bound
for this assertion. Also $s_l>=-C ell$.

It follows on these charts and at actual
points that
$
       abs(sum_(l in R_*) m_l (s_l-tau_l))
                     <=C n^(eta+gamma)=o(d).                 quad (9)
$
To enforce (8) in the model with slack,
add one more block for every $E subset.eq D'$
with $card E<=3$,
$
    Y_E=e^(-Phi(Q)-3d-H_0 card E)
         product_(l in D' without E) G_l
         product_(l in R_*) G_l^(-m_l).                     quad (10)
$
The largest logarithm of a modulus in this
block is exactly
$
    -Phi(Q)-3d + Phi +sum_(l in R_*) m_l (s_l-tau_l).
$
To maximize, remove just the depths over
$H_0$. All new coordinates involve only
retained nonzero squares.

#pagebreak()
= A corrected cyclic product

By (8) and (9) the new blocks have norms
at most $1/100$ on $cal(X)$, using maximum
norm. Conversely on the model region
$norm(A_0)<3$, (9) and (10) give
$
                       Phi<=Phi(Q)+4d .                      quad (11)
$
For a list $D$ rotate every root by a
fixed unit $xi_l$ to be positive at $Q$.
Use
$
           W_D=product_(l arrow.r k)
                      frac(1+frac(xi_l v_l,xi_k v_k),2)
$
on the induced cyclic order. Take one
for an empty product. Use the whole cycle
on the list
$
    D=D' union S union I union J_m.
$
This leaves out at most $r_0+O(1)$ of $P$.
Define the holomorphic function
$
         Z=e^(-Phi(Q)/2) W_D
                      product_(l in D') v_l
                      product_(l in R_*) v_l^(-m_l).         quad (12)
$
Its log modulus is
$
  log abs(W_D) + frac(Phi-Phi(Q),2)
     -frac(1,2) sum_(l in D') (s_l-H_0)_+
     +frac(1,2) sum_(l in R_*) m_l (s_l-tau_l).
$
At $Q$ the sum of positive parts here
vanishes by page twelve. Thus $log abs(Z(Q))>=-d$ by (9) and the
geometric mean on cyclic edges.

#pagebreak()
= The switch bound

On $norm(A_0)<3$ consider the log modulus
of the half-sum on an edge. Put
$
               a=log abs(v_l/v_k)=(s_k-s_l)/2 .
$
The log modulus is at most $a_+$. The sum of these
positive parts is
$
   frac(1,4) sum_(l arrow.r k) abs(s_l-s_k)
           <= C n^(2/3) ell+frac(1,2) sum_(l in D) (s_l-H_0)_+
$
on the cycle of $D$, by (4) and the two
incident edges per label. The term with
coefficient $-1/2$ on page fourteen cancels
the second sum on $D'$. The
remaining at most three terms are
$O(n^gamma)$ by page thirteen. Therefore
$
                         log abs(Z)<=C d                       quad (13)
$
by (9) and (11), with no bound of order
$d$ required on the individual $s_l$.

If $log abs(Z)>=-C'd$ then there are
$O(d/ell)$ relative switches on $D$.
To see this, discard the at most six
edges incident to depths above $H_0$.
Also discard edges with $abs(a)>n^(-1/10)$
or where the half arguments of the squares
differ by more than $n^(-1/10)$ at the
launch or the current point. By (4) and
the angle variation on page five of the
#ct, these cost $O(n^(2/3+1/10) ell)=o(d/ell)$.

Each remaining relative switch gives a
ratio within $C n^(-1/10)$ of minus one
by the fixed rotations. Its log term loses
at least $c ell$ from the edge upper bound.
The total such loss is at most $C'' d$.
This proves the assertion.

#pagebreak()
= The cutoff for the comparison

Put
$
 h=max(L,max_(l in S) D_l), quad K_*=n^(2/3)L, \
 B_*=d+r_0, quad
            E_*=(B_*+L sqrt(n ell B_*)) ell^2 .             quad (14)
$
In particular $K_*+T+n^gamma=o(d)$.
Use the cutoff $Gamma$ of the #pw on
page eleven there, including its use
of (15) of the #td. Write $U_*$ for their
cutoff parameter $U$. With $C_2>=1$
sufficiently large, multiply the cutoff
by
$
           (e^(-C_2 d) abs(Z))^(U_* /(10^5 C_2 d)) .
$
All factors are at most one and have
plurisubharmonic logarithms. Choose $U_*$
large enough that the new power too is
at least one. Its negative log cost at
launch is at most $2U_(*)/10^5$. Thus the
cutoff still satisfies
$
                       Gamma(Q)>=e^(-U_(*)/1000).
$
The ordinary step conclusions on page
eleven of the #pw are unchanged wherever
$Gamma>=e^(-U_(*)/10)$. In particular we
have the same controls on $lambda$ or $y$.

On the compact tested set
$
  cal(T)={norm(A_0)<=5/2, quad Gamma>=e^(-U_(*)/5)}
$
we have $log abs(Z)>=-C d$. Thus the
switch bound of page fifteen applies.
The other cutoff factors still give
the jet, weak square and ordinary cyclic
bounds in (8), (11) of the #td, including
the separate test on $S$.

#pagebreak()
= Precision check

We explain why the local comparison of the
#td on pages seven through seventeen, as
used in the #pw, now works with $B_*,E_*$
of (14). The earlier restriction on the
number of labels in $J$ was used to bound
the area, where we will instead use (13)
and the switch count. All log precision
requirements before that estimate are of
size $n^C R_0$, with powers allowed to
depend on the fixed power for $M$.

Indeed all retained squares on $norm(A_0)<3$
have lower bounds $e^(-C R_0)$ by the old
reciprocal blocks. Charts on the same
branches have radii at least $e^(-C' R_0)$.
In (10), (12) there are at most $n$ factors
in each product, the absolute integer
exponents are polynomial and the absolute
value of $Phi(Q)$ is $O(n^(1+eta) ell)$.
Thus the new coordinates, (12) and their
first two derivatives have bounds $exp(n^C R_0)$
on smaller charts. The cutoff is continuous
with the required Lipschitz bounds, using
also the powers at least one. All list
lengths in $A_0$ are polynomial.

The list for the jet test in that proof is
unchanged, including its possible omission
of $p$ outside $P$. Its smallness estimate
(12) there uses only the full field, the
strength bound outside $P$, the omission
rule and $abs(G_l)>=Gamma$ for the tested
weak labels on $cal(T)$. These are the same
as on pages eight to eleven of the #pw.
Neither the transverse pair nor its affine
perturbation uses an equation from (10).

#pagebreak()
= Selected branches

Thus we have the model, perturbation
and projection disks as on pages eleven
and twelve of the #td. Write $T'$ for
its perturbation precision (13). Retain
the same convention of choosing the gap
power $c$ sufficiently large *after* all
fixed powers in the estimates $T'<=n^C R_0$.
The model proximity follows as on page
fifteen there. Only after fixing $c$ use
$log R_0=O(ell)$. The field precision in
the #mp exceeds every fixed power.

Write $Z'$ for the vector of $z$ and all
retained roots. On the perturbed curve
take the selected set
$
             cal(R)=cal(T) inter {norm(A_0)<=2}
$
intersected with that curve. In its area
estimate (14) the #td used signs on $J$
without restriction. We count branches
directly instead.

Cover the spatial range by polynomially
many boxes of sufficiently small inverse
polynomial diameter. At one selected point
per used box hold out the at most three
retained roots with $s_l>H_0$ as independent
variables. Every other retained root has
a continuation on a ball about the point
containing the box in its inner quarter.
Use inverse polynomial radius and smaller
boxes, by the polynomial derivative bounds
for the squares and their lower bounds at
the chosen point. On this ball make the
angular change of each ordinary branch
less than $1/10$.

The sector words of the squares into 32
equal half-open sectors number $n^C$, by
linear tests on $(1,z,u)$ as on page
sixteen of the #mp.

#pagebreak()
= The area bound

At a point of $cal(R)$ the initial word
on $D$ and $O(d/ell)$ switch locations
give its signs on $D$ up to one bit. Use
the launch word for this fixed comparison.
Allow arbitrary signs on the other
$r_0+O(1)$ retained labels. With the sector
word this determines at most one choice of
ordinary continuations per box, since the
two determinations on a ball give angles
separated by at least $pi-1/5$ across it.
Thus at most
$
                   n^C 2^(r_0+O(1)) n^(C d/ell)
                                 <=exp(C' B_*)
$
ordinary choices occur per box.

Now use the fiber argument on pages
fourteen and fifteen of the #td, also
detailed on pages fourteen to sixteen
of the #pa. Project to whichever scalar
coordinate in $(Z',A_0,(G_l)_l)$ has
largest differential on a unit tangent
in the $z$ metric. At such assigned points
the determinant of the two model equations
and a coordinate fiber has modulus at least
$e^(-C T')$ by the wedge estimate in that
argument and the inclusion of $z$.

For the additional variables adjoin the
quadratics, giving one determinant factor
$2v_l$ each before clearing. Their product
has modulus at least $e^(-C R_0)$.
The model equations and all old coordinates
have the same clearing bounds as there,
including the possible omitted label and
the modified distance sum of the #pw.
For an added reciprocal clear $G_l$.
For (10) clear the product of positive
powers $G_l^(m_l)$ over references with
$m_l>0$.

#pagebreak()
= Finishing the area comparison

Every clearing factor multiplies the
corresponding determinant row at the zero
and costs at most $n^C R_0$ in the negative
logarithm. Include these powers before
choosing $T'$ so the determinant retains
its bound $e^(-C T')$. On the ball times a
polydisk of radii $e^(C L)$ for the extra
variables all cleared equations are
holomorphic with bounds $e^(C T')$.
The new coordinates after clearing have
polynomial degrees and the coefficient
bounds of page seventeen. Choose the
polydisk with the counted values in its
inner quarter.

Hence the same projection count $(C T')^6$
holds per box, branch choice and fiber.
Indeed the determinant and Cauchy bounds
give disjoint inverse function balls of
radii $e^(-C T')$. A single Taylor system
of degree $ceil(C' T')$ with $C'$ large
preserves a regular zero in each by
contraction, by geometric approximation
on the inner half. Use Bézout in at most
six variables. The area formula gives
$
 integral_(cal(R)) lr((norm(nabla Z')^2+norm(nabla A_0)^2
               +sum_l norm(nabla G_l)^2)) <= exp(C B_*) .     quad (15)
$
Use unnormalized Dirichlet integrals,
summing over vector entries. There are
only polynomially many coordinates, all
of polynomial range on this selected set,
and $log T'=O(ell)$.

In using the #ps the regular representatives
in the area calculation lie in $cal(R)$.
The argument on page eighteen of the #pa
uses just the Lipschitz estimates and the
cutoff and size margins at the witnesses.
All have been retained here.

#pagebreak()
= The local conclusion

As in the #td on pages fifteen and sixteen,
use the #ps with area exponent $C B_*$
by (15). Its other analytic inputs and the
mass bounds are unchanged. The logarithm
of the local root count is $O(ell)$, the
largest scale has log $O(ell)$, and the
four-column estimate for the weak squares
still uses $C L$. Thus (2) of the #ps and
(3) of the #mt give exactly the cost
$exp(C E_*)$ of (14) here. This counts the
output packets and bounds the weight before
division by that upper bound.

We obtain the continuous weight $w_0$ in
$[0,1]$ on $cal(X)$, subharmonic inside,
with
$
 w_0 (Q)>=exp(-C E_*), quad
      Gamma>=e^(-U_(*)/10) " on the positive set".
$
If no weak label remains to be tested,
use $(1+10(log Gamma)/U_*)_+$ directly.
For a matching input window of half-width
$pi/5$ the output windows on the tested
weak labels can be common given just the
tested list, input and uniform bounds.
The #mt uses the same sector lists and
numerical costs regardless of the model.
In particular (10), the stage sets and the
weights in (8) need no enumeration.

On the positive set, including on the
boundary, we have the following.
+ All the conclusions for $lambda$ or $y$
  and for the switches on $S,I$ on page
  nine of the #pw hold.
+ On the *whole* retained list $P$ the
  relative switches cost $O(r_0+1+d/ell)$,
  by restoring each label of $P without D$
  at cost at most two.

#pagebreak()
= Use in the promotion argument

Use this comparison in the preliminary
and single-marker steps on pages eight
through eleven of the #mp. We spell out
the dependencies. Take the exceptional
$p$ at the mark and the two scale choices
there. The preliminary comparison, if
needed, either exits or gives a marker
outside $Delta$ with (8) there. This uses
only its bound $lambda<=n^3/10$ and
the choice for $p$, excluding a positive
stop at the upper wall $2R_0$ on $J$.

In a single-marker stage the same argument
there excludes every such $2R_0$ wall by
$lambda<=M s_j<R_0$ at positive points,
using the chosen scale for $p$ separately.
It excludes $s_j=T$ by $y>T$. At the
remaining positive stops one either exits,
increases $y$ by its factor $1+10^(-6)$,
or reaches $s_i=T$ on $I$. At every step
pass from $w_0$ to the test on page seven
of the #mp before comparing. Its half
launch bound holds since $C E_*<n^3$.

The additional wall (6) cannot interfere
by page ten here. Positive stops are
accessible by paths as in the #mp, with
the stated potential costs, so the launches
used in (7) here have the required access.
The list $J$ of the stage includes all
retained deleted labels and remaining
neighbors of $j$, plus at most a constant
number of labels. In particular an incoming
$i$ is outside $Delta$ and is not a neighbor.
None of the wall or power checks uses the
number of neighbors.

#pagebreak()
= Endpoints and switches

At an incoming contact (9) on page eleven
of the #mp gives
$
      s_j>T, quad s_i=T, quad D_i-3s_i/2>=8T .
$
If $D_j-3s_j/2>=n^rho$, this is a path
edge with both endpoints within the
chosen fixed depth powers. It gives an
edge of the relative graph by pages
eleven to nineteen of the #rc, once
the switch budgets there are observed.
This contradicts the choice of $i$.

To verify the budgets, each ordinary
comparison, including the preliminary one,
costs $O(T/ell)$ on $S$ by page nine of
the #pw and fixed $beta>2/3$. On
$W inter V$ each costs $O(r_0+1+d/ell)$
by page twenty-one here, since $V subset.eq P$.
Restriction cannot increase switches.
Use the same three-distance step and
the #pa with the refinement on pages
eight to ten of the #rc. Each costs
$O(n^(2/3) ell^3)$ relative switches on
both required lists. All these estimates
are for positive stops. Adding over the
$O(ell)$ steps gives $O(T)$ on $S$ and
$O(T+r')$ on $W inter V$ by (14).
Use the same estimates through any first
proposed violation.

Thus $D_j-3s_j/2<n^rho$. Use pages
eleven through fifteen of the #mp.
The #aw on the large components gives
the fixed power bound whenever a change
is needed. The incoming depth can be
promoted by a factor at least
$n^((beta-rho)/4)$ over the marker depth
at stage launch, unless we exit earlier.

#pagebreak()
= Uniform choices and output windows

As a result the number of stages is
bounded by a constant and each uses at
most $C ell$ steps. Specifically the
power $K$ on page six of the #mp
bounds the marker depth by $n^K+C ell$
at stage launch whenever a change occurs.
Thus the stage count is independent of
all later cutoff powers. As on page
fifteen there choose the finite sequence
of powers in advance. At each step the
extra costs on page seventeen here use
only fixed powers of $n$ in front of $R_0$.
The resulting $B$, switch constants and
$B'$ can be chosen in the order on pages
ten and nineteen of the #rc. None needs
the identity of the neighbors, or the
value of $0<delta_0<=1$.

At an ordinary step, a fixed input window
for all roots and a joint word of 32
sectors for their squares fix all incoming
signs. Use the relative switch locations
on $P$, one initial bit and a new joint
sector word to give output windows on $P$.
This costs at most
$
     exp(C ell (1+r_0+d/ell))<=exp(C' E_*).
$
Indeed a sign and sector determine an
interval of length at most $pi/32$ for a
root, and incoming opposite signs cannot
fit the same input interval. Outside $P$
use the common output list of page
twenty-one, subdividing freely also at the
possible single omitted label. Use the
window lists of page sixteen of the #mp
for the remaining steps.

#pagebreak()
= The final estimate

There are polynomially many possibilities
per step for $P$, the omitted label,
the markers and the scales. Conditional
on one input window, all ordinary outputs
are already covered without specifying
the deleted set, the neighbors, or which
of their labels enter $D_*$. Each use
of the #pa costs $exp(n/ell^3)$ per input.
Thus one common list of $exp(E)$ windows
covers all positive exits, with
$
                  E=C ell E_*+C n/ell^2 .
$
All windows have angular half-width $pi/5$.
As on page seventeen of the #mp take
open half-planes containing them strictly
and continuous boundary data one on those
closed windows and zero off the union of
the packets. Compare their harmonic extension
backwards using the tests on the open
positive components. The launch bounds
give each counted mark exit probability
at least $exp(-E)$ in the union, increasing
$C$ if necessary.

By (3) on page five there the count of
marks for which the alternative fails,
including the small components, is
at most
$
                 n^C (1+F') exp(2E).
$
By (14) and $r_0<=delta_0 n/ell^9$,
$
      E<=C (ell^3 B_*+ell^(9/2) sqrt(n B_*))+o(n)
                        <=C' sqrt(delta_0)n+o(n) .
$
Choose $delta_0$ sufficiently small now.
Since $F'<2e^(4 kappa n)$, the count is
at most $exp(epsilon n/2)$ for all large
$n$. This proves the theorem.
