#set document(title: "Many trapped pairs from one physical Coulomb equilibrium")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ct = link("maxwell-contact-transfers.typ")[contact graph]
#let fm = link("maxwell-fixed-marker.typ")[fixed marker estimate]
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let pw = link("maxwell-pair-windings.typ")[pair winding estimate]
#let tp = link("maxwell-trapped-pair.typ")[trapped annulus]

= Many trapped pairs from one start

With inverse polynomial site margins and
polynomial log strength depths the #fm
requires quadratically many edges for an
exponential count. These edges were tested
separately, at different positions on exact
contacts and with different signs.

We show that quadratically many must be
accessible from *one physical start*, on one
polar curve with the original charges. They
have to occur at extremely small field levels.
At each of these transfers, two specified
squared distances are small and the probability
of reaching the field boundary before losing
one of these contacts must be tiny. The two
gradients of log distance must come close to
opposing each other on this part of the curve.

More precisely, let the count be at least
$exp(epsilon n)$ for some fixed $epsilon>0$.
Then the following conclusions hold for large
$n$, with fixed $0<alpha<1/8$.

+ One can take the field level to be at most
  $exp(-exp(c n))$ for some $c>0$.
+ From each of at least half the starts, a
  positive fraction of labels can serve as
  first marker. Each of these markers can
  lead from one of its positions to a positive
  fraction of labels as second contact.
+ Each specified destination has at least
  inverse polynomial probability under a
  suitable stopping rule. Once there, the
  field exit probability in the pair is at
  most $exp(-n^alpha)$.

These are paper results. The #tp shows that
one cannot simply require every pair to escape.

#pagebreak()
= Data and thresholds

Use the setup on page two of the #gc. The $n>=4$
real sites $p_i$ have norm at most one and the
four-column margin including infinity is $e^(-L)$,
with $L>=log(n+2)$. The nonzero real or complex
charges have $abs(q_1)=max_i abs(q_i)=1$.
Use $N$ for the number of real equilibria off
the sites. On the normalized polar curve $Y$
we have
$
 b_i=p_i-p_1, quad u=z dot z, quad
   G_i=1-2b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 C_i=(z-u b_i,z times b_i), quad H=sum_i frac(q_i,v_i^3) C_i .
$
Put $s_i=-log abs(G_i)$, $D_i=-log abs(q_i)$.
Take $D>=max(1,max_i D_i)$, $M>=n+D+L$ and
$
     K=C_1 ceil(C_0 log M)^8 L, quad
     T>=4K, quad J=1+log(1+D/T) .
$
Use (2) of the #pw for $A=3$, increasing
constants for the #fm where needed.

Use a relatively compact domain $V$ in $Y$,
possibly disconnected, in either of two ways.
Fix the starts and $1<r<2$ as in the #gc, and
take $F>=D+20T$.
$
 V={norm(H)<r e^(-F)} quad "or" quad V={g>F},
$
where $g$ is the sum of the positive Green
functions from the starts in $norm(H)<r$.
Use regular levels. In both cases $norm(H)<=r e^(-F)$
on $overline(V)$ and
$
          -C L<=s_i<=Delta=D+C L .                           quad (1)
$
At most three $s_i$ exceed $C' L$. Harmonic
measures on $partial V$ summed over the starts
cost at most $(1+F)e^(C L)$ per packet.

#pagebreak()
= Which pairs to count

Use the same summed flux bound for all the
comparisons, with no choices of polar rows
depending on an individual start. Put
$
 S={i:D_i<10T}, quad W={i:D_i>=10T}, \
 K_*=n^(2/3)L, quad B(t)=frac(K_*+t,1+log(1+t/K_*)), \
   h=max(L,max_(i in S) D_i).
$
Use the cycle, signs and edges $j arrow.r i$
of the #ct on $W$, without deletion and with
switch allowance $C_2 J B(h)$ in (2) there.
Take $C_2$ sufficiently large and absolute.
For a point in $V$ count switches in the
concatenation of $S,W$ in their respective
orders, and also separately on $S$.

Call $Q in V$ a *transfer* for distinct $j,i in W$
if
$
          s_j (Q)>=5T/4, quad s_i (Q)=T
$
and the separate count on $S$ is at most
$C_2 J B(h)/2$. Then $j arrow.r i$ is an edge
by (4) on page five of the #fm. In fact
$norm(H)<e^(-T)$ and $norm(q_i C_i/v_i^3)<=e^(-2T)$
there. This implication allows a third deep
contact of arbitrary type.

For each transfer let $p_(j i)(Q)$ be the
probability of reaching $partial V$ before
either of $s_i,s_j$ drops to $T/2$, counting
ties as success. Use Brownian motion from $Q$
on the normalized surface. All motions here
are stopped by exit from $V$, with any smooth
conformal metric. Call the transfer *trapped*
when
$
                          p_(j i)(Q)<=1/M .
$
These definitions also apply for $V$ given
by the Green sum, using its own boundary.

#pagebreak()
= Quantitative estimate

For an integer $1<=b<=n$ put
$
    m=C_3 (J B(T)+b), quad
    A(m)=sum_(l=0)^(min(n,floor(m))) binom(n,l), \
                     delta=e^(-C_4 J)/n
$
with sufficiently large absolute constants.

*Theorem.* Except for at most
$
       (1+F) exp(C(L+J+L^2 log M)) A(m)                       quad (2)
$
of the physical starts, the following holds
at each $P$.

+ At least $b$ distinct labels $j in W$ can
  each be selected with probability at least
  $delta$ by a stopping rule from $P$ in $V$.
  On this success the stop is at a point $R$
  in $V$ with $s_j (R)>=2T$.
+ From each such $R$, at least $b$ distinct
  labels $i in W without {j}$ can each be
  selected with probability at least $delta$
  by a stopping rule from $R$. On this success
  the stop is at a trapped transfer $Q$ for
  $j,i$, with concatenated count at most $m$.
  Throughout this second motion on success,
  $s_j>=5T/4$.
+ Both motions on success stay in one common
  union of at most $n^C A(m)$ packets. This
  list is fixed for the entire theorem. The
  same list includes all the starts.

The rule may depend on the desired label and
the starting point of that motion. In particular
the second assertion uses a single $R$ for its
whole list, with possible choices of the list
depending on $R$. No joint rule selecting all
these labels on the same path is asserted.

#pagebreak()
= Recalling a comparison

We recall the local inputs from pages five,
six, eleven and twelve of the #ct. For the
given initial point of a step, take the two
lists $S$ and $I subset.eq W$. Rotate $v_l$ by
a phase $alpha_l$ so its initial value after
rotation is positive, and for either list $D'$
use
$
  u_(D')=sum_(l arrow.r k)
       log abs(frac(1+frac(alpha_l v_l,alpha_k v_k),2)).
$
Here the arrows indicate consecutive vertices
in the cyclic list. With the empty sum zero,
put
$
       U_0=frac(u_S,C(K_*+h))+frac(u_I,C(K_*+2T))
$
as there. The functions are subharmonic,
permitting minus infinity. On a part where
$s_i<=2T$ on $I$, $U_0<=2$ and its value
at the initial point is nonnegative.

Where $U_0>=-9$, the sign words relative to
the initial words on $S,I$ have at most
$C B(h), C B(T)$ switches respectively. This
estimate uses only the geometric bounds on
$norm(H)<=2$ and the indicated depth bounds.
In particular it holds on the full closures
of steps wherever the threshold on $U_0$ holds.

In the next two comparisons work in $V$ and
stop at the first boundary of the specified
open set or when a continuous test $w$ first
vanishes. In either case $0<=w<=1$,
$w>=1/11$ at launch, and $w$ is subharmonic
before stopping. Thus the probability of
positive $w$ at the stop is at least $1/11$.
One may apply the submean inequality on
smooth inner exhaustions and use continuity
up to the stopping point. The exit time is
finite almost surely by compactness of the
bordered domain $overline(V)$.

#pagebreak()
= Two stopping rules

*Selecting a marker.* Exclude any set $Z$ of
fewer than $b$ labels of $W$ and use $I=W without Z$.
If already $s_j>=2T$ for some $j in I$ at $P$,
one may take the point itself with certainty.
Otherwise stop on the region
$
      s_i<2T quad (i in I), quad w=(1+U_0)_+ /3 ,
$
where $w$ is the test. On a positive stop
either we exit $V$ or some $s_j=2T$ on $I$.
Resolve ties by label order, taking $partial V$
first. The latter result gives a launch $R$.

*Selecting a receiver.* At any such launch
fix that one $j$. Exclude another arbitrary
set $Z'$ of fewer than $b$ labels in $W$,
as well as the at most three labels of $W$
with $s_i>=T$ at $R$. Let $I$ now be what
remains of $W$. Keep $I,j$ fixed. At a step
with $x=s_j$ of initial value $x_0>=2T$ use
$
     x_0/2<x<2x_0, quad s_i<T quad (i in I), \
                 w=frac(1,11)(1+U_0+8(x/x_0-1))_+ .
$
At every positive point $U_0>=-9$ and
$x>5 x_0/8>=5T/4$. On a positive stop take
in order

+ exit from $V$,
+ a transfer with receiver $i in I$ at $s_i=T$,
  choosing the first in label order,
+ otherwise a new step with $x=2 x_0$.

In particular the lower wall cannot occur
on success. By (1) there are at most $d<=C J$
steps for some fixed integer bound $d>=1$.
Use fresh rotations for each step.

#pagebreak()
= A common list

From $R$ the second rule succeeds, meaning
all its stops are positive, with probability
at least
$
                            p_*=11^(-d) .
$
Indeed use the step probability and the
strong Markov property, also allowing early
termination. The rules also apply for $I$
empty. In that case the corresponding final
success can only be an exit from $V$.

At all positive stages of the rules, including
intermediate points up to each positive stop,
the switch count on $S$ is at most
$C J B(h)$, by addition of the switch counts
for relative words. Take $C_2$ large enough
that the separate count on page three holds.
This verifies the transfer condition as used
on page six.

Apply the same addition to the weak words,
where the initial word was constant. Deleting
labels cannot increase the count and inserting
one adds at most two. Thus after the first
rule the count there is at most $C B(T)+2b$.
During the second, restrict to its $I$ for
the additions and insert at most $b+3$ labels
at the end. Since $B(h)<=10 B(T)$ and joining
the two lists costs at most two further switches,
the concatenated count stays at most $m$ for
large enough $C_3$.

As on page ten of the #ct all such points lie
in a common list $cal(A)$ of at most $n^C A(m)$
packets, even in closed windows of angular
radius $pi/16$ about their central directions.
The first bit and the switching edges determine
the signs. The sector lists for $G_i$ in eight
equal half-open sectors cost only $n^C$ by
linear sign tests on $(z,u)$. The sector and
sign fix the indicated window for each $v_i$.
This list uses neither the chosen exclusions
nor the starting points of the steps.

#pagebreak()
= The last motion

For every ordered pair and every packet of
$cal(A)$ add the common list of the #pw.
Together the lists have size at most
$
                n^C A(m) exp(C L^2 log M).                    quad (3)
$
For a transfer $Q$ in an initial packet of
$cal(A)$, stop on leaving
$
                V inter {s_i>T/2, s_j>T/2}.                  quad (4)
$
The law of the endpoint is in the indicated
pair list within angular radius $pi/8$, except
for probability at most $M^(-3)$. Indeed
$T/2>K$ and
$norm(H)<=r e^(-F)<=exp(-D-20K)$ throughout
the closure. The estimate applies also if
we reduce the open region, keeping $Q$ in it.
Use smooth inner exhaustions in $Y$. On
each compact piece the normalization map
is holomorphic on a neighborhood, and the
list is the same. Pass to the first exit by
continuity of the paths and closedness of the
windows. No boundary regularity of (4) is
needed.

Take continuous boundary values in $[0,1]$
on $partial V$, one on all closed windows
of (3) and zero outside their open packets.
Here use radius $pi/16$ on the first list
and $pi/8$ on the others. Let $a$ be the
harmonic extension in $V$. In particular
$a=1$ at every successful exit occurring in
one of the first two rules. For a transfer
as above we have
$
                       p_(j i)(Q)<=a(Q)+M^(-3).                 quad (5)
$
Indeed the expectation of $a$ at the stop in
(4) is $a(Q)$, and every exit at $partial V$
inside the windows counts with value one.
The estimate includes a simultaneous hit of
a distance wall.

#pagebreak()
= Repeated exclusions

For the second rule start at any launch with
$
                      a(R)<=p_* /(8 M).
$
For any allowed exclusions the probability
of terminating with $a>1/(4M)$ is at most
$p_(*)/2$, by optional stopping for the bounded
martingale $a$. Here stop at a test failure
as well, and take the full stopping time of
the rule. Thus with probability at least
$p_(*)/2$ we succeed and $a<=1/(4M)$ at the
endpoint. This is a transfer, since $a=1$
on successful exits. By (5) it is trapped.

In particular one receiver can be selected
with probability at least $p_* /(2 n)$ on
this event. Repeating the argument at the
*same* $R$ with all previously selected
receivers excluded yields at least $b$ such
distinct labels. These are separate stopping
rules, each with its own initial exclusions.

Now take
$
                      a(P)<=p_* /(176 M).
$
By the same argument the first rule, for any
allowed exclusions, reaches a launch $R$
satisfying the bound above with probability
at least $1/22$. Indeed exceeding the bound
has probability at most $1/22$, while a
positive stop has probability at least $1/11$.
Again success of this kind cannot be an
exit. At least one marker can be selected
with probability at least $1/(22n)$, and
successive exclusions from the same $P$
give $b$ of them. Both probability bounds
are at least $delta$ for large enough $C_4$.

Finally the sum of $a(P)$ is at most the
size (3) times the boundary cost on page two.
Multiplication by $176 M/p_*$ gives (2), since
$d<=C J$ and $log M<=L^2 log M$. This proves
the theorem.

#pagebreak()
= A smaller graph

For example keep from the original graph
only edges admitting trapped transfers with
concatenated count at most $m$. The graph now
depends on the polar curve and boundary level.
It suffices to keep transfers in components
of $V$ meeting a physical start. If fewer than
$b$ vertices have at least $b$ outgoing neighbors,
(2) bounds the full count. One can even
test this condition separately in each such
component, using just its own transfers.

Here is a regime in which the graph test
suffices for a subexponential bound. Fix
$A_0>=1$ and $0<alpha<1/8$. Use
$
 L=A_0 log(n+2), quad D=n^(A_0), quad M=exp(n^alpha), \
      T=n^beta, quad max(2/3,8alpha)<beta<1 .
$
Then for large $n$ the required thresholds
hold, $J=O(log n)$ and $J B(T)=o(n)$. Take
any regular boundary as above with
$log(1+F)=o(n)$. If at the allowance with
some $b=o(n)$ no component has the required
$b$ rows of $b$ neighbors, then (2) is
$exp(o(n))$, by
$
      log A(m)<=m log(e n/m) quad (1<=m<=n/2).
$
In particular a sufficient test is $o(n^2)$
trapped edges in each component, even without
checking the switch counts, provided this
estimate is uniform over the components.
Use $b$ just larger than the square root
of the maximum edge count.

With $N>=exp(epsilon n)$ one may instead
take $b=floor(eta n)$, $eta>0$ sufficiently
small, and a regular $F$ between $exp(c n)$
and $2 exp(c n)$ with $0<c<epsilon/4$.
Then (2) is at most $exp(epsilon n/2)$ for
large $n$. This proves the claims on page
one, decreasing $c$ in the field statement.

#pagebreak()
= A differential test at every trap

Fix a trapped transfer $Q$ from page three,
in any prescribed packet. In (4) restrict
to the union $cal(L)$ of open windows of
radius $pi/6$ from the #pw for this pair
and input packet. There are at most
$exp(C L^2 log M)$ of them. The starting
point is in the union by the constant disk
case of that estimate.

Use any
$
    T/2<=a_1,a_2<=9T/10, quad x=s_i-a_1, quad y=s_j-a_2
$
and put on $x,y>0$ inside $V$
$
      phi=e^psi (x/Delta)^p (y/Delta)^q, quad
      phi_0=phi(Q), quad p,q>=1 .
$
Here $psi<=0$ is smooth and subharmonic
on a neighborhood of the closure of this
region. Assume
$
                           phi_0>=8/M .                       quad (6)
$
Set $A=partial log x$, $B=partial log y$
in any conformal coordinate, using $B$ now
for a derivative. Then somewhere in the
component through $Q$ of
$
         V inter cal(L) inter {x,y>0, phi>phi_0/2}
$
we must have
$
 abs(p A+q B+partial psi)^2 + partial overline(partial) psi
                < p abs(A)^2 + q abs(B)^2 .                  quad (7)
$
Here $partial overline(partial)$ denotes
the mixed scalar derivative, one quarter
of the planar Laplacian. Thus the test can
include a potential penalty. Even with
$psi=0$ it requires both derivatives to be
nonzero with negative real inner product.
The same packet list works for all the tests,
though the points witnessing them can vary.

#pagebreak()
= Negative curvature is necessary

Write $U$ for the component on page eleven.
Stop at its first exit. The probability of
reaching $partial V$ is at most $1/M$ by
the definition of a trap, since the motion
stays in (4) until this stop. The probability
of leaving $cal(L)$ is at most $M^(-3)$
by the inner exhaustion argument on page
eight with the narrower output windows.
Elsewhere on the boundary we have
$phi<=phi_0/2$, since the function extends
by zero at the two lower walls. Thus
$
        bb(E)_Q phi("exit")<=phi_0/2+1/M+M^(-3)
                                   <=3 phi_0/4 .
$
The claimed inequality (7) means precisely
that the Laplacian of $phi$ is negative.
Indeed the two depths are harmonic, so
$
 frac(partial overline(partial) phi,phi)
    = abs(p A+q B+partial psi)^2
             +partial overline(partial) psi
             -p abs(A)^2 - q abs(B)^2 .
$
This proves necessity by the submean inequality.

More quantitatively, write $Z$ for the open
subset of $U$ where (7) holds. For the Green
function on $U$ we obtain
$
 integral_Z G_U (Q,R) phi
               (p abs(A)^2+q abs(B)^2) dif A_0 (R)
                                    >=c phi_0 ,               quad (8)
$
where $dif A_0$ is coordinate area with the
derivatives taken in that coordinate. This
product of density and area is invariant.
Use Green's formula on smooth inner domains
with pole $Q$. Keep just the negative part of
the Laplacian, bounded in modulus on $Z$ by
four times the displayed factor after the
Green function. Pass to the limit by monotonicity
of Green functions and bounded convergence for
the exit payoffs.

#pagebreak()
= Opposing directions on a set of positive area

In (6) take $psi=0$ and $q=p>=2$. Then
$
   abs(A+B)^2 < frac(abs(A)^2+abs(B)^2,p)                    quad (9)
$
on $Z$. This gives $1/4<abs(A/B)<4$, since
$(r-1)^2>=(r^2+1)/2$ for $r>=4$ or $0<=r<=1/4$.
In particular $abs(A/B+1)<=sqrt(17/p)$.

We show that for *each* $l=i,j$ the logarithmic
area of the projection satisfies
$
              integral_(G_l (Z)) frac(dif A_0 (t),abs(t)^2)
                                 >=c (phi_0/p)^2 .           quad (10)
$
Here $dif A_0$ is planar area in the image and
we count it without multiplicity.

Indeed the right side of (9) gives comparability
and $phi/x^2, phi/y^2<=1/Delta^2$. For either
coordinate $w=G_l$ use $partial s_l=-partial w/(2w)$.
Thus (8) implies
$
    c Delta^2 phi_0/p<=
       integral_Z G_U (Q,R)
               frac(abs(partial w)^2,abs(w)^2) dif A_0 (R).
$
In particular $w$ is nonconstant. Apply the
area formula and the first inequality of (7)
on page seven of the #gc, with upper bound
$2e^(C L)$ on the diameter of the image.
For $U$ use the same inner exhaustion and
pass to the increasing limit in the sum over
fibers. The last integral is bounded by
$
     integral_(w(Z)) log frac(2e^(C L),abs(t-w(Q)))
                               frac(dif A_0 (t),abs(t)^2) .
$
In this step, including points of the fiber
outside $Z$ in the sum only increases the bound.

#pagebreak()
= Size of the obstruction

Let $a$ be the integral on the left of (10).
Since $abs(t)>=e^(-Delta)$ there, the last
integral on page thirteen is at most
$
                         C Delta a+C sqrt(a) .
$
Indeed after removing a term bounded by
$C Delta$, it suffices to consider the positive
part of $log(e^(-Delta)/abs(t-w(Q)))$.
Its square has bounded integral for the
measure in (10), by bounding the density by
$e^(2Delta)$ on a disk of radius $e^(-Delta)$
and scaling. Apply Cauchy-Schwarz. This proves
(10), using $Delta>=1$ and $phi_0/p<=1$.

In the regime of page ten use $a_1=a_2=T/2$.
Then $phi_0>=(T/(2 Delta))^(2p)$.
At fixed $p>=2$, (6) holds for large $n$,
so (9) is required on a set covering at least
inverse polynomial logarithmic area in both
coordinates. We can instead take
$
       p=frac(log M,4 log(2 Delta/T))
$
for large $n$, since transfers require
$Delta>=T$. Now $phi_0>=M^(-1/2)$, the areas
cost at most $exp(O(n^alpha))$ in reciprocal,
and the error in the ratio in (9) is
$O(sqrt(log(n)/n^alpha))$.

Thus even a differential exclusion of such
regions for enough pairs would suffice in
(2), without an estimate on all pair exit
probabilities. The argument gives necessary
conditions. We have no general bound on the
number of pairs meeting them in a common
component through a physical start.
