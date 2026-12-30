#set document(title: "Omitting both charges at a Coulomb transfer")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ct = link("maxwell-contact-transfers.typ")[contact graph]
#let ann = link("maxwell-annulus.typ")[ordering argument]
#let pa = link("maxwell-polar-area.typ")[polar curve]
#let pe = link("maxwell-pair-escape.typ")[trapped pair argument]
#let pw = link("maxwell-pair-windings.typ")[pair winding estimate]
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let ii = math.upright("i")
#let card = math.op("card")
#let dist = math.op("dist")
#let sp = math.op("span")
#let arg = math.op("arg")
#let pr = math.op("Pr")
#let EE = math.bb("E")

= Omitting both charges at a transfer

Take signed point charges in three dimensions.
Assume inverse polynomial site margins and
polynomial bounds on the logarithmic strength
depths. If there are exponentially many real
equilibria, quadratically many pairs of weak
charges must pass a test on the conics of
simultaneous contacts.

The #ct and the #pe allow an arbitrary
contribution from the first member of each
pair. We show that one can *omit both members*.
At a two-site contact the remaining field must
be small in every component. A third contact
still permits one free column. The potentials
must also agree to high precision with a single
physical value across the whole set of pairs.

*Mechanism.* During a transfer the second
squared distance has just become small. If the
first charge still makes a significant contribution,
its log distance is near the limit imposed by
its strength. Hence the first distance is
unlikely to lose the contact while both are
small. On the other hand, the logarithm of
the second distance is harmonic too. Its
expectation then requires a chance to gain
a *much deeper* second contact. Continue with
that label. The increase is by a power of the
site count, so there are only boundedly many
such changes of label.

We use the #pw to pay for the changes. We
also control the number of switches in the
signs throughout each of the pair motions.
The proofs are on paper.

#pagebreak()
= The parameters

Take $n$ sites $p_l$ in the real unit ball.
For fixed $A>=1$ put
$
       L=A log(n+2), quad D=(n+2)^A .
$
Require least singular value at least $e^(-L)$
for each four distinct columns from
$
             (1,p_l,norm(p_l)^2), quad (0,0,1).
$
Use nonzero real or complex charges normalized by
$
    abs(q_1)=max_l abs(q_l)=1, quad D_l=-log abs(q_l)<=D .
$
Count the distinct real off-site solutions of
$
           sum_l q_l frac(x-p_l,norm(x-p_l)^3)=0 .          quad (1)
$
Write $N$ for their number. Use the following
value attached to each solution,
$
          w(x)=lr((sum_l frac(q_l,norm(x-p_l))))^2 .
$
This is a square, also for complex charges.

Fix the exponents
$
  2/3<beta<1, quad 0<rho<beta, \
         0<alpha<min(beta/8,beta-2/3) ,
$
and put
$
       T=n^beta, quad R=n^rho, quad M=exp(n^alpha), \
       S={l:D_l<10T}, quad W={l:D_l>=10T}.
$
Take $n$ sufficiently large in terms of the fixed
parameters. Upper constants $C$ and positive lower
constants $c$ can depend on them. They can change
from estimate to estimate.

#pagebreak()
= A graph at one potential

Use bilinear products and Hermitian norms. Write
$
 b_l=p_l-p_1, quad z in CC^3, quad u=z dot z, \
 G_l=1-2b_l dot z+norm(b_l)^2 u, quad
                C_l=(z-u b_l,z times b_l).
$
For an index set $E$ with roots $v_l^2=G_l!=0$,
$v_1=1$ when present, put
$
 H_E=sum_(l in E) frac(q_l C_l,v_l^3), quad
 B_E=u lr((sum_(l in E) frac(q_l,v_l)))^2 .
$
Use the cyclic order specified below on the labels
and its restriction to any sublist. Count the
switches of
$
     epsilon_l=frac(v_l,sqrt(abs(G_l)))
                   exp(-ii arg(G_l)/2), quad 0<=arg(G_l)<2pi
$
around the corresponding cycle. Here $ii^2=-1$.

For $w in CC$ put an undirected graph on $W$.
For a pair $i,j$ allow either $I={i,j}$ or
$I={i,j,k}$ with any $k!=1,i,j$. Put $E=S without I$.
Require some $z$ with
$
 norm(z)<=e^(C_1 L), quad G_l=0 quad (l in I), \
            abs(G_l)>=e^(-T/50) quad (l in.not I).           quad (2)
$
On $E$ allow at most $C_1 n^beta$ switches.
Join the pair when some such choice gives
$
 abs(B_E-w)<=e^(-T/500), \
 dist(H_E,sp_CC {C_l:l in I without {i,j}})
                                      <=e^(-R/2).             quad (3)
$
Use zero for the empty span. Take $C_1$ sufficiently
large in terms of the fixed parameters.

#pagebreak()
= The count

Let $1<=b<=n$ be an integer and set
$
  m=ceil(C_2 (n^beta+b)), quad
       A(m)=sum_(l=0)^(min(m,n)) binom(n,l).
$
Here $C_2$ is sufficiently large. For the static graph
(2), (3) there is no need to choose any polar rows.
It uses a single order fixed from the site positions.

*Theorem 1.* The number of solutions $x$ in (1)
for which the graph at $w(x)$ has fewer than
$b^2$ edges is at most
$
                          n^C A(m) .                         quad (4)
$
In particular if every graph at a physical value
has $o(n^2)$ edges, uniformly over the values,
then $N<=exp(o(n))$. Indeed take $b$ just larger
than the square root of the maximum edge count.
For $m=o(n)$, $log A(m)<=m log(frac(e n,m))=o(n)$.

For fixed $epsilon>0$ if $N>=exp(epsilon n)$,
take $b=floor(delta n)$ with $delta>0$ small
in terms of $epsilon$ and the fixed parameters.
At all but $exp(epsilon n/2)$ solutions the
graph then has at least $b^2$ edges. In particular
one choice of $w$ must work for all these edges
at a given solution. The exterior signs used at
different edges are allowed to differ.

For example one can take $beta=9/10$, $rho=4/5$
and $alpha=1/10$. For $O(n^(9/5))$ edges at
each physical value (4) gives $exp(O(n^(9/10) log n))$.
No lower bound on the nonzero Hessian singular
values appears in the estimate.

#pagebreak()
= The curve and the level

Use the #pa at the given charges, with
$v_l^2=G_l!=0$, $v_1=1$ for the full list.
Write $H,B$ for the full expressions on
page three. Use the normalized curve $Y$ of
two fixed rows of $H$ supplied there. Choose
one start $P$ over each real solution using
$
 z=frac(x-p_1,norm(x-p_1)^2), quad
                v_l=frac(norm(x-p_l),norm(x-p_1)).
$
Thus $H(P)=0$, $B(P)=w(x)$.

Take $1<r<2$ as in the #gc. On the curve in
$norm(H)<r$ write $g$ for the sum of positive
Green functions from all the starts.
For $F>=10D+100T$ use either one of
$
            V={g>F}, quad V={norm(H)<r e^(-F)}
$
with a regular level. Both have compact closure,
smooth boundary and $norm(H)<=2 e^(-F)$ on
the closure. In $V$ run Brownian motion for
a smooth conformal metric on $Y$ until exit.
The exit time is finite almost surely.

A packet gives one open half-plane through
zero for each $v_l$. By (5) of the #gc,
$
   sum_P pr_P ["exit in the packet"] <=(1+F)e^(C L).          quad (5)
$
This is a single curve and the same domain
for every start. With
$s_l=-log abs(G_l)$ the bounds of the #pa give
$
 norm(z)+max_l abs(G_l)<=e^(C L), \
         -C L<=s_l<=D_l+C L<=2D .                            quad (6)
$
All the $s_l$ are harmonic and bounded on the
closure. In particular we may stop them at any
time up to exit.

#pagebreak()
= Trapped contacts at the original strengths

For $j,i in W$, $j!=i$, use the following
test at $Q in V$ with the actual roots there.
Require
$
  x_0=s_j (Q)>=5T/4, quad s_i (Q)=T, \
                       D_j-3 x_0/2>=R .                      quad (7)
$
Starting from $Q$, stop on exit from
$
                V inter {s_j>T/2, s_i>T/2}.                  quad (8)
$
Call the point trapped if the probability
of reaching $partial V$ at this stop, including
ties, is at most $1/M$.

For one start $P$ use a graph on $W$ in which
an unordered pair can qualify in either order.
It must admit a stopping rule from $P$ with
probability at least $n^(-C_3)$ of stopping at
a trapped point satisfying (7), with
$
            abs(B(Q)-B(P))<=e^(-F/2).                        quad (9)
$
On this event require at every point up to that
stop at most $C_3 n^beta$ switches on $S$ and
$C_3(n^beta+b)$ on the concatenation of $S,W$
in their respective orders. Here $C_3$ is
sufficiently large and $C_1,C_2$ may be taken
large after $C_3$. In particular the motion
stays in one component of $V$.

*Theorem 2.* At most
$
                   (1+F)n^C A(m)                             quad (10)
$
starts have fewer than $b^2$ edges in this graph.
Each edge in it is also an edge in (2), (3) at
$w=B(P)$. Using a regular $F$ within one unit
above its lower bound proves Theorem 1.

#pagebreak()
= The potential along a motion

With
$
 a=sum_l frac(q_l,v_l^3), quad Z=sum_l frac(q_l b_l,v_l^3), \
        U=sum_l frac(q_l,v_l), quad H=(H_1,H_2)
$
we have $H_1=a z-u Z$ and $H_2=z times Z$.
There is a global differential identity
$
        dif B=2 U (H_1-2 z times H_2) dot dif z .             quad (11)
$
Indeed write $d=sum_l q_l norm(b_l)^2/v_l^3$.
Then $U=a-2 z dot Z+d u$ and
$dif U=(Z-d z) dot dif z$. Differentiate
$B=u U^2$ and use
$z times (z times Z)=(z dot Z) z-u Z$.
This includes $u=0$.

By (6) one has $abs(U)<=e^(C L)$, since
$abs(q_l/v_l)=exp(-D_l+s_l/2)$. In particular
for any start
$
 pr_P [sup abs(B-B(P))>e^(-F/2)]<=e^(-F/2),                  quad (12)
$
using the entire motion up to exit. In fact the
expected quadratic variations of the complex
coordinates of $z$ are at most $e^(C L)$
by the martingale square identities and (6).
Here each variation adds those of the real and
imaginary parts. The expected quadratic variation
of $B$ is therefore at most $e^(-2F+C L)$ by
(11) and the field bound. Apply the second
moment maximal inequality and use $F>=10D$.

Consequently we can test a whole stopping rule
against *one* fixed potential, even if its
length is not bounded deterministically.

#pagebreak()
= Moving to exact contacts

Take a point satisfying (7), (9) and the switch
requirements on page six. As on pages seven and
eight of the #ct take $I={i,j}$ if every other
$s_l<=T/100$, and add $k$ with $s_k>T/100$
otherwise. At most three $s_l$ exceed $C L$,
so there is at most one such $k$. Also any two
or three columns $C_l$ at these contacts have
least singular value at least $e^(-C L)$.

The two terms in $H$ at $j,i$ have norm at
most $e^(-R+C L)$, by (7) and $D_i>=10T$.
All other terms from $W$ outside $I$ together
cost at most $e^(-9T)$. Thus for $E=S without I$,
$
 dist(H_E,sp_CC {C_l:l in I without {i,j}})
                                   <= e^(-R+C L) .
$
If present, the coefficient at $k$ has modulus
at most $e^(C L)$ by the column bound and the
bounds outside $I$. For $B$ both the pair and
any third label cost little in $U$, since
$
                abs(q_l/v_l)<=e^(C L) abs(G_l)
                                     quad (l in I)
$
by the same coefficient bound. Hence
$abs(B_E-B)<=e^(-T/100+C L)$.

Move to (2) by page eight of the #ct. The
displacement is at most $e^(-T+C L)$ in the
pair case, $e^(-T/100+C L)$ in the triple case.
The proof there uses a right inverse for the
two or three squared distances and contraction
for their common quadratic remainders. Continue
the roots on $E$ along the segment.

#pagebreak()
= Errors and the cyclic order

In the pair case all exterior $abs(G_l)$ stay
at least $e^(-T/100)/2$. In the triple case
they stay at least $e^(-C L)$. On the segment
the first derivatives of $H_E,B_E$ are thus
bounded by $e^(C L+T/20)$ in the first case,
$e^(C L)$ in the second, directly by their
formulas. Keep the possible coefficient of $C_k$
fixed while moving the column. Since $R=o(T)$
these estimates give (3), using (9).
There are at most $C n^(2/3)$ additional switches
on $E$ by page eight of the #ct, since each
root rotates by less than $1/100$. This proves
the graph inclusion with $C_1$ sufficiently large.

We now specify the order used throughout.
As on page five of the #ct use at most
$C n^(2/3)$ crossings of any threshold of
$abs(G_l)$ or $arg(G_l)$. Add to the ranges
the following tests on a real site, for all
choices of the auxiliary constants.

In (12) of the #pw each ordinary label gives
two roots of $t A_l (t)$ in a conic coordinate
$t$. Order the roots lexicographically by real
and imaginary parts. Test either specified root
for membership in any axis-parallel square,
using a fixed half-open convention. Omit
undefined labels from a range.

These tests are semialgebraic of bounded format
in the three real site coordinates. Indeed the
inverted sites are rational in the sites, and
one may quantify over the two complex roots of
the displayed quadratic and order them. Use
real quantifier elimination in fixed format.
The pair and frame are parameters. Thus any
$l$ tests induce $O(l^3)$ patterns by the
polynomial sign bound, and the #ann gives
the stated crossing count simultaneously.

#pagebreak()
= The signs during a pair motion

Call the portion up to the stop in (8) a pair
motion. Start at $s_j>=5T/4$, $s_i=T$, without
the last inequality of (7).

*Lemma.* Except for probability at most $M^(-3)$,
at every point of this motion the sign word
relative to its beginning has at most
$
                     C n^(2/3) L^2 log M                     quad (13)
$
switches, also on any sublist.

Use (22) of the #pw with exceptional exponent
three. Indeed $T/2>K=C ceil(C' log M)^8 L$
and $norm(H)<=e^(-D-20K)$ throughout. Its
proof bounds the number of visited occupied
squares of the subdivision in $t$ by $C L^2 log M$
with the stated exception. The estimate works
up to the stop in (8). All comparisons use
bounded martingales or their stopped variations,
and the trials in the plane can continue beyond
the stop on an enlarged probability space.

Equivalently exhaust the open region by compact
smooth pieces. To include a final touch of the
boundary of an enlarged square at the stopping
time, take open enlargements by factor ten
and use the estimate for closed enlargements
on the exhaustion. A visit to an open enlargement
at the final time is already seen before exit.
Use the same subdivision at every stage.

Split only visited occupied squares down to the
specified last scale. Each last-scale square
contains at most one assigned point by separation.
Set aside $1,i,j$ and the labels with a point
in a visited last-scale square. There are at
most $C L^2 log M$ such labels.

#pagebreak()
= Comparing two labels

Give each remaining label the two unvisited
leaves assigned to its roots, in the order on
page nine. At any time let $v_l^0$ be the root
at the beginning of the pair motion. For all
labels with a fixed pair of leaves the arguments
of $v_l/v_l^0$ differ from one common angle by
less than $0.6$ radians modulo $2pi$.

Indeed replace each factor $t-a'$ in the
numerator of (12) of the #pw by $t-a$ for the
center $a$ of the leaf. The factor removed is
$
                         1+frac(a-a',t-a)
$
with the fraction of modulus below $1/4$
on the path, by the enlargement convention.
Use its square root near one. Each such factor
costs at most $arcsin(1/4)$ in the argument
of the ratio of roots between the beginning
and the current point. The correction $G_l/A_l$
in (11) there costs less than $1/100$ by the
last scale $e^(-C L)$ and $s_i,s_j>=T/2$.
The leading constant cancels, and the two
center factors and the denominator $t$ use
the same continued root ratios for all these
labels. This proves the angle estimate.

Discard the cyclic edges incident to exceptional
labels and those changing either leaf. These
cost (13) by the square tests, since there are
$O(L^2 log M)$ leaves. Discard also edges on
which the half arguments of $G_l$ at the
beginning or at the current point differ by
more than $1/4$. These cost $O(n^(2/3))$ by
the angle variation in (5) of the #ct.
A remaining relative switch would give angular
distance at least $pi-1/2>1.2$ for the two
ratios, which is impossible. This proves (13).

#pagebreak()
= Gaining depth

Write $x=s_j$, $y=s_i$. Suppose we are trapped
at $Q$ with $x=x_0>=5T/4$, $y=T$ but
$
                          D_j-3 x_0/2<R .                     quad (14)
$
Then the pair motion has probability at least
$T/(10D)$ of ending inside $V$ with
$
                  x=T/2, quad y>=frac(x_0 T,16 R),             quad (15)
$
while satisfying (13) at all times.

Indeed $abs(q_j/v_j^3)<=e^(C L)$ throughout
the motion, as on page eight, using the at
most three deep columns. Thus $x<=x_0+R$ by
(14) for large $n$. Let $E$ be the event of
stopping inside $V$ at $x=T/2$, including a
tie of the two lower walls. By optional stopping
at the end of the motion,
$
 x_0=EE x<=x_0+R-(x_0+R-T/2) pr(E), \
                         pr(E)<=2R/x_0 .
$
At every other interior stop $y=T/2$. Hence
$
 EE[y; E]>=T-T/2-2D/M ,
$
by $EE y=T$ and the trapping hypothesis.
The contribution on $E$ below the second
threshold in (15) is at most $T/8$ by the
probability bound. Since $y<=2D$, the remaining
probability is at least $(3T/8-2D/M)/(2D)$.
Remove at most $M^(-3)$ for (13). This gives
the claim.

Thus when the first label could still contribute
to the balance, we can replace it by the second
at a depth larger by a factor $T/(16 R)$.
The small probability paid for this replacement
is only inverse polynomial.

#pagebreak()
= Choosing a marker

We prove Theorem 2. Fix a start $P$ at which
the graph on page six has fewer than $b^2$
edges. Delete its set $Z$ of vertices of degree
at least $b$. Thus $card(Z)<=2b$. Keep the
same graph and the same deletion throughout
the rule from $P$.

Use the comparisons on page five of the #pe,
recalled here for clarity. At the launch point
of each step rotate every root by a unit phase
$gamma_l$ so it starts positive. For a cyclic
list $I$ let
$
 u_I=sum_(l arrow.r k) log abs(lr((1+frac(gamma_l v_l,gamma_k v_k)))/2),
 quad U=frac(u_S+u_I,C T).
$
Here the sum is over consecutive labels on
$I$ and is zero for the empty list. Use
$I subset.eq W$ with $s_l<=2T$ on $I$.
Then $U$ is subharmonic, initially nonnegative
and at most two for a fixed large $C$, by
pages five and six of the #ct. Where $U>=-9$,
the relative switches on each list are at most
$
   C' frac(n^(2/3)L+T,1+log(1+T/(n^(2/3)L)))<=C'' frac(T,log n) .    quad (16)
$
Indeed $s_l<=10T+C L$ on $S$, and each summand
$u_S,u_I$ has upper bound $O(T)$. Use the cited
argument with depth parameter $10T$ on both lists,
with constants enlarged to cover $-9 C T$.

Initially take $I=W without Z$. Select any
$j in I$ with $s_j>=2T$ immediately if possible.
Otherwise stop in $V$ at the first $s_j=2T$ on
$I$, at exit or when $w=(1+U)_+ /3$ first
vanishes. Only a positive stop is a success.
It gives either an exit or a marker $j$.

#pagebreak()
= Keeping or changing the marker

From a marker $j in W without Z$ with $s_j>=2T$
fix a new list $I$ by removing from $W$

+ the set $Z$,
+ all neighbors of $j$ in the graph,
+ all labels with $s_l>=T$ at this launch,
  including $j$.

The last set has size at most three. Write
$x=s_j$, and $a>=2T$ for its value at the
start of a step. As on page six of the #pe,
stop on the region and test
$
      a/2<x<2a, quad s_l<T quad (l in I), \
          w=frac(1,11)(1+U+8(x/a-1))_+ .
$
Stop at the first boundary including $partial V$
or at the first zero of the test. Require a
positive stop, so throughout $x>5a/8>=5T/4$
and $U>=-9$. In both this and the initial rule
$w$ is continuous, subharmonic before the stop,
at most one and initially at least $1/11$.
Hence a positive stop has probability at least
$1/11$. At any tie take exit first, then a
new contact, breaking ties by label order.

At $x=2a$ without either of these outcomes
repeat the step with the same $j,I$, doubling
$a$ and resetting the phases. At a new contact
$s_i=T$ on $I$ call the point $Q$. Terminate
there if it is not trapped or if it satisfies
(7). Otherwise use the pair motion on page
twelve, requiring success there. Take $i$ as
the new marker at the resulting point (15)
and choose a new list as above. In particular
$i$ is outside $Z$.

#pagebreak()
= The cost of the rule

The initial selection is used only once.
Every successful change of marker multiplies
the depth at launch by at least
$
                frac(5T,128 R)>=n^((beta-rho)/2)
$
for large $n$, by (15) and $x_0>5a/8$.
Depths are at most $2D$. Thus the number of
changes is bounded by a constant. Each marker
uses at most $C log n$ steps by doubling.

The probability of success through termination
at exit or one of the two kinds of $Q$ is
therefore at least $n^(-C_4)$. This follows
by conditioning at each stop, using $1/11$
for ordinary steps and $T/(10D)$ for the
bounded number of changes. One may induct
backwards with these two bounds on the numbers
of remaining steps, counting early termination
as success. The exponent $C_4$ is independent
of the graph and $C_3$.

Throughout such a success the switch count on
$S$ is at most $C T$. Indeed the initial signs
are constant and relative counts add. Use (16)
and the bounded number of pair motions with
(13), since
$
                n^(2/3) L^2 log M=o(T).
$
The concatenation of $S,W$ costs at most
$m_0=ceil(C_5(T+b))$ switches. For the weak
list apply the same additions after restricting
to each fixed $I$. Reinsert the missing labels
at cost at most two each, once per list, since
the same restriction works through all its
doublings. Each time at most $3b+3$ are missing.
Joining the two cycles costs at most two.
Allow in these bounds one more pair motion
satisfying (13).

#pagebreak()
= Forcing an exit

Take $C_3$ larger than the switch constants and
$C_4+4$. By (12) the probability of violating
(9) anywhere is at most $e^(-F/2)$. For each
ordered pair the probability of successful
termination at a trapped $Q$ satisfying (7),
(9) is less than $n^(-C_3)$. Otherwise this
very stopping rule would witness the edge
on page six. We excluded every neighbor when
choosing $I$. The rule is a stopping rule
also on failure by stopping at the failed
test. All choices involve only fixed finite
lists, first hits and measurable tests at the
stops, including the exit probability in (8).

Summing over the ordered pairs, the probability
of reaching exit or a nontrapped $Q$ on success
is at least $n^(-C_4)/2$. From a nontrapped
point take one last pair motion. Its probability
of exiting at $partial V$ with (13) is at least
$1/M-M^(-3)$. Hence with probability at least
$
                        n^(-C_4)/(4M)
$
we exit $V$ with concatenated count at most $m_0$.

These exits are in a common list of at most
$n^C A(m_0)$ packets. Indeed use the initial
bit and the switching edges in the concatenated
cycle. The eight equal half-open sectors of
the $G_l$ give only $n^C$ sector lists by linear
sign tests in $(1,z,u)$. Together with the bits
they fix each root within angular radius $pi/16$
of a prescribed direction. Use open half-planes
centered at those directions. Thus (5) bounds
the number of starts under consideration by
$
                   (1+F)n^C M A(m_0).                        quad (17)
$

#pagebreak()
= Absorbing the last probability

Take $C_2$ large enough that $m>=4m_0$. If
$m>=n$, use all sign words with the same sector
test as on page sixteen. They give $n^C 2^n$
packets covering every exit. Thus (5) gives
(10) directly.

Otherwise $m_0<n/4$. For
$m_0<=l<floor(3m_0/2)$,
$
          frac(binom(n,l+1),binom(n,l))
                       =frac(n-l,l+1)>=3/2
$
for large $n$. Also
$A(m_0)<=(m_0+1) binom(n,m_0)$. As
$m_0>=n^beta$ and $log M=n^alpha$, the growth
up to $floor(3m_0/2)$ absorbs both $m_0+1$
and $M$. This turns (17) into (10), completing
the proof.

== Scope

The use of trapping here distinguishes two
ways of continuing a motion. A nontrapped
encounter costs a small exit probability only
once. At a trapped encounter either the first
charge is negligible too or we can promote the
receiver at an inverse polynomial cost. The
power gain in depth depends on the difference
$beta-rho$. The proof does not allow us to take
$R$ a constant multiple of $T$ at the same cost.

The conic test permits cancellations in the
exterior field, including backgrounds small
over large sets, and at triple contacts permits
a free column. There is no general sparsity
assertion here. The estimate leaves open the
unrestricted subexponential bound.
