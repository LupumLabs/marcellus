#set document(title: "Direct neighbors at a weak Coulomb contact")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ct = link("maxwell-contact-transfers.typ")[transfer graph]
#let td = link("maxwell-transfer-depth.typ")[depth comparison]
#let pa = link("maxwell-polar-area.typ")[polar curve]
#let tg = link("maxwell-transfer-graphs.typ")[large component examples]
#let sg = link("maxwell-sparse-gap.typ")[sparse gap estimate]
#let card = math.op("card")

= Keeping one marker

The #ct and its extension by the #td use
reachability in a directed graph. We show that
*only direct outgoing edges matter*. We also
reduce the number of comparisons needed when the
strengths have no lower bound.

Take the four-column margin $n^(-A)$ including
infinity and the transfer threshold
$T=n^(2/3) log(n+2)$. Here $A$ is fixed. Two
consequences for the number of real equilibria
are as follows.

+ If all log strength depths are polynomially
  bounded, a total of $o(n^2)$ directed edges
  suffices for a subexponential count. In fact
  the sharper test on page three works after
  deleting any $o(n)$ labels from the graph.
+ Allow *arbitrary* log strength depths.
  It suffices that every vertex of depth below
  $100 T n^c$ have outdegree $o(n/(log^10 n))$
  for an absolute $c$. The test can even ignore
  very deep receivers, as specified on page four.

The graphs in these claims use two different
switch allowances. The conclusions hold for
all roots off the sites, including singular
ones. The argument is on paper.

The change is to follow one distance all the
way to exit. Even if a much deeper contact
arrives, its label need never become a source.
A gap for the neighbors still enters an area
estimate, but its position does not determine
the number of steps.

#pagebreak()
= Data and edges

Take $n>=4$ distinct real sites $p_i$ in the unit
ball in three dimensions. Use
$
  ell=log(n+2), quad L>=ell, quad T>=C_0 L,
  quad D_i=-log abs(q_i)
$
with nonzero real or complex strengths normalized
by $abs(q_1)=max_i abs(q_i)=1$. Require each
matrix of four distinct columns among
$(1,p_i,norm(p_i)^2),(0,0,1)$ to have least
singular value at least $e^(-L)$. Count real
solutions of
$
        sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0,
                         quad x!=p_i quad (1<=i<=n).
$
Take the exact graph test (1) to (3) on page
three of the #ct. To specify all parameters, put
$
 S={i:D_i<10T}, quad h=max(L,max_(i in S) D_i), \
 K_*=n^(2/3)L, quad B(t)=frac(K_*+t,1+log(1+t/K_*)) .
$
Delete a subset $cal(D)$ of the remaining labels,
put $f=card cal(D)$ and use
$V={1,...,n} without (S union cal(D))$ as vertices.
Use the same cyclic order throughout. In the
switch test (2) there use
$
                          C_2 J B(h)                           quad (1)
$
with $J$ specified in each theorem. Thus $j arrow.r i$
requires a fit at a contact of $i,j$ and possibly
a third label. The new column $i$ cannot enter
the fitting span. As there, $C_0,C_1,C_2$ are
sufficiently large absolute constants in the
geometric and sign tests.

All graph tests may drop the switch restriction
at the expense of possibly adding edges.
With the same allowance, deleting vertices gives
the induced graph, since neither the fitting
sum nor the possible third labels change.

#pagebreak()
= When the depths are bounded

For the first estimate allow arbitrary deletions.
Set
$
    D=max({T} union {D_i:i in V}), quad J=1+log(D/T).
$
Let $b$ bound the number of outgoing neighbors
of each vertex in $V$. Use
$
 A(m)=sum_(r=0)^(min(n,floor(m))) binom(n,r).
$

*Theorem 1.* For absolute constants, the count
is at most
$
        (1+T) exp(C(L+J)) A(C(J B(T)+b+f)).                   quad (2)
$
In particular take $L=O(ell)$, $T=n^(2/3) ell$
and polynomially bounded depths. Then
$J=O(ell)$ and $J B(T)=O(n^(2/3)ell^2)$.
For $b+f=o(n)$ the binomial sum costs $exp(o(n))$.

If the original graph has $m$ edges, remove all
vertices of outdegree above $sqrt(m)$. At most
$sqrt(m)$ are removed, and the remaining maximum
outdegree is at most $sqrt(m)$. The new $J$ can
only decrease. This proves the first edge-count
criterion on page one. A directed cycle or a
bounded-degree expander satisfies this
condition. The #tg force many edges, but prescribing
a sparse list alone cannot obstruct this criterion.

In particular the estimate does not charge
edges out of neighbors unless a neighbor serves
as first marker on a different history. The indegree
of a label can be arbitrary.

#pagebreak()
= Arbitrary depths

Take $R_0>=100T$ and delete any weak labels with
$D_i<=R_0$. Use a sufficiently large absolute
integer $c$ and an integer $0<=b<=n$. Put
$
 J=1+log(n R_0/T), quad R_*=R_0 n^(c(b+3)).
$

*Theorem 2.* For each $j in V$ with $D_j<n^c R_0$
assume at most $b$ outgoing neighbors $i$ satisfy
$D_i<R_*$. Put
$
 d=1+b+f, quad B=K_*+T+d ell+log R_0, \
                 E=(B+L sqrt(n ell B))ell^2 .
$
Then the count is at most
$
                            exp(C J E).                        quad (3)
$
There is no condition on outgoing edges from
vertices with $D_j>=n^c R_0$. The cutoff for
receivers is much higher but still independent
of the largest depth.

For $L=O(ell)$ and $T=n^(2/3) ell$, one can
take any $R_0>=100T$ bounded by a fixed power
of $n$. Then $d=o(n/ell^10)$ suffices for a
subexponential bound. Indeed $J=O(ell)$ and
$B=o(n/ell^9)$ give both $B ell^3=o(n)$
and $ell^4 sqrt(n ell B)=o(n)$.

The choice $R_0=100T$ with no deletions gives
the second criterion on page one. More generally
the freedom to increase $R_0$ can be used to
remove high-degree sources. It then also admits
further potential sources into the test.
The parameters of each application, including
the proposed $b$, are fixed before constructing
its graph.

#pagebreak()
= A crossing and a fixed distance

Use the #pa with the notation of the #td. Thus
$
 b_i=p_i-p_1, quad u=z dot z, quad
   G_i=1-2b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 s_i=-log abs(G_i), quad C_i=(z-u b_i,z times b_i), \
          W_i=q_i C_i/v_i^3, quad H=sum_i W_i .
$
Work on the normalized polar curve through all
physical starts. On $norm(H)<=2$,
$
       -C L<=s_i<=D_i+C L, quad norm(z)<=e^(C L).
$
At most three depths $s_i$ exceed $C' L$.
Every $s_i$ is harmonic on the curve, including
at the lifts over singular points.

For $F>=T$ take a regular level
$e^(-F-1)<r<e^(-F)$ and write $Omega={norm(H)<r}$.
The boundary flux estimate (4) on page five of
the #td gives mass at most $(1+F)e^(C L)$
per packet of open half-planes. It dominates
the sum of the harmonic measures from one
marked point per physical start.

We use this implication on $overline(Omega)$
from page six of the #td. If $j,i in V$ are
distinct and
$
            s_j>=T, quad s_i>=T, quad norm(W_i)<=e^(-2T),
                                                                  quad (4)
$
then $j arrow.r i$, provided the switch count
on $S$ is at most half of (1). In particular
$s_i=T$ suffices for the last bound on $W_i$.

We will apply (4) always with *one* $j$ after
launching at $s_j>=2T$. Hence we can freely
allow all the outgoing neighbors of this $j$
to be deep. Their own outgoing edges play no
role in (4).

#pagebreak()
= Proof of Theorem 1

Use $F=T$ and the preliminary comparison on
page eleven of the #ct. On a positive history
that has yet to exit we are now at some
$s_j>=2T$ on $V$. This also covers skipping the
preliminary step at a deep start. With any one
such $j$, take $Z$ to consist of

+ the at most three labels in $V$ with $s_i>=T$
  at this launch,
+ all outgoing neighbors of $j$ in the graph.

Then $card Z<=b+3$. Throughout the later steps
take $I=V without Z$ and *use $x=s_j$*. At a
start with $x=x_0>=2T$, $s_i<T$ for $i in I$,
compare as on page twelve there on the component
containing the start in
$
       Omega inter {x_0/2<x<2x_0, s_i<T quad (i in I)} .
$
In the subharmonic test keep
$(1+U_0+8(x/x_0-1))_+ /11$. Here $U_0$ is
the same sum of normalized log cyclic products
on $S,I$ as in that comparison. Its upper bound
is two, it is nonnegative at launch, and on
the positive test the relative switch costs
are at most $C B(h)$ and $C B(T)$, respectively.

The test vanishes at $x=x_0/2$. It cannot be
positive at any $s_i=T$ on $I$ by (4), since
$x>=T$ and $Z$ contains the neighbors of $j$.
The switch budget holds by induction as there,
since $s_j<=D+C L$ permits at most $C J$ doublings.
Thus on the positive boundary we exit or restart
with the same $j,Z$ and twice the depth.

#pagebreak()
= Recalling the comparison with inactive labels

At termination in Theorem 1 the word of signs
has at most $C(J B(T)+b+f)$ switches on the
concatenation of $S$ and the weak list. Indeed
relative switch counts add, restriction cannot
increase them, and inserting a vertex adds at
most two. Here $B(h)<=10 B(T)$. The common
list and backward comparison on pages ten
and thirteen of the #ct give exit probability
at least $exp(-C J)$ in at most
$n^C A(C(J B(T)+b+f))$ packets. The flux bound
on page five proves (2). With $V$ empty the
preliminary step alone works.

For Theorem 2 use the local comparison on
pages seven to seventeen of the #td. Recall
its parts, with the same notation for sets.
At a scale $R>=100T$ keep the labels
$
      P={i:D_i<n^c R}=S union I union J',
$
a disjoint union. Here $I subset.eq V$ is
monitored up to a wall $a$ of $T$ or $2T$.
The set $J'$ plays the role of $J$ in (6)
there. We need $card J'<=4d$ and $s_i<=2R$
there. For the inactive labels outside $P$
allow up to one omission $o$, testing the
remaining list $N$. Write
$
      lambda=sum_(i in N) (s_i+C_5 L), quad
                  y_j=s_j-lambda/M
$
as in (7) there. Each summand of $lambda$ is
positive on the actual region. The polynomial
$M=n^C$ is the one chosen on page seventeen
there. One needs $F>=n^c R$ and takes $c$
after all the local powers in that proof.
In particular the local comparison imposes
no graph hypothesis.

#pagebreak()
= Launch and output bounds

Here are the conclusions we need on each
compact step, the closure of the component
through the launch in $Omega$ with the stated
strict inequalities. At a preliminary step
impose only $s_i<2T$ on $I$. Require
$s_i<=C_(11) L$ on $N$ at launch. At a later
step specify $j in J'$, put $y_0=y_j$ at launch
and require $y_0>=1.8 T$. Impose
$
     s_i<T quad(i in I), quad y_j<m=(1+10^(-6))y_0 .
$
Use the extra block (7) in the #td just for
$J_0={j}$ in this second case. Thus the normalized
coordinates (6) and (7) there have norm at most
$1/100$ on the compact part, since $s_l<=2R$
on $J'$ and $y_j<=m$. In either case the step
has a continuous test in $[0,1]$, subharmonic
in its interior, of launch value at least
$exp(-C E_1)$ for
$
   B_1=K_*+T+d+log R, quad
        E_1=(B_1+L sqrt(n ell B_1))ell^2 .
$
On the positive test the relative words on
$S,I$ cost at most $C B(h), C B(T)$ switches.
For any input window on $N$ at launch, the
positive set uses at most $exp(C E_1)$ output
windows on $N$, common as in the comparison.
All these windows have angular half-width $pi/5$.

In addition, the first test gives
$lambda<=U_(*)/10$ with $U_(*)/M<=L/10$ as on
page seventeen there. The later test gives
$y_j>T$. These facts use respectively the
preliminary factor and (16) there. They hold
also on the positive part of the boundary.

#pagebreak()
= Selecting the second scale

Use $F=R_*$ and $P_0={i:D_i<n^c R_0}$.
Take the preliminary comparison with $R=R_0$,
$I=P_0 inter V$ and $J'=cal(D)$. At a real
start omit the one inactive label $o$ with
$s_o>C_(11)L$ if present, as on page eighteen
of the #td. The bound on $J'$ follows by
the deletion rule and $R_0>=100T$.
Take the input directions all positive.

On a positive history not exiting here, some
$j in P_0 inter V$ has $s_j=2T$. If already
$s_j>=2T$ there at the physical start, take
that point instead of the preliminary comparison.
In either case
$
        sum_(i in.not P_0, i!=o) (s_i+C_5 L)<=U_(*)/10            quad (5)
$
by page eight or the real bound at launch.
Choose one such $j$ for all remaining steps.

Let $Z subset.eq V$ consist of the following.

+ All $i in P_0 inter V$ with $s_i>=T$ at this
  first deep launch. These include $j$.
+ The omitted label if present.
+ All outgoing neighbors of $j$ with $D_i<R_*$.

Thus $card Z<=4+b$. A label outside $P_0$ is
eligible for $V$, since deletions have depth
at most $R_0$. For $l=1,...,b+2$, consider
$
                  (R_0 n^(c l),R_0 n^(c(l+1))) .
$
At most $b+1$ of them contain depths of labels
in $Z$, since the first group lies below all
these intervals. Take $R$ the left endpoint
of any empty one for this set. We have
$n^c R<=R_*=F$.

#pagebreak()
= A single active marker

Fix this $R$ and the corresponding $P$ on page
seven, which contains $P_0$. Use
$
   J'=P inter (Z union cal(D)), quad
                      I=P inter (V without Z) .
$
We have $card J'<=4d$ and $D_i<=R$ there,
hence $s_i<=2R$ by page five. This includes
the endpoint cases of the open gap since the
retention inequality is strict. Keep omitting
$o$ exactly if present and outside $P$.

At the deep launch $s_i<T$ for $i in I$.
Indeed the old labels satisfy the bound by the
choice of $Z$. For a new label $i in I$ we have
$i!=o$, $s_i<=U_(*)/10$ by (5), $D_i>=n^c R_0$.
Thus $norm(W_i)<=e^(-2T)$ by the explicit field
and $U_(*)=O(n L)$, increasing $c$ as on page
twenty of the #td. If $s_i>=T$ then (4)
would put $i$ among the outgoing neighbors
in $Z$, since $D_i<n^c R<=R_*$. The switch
condition is checked below.

For this fixed $N$, (5) gives
$y_j>=2T-U_(*)/(10 M)>=1.8T$ at launch.
Use the later comparison on page eight.
Whenever its test is positive, $s_j>=y_j>T$.
Thus there cannot be $s_i=T$ on $I$, again
by (4). At the positive boundary we therefore
exit or have $y_j=m$ with $s_i<T$ throughout
$I$. In the latter case repeat with this same
$j,N,I,J'$ and the new value of $y_j$.

Crucially, $y_j<=s_j<=n^c R_0+C L$ throughout,
since $j in P_0$. Thus at most $C J$ steps
are possible, including the preliminary one.

#pagebreak()
= Cost of all histories

At each use of (4) the word on $S$ has at most
half the switches in (1). Indeed it starts
constant, and each step adds at most $C B(h)$
on the positive test. Up to a first putative
violation the preceding steps already give the
bound $C J$ on their number. Take $C_2$ large
enough after fixing the constants of the local
comparison. In particular no estimate for the
length of this history uses $b$ or $C_2$.

Throughout $B_1<=C B$ and $E_1<=C E$ by
$R<=R_*$. From one incoming window, specifying
a sector for each $G_i$ in the partition of
page twenty-two of the #td costs $n^C$ jointly,
by the linear sign bound in fixed dimension.
The sector and the window fix the incoming
root sign. At the outgoing point another such
sector list and the signs determine a new
window. On $S,I$ the relative switches cost
$exp(C (K_*+T)ell)$ choices. On $N$ use the
common list from page eight and on $J'$ and
the possible omitted label allow all signs
at cost $2^(4d+1)$. All choices of the initial
deep labels, $o$, $j$ and gap index together
cost only $n^C$. The remaining choice of
neighbors is determined by these data.

Iterating gives a common list of $exp(C J E)$
windows. As on page twenty-three of the #td,
extend continuous data between zero and one
from the field boundary harmonically, taking
one on these windows and zero outside their
open packets. Backward comparison with the step
tests gives value at least $exp(-C J E)$ at
each start. Indeed each step loses at most
its reciprocal launch bound by the maximum
principle. The boundary flux on page five
now proves (3), since $log(1+F)<=C B$.

#pagebreak()
= Many early sources would be necessary

For instance fix $epsilon>0$, $L=A ell$,
$T=n^(2/3) ell$. Suppose the count is at least
$exp(epsilon n)$ for arbitrarily large $n$.
For any fixed $a>=1$ and all sufficiently large
such $n$ form the graph without deletion, with
$
      R_0=100 T n^a, quad J=1+log(n R_0/T) .
$
For some $delta>0$ depending on $A,a,epsilon$,
there must be a source of depth below $n^c R_0$
with more than
$
               b=floor(delta n/ell^10)
$
outgoing neighbors of depth below
$R_0 n^(c(b+3))$. Even after deleting up to $b$
vertices of depth at most $R_0$ this assertion
still holds on the remaining graph. Indeed
with $f<=b$ the logarithm in (3) is at most
$
        C_(A,a) (delta+sqrt(delta)+o(1)) n .
$
Choose $delta$ small enough. This gives a
condition on the locations and geometry of
receivers in addition to the distribution
of strengths in the #sg.

At polynomially bounded depths the conclusion
of Theorem 1 is stronger. One needs at least
$eta n^2$ edges at its allowance, for a constant
depending also on the depth power. Otherwise
deleting above the square-root cutoff on page
three and using
$log A(u)<=u log(e n/u)$ for $1<=u<=n/2$
contradicts (2) for $eta$ sufficiently small.

Neither conclusion excludes dense outgoing
lists. They isolate a remaining case for this
method. The comparisons use the given strengths
throughout.
