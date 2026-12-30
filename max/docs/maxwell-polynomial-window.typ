#set document(title: "Polynomial depth windows for Coulomb transfers")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ct = link("maxwell-contact-transfers.typ")[contact test]
#let td = link("maxwell-transfer-depth.typ")[depth comparison]
#let fm = link("maxwell-fixed-marker.typ")[fixed marker estimate]
#let po = link("maxwell-pair-omission.typ")[potential comparison]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let card = math.op("card")
#let dist = math.op("dist")
#let sp = math.op("span")
#let ii = math.upright("i")

= Two polynomial cutoffs

Suppose $n$ real sites in three dimensions
have inverse polynomial margins on their
lifted columns. There is no lower bound on
the ratios of the charge magnitudes. We
prove that an exponential count of real
Coulomb equilibria requires many transfers
between charges *both* of whose logarithmic
depths are bounded by a fixed polynomial.

The #fm for arbitrary depths already gives
a polynomial cutoff for the source. Its
cutoff for the receiver grows exponentially
in the outdegree being tested. Here we also
allow arbitrary vertex deletions at a cost
per deletion, and require simultaneous
agreement of the potentials at one physical
value. We still allow the source to
contribute to the field at the contact.

The key is to charge for small distances to
the neighbors even when we retain them in
the model. They can then enter the area
estimate with no a priori bound on their
strength depths. One exceptional distance
at the physical start needs separate
treatment. Two choices of scale suffice
each time we choose a model.

These are conditional counts on paper. A
large graph need not give a large count.

#pagebreak()
= Sites and transfers

Fix $A>=1$. Put $ell=log(n+2)$, $L=A ell$.
Take $n$ sites $p_i$ in the real unit ball,
each four distinct columns among
$
             (1,p_i,norm(p_i)^2), quad (0,0,1)
$
of least singular value at least $e^(-L)$.
The middle block of the last column is zero.
Use real or complex charges with
$0<abs(q_i)<=abs(q_1)=1$. Write
$
  D_i=-log abs(q_i), quad n^(2/3) ell<=T<=n, \
  S={i:D_i<10T}, quad W={i:D_i>=10T}, \
  h=max(L,max_(i in S) D_i), quad K=n^(2/3) L, \
                B(t)=frac(K+t,1+log(1+t/K)).
$
Count distinct real solutions off the sites
and assign a value to each by
$
 sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0, quad
       w(x)=lr((sum_i frac(q_i,norm(x-p_i))))^2 .
$
Use complex coordinates $z$ with bilinear
products and Hermitian norms. Set
$
 b_i=p_i-p_1, quad u=z dot z, \
 G_i=1-2 b_i dot z+norm(b_i)^2 u, quad
                  C_i=(z-u b_i,z times b_i).
$
For a list $E$ with chosen roots $v_i^2=G_i!=0$
and $v_1=1$ when present use
$
    H_E=sum_(i in E) q_i C_i/v_i^3, quad
    B_E=u lr((sum_(i in E) q_i/v_i))^2.
$
The subscript distinguishes the squared
potential from the switch allowance $B(t)$.

#pagebreak()
= The graph at a value

Use sufficiently large fixed powers $a<b$
specified in the proof. At $w in CC$ use a
directed graph on $W$ with possible edges
$j arrow.r i$ only when
$
               j!=i, quad D_j<n^a, quad D_i<n^b .           quad (1)
$
Use (1) to (3) on page three of the #ct,
with switch allowance $C_2 ell B(h)$, and
one extra test. In detail take
$
  I_*={j,i} quad "or" quad I_*={j,i,k}, quad
  k!=1,i,j, quad E=S without I_* .
$
Require some $z$ and choices on $E$ with
$
  norm(z)<=e^(C_1 L), quad G_l=0 quad (l in I_*), \
     abs(G_l)>=e^(-T/50) quad (l in.not I_*), \
  dist(H_E,sp_CC {C_l:l in I_* without {i}})
      <= cases(e^(-T/2) & card I_*=2, e^(-T/200) & card I_*=3), \
                  abs(B_E-w)<=e^(-T/500) .                  quad (2)
$
The third label can be of any depth. Require
at most $C_2 ell B(h)$ switches on $E$ in
the cyclic order on page five of the #ct.
Use its restriction and the signs
$
        frac(v_l,sqrt(abs(G_l))) exp(-ii arg(G_l)/2),
                         quad 0<=arg(G_l)<2pi .
$
Take $C_1,C_2$ sufficiently large, with
$C_2$ last. Deleting vertices just takes
the induced graph. The order and other
labels in (2) stay available.

#pagebreak()
= Counting roots with sparse graphs

Fix integers $0<=f,r<=n$. Put
$
 d=1+f+r, quad B_1=K+T+d, \
               E_1=(B_1+L sqrt(n ell B_1))ell^2.
$
*Theorem.* Count the solutions at which the
graph at $w(x)$ admits deletion of at most
$f$ vertices leaving maximum outdegree at
most $r$. Their number, for large $n$, is
at most
$
                        exp(C ell E_1).                       quad (3)
$
The deletion may depend on $x$. Constants
and the lower threshold on $n$ can use $A$.
The powers $a,b$ can be chosen independently
of $f,r$. The result includes singular zeros.

For instance take $T=n^(2/3) ell$. Then
$
    C ell E_1<=C' ell^3 B_1+
                              C' ell^(9/2) sqrt(n B_1) .
$
Thus $f+r=o(n/ell^9)$ suffices for a
subexponential count. A uniform bound of
$o(n^2/ell^18)$ on the number of edges at
each physical value suffices too, by
deleting vertices of outdegree greater
than the square root of the edge count.
No sign or potential test is required if
one obtains sparsity even without them.

The size requirement on outdegrees is
stronger than in the version of the #fm
with a bound on *all* depths. The change
here is that even the number of labels
of depth greater than $n^b$ is unrestricted.

#pagebreak()
= The actual curve

Use page five of the #td, from the #pa.
On the normalized polar curve of the whole
list with all roots present put
$
  H=H_({1,...,n}), quad cal(B)=B_({1,...,n}), \
  s_i=-log abs(G_i), quad W_i=q_i C_i/v_i^3 .
$
For $F$ a sufficiently large fixed power
of $n$ use a regular level
$
 e^(-F-1)<rho<e^(-F), quad Omega={norm(H)<rho}.
$
Mark one point over each real solution, with
$z=(x-p_1)/norm(x-p_1)^2$ and $v_i>0$. It has
$H=0$ and $cal(B)=w(x)$. For a packet
$Pi$ specifying one open half-plane through
zero for each $v_i$ we have
$
               sum_P omega_P (Pi)<=(1+F)e^(C L),             quad (4)
$
where $omega_P$ is harmonic measure at exit
from $Omega$ from a mark $P$. The region has
compact closure and smooth boundary, and
through its closure
$
   norm(z)+max_i (norm(W_i)+abs(G_i))<=e^(C L),
   quad -C L<=s_i<=D_i+C L .
$
At most three $s_i$ exceed $C' L$, and at
a real mark at most one does. Use a fixed
large $C'$. If a weak label exceeds this
threshold at our mark, distinguish it as
$p$ for the rest of the proof at that mark.
Otherwise use no distinguished label.

#pagebreak()
= Including the potential

We use a succession of compact comparisons
on the curve. Each starts in the interior
at a point $Q$ and gives a continuous test
$0<=w_0<=1$ subharmonic in the interior,
with launch value at least $e^(-C E_1)$.
Use instead
$
  w_1=lr((w_0+e^(-F/2)(norm(z)^2-e^(C_3 L))
               -e^F abs(cal(B)-cal(B)(Q))^2))_+ .
$
Take $C_3$ large enough that $w_1<=w_0$.
The launch bound persists after increasing
$C$ as $F$ is taken larger than $n^3$.

This remains subharmonic. Indeed by (11)
of the #po, including where $u=0$,
$
  dif cal(B)=2 lr((sum_l q_l/v_l))
                            (H_1-2 z times H_2) dot dif z
$
in the two blocks of $H$. Each $abs(q_l/v_l)$
is at most $e^(C L)$ by the depth bound,
so $norm(dif cal(B))<=e^(-F+C L) norm(dif z)$.
Compute Laplacians of squared norms using
holomorphy. This proves the claim, with
no condition on $max_i D_i$.

Therefore on the positive test the change
in $cal(B)$ from launch is at most $e^(-F/2)$.
We will use at most $C ell$ comparisons.
In particular the change from the mark
stays below $e^(-F/3)$ at every such point.

#pagebreak()
= Detecting an edge

At a point in $overline(Omega)$
with $abs(cal(B)-w(x))<=e^(-F/3)$, suppose
(1) holds and
$
          s_j>=T, quad s_i>=T, quad norm(W_i)<=e^(-2T) .     quad (5)
$
If the switch count on $S$ is at most
$C_2 ell B(h)/2$, we obtain (2) with the
required switch bound.

Indeed use pages seven and eight of the #ct
as in (5) of the #td. Take $I_*={i,j}$ if
all other depths are at most $T/100$, and
include the unique other label $k$ above
$T/100$ otherwise. The coefficients
$q_l/v_l^3$ on $I_*$ have polynomial bounds,
by the column independence and the bounds
on $W_l$. Move to exact contacts by a
displacement of norm at most $exp(C L-T)$
for a pair or $exp(C L-T/100)$ for a triple.
Those pages give the clearance, field and
switch assertions.

Before the move each term $q_l/v_l$ on
$I_*$ is at most $e^(C L-T/100)$ in modulus
by multiplication by $G_l$. Other omitted
labels together cost at most $e^(-9T)$.
Thus the change in squared potential from
omission is at most $e^(C L-T/100)$.
Along the move, the derivative of $B_E$
is bounded by $e^(C L+T/20)$ in the pair
case and $e^(C L)$ in the triple case by
page nine of the #po. These costs give
the last inequality of (2).

#pagebreak()
= Keeping extra distances in the sum

We specify a change in the local comparison
on pages seven to seventeen of the #td. At
a scale $R>=100T$ retain
$
   P={i:D_i<n^c R}=S union I union J
$
with disjoint parts, $card J<=4d$, $I subset.eq W$,
and $c$ a sufficiently large fixed integer.
If $p$ is outside $P$ use it as the one
omission $o$, otherwise omit nothing.
Let $N$ be the unretained labels except $o$.
The weak list for the distance sum will be
$
  Z=W without {p} quad "or" quad Z=W without {p,j}, \
       lambda=sum_(i in Z)(s_i+C_5 L), quad
           Z'=product_(i in Z) (e^(-C_5 L) abs(G_i)) .       quad (6)
$
Remove $p$ only when present. The second
choice is for steps with a marker $j in J$.
In both cases $N subset.eq Z$. Use $C_5$ from
the #td so every summand is at least one
in the position range of the model.

Use (6) of the #td in its auxiliary list
$A_0$, with the additional reciprocal block
for $I$ at depth $2T$ or $T$ respectively.
At later steps include also the following
version of its (7), with $M=n^5$,
$
   y=s_j-lambda/M, quad
   Y=e^(-M m-8) G_j^(-M) product_(i in Z) (e^(-C_5 L) G_i),
$
so $abs(Y)=exp(M(y-m)-8)$. All extra factors
are holomorphic even where an unretained
square vanishes.

#pagebreak()
= The local test

Assume $F>=n^c R$, $n^4<=R<=n^b$. Take the
closure in $overline(Omega)$ of a component
defined by the following strict inequalities.

+ At the preliminary step use $s_i<2T$ on
  $I$ and $s_i<2R$ on $J$. Require $lambda<=n^3/10^6$
  at launch.
+ At later steps use $s_i<T$ on $I$, $s_i<2R$
  on $J$ and $y<m$. At launch require
  $y=y_0>=1.8T$ and set $m=(1+10^(-6)) y_0$.

Take an interior launch and prescribe one
input window on $N$ matching the actual roots.
Windows have angular half-width $pi/5$ per
root. Then there is a test $w_0$ as on page
six. Wherever it is positive, including on
the boundary, we have respectively
$
       lambda<=n^3/10 quad "or" quad y>T .                    quad (7)
$
The relative signs from the launch have
at most $C B(h)$ switches on $S$ and $C B(T)$
on $I$. The roots on $N$ there are covered
by a common list of at most $exp(C E_1)$
output windows. The list only needs the
input window, sets and uniform bounds as
on page nine of the #td.

The powers in $E_1$ use $log R=O(ell)$.
We fix $c$ before choosing $a,b$. Indeed
the comparison uses $R$ only through
the explicit costs in the #td, before
this last simplification.

#pagebreak()
= Why the comparison still applies

On the compact step the norm of $A_0$ is
at most $1/100$ by construction, using
$s_l<=D_l+C L$ on $S$. On $norm(A_0)<3$
the retained reciprocal bounds give charts
of radii $e^(-C R)$, as on page ten of the
#td. In particular the cost for $J$ is
set by $R$ even for $D_i$ much larger.
The new block $Y$ has polynomial powers
and first derivatives bounded by $exp(n^C R)$
on these charts.
This follows by differentiating the product,
without dividing by any unretained square.

The jet test, model and perturbation on
pages nine to twelve there do not use
which labels enter $Y$. In particular the
omitted label is handled by (10) there,
and (12) there uses only the smallness of
terms on $N$ and the omission rule. We
keep the cutoff lower bounds for $G_i$,
$i in N$, throughout the tested set.

In the area estimate (14) there, the sign
sum on $J$ still costs $2^(card J)$.
The new block enters the fiber calculation
only if selected as the scalar coordinate
of largest differential. It has modulus at
most two there. Clearing $G_j^M$ leaves a
polynomial of degree at most $2(M+n)$ with
the same $exp(n^C R)$ bounds as before.
The cost from multiplying the determinant
by $G_j^M$ is covered since $j in J$.
Thus the area exponent is $O(B_1)$ and
the sign estimate on pages fifteen and
sixteen there applies with cost $O(E_1)$
in the logarithm.

#pagebreak()
= The two cutoff factors

Use (15) on page sixteen of the #td for
the jet and cyclic factors of $Gamma$,
with its parameter $U=n^C R$ sufficiently
large for all the following inequalities.
The negative log cost of these factors
at launch is at most $3U/10^5$.

In the preliminary comparison multiply by
$(Z')^(U/n^3)$, costing at most $U/10^6$
at launch. Later multiply by
$
                Z' (e^(-4) abs(Y))^(U/(M y_0)) .
$
At launch $lambda<=2 M R$, $y_0>=1.8T$,
so with $U>=10^6 M R$ the negative log
cost here is at most
$
         2 M R+U(10^(-6)+12/(M y_0))<=4 U/10^6 .
$
Both factors are at most one and at most
$abs(G_i)$ for all $i in N$ on the chart.
They have plurisubharmonic logarithm and
the required Lipschitz costs since all
exponents are at least one. In particular
the hypotheses on pages eight and nine
there hold just as with the smaller list.

On $Gamma>=e^(-U/10)$ they give (7). In
the second case use
$y>=m-y_0/10+12/M$. The comparison is now
exactly the one on page nine there, with
its parameter $K+T+d+log R$ bounded by $C B_1$.
This proves the local test. We always pass
to $w_1$ before applying it.

#pagebreak()
= The first scale

Fix $c$ sufficiently large for the local
test, then set
$
       a=4+2c, quad b=a+8+2c, quad F=n^(b+2) .
$
At a counted mark fix one permitted deleted
set $Delta$, and use the same graph and
deletion for the entire proof there.
Choose
$
   R_0 in {n^4,n^(4+c)}, quad P_0={i:D_i<n^c R_0}
$
such that $p$ is either outside $P_0$ or
has $D_p<=R_0$. Indeed the two open intervals
$(R_0,n^c R_0)$ are disjoint. If $p$ is absent,
either choice works.

Use the preliminary comparison with
$P=P_0$, $J=P_0 inter Delta$, $I=P_0 without
(S union J)$. All labels in $J$ satisfy
$s_i<2R_0$ at the mark by this choice and
the real distance bounds. We have
$lambda=O(n L)$ since $p$ is left out.

If any $j in I$ already has $s_j>=2T$, use
the mark directly. Otherwise take the
preliminary step. On the positive test
$s_i=2R_0$ for $i in J$ is impossible by
(7), or by $D_p<=R_0$ for $p$ retained.
Thus on the positive boundary either we
exit $Omega$ or we have
$
        s_j>=2T quad "for some" j in P_0 inter W without Delta.
$
In both cases of selecting $j$ we have
$D_j<n^a$ and $sum_(i in W without {p})
(s_i+C_5 L)<=n^3/10$ at this point.
When $p$ is absent omit the deletion of $p$.

#pagebreak()
= The later scale

As on page twelve take one of two choices
$
    R in {n^(a+8),n^(a+8+c)}, quad P={i:D_i<n^c R}
$
so that $p$ if present is outside $P$ or
has $D_p<=R$. We have $P_0 subset.eq P$.
Use this same scale from now on.
Within $P inter W$ include in $J$ the
following labels.

+ Include $j$, the distinguished $p$ if
  retained, and all deleted labels in $P$.
+ Include all remaining outgoing neighbors
  of $j$ after deletion.
+ Include all labels in $P_0 inter W$ with
  $s_i>=T$ at the point of selection of $j$.

The last set has at most three elements,
including $j$. Thus $card J<=f+r+4<=4d$.
All neighbors satisfy $D_i<n^b$ by (1),
and we include only those in $P$.
Take $I=P without (S union J)$.

At this point $y>=1.8 T$ by page twelve.
Every label in $J$ has $s_i<2R$, since
$s_j<=n^a+C L$, the other depths except
$p$ are at most $n^3/10$ on $W$ by that
page, and a retained $p$ has $D_p<=R$.

In $I$ the old labels have $s_i<T$ by
selection. A new one with $s_i>=T$ has
$D_i>=n^c R_0$ but $s_i<=n^3/10$, so
$norm(W_i)<=e^(-2T)$. By page seven it is
a neighbor, impossible. We verify the
switch allowance below.

#pagebreak()
= Progress with the same marker

Now iterate the later comparison. Fix
$j,R,P,I,J,N,Z$ throughout these steps.
If a launch has $y=y_0>=1.8T$, on the
positive test we have $s_j>=y>T$. Then
$
  lambda=M(s_j-y)<=M(n^a+C L)<R .
$
In particular no $s_i$ in $J$ can reach
$2R$, again using $D_p<=R$ if needed.
If some $s_i=T$ on $I$, its term satisfies
$norm(W_i)<=e^(-2T)$ since $D_i>=10T$.
Hence (5) would make $i$ a neighbor by
page seven, impossible.

The positive boundary therefore gives
exit from $Omega$ or a new launch with
$y=(1+10^(-6))y_0$ and all the required
strict distance inequalities. There are
at most $C ell$ steps, since
$
                       y<=s_j<=n^a+C L .
$
This is a bound even up to the first
attempt to violate the graph tests, as
each step before that attempt increased
$y$ by the stated factor.

The initial signs on $S$ are constant.
At a point of any positive test, the
switch count there is at most $C ell B(h)$
by summing the relative bounds over these
steps and the preliminary one. The bound
on the change of $cal(B)$ follows on the
same histories by page six. Taking $C_2$
large enough, all uses of page seven are
valid, including at the selection point
and in case of ties at the boundary.

#pagebreak()
= Paying for all starts together

Fix the sets and labels and a window of
half-width $pi/5$ for each incoming root.
Joint sector words of the $G_i$ in 32
equal half-open sectors cost $n^C$ by
linear tests in $(1,z,u)$. A sector and
incoming window fix the sign. A sign
and sector give an outgoing window.
On $S,I$ the relative switch bounds cost
$exp(C(K+T)ell)$ words by specifying
initial bits and switching edges. On $J$
and the omission use all bits at cost
$2^(4d+1)$. On $N$ use the list on page
nine. This costs $exp(C E_1)$ in all,
per incoming window and step.

All real marks start with positive roots.
For the selection of $p,j$ and of scales
and deep labels use $n^C$ choices. Record
also the deletion and the neighbors, even
when their selection uses $w(x)$. These
are sets of total size at most $f+r$ and
cost $exp(C d ell)$ choices. Thus one
common list of at most $exp(C ell E_1)$
open half-plane packets covers every
positive exit by these rules. We may take
open packets strictly wider than the
indicated closed windows.

For each mark the harmonic measure of the
union of this list at exit is at least
$exp(-C ell E_1)$. To see it take continuous
data in $[0,1]$ equal to one on the closed
exit windows and zero outside the union.
Compare their harmonic extension backwards
over the steps. If on each positive boundary
it is at least $p_*$, comparison with
$p_* w_1$ gives at least $p_* e^(-C E_1)$
at launch. This argument requires no choice
of tests measurable in the launches.

#pagebreak()
= A necessary population

Summing the lower bound over the counted
marks and using (4) proves (3), since
$log(1+F)=O(ell)$. Each step is the
closure of an open component. Every boundary
point meets a wall, and comparison with
continuous boundary values uses only the
maximum principle. No regularity of the
additional walls is needed.

Suppose for example the real count reaches
$exp(epsilon n)$ with $epsilon>0$ fixed.
With $T=n^(2/3) ell$, take
$
          f=r=floor(delta n/ell^9)
$
for sufficiently small fixed $delta>0$.
The exponent of (3) is below $epsilon n/2$
for large $n$. Thus at all but $exp(epsilon n/2)$
of the solutions *every* such deletion
leaves a source with more than $r$ outgoing
neighbors. In particular before deletion
there must be at least $f+1$ such sources.
This gives more than $delta^2 n^2/ell^18$
edges at a single value whenever at least
one solution remains, since the outdegree
then is at least $r+1$ at each of those
sources.

Only labels in $10T<=D_i<n^b$ need to be
checked as endpoints, and only those with
$D_i<n^a$ as sources. Nothing in (2)
bounds the size of a graph in that range.
In particular the theorem leaves open the
effect of a dense set of approximate
contacts for one choice of $w$.
