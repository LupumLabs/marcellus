#set document(title: "Averaging a moving Turán estimate over scales")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.73em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let mt = link("maxwell-moving-turan.typ")[moving Turán argument]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let avg = math.op("Avg")
#let area = math.op("area")

= Averaging over frequency scales

Use an integer $q>=1$ and
$
 F(z)&=sum_(j=1)^q b_j e^(a_j z), \
 M(z)&=max_j (log b_j+Re(a_j z)), \
 D(z)&=max(0,M(z)-log abs(F(z))).
$
Here $b_j>0$ and $a_j in CC$ are arbitrary.
Use $D=+infinity$ at zeros.

*Theorem.* Choose $t$ uniformly in any
interval of length $L$ and $omega$
independently and uniformly on the unit
circle. Then
$
             avg D(e^t omega)=o(q) quad (L->infinity) .       quad (1)
$
This is uniform in all the data, even
if $q$ grows arbitrarily fast. No bound
on the ratios of coefficients or on the
separation or sizes of the frequencies
is required.

On a single disk the #mt allows a loss
linear in $q$ outside a fixed exceptional
fraction. To average we need two
improvements. First the normalized loss
has a bounded second moment. Second a
substantial loss on a substantial area
requires many pairs of frequencies at
a particular separation. A given pair
pays for only a bounded number of scales.

This controls cancellation in positive
exponential sums. It is independent of
the harmonic or geometric conditions in
the applications to Maxwell moments.

#pagebreak()
= A small set in a disk

We use the following elementary estimate.
Let $g$ be analytic on the unit disk
with $abs(g)<=1$. Suppose $-log abs(g)>=U>0$
on a subset of $B(0,1/4)$ of area
at least $delta$, $0<delta<=1/8$.
Then
$
       sup_(B(0,1/4)) log abs(g)
                  <=-frac(c U,log(2/delta))                  quad (2)
$
for an absolute $c>0$.

Indeed assume $g$ is not identically
zero, fix $abs(y)<=1/4$ with $g(y)!=0$,
and take a disk about $y$ of radius
between $2/3$ and $7/10$ with zero-free
boundary. By factoring the zeros with
disk Blaschke factors, $-log abs(g)$
there is a nonnegative harmonic function
plus positive Green functions of the
zeros with multiplicity.

Zeros within $3/5$ of $y$ each cost at
least $log(10/9)$ at $y$. The integral
of each such Green function on a set
of area $delta$ in $B(y,1/2)$ is at
most $C delta log(2/delta)$. In fact
the function at distance $r$ from its
pole is at most $log(2/r)$. Integrate
its distribution, bounded by
$min(delta,4 pi e^(-2s))$ at level $s>=0$.

The remaining terms are nonnegative
harmonic on $B(y,3/5)$, hence bounded
on $B(y,1/2)$ by a constant times their
value at $y$. Integrating on the given
set, reduced to area $delta$, proves (2).

#pagebreak()
= A square integrable deficit

On any centered disk we have
$
        avg_(abs(z)<=R) D(z)^2 <= C q^2                      quad (3)
$
for normalized area. We detail how
(2) changes pages four through six
of the #mt. Scale the disk to the
unit disk by rescaling the frequencies.

Use the proof of its Theorem 1 with
$B=1$, $0<delta<=1/2$. If $D>=U$ on
area at least $pi delta$, the selection
on page four there gives a set $E'$ of
area at least $delta$. At each $u in E'$
and radius $0<d<=1$ the area with $D>=U$
inside $B(u,d/4)$ is at least $c delta d^2$.
For any index $j$ and level $v$ put
$
     S_(j)(v)={z: M(z)-log b_j-Re(a_j z)<=v}.
$
Whenever $B(u,d) subset.eq S_(j)(v)$,
apply (2) after rescaling this disk
to the unit disk and taking
$
                  g(z)=frac(F(z),q e^v b_j e^(a_j z)).
$
This gives throughout $B(u,d/4)$
$
 abs(frac(F(z),b_j e^(a_j z)))
       <=q exp(v-frac(c_1 U,log(2/delta))) .                 quad (4)
$
Thus start the levels on page five
there at $V_0=frac(c_1 U,2 log(2/delta))$.
All the subsequent decrements have
sum at most $C q log(2/delta)$, with
the same boundary area losses as there.

#pagebreak()
= A scale for pairs

For $U=C' q (log(2/delta))^2$, sufficiently
large $C'$, the levels remain nonnegative.
The contradiction on page six there is
unchanged since (4) gives a gain of
$2V_0$ in the log. The resulting upper
quantile bound, integrated in $delta$,
proves (3), using
$integral_0^(1/2) (log(2/delta))^4 dif delta<infinity$.

Here is the geometric estimate we need.
Fix $epsilon>0$, $0<delta<=1/2$. There
are $0<c<C$ depending only on these
parameters such that if
$
                 D(z)>=epsilon q                             quad (5)
$
on at least a fraction $delta$ of the
disk $abs(z)<=R$, then at least $c q^2$
ordered pairs satisfy
$
               c q <= R abs(a_j-a_l)<=C q .                 quad (6)
$
We again rescale to $R=1$ throughout
the proof.

The proof groups many frequencies
near a common value. Simply replacing
them by that value would lose the
accuracy in (5). We replace them by
an exponential times a polynomial
of small degree, retaining positivity
at zero. In the interpolation underlying
the moving estimate this requires
repeated nodes, with a cost controlled
by just the degree.

#pagebreak()
= Polynomial coefficients

For a sum $G(z)=sum_j B_(j)(z)e^(a_j z)$
with polynomial coefficients, assume
$B_(j)(0)>=0$ for every $j$, and one
index with $a_j=0$ and $B_(j)(0)>=1$.
Allow arbitrary complex higher terms.
Omit zero polynomials and put
$m=sum_(j)(1+deg B_j)$. Then
$
 sup_(B(w,r)) abs(G)
                 >=exp(-C m log(2+abs(w)/r)).                quad (7)
$
To see this use pages two and three of
the #mt with $m$ terms, repeating the
node $A_j=e^(h a_j)$ exactly $1+deg B_j$
times. The same polynomial $P$ there
makes $t^N P(t)$ equal to one at exterior
nodes and zero at interior nodes, to
the indicated multiplicities.

Indeed in its contour formula the term
with factor $Q(t)$ vanishes to the
required order at the node, since the
remaining integral is analytic near
that node. The other term is exactly
$t^(-N)$ throughout the exterior, and
zero throughout the interior, as seen
by enlarging the circle.

Consequently
$
 sum_(k=0)^(m-1) P_k G((N+k)h)
                         =sum_(abs(A_j)>s) B_(j)(0)>=1 .
$
Each positive power of $(N+k)h$ uses
the corresponding power of the operator
$h t partial_t$ on $t^N P(t)$ at $A_j$.
It thus contributes zero. The same
coefficient bound as there proves (7).

#pagebreak()
= Choosing a disk with few boundaries

Use (5) and the notation of page three.
Write $U=epsilon q$ and
$
        V=frac(c_1 U,2 log(2/delta))=v_* q.
$
Choose $0<d<1/8$ sufficiently small
depending only on $epsilon,delta$.
For all sufficiently large $q$ we can
find $u in E'$ such that

+ $B(u,d) subset.eq S_(i)(V/2)$ for
  some $i$,
+ at most $sqrt(d) q$ sets $S_(j)(V)$
  meet this disk without containing it.

In fact deleting points violating the
second condition costs area $O(sqrt(d))$
by the boundary estimate on page three
of the #mt. If the first condition never
holds on the remaining points, the
same area deletion at level $V/2$ leaves
at most $sqrt(d) q$ sets meeting the
disk at this level.

Starting here, repeat the proof on
pages five and six there, with
$
 d_j=d 2^(1-j), quad A_j=sqrt(d_j), quad
                         V_1=V/2 .
$
For $j>=2$ use decrements
$
 C_2 (A_(j-1) q log(4/d_j)+log(2q))
$
with the same large absolute constant
as there, stopping at the first $A_j q<1$.
The total decrement is at most
$
 C_3 (sqrt(d) log(4/d) q + (log(2q))^2)<V/2
$
for small $d$ and large $q$.

#pagebreak()
= Almost coincident frequencies

Equation (4) suffices throughout that
iteration. The total additional area
loss is $O(sqrt(d))$, so at the last
level points remain but no maximizing
term is possible. This proves the
two assertions on page six.

Fix that disk and divide by the $i$
term. Keep only indices for which
$S_(j)(V)$ meets $B(u,d)$. By (4) and
the gap $V/2$ between the levels for
the anchor and the discarded terms,
this retained sum is bounded by
$
                       2q exp(-V/2)
$
on $B(u,d/4)$. Call indices whose sets
contain $B(u,d)$ full. For each full
index the difference
$
             log(b_j/b_i)+Re((a_j-a_i)z)
$
lies between $-V$ and $V/2$ throughout
$B(u,d)$. Thus all full frequencies
differ from each other by at most
$2 V/d$.

There are more than $sqrt(d) q$ full
indices. Otherwise (7) with at most
$2 sqrt(d) q$ terms contradicts the last
small bound. We choose $d$ small enough
that the loss in (7) for up to
$5 sqrt(d) q$ terms on this disk is
at most $V/4$.

Take a sufficiently small fixed $tau>0$.
If fewer than $d q^2$ ordered pairs
have distance between $tau q$ and
$2 V/d$, some full index $j$ has fewer
than $sqrt(d) q$ full indices at
distance at least $tau q$ from it.

#pagebreak()
= Confluent approximation

Keep the anchor index $i$ separately
with its unit term. Group all other
full indices $l$ at distance less than
$tau q$ from $j$. In their terms keep
the common exponential $e^((a_j-a_i)z)$
and replace $e^((a_l-a_j)z)$ by its
Taylor polynomial at zero through
order $m=floor(sqrt(d) q)$.

The resulting polynomial coefficient
at the common frequency has positive
value at zero if the group is nonempty.
On $B(u,d/4)$ each replaced term incurs
error at most
$
          e^(V/2+4 tau q)
                frac((2 tau q)^(m+1),(m+1)!).
$
Indeed $abs(z)<=2$ and the entire
original divided term was bounded by
$e^(V/2)$. By $(m+1)!>=((m+1)/e)^(m+1)$
the error is at most $e^(-V)$ when
$tau$ is sufficiently small in terms
of $d,v_*$. Thus the new sum is at most
$3 q exp(-V/2)$ in modulus.

The number in (7) is now at most
$
              1+2 sqrt(d) q+(m+1)<=5 sqrt(d) q
$
for large $q$, counting the anchor,
the ungrouped full and boundary terms,
and the polynomial. Formula (7) gives
a contradiction. This proves (6) for
large $q$.

#pagebreak()
= Bounded numbers of terms

For clarity we give a separate argument
when $q$ is bounded. If (6) fails
uniformly take a sequence at one fixed
$q$ with (5), in which for every pair
the frequency distance tends either
to zero or to infinity. Indeed one
can require no pair in
$[q/k,k q]$ with $k->infinity$ and
$k>q^2$, then take subsequences.
Group terms whose frequency distances
tend to zero.

Take one representative frequency
$a$ for each group and let $b$ be the
sum of its coefficients. Uniformly on
the disk the contribution of this group
is
$
                     b e^(a z)(1+o(1)).
$
Its largest individual modulus is at
most $b exp(Re(a z))(1+o(1))$.

Outside a set of area tending to zero
the logs of these group envelopes have
pairwise differences tending uniformly
to infinity in absolute value. Indeed
delete for each pair the strip where
the absolute difference is at most
the square root of their frequency
distance. The strip width tends to
zero irrespective of the coefficients.
With just one group delete nothing.

Thus the largest envelope determines
the modulus of the whole sum up to
relative error tending to zero, and
$D=o(1)$ there. This contradicts (5)
on the required fraction. Taking the
worst constants over the bounded range
finishes the proof of (6).

#pagebreak()
= Charging a pair only finitely often

Consider the disks of radii $R=2^j$
for all integers $j$. With the original
frequencies restored, each ordered pair
can satisfy (6) on at most
$
                    2+log_2 (C/c)
$
of these disks. Equal frequencies
never contribute. Thus at most
$(2+log_2 (C/c))/c$ disks can have (5)
on a fraction at least $delta$.

On any other disk the normalized area
mean of $D$ is at most
$
                (epsilon+C_4 sqrt(delta))q
$
by (3) and Cauchy–Schwarz. The average
on $R/2<=abs(z)<=R$ using uniform angle
and uniform log radius has the same
bound up to an absolute factor, since
its density relative to normalized
disk area is bounded. On exceptional
annuli this last average is still
$O(q)$ by (3).

Any log interval of length $L>=1$ is
covered by at most $2+frac(L,log 2)$ successive
annuli in this decomposition. Integrate
the nonnegative loss on their union
and divide by $L q$. Taking the upper
limit as $L->infinity$ gives at most
$C_5 (epsilon+sqrt(delta))$ with $C_5$
absolute. Sending both tolerances to
zero proves (1).

The uniformity permits a separate
application to each member of any
fixed finite family of sublists of
a given sum, with the loss proportional
to the size of that member. The number
of sublists may grow. A sublist chosen
as a function of the tested frequency
would require additional justification.
