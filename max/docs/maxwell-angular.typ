#set document(title: "Selecting the positive sheet with angular weights")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.5pt, lang: "en")
#set par(leading: 0.75em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let m = base+"ComplexDegree/Moments/"
#let s = base+"Challenge/Sheets/"
#let tr = math.op("Tr")
#let re = math.op("Re")
#let a = base+"ComplexDegree/Angular/"
#let d = base+"Annulus/Distance/"

= Selecting the positive sheet

Let $p_1,...,p_n$ be in general position in $RR^3$ with $n>=4$.
Fix nonzero signed strengths giving the full simple degree
$
  D=2^n dot (n-1)(9(n-1)(n-2)+16)/8 .
$
In the #link("maxwell-trace-moments.typ")[lift], the position $x$
and the signed distances $r_i$ are complex, with
$
  r_i^2=Q_(i)(x)=(x-p_i) dot (x-p_i)!=0, quad
  sum_i q_i (x-p_i)/r_i^3 = 0 .
$
The dot product is bilinear. Real positions have $2^n$ possible
distance signs *before* imposing the field equation. The positive
choice gives the physical roots.

*Result.* Fix an off-site real point $y$ and a spanning path in
any order. The #link(a+"Kernel.lean")[kernel] $K_y$ below equals one
on the positive lift at $y$, whether or not that point is a root.
Every real-position lift has weight in $[0,1]$. Its
#link(a+"Signs.lean")[total over the complex fiber] is
$
   sum_z K_y (z) = D/2^(n-1)
     = (n-1)(9(n-1)(n-2)+16)/4 .
$
This gives exactly the factor $2^(n-1)$ at the center relative to
the average. The #link("maxwell-path-tests.typ")[ratio ceiling]
does not apply. The numerator uses the position as well as
the distances. No positivity at nonreal positions is asserted.

#pagebreak()
= The three products

For an edge with sites $a,b$, write $d$ for Euclidean distance.
At real positions $x,y$ away from the sites set
$
  A=d(x,a)d(y,b), quad B=d(x,b)d(y,a), \
  C=d(x,y)d(a,b), quad c=(A^2+B^2-C^2)/(2 A B) .
$
Ptolemy's inequality and its two reorderings give
$abs(A-B)<=C<=A+B$. Thus $-1<=c<=1$. Inverting about $a$
gives another description. In the image triangle, the sides
are proportional to $A,B,C$ and $c$ is the cosine at the image
of $b$.

For the distance signs $sigma_i=plus.minus 1$ at $x$ use the factor
$
  h_(a b)=(1+sigma_a sigma_b c)/2 .
$
Take $K_y$ to be their product along the path. Every factor is
nonnegative. At $x=y$, each $c=1$, so just two signings get
weight one. The others get zero. Global reversal preserves every
factor. At general real $x$ the loss on a positive edge is
$
  1-h_(a b)=(C^2-(A-B)^2)/(4 A B) <= C^2/(4 A B).
$
See #link(a+"Ptolemy.lean")[the distance inequalities].

For $m$ edges from a proper subset of a cyclic order, each
prescription of the $m$ edge parities gives $2^(n-m)$ vertex
signings, counting isolated sites. Summing the weights over all
formal signs also gives $2^(n-m)$. Actual lifts over different
positions need not have this distribution.

#pagebreak()
= The complex extension

For each site or center $w$ put $Q_(w)(x)=(x-w) dot (x-w)$.
Replace $sigma_a sigma_b c$ by
$
 (Q_(a)(x) d(y,b)^2+Q_(b)(x) d(y,a)^2-Q_(y)(x) d(a,b)^2)
 / (2 d(y,a) d(y,b) r_a r_b) .
$
This agrees at real positions by
#link(a+"Linear.lean")[direct substitution]. Its numerator is
linear on $Z=(1,x,x dot x)$. Each edge can use its own linear form.

For any nonempty proper subset of cyclic edges, the product of
these quotients has trace zero. Here are the two steps in
#link(m+"Graph.lean")[the graph moment law].

+ The #link(d+"Geometry.lean")[graph bound] gives
  $norm(Z)<=C(p) max_i abs(Q_(i)(x))$. Choose a maximizing label
  $k$. Replace each linear numerator by $r_k^2$. The original
  product is a bounded multiple of this replacement. The
  multiplier is unchanged by any formal distance sign flip.
  The #link(m+"Comparison.lean")[comparison] transfers both the
  ordinary and the reflected pole estimates. No analytic choice
  of the maximizing label is required.
+ The replacement has a homogeneous numerator with at most two
  inverse factors per site. The estimates above give reflection
  invariance of the original trace. Reversing an endpoint of a
  retained path negates the product, so its trace vanishes.

On expanding $K_y$, only the empty product contributes. Dividing
by $2^m$ gives the trace $D/2^m$ even when the center and order
are chosen after seeing the entire fiber.

#pagebreak()
= The remaining cancellation

For a spanning path write $R_y$ for the sum over real positions,
including mixed signs. Write $U_y$ for the sum of the real parts
over all positions outside that set. Then
$
    R_y = (n-1)(9(n-1)(n-2)+16)/4 - U_y .
$
A negative value of $U_y$ can pay for extra real mass. What
matters is the sum *before* taking a negative part. Bounding
the magnitudes separately is a stronger requirement.

For example, if a set of physical roots has
$sum_(a b) (1-h_(a b))<=1/2$ at a common $y$ for each root,
then every root in that set contributes at least $1/2$.
The number of such roots is at most $2 R_y$. This uses the
nonnegativity on every other real-position lift.

*Coverage.* In fact a single center on any nonempty finite list
of $P$ off-site positions captures total positive weight
$
     sum_x K_y (x,+) >= P/L_n, quad L_n = 8^3 (4n+1)^3 .
$
This holds for *any fixed ordering*, without assumptions on
separation or strengths. Take the list of physical roots to get
$P<=L_n R_y$ for some physical root $y$, using nonnegativity at
every real lift. This reduces the growth question to controlling
the grouped sum on the left side of
$
       -U_y = R_y - D/2^(n-1).
$

#pagebreak()
= Capturing many roots at once

Here is the #link(a+"Capture.lean")[finite-list argument].
For each edge with endpoints $a,b$ define the unit vector
$
 v(x)=frac(d(a,b)^2(x-a)-d(x,a)^2(b-a),d(a,b)d(x,a)d(x,b)).
$
This is the direction from the inverted $b$ to the inverted $x$.
A #link(a+"Direction.lean")[direct calculation] gives
$v(x) dot v(y)=c$ and
$
  h_(a b)(x,y)=(1+c)/2=1-norm(v(x)-v(y))^2/4
$
on the positive lifts.

Label each vector by its three coordinate signs (place a zero
on the positive side) and one extra bit. Choose $j$ uniformly
among the three coordinates and $t$ uniformly with $0<t<=1$. The bit tests
$v_j^2>=t$. Use the same choices on the whole list for this edge.

If two vectors $v,w$ have different sign labels, the chance of
a collision is zero. Otherwise $abs(v_j^2-w_j^2)>=(v_j-w_j)^2$,
so the chance of a collision is
$
   1-1/3 sum_j abs(v_j^2-w_j^2)
       <= 1-norm(v-w)^2/3 <= h_(a b)(x,y) .
$
Lean uses #link(a+"Collision.lean")[one good coordinate and
threshold] for any nonnegative pair weights. Applying this to
#link(a+"Rounding.lean")[successive factors] bounds the number
of ordered pairs with identical full labels by
$sum_(x,y) K_y (x,+)$. Extra edges may be used for labeling.
Deleting their factors from the kernel only increases the bound.

#pagebreak()
= Why only a cubic number of labels occur

A coordinate sign is determined by a polynomial of degree at
most two in $x$. The threshold comparison squares its numerator
and compares it with
$
    t d(a,b)^2 d(x,a)^2 d(x,b)^2 .
$
This uses a quartic. The denominators being cleared are strictly
positive throughout the list. Ties can be assigned consistently
by shifting the cut slightly on the finite sample. See the
#link(a+"Ratio.lean")[normalized comparisons].

Thus a full cycle costs $4n$ tests. Apply the
#link(base+"Annulus/Cuts.lean")[three-variable sign bound]
to get #link(a+"Bins.lean")[at most] $L_n$ labels. The positions
may repeat and can be arbitrarily close to the sites. The
#link(a+"Energy.lean")[collision count] is the sum of squares
of the class sizes. Cauchy–Schwarz gives
$
  P^2 <= L_n sum_(x,y) K_y (x,+) .
$
Averaging over the $P>0$ centers proves the claim on page four.

In a full fiber with at least one physical root, the
#link(a+"Split.lean")[resulting witness] gives
$
    P <= L_n (D/2^(n-1) - U_y).
$
This holds for every order. A #link("maxwell-angular-cover.typ")[geometric proof on paper]
replaces $L_n$ by $O(n)$ for an order chosen from the sites.
Sharpness concerns capture from a selected list of roots.
The other real lifts may add weight.

#pagebreak()
= The reverse comparison

Fix the center $y$ off all sites. For each edge $i$ write
$c_i (x)$ for its cosine. An independent threshold $t_i$ uniform
with $0<t_i<=1$ requests a positive parity when
$
    2 t_i - 1 <= c_i (x)
$
and a negative parity otherwise. Thresholds are common to all
positions. For any given real lift, the probability of answering
all requests correctly is exactly its weight. Thus some
#link(a+"Assignment.lean")[deterministic choice] keeps at
least $R_y$ lifts. The argument allows the same position to
occur with different signs.

For each edge, the requested parity is determined by two
quartic tests. The cosine has the form $c=N \/ sqrt(Q)$ with
$Q>0$, $N$ quadratic and $Q$ quartic in the observation variable.
For a nonnegative
threshold $u=2t-1$, take the conjunction
$
    N>=0 quad "and" quad N^2 >= u^2 Q .
$
For $u<0$ take the disjunction $N>=0$ or $N^2<=u^2 Q$.
This uses the same finite-sample convention for ties as before.
Hence at most $J_n=8^3(2n+1)^3$
#link(a+"Decisions.lean")[sets of requests] occur, even if the
center was chosen after inspecting the fiber.

#pagebreak()
= A short list of signings

For a spanning path each request vector admits just two vertex
signings. Put all the resulting signings into $S$, discarding
duplicates. A lift with signs $sigma$ solves the physical problem
for the strengths $(sigma_i q_i)_i$. Within a signing, distinct
lifts have distinct positions. Thus
$
 R_y <= sum_(sigma in S) N(sigma q),
 quad abs(S) <= 2 J_n ,
$
where $N$ counts regular physical roots at the given sites.
See #link(a+"Upper.lean")[the list bound]. For $m$ retained
edges in a proper subset of a cyclic order, replace $2$ in
the list size by $2^(n-m)$. This bound for simple lifts works
without assuming the fiber is full.

On a full fiber all signings are regular. If $M(n)$ denotes
the largest regular count for any $n$-site input, then
$
  -U_y <= R_y <= 2 J_n M(n) .
$
Consequently the grouped nonreal loss cannot grow faster than
a polynomial times $M(n)$. This conclusion uses positivity only
at real positions. The #link("maxwell-trace-moments.typ")[examples]
with arbitrarily large negative terms in other tests explain
why taking absolute values before doing the sum could change
the problem.

A #link("maxwell-angular-signs.typ")[second paper estimate] shortens the list to $O(n^2)$
for any spanning path and $O(n)$ for one path chosen from
the sites. It also improves the capture cost to $O(n^2)$
for any prescribed order.

#pagebreak()
= Two equivalent targets

The #link(s+"Angular.lean")[Lean equivalences] refer to the
#link(base+"Challenge/Statement.lean")[polynomial bound] for
nonzero real point charges with every equilibrium nondegenerate.
Use $n>=4$, and take $C,d$ independent of the input in each version.

+ *Uniform.* For all general sites and nonzero real strengths
  with a full simple fiber, every spanning path and every real
  off-site center satisfy $U_y >= -C n^d$.
+ *Integer.* Fix any function $h: NN -> NN$ before choosing the
  constants. Require integer sites and integer strengths with
  the preceding hypotheses, and distinct sums
  $sum_i k_i q_i$ for coefficient words $0<=k_i<=h(n)$ in
  integers. For each input it suffices to find one spanning
  path that works for every physical equilibrium as center.

For the second version, the path must be chosen before the center.
The #link(s+"Record.lean")[integer record theorem] allows this
restriction at every size. Apply the witness on that record.
If $B$ bounds $-U_y$ on the indicated input class, then
$
  4M(n) <= L_n ((n-1)(9(n-1)(n-2)+16)+4B).
$
Conversely $B=2J_n M(n)$ works in the uniform version by the
short-list argument. See the
#link(s+"Cancellation.lean")[two quantitative implications].
Sizes one through three have a fixed bound.

These statements move the exponential gap into one signed sum.
The number of terms is still exponential. A polynomial estimate
on the negative part of the *sum* remains open.

#pagebreak()
= A positive nonreal sum

There is a family on which we can prove $U_y>0$ for every
path and center. In addition to the hypotheses on page one,
suppose $M>=max(4,n)$ and
$
  4/M <= d(p_i,p_j) <= M quad (i != j), \
  M^24 abs(q_i) <= abs(q_o) quad (i != o)
$
for some $o$. The #link(base+"Annulus/Dominant.lean")[dominant site theorem]
gives one root near each other site for each signing. Thus the
real count across signs is $2^n dot (n-1)$. Nevertheless
$
    R_y <= 8 exp(n/M^7)(n-1) <= 9(n-1) < D/2^(n-1).
$
The #link(a+"Dominant.lean")[result] follows by subtraction.

To see the saving, #link(a+"Cover.lean")[group] the roots at one
weak site. For each signing the chosen point is within
$M^(-10)$ of the site. Discard at most two edges incident to
it. At any retained edge the #link(a+"Motion.lean")[change in cosine]
from the value $v$ at the site is at most $delta=M^(-7)$.
Indeed the displacement times the edge length is at most
$M^(-9)$ and all four endpoint distances are at least $1/M$.

For parity $s=plus.minus 1$ and the actual cosine $c$,
$
      (1+s c)/2 <= (1+delta) (1+s v/(1+delta))/2 .
$
The new profile is shared by all signings. The
#link(a+"Variation.lean")[sign sum] for $m>=n-3$ retained edges
therefore costs at most $(1+delta)^m 2^(n-m)$. This proves
the bound after #link(a+"Dominant.lean")[summing] the #link(a+"Cluster.lean")[groups].
The #link(s+"PathTests.lean")[integer pencils] meet all the hypotheses
eventually, with any fixed distinct-sums level. The conclusion
concerns the sum over nonreal lifts, with no termwise assertion.
