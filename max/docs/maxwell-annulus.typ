#set document(title: "Subexponential Coulomb counts by annulus averaging")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.67em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 10pt)
#let bezout = "https://www.maia.ub.edu/~sombra/publications/MixedHeightsAndNss/MixedHeightsAndNss.pdf#page=12"
#let low = "https://lipn.univ-paris13.fr/~mustafa/ANR-ADDS/Papers/SpanningTreeAlgo-SOCG21.pdf#page=1"
#let sign = "https://arxiv.org/abs/math/0603256"
#let chevall = "https://stacks.math.columbia.edu/tag/054K"
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let split = pm+"OneSite.lean"
#let dist = math.op("dist")
#let avg = math.op("Avg")
#let spanop = math.op("span")
#let re = math.op("Re")

= A subexponential bound by annulus averaging

For $n>=4$ distinct real sites $p_i in RR^3$ and nonzero signed
strengths $q_i$, count the isolated off-site zeros of
$
  F(x) = sum_i q_i frac(x-p_i,norm(x-p_i)^3).
$
Normalize by a similarity so that $norm(p_i)<=1$. Use the five-vectors
$
 P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1).
$
Let $0<delta<=1$ be a lower bound for both

- the ratio $frac(min_i abs(q_i),max_i abs(q_i))$,
- the least singular value of every matrix of four distinct columns
  among the $n+1$ vectors above, using Euclidean norms.

*Theorem.* There is an absolute $C$ such that this count is at most
$
   exp(C n^(2/3) log (n/delta)). quad (1)
$
There is no hypothesis on the field derivatives at the zeros, and
no lower bound on the distances between zeros. Site data with
$delta>=n^(-A)$ for fixed $A$ give a subexponential bound. More
generally this holds when $log (1/delta)=o(n^(1/3))$.

Independence of the four-column lists amounts to excluding triples
on lines and quadruples on circles, allowing coplanar sites. The
quantitative margin matters. In particular, for integer data of at
most $b$ bits satisfying these exclusions, (1) costs
$exp(O(n^(2/3)(b+log n)))$. After rescaling by a power of two, each
nonzero four-row minor has size at least $2^(-O(b))$ and the column
norms are bounded.

Lean checks the bound with explicit input inequalities in maximum
norms. Pages eleven and twelve give the exact scope, including a
version with only some labels controlled. A uniform improvement of
the exponential base for unrestricted arrays remains open.

#pagebreak()
= How the exponential factor disappears

Write $D_(i)(x)=(x-p_i) dot (x-p_i)$ with the bilinear dot product
over $CC$. For variable complex strengths $a=(a_i)$ consider all
complex solutions
$
   r_i^2=D_(i)(x), quad r_i!=0, quad
   sum_i a_i (x-p_i)/r_i^3=0 . quad (2)
$
Use every choice of signs. The available algebraic budget is
$O(2^n n^3)$. To make up for this exponential factor, take an
ordering of the labels specified on page four and form
$
  H(r) = product_(i=1)^(n-1) (1+r_i/r_(i+1)).
$
For physical roots all $r_i$ are positive. The arithmetic-geometric
mean inequality gives
$
 abs(H(r))^2 >= 4^(n-1) r_1/r_n . quad (3)
$
For every complex lift, the mean over independent uniform signs is
$
 avg_s abs(H(s r))^2 = product_(i=1)^(n-1) (1+abs(r_i/r_(i+1))^2).
 quad (4)
$
Indeed successive sign ratios are independent, since prescribing them
and the first sign determines the tuple. The right side of (4) will
be bounded by $2^(n-1)$ times a subexponential cost.

*The comparison.* Sum $abs(H)^2$ over all simple solutions of (2). On generic
fibers this is locally a sum of squared moduli of holomorphic functions
of the strengths. A maximum principle on annuli bounds the sum at one input by
a constant times the supremum of independent sign averages at
nearby scales. Changing $a$ to
$s a$ just changes the solution labels $r$ to $s r$. Thus (4) applies
at full strength to the entire sum. Comparing with (3) cancels the
algebraic exponential.

Two details are essential. Complex solutions can approach a distance
divisor or leave every bounded set in the $x$ coordinates. We need
control of the *ratios* throughout the annuli, including near
exceptional fibers. And we need one ordering that works at all these
solutions simultaneously.

#pagebreak()
= The generic trace

Allow $norm(p_i)<=2$ to leave room for perturbations. Count
*simple* complex solutions of (2) and let $D$ be the maximum
over all complex strengths, with positions fixed. We have
$
 D <= 2^n (1+9n+27 binom(n,2)+27 binom(n,3)). quad (5)
$
Indeed, with variables $x$ and $u_i=1/r_i$, the equations are
$u_i^2 D_(i)(x)=1$ and $sum_i a_i u_i^3(x-p_i)=0$.
They have bidegrees at most $(2,2)$ and $(1,3)$. Take the
coefficient of $X^3 Y^n$ in $(2X+2Y)^n dot (X+3Y)^3$ by
#link(bezout)[multiprojective Bézout, Corollary 1.12]. Simple
solutions survive small generic perturbations in those degrees,
so positive-dimensional components do not affect the bound.
#link(pm+"Bidegree/Complex.lean")[The formal proof] uses a
deformation to products of linear forms.

A smaller bound used in other notes comes from adjoining
$h=x dot x$. With $h$ in the spatial block the distance equations
now have bidegree $(1,2)$. The same argument gives the coefficient
of $X^4 Y^n$ in $2 X (X+2Y)^n (X+3Y)^3$.

Let $cal(U)$ consist of the strengths attaining $D$. It is
sign invariant. On every complex line through such a point,
all but finitely many parameters belong to $cal(U)$. Indeed the
implicit function theorem continues all $D$ simple solutions
on a neighborhood. The condition that there are at least $D$
distinct simple roots is constructible by
#link(chevall)[Chevalley's theorem], so its restriction to this
line is cofinite. Thus any input is a limit of good inputs. At every good input the local branches exhaust the
simple solutions. Hence
$
  S(a)=sum_((x,r) " simple in (2)") abs(H(r))^2
$
is separately subharmonic on $cal(U)$. No full-span hypothesis
is needed. When the sites do span affinely, all complex solutions
are simple on a Zariski open dense set. The strength derivative
has rank three, so the smooth incidence has dimension $n$.
Apply Sard's theorem and constructibility to its critical values.
#pagebreak()
= A single ordering of the labels

Use on $CC^5$ the complex bilinear form
$
 B((h,x,w),(k,y,v))=h v+k w-2 x dot y .
$
For $z$ proportional to $(1,x,x dot x)$ put $g_i=B(z,P_i)$. The ranges of
interest are all subsets of the labels of the form
$
   {i : abs(g_i)<=t}, quad t>=0.
$
There is an ordering of all labels for which every such subset is
crossed at most $C n^(2/3)$ times. A crossing is a pair of consecutive
labels with exactly one inside the subset.

*Proof.* Any $k$ ranges induce $O(k^3)$ different membership patterns
on the labels. Indeed each range uses a real polynomial inequality
of degree at most four in the three coordinates of the site.
Apply the #link(sign)[sign-condition bound of Basu, Pollack and Roy]
in fixed dimension and degree. Thus the dual shatter function of
the finite set system is $O(k^3)$. The #link(pm+"Annulus/Ordering.lean")[formal argument] proves the pattern and ordering bounds directly.

Use the #link(low)[low-crossing matching theorem of Welzl, Chazelle
and Welzl, and Haussler, stated as Theorem A by Csikós and Mustafa].
On an even subset of size $l$ it gives a perfect matching with at
most $C l^(2/3)$ crossings per range. Start with singleton components.
Match one representative from each component, setting one aside if
the number is odd, and join the matched components. Repetition gives
a spanning tree. The geometric sum of the crossing bounds is
$O(n^(2/3))$. Traverse each edge twice and list the vertices in order
of first visit. Shortcutting the intervening walks can only decrease
the number of crossings for any fixed range.

For this ordering, whenever $0<b<=abs(g_i)<=B_0$ for every label,
$
 sum_(i=1)^(n-1) abs(log abs(g_i) - log abs(g_(i+1)))
    <= C n^(2/3) log(B_0/b). quad (6)
$
Indeed integrate the crossing count against $frac(d t,t)$ from $b$ to
$B_0$. The ordering has no dependence on the strengths, the lift
or the observation point.

#pagebreak()
= Complex distances stay away from zero

Use the Hermitian norm for sizes of complex vectors. For a solution
of (2), normalize
$
 z=frac((1,x,x dot x),norm((1,x,x dot x))), quad
 g_i=B(z,P_i), quad A=spanop _CC {z,P_infinity}.
$
Then $B(z,z)=0$, $g_i=frac(D_(i)(x),norm((1,x,x dot x)))$, and
$
   sum_i l_i P_i in A, quad
   l_i=a_i / (r_i / sqrt(norm((1,x,x dot x))))^3. quad (7)
$
In fact the first and middle blocks of the sum are proportional to
$(1,x)$. A common rescaling allows $eta<=abs(a_i)<=1$ for a positive
$eta$.

*Distance lemma.* Subject to the four-column bound $delta$,
$
    c (delta eta/n)^9 <= abs(g_i) <= C quad "for all " i. quad (8)
$
Constants $c,C>0$ here and below are absolute and may change between
lines. In particular a sequence escaping to infinity in the affine
coordinates still has controlled distance ratios.

*Preliminary exclusion.* All lists of at most four of the columns
have least singular value at least $delta$. The positions are separated
by at least $c delta$, since $norm(P_i-P_j)<=C norm(p_i-p_j)$.
For $norm(x-p_i)<=c delta$ the other $D_j$ have modulus at least
$c' delta^2$. Indeed expand around the real difference $p_i-p_j$,
with perturbation small compared to its length. The $i$th term of
the field has norm at least $eta / norm(x-p_i)^2$, whereas each
other term has norm at most $C delta^(-3)$. Thus
$
   norm(x-p_i)>=c eta delta^2/n . quad (9)
$

Take $epsilon=c_0 eta delta^5/n$ with $c_0$ a sufficiently small
absolute constant. Let $I={i : abs(g_i)<=epsilon}$. If this set is
nonempty we will show that it has at most three members and that
$
   dist(z,spanop _CC ({P_i : i in I} union {P_infinity})) >= c epsilon .
   quad (10)
$

#pagebreak()
= The angle at a complex contact

First take $k$ members of $I$, $2<=k<=4$, with real span $W$ of their
lifts. The real form $B$ has eigenvalues $1,-1,-2,-2,-2$.
The restriction to $W$ has a positive eigenvalue at least $c delta^2$
by testing $P_i+P_j$ for two different labels, whose squared
$B$-length is $2 norm(p_i-p_j)^2$. The other eigenvalues are at most
$-1$ by the min-max principle. In particular $W$ is nondegenerate.

Write $z=z_W+Z$ in the complexification of the $B$-orthogonal splitting
$W plus.o W^perp$. For every real unit vector $w in W$ we have
$abs(B(z,w))<=C epsilon/delta$ by the lower singular value bound.
Thus $norm(z_W)<=C epsilon/delta^3$ by the eigenvalue estimate.
The projection $Pi$ onto $W^perp$ in this splitting has operator
norm at most $C delta^(-2)$ by the same reasoning applied to arbitrary
vectors using $abs(B(z,w))<=2 norm(z)$.

On the real $W^perp$ one has $-B(v,v)>=c delta^2 norm(v)^2$.
Indeed in diagonal coordinates scaling the three $-2$ entries to
$-1$, the form is time squared minus space squared. A unit positive
direction in $W$ as above has coordinates $(t,u)$ with
$t^2-norm(u)^2>=c delta^2$ and bounded size. Orthogonality gives
$abs(v_0)<=norm(u)norm(v_"space")/abs(t)$, proving the claim.

Consequently $norm(Z)>=1/2$ and $abs(B(Z,Z))<=C epsilon^2/delta^6$
imply that $Z$ has distance at least $c delta^2$ from the complex
span of *any single real vector* in $W^perp$. In fact any approximant
within $1/4$ has norm at least $1/4$, hence $B$-square of modulus
at least $c delta^2$. On bounded sets the square is Lipschitz.
This excludes $k=4$ since its orthogonal complement has real
dimension one. For $k=abs(I)>=2$ apply the distance estimate to
$Pi P_infinity$ and use the norm bound on $Pi$. This gives (10) with
the stronger right side $c delta^4$.

#pagebreak()
= From the angle to a uniform ratio bound

It remains to prove (10) when $I={i}$. Suppose
$
 z=alpha P_i+beta P_infinity+e, quad norm(e)<epsilon.
$
Pairing with $P_i$ gives $abs(beta)<=C epsilon$. Thus
$abs(alpha)>=c$, so the first coordinate of $z$ has modulus at least
$c$. Dividing its middle block by its first coordinate now gives
$norm(x-p_i)<=C epsilon$, contrary to (9) for our choice of $c_0$.

Suppose $I$ is nonempty. Put $v=sum_(i in I) l_i P_i$. For any
complex $alpha,beta$ let $e=v-beta P_infinity-alpha z$. Then
$
 norm(e)>=c epsilon abs(alpha), quad
 delta max_(i in I) abs(l_i) <= norm(v-beta P_infinity)
      <= norm(e)+abs(alpha).
$
These are (10) and the singular value bound on at most four columns,
respectively. Consequently
$
 dist(v,A)>= c delta epsilon max_(i in I) abs(l_i).
$
In (7) the omitted terms have total norm at most $C n epsilon^(-3/2)$.
Writing $d=min_i abs(g_i)$, we obtain
$
 c delta epsilon eta d^(-3/2) <= C n epsilon^(-3/2), quad
 d>=c (frac(delta eta,n))^(2/3) epsilon^(5/3)
     = c' delta^9 (eta/n)^(7/3).
$
This proves (8), which is immediate for empty $I$.

*Uniform cost.* Consider any strengths with ratio at least
$delta/(2n^2)$. Since $abs(r_i/r_j)^2=abs(g_i)/abs(g_j)$,
(6) and (8) give
$
  sum_(i=1)^(n-1) abs(log abs(r_i/r_(i+1))^2)
     <= E, quad E=C n^(2/3) log(n/delta). quad (11)
$
The logarithm acts on the squared modulus. In particular
$abs(H(r))^2<=4^(n-1)exp(E)$, and (4) is at most $2^(n-1)exp(E)$.
These follow termwise from $(1+t)^2<=4max(1,t^2)$ and
$1+t^2<=2max(1,t^2)$ for $t>=0$. At a physical lift (3) gives
$abs(H(r))^2>=4^(n-1)exp(-E/2)$.

#pagebreak()
= A one-variable comparison

Let $R>1$ and consider the closed annulus $1/R<=abs(w)<=R$.
Suppose $u$ is continuous there and subharmonic in the interior,
except at finitely many points where it is undefined. Assume
$u>=0$ and
$
  (u(w)+u(-w))/2 <= B
$
whenever both terms are defined, with $B>=0$. If $1$ and $-1$
are good points, then
$
 u(1)<=(1+4/(R+1)) B. quad (12)
$

*Proof.* Enlarge the exceptional set by conjugation and negation.
On the closed right half of the annulus use
$
 v(w)=frac(u(w)+u(overline(w)),2), quad
 h(w)=B re (1+frac(2w,R+w)+frac(2,1+R w)).
$
The first function is subharmonic in the interior away from the punctures,
by reflection. On the imaginary axis its arguments are negatives
of one another, so $v<=B$. Everywhere $v<=2B$ by nonnegativity.

The function $h$ is harmonic. Both fractions have nonnegative
real part on this region. On the outer circle the first has real
part one. On the inner circle the second has real part one.
Consequently $v<=h$ on all good boundary points.

Add to $v-h$ a small positive multiple of $abs(w)^2-R^2$ plus
the same multiple of the sum of $log(abs(w-b)/(3R))$ over
excluded points $b$ in the region. These corrections are
nonpositive and force the difference to tend to minus infinity
at the punctures, even on the boundary. A positive maximum would
be interior, contradicting strict subharmonicity. Let the multiplier
tend to zero and evaluate at one. The #link(pm+"Annulus/Pair.lean")[Lean comparison]
uses local harmonic supports from below and a polynomial vanishing
at the punctures.
#pagebreak()
= Successive sign averages

Fix $a^0 in cal(U)$ with strength ratio at least $delta/2$. Vary
$a_i=a_i^0 zeta_i$ independently on the closed annuli
$1/n<=abs(zeta_i)<=n$. The ratio is at least $delta/(2n^2)$
throughout. At every good point $a in cal(U)$ the map
$(x,r) mapsto (x,s r)$ bijects the simple roots at $a$ and $s a$.
Consequently (4) and (11) give
$
 avg_s S(s a) = sum_((x,r) " simple in (2)") avg_s abs(H(s r))^2
              <= D 2^(n-1) exp(E) = B_star .
$

Let $S_j$ denote the average of $S$ over sign changes of the first
$j$ entries. We claim
$
 S_(j)(a) <= (1+4/(n+1))^(n-j) B_star
$
whenever the first $j$ coordinates vary in their allowed annuli, the
rest equal their original values and $a$ is good. This holds at
$j=n$. For the step from $j$ to $j-1$, fix a good input for $j-1$
and vary just $zeta_j$. The line misses $cal(U)$ at only finitely
many points since it contains a good point. Sign invariance gives
the same exceptions for all sign changes. Thus $u=S_(j-1)$ is
continuous and subharmonic off these exceptions. Its two-sign mean
is $S_j$, bounded by the induction hypothesis. Apply (12) with $R=n$
at $zeta_j=1$. This proves the claim. In particular
$
 S(a^0) <= exp(4) D 2^(n-1) exp(E).
$

Take any $M$ distinct regular physical equilibria at real $q$ with
ratio at least $delta$. Their positive lifts are simple in (2), since
the $r_i$ are local analytic functions and the physical derivative is
invertible. Continue these lifts in disjoint neighborhoods to nearby
generic $a^0$ and let $a^0 -> q$. Nonnegativity and (11) give
$
 M 4^(n-1)exp(-E/2) <= exp(4) D 2^(n-1)exp(E).
$
Inserting (5) gives $M<=C n^3 exp(3E/2)$, as required.

#pagebreak()
= Removing regularity and interpreting the bound

Return to sites of norm at most one, possibly coplanar, and allow
singular isolated equilibria. Apply the real one-site regularization
#link(split)[`OneSite.regularize_in`]. It moves a chosen active site
arbitrarily little, keeps all strengths, gives a configuration with
all equilibria regular, and preserves at least the original number
of isolated equilibria. This step is proved in Lean. See also
#link("maxwell-splitting.typ")[the companion splitting argument].

By continuity this one move can keep site norms at most two and
all the stated singular values at least $delta/2$. Choose the ordering
after the move. The estimate of page nine applies to the resulting
list and proves (1). The set of simple roots may change in the complex
fibers, and the maximizing fibers are chosen for the moved sites.

*Necessary degeneration for exponential growth.* Fix $lambda>1$.
If an array has at least $lambda^n$ isolated equilibria, then for
large enough $n$ at least one of the following holds in every
normalization into the unit ball.

- The smallest strength magnitude divided by the largest is at most
  $exp(-c_lambda n^(1/3))$.
- Some four lifted columns, possibly including $P_infinity$, have
  least singular value at most $exp(-c_lambda n^(1/3))$.

Indeed take the minimum of these margins and one. If it vanishes
there is nothing to prove. Otherwise take logarithms in (1) and use
$log n=o(n^(1/3))$.

This alternative concerns the input geometry and the relative
strengths alone. It places no restriction on how close distinct
roots can lie or how small their Jacobians can be. Independence
without a quantitative margin supplies no uniform cost in (11).
The next page strengthens the alternative from one bad label to
a positive fraction of the labels, in the sense specified there.
#pagebreak()
= How much each controlled label saves

Let $M>=max(2,n,max_i norm(p_i))$. A label $j$ passes if $q_j!=0$,
$abs(q_i)<=M abs(q_j)$ for every $i$, and every list $S$ of at most
four distinct columns containing $P_j$ satisfies
$
 max_(i in S) abs(c_i) <= M norm(sum_(i in S) c_i P_i)_infinity
 quad "for all complex coefficients."
$
The lists may include $P_infinity$. Under the assumptions of page one,
$M=max(n,sqrt(5)/delta)$ suffices for all labels by equivalence of
norms and extension of shorter lists by zeros.

*Checked result.* Select $m>=1$ passing labels among $n$ distinct
sites. Unselected charges can be arbitrarily small or zero.
#link(pm+"Annulus/Count.lean")[`Annulus.count`] supplies $k$ with
$k^3<=K m^2$ for an absolute $K$. The number of isolated equilibria
is bounded by
$
  2^(n-m) 128 n^3 exp(4+1200 k log M). quad (13)
$
After moving one site and varying the strengths in the annuli,
the required local inequalities hold with $M^4$ at each selected
label. The #link(pm+"Annulus/Distance.lean")[distance comparison]
bounds $abs(r_i/r_j)^2$ by $(M^4)^200$ for any $i$ and selected $j$.
This direct ratio estimate suffices in place of the absolute
estimate (8). Use the path on just the selected labels.
Its variation costs $800 k log M$. The sign average and the real
lower bound then save $2^(m-1)$ against the full fiber bound.

Thus $n-m=o(n)$ and $log M=o(n^(1/3))$ suffice. More precisely,
for each $epsilon>0$, #link(pm+"Annulus.lean")[`Annulus.many_bad`]
gives $c>0$ such that a count above $exp(epsilon n)$ with
$log M<=c n^(1/3)$ forces more than $c n$ labels to fail.
One bad list can make several labels fail.
#pagebreak()
= Integer inputs and the remaining gap

Let $n>=4$ and take distinct integer sites with no four coplanar.
For $H>=n$ bounding every absolute coordinate, every list of at most
four lifted columns satisfies the inequality on page eleven with
$M=H^50$. Affine independence gives independence after lifting, even
when a shorter list is supplemented by infinity. Use the nonzero
integer determinant of the Gram matrix to bound the inverse.
This is the #link(pm+"Challenge/Annulus/Grid.lean")[Lean grid argument].

If the strengths are nonzero integers of magnitude at most $H$, then
$
 "count" <= exp(C n^(2/3) log H).
$
This applies directly to the count of nondegenerate equilibria in
the integer reduction R3.H2, including systems with additional
singular equilibria.

*Obstruction.* Fix $epsilon>0$. There is $c>0$ such that for all
large $n$ a count above $exp(epsilon n)$ forces an absolute coordinate
or strength above $H=exp(c n^(1/3))$. With real nonzero strengths,
if the grid still fits in this box, more than $c n$ labels have
strength magnitude below $max_i abs(q_i)/H$.
See #link(pm+"Challenge/Annulus/Obstruction.lean")[`Grid.obstruction`]
and #link(pm+"Challenge/Annulus.lean")[`Grid.record_iff`].
The worst case can be tested on tall certified integer arrays in
general position. There is no known small-height representative
at this scale for every record.

*Two limitations.* A bound at every fixed exponential rate would
still allow superpolynomial growth. Also, using every label in (13)
requires control of both geometry and strengths. The
#link("maxwell-axis-obstruction.typ")[sign amplification obstruction]
explains why generalizing the pointwise weight alone faces a
difficulty even for very large counts. It leaves open estimates
that exploit the distribution of weights over the entire fiber.
