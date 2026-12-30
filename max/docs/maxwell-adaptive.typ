#set document(title: "Adaptive conditioning in Coulomb distance gaps")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.67em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= More precision inside a gap

At $N>=2$ distinct sites $p_i in RR^3$ take nonzero signed charges
$q_i$. Off the sites put $d_i=norm(x-p_i)$, $d=min_i d_i$, and
$
 F(x)=sum_i q_i (x-p_i)/d_i^3, quad J=D F(x), quad S(x)=sum_i abs(q_i)/d_i^3.
$
A root is an off-site zero of $F$. For each possible center $p_j$ set
$
 theta_j (x)=max_(i != j) min (norm(p_i-p_j)/d_j,d_j/norm(p_i-p_j)),
 quad delta(x)=1/2 min_j theta_j (x).
$
Thus $0<delta<=1/2$. A distance tie contributes one to its maximum.
If the open annulus about $p_j$ between radii $2^(-h) d_j$ and
$2^h d_j$ contains no site, $delta<=2^(-h-1)$.

*Adaptive count (Lean).* For any integer $L>=0$, the roots satisfying
$
 sigma_"min" (J) >= delta(x)^L S(x) quad (1)
$
number at most $31(100^3+66548^3) N(L+1)^3$. In particular the empty
annulus permits $(h+1)L$ bits of inverse conditioning. Each root can
use its own center, depth, and split of the sites. Nothing bounds the
diameter or prescribes a list of occupied radii. The count also works
when there are other, even nonisolated, roots.

The proof in #raw("Conditioned/Adaptive.lean") uses only one active
label and permits repeated sites. Coincidences contribute zero to
$theta_j$ and a witnessing center must have $theta_j>0$. The definition
at the pole itself is zero, and poles are always excluded.

*What remains (Lean).* Fix any nonnegative integers $A,e$ and put
$L=A N^e$. Polynomial Maxwell is equivalent to a polynomial bound for
just the roots of globally regular arrays admitting a unit $v$ with
$
 norm(J v)<(frac(theta_j (x),2))^L S(x) quad "for every" j.
$
One direction suffices for all labels by choosing a minimizing center.
The reverse reduction adds the count in (1) and uses the known
regularization transfer to the isolated locus. The resulting exponent
is the larger of the residual exponent and $1+3e$. See
#raw("Conditioned.polynomial_iff_residual").

#pagebreak()
= One polynomial, many levels

Here are the main steps of the checked argument. Select any finite
set of the roots in (1). At each root take a witnessing label and
write $a=theta_j (x)$, so the gain is at least $(a/2)^L S$.
Round the reciprocal gain factor up to $2^k$ with
$2^k (a/2)^L<=2$. For $a>=2^(-24)$ the ordinary count at
$25L+1$ bits suffices by #raw("Conditioned.lean").

For the remaining roots use the at most $31N$ charts of
#raw("Packing/Charts.lean"). A fitted chart has center $c$ at a site
within $4d/3$ of $x$. Its cutoff $u<=4d/3$ divides the sites into
inner and outer groups. Outer distances to $c$ are at least $2d/3$.
Set $R_i=norm(y-c)$ on the inner group and $R_i=norm(p_i-c)$ on
the outer group. On $norm(y-x)<=d/8$ put $z_i=norm(y-p_i)^2/R_i^2$.
Then
$
 1/8<=z_i<=12, quad abs(1-z_i)<=64a, quad
 abs(1-z_i) norm(y-p_i)<=64d.
$
Indeed the nearest site and $c$ are both within $a d_j$ of $p_j$,
so $d_j<=2d$. Inner sites are also within $a d_j$ of $p_j$ and for
outer sites $d_j <= a norm(p_i-p_j)$. This is why one common chart
works for different witnessing centers.

Let $m=4L+5$. Replace the inverse cube by $R_i^(-3)$ times the first
$m$ terms of the binomial series for $(1-(1-z_i))^(-3/2)$. The
resulting vector $P$ satisfies
$
 norm(P(y)-F(y)) <= frac(d S(y),2^(2k+2m+32)).
$
The two bounds on $abs(1-z_i)$ pay for the root-specific precision
and the extra inverse distance, respectively. On the sphere of radius
$d / 2^(k+12)$ about $x$ the exact field has norm at least
$d S(y) / 2^(2k+16)$. Thus $norm(y-c)^(2m+4) norm(P(y))$ is
strictly larger there than at $x$, even allowing a factor $2^(2m+4)$
for multiplier variation and eight for $S$. These closed balls are
pairwise disjoint by applying exclusion at the larger radius.

In parabolic coordinates the negative squared score is a polynomial
of degree at most $64L+100$. Each ball lifts to a compact set with
a peak above its own boundary level. The common perturbation in
#raw("peak_bound_levels") gives at most $(64L+100)^3$ such sets.

#pagebreak()
= A directional version under cancellation

The component theorem is a paper argument. A separate Lean proof
of the derivative count follows the corollary. For a nonzero
direction $v$ put $W_v (x,R)=max_(norm(y-x)<=R) abs(v dot F(y))$.
Fix nonnegative integers $a,b,K$ and let
$
 eta=delta^a/16, quad R=eta d, quad tau=2^(-K) delta^b,
 quad f(x)=max_(norm(v)=1) frac(abs(v dot F(x)),W_v (x,R)).
$
All these functions are continuous off the sites. The denominators
are positive by analytic continuation and the singularity at a site.
The directional normalization absorbs cancellations between charges.
The radius and the acceptance threshold both vary with the gap.

*Component theorem.* The number of connected components of $f<tau$
containing a root is
$
 O(N (N(1+a)+b+K)^3). quad (2)
$
All constants are absolute. This paper argument uses the numbered
estimates in #raw("maxwell-doubling.typ"), including its (1) for $8r<=d(x)$.
Use the $O(N)$ open boxes and shells on page two of
#raw("maxwell-conditioning.typ").

*Shell comparison.* On a shell of radius variable $t=norm(x-c)$
let $U$ be the greatest inner distance to its site center $c$ and
$V$ the least outer distance. Use $1/V=0$ when there is no outer site.
Put $gamma=max(U/t,t/V)<1/10$. Then
$
 gamma/12 <= w=(U/t+t/V)/12 <= delta(x) <= gamma/2.
$
Indeed $c$ supplies the upper bound. For an inner center the
observation distance lies between $0.9t$ and $1.1t$. One of $c$ and
a farthest inner site is at distance at least $U/2$ and at most $2U$.
When present a nearest outer site to $c$ is at distance between
$V-U$ and $V+U$ from this inner center. Thus $theta_j>=gamma/3$.
At an outer center the distance to $c$ alone gives $theta_j>=1/2$.

*Box comparison.* Use $w=2^(-10)$. For the dyadic length $l$ in the
box construction we have $d>=0.9l$ and sites $p,q$ with
$norm(x-p)<=3l$ and $l/32<=norm(p-q)<=64l$. For $d_j>6l$ use
the distance from $p_j$ to $p$. Otherwise one of $p,q$ is at
distance in $[l/64,73l]$ from $p_j$. Thus again $w<=delta$.

#pagebreak()
= A variable level on each shell

Let $M=2N$, $A=a M+b$, $H=K+2604M$ and $m=H+8M+10A+4$.
As in the doubling proof use the first $M$ angular layers of each
family to define $g_v^2=v^top G v$, the sum of their squared spherical
$L^2$ norms. On the box the reference radius is fixed. On the shell
it is $t$. By (8) there,
$
 cal(K)^(-1) W_v <= g_v <= cal(K) W_v,
 quad cal(K)=2^(2604M) delta^(-a M).
$
In particular $G$ is positive definite. Take the variable level
$lambda=2^(-H-1) w^A <= tau/(2cal(K))$.

Let $P$ be the vector field truncated to layers $0<=j<m$. We claim
$abs(v dot (F-P))<=lambda g_v/4$. On boxes this follows from (6)
of the doubling proof and its estimate $B_0<=2M g_v$. More explicitly
the relative error is at most $2^(8M-m)$. On shells the recurrence
from its page three works with $rho=gamma$ and $B=gamma^(-M) B_0$.
The full sum over both tails at reference radius is at most
$
 4M 2^M gamma^(-M) frac((2gamma)^m,1-2gamma) g_v
 <= 2^(4M) gamma^(-M) (2gamma)^m g_v.
$
As $gamma<=1/8$, dividing the last coefficient by $(gamma/12)^A$
gives at most $2^(7M-2m+7A)<=2^(-H-3)$. This proves the claim.

Use the single test
$
 P^top op("adj")(G) P < lambda^2 det G. quad (3)
$
Every root passes. By duality, at every passing point
$abs(v dot F)<=5lambda g_v / 4 <= (5tau/8) W_v$ for every $v$.
Thus the passing set is contained in $f<tau$.

In stereographic coordinates with denominator $D=1+u_1^2+u_2^2$,
clear (3) by $t^(6m+2A) D^(2m)$ on a shell. The additional factor
$t^(2A)$ clears the new level since $t w=(U+t^2/V)/12$. The total
degree is at most $16m+4A$ by the degree calculation on page six
of the doubling proof. Boxes need no extra degree. Choose finitely
many components and one witness apiece. A single omitted pole per
shell can miss all its witnesses. Enclose the parameters of the
assigned witnesses in one bounded open box inside each chart domain.
Every passing component maps into one component of $f<tau$.
The polynomial component bound gives (2).

#pagebreak()
= A derivative test at adaptive radii

*Corollary.* For nonnegative integers $a,c$ let $R=delta^a d/16$,
$kappa=delta^c$. The number of roots satisfying
$
 R norm(J^top v) >= kappa W_v (x,R) quad "for every" v quad (4)
$
is $O(N (N(1+a)+c)^3)$. The directional ratio is unchanged by any
fixed invertible linear transformation of the field values.

At such a root $J$ is invertible. As on page seven of the doubling
proof, $T(h)=frac(J^(-1) F(x+R h),R)$ has norm at most $1/kappa$ on
the unit ball, and
$
 norm(T(h)-h)<=14 norm(h)^2/kappa quad (norm(h)<=1/2).
$
Set $B=1+a+c$ and $r=kappa/(32B)$. Then $norm(T(h))>=r/2$
for $norm(h)=r$ and there is no other root inside. Choose the unit
direction $e$ parallel to $T(h)$ and put $v=J^(-top) e$.
At $y=x+R h$ we have $abs(v dot F(y))>=R r/2$.

Write $epsilon=R r/d<=1/(512B)$. Every observation distance changes
by a relative factor between $1-epsilon$ and $1+epsilon$. Thus
$frac(delta(y),delta(x))<=1/(1-epsilon)$. By Bernoulli's inequality,
$
 frac(R(y),R(x)) <= (1-epsilon)^(-a-1) <= 512/511,
 quad frac(kappa(y),kappa(x))<=512/511.
$
In particular the new observation ball lies in the ball of radius
$2R(x)$ about $x$. Doubling gives $W_v (y,R(y))<=2^(8M) R/kappa$,
so $f(y)>=2^(-8M) kappa^2/(64B)$. Formula (2) with
$b=2c$ and $K=8M+9+ceil(log_2 B)$ separates all counted roots.

*Local interpretation.* Suppose the ball of radius $delta^a d/16$
is too large for the test. At smaller radii a regular root eventually
passes (4) for $c>0$. One can also inspect the first $2N-1$
Taylor layers of $T$ using the finite derivative test in the doubling
note. Failure of (4) means that some linear combination grows much
larger on the ball than its first derivative predicts. The combination
can depend on the root. This does not imply a cluster of real roots.

#pagebreak()
= A direct count in physical coordinates

*Signed directional theorem (Lean).* Fix nonnegative integers $a,c$.
At each root choose any site label $j$, integer $h>=0$ with no sites
in the open annulus $2^(-h)d_j<norm(z-p_j)<2^h d_j$, and any
$
 d/2^(a(h+1)+6)<=R<=d, quad kappa>=2^(-c(h+1)).
$
If (4) holds for these choices, the root counts toward a total of
$O(N (N(1+a)+c)^3)$. The labels and both real parameters may vary
independently at every root. See #raw("Directional.responsive_count")
in #raw("Conditioned/Directional.lean") and its imports. The proof
allows zero strengths provided at least one is active. It uses the
pointwise inequality on the closed ball, which also makes sense for
the endpoint $R=d$ with the field totalized at sites.

With $h=a=0$ and $R=d/16$, #raw("fixed_count") gives
$O(N(N+c)^3)$ for $kappa=2^(-c)$. To recover the previous page,
take a minimizing label $j$ and choose $2^h<=frac(1,theta_j (x))<2^(h+1)$.
Then $delta>2^(-h-2)$, so doubling $a,c$ suffices in the theorem.
This is #raw("relative_count"), which permits any witnessing label
with positive $theta_j$.

*Why the test implies regularity.* If $J v=0$, symmetry and (4)
give $v dot F=0$ locally, hence throughout the connected complement
of the sites by analyticity. Multiply by the product of the distance
cubes. The cleared field extends across every pole with value zero.
Its derivative at an active pole is a nonzero scalar times the identity,
forcing $v=0$. Thus every tested root is regular.

*Local estimate.* If $f$ is a scalar harmonic component bounded by
$B$ on a radius $s$ ball, shifting its weighted average gives the
central gradient bound $256 B/s$. Iteration on $m$ nested balls
and $m^m/m!<=4^m$ bound the Taylor error after orders $0,...,m-1$ by
$
 B(2048 norm(z)/s)^m quad (norm(z)<=s/2).
$
The same vector polynomial works simultaneously in every projection.
This is important when different roots require very different output
coordinates.

#pagebreak()
= Counting with a common radial model

After the chart decomposition, write $t=norm(x-o)$ for the distance
to a block center $o$. In one block, the same inner sites lie within
$t/2^(g+17)$ and the rest at distances at least $2^(g+16)t$ from $o$.
The depth $g$ varies with $x$. Moving to the fitted center costs at
most 21 octaves of the original gap. The two transition bands use
finite covers by displaced annuli with no inner sites, so there are
still $O(N)$ blocks. In each block the test yields
$
 norm(J^(-1) F(y))<=2^k t quad (norm(y-x)<=t/2^(l+6)),
 quad l<=k,
$
with $(k+132N l)/(g+1)<=L=O(N(1+a)+c)$.

Put $D=2^(g+14)$. Propagate a unit projection of $J^(-1)F$ to the
spheres of radii $D t,t/D$ about $o$. The initial enlargement costs
$132N l$ bits. At most 257 applications of the physical doubling
estimate per octave suffice by joining directions along two segments
through a suitable transverse vector. A common bound on both spheres is
$
 B=2^(k+132N l + 132N dot 257(g+15)) t.
$
In displacements $z$ from $o$, write the projected field as
$U(z)+norm(z)^(-1)V(z/norm(z)^2)$. The outer field $U$ is harmonic
on the larger ball. The Kelvin transform $V$ of the inner field is
harmonic on the radius $D/t$ ball. The maximum principle on the two
balls gives $norm(U)_infinity<=2 B$ and $norm(V)_infinity<=4 B t/D$.
Indeed the two suprema $A,H$ satisfy $A<=B+H/(D t)$ and
$D H/t<=B+A$. Truncate both Taylor series at degree $m-1$.
For $t/2<=norm(z)<=2t$ the total error is at most
$8B 2^(-(g+1)m)$.

Take $m=4L+132N dot 257 dot 15+48$ and $rho=t/2^(3k+42)$.
The error is at most $rho/8$. The local estimate at order two bounds
the error from the identity in inverse derivative coordinates by
$norm(y-x)/8$ within $2rho$. Thus the radius $rho$ balls are disjoint.
After clearing by $norm(z)^(2m+4)$, the common model is
$P(z)+norm(z)^3 Q(z)$, with degrees at most $3m+4$. It points outward
in each root's own output coordinates on the outer half of its ball.
This survives a common small addition of pure powers of degree $3m+8$
to $P$. The signed index formula forces a zero in each ball. Squaring
the component equations leaves pure leading powers, so the count is
at most $(6m+16)^3$ per block.

#pagebreak()
= What a failing test can hide

*An isolated real root.* Put equal positive charges on each antipodal
coordinate pair $plus.minus e_i$, using strengths $2+epsilon,1,3$
respectively with $epsilon>0$. At the origin $delta=1/(2 sqrt(2))$
and the field derivative is diagonal with entries
$-4epsilon,6+2epsilon,-6+2epsilon$. On the first axis the other two
field components vanish identically, while the first is
$
 2t (4(1+t^2)^(-3/2) - 2(2+epsilon)/(1-t^2)^2).
$
At zero parameter the transverse derivative is invertible. The
implicit function theorem with parameters $t,epsilon$ therefore
puts every nearby root on this axis. The displayed parenthesis is
strictly negative for $abs(t)<1$ when $epsilon>0$. A fixed small
ball contains no second real root, uniformly as $epsilon$ decreases.
Nevertheless (4) fails at any fixed $a,c$ for all sufficiently small
$epsilon$, by taking $v=e_1$ and evaluating the field at $t=R$.
The field there has a nonzero limit. The two other zeros of the
complexified axial germ have $t^2=-epsilon/7+O(epsilon^2)$, by
the implicit function theorem in $t^2$.

*A necessary analytic obstruction.* At a regular root let $R$ and
$kappa$ be as in (4), and set
$T(h)=J^(-1)F(x+R h)/R$. Suppose on the complex ball of radius $r>1$
this germ extends holomorphically with norm bounded by $B$. Applying
the one-variable Cauchy estimate along each complex line bounds the
sum of all terms above degree one on the real unit ball by
$B/(r(r-1))$. Since $T(0)=0$ and $D T(0)=I$, failure of (4)
requires
$
 B > r(r-1) (1/kappa - 1).
$
Indeed $norm(T)<=1/kappa$ on the real unit ball is equivalent to
(4) by duality. This obstruction concerns normalized analytic growth.
Even the six positive sites above can make it arbitrarily expensive
at a root separated from every other real root.

#pagebreak()
= A complex neighbor or an arc of small field

Here is a quantitative alternative at a single regular root. Write
$0<lambda<=mu<=nu$ for the singular values of $J$. Rotate orthonormal
coordinates at the root so that $J$ is diagonal with the first
coordinate corresponding to $lambda$ in absolute value. Put
$
 H=512 S/d, quad r=mu/(8H), quad B=lambda+2H r.
$
Either there is a second zero of the local holomorphic field at
complex distance at most $2r$, or there is a real analytic arc
$(t,u(t))$ through the root, $abs(t)<=r/2$, with
$
 norm(u(t))<=r/4, quad norm(F(t,u(t)))<=B^(2/3) lambda^(1/3) abs(t).
$
The coordinates here are centered at the root. Failure of (4) implies
$lambda<3 kappa S$ by the mean value theorem, since the derivative
on the observation ball has norm at most $2(16/15)^3 S$.
Thus if $mu/S$ stays bounded below, failure for small $kappa$ forces
a complex neighbor or an arc of small field at a definite fraction
of the clearance. If $mu/S$ is itself small, trace zero implies
$nu<=lambda+mu$.

*Proof.* Complexify each displacement $Y=x-p_i+z$ using the bilinear
dot product and the square root positive at $z=0$. On $norm(z)<=d/8$,
$norm(Y)<=9 d_i/8$ and $abs(Y dot Y-d_i^2)<d_i^2/2$.
Differentiating $Y (Y dot Y)^(-3/2)$ twice gives three terms of norm
at most $3 norm(Y) abs(Y dot Y)^(-5/2)$ and one of norm at most
$15 norm(Y)^3 abs(Y dot Y)^(-7/2)$. Their sum is at most
$512 d_i^(-4)$, proving the Hessian bound $H$. Since $mu<=2S$,
the radius $2r$ is admissible.

Write $F=J z+E(z)$ and let $A$ be the transverse diagonal block of
$J$. For $abs(t)<=r$, $norm(u)<=r$ the map
$u |-> -A^(-1) E_perp (t,u)$ has norm at most $2H r^2/mu=r/4$
and derivative norm at most $2H r/mu=1/4$. Iteration from zero
converges uniformly to a holomorphic graph, real on real inputs.
Only the first component $g(t)$ of the field remains. We have
$abs(g'(0))=lambda$ and $abs(g(t)/t)<=B$ by the boundary estimate
and maximum modulus. Unless a second zero exists,
$log(B / abs(g(t)/t))$ is nonnegative harmonic on the disk.
On its half disk the Poisson kernel is at least one third of its
central value. Exponentiating the resulting lower bound proves
the assertion.

#pagebreak()
= When a complex cluster is forced

Consider converging real arrays with the same labels, with regular
roots $x_k -> x$ away from all limiting sites. Suppose (4) fails
there with $kappa_k -> 0$, using any observation radii
$0<R_k<=d(x_k)/16$. Then the limiting derivative is singular.
Indeed the derivatives are bounded by a common $C$ throughout
the observation balls. Failure gives unit vectors $v_k$ with
$
 norm(J_k^top v_k)<kappa_k frac(W_(v_k) (x_k,R_k),R_k) <= C kappa_k .
$
Each maximum uses the corresponding field, zero at $x_k$.
In particular this applies to exponents tending to infinity in
$kappa=delta^c$, since $delta<=1/2$.

Assume the limiting derivative is nonzero and the limiting root
is isolated over the reals. The derivative is symmetric and trace
free, so its rank is two. In fixed orthonormal coordinates write
$(t,u)$ for the kernel coordinate and its two perpendicular
coordinates at the limiting point. Solve the two perpendicular
field equations for $u$ in terms of $t$ and the array parameters.
The analytic implicit function theorem applies also to the
complexification. Each squared distance is nonzero near this
base point and uses the holomorphic square root positive at the
base point. The resulting graph is real on real data.

The remaining component becomes a scalar germ $g(t)$ depending
analytically on the parameters. At the limit its first derivative
vanishes by the kernel condition. It is not identically zero by
real isolation. Let $m>=2$ be its order. On a sufficiently small
complex circle about zero, Rouché's theorem gives exactly $m$
zeros counting multiplicity for all sufficiently late arrays.
All these zeros converge to zero by applying the argument on
smaller circles. The selected regular root is simple in this
description by the invertible transverse block. Hence at least
one *other* complex root approaches it. If $m$ is even, conjugation
forces another real root. The six-site example has $m=3$.

This conclusion requires a compact limiting configuration and
excludes a zero derivative or a limiting curve. It provides no
uniform estimate for the number of such clusters.

#pagebreak()
= How a split affects the two tests

Split an active charge $q$ at $p$ into $t$ at $p+s e$ and $q-t$ at
$p$, with $norm(e)=1$. Here $t$ is first taken large and positive
and then $s$ small and nonzero. At any regular root of the original
array, the continued root converges to it. For fixed $t$ the field
and derivatives converge locally uniformly away from the original
sites. If the original array has at least two distinct sites, the
gap factor at the continued root converges to the old positive one.
This follows from the distance formula, taking a zero contribution
from the coincident labels.

The slope $S$ instead tends to a value growing linearly in $t$.
Consequently (1) fails for any prescribed $L$ on all inherited roots
of a finite regular family after this choice of parameters. For (4)
the directional ratios converge to the original ones uniformly over
the unit sphere of directions. The observation balls stay off the sites
and the limiting denominators have positive minimum on that sphere.
Any strict directional margins survive the split.

*The extra root.* Write $c=sqrt(t/(t-q))$, so $c!=1$. In units of
$abs(s)$ the distances to the shifted and retained sites tend to
$c/abs(1-c)$ and $1/abs(1-c)$ by #raw("Record.birth_asymptotic").
Their inverse-cube masses $m_1,m_2$ satisfy $m_2/m_1 -> c$.
All other masses remain bounded. For unit axes $u,v$ let $P_u$
project onto $u$ and put $B=m_1 P_u-m_2 P_v$, $D=m_1-m_2$.
For every vector $w$ direct expansion gives
$
 norm((D I-3B)w)^2=D^2 norm(w)^2+3 norm(B w)^2
   +6m_1 m_2 norm((P_u-P_v)w)^2 .
$
Thus the pair supplies at least $abs(D)$ in minimum gain. The
remaining terms cost at most twice their total mass. Choosing the
farther of the two sites as center gives
$
 liminf_(s->0) frac(sigma_"min" (J),S) >= frac(abs(1-c),1+c)
 > frac(abs(1-c),2 max(1,c)) >= limsup_(s->0) delta.
$
Hence the extra root passes (1) strictly even at $L=1$.

#pagebreak()
= A sharp obstruction on record inputs

*Record theorem (Lean).* Let $M(N)$ be the largest number of isolated
roots at $N$ distinct sites with nonzero real charges. Fix any
$N>=1$, positive integer $L$, nonnegative integers $H,h$, and
$epsilon>0$. There is an array at $N+1$ distinct sites with
integer coordinates and nonzero integer strengths, in general
position, with nonzero total charge, having the following properties.

- Exactly $M(N)+1$ roots exist, all regular. They lie together in
  a connected subset of $norm(F)<epsilon d S$ off the sites.
- For every exponent $1<=k<=L$ the adaptive test (1) accepts exactly
  one root, the same one throughout. At each of the other $M(N)$
  roots even the operator norm is less than $delta^L S$.
- The ordinary test $sigma_"min" (J)>=2^(-H) S$ fails everywhere
  on the root set. All sums of strengths with coefficients in
  $0,...,h$ are distinct for distinct coefficient vectors.

See #raw("Challenge/Record/Adaptive.lean") and its supporting files.
Start with a globally regular maximizer of nonzero total charge.
Choose a common small tolerance for the dominant opposite pair.
At the old roots the gap factors on the duplicated array have a
positive lower bound, so the tolerance can also be made smaller
than every $delta^L$ there. The split and connection results give
the exact count with a stable common low-field region. The strict
pair inequalities persist at all old branches, while the strict gain
inequality on the newborn follows from the two-projector identity.
Open continuation and joint count stability allow integer
approximation after positive dilations. Distances and inverse-cube
masses each acquire common factors, preserving all tests.

*Reduction (Lean).* Even counting just the failures on records of
this form preserves every possible polynomial exponent. The precision
budget $L(N+1)>=1$ can grow arbitrarily fast. A bound $C n^d$ for
those failures yields $M(N)<=C(N+1)^d$ for $N>=3$ by the construction.
The reverse implication is immediate by inclusion. The formal
#raw("Record.power_iff_flat") also allows arbitrary positive pair
and component tolerances depending on the site count.

#pagebreak()
= The directional limit at birth

Use $rho=s/(1-c)$ and $z=(x-p)/rho$. The newborn tends to $e$ in
these coordinates. Multiplying the field by $rho abs(rho)$ and taking
$s->0$ at fixed $t$ gives
$
 t (K(z+(c-1)e) - c^(-2) K(z)), quad K(z)=z/norm(z)^3 .
$
The remaining terms converge to zero with all derivatives near $e$.
Divide by $t(c-1)$ and let $t$ increase. On the closed ball of
radius $1/4$ about $e$ the limit, also in $C^1$, is
$
 D K(z)e+2 K(z).
$
Its derivative at $e$ is $-(I-3P_e)$, invertible. Indeed the
derivative at $e$ before passage to the limit is
$-c^(-3)(I-3P_e)$ in the divided two-site model.

Thus for all sufficiently large $t$ and then sufficiently small
$abs(s)>0$, the normalized derivative has minimum gain at least
$1/2$ at the newborn and its norm is bounded above by a common
constant $C$ throughout a ball of radius $1/8$ around that root
in $z$ coordinates. The clearance there tends to $min(c,1)$ in
these units as $s->0$. The observation radius from (4) is smaller
than $1/8$ in these units for small $s$. The mean value theorem
then bounds every directional ratio in (4) from below by
$1/(2C)$, since the field vanishes at the root. Scalar rescaling of
the field and the uniform change of spatial scale leave these ratios
unchanged. For any positive exponent in $kappa$ the newborn therefore
passes (4) strictly, because its gap factor tends to zero in the
iterated limit.

The split tests the difference between absolute mass normalization
and directional normalization on a common physical example. It does
not answer how many roots an original array can have with very poor
directional ratios. The local six-site example also warns that a
proof by real clustering would need information beyond failure of
the directional estimate at a single root.
