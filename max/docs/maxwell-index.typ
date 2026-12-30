#set document(title: "The signed Coulomb index at nonzero mass or dipole")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let sign = math.op("sgn")

= The signed Coulomb index

Fix $N>=1$ distinct sites $p_i in RR^3$ with nonzero real charges
$q_i$. Let $Z$ be the zeros away from the sites of the field
$
  F(x)=sum_i q_i (x-p_i)/norm(x-p_i)^3, quad
  Q=sum_i q_i, quad P=sum_i q_i p_i.
$
Call a zero regular if $det D F(x) != 0$. Use the determinant sign of
the *field* derivative. Since $F$ is the negative gradient of the
Coulomb potential, using the potential Hessian would reverse each sign.

*Theorem.* If every equilibrium is regular and either $Q != 0$ or
$P != 0$, the set $Z$ is finite and
$
  sum_(x in Z) sign(det D F(x)) + sum_i sign(q_i) = sign(Q). quad (1)
$
Here $sign(0)=0$. For a neutral system the dipole $P$ is independent
of the choice of origin. The nonzero moment and the distances between
sites may be arbitrarily small.

== Counting just one sign

Let $m_+$ and $m_-$ count the two signs. Put
$Delta=sign(Q)-sum_i sign(q_i)$. Then
$
 m_+ - m_- = Delta, quad
 abs(Z) = abs(Delta)+2 min(m_+,m_-).
$
For positive charges the full count is $N-1+2m_+$. A positive field
determinant adds one zero of each sign to the required excess of
$N-1$ negative determinants. Negating all charges exchanges the two
signs. For mixed charges the site signs sum to a number between $2-N$ and $N-2$, so $abs(Delta)<=N-1$
for every configuration covered by (1). The remaining task is to
bound the number of pairs.

*Proof strategy.* Multiplication by the distance cubes adds one
regular zero at each site. Its sign is the sign of that charge.
For nonzero mass the resulting field points outward after scaling by
$Q$. For a nonzero dipole at zero mass a different test works. We
insert exactly one extra positive zero in the exterior and then
switch to the identity. Subtracting the extra index gives zero.

The proof of (1) is formalized in #raw("Index/Signed.lean") as
#raw("signed_balance"). Page five gives a three-site counterexample
when both moments vanish.

#pagebreak()
= A signed count for the identity at infinity

Suppose $g:RR^3 -> RR^3$ is $C^2$, agrees with the identity off a
compact set, and has a finite regular zero set $S$. We show
$
 sum_(x in S) sign(det D g(x)) = 1. quad (2)
$
Take a nonnegative smooth bump $b$ on the line, equal to one near
zero. Its support may be chosen arbitrarily small. Put
$
 T(y)=product_(j=1)^3 b(y_j), quad B(t)=integral_0^t b(s) dif s.
$
The determinant for the three functions $B(g_(j)(x))$ equals
$T(g(x)) det D g(x)$. Replace each row in turn by the row for
$B(x_j)$. Each difference of determinants, up to a cyclic permutation,
is a Jacobian with first function $f$ compactly supported and remaining
functions $h,k$ of class $C^2$. Its integral vanishes since
$
 nabla f dot (nabla h times nabla k)
 = "div" (f (nabla h times nabla k)).
$
Indeed the mixed derivatives cancel and each remaining total derivative
has integral zero by integration by parts. The final determinant is
$T(x)$. All the differences are integrable, so
$
 integral_(RR^3) T(g(x)) det D g(x) dif x = integral_(RR^3) T(y) dif y.
$

== Localizing the target

For each zero choose a disjoint open neighborhood on which $g$ is
a diffeomorphism onto an open set containing zero, with determinant of
fixed sign. The map is proper since it equals the identity near infinity.
The image of the closed complement of the neighborhoods is therefore
closed and misses zero. Choose the support of $T$ in the common target
neighborhood avoiding that closed image.

The change of variables on each branch gives its orientation sign
times the integral of $T$. Summing the branches and cancelling the
positive integral gives (2), also excluding an empty zero set.
This is #raw("Index.signed_count") in #raw("Index/Degree.lean").

Suppose a $C^2$ map $G$ with a finite regular zero set satisfies
$x dot G(x)>0$ outside a ball. Apply (2) after a smooth cutoff to
the identity. On the transition annulus the scalar
product with $x$ stays positive under convex interpolation. The map
and all its derivatives at the original zeros are unchanged.

#pagebreak()
= The sites and the far field

Write $d_i=norm(x-p_i)$, $L=product_i d_i^3$ and form
$
 G(x)=sum_i q_i (product_(j!=i) d_j^3)(x-p_i).
$
The distance cube is $C^2$ everywhere. Indeed the gradient of
$norm(v)^3$ is $3 norm(v) v$. The latter has zero derivative at zero
and its derivative off zero has norm at most $6 norm(v)$.
At $p_i$ all other summands vanish to first order. Thus
$
 G(p_i)=0, quad D G(p_i)=q_i (product_(j!=i) norm(p_i-p_j)^3) I.
$
Off the sites $G=L F$, so it has just the physical zeros there.
At each such zero $D G=L D F$ with $L>0$. This proves the left side
of (1) counts the zeros of $G$ with signs.

== Two tests in one coordinate system

Set $r=norm(x)>0$, $y=x/r^2$. Define
$
 b_(i)(y)&=(1-2p_i dot y+norm(p_i)^2 norm(y)^2)^(-3/2), \
 M(y)&=sum_i q_i b_(i)(y) p_i, quad T_(k)(y)=sum_i q_i (1-k p_i dot y)b_(i)(y).
$
These functions are smooth near zero. Differentiating there gives
$
 M(0)=P, quad T_(k)(0)=Q, quad D T_(k)(0)y=(3-k) P dot y.
$
Since
$b_(i)(y)=r^3/d_i^3$ away from the sites,
$
 r^3 F(x) = (sum_i q_i b_(i)(y)) x - M(y), quad
 x dot (r^3 F(x)) = r^2 T_(1)(y).
$
For $Q!=0$ this makes $Q G$ strictly outward beyond some radius.
Its zeros form a compact set. They are isolated by regularity,
hence finite. Applying (2) gives signed count one for $Q G$.
Scaling back multiplies this by $sign(Q)$ in dimension three.
This proves (1) in the nonzero mass case.

The Lean proof takes finiteness directly from the finite isolated
locus in #raw("Lift.lean"). Regularity puts every physical zero in
that locus. The compactness argument also works in the dipole case
once the next exterior estimate is established.

#pagebreak()
= The extra zero for a neutral dipole

Suppose $Q=0$ and $P!=0$. For each $x!=0$ the linear map
$
 B_x v = 2 (x dot v)x - r^2 v
$
is $r^2$ times a half-turn about the line through $x$. It fixes the
radial direction up to this scaling and reverses both transverse
directions. Its determinant is $r^6>0$.

*An angular test.* Direct expansion of the formula on page three gives
$
 (B_x P) dot (r^3 F(x))
 = r^2 ((x dot P) T_(2)(y) + P dot M(y)).
$
Now $T_(2)(y)=P dot y+o(norm(y))$. Multiplication by $x dot P$
costs at most $r norm(P)$, and $r norm(y)=1$. Thus the expression
in parentheses is
$
 (x dot P)^2/r^2 + norm(P)^2 + o(1).
$
The error is uniform in direction because it comes from the derivative
at a single point. Choose $R>0$ beyond the sites so that
$(B_x P) dot G(x)>0$ whenever $r>=R$. In particular, no zeros remain
there, and the regular zero set is finite.

== A polynomial exterior

Let $A=(R+2)P/norm(P)$ and $E(x)=B_x (x+A)$. Keep $G$ on $r<=R$,
use $E$ on $r>=R+1$, and interpolate by a smooth convex combination
in between. On the closed transition annulus both maps have positive
pairing with $B_x A$. For the exterior map the pairing is
$
 (B_x A) dot E(x)=r^4 A dot (x+A)>0
$
because $r<norm(A)$. In the region $r>=R+1$ the only zero of $E$ is
$-A$, since $B_x$ is invertible there. At that point
$D E(-A)=B_(-A)$, with positive determinant. Finally,
$
 x dot E(x)=r^2 x dot (x+A)>0 quad "for" r>norm(A).
$
Cut off to the identity beyond this radius. By (2) the resulting
signed count is one. Removing the extra positive zero leaves zero
for $G$, proving (1). The same argument works for any $C^2$ map
with a finite regular zero set satisfying the angular test at infinity. See
#raw("signed_count_dipole") in #raw("Index/Signed/Correction.lean").

#pagebreak()
= What happens when both moments vanish

Let $e$ be a unit vector, put charges $+1$ at $e$ and $-e$, and put
charge $-2$ at the origin. Both $Q$ and $P$ are zero. This system
has *no equilibria*. Its site signs sum to one, so (1) would fail.

Write $a=norm(x-e)^(-3)$, $b=norm(x+e)^(-3)$ and $c=norm(x)^(-3)$.
A zero off the sites would satisfy
$
 (a+b-2c)x=(a-b)e.
$
If the left coefficient vanishes then $a=b=c$, impossible since
the mean of the squared distances to the endpoints is $norm(x)^2+1$.
Otherwise $x=t e$. By oddness we may take $t>0$. For $0<t<1$ the
axial field is
$
 -(1-t)^(-2)+(1+t)^(-2)-2t^(-2)<0.
$
For $t>1$ it is
$
 (t-1)^(-2)+(t+1)^(-2)-2t^(-2)
 = (2(3t^2-1))/(t^2(t^2-1)^2)>0.
$
This is #raw("neutral_example") in #raw("Index/NeutralExample.lean").
Global regularity holds vacuously.

== A consequence for isolated counts

The one-site theorem in #raw("OneSite.lean") allows any additional
full-measure condition on the displacement. Moving a prescribed site
$j$ by $h$ changes $P$ to $P+q_j h$. Exactly one displacement can make
this zero. We can therefore retain at least the initial isolated count
in a prescribed neighborhood of the old isolated locus while making
all equilibria regular and the dipole nonzero. All charges stay fixed.
The comparison concerns total counts over the chosen neighborhood.

Consequently, to prove a polynomial bound for all isolated equilibria
it suffices to bound the smaller orientation class for regular systems
with nonzero dipole. Formula (1) bounds the total by twice that
smaller count plus $N-1$. See #raw("Index.lean") and
#raw("Index/Reduction.lean") for the formal reduction.
It applies even when the initial field has nonisolated zeros or
vanishing first two moments.
