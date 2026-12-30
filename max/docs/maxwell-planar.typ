#set document(title: "Regularizing all equilibria in the site plane")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let board = "https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R1.lean"
#let sgn = math.op("sgn")

= Regularizing all equilibria in the site plane

Take $n$ distinct noncollinear sites $p_i$ in an affine plane $E$ in
$RR^3$, with arbitrary nonzero real strengths $q_i$. Put
$
  V(z)=sum_i q_i/norm(z-p_i)
$
off the sites. Write $U=V|_E$. A zero of $nabla U$ is an equilibrium
of $V$ by reflection. A configuration is *regular* if the spatial
Hessian of $V$ is invertible at every equilibrium, anywhere in $RR^3$.

*Theorem.* There are only finitely many equilibria in $E$. Denote
their number by $m$. Given any open set in $E$ containing these
points, there is a regular configuration of distinct sites spanning
$E$, with nonzero strengths and
$
                N <= n ceil(n/2)                                    quad (1)
$
sites, having at least $m$ equilibria in that open set. All the new
sites can be arbitrarily close to the old sites. If the old sites
are concyclic, or all the strengths have the same sign, we can keep
*every site fixed* and change the strengths arbitrarily little.

In general we use one family of translates of the entire array.
Each old site splits into the same number of sites, preserving its
total strength up to an arbitrarily small error. The new strengths
may have either sign. The lower bound is for the sum over disjoint
neighborhoods. An individual neighborhood may lose its equilibrium.

== The polynomial question

In #link(board)[the open-math-agents reduction R1, hypothesis H1],
one asks for a bound $C n^d$ on the in-plane count under the global
regularity assumption. By (1) this implies the unrestricted bound
$C (n ceil(n/2))^d$ on that same count, even allowing equilibria
nonisolated in space. The reverse implication is immediate. This
does not bound the pairs outside the plane in H2.

For comparison,
#link("https://arxiv.org/pdf/2609.03965#page=2")[Enciso and
Peralta-Salas, Theorem 1.1] bound the count in space where
$sum_i q_i/norm(z-p_i)^3 != 0$. The in-plane finiteness argument
below includes points where this sum vanishes.

Lean checks #link(base+"Challenge/Planar/Translated.lean")[the transfer and the equivalence with R1.H1].

#pagebreak()
= Finiteness within the plane

Identify $E$ with $CC$, and write $a_i$ for the sites. Complexify the
two coordinates as $z,w$, with $w=overline(z)$ on the real plane.
Put $D_i=(z-a_i)(w-overline(a_i))$. Away from the coordinate
divisors, the planar critical equations on the real slice are
$
 sum_i frac(q_i,(z-a_i)sqrt(D_i)) = 0, quad
 sum_i frac(q_i,(w-overline(a_i))sqrt(D_i)) = 0.                 quad (2)
$
These are the two complex partial derivatives, up to a common factor.
Initially the square roots are positive.

*Elimination.* For each equation separately multiply its left side
over all signs of the radicals. This gives a rational function,
since the product is invariant under every sign flip and only even
powers of the radicals remain. Clear denominators using powers of
the coordinate factors. The resulting polynomials are nonzero.
Indeed as $z -> a_1$ with fixed admissible $w$, the first term
dominates all others in either equation. Away from the divisors a
zero of either polynomial yields the corresponding equation for
*some* signs. The two choices need not agree.

Strip all factors $w-overline(a_j)$ from both polynomials. Infinitely
many real equilibria would give common roots at infinitely many
distinct $z$. Over $CC(z)$ the two polynomials in $w$ would then
have a common factor of positive degree. Otherwise clearing the
denominators in a Bézout identity would give a nonzero polynomial
in $z$ vanishing at all these points. A monic common factor has a
root in $w$ for every $z$ outside a finite set, excluding poles of
its coefficients and the two quotients. Its evaluations at all
$overline(a_j)$ are nonzero rational functions, so we can also
avoid the coordinate divisors.

*Contradiction.* Take such common roots with $z -> a_1$ and $w$
converging on the Riemann sphere. If its limit is not a conjugate
site, the first term dominates in the first equation, also at infinity
where all factors $abs(w-overline(a_i))$ are comparable. The same
holds if $w -> overline(a_1)$. If $w -> overline(a_j)$ for $j != 1$,
set $u=abs(z-a_1)$ and $v=abs(w-overline(a_j))$. The first equation
forces $u^(-3/2) = O(v^(-1/2))$ and the second forces
$v^(-3/2)=O(u^(-1/2))$. Multiplication gives $1=O(u v)$, impossible.

#pagebreak()
= How many translates are needed?

At each in-plane equilibrium define its order $k$ by the first
nonconstant homogeneous term of $U$, of degree $k+1$. We show
$k<n$ and, if the sites are not concyclic,
$
                         2k+1 <= n.                                  quad (3)
$
These estimates also give a direct bound on how far one must look
for that first term.

Take the equilibrium as origin. Put $u_i=p_i/norm(p_i)^2$ in the
plane and $d_i=q_i/norm(p_i)$. In complex notation near zero,
$
 U(z)=sum_i d_i (1-overline(u_i) z)^(-1/2)
                   (1-u_i overline(z))^(-1/2).
$
The binomial coefficients in each factor are nonzero. The two
complex coordinates are an invertible linear change of the real
coordinates after complexification. Hence vanishing in degrees
one through $k$ says exactly that
$
        sum_i d_i Q(u_i) = 0
$
for every real polynomial of degree at most $k$ with $Q(0)=0$.
This cannot hold through degree $n$, by taking a product of lines
through the origin and the other $n-1$ points, one line per point,
all avoiding a chosen $u_i$. Thus the first nonconstant homogeneous
term exists and its degree is at most $n$.

Add the origin with weight $-sum_i d_i$ if that weight is nonzero.
The resulting $m'$ points with nonzero weights annihilate every
polynomial of degree at most $k$. They are noncollinear when the
sites are noncollinear and nonconcyclic. Indeed a line
$u dot b=c$ containing the $u_i$ would give
$p_i dot b=c norm(p_i)^2$ for all $i$, a line or a circle.

Suppose $m'<=2k+1$. Choose a point $a$ of the set such that every
line through $a$ contains at most $k$ other points. Any point works
unless a line contains at least $k+2$ points, in which case choose
$a$ off that line. List the other points in contiguous groups by
their lines through $a$, padding at the end to $2k$ places with
blanks. Pair places $j$ and $j+k$ for $1<=j<=k$. No group contains
both places. Each pair can thus be covered by a line missing $a$.
The product of the line equations separates $a$, a contradiction.
Consequently $2k+2<=m'<=n+1$, giving (3).

#pagebreak()
= Changing strengths on fixed sites

*Generic regularity.* Keep any distinct sites spanning the plane,
identified with $RR^2$. Almost every vector of strengths gives a
regular configuration. Here is the argument with $N$ sites. For a
spatial point outside $E$, the map from strengths to the field is
onto $RR^3$ because the displacements span. The same holds within
$E$ for the restricted field with values in $RR^2$. In each open
domain of dimension $d=3$ or $2$, away from the sites, the zero
set in positions and strengths is therefore a smooth manifold of
dimension $N$. By Sard's theorem almost every strength vector is a
regular value of the projection. Its differential has kernel exactly
the null space of the spatial or planar field derivative. Thus that
derivative is invertible at every corresponding root.

In the plane the Hessian splits into the planar block and the normal
entry $-sum_i q_i/norm(z-p_i)^3$. To exclude a zero normal entry,
adjoin this last equation to the planar field. The strength columns,
up to nonzero factors and signs, are $(z-p_i,1)$, spanning $RR^3$.
The incidence now has dimension $N-1$, so its projection is null.
We may also avoid all zero strengths.

== A root with nonzero planar Hessian

At each such root $a$ take independent planar directions $u,w$
with $D^2 U(a)u!=0$. For almost every strength variation $W$,
$nabla W(a)$ avoids the line spanned by $D^2 U(a)u$, simultaneously
at all these roots. Solve
$
          nabla (U+s W)(a+r u+y w)=0
$
locally for $(s,r)$ as functions of $y$, starting from $(0,0)$.
The two columns just identified give the invertible partial
derivative. By planar isolation $s(y)!=0$ for small $y!=0$.
The continuous function $abs(s(y))$ therefore takes every
sufficiently small positive value $t$ on each side of zero.

Thus $U+t W$ and $U-t W$ together have at least two roots per
old point in disjoint small neighborhoods. A common sign retains
at least the original count. For almost every $W$, both choices are
also regular for all $t=1/j$, $j>=1$, by countable intersection and
the invertible affine changes of strength parameters. This proves
the fixed-site assertion when every planar Hessian is nonzero, in
particular for same-sign charges since $Delta U=sum_i q_i/norm(z-p_i)^3$.

#pagebreak()
= The circle exception keeps every site fixed

Suppose all sites lie on the unit circle, after a similarity. For a
point $z$ in the plane, direct differentiation gives
$
             (1-norm(z)^2) Delta U - 2 z dot nabla U = U.             quad (4)
$
See also #link("maxwell-circles.typ")[the circle argument]. Only roots with
zero planar Hessian remain to be treated. At such a root $a$,
(4) gives $U(a)=0$. Write the first term as $P(z-a)$,
homogeneous of degree $d=k+1>=3$.

We claim that $p(theta)=P(cos theta,sin theta)$ has at least four
zeros on the circle, all simple. Off the unit circle, the terms of
degree $d-2$ in (4) give $Delta P=0$, so $p''+d^2 p=0$. On the
unit circle, take $a=(1,0)$. The terms of degree $d-1$ give
$
                    x Delta P + P_x = 0.
$
The coefficient of $y^d$ in $P$ is nonzero. Otherwise the lowest
power $x^j$ occurring would have $j>=1$, and its coefficient times
$j^2$ would survive at power $j-1$. In polar coordinates this equation
becomes, with $c=cos theta$,
$
                (c p')' + d(d+1)c p=0.
$
On each of the two semicircles cut by $c=0$ there are no endpoint
zeros and every interior zero is simple by ODE uniqueness. Both
$integral c p$ and $integral c p sin theta$ over that semicircle
vanish. Indeed $1$ and $sin theta$ solve the same equation at degrees
zero and one, and integration by parts has zero boundary terms.
Since $c$ has constant sign and $sin theta$ is strictly monotone
inside, fewer than two zeros contradict these two identities. With
a single zero $theta_0$, test against $sin theta - sin theta_0$.

If $p$ has $2r$ simple zeros, the gradient on the unit circle is
$e^("i" theta)(d p+"i"p')$ in complex notation. The factor in
parentheses winds $-r$ times, crossing the positive imaginary axis
clockwise at the $r$ zeros where $p'>0$. Thus the gradient never
vanishes there and winds $1-r != 0$. On a small circle about $a$
this winding persists for $nabla U$ and under every small strength
perturbation. A nonvanishing field on the disk would have boundary
winding zero. These roots therefore persist for either sign on the
preceding page, completing the fixed-site assertion.

#pagebreak()
= One family of translates for all orders

Take disjoint small neighborhoods of all $m$ old roots in the
prescribed open set, with closures off the sites. For $m=0$ use
generic regularity. Otherwise let $K=max k$ over the roots. We will
use $n(K+1)$ sites, proving (1) by (3) and the fixed-site result
on a circle. All orders will use the same translates and weights.

Set $lambda=2^(K+1)$ and take $K+1$ independent fair signs
$sigma_1,dots,sigma_(K+1)$. Put $sigma_0=1$. At the nodes
$b_j=j$, $0<=j<=K$, solve the Vandermonde system
$
    sum_(j=0)^K w_j b_j^r=sigma_r lambda^(2r^2), quad 0<=r<=K.        quad (5)
$
For $0<=d<=K$ put
$
  A_d (X)=sum_j w_j (X+b_j)^d
        =sum_(r=0)^d binom(d,r) sigma_r lambda^(2r^2) X^(d-r).       quad (6)
$
Use the first expression to define $A_(K+1)$ as well.

== Signs on entire intervals

Put $R_j=lambda^(2j+1)$. For $1<=d<=K$ the constant term
dominates when $abs(X)<=R_(d-1)$, and the leading term dominates
when $abs(X)>=R_d$. Indeed the absolute ratio of each other term
to the indicated dominant term is at most $binom(d,r) lambda^(-a)$,
where respectively
$
  a=(d-r)(2r+1) quad (r<d), quad
  a=r(2(d-r)+1) quad (r>0).
$
Both gaps are positive integers. The sum of ratios is bounded
by $2^d/lambda<1$.

Take a sign $epsilon$ and write $I_(k,epsilon)=epsilon [R_(k-1),R_k]$,
reflecting the interval for $epsilon=-1$. At the inner and outer
endpoints, $A_k$ has signs $sigma_k$ and $epsilon^k$. Every other
$A_r$, $0<=r<=K$, has constant nonzero sign on the entire interval,
namely $epsilon^r$ for $r<k$ and $sigma_r$ for $r>k$.

#pagebreak()
= One change of coordinates at each root

Use the potential
$
  U_t (z)=sum_(j=0)^K w_j U(z+t b_j v) + sigma_(K+1) M t^(K+1) W(z), quad (7)
$
where $t>0$ is small, $v$ is a common translation direction, and $W$
comes from a strength variation on the old sites. The constant $M>0$
will be fixed later, uniformly over all sign choices. Because $b_0=0$,
the correction needs no additional sites.

At each old root $a$ let $P$ be the first nonconstant homogeneous
term of $U$ in centered planar coordinates. This term has degree
$k+1$ by definition. Choose one $v$ with $P(v)!=0$ at every root.
A finite product of nonzero polynomials is nonzero and cannot vanish
on the whole plane.

Choose a second planar direction $w$ independent of $v$. Locally put
$f(x,y)=U(a+x v+y w)$. Solve
$
                 partial_x^k f(h(y),y)=0
$
for analytic $h$ with $h(0)=0$. Indeed $partial_x^(k+1) f(0,0) =
(k+1)!P(v)!=0$. No condition on $h'(0)$ is required. Write
$
          g(x,y)=f(x+h(y),y), quad F=g_x, quad B=g_y.
$
Translation by $t b_j v$ acts exactly by $x mapsto x+t b_j$ in
these coordinates. Denote $W$ in this chart by $J$, so (7) becomes
$
 g_t (x,y)=sum_j w_j g(x+t b_j,y)+sigma_(K+1) M t^(K+1) J(x,y).
$
The chart has invertible derivative, so its critical points for $g_t$
are physical equilibria.

Choose $W$ so that $J_y (0,0)!=0$ at every root. This is the derivative
along $w+h'(0)v!=0$. By planar surjectivity on page four we exclude
only finitely many proper hyperplanes of strength changes. The axes,
shears and $W$ are fixed before the signs.

#pagebreak()
= Finding a term in the second equation

Write $F_i (y)$ and $B_i (y)$ for the coefficients of $x^i$ in $F$
and $B$, respectively. These are analytic in $y$ near zero.
The change of coordinates preserves the vanishing of all degrees
below $k$ in the gradient, and $g(x,0)=f(x,0)$. Thus
$
 F_i (0)=B_i (0)=0 quad (i<k), quad F_k (0)=(k+1)P(v)!=0.
$
Also $F'_(i-1) (y)=i B_i (y)$ for $i>=1$, by equality of mixed
derivatives. The shear on page seven gives the crucial identity
$
               F_(k-1) equiv 0, quad "hence" quad B_k equiv 0.       quad (8)
$
Let $L$ be the first $i<=K$ for which $B_i (0)!=0$, taking
$L=K+1$ if there is none. Then $k+1<=L<=K+1$.

For each $0<=i<L$ with $B_i$ not identically zero near zero,
write $B_i (y)=y^(s_i) C_i (y)$ where $s_i>=1$ and $C_i (0)!=0$.
There is at least one such index. Otherwise $B_0=B_1=0$ near
zero since $L>=2$, hence $F'_0=B_1=0$ and $F_0=0$. The entire
arc $x=0$ would consist of equilibria, contradicting finiteness.

== Integer exponents

Among these indices choose $r$ maximizing $(L-i)/s_i$, breaking
ties by largest $s_i$. Put $s=s_r$, so $r!=k$ by (8).
Choose an integer $D>1+max_i s_i$ and set
$
          u=s D, quad nu=(L-r)D-1, quad d=u r+nu s=u L-s.
$
Both exponents $u,nu$ are positive. We have
$
  d<u L, quad d+nu-u>u k, quad u i+nu s_i>d quad (i!=r).             quad (9)
$
The middle inequality follows from $nu>s$. For the last one the
gap is $((L-r)s_i-(L-i)s)D+s-s_i$. The parenthesis is a nonnegative
integer. When it vanishes the tie rule gives $s>s_i$.

#pagebreak()
= The two equations at their respective scales

At this root write $t=tau^u$, $x=tau^u X$ and $y=tau^nu Y$,
with $tau>0$. The physical scale $t$ in (7) is common to all roots.
The auxiliary variable $tau=t^(1/u)$ can differ from root to root.

On every fixed compact rectangle the following limits are uniform
as $tau$ decreases to zero, with $x,y,t$ as above.
$
 tau^(-u k) (g_t)_x (x,y) &-> F_k (0) A_k (X), \
 tau^(-d) (g_t)_y (x,y) &-> C_r (0) A_r (X) Y^s.                        quad (10)
$
Here and below, a subscript on $g_t$ outside the parentheses
denotes a derivative in the original chart coordinates $x,y$.

*Second equation.* Expand $B$ in $x$ through degree $L-1$ with
remainder $O(abs(x)^L)$ uniform for small $y$, by boundedness of
the $L$th derivative. At the translate $x+t b_j$, a term with
$B_i$ nonzero becomes
$
          tau^(u i+nu s_i) (X+b_j)^i Y^(s_i) C_i (tau^nu Y).
$
The remainder is $O(tau^(u L))$. Only $i=r$ survives after division
by $tau^d$, by (9). Summing the translates gives (6).

*First equation.* Expand $F$ in $x$ through degree $k$, with the
same uniform remainder argument. For $1<=i<=k$ we have
$F_(i-1)(0)=0$ and $F'_(i-1)=i B_i$. Thus $F_(i-1)$ either
vanishes identically or is $O(abs(y)^(s_i+1))$. Its term has
exponent at least
$
          u(i-1)+nu(s_i+1)>=d+nu-u>u k.
$
Only $F_k$ contributes to the first limit. The last term of (7)
is negligible in both limits since $u(K+1)>d$ and $K+1>k$.

#pagebreak()
= Signs on the horizontal faces

Fix $epsilon$ and vary $X$ throughout $I_(k,epsilon)$.
At either outer height $eta=plus.minus 1$ the second limit
in (10) is
$
                   C_r (0) A_r (X) eta^s.                              quad (11)
$
It is nowhere zero by $r!=k$ and $r<=L-1<=K$. The sign of
$A_r$ is given on page six.

At the central height $Y=0$, use the higher order $L$ instead.
With $x=tau^u X$ direct expansion of $B(x,0)$ gives
$
 tau^(-u L) (g_t)_y (x,0) -> cases(
   B_L (0) A_L (X) & "if" L<=K,
   B_L (0) A_L (X)+sigma_(K+1) M J_y (0,0) & "if" L=K+1.
 )                                                                    quad (12)
$
This limit is again uniform. All lower coefficients vanish at
zero by the definition of $L$.

When $L<=K$, $B_L (0)!=0$ and the sign of $A_L (X)$ is $sigma_L$
on our interval, since $k<L$. When $L=K+1$ we have no control
on the coefficient $B_L (0)$ or on the sign of $A_L (X)$. Choose
one $M>0$ large enough that
$
     M abs(J_y (0,0)) > abs(B_L (0) A_L (X))
$
throughout $[-R_K,R_K]$, simultaneously for every root with
$L=K+1$ and every choice of signs. This is possible by compactness,
finiteness and our choice of $W$.

== Which signs matter?

The limit (12) now has sign $sigma_L$ times a fixed nonzero sign
at this root. The limit (11) depends in sign only on $epsilon,eta$
and possibly $sigma_r$. Neither $sigma_k$ nor $sigma_L$ enters,
because $r!=k$ and $r<L$. All these tests are made on whole
closed intervals before taking $t$ small.

#pagebreak()
= Counting strict rectangles

At each root and for each of the four pairs of signs
$(epsilon,eta)$, take the rectangle
$
                   I_(k,epsilon) times eta [0,1].
$
Call it a success when the first limit in (10) has opposite signs
on the two vertical faces, and (11) and (12) have opposite signs
on the horizontal faces.

Fix the pair and reveal all random signs except $sigma_k,sigma_L$.
The first test succeeds exactly when $sigma_k=-epsilon^k$.
The second requires one prescribed value of $sigma_L$ by page ten.
These two remaining signs are independent and fair, so the
probability of success is $1/4$. The expected number of successes
at this old point is one.

Adding over all old points proves that some *single* choice of
the random signs supplies at least $m$ successes. Fix this choice.
By uniform convergence on the compact faces, each success gives
strict opposite signs for the actual first partial derivative on
the vertical faces and for the second on the horizontal faces.
One smallness threshold for $t$ works for all the rectangles.
The different positive scaling factors on the faces preserve signs.

== The rectangle principle

A continuous map $F$ with these face signs has a zero in the open
rectangle. Reverse the individual output signs as necessary to make
them negative on the left and lower edges. Let $pi_Q$ clip each
coordinate to its interval in the rectangle $Q$. The map
$
                z mapsto z - pi_Q (pi_Q (z) - F(pi_Q (z)))
$
has winding one on a large circle about zero. The second term stays
in $Q$, so shrinking it to zero gives a homotopy through nonvanishing
boundary values. A zero must lie in the disk and then in $Q$.
A boundary coordinate is impossible because of the strict sign on
that face. At an interior fixed point clipping does nothing, giving
$F(z)=0$.

#pagebreak()
= Realizing the count by regular charges

Each successful rectangle therefore gives a physical equilibrium.
At a given old point the four open rectangles are pairwise disjoint. The chart
$
       (X,Y) mapsto a + (tau^u X + h(tau^nu Y))v + tau^nu Y w
$
is injective for $t>0$. All the rectangles shrink to their own
old points as $t$ decreases. They therefore lie in the prescribed
disjoint neighborhoods for small $t$.

Fix any sufficiently small $t>0$. The sites in (7) are
$p_i-t b_j v$. They are distinct by separation of the old sites
and distinctness of the shifts, and still span $E$ because the
untranslated sites remain. They avoid the closed test neighborhoods.
Their strengths are $q_i w_j$, with the extra correction of order
$t^(K+1)$ at $j=0$. The individual strengths can be zero at this stage.
By (5) the strengths at each cluster sum to $q_i+O(t^(K+1))$.

== Why the last perturbation is harmless

All the face signs persist under sufficiently small changes of
the strengths. Indeed the derivatives in the fixed charts are
continuous in the positions and the strengths on the compact test
rectangles away from the sites, and the strict inequalities have a
positive margin at this $t$. The rectangle principle applies again.
There are only finitely many tests.

Take a final strength change of size less than $t^(K+1)$ within
these tolerances, keeping the signs of every nonzero strength. Generic regularity
on page four lets us make all strengths nonzero and every spatial
root regular.
This completes the proof.

The order of choices matters. The signs are chosen using only the
limits. The test rectangles and then the small spatial scale are
fixed before the final perturbation. No uniform lower bound on the
allowable last change as $t$ tends to zero is asserted. Neither the
sizes of the intermediate strengths nor the precision needed to
specify the final ones enter (1).

#pagebreak()
= Two checks on the argument

*Why one pair of opposite strength changes can fail.* For a unit
vector $u$ in the plane take sites $u,-u,2u,-2u$ with strengths
$1,-1,-4,4$. Their potential is odd with zero linear term at zero.
Its cubic term is $3/2$ times
$
            Q_u (z)=frac(5(u dot z)^3-3(u dot z) norm(z)^2,2).
$
Use three such arrays, for $e_1,e_2,(e_1+e_2)/sqrt(2)$, multiplied
respectively by $6/5,6/5,4sqrt(2)/5$. Expanding gives
$U(x,y)=3(x^3+y^3)/2+O(norm((x,y))^5)$. Thus the origin is
isolated in the plane. A strength variation $W$ with
$nabla W(0)=(1,-1)$ is obtained by changing the strengths at
$e_1,e_2$ by $1,-1$.

For either sign of small nonzero $s$, $U+s W$ has no critical point
in a fixed small neighborhood of zero. Indeed at a putative root
$norm(z)^2=O(abs(s))$ by the lower bound on $norm(nabla U)$.
The two equations would then be
$
          9/2 (x^2,y^2) + s(1,-1) + o(abs(s))=0,
$
which is impossible in one coordinate. This rules out an argument
using almost every opposite pair, since the same failure holds for
an open set of strength directions. It leaves open whether some
choice on fixed sites always preserves the total.

*Why the two scales can differ.* In the analytic model
$g=x^3+y^7$ with $K=k=2$ we have $B=7y^6$, $L=3$, $r=0$
and $s=6$. Taking $D=8$ gives $u=48$, $nu=23$ and $d=138$.
Thus the second component on the outer faces has order $t^(23/8)$,
larger in magnitude than the correction at order $t^3$. With
equal scales $x=t X$, $y=t Y$, that correction would dominate
the second component throughout a fixed scaled box.

== Proof status

Lean proves #link(base+"Challenge/Planar/Finite.lean")[finiteness] and
#link(base+"Challenge/Planar/Rank.lean")[the fixed-site cases].
The #link(base+"Splitting/Planar/Stencil.lean")[common weights] and
#link(base+"Splitting/Planar/Germ.lean")[three limits] give
#link(base+"Splitting/Planar/Translated.lean")[the translated count].
The #link(base+"Challenge/Planar/Translated.lean")[final array] has rational strengths
and can avoid any prescribed finite range of integer relations.
The two checks above are illustrative calculations.

#pagebreak()
= A second proof for the circle

The Lean proof of #link(base+"Splitting/Planar/CircleSites.lean")[the
local pair at a zero Hessian] uses the first spatial term of the field
$F=-nabla V$, say $H$ of degree $k$. It is a nonzero homogeneous
polynomial with symmetric trace-free derivative. Let $a$ be the
root, $m$ a unit normal, $c$ the circle center, $R$ the radius,
$d=a-c$, and $S(z)=sum_i q_i/norm(z-p_i)^3$. Then
$
  V(z)&=(R^2-norm(z-c)^2)S(z)+2(z-c) dot F(z), \
  m dot F(z)&=(m dot (z-a)) S(z).
$
The planar Hessian vanishes, hence $S(a)=V(a)=0$.
Multiply the first equation by $m dot (z-a)$ and use the second
at $z=a+t y$. Since $V(a+t y)=O(t^(k+1))$, the leading equation
off the circle is $m dot H(y)=0$. On the circle it is
$
       (m dot y) (d dot H(y))=(d dot y) (m dot H(y)).                quad (13)
$

*Singular directions.* Any such nonzero field has at most one
independent normal to its image. Each normal is killed by every
derivative by symmetry, and a nonzero symmetric trace-free matrix
has rank at least two. At a unit zero $v$ of $H$, let $J$ be its
first term there, of degree $l>=1$. Then $v dot J=0$ by taking
the lowest degree in Euler's equation $D H(y)y=k H(y)$ and using
symmetry. Thus a field normal to $m$ cannot vanish on any nonzero
vector perpendicular to $m$.

In (13) a second normal to $J$ would be $(m dot v)d-(d dot v)m$.
It is perpendicular to $v$, hence zero. Thus $v$ is orthogonal to
$m,d$ and $J$ itself satisfies (13). Normalize $d$ to unit length.
At $m$, differentiation of (13) along $d$ gives
$d dot D J(m)d=m dot J(m)$. The trace in the basis $m,d,v$
is then $(l+1)m dot J(m)=0$. But $J(m)$ is parallel to $m$
by (13) and orthogonality to $v$, so $J(m)=0$, impossible.

Off the circle the planar restriction is a nonzero homogeneous
harmonic gradient and hits every line. On the circle the
#link(base+"Splitting/Phase.lean")[spatial line theorem] applies.
By (13) a planar target not perpendicular to $d$ has only planar
preimages. In both cases planar Sard and #link(base+"Splitting/Planar/Implicit.lean")[implicit rescaling]
give a pair for almost every strength direction.
