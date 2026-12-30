#set document(title: "Arithmetic complexity and isolated Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let kps(page, label) = link("https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page="+str(page))[#label]
#let cond = link("maxwell-conditioning.typ")[the small-field estimate]
#let hp = math.op("ht")
#let ph = math.op("ph")
#let lh = math.op("log⁺")
#let sig = math.op("sgn")
#let deg = math.op("deg")

= Arithmetic complexity and isolated Coulomb equilibria

Consider $n>=1$ distinct sites $p_i in RR^3$ and nonzero real strengths
$q_i$ of either sign. Write $X=RR^3 without {p_1,...,p_n}$ and set
$
 d_i=norm(x-p_i), quad d=min_i d_i, quad
 F=sum_i (q_i (x-p_i))/d_i^3, quad S=sum_i abs(q_i)/d_i^3.
$
Count isolated zeros of $F$ in $X$, allowing singular zeros and
allowing other parts of the zero set to have positive dimension.

*Arithmetic hypothesis.* The coordinates and strengths belong to
a common number field $K subset RR$ of degree $D$. Let $h$ be the
joint absolute logarithmic affine height of their tuple. Use natural
logarithms, except for an explicit base two.

*First estimate.* The isolated count satisfies
$
  M <= C 2^(3n/4) n^(O(1)) (D(h+1))^(3/4). quad (1)
$
The constants are absolute. Pages 4 and 9 give explicit versions,
first for the regular roots and then for the whole isolated set.
In particular integer coordinates and strengths of polynomial bit
size give exponential base at most $2^(3/4) < 1.682$. The same holds
for rational inputs of subexponential bit size, in the sense
$limsup M^(1/n) <= 2^(3/4)$.

*Mechanism.* The arithmetic estimate controls a sum of logarithmic
losses over all roots, with budget $2^n$ times polynomial factors.
The number of roots costing at most $L$ units is cubic in $L$ up to
factors polynomial in $n$. The two bounds trade off at the fourth root
of the budget. For a regular root the loss measures inverse conditioning.
For arbitrary isolated roots it measures how low a field threshold
already joins two regions around zeros.

This is a paper proof. It gives no uniform improvement in exponential
base for arbitrary real inputs. Even for rational inputs the height
parameter is unbounded at fixed $n$.

*Sharper estimate.* The second part, starting on page 10, replaces
$3/4$ in both exponents of (1) by $2/3$. Its main ingredient is a
quadratic precision estimate for real inputs, derived from complex
interpolation on a surface. This lowers the base to $2^(2/3)<1.588$
for subexponential bit size.

#pagebreak()
= The height conventions

For algebraic entries $a$ in a number field $E$ write
$
 hp(a)=frac(1,[E:QQ]) sum_w n_w log max(1,norm(a)_(w,infinity)),
$
where $w$ runs over places of $E$, $n_w$ are the local degrees,
and the norm is the largest entry in the absolute value extending
the usual one on $QQ$ at the underlying place. The local degrees
over each place of $QQ$ sum to $[E:QQ]$. For a nonzero tuple the
projective height $ph(a)$ omits the 1 in the maximum. It equals
the affine height of the tuple divided through by any one nonzero
entry. The product formula gives independence of this choice and
both heights are independent of the field used to compute them.
We take $h=hp(p,q)$.

For integer entries of absolute value at most $2^b$ we have
$h<=b log 2$. If every entry is rational with numerator and positive
denominator bounded in absolute value by $2^b$, use the product of
the denominators to obtain $h<=(4n+1)b log 2$.

== Arithmetic Bézout

Use the variety height $cal(H)$ of Krick, Pardo and Sombra
#kps(14)[(KPS, sections 1.2.3 and 1.2.4)]. It is nonnegative
and additive over irreducible components, with
$cal(H)({a})>=hp(a)$. For $s<=m$ nonconstant polynomials in $m$
variables of degrees $d_j$ let $P=product_j d_j$. Set $H$ equal to
the affine height of the joint list of all their coefficients.
For the entire affine zero set $Y$ over $overline(QQ)$ we have
$
 deg(Y)<=P, quad cal(H)(Y)<=P(H sum_j 1/d_j+(m+s)log(m+1)). quad (2)
$
See #kps(10)[KPS (1.4)], #kps(13)[section 1.2.1] and
#kps(26)[the display following Corollary 2.11]. Degree includes components of all dimensions. No hypothesis at infinity
or of proper intersection is needed.

#pagebreak()
= Trading degree for copies

Consider variables $x in CC^3$ and $V_i in CC$, with $v_i=V_i^n$.
Use the bilinear dot product throughout complex space. The lift is
$
  V_i^(2n) ((x-p_i) dot (x-p_i))=1 quad (1<=i<=n), quad sum_i q_i v_i^3 (x-p_i)=0 . quad (3)
$
Each physical solution gives $n^n$ distinct
lifts with $v_i=1/d_i$. On this open graph the derivative in the
$V_i$ of the first $n$ rows is diagonal and invertible, and the remaining
derivative along the graph is the ordinary field derivative.
In particular every regular physical zero gives $n^n$ simple
complex zeros. All isolated complex zeros are algebraic over $K$.

Let $U$ be the projections $(x,v)$ of simple complex zeros.
Every such projection has exactly $n^n$ simple lifts by multiplication
by roots of unity. Define
$
 P_n=frac((2n+2)^n (3n+1)^3,n^n)
        <= 192 dot 2^n n^3,
$
$
 E_n=(n/(2n+2)+3/(3n+1))(2h+log 3)+2(n+3)log(n+4).
$
The coefficient tuple of (3) has height at most $2h+log 3$.
Indeed each coefficient is an integer polynomial of degree at most
two in the data with sum of absolute coefficients at most three.
Only the archimedean places incur the factor three. By (2),
$
  abs(U)<=P_n, quad sum_(u in U) hp(u)<= n P_n E_n. quad (4)
$
For the second bound use $hp(x,v)<=n hp(x,V)$ at each lift
and divide by $n^n$. The substitution makes the contribution of
the first $n$ equations cost $(2+2/n)^n$ after division. Three
degrees of order $n$ for the field equations cost only a polynomial.

#pagebreak()
= The regular count

On $U$ form the algebraic functions
$
 S = sum_i sig(q_i) q_i v_i^3, quad
 A = sum_i q_i (v_i^3 I-3v_i^5 (x-p_i)(x-p_i)^top),
 quad xi=det(A)/S^3.
$
Use the fixed signs at the chosen real embedding. At a physical
lift $A=D F$ and $S>0$. Retain just the points with $S det(A)!=0$,
a union of Galois orbits over $K$. We have
$
 hp(xi)<=21 hp(x,v)+9h+log(6(13n)^3).
$
Indeed take the projective height of $(det A,S^3)$. The degrees
in the two tuples are at most 21 and 9, and the sum of absolute
coefficients in an entry of $A$ is at most $13n$.

For each orbit the sum of $lh(1/abs(xi))$ over its points is at
most $D$ times the sum of their heights $hp(xi)$. For a representative
$u$, the embeddings of $K(u)$ extending the chosen embedding of $K$
list the orbit once. Bound their contribution by the full sum
for the affine height of $1/xi$, equal to $hp(xi)$.
Counting each physical projection in $U$ once, this sum is at most
$
 W log 2 := D P_n (21 n E_n+9h+log(6(13n)^3)).
$
Since $norm(A)<=2 S$ at physical points, those with
$sigma_"min"(A)<2^(-L) S$ contribute at least $(L-2)log 2$
each. The #link(base+"Conditioned.lean")[checked conditioned bound]
applies to the rest. For $B=31 dot 64084^3$ and integer $L>=3$,
$
 M_"reg" <= B n (L+1)^3+W/(L-2).
$
Choose $L=3+floor((W/(B n))^(1/4))$. Since
$(4+t)^3<=256+4t^3$ for $t>=0$, this gives
$
 M_"reg" <= 256 B n+5(B n)^(1/4) W^(3/4). quad (5)
$
No singularity assumption was made at other equilibria.

#pagebreak()
= Replacing inverse conditioning by a merger cost

Write $f=norm(F)/(d S)$ and define
$
 R=sum_i 1/d_i^2, quad G=R norm(F)^2/S^2,
 quad f^2<=G<=n f^2.
$
Take any finite set $E$ of isolated roots. Fix $L>=1$ an integer
and $tau=2^(-L)/n$. By #cond at most
$
 B_n (L)=(2+8192 dot 131^3)n(16 ceil(log_2 (160/tau))+18)^3
$
components of ${f<tau}$ meet $E$. Join the selected points within
each such component by finitely many paths there. The paths form
a compact set where $G<2^(-2L)$.

Choose disjoint small closed balls in $X$, one about each point
of $E$, with $G>0$ on their boundaries. Choose $a>0$ small enough
that $G>4a$ on all these boundaries and $a<2^(-2L)$. For
$epsilon>0$, $eta in RR^3$ consider
$
 g=G+epsilon(norm(x)^2+R)+eta dot x,
 quad norm(eta)=o(epsilon), quad epsilon -> 0. quad (6)
$
Every such $g$ is proper and bounded below on $X$ since the barrier
diverges at each pole and at infinity. On compact subsets it tends
uniformly to $G$. For small parameters the points of $E$ lie in
distinct components of ${g<=a}$ and in at most $B_n (L)$ components
of ${g<=2^(-2L)}$.

Suppose $g$ is Morse. There are at least
$J=max(0,abs(E)-B_n (L))$ distinct critical points of $g$ with
values in $[a/2,2^(-2L)]$. Indeed choose regular endpoints just
below $a$ and $2^(-2L)$ still enclosing the points and paths as
above. A decrease in the number of components meeting $E$ requires at least
one critical point per unit decrease. Each handle can join at
most two components. At a repeated critical value use disjoint Morse neighborhoods,
or separate the values by tiny constant shifts near the critical
points, preserving the gradient away from small transition annuli
where it is bounded away from zero. This is the usual
#link("https://www2.math.upenn.edu/~pemantle/papers/ACSV.pdf#page=393")[sublevel attachment theorem] applied on a compact band.

#pagebreak()
= A critical-value incidence variety

Retain the first $n$ equations of (3). Write $F,S$ using the
variables $v_i=V_i^n$, put $R=sum_i v_i^2$ and set
$
 N=R (F dot F), quad H=epsilon(x dot x+R)+eta dot x, quad
 g=N/S^2+H.
$
In $N$ the dot denotes the bilinear sum of squares of $F$.
Use parameters $w=(epsilon,eta,lambda)$ where $lambda$ has $n+3$
entries. Thus $r=n+7$ parameters are free. The extra output $T$
separates the different lifts. With $partial_j$ differentiating
along the distance graph, add the equations
$
 S partial_j N - 2 N partial_j S+ S^3 partial_j H=0 quad (1<=j<=3), \
 S^2 (T-H-lambda dot (x,V))-N=0. quad (7)
$
Compute derivatives formally using
$partial_j v_i=-v_i^3 (x_j-p_(i j))$ before substitution. At real
physical lifts this is exactly the critical point condition for (6)
and $T=g+lambda dot (x,V)$.

On $S!=0$ the new equations solve uniquely for $eta$ and $T$.
Together with the invertible first block in $V$ this gives a smooth
variety of pure dimension $r$. Let $Y$ be its closure. It is a union
of irreducible components of the affine equations. In particular we
discard no critical point from (6).

*Sizes.* The ambient dimension is $m=2n+11$. Each extra row has
positive degree at most $16n$. The joint coefficient height is at
most $6h+log(400n^4)$. Indeed $F_j,R,S$ have degrees at most
$3n+1,2n,3n$, and differentiating increases these by at most $2n+1$.
Their coefficient sums, treating the data as variables too, are
at most $2n,n,n$, and after differentiation at most $13n,4n,6n$.
Thus $N,partial_j N$ have sums at most $12n^3,204n^3$.
The data degree in (7) is at most six. For $partial_j H$ the
coefficient sum is at most $7n$, giving the stated bounds.

#pagebreak()
= A height bound before specialization

Project $Y$ to $(w,T)$ and take the closure. Keep just the
$r$-dimensional components which dominate the $w$-space. Let $P(w,T)$
be a squarefree polynomial cutting out this hypersurface, or 1 for
the empty set. The retained union is defined over $K$ by Galois
invariance. Thus we may use coefficients in $K$. Away from a proper
algebraic subset of $w$-space every solution of (7) with $S!=0$
satisfies $P(w,T)=0$, since the omitted pieces have nondense projection.

Define
$
 U_n=(2n+2)^n dot (16n)^4, quad
 A=6h+log(400n^4),
$
$
 E_* = 5A + (m+n+4+3(r+1))log(m+1) +(r+1)log(r+3).
$
Then
$
 deg(P)<=U_n, quad ph("coefficients of "P)<=U_n E_* . quad (8)
$
Indeed (2) bounds the degree and height of $Y$, since the sum
of reciprocal degrees is at most $n/(2n+2)+4<=5$.
#kps(13)[Linear projection] does not increase degree and
#kps(22)[KPS Lemma 2.6] allows the extra
$3(r+1)log(m+1) U_n$ for the height of the projected variety.
Its components have nonnegative heights.

For clarity, take the Chow form of the retained hypersurface.
It has $r+1$ blocks of $r+2$ coordinates, with degree $deg(P)$
in each. Its projective coefficient height is at most the variety
height plus $(r+1)deg(P) log(r+3)$ by
#kps(7)[KPS Lemma 1.1], #kps(8)[equation (1.2)] and the
#kps(14)[height definition]. In fact the spherical Mahler correction
in the definition covers the passage to ordinary Mahler measure.
Substitute coordinate hyperplanes setting each affine coordinate
to a parameter. The resulting form is $P$ up to scale. To see this,
these hyperplanes have a unique intersection in the affine chart,
and their Chow evaluation is the homogenized equation applied
to the signed maximal minors, by the incidence condition and
the block degrees. The substitution selects coefficients up to signs
without adding any. This proves (8).

#pagebreak()
= A specialization that keeps multiplicities

Outside a proper algebraic subset of the parameter space all
critical points with $S!=0$ are simple and all their $T$ values
are distinct. For the first assertion apply generic smoothness to the
projection of the open incidence to $w$. Source and target have
equal dimensions. Equivalently, apply Sard over $CC$ as a real map
and use constructibility of the critical image. Invertibility in
the fiber is exactly nonsingularity of the Hessian of $g$ along
the graph, since $V$ is locally determined by $x$ and the value row
solves for $T$. Each regular fiber is zero-dimensional and finite.
The critical points themselves are independent of $lambda$.
Hence for generic $(epsilon,eta)$ the finite list is separated
by $g+lambda dot (x,V)$ outside finitely many proper affine
hyperplanes. Failure of separation is constructible by projection
on the locus of distinct pairs, so its closure is proper.

Choose an integer $b>=2$ larger than the degree of $P$ and of
a nonzero polynomial vanishing on all the excluded parameter sets.
In the order $epsilon,eta,lambda$ specialize the entries of $w$ to
$
  s, s^b, s^(b^2), ..., s^(b^(r-1)), quad s -> 0^+ .
$
Distinct parameter monomials in either polynomial give distinct
powers of $s$. Thus all small $s>0$ are good and (6) holds.
Remove the largest common power of $s$ from $P(w(s),T)$ and set
$s=0$ in the quotient. The resulting nonzero polynomial $P_0 (T)$
selects coefficients of $P$, so both bounds (8) still hold.

For each such $s$ take $J$ real critical points as on page five.
They satisfy $norm(x)^2+R=O(1/s)$ by (6) and $G>=0$, completing
the square in the linear term. Each has $n^n$ distinct lifts with
$v_i=1/d_i$. Even for their complex choices of $V_i$, the absolute
values are $v_i^(1/n)$, so $lambda dot (x,V)=o(1)$ uniformly.
The $J n^n$ resulting values of $T$ are distinct. Passing to a
subsequence gives limits in $[a/2,2^(-2L)]$. Each limit is a
root of $P_0$ with at least the number of occurrences as its
multiplicity, by applying Rouché's theorem on small disjoint circles.

#pagebreak()
= The isolated count

For a nonzero polynomial $P_0$ over $K$, write $c$ for its first
nonzero coefficient in ascending order. Jensen's formula for the
unit disk, after removing the power of $T$ at zero, gives
$
 sum_(alpha!=0) lh(1/abs(alpha))
 <= log (sum_j abs(c_j/c))
 <= log(deg(P_0)+1)+D ph((c_j)_j).
$
Here $c_j$ are the coefficients and $alpha$ runs over all roots
with multiplicities. The last inequality uses the chosen real
embedding in the affine height after division by $c$.
Thus the roots supplied on page eight give
$
 2L J n^n log 2 <= U_n (log 2+D E_*).
$
Taking the supremum over $E$, we obtain for every integer $L>=1$
$
 M <= B_n (L) + W_(*)/L, quad
 W_* = frac(U_n (log 2+D E_*),2 n^n log 2). quad (9)
$
This is the promised explicit estimate. For example take
$L=1+floor((W_(*)/n)^(1/4))$. Since
$
 W_*= O(2^n n^4 D (h+n log(n+1))),
$
(9) proves (1). In particular, for a family with
$D(h+1) <= 2^(beta n+o(n))$, $0<=beta<1/3$, we have
$
 limsup M^(1/n) <= 2^(3(1+beta)/4) < 2 .
$

*Why perturb the value row?* Several mergers can occur at
the same limiting height. Even a single real critical point has
$n^n$ lifts in the auxiliary variables. A squarefree equation for
the set of unperturbed heights could forget both multiplicities.
The extra linear functional separates the values only during
the deformation. It does not enter the energy whose sublevels
record the mergers. Sending all perturbations to zero at prescribed
different rates avoids any bit-size cost for choosing generic data.

#pagebreak()
= A smaller exponent via analytic interpolation

The rest of this note proves the stronger estimate
$
 M <= C n^(17/3) 2^(2n/3) (D(h+n log(n+1)))^(2/3). quad (10)
$
The arithmetic input is unchanged. The improvement comes from
the following analytic theorem for *arbitrary real data*.

*Component bound.* For $0<tau<=1$, let $m(tau)$ be the number of
connected components of the open set ${f<tau}$ containing zeros.
Then
$
 m(tau) <= C n^9 (1+log(1/tau))^2. quad (11)
$
Here and throughout the proof $C,c>0$ denote absolute constants
whose values may change. Compared with #cond this trades a larger
power of $n$ for one fewer power of the precision. The derivative
consequence on the last page of that note therefore also gives
$O(n^9 (1+log(1/kappa))^2)$ for roots with
$sigma_"min"(D F)>=kappa S$, $0<kappa<=1$.

*Deduction of (10).* In the proof of (9) replace $B_n (L)$ by
$m(2^(-L)/n)$. Then
$
 M <= C n^9 (1+L+log n)^2+W_(*)/L .
$
Take $L=1+floor((W_(*)/n^9)^(1/3))$. This gives (10) after
enlarging $C$ to absorb $n^9 (1+log n)^2$. In particular the
exponential base is now at most $2^(2/3)<1.588$ for subexponential
$D(h+1)$. The base stays below two for
$D(h+1)<=2^(beta n+o(n))$ when $beta<1/2$.

*Idea for (11).* A small tilt of a local minimum problem selects
one well-conditioned point per region. All these points lie on one
complex surface with controlled four-dimensional volume. Their
interpolation cost on that surface measures two complex dimensions,
even in the presence of very close pairs. The proof needs complex
zero counts on circles and annuli, which we establish first.

#pagebreak()
= Counting complex zeros of a sum of radicals

Let $U$ be a disk or round annulus in $CC$. Suppose
$f=sum_(i=1)^N f_i$ is a nonzero holomorphic function on $U$ and
each $f_i$ is holomorphic with $f_i^2$ rational of degree at most
$B>=1$. Then $f$ has at most $C B N^4$ zeros there, counted with
multiplicity. The bound is independent of the radii. Here degree
bounds numerator and denominator individually.

Take a compact subdisk or closed subannulus bounded by circles
on which $f$ does not vanish. On each circle, except one point,
use its standard rational parametrization of degree two over
$s in RR$. Choose a constant phase so that $g=Re(e^(i theta) f)$
does not vanish identically on the circle. The real and imaginary
parts of the parametrized summands span $g$ over $RR$. Their complex
span is generated by the summands and their conjugates, since the
real parameter makes the latter real analytic functions with
rational squares of degree at most $2B$ as well.

Build an ordered real basis by processing one summand at a time,
adding its real and imaginary parts in order whenever independent.
Let $W_k$ be the Wronskian of the first $k$ selected functions.
It is real analytic and not identically zero by the
#link("https://arxiv.org/pdf/1301.6598")[analytic Wronskian criterion].
For a completed summand prefix, a constant complex change of basis
expresses this Wronskian as a constant times the Wronskian of
$k$ functions with rational squares of degree at most $2B$.
For the intermediate step within a pair it is the real part of
such an expression. Indeed the previous real columns span all
previous summands and conjugates over $CC$. In the new column
take the summand or its multiple by $-i$, and take real parts
only after forming the determinant with the previous real columns.
Change basis among the previous columns inside that complex expression.

#pagebreak()
= The Wronskian cuts

For $h^2=P/Q$ with $deg P,deg Q<=2B$, $h$ nonzero as a function,
the $j$th derivative is
$
  h^((j))=h A_j/(P Q)^j, quad deg A_j<=4 B j .
$
This follows inductively from $h'/h=(P'Q-P Q')/(2 P Q)$ away
from exceptional points, hence as a meromorphic identity.
Clearing denominators column by column shows that the square
of the complex Wronskian just used is rational of degree
$O(B k^2)$. Indeed clear $(P Q)^(k-1)$ in each column after
taking out $h$. All entries then have degree at most $4 B (k-1)$.

Write $W_k=Re H$ with $H^2$ rational of this degree. If
$Im(H^2)$ is not identically zero on the real parameter line,
its numerator gives $O(B k^2)$ possible zeros of $W_k$. Otherwise
$Re H dot Im H=0$ identically, and $Im H$ vanishes identically
by analyticity and the choice of the prefix. Now $H^2$ itself
gives the same bound. Removable points may always be filled in
by first canceling the rational fractions.

Cut the line at all these zeros, at most $O(B N^3)$ points.
On each remaining interval a nonzero linear combination of the
ordered basis has fewer zeros than its length, by repeated Rolle.
In detail divide by the first basis function and differentiate.
The new prefix Wronskians of length $j$ are $W_(j+1)/W_1^(j+1)$
by the product rule. This proves the assertion by induction,
including the case of a constant quotient.

Counting also the cuts and the omitted point gives $O(B N^4)$
zeros of $g$ on the circle. Between consecutive hits the rotated
values lie in an open half-plane, so the absolute winding number
is $O(B N^4)$. The argument principle, with both boundary circles
for annuli, and exhaustion prove the complex zero estimate.

#pagebreak()
= An interpolation estimate on a complex surface

Write $B_t$ for the complex Euclidean ball of radius $t$ about zero,
in three or four variables. Let $V$ be a smooth complex surface,
relatively closed in $B_(10)$, of four-dimensional volume at most
$A>=1$. Suppose $m$ points $z_i in V inter B_3$ admit holomorphic
functions $f_j$ on $V$ satisfying
$
  f_j (z_i)=delta_(i j), quad abs(f_j)<=exp(L), quad L>=0 .
$
Then
$
               m <= C A (1+L+log A)^2 . quad (12)
$
We give the proof, since no lower bound on chart radii or point
separations is implicit in this estimate.

Give the span of the functions the squared norm
$
 norm(f)_s^2=integral_V abs(f(z))^2 exp(-s norm(z)^2) dif V,
 quad s>=1.
$
At each $a in V inter B_6$ the evaluation bound is
$
 abs(f(a))^2 exp(-s norm(a)^2)<=C s^2 norm(f)_s^2 . quad (13)
$
Indeed apply the submean inequality in the ambient ball about
$a$ of radius $s^(-1/2)$ to the squared modulus of
$
 f(z) exp(-s z dot overline(a)+s norm(a)^2/2).
$
Its squared modulus differs from the weighted integrand by the
factor $exp(s norm(z-a)^2)<=e$ in the ball.

Here the submean inequality follows from minimality of complex
submanifolds. In detail, ambient coordinates are harmonic in the
induced Kähler metric, squared moduli of holomorphic functions
are subharmonic, and $rho=norm(z-a)$ satisfies
$Delta_V rho^2=8$ and $norm(nabla_V rho)<=1$. For nonnegative
subharmonic $u$, integrate by parts against $r^2-rho^2$ on
$V inter {rho<r}$. This gives
$8 integral_(rho<r) u<=2r integral_(rho=r) u norm(nabla_V rho)$
at regular radii. By coarea $r^(-4)integral_(rho<r) u$ is
nondecreasing, with limit the unit four-ball volume times $u(a)$.

#pagebreak()
= Measuring the cost of interpolation

Let $G(s)$ be the positive definite Gram matrix of the $f_j$.
For an orthonormal basis $e_1,...,e_m$ of their span at $s$,
(13) implies
$
 sum_j abs(e_j (a))^2 exp(-s norm(a)^2) <= C s^2
$
on $V inter B_6$, by the squared norm of evaluation. Differentiate
the Gram determinant in the original fixed basis, then evaluate
the trace in the orthonormal basis to get
$
 -frac(dif,dif s) log det G(s)
 = sum_j integral_V norm(z)^2 abs(e_j (z))^2 exp(-s norm(z)^2) dif V
 >= 36(m-C A s^2).
$
Indeed at most $C A s^2$ of the total mass $m$ lies inside $B_6$.
For $m>=2 C A S^2$ integration from $1$ to $S>=1$ gives
$
 log det G(S)<=m(log A+2L-18(S-1))
$
by Hadamard's inequality at $1$. On the other hand the matrix
$(e_j (z_i))$ at $S$ is exactly the change-of-basis matrix, since
the original evaluations form the identity. Its determinant has
squared modulus $frac(1,det G(S))$. By (13) and Hadamard again,
$
 log det G(S)>=-m(log(C S^2)+9 S).
$
Taking $S$ a sufficiently large absolute multiple of
$1+L+log A$ gives a contradiction for $m>=2 C A S^2$,
proving (12).

*Application.* Suppose a holomorphic square system $P$ of absolutely
bounded norm on $B_(12)$ vanishes at these points with
$abs(det D P(z_i))>=gamma>0$. Integrate $D P$ along the segment
from $z_j$ to $z$ to obtain a holomorphic matrix $M_j (z)$,
bounded on $B_(10)$ by Cauchy's estimate. Then
$
  f_j (z) = frac(det M_j (z),det D P(z_j))
$
interpolates exactly. For $i!=j$ the matrix $M_j (z_i)$ kills
$z_i-z_j$. Thus (12) applies with $L=C+lh(1/gamma)$.

#pagebreak()
= Coordinates for a small-field component

To prove (11) choose one zero from each of any finite collection
of the components. Use the $O(n)$ boxes and shells on pages 2 and 3
of #cond. We refine them by an absolute factor. In each occupied
piece the selected zeros have new real coordinates $y$ with each
entry of absolute value at most one. We will construct a normalized
field $P(y)$ holomorphic with absolutely bounded norm on the complex
ball $B_(12)$. At the assigned points $P=0$. On the real chart up
to coordinate size four,
$
                      f(x)<= C norm(P(y)). quad (14)
$
The real coordinate maps back to $X$ will be continuous. The charts
need cover only the selected points.

*Boxes.* With $c$ a center and $d_0=d(c)$, we may use
$x=c+10^(-4)d_0 y$ in three variables, after subdividing the original
boxes. Set $P=F/(d_0 S(c))$. In the complex ball the squared distances
stay within one tenth of their values at $c$ in relative error,
so use the roots positive at $c$. The derivative in $x$ of each term
of $F$ is bounded by $C abs(q_i)/(d_i (c))^3$. Thus the derivative
of $P$ in $y$ is bounded, and so is $P$ by the presence of a zero.
Comparison of the real distances gives (14).

*Shells.* Translate the center site to zero. In a shell the inner
sites lie at radii below $norm(x)/10$ and the outer ones beyond
$10 norm(x)$. Strengthen these factors to $10^(-7)$ and $10^7$.
The discarded end ranges cost only an absolute number of extra
boxes per shell. Indeed each nonempty end has a bounded ratio
of largest to smallest radius, with clearance at least $0.9 norm(x)$.
If all inner radii vanish or there are no outer sites, the
corresponding end costs nothing.

#pagebreak()
= A chart across arbitrarily many radial scales

Choose an axis and its sign so the largest coordinate in absolute
value is the first coordinate $t>0$. Use
$
 x=t omega(z), quad omega(z)=(1,b_1+10^(-4)z_1,b_2+10^(-4)z_2).
$
An absolute number of choices $b_j in [-1,1]$ cover both slopes
with $abs(z_j)<=1$. Put $R_i=norm(p_i)$ and
$
 Q=sum_("inner") abs(q_i)>0, quad O=sum_("outer") abs(q_i)/R_i^3.
$
Divide the assignments into those with $Q>=t^3 O$ and the others.
For each occupied group let $t_(-),t_(+)$ be its smallest and largest
$t$. Use the four variables
$
   y=(z_1,z_2,u,v), quad u=t/t_(+), quad v=t_(-)/t,
   quad u v=delta=t_(-)/t_(+).
$
The real chart has $u,v>0$, $u v=delta$ and all coordinates bounded
by four. There the distances are comparable to $t$ for the inner
sites and to $R_i$ for the outer sites. In particular
$
                 d S asymp Q/t^2+t O .
$

Write $K(w)=w/(w dot w)^(3/2)$ and set
$
 A(v,z)=sum_("inner") q_i K(omega(z)-v p_i/t_(-)),
$
$
 B(u,z)=sum_("outer") frac(q_i,R_i^2)
       K((t_(+) u omega(z)-p_i)/R_i).
$
Then $F=t^(-2)A+B$ on the real chart. These functions extend
holomorphically to $B_(12)$ with the positive choices of the
powers. Indeed $R_i/t_(-)<=2 dot 10^(-7)$ for inner sites and
$t_(+)/R_i<=10^(-7)$ for the outer sites. Thus every squared argument
of $K$ stays within $1/10$ of a positive real number between one
and three. Hence
$
 norm(A)<=C Q, quad norm(partial_u B)<=C t_(+) O. quad (15)
$

#pagebreak()
= Normalization and the pinched region

Let $B_0=B(0,z)$, independent of $z$. The divided difference
$B_1=(B-B_0)/u$ is holomorphic even at zero and bounded by
$C t_(+) O$ by (15).

In the group with $Q>=t_(+)^3 O$ use
$
 P=(A+t_(+)^2 u^2 B)/Q.
$
At the witness with $t=t_(+)$ we have $F=0$, hence
$norm(B_0)<=C Q/t_(+)^2$ by (15). Thus $P$ is bounded throughout
$B_(12)$. On the real chart $P=t^2 F/Q$, giving (14).

In the other group $Q<=t_(-)^3 O$ and $O>0$. Use
$
 P=frac(v^3 A,t_(-)^3 O)+frac(v B_0,t_(-) O)+frac(B_1,t_(+) O).
$
At $t=t_(-)$ the same argument gives $norm(B_0)<=C t_(-) O$.
Again $P$ is bounded, and $P=F/(t O)$ on the real chart.
This proves (14) in both cases, including arbitrarily small
$delta>0$. All first derivatives of $P$ are bounded on $B_(10)$.

*Keeping off the pinch.* Fix $lambda=c tau$ sufficiently small
that $norm(P)<=5lambda$ implies $f<tau$, and put $mu=c' lambda$
for a further sufficiently small absolute $c'>0$. If an assigned
point has $u+v<8mu$, keep $z$ fixed and increase $u$ to $8mu$ along
$u v=delta$. The displacement is at most $16mu$, so $norm(P)<=lambda$
on this path by the derivative bound. Thus the new witness belongs
to the same component. Both $u,v$ are still at most one and
$u+v>=8mu$. We do not need to change any box witness.

#pagebreak()
= Selecting stationary points simultaneously

In one occupied chart take the closed coordinate cube of radius four,
with the positive constraint $u v=delta$, $u,v>0$ in shell charts.
This domain is compact, since the constraint keeps both coordinates
at least $delta/4$. Write $a$ for a real vector of the ambient
dimension with $abs(a_j)<=lambda^2/16$. Minimize the function
$
 E_a = P dot P + lambda^2 y dot y + a dot y
     + 16 lambda^2 (mu/(mu+u+v))^2
$
over the closure within the domain of the preimage of each assigned
component separately. Omit the last term in boxes. At the adjusted
witness the value is below $6 lambda^2$. The tilt has absolute
value at most $lambda^2$ on the domain. Thus a minimizing point
has $norm(y)<3$ and $norm(P)<3lambda$. By (14) it belongs to the
open sublevel, hence to the assigned component since components
are relatively closed there. It is interior relative to the
constraint. In shells the last term also forces $u+v>=c mu$
for an absolute $c>0$. Distinct assigned components give distinct
stationary points for the same tilt.

For boxes use the three partial derivatives of $E_a$ as equations.
In shells set $Z=u partial_u-v partial_v$ and use four equations
$
 partial_(z_1) E_a, quad partial_(z_2) E_a, quad
 (mu+u+v)^3 Z E_a, quad u v-delta. quad (16)
$
They vanish at the selected points. The angular equations contain
no barrier denominator. The third equation is holomorphic after
the displayed clearing. All the equations have an absolute bound
on $B_(12)$, by the preceding formulas and Cauchy's estimate.
For the latter statement one can use $B_(13)$ in the original
formulas without changing any of the bounds in (15).

#pagebreak()
= A tilt with a quantitative derivative bound

In each chart there is a positive-measure set of tilts for which
the applicable square system has
$
                abs(det D)>=c lambda^11 quad (17)
$
at every selected minimum. Here $D$ is the derivative in all
ambient variables $y$ of the square system. We take $lambda<=1$.

In a box the stationarity equation prescribes $a=-nabla E_0$.
By the area formula the image of points with absolute determinant
below $b$ has volume at most $C b$. As the tilt cube has volume
$c lambda^6$, choose $b$ a sufficiently small multiple of $lambda^6$.

For the shell handle separately the regions $u>=c mu/2$ and
$v>=c mu/2$ given by the preceding page. On the first region
fix $a_v$. On the real constraint the other three tilts
$(a_(z_1),a_(z_2),a_u)$ are prescribed as smooth functions of $y$
by the first three rows of (16). The derivative of these rows
in the three tilts is diagonal with entries
$
             1, quad 1, quad (mu+u+v)^3 u .
$
Apply the area formula to the map prescribing the tilts, with
respect to induced volume on the constraint. Its real three-volume
inside the cube is bounded absolutely, since the positive hyperbola
is a monotone graph of length at most eight there. Thus the set of
tilts attained with tangential absolute Jacobian below $b$ has
three-volume at most $C b$ for each fixed $a_v$. Use the same
argument with $u,v$ exchanged. By Fubini and a union bound,
$b=c_1 lambda^6$ with sufficiently small $c_1>0$ works on both
regions outside at most half the tilt cube.

Differentiating the prescribing identity along the constraint now
bounds the tangential determinant of the three rows from below by
$c mu^4 b$. Appending the last row multiplies it by
$norm(nabla(u v-delta))>=c_2 mu$. Since $mu=c' lambda$,
this proves (17).

#pagebreak()
= A surface of bounded volume

For the given tilt take $V$ in $B_(10)$ cut out by the first
equation (the first angular equation in shells), and also by
$u v=delta$ in shells. We can take the tilt in the preceding
positive-measure set so $V$ is a smooth complex surface.
Indeed vary the first tilt coordinate. The scalar function for
the first equation before adding the tilt is algebraic on an
open finite cover, obtained by adjoining the indicated nonzero
square roots and excluding denominators. On the shell constraint
$u$ is nonzero. These covers are smooth because the derivatives
in the auxiliary square roots are nonzero. The complex critical
values on them form a constructible set of measure zero by
Chevalley's theorem and Sard's theorem, hence a finite set.
We can therefore avoid its real members. The holomorphic branches we use
are local sections of the covers. Their zero locus $V$ is
relatively closed in $B_(10)$.

We claim the four-dimensional volume of $V$ is $O(n^8)$. It equals
the sum over pairs of coordinates of the integrals of the fiber
counts of the coordinate projections, with ordinary four-volume
in the target. In fact the real Jacobian of each such projection
on a complex tangent plane is the squared modulus of the corresponding
complex minor in an orthonormal basis. The sum of these squares is
one by Cauchy–Binet, so the claim reduces by the area formula to
counting generic fibers. The projection to $u,v$ has rank too small
to contribute.

For a box, fixing two coordinates leaves a disk in the third.
For a shell, fixing one angular and one radial variable leaves
a disk in the other angular variable, since $u v=delta$. Fixing both
angular variables leaves a round annulus in $u$, with $v=delta/u$,
by the condition
$
       abs(u)^2+delta^2/abs(u)^2 < 100-norm(z)^2.
$
Empty slices give zero. In each case at a regular projection value
the remaining scalar equation cannot vanish identically on a
nonempty slice.

#pagebreak()
= Finishing the analytic count

On each of these disks and annuli the first equation is a sum of
$O(n^2)$ holomorphic functions whose squares are rational of
absolutely bounded degree. Indeed each component of the normalized
field is a sum of $O(n)$ terms, each a rational term or one times a
power of a single square root. One derivative has the same form.
For the difference defining $B_1$ separate the two terms on the
shell constraint, where $u!=0$. In a radial slice substitution of
$v=delta/u$ preserves bounded rational degree. The first equation
differentiates a sum of three squares and adds a linear polynomial.
Thus the estimate on pages 11 and 12 bounds the number of points
of a generic fiber by $O(n^8)$, proving the volume claim.

Apply (12) and its interpolation construction to the selected minima
using (17). There are at most
$
 C n^8 (1+log n+log(1/tau))^2
$
of them per chart. There are $O(n)$ charts and the chosen finite
collection of components was arbitrary. For $log(1/tau)>=log n$
this is (11) after summing. For $log(1/tau)<log n$ the original
bound $C n (1+log(1/tau))^3$ already implies (11).
This proves (10).

== What is checked

The Lean theorem
#link(base+"Conditioned.lean")[#raw("Conditioned.encard")]
supplies the regular conditioned count used for (5).
The arithmetic estimates, the Morse perturbation and (11)
are paper arguments. The reduction from regular to isolated
counts for unrestricted real inputs does not by itself preserve
the arithmetic hypothesis. This is why (9) uses a deformation
of critical values at the original exact input.

The #link(base+"Challenge/Height.lean")[finite-height reduction]
has a much larger height allowance than the range where (10)
saves in the exponential base. In particular we have not shown
that a configuration attaining the unrestricted maximum can be
chosen at subexponential bit size.
