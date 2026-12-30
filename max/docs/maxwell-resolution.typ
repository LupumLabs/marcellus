#set document(title: "How many precision doublings suffice for Polynomial Maxwell?")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.73in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let hei = link(pm+"Challenge/Height.lean")[integer attainment]
#let bit = link(pm+"Challenge/Height/Quadratic.lean")[height bound]
#let sys = link(pm+"Annulus/Lift.lean")[quartic system]
#let reg = link(pm+"Annulus/Physical.lean")[regular lift]
#let comp = link(pm+"Conditioned/Components.lean")[component estimates]
#let core = link(pm+"Conditioned/Components/Patch.lean")[inner test]
#let ar = link("maxwell-arithmetic.typ")[arithmetic count]
#let lp = link("maxwell-linear-precision.typ")[linear precision]
#let cd = link("maxwell-conditioning.typ")[separating spheres]
#let count = math.op("card")

= A finite range of precisions for Polynomial Maxwell

At $n>=1$ distinct sites $p_i in RR^3$ with real nonzero signed
strengths $q_i$ put $d_i=norm(x-p_i)$, $d=min_i d_i$ and
$
 F(x)=sum_i frac(q_i (x-p_i),d_i^3), quad
 S(x)=sum_i frac(abs(q_i),d_i^3), quad f=frac(norm(F),d S)
$
off the sites. Write $M(n)$ for the maximum number of isolated
equilibria, as in the #link("../proofs/POLYMAX_CHALLENGE.md")[challenge guide].
Define, for integers $j>=0$,
$
 tau_j=2^(-2^j), quad U_j={x:f(x)<tau_j}, quad
 J(n)=500n^2+4n+25.
$
Let $m_j$ count connected components of $U_j$ containing a zero.
A regular equilibrium is a zero of $F$ with invertible derivative.

*Theorem.* Restrict to integer data bounded in absolute value
coordinatewise by $2^(2^(500n^2))$, with nonzero total charge
and all equilibria regular. Then
$
    m_(J(n))= count {x:F(x)=0}, quad
    max_"restricted data" m_(J(n))=M(n).                 quad (1)
$
For $n>=8$ one can also use $501n^2$ in place of $J(n)$.
The first equality holds for every restricted input. The second
recovers the unrestricted real maximum at the same site count.

The new estimates are on paper. We use Lean results for #hei and
the #bit. The count $m_0$ is $O(n)$ by the checked #comp. A bound on how much the
population of components can grow is still missing.

The #ar together with #lp already gives an eventual cutoff by
making the merger error less than one. We give an elementary
proof with an explicit cutoff using only regular roots. No
estimate of the separations of the original real input is needed.

#pagebreak()
= A bound on one value at a simple zero

For an integer polynomial let its size be the sum of the absolute
values of its coefficients. Size is submultiplicative and
subadditive. Take $m>=1$ integer polynomials $g_i$ of degree
at most four in $m$ real variables $z$, and one more integer
polynomial $P$ of degree at most 21. Suppose all sizes are at most
$2^R$ for some positive integer $R$. Put
$
 b=4m+21, quad N=5^m, quad W=N(3m+1+(b+1)R).
$
If $z_0$ is a common zero of the $g_i$ with invertible derivative
and $P(z_0)!=0$, then
$
                  2^(-W)<=abs(P(z_0))<=2^W.             quad (2)
$

*Proof.* Use the implicit function theorem on the system
$
              g_(i)(z)=s z_i^5, quad 1<=i<=m
$
to get zeros $z(s)$ for small real $s$ tending to the given zero.
For $s!=0$ and any monomial $a$ with individual exponents
at most four, reduce $P a$ by replacing a factor $z_i^5$ with
$s^(-1) g_(i)(z)$ whenever possible. Each replacement lowers
the total degree in $z$ by at least one. There are at most $b$
rounds along any path of expansion. One can use the first
eligible label each time.

Multiplying by $s^b$ clears the denominators. At solutions of
the perturbed system we get a vector equation
$
         s^b P(z) v(z)=A(s) v(z),
$
where $v$ lists all $N$ monomials with individual exponents
at most four. In each row the sum of the sizes of the integer
polynomial entries is at most $2^((b+1) R)$. Indeed the initial
size is at most $2^R$ and each round increases the bound by at
most that factor. Terms already reduced can be carried along.
We need no uniqueness of reduction or spanning property away
from the solution set.

#pagebreak()
= Specialization and the physical input

The vector $v$ is nonzero since it contains the constant monomial.
Thus the polynomial
$
                 G(s,T)=det(s^b T I-A(s))
$
vanishes at $(s,P(z(s)))$ for every sufficiently small nonzero
$s$. The coefficient of $T^N$ is $s^(b N)$, so $G$ is nonzero.
Its size is bounded by
$
       N! (1+2^((b+1)R))^N <= 2^W
$
using $N<=2^(3m)$. Divide out the largest common power of $s$
and then set $s=0$. Continuity gives a nonzero integer polynomial
of size at most $2^W$ vanishing at $P(z_0)$. A root of modulus
above one is bounded by the size, by comparing the leading
term with the rest. Apply the same argument to the reversed
polynomial for nonzero roots below one in modulus. This proves (2).

== Bounding the input sizes

Now take integer sites and strengths with entries of absolute
value at most $2^h$, where $h>=n+1$ is an integer. Use $m=n+3$
variables $(x,u)$ in the #sys,
$
  sum_i q_i u_i^3 (x-p_i)=0, quad
       u_i^2 norm(x-p_i)^2-1=0 .
$
At a physical root use $u_i=1/d_i$. Each radial derivative with
respect to its own $u_i$ is $2 d_i!=0$, with the others zero.
After solving these rows the derivative of the three remaining
equations is $D F$. Hence a regular zero gives a simple zero
of the system, as in the #reg.

For the polynomial $P$ use in turn
$
  S_u=sum_i abs(q_i)u_i^3, quad det A_u, \
  A_u=sum_i q_i (u_i^3 I-3 u_i^5 (x-p_i)(x-p_i)^top).
$
The degrees are at most 3 and 21 respectively. On the physical
lift they give $S$ and $det(D F)$, both nonzero at a regular root.

#pagebreak()
= From a determinant to a separating sphere

Use $R=32h$. Indeed each entry of $A_u$ has size at most
$13 n dot 2^(3h)$ by the triangle inequality, giving the bound
$6(13n dot 2^(3h))^3 <= 2^R$ for its determinant since $h>=n+1$.
The three scalar force rows, radial rows and $S_u$ have sizes at most
$n dot 2^h (1+2^h)$, $1+3(1+2^h)^2$ and $n dot 2^h$ respectively.

At a regular root $x$ the two largest singular values of $D F$
are at most $2 S$ by the derivative formula. Consequently (2)
gives
$
  frac(sigma_min (D F),S)
  >=frac(abs(det(D F)),4 S^3)
  >=2^(-4W-2)=:kappa.                                   quad (3)
$
Here is the argument from #cd. Write $rho=kappa d(x)/256$.
The bilinear second derivative of $v mapsto v/norm(v)^3$ has
norm at most $24/norm(v)^4$ by differentiation. Inside
$norm(y-x)<=rho<=d(x)/4$ this gives
$
    norm(D^2 F(y))<=24 (4/3)^4 S(x)/d(x)<76 S(x)/d(x).
$
Thus throughout that ball the change in derivative has norm at
most $kappa S(x)/2$. Integrating the difference from the central
linearization gives
$
    norm(F(y))>=frac(kappa S(x),2) norm(y-x).
$
The only zero in the ball is $x$. On its boundary we have
$d(y)S(y)<=3d(x) S(x)$ from the distance comparison. Hence
$f(y)>=kappa^2/1536$ there. Any connected subset of
${f<tau}$ containing $x$ stays inside the ball when
$
                 tau<=kappa^2/2048=2^(-8W-15).
$
This separates each regular zero from all other zeros, even if
some of the others are singular. Singular zeros need a separate
argument if the count is to include them on this same input.

#pagebreak()
= Cost of the precision and two growth targets

Since $m=n+3>=4$ we have
$
 W=5^m (3m+1+32h(4m+22))<=512 m h 5^m, \
 8W+15<=2^13 m h 5^m<=2^(13+4m) h .
$
Take $h=2^(500n^2)$. Then $2^(J(n))>=8W+15$, so page four
proves the first equality of (1). Also $4n+25<=n^2$ for $n>=8$.
Every all-regular input has at most $M(n)$ roots. Conversely,
#hei gives an integer maximizer with every root regular and
nonzero total charge within the stated bound by the #bit.
This proves the second equality. We need no information about
the complex fiber of this particular maximizer.

== Consequences

For $0<tau<=1/2$ let $m(tau)$ count components of ${f<tau}$
containing a zero. Set $L=log_2 (1/tau)$.

+ A uniform bound $m(tau)<=C (n+log(1+L))^C$ on the restricted
  family implies General Polynomial Maxwell.
+ Even a bound
  $
         m(tau)<=C n^C exp(C (log(1+L))^beta)
  $
  there, for any fixed $0<beta<1/2$, would imply
  $M(n)<=exp(o(n))$.

Indeed at $tau=tau_(J(n))$ we have $log(1+L)=O(n^2)$.
The second estimate costs $O(log n+n^(2 beta))$ in the
logarithm of the count. The endpoint $beta=1/2$ would
only give $O(n)$ by this calculation. It suffices to obtain
either estimate at the single indicated precision.

For comparison, #lp gives a bound polynomial in $n$ times
$1+L$ on arbitrary inputs. Substituting $L=2^(J(n))$ there
costs more than the general exponential degree estimate.
The short list of precision doublings alone gives no saving.

#pagebreak()
= A bound along a single chain would suffice

At each level $0<=j<=J(n)$ retain the components of $U_j$
meeting ${f<=tau_j/16}$. This is exactly the #core used by
the #comp. At level zero there are at most $C n$ such
components, and at every level their number is finite.
Each retained component at a positive level has a unique
retained parent by nesting and the inner test.

For a retained parent $A$ at level $j<J(n)$ let $b_(j)(A)$ count
its retained children at level $j+1$. These degrees can be
defined without locating any zero of $F$. At each equilibrium
$x$ let $A_(j)(x)$ be its retained component and put
$
     B(x)=sum_(j=0)^(J(n)-1) log b_(j)(A_(j)(x)).
$
Each factor inside the logarithm is at least one along this
chain. On the restricted arrays of (1),
$
                 sum_(x:F(x)=0) exp(-B(x))<=C n .        quad (4)
$
Indeed give every retained component at level zero one unit
and divide a parent's mass equally among its retained children,
discarding it if there are none. A terminal component contains
at most one zero by (1). Summing its inherited mass over those
that do contain a zero proves (4).

Thus a uniform $B(x)=o(n)$ would suffice for a subexponential
bound, and $B(x)=O(log n)$ for a polynomial one. An interval
with one child per step costs nothing. Conversely, if there
are at least $exp(c n)$ roots for fixed $c>0$, at most
$C n exp(c n/2)$ have $B(x)<=c n/2$.

This is a sufficient test. Thin side branches can make it
expensive even on a tree with few leaves. Any assignment
of positive shares with sum at most one per parent works
as well, using the negative log of the chosen share at each
step. To be useful, the shares should be controlled by the
field or geometry without assuming a count of the descendants.
No such uniform control is proved here.
