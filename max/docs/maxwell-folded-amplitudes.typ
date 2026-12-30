#set document(title: "Growing support of the pair sums at all amplitudes")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[the largest minor estimate]
#let fp = link("maxwell-folded-potential.typ")[the fourth-order contact theorem]
#let fa = link("maxwell-folded-approximation.typ")[folded approximation]
#let ps = link("maxwell-parabolic-strip.typ")[the two-contact argument]
#let op = link("maxwell-reflected-strip.typ")[the opposite-pair estimate]
#let ii = math.upright("i")

= Growing support at every amplitude

Put signed Coulomb charges at
$(T,T^2,0)$ for $T=plus.minus a_l$,
$0<a_1<dots<a_m<=1$. Call $u_l=a_l^2$ a level
and put $n=2m$. Write the strengths as
$
    q_(l,plus.minus)=plus.minus b_l+sigma D_l, quad
              max_l abs(D_l)=1, quad 0<sigma<=1.
$
Suppose only $k$ of the pair sums are nonzero.
With the margins and a fixed quartet gap below we
give a bound
$
                         n^(O(2^k k^3))
$
on the off-plane physical equilibria, in a range
specified on the next page. This allows $k$ to grow.
For example the bound is subexponential for
$k<=(1-epsilon)log_2 n$, with fixed $0<epsilon<1$.
We allow arbitrarily unequal nonzero pair sums.
There is a version with small errors on all the
other levels and a version with an angular gap.

The proof combines #fa at very small amplitude
with an effective argument for #fp at other
amplitudes. There are two costs. We need to
separate a finite collection of coefficient tests
from simultaneous vanishing. We also have to omit
a growing number of levels when counting the roots.

These are paper bounds. We retain the fixed
geometric assumptions even for growing $k$.
If every pair sum is zero, #op bounds the
isolated physical roots separately.

#pagebreak()
= Statement

Fix $A,B>=1$. Assume all signed node gaps are at
least $n^(-A)$ and $n^(-A)<=abs(q_(l,plus.minus))<=1$.
For any four distinct nodes $I$ with sum of modulus
at most $n^(-B)$ require two complete levels or
$
       min_(epsilon in {1,-1}^I)
          abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
Take $delta=1$ if only complete levels occur.
Otherwise require $C_* h log n<=delta<=1$, where
$h$ is the largest gap of the ordered $arccos T$
including $0,pi$. Use
$
              B_k=3 dot 2^k (7k)^3, quad L=k+2 B_k .
$

*Theorem.* Take $n$ sufficiently large, $1<=k<=m$
and $L<=n/100$. With suitable constants $C_*,C,J$
depending only on $A,B$, assume at most $k$ of the
$abs(D_l)$ exceed
$
 exp(- exp(C k B_k) (log n+min(log(1/sigma),n^J))) .          quad (1)
$
Then all off-plane physical equilibria are
complex isolated on their positive lifts. Their
number with complex local multiplicities is at most
$
                         n^(O_(A,B)(L/delta)) .              quad (2)
$
Here positive means all distance radicals positive.
There is no further test on the strengths.

The constants and threshold on $n$ are independent
of $k,sigma,delta$. Thus (2) is subexponential
whenever $2^k k^3 (log n)/delta=o(n)$. For fixed
$k$ and fixed angular gap it is polynomial.
The factor $1/100$ is just a convenient restriction
for the distance cutoff.

#pagebreak()
= Reduction to the larger amplitudes

Enlarge the selected set to a list $K$ of $k$
levels containing some $abs(D_l)=1$. We have
$k<=log_2 n$ and $k 2^(k-1)<=n$. First use the
corollary on pages twenty-six through twenty-eight
of #fa. For $N$ an integer of size $n^D$ with $D$
sufficiently large, all its size requirements hold.
Fix $J$ sufficiently large after $D$ for
$
                 sigma<=exp(-n^J)
$
to imply the amplitude hypothesis there. Then
(1) implies its tail hypothesis as well. We obtain
a bound $n^(O_(A,B)(1/delta))$ and the stated
isolation in this range.

Henceforth use
$
       sigma>=exp(-n^J), quad H=log n+log(1/sigma) .
$
First put $D_l=0$ outside $K$, preserving the odd
strengths $b_l$. The discarded numbers were at
most $exp(-H exp(C k B_k))$. Thus
$abs(b_l)>=n^(-A)/2$ outside $K$ for large $C$.
The data on $K$ may still include zero $D_l$.
Use the notation $P$ for changing polynomial
bounds in $n$ with powers depending only on
$A,B$. This convention allows dependence on $J$.

We will omit $K$ and at most $2B_k$ other levels.
For every remaining contact we will have a lower
bound on a holomorphic function on a disk.
In the count it is the *logarithm* of the
reciprocal lower bound that matters. We first
give the required quantitative algebraic tool.

#pagebreak()
= A real estimate on a box

Let $f_i$ be any finite nonempty list of integer
polynomials in $v>=1$ real variables and set
$P_0=sum_i f_i^2$. Suppose $P_0$ has degree at most
$d>=2$ and coefficient sum in absolute value at
most $e^b$ with $b>=1$. If the $f_i$ have no common
zero on $[-R,R]^v$ with $R>=2$ an integer, then
$
          min P_0>=exp(-(b+log R)d^(O(v)))                   quad (3)
$
on the box, with absolute powers.

To prove this, perturb $P_0$ by adding
$epsilon sum_j x_j^(2d+2)$ with $epsilon>0$.
Along a sequence tending to zero the minima are
attained in the relative interior of a fixed face,
allowing also the whole box. The values of the
unperturbed polynomial there tend to its minimum
by uniform convergence. Set the fixed coordinates
to $plus.minus R$ as prescribed by that face. Write
$P_1$ for the resulting integer polynomial in $r$
free variables. Its coefficient sum is at most
$e^b R^d$. For $r=0$ the positive integer value
already suffices.

At each minimizer the equations in the free
coordinates are
$
           x_i^(2d+1)=-frac(partial_i P_1,(2d+2) epsilon) .
$
Reduce $P_1$ times each monomial with individual
exponents at most $2d$ using these rules until
only such monomials remain. At each step the total
degree drops, so along any term there are at most
$D=d+2d r$ reductions. No uniqueness of the final
expressions is needed.

#pagebreak()
= A determinant for the minimum

Put $S=(2d+2)^D epsilon^D$. After multiplication
by $S$ the reduced expressions give an integer
polynomial matrix $M(epsilon)$ of size
$s=(2d+1)^r$, one row for each starting monomial.
The coefficient sum in any row over the columns
and powers of $epsilon$ is at most
$
                    ((2d+2)^2 e^b R^d)^(D+1) .
$
Indeed one replacement multiplies the sum of the
numerator moduli by at most $d e^b R^d$, and clearing
the common denominator costs at most $(2d+2)^D$
on the coefficients. Evaluate at the minimizing
point using the column of all the monomials.
It has an entry one. Thus
$
                  det(S z I-M(epsilon))=0
$
at $z=P_1$ there. The polynomial on the left
is nonzero by its leading coefficient in $z$.
Its coefficient sum is at most
$exp((b+log R)d^(O(v)))$ by the determinant
expansion with $s!$ terms.

Take the lowest power of $epsilon$ with nonzero
coefficient polynomial, divide by that power
and pass to the limit. The minimum is a positive
root of this nonzero integer polynomial in $z$.
After removing any power of $z$, the constant
term has modulus at least one. For a root less
than one, the other terms have sum in modulus
at most the root times the coefficient bound.
This gives (3).

We use real and imaginary parts for complex
equations. Rational numerical coefficients can
be cleared equation by equation, including in
the bounds any resulting factors on residuals.

#pagebreak()
= Coordinates of a contact

Fix two levels $a=u_i$, $b=u_j$, $i<j$, outside
$K$. Put $A_l=a_l b_l$. Denote the common levels
of $K$ by $v_l=u_l$ for $l in K$. Define
$
  w^3=-A_j/A_i, quad c=w^2, quad Q(v)=(v-a)(v-b), \
  N(v)=frac(v-a,b-a), quad T(v)=1+(c-1)N(v).
$
Here $T(v)$ is a direction in the two coefficients
of a monic quadratic. Take all three choices of
$w$ and all $s_l^2=Q(u_l)$ on the exterior of
$i,j$. The contact coordinates use
$
  U=t^2, quad Z_*=U z, quad X=U x, \
   R(v)=Q(v)+U T(v)+Z_* N(v), quad B_*=X^2 .
$
Write $p$ for $t$ times the Coulomb potential,
with the two radicals of a level satisfying
$r_(l,plus.minus)^2=R(u_l) minus.plus 2 a_l X$.
At $i,j$ the radicals divided by $t$ start at
$1,w$ respectively. Elsewhere both radicals
start at $s_l$.

We use pages thirteen through eighteen of #fp.
There the contact equation uses the unique
small graph
$
       p_x=p_z=0, quad x(0)=z(0)=0, quad
                      f(t)=frac(p_(*)(t),sigma t) ,
$
where $p_*$ denotes the value on this graph.
Here $f$ is holomorphic since the two internal
pair sums vanish and the exterior terms of $p$
have a factor $t$. Put $s=8+6k$.

#pagebreak()
= The inputs from the folded potential

In these coordinates the expansion in #fp is
$
 p=p_(0)(x,z)+t^3 x H_(1)(U,Z_*,B_*)+
                           sigma t F(U,Z_*,B_*) .             quad (4)
$
Here $p_0$ uses only $i,j$ with their odd strengths.
The function $H_1$ comes from all exterior odd
terms. The even exterior part $F$ is the sum on
$K$ of the two reciprocal radicals times $D_l$.
In particular
$
  F_(0)(U)=F(U,0,0)=sum_(l in K)
                frac(2 D_l,sqrt(Q(v_l)+U T(v_l))) .
$
Use the specified roots. The two facts we need are
as follows.

+ If $[t^j] f=0$ for $1<=j<=s$, then
  $
            [U^p] F_0=0 quad (1<=p<=3), quad
                            F_0 " is nonconstant".            quad (5)
  $
  This holds with arbitrary analytic $H_1$.
  Also $[t^(2p)] f=[U^p] F_0$ for $1<=p<=3$ even
  without the vanishing assumption.
+ For fixed distinct $v_l$ and fixed $D_l$, at
  least one nonzero, (5) is possible at no more
  than $B_k$ distinct monic quadratics $Q$ with
  two different roots $a,b$ and $Q(v_l)!=0$.
  All signs and all affine directions nonzero at
  both roots are allowed. This is Theorem 2 of
  #fp, dropping zero weights.

The nonconstancy in (5) can be tested through
degree $k$. Indeed the positive moments of the
$k$ slopes $T(v_l)/Q(v_l)$ satisfy a recurrence
of order $k$, by their monic root polynomial.

#pagebreak()
= One chart with a small jet

We claim that in each chart the maximum of
$
   abs([t^j] f) quad (1<=j<=s), quad
            abs([U^p] F_0) quad (1<=p<=k)
$
is at least $e^(-T_0)$ with
$
               T_0=H exp(C_0 (k+1)^3 log(k+2))                quad (6)
$
for a suitable constant $C_0$. We spell out the
size of the polynomial system used in (3).
This system concerns just one chart.

Use real variables for $a,b,v_l$, the odd strengths
$b_i,b_j$, the $D_l$ on $K$ and $sigma$. Require
$a,b,v_l$ distinct and positive using square roots
and inverses. Require $sigma,b_i,b_j$ nonzero by
inverses. Fix a maximizing $D_l$ to its value
$plus.minus 1$. Include the chosen $w$ and $s_l$
for $l in K$ with their equations and inverses.
Use the positive roots of $a,b,v_l$ in the actual
data, requiring positivity by squares if needed.
The equations use ordinary products for all inverse
tests, with the product set equal to one.

Give $H_1$ arbitrary complex coefficients through
total degree $s+2$, using a polynomial with these
coefficients. Include as variables the Taylor
coefficients of $x,z$ in $t$ through degree $s+1$,
with constants zero. Impose the coefficient
equations of $p_x=p_z=0$ through order $s+1$.
Impose also vanishing of the coefficients in the
display at the top of the page, multiplying the
$f$ coefficients by $sigma$ to use coefficients
of $p$ directly. No real solution exists. Indeed
the transverse Hessian has off-diagonal entries
$3 A_i/c$ and zero diagonal, so the equations
give the actual jets. Now apply (5) and the
recurrence on page seven.

#pagebreak()
= Size of the one-chart test

Here are details justifying (6). There are
$O((k+1)^3)$ real variables, including the
coefficients of $H_1$. Degrees and logarithms
of coefficient sums after clearing numerical
denominators are $(k+1)^(O(1))$.

For these bounds use the two internal expressions
$
 b_i sum_(e=plus.minus 1) frac(e,sqrt(1-2e sqrt(a) x)), \
 b_j sum_(e=plus.minus 1) frac(e,sqrt(c+z-2e sqrt(b) x))
$
for $p_0$. Expand around $1,w$. For $F$ use
the powers at $s_l$ with perturbations of
$Q(v_l)$ equal to
$
        U T(v_l)+U z N(v_l) minus.plus 2 sqrt(v_l) U x .
$
After using the inverse variables, binomial
expansion through order $s+3$ in each expression
suffices also for the first derivatives. Indeed
$x,z$ have zero constant and the other arguments
begin at positive order. The binomial coefficients
have a common denominator dividing $4^(s+3)$ for
power $-1/2$. Substitutions use products of
polynomially many polynomials of polynomial
degree and polynomial logarithmic coefficient sum,
and at most exponentially many such terms with
polynomial logarithm. This gives the bounds.

Use the actual unmodified odd strengths for $H_1$.
Truncating $H_1$ as above does not affect any
tested coefficient since all its arguments start
in order at least two in $t$ even before graph
substitution. Its coefficients are bounded by
$n^(O(k+1))$ by the exterior gaps and expansion
on a fixed inverse polynomial polydisk. The graph
jets have the same bound by the uniform analytic
disks on pages six to eight of #pp. Those disks
use only the internal odd margins, gaps and upper
bounds on exterior strengths.

#pagebreak()
= Retaining a nonzero moment

An integer box in (3) thus suffices with
$log R=O((k+1)^(O(1)) H)$, including the cost of
$1/sigma$. The actual values, with the indicated
truncations, satisfy all equations exactly except
possibly the final two lists of coefficients.
In the latter the multiplier $sigma$ has modulus
at most one. The degree, coefficient and variable
bounds of page nine in (3) prove (6), increasing
$C_0$ to include the numerical clearing factors
and the number of equations.

Next put
$
            T_1=H exp(C_1 k B_k) .                           quad (7)
$
Take $C_1$ sufficiently large after $C_0$. Call a
pair $i,j$ exceptional if for some chart there
$
                max_(1<=j'<=s) abs([t^(j')] f)<e^(-T_1) .     quad (8)
$
For each such witness all three moments of (5)
have modulus below $e^(-T_1)$, and some coefficient
$[U^r] F_0$, $1<=r<=k$, has modulus at least
$e^(-T_0)$. These statements use the exact
coefficient identities and (6).

We will show that at most $B_k$ distinct pairs
are exceptional. For this purpose we need to use
a common input in $B_k+1$ charts at a time.
Introducing all the Taylor coefficients of each
chart anew would cost extra powers of $k$ in
the exponent of (7). Instead, we will retain
only the single nonconstant moment and the first
three derivatives, and eliminate the radical signs
within each chart.

#pagebreak()
= Using a common sign in four tests

Fix one witness with the selected $r$. Write
$
  Q_l=Q(v_l), quad tau_l=(b-v_l)+(v_l-a)c, quad
        p_*=max(3,k), quad Z=product_(l in K) Q_l^(p_*+1) .
$
Here $p_*$ is an integer only in this calculation.
Choose roots $y_l^2=Q_l$. With
$epsilon in {1,-1}^K$ define
$
      M_(p,epsilon)=sum_(l in K)
                 frac(epsilon_l D_l tau_l^p,y_l Q_l^p),
                 quad S_(p,epsilon)=Z M_(p,epsilon) .
$
For the actual word the $p$th coefficient of
$F_0$ is $2 binom(-1/2,p) M_(p,epsilon)/(b-a)^p$.
Hence for some common word
$
   abs(M_(p,epsilon))<=n^(O(k+1)) e^(-T_1) quad (p=1,2,3), \
                abs(M_(r,epsilon))>=n^(-O(k+1)) e^(-T_0).
$
Use an auxiliary complex variable $v$ equal to
$1/M_(r,epsilon)$ at that word. In the polynomial
below abbreviate $S_(p,epsilon)$ by $S_p$ inside
the factor for $epsilon$. In a formal variable
$zeta$ take
$
    product_epsilon (S_1+zeta S_2+zeta^2 S_3
                                    +zeta^3 (v S_r-Z)) .      quad (9)
$
All its coefficients are polynomials in the
original level, direction and weight variables
and $v$ with integer coefficients. Indeed in
$S_p$ remove $1/y_l$ by $y_l/Q_l$. All exponents
of $Q_l$ are then nonnegative. The product is
invariant under each sign change of the $y_l$,
so we can replace their squares by $Q_l$.

#pagebreak()
= The simultaneous system

When every $Q_l!=0$, vanishing of all coefficients
of (9) is equivalent to a single word satisfying
$
        M_(1,epsilon)=M_(2,epsilon)=M_(3,epsilon)=0, quad
                             v M_(r,epsilon)=1 .
$
This uses the integral domain property in $zeta$.
The word is allowed to vary between charts. The
degree and the logarithm of the coefficient sum
of (9) are at most $exp(O(k))$ by the product,
including the substitution of the squares.
At the actual witness all its coefficient moduli
are bounded by
$
             exp(-T_1+exp(O(k)) T_0) .                        quad (10)
$
Indeed the factor for its word has coefficient sum
at most $n^(O((k+1)^2)) e^(-T_1)$ since the last
term vanishes. All others have coefficient sum
at most $n^(O((k+1)^2)) exp(T_0)$ up to absolute
factors, by the formula and the bound on $v$.

Suppose $B_k+1$ exceptional pairs have been chosen,
each with a witness and index $r$. Take common
real variables $v_l,D_l$ on $K$, fixing one $D_l$
to $plus.minus 1$ as before. In each chart use real
$a,b$ and complex $c,v$. Impose vanishing of all
coefficients in (9). Require distinct common levels,
and within each chart require $a!=b$, $c!=0$
and all $Q_l!=0$. Require all the quadratics $Q$
to be distinct. We need just one extra variable for
these inequalities. Use the inverse of the product
of squared moduli of all the differences and the
other required nonzero quantities. For different
quadratics use the squared Euclidean distance
between their coefficient pairs.

#pagebreak()
= Bounding the number of exceptional pairs

No real solution is possible by the second fact
on page seven. In fact the nonconstancy and derivative
tests just used make sense for distinct real
$a,b$ in any order and complex $c!=0$. They give
directions nonzero at both roots, and common
nonzero data for at least one exterior level.

At the actual witnesses all the quantities
in the inverse product have inverse polynomial
lower bounds. For the coefficient distance, take
a root of one quadratic that is not a root of the
other. The latter has modulus there at least
the square of the minimum level gap, and the root
has modulus at most one. This gives the distance
bound. There are $O((B_k+k)^2)$ factors.
Consequently a box with
$
                     log R<=exp(O(k)) T_0
$
suffices including $v$ and the extra inverse.
The number of variables is $O(B_k)$ and the degree
and logarithm of the coefficient sum of the real
sum of squares are at most $exp(O(k))$. This
includes the real and imaginary expansions and
the inequality equation. Their size bounds follow
from products with $exp(O(k))$ factors of polynomial
size in $k$ or the explicit estimate for (9).

By (3) the maximum residual is therefore at least
$
                    exp(-T_0 exp(O(k B_k))) .
$
All equations except for the coefficients in (9)
hold at the actual data. Since
$(k+1)^3 log(k+2)=O(k B_k)$, the lower bound
contradicts (10) for large $C_1$. The constants in
the estimates preceding this choice are independent
of $C_1$. This proves the assertion on page ten.

#pagebreak()
= The analytic input to the count

Omit $K$ and all endpoints of exceptional pairs,
a set $E$ of at most $L$ levels. Return to the
original strengths, including the tail (1).
Use the parameter disks of #pp with
$
 q'_(l,plus.minus)=(1+z_l) q_(l,plus.minus)+sigma y_(l,plus.minus) .
$
Their radii are fixed sufficiently small inverse
powers of $n$, independent of $k$. Work in
independent complex coordinates $X,Y,D$, putting
$
   Q(T)=T^4+(1-2Y) T^2-2 X T+D, quad r_T^2=Q(T)!=0, \
            sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .              quad (11)
$
Here $Q$ is now a quartic in the signed node
parameter $T$. At actual positions $D=X^2+Y^2+Z^2$.
The change to the monic coefficients is regular
off the plane, with at most two heights.

At each pair outside $E$ use again the graphs of
page six for $p=t sum_T q'_T/r_T$. On a fixed
inverse polynomial disk in $t$ they are unique in
a fixed inverse polynomial ball, holomorphic also
in the parameter disks with slack, and
$
              cal(R)=(t p'_(*) - p_*)/sigma
$
has modulus bounded by $P$. Here $p_*$ is once
more the stationary value and the prime denotes
the derivative in $t$. These are the uniform
implicit and amplitude estimates on pages six
to eight and twenty-nine of #pp. Indeed the odd
internal components have inverse polynomial
margins, the normalized internal even components
are small and all exterior terms in $p$ contain
$t$. No bound here depends on the number of
omissions or on the reciprocal of the amplitude.

#pagebreak()
= A lower bound on smaller disks

At zero parameter changes, first without the tail,
we had $cal(R)=t^2 f'$. By absence of (8) the
modulus of some coefficient of order at most
$s+1$ is at least $exp(-T_1)$.

Restoring the tail changes $p$ and its first
derivatives by at most $P sigma exp(-H exp(C k B_k))$
on the analytic disks, using slightly smaller
ones for derivatives. Contraction changes the
graphs by at most the same bound, increasing
$P$. The same holds for $p_*$ and its derivative
on smaller disks by Cauchy, so the change in
$cal(R)$ costs at most $P exp(-H exp(C k B_k))$.
In coefficients through order $s+1$ this costs
$
                  n^(O(k+1)) exp(-H exp(C k B_k)) .
$
Take $C$ in (1) sufficiently large after $C_1$.
Thus the chosen coefficient still has modulus at
least $exp(-T_1)/2$.

In particular for any fixed sufficiently large
$F_*$ and $r_*=n^(-F_* L)$ we obtain
$
   sup_(abs(t)<=r_* /2) abs(cal(R)(t))>=exp(-M), \
   M= T_1+O((k+1) L log n)<=n^(O(L)) .                       quad (12)
$
Use Cauchy's estimate and (7) with $k<=log_2 n$,
$H<=log n+n^J$. The bound will be used for one
fixed $F_*$ in a moment. It persists with another
factor two at good centers sufficiently close to
the original strengths since the list of charts
is finite at each $n$.

We next give the details of allowing the growing
set $E$. The notation $P$ continues to mean fixed
polynomial bounds, as distinct from $n^(O(L))$.

#pagebreak()
= The distance bands

Write
$
     S=max(1,abs(X),abs(Y),abs(D)), quad
     d=min_T abs(Q(T))/S, quad u=abs(X)/S, \
     R_0=(product_T abs(Q(T)))^(1/n), quad
     Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2)
$
on the cycle of increasing signed nodes.
For fixed sufficiently small inverse polynomial
$d$ or smaller, solutions of (11) have a unique
quartet of small nodes, with moduli $abs(Q(T))/S$
in $[d,P d]$ and all other moduli at least $1/P$.
Also $S<=P$. All physical lifts have $d>=1/P$.
Take a small fixed inverse polynomial
$eta_0=n^(-G_0)$. At $u<=2eta_0$ and sufficiently
small $d$ the quartet is reflected, meaning two
complete levels. Conversely on any small reflected
quartet $u<=P d$. These facts follow by Vandermonde
inversion, quartic interpolation and the root
comparisons on pages five and six of #pp. Here the
constant powers can be fixed before any powers
times $L$. The angular gap when used is at least
$1/n$.

On the small quartets we have
$
              R_0/S>=d^(4/n)/P, quad Y_0<=P d^(-2) .         quad (13)
$
Indeed use the exterior lower bounds in the
product, and for the cycle at most four factors
enter the small quartet. Ratios within it cost
$P$. On the exterior the total variation of
$log(abs(Q(T))/S)$ on retained adjacent edges
costs $O(log n)$ by integrating modulus thresholds.
The number of crossings of each threshold is
bounded absolutely by the degree of $abs(Q(T))^2$
on the real line.

#pagebreak()
= The multiplier for omissions

Set
$
          Y_*=n^(A_0 L) Y_0
                        product_(l in E) abs(Q(a_l)/R_0)^4.
$
Use $A_0$ fixed large so that $Y_*>=1$ at physical
lifts. Indeed $R_0/S$ is bounded above by an
absolute constant and $Y_0>=1$ on positive lifts.
On (11) we have
$
       Y_*<=n^(O(L)) max(1,d^(-16L/n)) Y_0 .                 quad (14)
$
This follows from (13) on small quartets and
$R_0/S>=1/P$ otherwise. If the small quartet is
reflected and uses a level in $E$, one numerator
is at most $P d S$. Then
$
                    Y_*<=n^(C_2 L) d^(2-16L/n) .             quad (15)
$
Here $C_2$ is independent of the band choices below.
The exponent of $d$ exceeds one by $L<=n/100$.

Choose fixed sufficiently large constants
$F,F_*,F',G$ in this order and put
$
 tau=n^(-F L), quad r_*=n^(-F_* L), \
 tau_-=n^(-F' L), quad eta=n^(-G L) .
$
For $u<=eta$, $d>=tau_-$ only use the inner test
on lifts with
$
            abs(r_(l,+)/r_(l,-)-1)<1/2 quad "for every" l .
$
This agreement has no boundary here since the
square ratios differ from one by $O(eta/tau_-)$.
It holds on the physical lifts. For $d<=2tau$
on the selected part the quartet is reflected.
If it meets $E$, (15) gives $Y_*<1/2$ near
$d=tau$ by the choice of $F$.

#pagebreak()
= A moving inner cutoff

On this agreeing region define $V$ for $d>=2tau$
by $(log Y_*+1/4)_+$, taking zero at $Y_*=0$.
At $d<=2tau$ on a quartet meeting $E$ keep this
formula down to $d=tau$, then use zero. On the
other quartets take
$
     V=( log Y_*+1/4 - C_3 L (log n) chi(abs(t)/r_*) )_+       quad (16)
$
down to $d=tau_-$, with zero below. Here $chi$
is a smooth nonnegative cutoff equal to one
below one and zero above two.

Indeed on such a quartet $i,j$ the lifts lie
in the charts of page fourteen. We have
$d/P<=abs(t)^2<=P d$, and $abs(x)<=P eta/tau_-$.
The odd equation of (11) then fixes one of the
three separated cube roots up to small errors
as on page six of #pp. The exterior signs are
locally fixed. The implicit graph and unique
chart description there apply since the new
radii satisfy all the needed fixed inverse
polynomial inequalities. In particular the sign
of $t$ is chosen from the radical at the positive
node of level $i$.

Taking $F_*$ large after $F$ puts the transition
below $d=2tau$, and taking $F'$ large after $F_*$
ensures $chi=1$ near $d=tau_-$. By (13), (14)
throughout $d>=tau_-$ on (11) we have
$
              Y_*<=n^(C_4 L) Y_0, quad Y_*<=n^(C_4 L)
$
for some fixed $C_4$ after these choices, increasing
it to cover both inequalities. In using (14)
we used $L/n<=1/100$. Thus $C_3$ sufficiently
large makes (16) zero near the lower cutoff.
Fix $G$ large enough for the preceding estimates.

#pagebreak()
= A test for intermediate displacements

First on $u<=2eta_0$ take
$
      U=((n^(M_1 L) (abs(X)/R_0)^4 Y_0)^2-1)_+               quad (17)
$
above $d=tau'=n^(-F_3 L)$, and zero below.
Choose $M_1$ sufficiently large after $G,C_4$,
then $F_3$ sufficiently large after $M_1$.
Near this cutoff the quartet is reflected, so
$u<=P d$. By (13) the product inside the square
is bounded by
$
                       n^(M_1 L) P d^(2-16/n) .
$
Thus (17) vanishes near the cutoff. It is
continuous and subharmonic along holomorphic
solution disks, since the factors are moduli
of holomorphic functions or positive powers of
nonvanishing holomorphic moduli.

For $eta/2<=u<=2eta$, $d>=tau_-$ we have
$abs(X)/R_0>=eta/O(1)$. Hence the product in (17)
is at least $2Y_*$ for our choice of $M_1$.
This gives $U>=V$ by the elementary inequality
$log y+1/4<=4y^2-1$ for $y>=e^(-1/4)$.
At physical lifts with $u>=eta$ in this region
of definition $U>=1$. Also
$
                      U<=n^(O(L)) Y_0^2
$
above its cutoff since $R_0/S>=d$.

If there are only reflected small quartets,
(17) works on the entire range of $u$. Otherwise
we use a second test at the fixed displacement
$eta_0$. We explain why the angular mesh constant
can still be fixed independently of $L$.

#pagebreak()
= Angular normalization

Write $tau_1=n^(-F_1)$ for a fixed sufficiently
small inverse power. Use the multiplier of pages
six through nine of #ps. Give each angle of a
signed node weight $mu_T$ equal to the length
of its nearest-angle cell divided by $pi$. Put
$
 R=product_T abs(Q(T))^(mu_T), quad
 R_*=exp(frac(1,pi) integral_0^pi log abs(Q(cos t)) dif t).
$
Then $R_(*)/S$ stays between absolute positive
constants and for $d>=tau_1/2$
$
             abs(log(R/R_*))<=C' h (F_1+1) log n
                                                  <=delta/200 .   quad (18)
$
This is the threshold integration bound there,
taking $C_*$ on page two sufficiently large
after $F_1$. Also $R/S$ is bounded above by an
absolute constant from the coefficients alone.

For each of the four roots $z_j$ of the quartic
choose either inverse coordinate
$2z_j=w_j+1/w_j$. Put
$
    v=sum_j w_j, quad a(v)=frac(-2v^2-16-delta^2,16-delta^2).
$
For positive integer $p$ use the Chebyshev
polynomial $T_p$ and define
$
       J_p=e^(-p delta/8) max
              frac(abs(T_p (a(v))),(16 R product_j abs(w_j))^(2p)) .
$
The maximum runs over all choices. This
description gives subharmonicity on solution
disks also after multiplying by a holomorphic
modulus and powers of nonvanishing holomorphic
moduli, by finite ramification and removability
as in #ps. The identity
$
 frac(1,16 R_* product_j abs(w_j))=
                     product_(abs(w_j)>1) abs(w_j)^(-2)
$
and the Chebyshev recurrence give $J_p<=exp(O(p))$
above $d=tau_1/2$ by (18).

#pagebreak()
= Estimates at a fixed distance

Use
$
    ell=max(L,ceil(F_1)), quad
           p=ceil(K_1 ell (log n)/delta) .
$
All constants will be fixed and $p<=n^3$ for large
$n$, since $delta>=1/n$. On $d>=tau_1/2$ we have
$
       J_p>=1 quad "if physical or" u<=2eta_0 .
$
Indeed the larger inverse coordinate at $a(0)$
has log modulus $log((4+delta)/(4-delta))>=delta/2$.
At a physical position choose inner $w_j$ in
conjugate pairs, making $v$ real. At $u<=2eta_0$
choose $w_j$ within $O(eta_0^(1/8))$ of opposite
inner pairs by root continuity for the even part
and the quadratic inverse coordinates. Thus $v$
is that small and the log growth at $a(v)$ loses
at most $O(eta_0^(1/16))$. Since
$
                T_p ((z+1/z)/2)=(z^p+z^(-p))/2 ,
$
these estimates and (18) give the lower bound.
Take $G_0$ sufficiently large for the errors with
$p<=n^3$ as well as for page sixteen.

On the collar $tau_1/2<=d<=2tau_1$ all choices
of $v$ lie within $O((P tau_1)^(1/8))$ of the
imaginary segment $[-4 ii,4 ii]$ by quartic
interpolation and root continuity. At an angular
quartet the comparison values also have modulus
at least $delta$. Thus $a(v)$ is close to
$[a(0),1]$, or to $[-1,1]$ in the angular case.
The log modulus of the larger inverse coordinate
is at most $delta$ in the former case, and
$delta/100$ in the latter, by the same quadratic
continuity estimate with $F_1$ sufficiently large.
Using (18) gives on this collar
$
       J_p<=e^(2p delta), quad
         J_p<=e^(-p delta/16) quad "in the angular case".
$

#pagebreak()
= A second outer test

For $d>=tau_1$ put
$
           U_2=((n^(M_2 ell) (abs(X)/R)^ell Y_0 J_p)^2-1)_+
$
and take zero below. Choose $M_2$ large after
$M_1,G_0$, then $K_1$ large after $M_2$, and only
then choose $F_1$ sufficiently large. In the
transition $eta_0/2<=u<=2eta_0$ we have $d>2tau_1$
by page sixteen. There $U_2>=U$, since $J_p>=1$,
$abs(X)/R>=eta_0/O(1)$ and the product in (17)
is bounded by $n^(O(L)) Y_0$. Here $d>=1/P$
by reflection at small $d$ and $u>=eta_0/2$,
independently of $F_1,F_3$. Also
$U_2>=1$ at physical lifts with $u>=eta_0$.

On the collar of page twenty-one in the angular
case the product before squaring is at most
$
                 n^((M_2+C') ell+2F_1-K_1 ell/16)
$
by (13), (18) with a fixed $C'$ independent of
$F_1,K_1$. This tends to zero since $F_1<=ell$.
At a reflected quartet $abs(X)/R<=P tau_1$ there.
Thus the corresponding bound is
$
             n^((M_2+C''+2K_1-F_1) ell+2F_1)
$
with the same independence for $C''$. This
also tends to zero for the stated choices of
constants. In particular we do not need an
angular estimate at distance $n^(-F_3 L)$.

Therefore $U_2$ is continuous and subharmonic on
solution disks. Use $max(U,U_2)$ for $u<=eta_0$
and $U_2$ elsewhere. With the purely reflected
convention of page nineteen, write $W_0$ for the
resulting outer test. It vanishes below
$min(tau',tau_1)$ (below $tau'$ for (17) alone) and
$
                    W_0<=n^(O(L/delta)) Y_0^2
$
since $ell=O(L)$ and (18) holds wherever $U_2$
is used.

#pagebreak()
= Gluing and summing over signs

Use $W=max(W_0,V)$ where the inner test applies
and $W=W_0$ elsewhere. All selections and contacts
are locally constant where needed, with the cutoff
and dominance properties on pages seventeen through
nineteen and twenty-two. Thus $W$ is continuous on
the solution family. It is at least $1/4$ on the
original physical lifts and has a Borel majorant
on the full radical graph of the form
$
              n^(O(L/delta)) Y_0^2
                       bold(1)_(d>=n^(-C_5 L))               quad (19)
$
by the outer bounds and (14), (16), with $C_5$
sufficiently large. In particular the logarithmic
positive part is bounded by a fixed multiple of
the square of its argument before taking logarithms.

At any fixed position the sum of (19) over signs
is at most $n^(O(L/delta))$. Indeed the edge signs
in the cycle are independent except for one product
constraint, at a cost of two in an upper bound.
Under independent signs the mean square of each
factor is at most
$
          frac(1,2) max(1,abs(Q(T)/Q(T'))) .
$
The halvings cancel all sign choices. Threshold
integration as on page sixteen on the full cycle
costs $O(L log n)$ in the logarithm by (19).

Along holomorphic disks of solutions the negative
part of the Laplacian of $W$ is at most
$
 O(L log n) r_*^(-2) abs(dif t)^2
   bold(1)_(r_*<=abs(t)<=2r_*, Y_0>=n^(-C_6 L))              quad (20)
$
in the charts of (16). Here $abs(dif t)^2$ is the
area density given by the squared derivative.
Indeed on the transition add a sufficiently large
multiple of $L (log n) abs(t/r_*)^2$ to obtain
subharmonic functions before taking maxima. The
sign threshold follows from page eighteen.

#pagebreak()
= The list of sign choices

At most $n^(O(L))$ charts contribute to (20)
over the entire parameter polydisk. We include
the argument for this variable threshold.

For fixed $i,j,w$, retain the consecutive positive
edges of the cycle missing these two levels.
There are at least $m-5$ such edges. The product
of any omitted factors is at most $n^(O(L))$,
by the total logarithmic variation from page
twenty-three. On (20) discard also retained factors
below $1/n$. The number discarded at this step is
at most $O(L)$, since the product over all the
others still has that upper bound and the whole
cycle is at least $n^(-C_6 L)$. The choices of
deletions cost $n^(O(L))$.

The remaining product is at least $n^(-O(L))$.
Replace each radical there by its center value
$s_l$ in the contact chart. Since the exterior
evaluations have inverse polynomial margins,
the change per factor is $O(P tau)$ by the
formulas of page six. Taking $F$ large initially
makes it at most $n^(-3)$. The lower bound is
therefore retained up to a fixed factor.

At the center the remaining edges form a forest
on the exterior labels. Their relative signs
are independent under uniform signs of the $s_l$.
The same mean square bound as on page twenty-three
applies using $Q(u_l)$ from page six. The logarithmic
variation here costs just $O(log n)$ by the gaps
and fixed polynomial degree. Thus the mean square
of the center product is at most $2^(-m) n^(O(L))$
since at least $m-O(L)$ edges remain. Multiplying
by $2^(m-2)$ words and applying the threshold bound
gives the claim, including the deletion lists,
pairs and the three roots.

#pagebreak()
= Isolation and the mean estimate

We now apply pages twenty-one through twenty-five
of #pp. First every physical root is isolated on
its complex lift. On a putative irreducible curve
of solutions through the lift, no point can occur
in a retained chart region of (16). Otherwise
$t$ varies by uniqueness of the graph and
$cal(R)$ vanishes identically, contradicting (12).
Elsewhere $W$ is subharmonic along the curve,
including transitions with the omitted quartets.
On the compact normalization it is bounded and
extends over the finite omissions, hence is
constant. Some ratio of evaluations of the
quartic must vary since their values determine
the monic quartic up to scaling. Thus $d$ tends
to zero somewhere, making $W$ vanish. This
contradicts the physical lower bound.

Take good centers sufficiently close to retain
(12) with a factor two as on page fifteen. On
any line of parameters through a good center
with line coordinate $zeta$ on $abs(zeta)<=2$
inside the parameter disks, the full trace of $W$
is continuous off finitely many exceptions. Here
we use the open set of finite simple fibers of
constant size from #pp, available by rank three
and the individual parameter changes of page
fourteen. The trace is bounded at fixed $n$ by
(19) and the full degree bound.

The negative Laplacian error off the exceptions
on $abs(zeta)<=1$ integrated against
$log(2/abs(zeta))$ costs $n^(O(L))$. Indeed for
each chart in (20) fix $t$ on the transition,
except the discrete set where $cal(R)(t,0)=0$.
Jensen in $zeta$ bounds the sum of this logarithm
at its required zeros by
$
                        log frac(P,abs(cal(R)(t,0))) ,
$
using the uniform upper bound on page fourteen.
Each $(t,zeta)$ represents at most one lift in
the specified chart.

#pagebreak()
= Returning to the original strengths

On each circle of $t$ in the transition the
nonnegative logarithm on page twenty-five has
mean at most $n^(O(L))$ by (12), using the
Poisson density bound $1/3$ from a point in
$abs(t)<=r_* /2$. Change variables on each
regular branch in (20) and integrate on the
annulus, with constant $t$ branches contributing
zero. The area factor $O(r_*^2)$ cancels
$r_*^(-2)$. Together with the list size on page
twenty-four this gives the stated error.

The corrected mean on page twenty-four of #pp
therefore bounds the trace at a good center by
its unit circle mean plus $n^(O(L))$. In particular
this step adds the logarithmic potential of the
error measure to get a subharmonic function with
removable upper singularities. Average the line
directions over independent disks of a fixed
fraction of the parameter radii. Rotation invariance
gives the product disk mean.

Apply Theorem 1 of #pa to this last mean. The
parameters are $1+z_l$ and $y_(l,plus.minus)$
from page fourteen, with fixed polynomial density
bounds. The columns use at most two radicals, and
rank three follows by Vandermonde from the
individual changes for every $sigma>0$. The
pointwise sign sum on page twenty-three gives
an upper bound $n^(O(L/delta))$. There is no
cost from $1/sigma$ in this area estimate.

For any finite selection of original physical
lifts, use disjoint neighborhoods and conservation
of number at sufficiently close good centers.
By continuity their descendant weights are at
least $1/8$. This proves (2) with multiplicity,
allowing the two heights. The proof gives no
subexponential estimate once $2^k k^3 log n$
is comparable to $n delta$. In particular the
unrestricted reflected problem remains open.
