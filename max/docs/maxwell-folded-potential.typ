#set document(title: "Fourth-order contacts of a folded potential")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pr = link("maxwell-profile-resonance.typ")[the two resonances]
#let opp = link("maxwell-reflected-strip.typ")[the opposite-pair estimate]
#let dd = math.dif
#let dl = math.op("dlog")

= Fourth-order contacts of a folded potential

Put $n=2m$ signed Coulomb charges on $(T,T^2,0)$,
using parameters $plus.minus a_l$ with $0<a_1<...<a_m<=1$.
Write
$
        q_(l,plus.minus)=plus.minus b_l+sigma D_l,
        quad 0<sigma<=1, quad max_l abs(D_l)=1 .
$
Fix any positive integer $k$. Suppose just $k$
levels $u_l=a_l^2$ have $D_l!=0$. The $k$ nonzero
pair sums need no lower bound relative to one another.
The common scale $sigma$ may be arbitrarily small.
Pages twenty-three and twenty-four also allow errors
at all other levels.

We give a polynomial bound, with exponent depending
on $k$, on the number of off-plane physical equilibria
under inverse polynomial margins and a condition
on sums of four parameters. It applies for example
when no four distinct parameters have a small sum
except for two complete levels. There is also an
angular version. The case with all pair sums zero
uses #opp separately.

The proof allows the simultaneous cancellations in
#pr. We show that at most a bounded number of pairs
of levels can have the exceptional behavior. These
levels can then be omitted in the count. The main
input is a finiteness theorem on *all complex choices
of radicals* for a function of a monic quadratic.
Its proof uses a logarithmic differential identity
along a curve of inflections.

All results here are on paper. In particular the
dependence on $k$ does not give an estimate of this
kind when $k$ grows with $n$.

#pagebreak()
= Statement for the charges

Fix $k$ as on page one and $A,B>=1$. Assume $n$
sufficiently large depending on these choices. All
signed node gaps are at least $n^(-A)$ and
$
                 n^(-A)<=abs(q_(l,plus.minus))<=1 .
$
Test all sets of four distinct signed nodes whose
sum has modulus at most $n^(-B)$. If all such sets
are two complete levels take $delta=1$. Otherwise,
for each such set $I$ which is not two complete
levels require
$
    min_(epsilon in {plus.minus 1}^I)
            abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta, \
                    C h log n<=delta<=1 ,
$
where $h$ is the largest gap in the ordered list of
$arccos T$ including $0,pi$. Take $C$ sufficiently large
depending on $A,B,k$.

*Theorem 1.* Under these assumptions the physical
equilibria off the plane of the sites are isolated
on the positive complex lifts. Their number including
complex local multiplicities is at most
$
                      n^(O_(A,B,k)(1/delta)) .                quad (1)
$
There is no additional test on the nonzero strengths.

We use the notation and counting argument of #pp,
including its stationary graph at a contact with
two zero pair sums. The small-amplitude part of
the proof follows from #pl. For other amplitudes
the estimates on the graph will use only a fixed
number of Taylor coefficients. We first give the
geometric result behind them.

#pagebreak()
= A statement for monic quadratics

Take distinct complex numbers $v_1,...,v_k$ and
nonzero complex numbers $d_1,...,d_k$. Use monic
quadratics $Q$ in a variable $v$ and put
$
       r_l^2=Q(v_l)!=0, quad P(Q)=sum_l d_l/r_l .
$
The function is on the full radical graph. A direction
$T$ is a nonzero affine polynomial in $v$, up to a
nonzero scalar. Subscripts on $P$ are ordinary
derivatives in the two monic coefficients, so
$P_(T T)$ uses two copies of $T$ at the same point.
Take a point on the graph with $Q$ having two
distinct roots $a,b$. Require $T(a) T(b)!=0$.

*Theorem 2.* At most $B_k$ different $Q$ can occur
with
$
           P_T=P_(T T)=P_(T T T)=0                           quad (2)
$
and $P(Q+s T)$ nonconstant as a germ at zero,
allowing all signs and all the indicated directions.
One can take
$
                     B_k=3 dot 2^k (7k)^3 .
$
The condition on the germ only excludes lines
contained in one level of $P$.

All conditions are algebraic or constructible.
Indeed the nonconstant condition can be checked by
the coefficients of orders one through $k$. Up to
nonzero binomial factors these coefficients are
$
         sum_l frac(d_l,r_l) (frac(T(v_l),Q(v_l)))^j .
$
The powers for $j>=1$ satisfy a recurrence of order
$k$, even when slopes coincide. We will exclude any
algebraic curve of the indicated contacts with
varying $Q$.

#pagebreak()
= Two preliminary reductions

For any nonempty subset of the $v_l$, nonzero
weights $e_l$ on that subset, and $p=3$ or $5$, the
two equations
$
              sum_l frac(e_l,r_l^p) (1,v_l)=0
$
give only finitely many monic quadratics. For one
or two labels the columns are independent. Otherwise
if a curve existed, use the compact normalization.
Some ratio of the $Q(v_l)$ varies by interpolation
of the monic quadratic, so a ratio has a zero or pole.
Normalize the coefficient vector to have norm one
and take a limit along the curve at this point.
At least one evaluation tends to zero and at most two
can do so. In the two equations divide by a term
of largest modulus and take a further limit.
This gives a nonzero relation on at most two columns,
a contradiction.

Thus in (2) we can discard the finitely many critical
positions of $P$, by the case $p=3$. Elsewhere the
direction is determined by $P_T=0$. On a putative
algebraic curve of contacts with varying $Q$, take
its compact normalization and order $a,b$ on a finite
cover. Use meromorphic functions and identities on
this curve, working first at general points.

We may suppose that the projective direction varies.
Indeed if $T$ is fixed, then $P_T=0$ and its derivative
on the curve gives the vanishing of the mixed
derivative in directions $T,dd Q$. If $dd Q$ is
proportional to $T$ identically, the curve lies
in a line on which $P$ is constant, contrary to
the germ condition. Otherwise (2) makes both first
derivatives of $P_T$ zero generically. This is the
case $p=5$ just considered, after omitting the
labels where $T(v_l)=0$. If no labels remain then
the germ is constant.

#pagebreak()
= A moving direction

Take $T$ normalized by $T(a)=1$ and put
$
   Delta=b-a, quad c=T(b), quad N(v)=(v-a)/Delta, \
          g=P_N, quad u=P_(T N)/g .
$
Thus $g!=0$. As an affine polynomial with differential
coefficients write
$
  dd Q=T dd U+N dd Z, quad
  dd U=Delta dd a, quad dd Z=-Delta (dd b+c dd a).
$
These are one-forms, with no assertion that the
two names on the left are exact differentials of
global functions. The formulas follow by evaluating
at $a,b$ after differentiating $Q(v)=(v-a)(v-b)$.

Since $P_T=0$, differentiation and (2) give
$
      dd T=alpha T-u N dd Z, quad
                      alpha=-frac(c-1,Delta) dd a .
$
Indeed the first coefficient is given by
differentiating $T(a)=1$, and the second by
$P_(T N) dd Z+P_(dd T)=0$.
Thus neither $u$ nor $dd Z$ is identically zero,
by variation of the projective direction.

Differentiate $P_(T T)=0$ using also $P_(T T T)=0$.
The result is
$
               P_(T T N)/g=2u^2 .                            quad (3)
$
Division by $dd Z$ is understood at general points.
The identity also holds if $T$ is rescaled or $N$
is replaced by any transverse direction. Indeed
adding a multiple of $T$ to $N$ makes no change by
(2), scaling $N$ cancels, and scaling $T$ affects
both sides quadratically. In particular $u$ itself
is independent of $N$ and linear in the chosen
normalization of $T$.

#pagebreak()
= Two identities for mixed derivatives

At each label write $lambda=T(v_l)/Q(v_l)$,
$mu=N(v_l)/Q(v_l)$ and $q=(1-c)/Delta^2$.
Then
$
       c mu^2=lambda mu+lambda/Delta^2+q mu .
$
Indeed $lambda-c mu=-1/(Delta(v_l-a))$ and
$mu=1/(Delta(v_l-b))$. This is the conic relation
of #pp. Multiplying by the weights and using the
derivatives of inverse square roots gives
$
   c P_(N N)&=P_(T N)-3/2 (P_T/Delta^2+q P_N), \
   c P_(T N N)&=P_(T T N)-5/2 (P_(T T)/Delta^2+q P_(T N)).
$
In the second line first multiply the relation
by $lambda$, then take the weighted sum. In particular
$
 c P_(N N)/g=u-3q/2, quad
 c P_(T N N)/g=2u^2-5q u/2 .
$

Now differentiate $u=P_(T N)/g$ along the curve.
The terms from $dd N$ cancel, by the last observation
on page five. From $dd T$ we get
$alpha u-u (P_(N N)/g) dd Z$. Thus
$
 dd u &= u^2 dd U+alpha u+
       (P_(T N N)/g-2u P_(N N)/g) dd Z \
      &= u^2 dd U+alpha u+frac(q u,2c) dd Z .
$
For the $dd U$ term we used (3) and subtracted $u^2$
from differentiating the denominator. We also have
$
       dd c=-u dd Z+frac(c-1,Delta)(dd b-c dd a)
$
by differentiating $T(b)=c$.

#pagebreak()
= The logarithmic identity

The expressions on the last two pages give
$
   dl u &=u Delta dd a+
                  frac(q Delta,2) (dd a-frac(dd b,c)), \
   dl c &=u Delta (dd a+frac(dd b,c))+
                      q Delta (dd a-frac(dd b,c)) .
$
Here $dl f=frac(dd f,f)$ for a nonzero meromorphic
function. Subtraction yields a useful cancellation.
For any normalization of $T$ and any transverse
direction $N$, with $u=P_(T N)/P_N$ in this basis,
$
 dl (frac(u^2,T(a) T(b)))=
          u (b-a) (frac(dd a,T(a))-frac(dd b,T(b))) .         quad (4)
$
Indeed for the previous normalization the left side
is $2 dl u-dl c$, and both expressions are invariant
under changing the normalizations as on page five.

Choose a label with $Q(v_l)$ nonconstant, possible
when $k>=2$ since $Q$ varies. For $k=1$ condition (2)
already requires $T(v_1)=0$, excluded by the germ
condition. At a zero of $Q(v_l)$ on the compact
normalization there are three possibilities.

+ A second evaluation vanishes.
+ The other evaluations have finite nonzero limits.
+ A coefficient of $Q$ has a pole.

These exhaust the cases. In the last case with
$Q(v_l)$ tending to zero all the other evaluations
have poles, by the affine difference after fixing
the leading term. We first exclude the first case
by (3). The other two cases will contradict the
residues in (4).

#pagebreak()
= Two vanishing evaluations

Take $y=Q(v_l)$ and $z=Q(v_p)$ as affine coordinates
at two distinct labels where both vanish. The
coefficients of $Q$ stay bounded and every other
evaluation stays away from zero. Thus
$
                 P=d_l y^(-1/2)+d_p z^(-1/2)+f(y,z)
$
with $f$ analytic near zero and the two powers
read with the given signs. In this calculation
partial derivatives hold the displayed directions
fixed. Take $T=(1,eta)$, $N=(0,1)$ in these coordinates,
where $eta=-P_y/P_z$. We have
$
 eta= -frac(d_l,d_p) frac(z^(3/2),y^(3/2)) (1+o(1)).
$
In particular both components are nonzero at
nearby general points.

From $P_(T T)=0$, division by the singular term of
$P_(y y)$ gives
$
                1-frac(eta y,z)=o(1+abs(eta y/z)).
$
Indeed the ratio of the two pure singular terms is
$-eta y/z$ up to a relative error tending to zero.
The bounded derivative terms from $f$ contribute
$o(1+abs(eta y/z))$ since
$abs(y)^(5/2)(1+abs(eta)^2)$ is little-oh of this
quantity. This follows also by using
$abs(eta y/z)$ comparable to $abs(z/y)^(1/2)$.
Thus $eta y/z$ tends to one and the two coordinate
moduli are comparable.

It follows that
$
 u=-frac(3 eta,2z)(1+o(1)), quad
             frac(P_(T T N),P_N)=frac(15 eta^2,4z^2)(1+o(1)).
$
This contradicts (3), since $15/4!=9/2$.

#pagebreak()
= One vanishing evaluation

Now put
$
 y=Q(v_l), quad Q(v)=(v-v_l)^2+x(v-v_l)+y .
$
At a finite limit of $x$ with only $y$ vanishing,
write $P=d_l y^(-1/2)+f(x,y)$ with $f$ analytic.
Take $T=(1,eta)$ and $N=(0,1)$ in the coordinates
$x,y$, where $eta=-P_x/P_y$. Then
$
 eta=O(abs(y)^(3/2)), \
 u=-frac(3 eta,2 y)+O(abs(y)^(3/2)), quad
 P_(T T N)/P_N=frac(15 eta^2,4 y^2)+O(abs(y)^(3/2)).
$
For example the bounded transverse derivatives
of $f$ in the numerators are divided by
$P_y$ of modulus comparable to $abs(y)^(-3/2)$.
The relative error from that same denominator in
the singular terms is $O(abs(y)^(3/2))$.
Comparing with (3) gives
$
              eta=o(abs(y)^(3/2)), quad u=o(sqrt(abs(y))).
$
This is again the difference between $15/4$ and
$9/2$.

Set $A_0=a-v_l$, $B_0=b-v_l$. Then
$
  A_0 B_0=y, quad T(a)=A_0+eta, quad T(b)=B_0+eta .
$
Both $A_0,B_0$ are bounded, hence each modulus
is at least a fixed positive constant times $abs(y)$.
Thus $T(a)/A_0,T(b)/B_0$ tend to one, even if
both roots of $Q$ have the same limit.

#pagebreak()
= Residues and the point at infinity

At the finite limit on page nine,
$u^2/(T(a) T(b))$ tends to zero. Consequently the
left side of (4) has positive residue. But
$frac(dd a,T(a))$ equals $dl A_0$ times a function tending
to one, and likewise for $b$. Thus each has at
most a simple pole. Since $u (b-a)$ tends to zero,
the right side has zero residue. This is impossible.

At a pole of $x$ use the same coordinates and write
$f$ for the exterior sum. Every exterior evaluation
has modulus comparable to $abs(x)$. In particular
$
        f_x=O(abs(x)^(-3/2)), quad
        f_(x y),f_(y y)=O(abs(x)^(-5/2)).
$
It follows from $eta=-P_x/P_y$ that
$
   eta=O(abs(y/x)^(3/2)), quad
                     u=O(abs(y)^(1/2) abs(x)^(-3/2)).
$
For the second estimate use $u=(P_(x y)+eta P_(y y))/P_y$.
One of $A_0,B_0$ has modulus comparable to $abs(x)$
and the other to $abs(y/x)$. Thus again the two
ratios $T(a)/A_0,T(b)/B_0$ tend to one. Also
$u^2/(T(a) T(b))$ and $u (b-a)$ tend to zero.
The same residue contradiction applies.

This proves finiteness in Theorem 2. For the stated
bound use two affine charts on the direction line.
In each there are $k$ quadratic equations and three
equations from (2) of degrees at most $7k$ after
clearing denominators. Away from critical points
the retained solutions are isolated by the curve
argument and uniqueness of the direction, with
the germ condition open. The critical positions
alone cost at most $2^k (7k)^2$ by the two first
derivatives. Bézout gives the asserted bound.

#pagebreak()
= Return to the reflected charges

Write $K={l:D_l!=0}$ and $A_l=a_l b_l$.
Use $P_*$ for changing polynomial bounds in $n$,
allowing constants depending on $A,B,k$.
As on pages seven to nine of #pr use the three
monic coordinates $X,Y,D$ with
$
       R(v)=v^2+(1-2Y)v+D, quad
       r_T^2=R(T^2)-2 X T!=0 .
$
Here $D=X^2+Y^2+Z^2$ at physical positions.
We impose the three moments
$
             sum_T frac(q_T,r_T^3) (1,T,T^2)=0                quad (5)
$
which give the stationary equations of the Coulomb
potential $V=sum_T q_T/r_T$. The change from the
spatial field is regular at $Z!=0$, allowing two
heights per monic solution.

First take $sigma<=exp(-n^J)$ with a sufficiently
large fixed $J$ depending only on $A,B,k$.
Apply #pl, omitting $K$ in the tests, with the
extension on page twenty-eight there. The remaining
contacts $i,j$ all have $D_i=D_j=0$. Thus either
the second test there applies or one has the
matching from the very small exterior moments.

For every retained matching in that extension, each
edge $l,l'$ satisfies
$
          abs(D_l^3/A_l-D_(l')^3/A_(l'))<=exp(-n^A).
$
Here all $abs(A_l)>=1/P_*$ by the signed gaps,
strength margins and small amplitude. Choose a
threshold in $[1/4,1/2]$ separated from the moduli
of all ratios by at least $1/(20k)$, possible by
the support size. Each retained matching preserves
the set above threshold. This set is contained in
$K$ and is nonempty since $max_l abs(D_l)=1$ and
$abs(A_l)<=1$. Each matching reverses cyclic order
by page thirteen there.

#pagebreak()
= A fixed number of omissions

A permutation preserving or reversing cyclic order
is determined by the image of one label and the
choice of orientation. Thus the group generated
by the retained matchings has order at most $2k$,
by taking a label above threshold. The graph used on page
twenty-eight of #pl has components inside these
orbits. This proves (1) for the small amplitudes.

Now let $sigma>=exp(-n^J)$. We continue to omit
$K$. We may omit any further bounded number of levels
depending only on $k$. We recall the reduction of
#pp, with the omission from pages seven to ten of
#pl as in #pr. In particular the argument allowing
these omissions uses only a bound on their number,
not a separation of the pair sums in $K$. The inner
cycle is multiplied by
$
      n^M product_(l " omitted") abs(r_(a_l)^2/R_*)^4,
           quad R_*=(product_T abs(r_T)^2)^(1/n).
$
Indeed at a small distance just four moduli can be
small, with the others bounded above and below by
polynomial factors after normalization. Thus $R_*$
costs only a polynomial above the inverse polynomial
cutoffs. The fourth power at an omitted level
suppresses the cycle pole at a contact containing
that level. The fixed multiplier $n^M$ preserves
the physical lower bound.

We need to test each remaining pair of levels $i<j$
by the stationary graphs of #pp. In every such chart
we need a lower bound $exp(-P_*)$ on the supremum of
the variation of the stationary value on a disk of
fixed inverse polynomial radius. We will prove this
outside at most $B_k$ different unordered pairs.
Omitting all their endpoints therefore suffices.
We give the exact disk condition next.

#pagebreak()
= The contact graph

For the chosen $i,j$ put $a=u_i$, $b=u_j$,
$Delta=b-a$. Take every choice
$
 w^3=-A_j/A_i, quad c=w^2, quad
 Q(v)=(v-a)(v-b), quad s_l^2=Q(u_l) quad(l!=i,j).
$
In particular $abs(A_i),abs(A_j)>=1/P_*$. Write
$
         N(v)=(v-a)/Delta, quad T(v)=1+(c-1) N(v)
$
for the directions in the monic quadratic, using
$T$ again for a direction. The chart is
$
      R=Q+U T+Z_* N, quad U=t^2, quad Z_*=t^2 z, \
                         X=t^2 x, quad B_*=X^2 .
$
Thus $R(a)=t^2$, $R(b)=t^2 (c+z)$. On the exterior
the two radicals at each level have common value
$s_l$ at the center. The two radicals at $i$ are
$t$ times roots with value one and at $j$ they are
$t$ times roots with value $w$ after removing $t^2$
from the squares.

As on page nine of #pr the holomorphic function
$p=t V$ is
$
 p=x L_(0)(z)+x^3 K_(0)(x^2,z)
             +t^3 x H(U,Z_*,B_*)+sigma t F(U,Z_*,B_*).        quad (6)
$
Here the first two terms come from the internal
charges, with
$
 L_(0)(z)=2(A_i+A_(j)(c+z)^(-3/2)), quad
          L_(0)(0)=0, quad L'_0(0)=L=3A_i/c, \
          K_(0)(0,0)=5 A_i (a-b/c^2).
$
The two exterior potentials come respectively from
the odd strengths $plus.minus b_l$ and even strengths
$sigma D_l$, using $X H$ and $sigma F$.

#pagebreak()
= The finite coefficient test

Only $K$ enters $F$. In particular
$
 F_(0)(U)=F(U,0,0)=sum_(l in K)
                      frac(2 D_l,sqrt(Q(u_l)+U T(u_l)))
$
using the chosen signs. This is $P(Q+U T)$ from
page three, with inputs $v_l=u_l$, $d_l=2D_l$
indexed by $K$. We can also allow zero weights
inside $K$, always deleting them for the exact
argument and keeping at least one nonzero entry.
There is no such size restriction on the support
of the odd exterior potential $H$.

Take the small graph $p_x=p_z=0$. The Hessian
in $x,z$ at the center has off-diagonal entries
$L$ and zero diagonal, so this graph is unique and
analytic near zero. Write $f=p/(sigma t)$ on it,
analytic at zero with $f(0)=F_(0)(0)$. The lower bound
needed on an inverse polynomial disk is
$
                    sup abs(f-f(0))>=exp(-P_*).               quad (7)
$
As recalled on pages eight and nine of #pr this
gives the bound for $t^2 f'$ by the maximum principle
and integration.

Set $s=8+6k$. The following implication is exact,
with *any* analytic function $H$ of the three
indicated variables in (6). We require only the
form of (6) with the stated internal functions,
the given $F$ and $sigma!=0$. If
$
                [t^j] f=0 quad "for" 1<=j<=s,                quad (8)
$
then
$
 [U] F_0=[U^2] F_0=[U^3] F_0=0, quad
                         F_0 " is nonconstant".               quad (9)
$
Thus when (8) holds, $Q$ is one of the quadratics
of Theorem 2. We prove the implication directly
so that it also applies to the bounded auxiliary
coefficient lists used below.

#pagebreak()
= A constant line would be exceptional

For the first part of (9), use (11) of #pr, or
integrate the stationary value in the even amplitude.
In detail replace $sigma$ in (6) by $theta sigma$,
$0<=theta<=1$. At zero amplitude the small solution
has $x=0$, and differentiation of the stationary
value takes only the explicit derivative. Therefore
$
               f=integral_0^1 F(U,Z_*,B_*) dif theta
$
on the varying graphs. There $x,z=O(t^3)$ by the
stationary equations and the invertible Hessian.
There is no term of degree four in $z$, since in
$p_x$ the only term before order five besides $L z$
is a multiple of $t^3$. Thus the coefficients of
$f$ in degrees two, four and six are exactly the
first three nonconstant coefficients of $F_0$.

Suppose next $F_0$ is constant. Define
$
      G(U)=F_(Z_*)(U,0,0), quad N_(F)(U)=F_(B_*)(U,0,0).
$
We claim that $G$ has order $r<=k-1$. Use the
conic identity on page six with
$lambda_l=T(u_l)/Q(u_l)$, $mu_l=N(u_l)/Q(u_l)$
on $K$. For weights $2D_l/s_l$ all positive
moments of $lambda$ vanish since $F_0$ is constant.
If the first $k$ coefficients of $G$ were zero,
the moments of $mu lambda^p$ would vanish as well
for $0<=p<=k-1$. The conic identity reduces
$mu^h$ for $1<=h<=k$ to these terms and positive
powers of $lambda$ without increasing the degree.
But the nonzero $mu_l=1/(Delta (u_l-b))$ are
distinct. Interpolation forces every weight to
vanish, a contradiction.

#pagebreak()
= The first transverse term

For $B_*=X^2$ the binomial expansion uses
$
 frac(u_l,Q(u_l)^2)=
   a lambda_l^2+Omega lambda_l mu_l+E lambda_l+Xi mu_l , \
 Omega=b/c-c a, quad E=frac((1-c)(b-c a),c Delta^2),
                                          quad Xi=(1-c) E .
$
This is (15) of #pr. Thus (16) there with constant
$F_0$ gives the identity
$
           frac(U N_F,G)
       =2 Omega frac(U G',G)-Xi U (2 frac(U G',G)+3).        quad (10)
$
If $Omega=0$ then $Xi!=0$ since $a,b$ are distinct
and positive. The same reduction shows that
the coefficient of $U^p Z_*^q B_*^j$ in $F$
vanishes whenever
$
                       1<=p+q+2j<=r .
$
Indeed the coefficient uses moments of a polynomial
of degree at most that weight, without constant
term, and reduction uses at most $mu lambda^(r-1)$.

To estimate the possible effect of $H$, replace it
by $theta H$ in (6), keeping $sigma$ fixed. On these
graphs define
$
             x_0=-sigma t^3 G/L, quad m_0=3+2r .
$
Here and below $G$ is evaluated at $U=t^2$.
The equation $p_z=0$ gives
$
                       x=x_0+O(t^(m_0+3)).                   quad (11)
$
Indeed $F_(Z_*)=G+O(t^(2r+3))$ by the vanishing
just proved, since each additional $z$ or $x^2$
costs order at least three. The factor multiplying
$x$ in $p_z$ is $L+O(t^3)$. All orders hold uniformly
in $theta$ by the implicit function theorem on
the compact parameter interval.

#pagebreak()
= Using odd degrees

Write $H_(0)(U)=H(U,0,0)$. The equation $p_x=0$ gives
$
              z=O(t^(2m_0))+O(t^3 H_(0)(U)).
$
Indeed $L_(0)(z)$ has a simple zero, the other internal
term in $p_x$ costs order at least $2m_0$, and
$H-H_0=O(t^2 z)+O(t^4 x^2)$. Also
$F_(B_*)=O(t^(2r-2))$ by the same moment vanishing
as on page sixteen. Thus the term
$2 sigma t^5 x F_(B_*)$ costs order at least $2m_0$.
When $r=0$ the weaker estimate displayed for
$F_(B_*)$ is sufficient.

At $theta=0$ the stationary value divided by
$sigma t$ is even by the symmetry
$(t,x,z) mapsto (-t,-x,z)$. Hence the odd part of
$f$ equals the odd part of
$
                    frac(t^2,sigma) integral_0^1 x H dif theta .
$
The product in the integral is
$
 x_0 H_0 + O(t^(m_0+3) H_0)+O(t^(3m_0+2)).
$
The first term is odd and $x_0$ has order exactly
$m_0$. Therefore (8) forces
$
        H_(0)(t^2)=O(t^(2m_0+2)), quad z=O(t^(2m_0)) .
$
Indeed a lower order for $H_(0)(t^2)$ gives a
nonzero odd coefficient of degree less than
$3m_0+4<=s$, since $r<=k-1$.

This comparison imposes no lower bound on a coefficient
of $H$. It still works if the exterior odd charges
are concentrated on levels with extremely close
slopes or all vanish.

#pagebreak()
= Using even degrees

Take $theta=1$. Just as on page nineteen of #pr,
$
   f-F_0=frac(K_(0)(0,0) x_0^3,sigma t)+U^2 x_0^2 N_F
                                 +O(t^(11+6r)).
$
Here are the orders. Put $q_0=8+6r=2+2m_0+2r$.
The linear term $U z G$ in $F$ cancels $L z x_0/(sigma t)$
exactly. By the moment vanishing of page sixteen,
terms of degree at least two in $z,x^2$ in $F$
cost order at least $2+2r+4m_0$. The same gain
of $2m_0$ over $q_0$ holds for the remaining internal
terms beyond the linear and cubic terms used here.
Replacing $x$ by $x_0$ loses only terms of order
at least $q_0+3$ by (11), and $t^2 x H/sigma$ has
order at least $3m_0+4=q_0+5$.

Thus the two main terms are
$
          U x_0^2 G (5 Omega/3+U N_F/G) .
$
The factor before the parentheses has order $q_0$.
In the parentheses (10) gives constant term
$(5/3+2r) Omega$. If this is zero, the coefficient of
$U$ is $-(2r+3)Xi!=0$. Either way $f-f(0)$ has a
nonzero coefficient no later than degree
$
                         10+6r<=s .
$
This contradicts (8), proving (9).
The extra term in $Xi$ is needed even in an exact
calculation. It removes the possible cancellation
of the cubic coefficient $K_(0)(0,0)$ without a
restriction on the ratio $A_j/A_i$.

#pagebreak()
= A uniform finite-dimensional bound

Here we use that $k$ is fixed. For one common list
of $k$ levels $v_l$ and weights $D_l$ as on page
fourteen, take
$
                           B_k+1
$
charts with distinct unordered pairs $a,b$ of
additional levels. Pairs may share a level. Use
a real margin $0<epsilon<1$ and impose the following
conditions.

+ All levels lie in $[epsilon,1]$. Distinct levels
  are separated by at least $epsilon$. The internal
  levels are different from every $v_l$.
+ The real $D_l$ have $max_l abs(D_l)=1$ and the
  common $sigma$ lies in $[epsilon,1]$. In each chart
  take real $A_i,A_j$ with moduli in $[epsilon,1]$
  and all choices of the roots on page thirteen
  needed for the internal terms and for $F$.
+ In each chart take $H$ to be any complex polynomial
  of total degree at most $s+2$ with coefficient
  moduli at most $1/epsilon$.

The signs, internal strengths and polynomials may
be chosen separately in each chart. For fixed
$epsilon$ these data form a compact semialgebraic
family, allowing all finitely many equality patterns
among endpoints. Only the $k$ exterior labels and
the two internal levels per chart are needed.

On these lists take the maximum modulus of all the
coefficients in (8) over the $B_k+1$ charts. It
is strictly positive at every list, since (9)
at all the charts would contradict Theorem 2
for the common folded potential. Its different
radical signs are already allowed in that theorem.

#pagebreak()
= Quantitative separation

The maximum just defined is continuous and
semialgebraic on the lists. Indeed the Taylor
coefficients in (6) are algebraic expressions with
the specified radicals and nonvanishing divisors.
Through the required order solve for the coefficients
of the stationary graph successively by its fixed
invertible transverse Hessian. This gives the
coefficients of $f$ through order $s$, with division
by $sigma$ allowed.

Consequently for all sufficiently small $epsilon$
the maximum is at least
$
                          epsilon^L                             quad (12)
$
for an integer $L>=1$ depending only on $k$, unrelated
to the transverse derivative on page thirteen.
Indeed the minimum over a nonempty compact fiber
is positive. It is semialgebraic by real quantifier
elimination, taking it to be one for an empty fiber.
A positive semialgebraic function of one variable
has such a power lower bound near zero. For example
on a sufficiently small interval its graph satisfies
a nonzero polynomial equation. This follows by
writing the graph as a finite union of sign conditions,
since no open subset of the plane is in the graph.
Remove any factor that is a power of the dependent
variable. When the minimum is at most one the remaining
constant coefficient in that variable, a nonzero
polynomial in $epsilon$, is bounded in modulus by
a fixed multiple of the minimum. This proves (12).

All these arguments take place in a dimension fixed
by $k$. In particular the list size is fixed before
$epsilon$ is chosen. The proof does not require a
lower bound on any distance from the original data
to an exceptional algebraic set, apart from the
margins on page nineteen.

#pagebreak()
= Selecting the exceptional pairs

Use
$
                   epsilon=n^(-C_1) sigma
$
for the larger amplitudes, taking $C_1$ sufficiently
large for the margins on page nineteen and the
coefficient bounds below. In particular the gaps of squared positive
parameters have inverse polynomial lower bounds.

At the actual arrays the Taylor coefficients of $H$
through order $s+2$ are bounded by $P_*$ by binomial
expansion and the exterior gaps. There are at most
$n$ summands. Truncating there makes no change in
(8), since each of the three arguments vanishes to
order at least two in $t$ after substitution in (6).
More explicitly the omitted terms after substitution
are divisible by $t^(2s+6)$ already before evaluating
$x,z$, as are their derivatives in $x,z$. Thus the
implicit recursion and the division by $t$ can use
the truncated polynomial.

Call an unordered pair $i,j$ outside $K$ exceptional
if in *some* chart all the coefficients in (8) have
modulus less than $epsilon^L$. There are at most
$B_k$ exceptional pairs. Otherwise choose $B_k+1$
of them with their witnessing charts. The three
data conditions on page nineteen hold, contradicting
(12).

Omit all the endpoints of these pairs along with
$K$. This omits at most $k+2 B_k$ levels. Every
remaining chart has a coefficient of modulus at
least $epsilon^L$. By Cauchy's estimate on the
fixed inverse polynomial disk required for (7),
this gives
$
             sup abs(f-f(0))>=epsilon^L/P_*>=exp(-P_*)
$
with the convention of page eleven. This proves the
required lower bound, uniformly in the number and
choice of the other exterior radical signs.

#pagebreak()
= Completing the count

For clarity we summarize the last transfer to the
given strengths. Use the parameter disks of page four
of #pp. Each level has its own common multiplier in
an inverse polynomial disk about one. The individual
additive changes are scaled by $sigma$. On retained
contacts both initial even strengths vanish, so the
uniform upper bound for $(t p'_* -p_*)/sigma$ on these
disks follows by integration in the even amplitude
on page eight there. Here $p_*$ is the stationary
value of $p$. The central lower bound is (7).

Apply pages eighteen to twenty-five there with the
omissions as on page twelve here. In particular
the cutoff near each retained contact has a Jensen
error polynomially bounded by the two disk estimates.
The fixed number of omissions changes the threshold
for counting its exterior signs only by a polynomial
factor, as on page ten of #pl. The remaining average
is the largest minor estimate with the same rank and
bounded radical count per column as in #pp. Isolation
and conservation of number there apply with (7).
Thus (1) follows, allowing both heights at the
return from (5).

Choose $J$ first for the small amplitude argument of
pages eleven and twelve. In the larger amplitude
argument choose the geometric and disk exponents
allowing $k+2 B_k$ omissions and take $C$ large
enough for the angular estimates in both arguments.
The exponent in the central lower bound may depend
on these fixed choices and $J$. It is used only to
bound a logarithmic mean. There is no dependence of
the parameter disk radii on the reciprocal of this
lower bound. This completes the proof of Theorem 1.

The exceptional pairs need no resonance test in
this theorem. The loss through $B_k$ and the
semialgebraic power is the reason the result here
assumes a bounded number of nonzero sums.

#pagebreak()
= Many additional small pair sums

Here is a version allowing all the sums to be
nonzero. Keep the representation and geometric
conditions on pages one and two, including
$max_l abs(D_l)=1$ and the bounds on the two
strengths at every level. Instead of requiring
exactly $k$ nonzero entries, choose a set $K$ of at
most $k$ levels containing a maximizer of $abs(D_l)$.
Use the integer $L>=1$ on page twenty and choose
a sufficiently large fixed $J_*$ after the constants
in Theorem 1. For $l$ outside $K$ require
$
         abs(D_l)<=max(n^(-J_*) sigma^L,exp(-n^(J_*))).        quad (13)
$
Then (1) holds with the same isolation statement.
We can enlarge $K$ to size $k$.

For $sigma<=exp(-n^J)$ every $D_l$ outside $K$
has modulus at most $exp(-n^J)$. We chose $J$
large enough for the theorem of #pl. Thus after
omission the remaining levels satisfy the smallness
part of the second test there. Either the exterior
moment margin holds or we use the matching as
before. Every ratio $D_l^3/A_l$ outside $K$ has
modulus less than $1/4$, and in fact tends uniformly
to zero. The threshold argument on pages eleven
and twelve still applies. The orbits have size at
most $2k$, giving (1).

For larger amplitudes, temporarily set the entries
outside $K$ to zero, keeping all odd strengths
unchanged. At such levels the odd strengths still
have modulus at least $n^(-A)/2$ by (13) and the
original margins. Use slack in the fixed strength
exponents for this modification. The analysis of
pages thirteen to twenty-one applies with the same
finite coefficient test and the same maximum number
of exceptional pairs.

#pagebreak()
= Restoring the omitted strengths

Fix all the omissions obtained from the modified
problem. We take the parameter disks about the
original strengths, as on page twenty-two. The
quartets that have not been omitted have two small
even entries. We use the same stationary charts
as for the modified array.

Indeed the implicit estimates are uniform on the
input disks by pages six to eight and twenty-nine
of #pp. The internal even terms have the same small
upper bounds as in the disk argument there if $J_*$
is sufficiently large after the disk exponents.
In particular the uniform upper bound applies to
$
                  cal(R)=(t p'_* -p_*)/sigma .
$
At the center the change in $p$ caused by restoring
all the terms is bounded by $P_* sigma n^(-J_*)sigma^L$
on the disks. This uses
$sigma>=exp(-n^J)$ and $J_*$ sufficiently large after
$J,L$ so the exponential term in (13) is smaller.
The fixed number of internal terms and at most $n$
exterior terms have only polynomial costs there.

By contraction the same estimate with a changed
$P_*$ holds for the stationary value. Cauchy's
estimate on a smaller disk therefore bounds the
change in $cal(R)$ by $P_* n^(-J_*) sigma^L$.
Before restoration, on every retained chart
$
                    sup abs(cal(R)) >= sigma^L/P_* .
$
Indeed use page twenty-one with
$epsilon=n^(-C_1) sigma$, taking the fixed disk
for the coefficient estimate inside the desired
one and using $cal(R)=t^2 f'$. All exponents in
$P_*$ were fixed before $J_*$. Thus the change
is absorbed, and the remaining bound is at least
$exp(-P_*)$ for the larger amplitudes. Page
twenty-two now applies to the original data.
