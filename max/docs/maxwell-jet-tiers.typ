#set document(title: "A Coulomb count with arbitrary strengths at a low jet threshold")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let tr = link("maxwell-tiers.typ")[tier argument]
#let inv = link("maxwell-jet-invariant.typ")[harmonic jet test]
#let jc = link("maxwell-jet-clearance.typ")[small charge estimate]
#let deep = link("maxwell-deep-rank.typ")[derivative estimate across a gap]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let reg = link("../proofs/Max/Hypotheses/PolyMax/Splitting/Strength.lean")[strength regularization]
#let pol = math.op("poly")
#let trace = math.op("Tr")

= Counting at a low jet threshold

Take $n>=4$ sites $p_i$ in the real unit ball in
dimension three. Suppose all choices of four distinct
columns among
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1)
$
give a matrix of least singular value at least
$e^(-L)$, $L>=log(n+2)$. Use arbitrary signed real
strengths, normalized by $max_i abs(q_i)=1$.
Let
$
 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3), \
     d(x)=min(1,min_i norm(x-p_i)).
$

*Theorem.* For $J>=L$ the number of isolated
off-site zeros satisfying
$
                         norm(D F(x))>=e^(-J)                 quad (1)
$
is at most
$
       exp(C (B+sqrt(n L B))), quad B=n^(2/3)L+J              quad (2)
$
for an absolute constant $C$. The derivative in (1)
uses operator norm. The zeros can be singular.

There is no restriction on ratios of nonzero strengths,
their distribution by size or how many can be very
small. With $L=O(log n)$ we obtain a subexponential
estimate for $J=o(n/(log n))$, in particular
$exp(O(n^(5/6) log n))$ for $J<=n^(2/3) log n$.

The same type of count holds when a higher derivative
replaces the first, with a weight near the charges.
We give a quantitative version next. All these
results are paper proofs.

#pagebreak()
= A more general test

Take $J>=L$ and an integer $k>=1$. Use ordinary Taylor
coefficients and define
$
  cal(J)_k (x)=
     max_(1<=abs(alpha)<=k)
       d(x)^(abs(alpha)-1) norm([w^alpha] F(x+w)).
$
There exist $C_(0)(k),C_(1)(k)<=exp((k+2)^C)$, both
at least one, with the following property. Put
$
  m=sharp {i:abs(q_i)>=e^(-C_(0)(k) J)}, quad
                       B=m^(2/3)L+J .
$
The number of isolated off-site zeros satisfying
$
                        cal(J)_k (x)>=e^(-J)                 quad (3)
$
is at most
$
                    exp(C_(1)(k) (B+sqrt(n L B))) .            quad (4)
$
Taking $k=1$ and increasing $J$ by a constant gives
(2), since some column of $D F$ has norm at least
$norm(D F)/sqrt(3)$.

With $L=O(log n)$ and $J<=n^(2/3) log n$ we can
even take $k<=(log n)^c$ for some sufficiently small
absolute $c>0$. Then (4) is at worst
$exp(n^(5/6+o(1)))$. On sets with $d(x)>=n^(-A)$
the weighting costs at most $A k log n$ in $J$.

The #deep allows a much larger $J$ when the gap
is sufficiently large. Here the new issue is to
handle all the intermediate strengths. We will use
the #tr, replacing its hypothesis on the first few
strengths by (3) at the *real* starts only.

#pagebreak()
= From the real test to complex points

One difficulty with using (3) in a count by complex
continuation is that even a fixed partial sum of the
field can have exceptional complex zeros. A second
difficulty is that a charge of tiny strength may
still be close enough to change every derivative.

We keep the following data throughout the continuation.

+ Choose a sequence of nested initial segments in
  decreasing order of strength magnitude, called
  cores. For each use one component of the #inv.
  At the real starts we can make them all sufficiently
  large in a weighted geometric mean. An exception
  near a pole costs at most one root per site.
+ Protect the logarithm of that mean, together with
  a term controlling spatial infinity. At every
  restart this gives a core with a large transverse
  test at a precision *better* than the logarithmic
  size of its omitted terms. Only three deep distance
  denominators have to be allowed for at a time.
+ Use the #jc to add all the remaining active charges,
  however small their denominators. This can make
  the minor smaller. The new loss is paid at the
  precision of the active set, which includes every
  core. We need the preceding better precision only
  for the comparison before clearing the radicals.

The choice of active set and the choice of core at
one point are separate. We include the protected
quantity in the holomorphic cutoff for the active
set, so the same quantity is available after changing
that set. The proof below gives the choices and
checks the resulting changes to the #tr.

Write $pol(k)$ for varying upper bounds by absolute
polynomials with positive coefficients, and $E(k)$
for varying bounds $exp(pol(k))$.

#pagebreak()
= Ordinary jets on the inverted graph

Initially take generic nonzero strengths, affinely
spanning sites and $abs(q_1)=1$. Write
$D_i=-log abs(q_i)$. Use the notation on page three
of the #tr. Thus on actual complex lifts we have
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
 sum_i a_i (x-p_i)/r_i^3=0, quad
                   frac(1,2n)<abs(a_i/q_i)<2n, \
 z=(x-p_1)/r_1^2, quad u=z dot z, quad
           b_i=p_i-p_1, quad v_i=r_i/r_1, \
 G_i=v_i^2=1-2b_i dot z+norm(b_i)^2 u, quad
           d_i=z-u b_i, quad s_i=-log abs(G_i).
$
Dot products are bilinear, norms Hermitian. Use
$R=exp(C L)$ and fixed integers $C_2,g$ large
enough that
$
  norm(z)<=R/10^6, quad s_i<=C_2 (L+D_i)                     quad (5)
$
on actual lifts. On $norm(z)<=3R$ at most three
$s_i$ exceed $(g-1)L$ by the four-column margin,
also allowing zeros of $G_i$. We use these estimates
from that same page.

For a core $T$ with its strengths frozen to $q_i$
form the jet in $w$ at zero of
$
  f_T (w)=sum_(i in T) q_i
  frac(d_i+u w,(G_i+2 d_i dot w+u w dot w)^(3/2)).
$
Use the branches from $v_i$. The coefficients are
holomorphic on the graph $v_i^2=G_i!=0$, $v_1=1$,
even at $u=0$. At an actual lift $u=1/r_1^2$,
this is $r_1 F_T (x+w)$ where the multiplier
$r_1$ is constant in $w$ and $F_T$ uses the actual
radical choices and the frozen strengths.

#pagebreak()
= A score for the cores

Choose integers $a>=2$, $N>=1$, both $pol(k)$,
as specified below. Take
$
     R_j=a^j J, quad T_j={i:D_i<=R_j} quad(1<=j<=N),
              quad H_*=R_N .
$
All cores will be frozen. Let $Q$ be the final
jet order in the #jc for $k$. For each $j$ take
one scalar component $sigma_j$ of $I(f_(T_j))$ in
the #inv. These are functions of the center on
the inverted graph. Use
$
      S=frac(log abs(u),J)+sum_(j=1)^N frac(log abs(sigma_j),R_j),
                                                                  quad (6)
$
with value $-infinity$ allowed. We can try all
component choices, numbering at most $E(k)$,
by the sizes on pages ten to thirteen there.

Set $s(T)=max_(i in T) (s_i)_+$, with positive part
denoted by a subscript $+$. Whenever $norm(z)<=3R$,
the coefficients through order $Q$ in a core jet
and the norm of its vector have upper bound
$
                         exp(pol(k)(L+s(T))) .               quad (7)
$
This follows by binomial expansion on page four
and the #inv. The *sum of positive parts* of all
the terms of (6) is therefore at most $P_(1)(k)$
on (5), independently of $N,a$. Indeed
$
 sum_j frac(L+s(T_j),R_j)
  <= (g+1) sum_j frac(L,R_j)
       +sum_(i:s_i>g L) s_i sum_(j:R_j>=D_i) 1/R_j .
$
There are at most three indices in the last sum.
Each contribution is bounded by (5) and geometric
summation. Also $abs(u)<=exp(C L)$.

#pagebreak()
= A possible exception at one pole

We claim that at every real positive lift satisfying
(3), with at most $n$ exceptions, some component
choices give
$
                              S>=-P_(2)(k) .                   quad (8)
$
Here $P_2$ is independent of $N,a$, provided $a$
is sufficiently large as a polynomial in $k$.

First, at distance $r$ from one site the coefficients
of order $l<=k$ of its field have norm at most
$C^(k+1) abs(q_i)/r^(l+2)$, by binomial expansion
or Cauchy on a ball of radius $c r$. Hence (3)
gives $norm(x)<=exp(pol(k) J)$ by decay. This
bounds the first term of (6) from below. Also
$r_1>=exp(-C L)$ by (5) since $norm(z)=1/r_1$.

Use two large polynomials $P_3,P_4$ in that order.
Consider the real ball of radius $exp(-P_(4)(k) J)$
about $p_i$. The other sites stay at distance
at least $exp(-C L)$ by separation. Write $F^i$
for the field omitting $i$. If
$
                norm(D F^i (p_i)) < exp(-P_(3)(k) J),
$
the Lipschitz constant of $F^i$ throughout the ball
is at most $2 exp(-P_(3)(k) J)$ by the second derivative
bound $exp(C L)$. Its coefficients of orders
$2,...,k$ after weighting as in (3) have size
at most $exp(-P_(3)(k) J)$ as well, by taking $P_4$
large enough.

Consequently at a point of (3) in this ball,
$r=norm(x-p_i)$ satisfies
$
                 abs(q_i)/r^3>=e^(-J)/(2 C^(k+1)).
$

#pagebreak()
= A test at every other real start

The field of $i$ expands the distance between any
two such points by at least the last lower bound.
In polar coordinates the squared distance is
$(r-s)^2+r s norm(v-w)^2$ for unit directions
$v,w$. Substitute $r^(-2),s^(-2)$ and compare each
term using the larger original radius. Thus there
is at most one zero satisfying (3) in this ball for large
$P_3$, by the Lipschitz estimate for $F^i$.

If the derivative at $p_i$ is at least the threshold,
its norm remains at least $exp(-P_(3)(k) J)/2$ in the
ball by the same estimates. For every core omitting
$i$ this still gives a first coefficient of norm
at least $exp(-pol(k) J)$ for the core. Indeed all
other omitted terms have strength at most $e^(-a J)$
and are evaluated away from their sites.

For cores containing $i$, and for all cores outside
the small balls, the entire omitted jet through
order $k$ has norm at most $e^(-J)/2$. Here take
$a$ sufficiently large after $P_4$ and use the
coefficient bounds on page six. Thus (3) supplies
an unweighted coefficient at least $e^(-J)/2$.
In each case the factor $r_1$ preserves the lower
bound $exp(-pol(k) J)$.

The core fields at the real starts are gradients
of real harmonic potentials in $w$. Apply (4) of
the #inv using (7) for the upper bounds. In each
vector a component then has modulus at least
$
                    exp(-pol(k)(J+s(T_j))).
$
Sum after division by $R_j$ as on page five,
now using $sum_j J/R_j<=1$. This proves (8).

#pagebreak()
= Finding a core at a complex start

At an actual solution with the cores frozen suppose
$
                          S>=-P_(2)(k)-2 .                     quad (9)
$
Then $abs(u)>=exp(-pol(k) J)$ by page five. In
particular $norm(x)+abs(r_1)+abs(1/r_1)<=exp(P_(5)(k) J)$
with $P_5$ independent of $a,N$.

For an arbitrarily large prescribed polynomial
$P_6$ there is a $j$ with
$
        abs(sigma_j)>=exp(-R_j/P_(6)(k)), quad
                  s(T_j)<=R_j/P_(6)(k).                       quad (10)
$
Indeed choose $a$ sufficiently large after $P_6$,
in particular $a>10(C_2+g+1)P_(6)(k)$. Failure of
the second condition requires a label with $s_i>g L$.
A witness for one $j$ cannot witness any later failure
by (5). There are at most three failures. For the
first condition the sum of negative parts in (6)
is at most $P_(1)(k)+P_(2)(k)+2$ by (9). Choose
$
        N>3+P_(6)(k)(P_(1)(k)+P_(2)(k)+2).
$
All choices are polynomial. In particular
$H_*<=E(k) J$.

We show that one such core suffices for *every*
active set $I$ containing $T_N$ on which
$
             a_i=q_i, quad s_i<=2H+2 quad (i in I),
                          quad H>=H_* .                      quad (11)
$
This does not require a single core to work over
the whole complex family. The components used in
the score stay fixed even when the good index $j$
changes.

#pagebreak()
= Restoring the active charges

Use the #jc with old field $f_(T_j)$ in ordinary
displacements $w$. Add the terms from $I without T_j$,
each with strength $r_1 q_i$. Keep as individual
poles precisely those with $s_i>g L$, at most three.
The ordinary squared distances are $G_i/u$. The
remaining terms together have ordinary jet through
order $Q$ at most
$
                         exp(-R_j+pol(k) J) .                quad (12)
$
Indeed $abs(G_i/u)>=exp(-C L)$ for these terms.
Use the bound on $x,r_1$ on page eight, binomial
expansion and $n<=exp(L)$. The same upper bound
holds for the individual added strengths.

For (1) and (2) of that estimate we may take
$
       h= P_(7)(k) (J+R_j/P_(6)(k)), quad H'=pol(k) H
$
as the two log bounds. Here $P_7$ covers (7),
(10), geometry and the bounds from (9), independently
of $P_6,a,N$. Choose $P_6$ sufficiently large after
$P_7$ and the polynomial $P$ of the #jc, then
$a$ sufficiently large. Thus (12) is at most
$exp(-P(k) h)$ since $J<=R_j/a$. For the second log
bound use (11) and $abs(u)<=exp(C L)$.

At this center we obtain the transverse minors in
inverted coordinates $z$ with log cost $pol(k) H$.
In applying page nine of the #jc the ordinary
input field is already multiplied by the constant
$r_1$ at the center. The conversion to the inverted
field at a moving point thus uses the ratio of
the moving anchor radical to this constant. The
unit and its inverse have the same bounds there.

#pagebreak()
= The three lists at a restart

In detail, following pages nine and ten of the
#tr, write
$
    C_i=(d_i,z times b_i), quad
  cal(F)=sum_(i in I) q_i C_i/v_i^3, quad
     f=sum_(i in I) q_i d_i/v_i^3 .
$
For each list
$
  cal(F), quad (G_o,d_o times f), quad (G_o,G_s)               quad (13)
$
with the extra sites distinct and outside $I$,
some real orthonormal two-frame gives a minor
of size $binom(Q+2,2)-K$ at order $Q=10^(6)(K+2)^2$,
$K=pol(k)$, with modulus at least
$
                          exp(-pol(k) H).
$
Here the columns are the plane jets of the list
entries multiplied by every monomial through
order $Q$. This is exactly the estimate from page
nine above, appending the three entries in the
first list. It applies even if none of the actual
equations or their derivatives at a complex point
satisfies the real test. A grid of $pol(k)$ frames
suffices by Fourier inversion as on page six of
the #link("maxwell-jet-product.typ")[product estimate].
All minor choices cost $exp(pol(k))$ per list.

It remains to preserve (9) at the places where
we need (13). We give the details because an
independent continuation argument for each $sigma_j$
could spend the required precision before reaching
the next active set. In what follows the letter $S$
always means (6). We use $I_*$ for the frozen set
called $S$ in the #tr.

#pagebreak()
= Four active sets

Use the definitions on pages four and five of the
#tr at scale $H_*$ instead of $L$. Thus with a
sufficiently large polynomial integer $A$ take
$
 H_0>=10^(30)(g+C_2+1), quad
 H_(l+1)=ceil(100(C_2+1) A H_l) quad (l<3), \
 I_l={i:D_i<=A H_l H_*}, quad
      I_*=I_3, quad m_*=abs(I_*), quad t_i=s_i/H_* .
$
The first integer is fixed and absolute. Freeze
$a_i=q_i$ on $I_*$ in constructing the test. Each
$I_l$ contains every core. By (5), at every actual
point some $l$ satisfies
$
                      t_i<=H_l quad(i in I_l).               quad (14)
$
A witness for failure has $s_i>g L$ and cannot
witness a later failure. Fix such an $l$ for the
start. On this tier take
$
        I=I_l, quad H=H_l H_*, quad
                 abs(a_i)<=2n exp(-A H) quad(i in {1,...,n} without I).
$
The last bound applies to every inactive label.

Use the following costs,
$
       B_*=m_*^(2/3)L+H_*, quad
                         E_*=B_*+sqrt(n L B_*) .
$
We allow $exp(pol(k) E_*)$ in the construction.
The factor $H_*$ appears additively in $B_*$. In
the sign estimate the truncated depths still
use the original scale $L$. The energy estimates
on the auxiliary curve will also use that scale
for inactive denominators at the launch.

#pagebreak()
= Combining the two quantities

Let $j(i)$ be the first tier containing $i in I_*$.
Choose an integer $M_0=O((A+1) H_3)$ at least
$10 H_3$ and bounding $t_i$ on $I_*$ at actual
solutions by (5). Put
$
 c_l=(10^4 M_0^2)^(3-l), quad
       Psi=sum_(i in I_*) c_(j(i))(t_i-g)_+^2 , \
         X=10^30 c_0 M_0^2, quad
                          cal(P)=Psi+X S .
$
In particular $0<=Psi<=3 c_0 M_0^2$ on actual
lifts. We need only starts with
$
                         cal(P)>=-X P_(2)(k) .                 quad (15)
$
Take an integer $M>=10^6 c_0 M_0$ of this order.
For $i in I$ round $(t_i-g)_+$ down to $b'_i$ in
multiples of $1/M$ as on page five of the #tr.
Round $S$ down to $S_0$ in multiples of $1/(1000X)$.
Write
$
 J_0=sum_(i in I)c_(j(i))(b'_i)^2+X S_0 , \
 Theta=sum_(i in I) 2 c_(j(i)) b'_i (t_i-g-b'_i), \
                         Z=Theta+X(S-S_0).
$
There are at most $exp(pol(k)L)$ choices under
(14), (15), by the three possible positive entries
and page five above. For every point,
$
 cal(P)>=J_0+Z+sum_(i in I)c_(j(i))((t_i-g)_+-b'_i)^2 .       quad (16)
$
This is the square identity with the tangent below
the positive part when $t_i<g$. At assigned starts
$0<=Z<=1/100$, $cal(P)<=J_0+c_l/50$, by rounding
and the bound $3c_l M_0^2/(10^4 M_0^2)$ on the
inactive contribution.

#pagebreak()
= One holomorphic cutoff

On the active graph set
$
 Y=C_0 product_(i in I) G_i^(-2 M^2 c_(j(i)) b'_i)
            u^(M^2 X H_* /J)
                  product_(j=1)^N sigma_j^(M^2 X H_* /R_j) ,
$
where the positive constant $C_0$ is chosen so
$
                    log abs(Y)=M^2 H_* (Z-c_l) .            quad (17)
$
The exponents are integers. The functions in (6)
are all defined on this graph. Use as $A_0$ the
tuple
$
 (z/R, (e^(-2H)/G_i)_(i in I),
       (e^(-C_(3)(L+D_i))/G_i)_(i in T_N),Y) .
$
Take $C_3$ sufficiently large and absolute. The
third block has norm below $10^(-6)$ throughout
the actual family by (5). Assigned starts have
$norm(A_0)<1/1000$. We work on $norm(A_0)<1/100$.

Suppose an actual point satisfies
$
                  Z>=-10^24 c_l .                           quad (18)
$
Then (16) gives $cal(P)>=-X(P_(2)(k)+1/2)$ and
therefore (9), by the bound on $Psi$. Moreover,
if $1/200<=norm(A_0)<=1/100$, then $cal(P)$
has increased by at least $1/3$ over *every*
assigned start. Indeed either $abs(Y)>=1/1000$,
giving $Z>=c_l/2$, or some $t_i>=2H_l-20$
on $I$. In the latter case one remainder in
(16) is at least $c_l (H_l-g-20)^2$ by (14).
This proves the exit estimate in both cases.

At a zero of $Y$ condition (18) fails. The local
tests will vanish near such points.

#pagebreak()
= Derivative estimates for the cutoff

On $norm(A_0)<=3$ we have (11) for the active
denominators. They admit branch charts of radius
$exp(-C H)$ with Taylor coefficients of degree
$r$ for $cal(F)$ bounded by $exp(C(r+1)H)$.
On the cores we have $s_i<=C_(3)(L+D_i)+2$ there.
Thus (7) and the positive-part bound on page five
hold with enlarged constants. We also have
$
                 abs(Theta)<=C X .
$
Indeed there are at most three nonzero slopes,
$0<=b'_i<=H_l$, $-C<=t_i<=2H_l+2$. All these
estimates persist with slack on branch charts
of the same order, whether or not $Y$ stays small.
In particular $u,sigma_j$ and their first two derivatives
there are bounded by $exp(pol(k) H)$ by Cauchy.

For fixed data put $b=M^2 X$, and write $Y=Y_0^b$
in modulus, meaning
$
      Y_0=exp(H_* ((Theta-c_l)/X + S-S_0)).
$
This is just a nonnegative real function.
At points of $norm(A_0)<=3$ it obeys
$
  Y_0<=3^(1/b), quad
  Y_0<=exp(pol(k) H_*) min(1,abs(u),min_j abs(sigma_j)).
$
For the second bound use the separate upper bounds
for the positive parts of (6), and $H_* /R_j>=1$.
Also $abs(S_0)<=pol(k)$ independently of $A$
by (15) and page five.

Consequently the first two derivatives of $Y$ on
$norm(A_0)<=3$ are bounded by
$exp(pol(k) H+C log(A+1))$. Indeed $b>=2$, so
two factors of $Y_0$ absorb up to two reciprocal
factors at zeros. We detail this point next.

#pagebreak()
= Uniformity in the choice of tier

Differentiate the product in (17) where its factors
are nonzero. Use the product itself times logarithmic
derivatives. A derivative of order at most two costs
at most two reciprocal factors of $u,sigma_j$ in total,
with $G_i^(-1)$ bounded by $3e^(2H)$ already.
Use the two bounds on $Y_0$ and
$Y_0^(b-2)<=3$. At zeros the bounds persist by
continuity, or use the zero function on a branch
if a factor vanishes identically. The logarithms of
the integer exponents are at most
$pol(k)+C log(A+1)$ since $H_* /J=a^N$ and
$M,X$ are bounded by fixed powers of $A+1$ times
absolute constants.

Where $Z>=-10^24 c_l$ on $norm(A_0)<=3$ we have
$
   S>=-pol(k), quad abs(u)>=exp(-pol(k) J), quad
                   abs(sigma_j)>=exp(-pol(k) R_j).             quad (19)
$
Use $abs(Theta)<=C X$ and the upper bounds for
the positive parts. Hence the *logarithmic*
derivatives of $Y$ through order two obey the same
upper bounds as its ordinary derivatives on this
part. The same is true with fixed larger numerical
constants in (18). The bounds persist on sufficiently
small charts of radius
$exp(-pol(k) H-C log(A+1))$ about such points, by
the individual lower bounds and the formulas.
When only $abs(Y)<=2$ is known, the ordinary
bounds persist up to $abs(Y)=3$, giving the same
chart allowance by integration.

In particular the large power in (17) will not force
an increase in the required strength loss proportional
to that power. Only $log(A+1)$ enters the extra costs
of the logarithmic derivative estimates.

#pagebreak()
= Active signs and packets

We now check the local construction and the count
of the #tr with these choices. For $I_l$ on
$norm(A_0)<=3$ and $I_*$ at actual solutions use
the rotated cyclic products $W$ there. Explicitly
with cyclic successor $i'$ and phases $abs(alpha_i)=1$,
$
 W=product_i (abs((1+frac(alpha_i v_i,alpha_(i') v_(i')))/2)^2
                           +n^(-4))^(1/2).
$
Take the low-crossing order for each set. On its
indicated domain at fixed $z$ we have
$
             log W<=B_0, quad
               sum_("signs") W^2<=exp(B_0),                 quad (20)
$
where $B_0=pol(k) B_*$ once $A$ is fixed. In
fact truncate $s_i$ at $g L$. The variation of
$log abs(v_i)$ after truncation is $O(m_*^(2/3)L)$
by the threshold estimate of the #ann. Each of
at most three extra depths costs $O((A+1)H_3 H_*)$
by (5) or the active cutoff. The two edge signs
give sum of squares $(1+abs(v_i/v_(i'))^2)/2+2n^(-4)$.
Cut one edge, as on page seven of the #tr. The
bound includes both anchor signs. Logarithmic
derivatives of $W$ through order two on the active
charts cost $exp(C H)$ by the positive floor.

Use the packets of page eight there. Initially
require positive ratios. Subsequently require
relative disks of radius $1/8$ about specified
nonzero values with at most
$
                      D_0=ceil(pol(k) E_*)
$
free labels. The multiplier here is taken large
after the trajectory estimate below.

#pagebreak()
= Tests within one tier

For each packet the phase list of page eight of
the #tr works with size $exp(pol(k)E_*)$. Use mesh
$exp(-pol(k) H_*)$ in $z$ and (5) on $I_*$, then
split on at most $D_0$ free signs. In an occupied
group rotate the values at a representative to the
positive axis. Edge errors of size $O(n^(-3))$
give $W>=1/2$ for that group, by the geometric
mean estimate around the cycle. This works also
on the whole frozen set. Use one choice at a time
on the active set.

The local conclusion we need on $norm(A_0)<1/100$
is a continuous nonnegative test, subharmonic on
holomorphic solution branches with the frozen
strengths fixed, with these properties.

+ The test is at least one on assigned starts in
  the input packet satisfying (14), (15) with the
  chosen rounding.
+ Its supremum is at most $exp(pol(k) E_*)$. Its
  positive set satisfies (18) and is covered by
  that many packets, with the same $D_0$.

Use pages twelve to twenty-five of the #tr. Below
we verify the hypotheses for each part. There
are three stages indexed by $r=0,1,2$ before the
terminal balls. We denote their scales by
$
               T=Z_r' H, quad U_r=10^(6(r+1)) ,
$
where the $Z_r'$ are successively large polynomials.
Take $Z_0'$ large for (13), the chart bounds, and
the translation estimates of that argument. Take
$Z_(r+1)'$ large compared with $Q Z_r'$, then
$A$ large compared with $Q Z_2'$.

#pagebreak()
= The profile at one stage

Use the minor $chi$ of page ten and up to two
extra exterior product coordinates $F_a$ from
the contact construction below. Use $W$ from
the chosen active phase list. The new profile factor
in place of (11) of the #tr is
$
  gamma=abs(c chi product_a F_a)
        (W e^(-B_0))^(T/(U_r B_0))
        (abs(Y)/3)^(T/(U_r M^2 c_l H_*)) .                  quad (21)
$
As there normalize the first factor to be at most
one and at most the modulus of each scalar factor,
with Lipschitz constant at most one, on the branch
charts with $norm(A_0)<=3$. This costs $pol(k)H$
in $abs(log c)$ by page fourteen and the sizes
of the determinants. The other factors are at
most one, and $log gamma$ is plurisubharmonic
by holomorphy and the sum of squares construction
of $W$. By (17),
$
 gamma>=e^(-T) quad ==> quad
   W>=exp(-U_r B_0), quad Z>=-(U_r+1)c_l .                  quad (22)
$
This implies (18). At assigned starts with
$W>=1/2$ the last two powers in (21) together cost
at most $4T/U_r$ in negative logarithm. At later
starts reached under (22) from any preceding
stage they cost at most $5(U_(r-1)+1) T/U_r$.
Each bound is below $T/10^4$.

These statements also explain why $Z$ rather than
only $Theta$ must occur in the local test. At every
actual start for the next stage, (9) holds by
(18), so (13) is available even after the change
of equations.

#pagebreak()
= Translation to a curve

Use the restricted stage for a list $cal(L)$ with
$
        norm(cal(L))<=e^(-Q T) quad "when" gamma>=e^(-T)
$
as on page thirteen of the #tr. The restrictions
and this bound are verified on page twenty-two
below. For each input packet include every start
there with $gamma>=exp(-T/1000)$. Take exactly
the certificate rows, weighted maxima, bands
and candidate curves on pages thirteen and
fourteen there, with our orders $Q,K$.

The needed chart bounds are those on pages fourteen
to sixteen above. In particular at a band point or
candidate with $gamma>=exp(-T/10)$ the logarithmic
derivative bound for $Y$ applies on the required
double polydisks by (19), (22). All scalar factors
of the first block have modulus at least $exp(-T/10)$.
The logarithmic derivatives of the last two powers
through order two cost at most
$
               exp(pol(k) H+C log(A+1)+C log T).
$
Thus relative variation of $gamma$ on displacements
of size at most $2e^(-1000 T)$ is below $e^(-500 T)$
as required. No regularity of a small fractional
power at zero is used. In particular, at a candidate
the bound for the product of the two weighted maxima
gives $gamma>=exp(-T/10)$ just as on those pages.
Outside the supported bands the test vanishes
near zeros of $gamma$.

The scale choices work simultaneously. Take
successively large fixed powers of $C(k+2)$ for
$Z_0',Z_1',Z_2'$ and $A$ as on page eleven of the
#tr. The exponents can be taken in a fixed
progression, with the first large enough for all
the polynomial bounds independent of $A$. The
extra $log(A+1)$ and $log T$ costs above fit in
$T$ with arbitrary fixed slack.

#pagebreak()
= Cost on the auxiliary curve

We record the scales in the estimates on pages
fifteen to nineteen of the #tr. The auxiliary
surface, boundary tilt and harmonic measure
argument there use a chart radius $exp(-pol(k) H_*)$
and derivative costs $exp(pol(k) H_*)$ here.
Indeed $H<=H_3 H_*$, (22) holds in the supported
candidate region, and the two powers have the
logarithmic derivatives already checked. Proper
closure uses the inverse active squares in $A_0$.
The other two terms of the auxiliary sublevel
function keep the candidate weight and projection
derivative away from zero. The entries of $A_0$
are holomorphic, so the same boundary event has
probability at least $1/pol(k)$.

In a mesh of the chart size, (20), (22) allow
$exp(pol(k) B_*)$ used active branches per box,
using the derivative estimate for $log W$.
The number of boxes is $exp(pol(k) H_*)$. Thus the
energy bound for $A_0$, the boundary gradient
allowance and the Green critical point estimate
(15), (16) there use $B_*$ in place of the earlier
$B$. In particular the Green-weighted critical
multiplicity above a cutoff $exp(-pol(k) B_*)$ is
at most $pol(k) B_*$.

At the launch drop inactive labels with
$abs(G_i)<exp(-g L)$, at most three. For each
of the others $log(e^(C L)/abs(G_i))$ is positive
with launch value $O(L)$. Thus the Jensen and
energy bounds (17) there are still $C L$ and
$C T L$, respectively. Only three labels can
occupy the energy band at once, since
$T>=C(g+1)L$. No bound by $H_*$ is substituted
for the initial $L$ in these estimates.

#pagebreak()
= Sign transport

Use the strip construction there with top Green
height $C L+2$ and lower cutoff of order
$exp(-pol(k) B_*)$. In the flat length bound sum
over $pol(k) B_*$ dyadic bands. The Green-weighted
forbidden multiplicity is $O(n L)+pol(k) B_*$.
Thus the length costs at most
$
          pol(k) (B_*+sqrt(B_* (n L+B_*)))<=pol(k) E_* .
$
The expected number of discarded labels is at most
$6+pol(k) sqrt(n L B_* /T)$ by the energy calculation
on page eighteen there. Choose the multiplier in
$D_0$ to allow this bound after the probability
loss. The strip test and transfer on pages nineteen
to twenty-one there therefore cost $exp(pol(k) E_*)$
in values and packets. In particular the launch
inverse disk can have radius $exp(-pol(k) H_*)$.
The comparison of signs above the top height still
uses only $norm(z)<=3R$ and the launch clearance
$exp(-g L)$ for tested inactive labels.

The mesh for grouping representatives costs
$exp(pol(k) H_*)$ before counting active branches.
As there, split the tested inactive signs allowed
by the input packet into at most $2^(D_0)$ lists in
a group. On output the currently active labels
all get disks, using (20), (22) and the mesh.
The free labels are precisely the discards of the
new construction, without adding the old allowance.
The candidate uniqueness and band gluing use only
the translation estimates and supported charts
already verified. Every positive contribution on
the actual solutions satisfies (22). The number
of bands is $pol(k)$, independent of $H_*$. This
proves the required local bounds at a restricted
stage.

#pagebreak()
= Contact restrictions

Use the actual equations on the current tier. Set
$
   J'={i " inactive":s_i>=g L}, quad
    lambda_i=a_i/v_i^3, quad epsilon=exp(-A H), \
      W_D=(and.big_(i in D) C_i) and cal(F), quad
                               W_emptyset=cal(F).
$
These exterior products are separate from $W$.
The threshold for $J'$ is in the *original*
units, so the column estimates on page twenty-two
of the #tr give
$
 cal(F)=-sum_(i in J') lambda_i C_i+O(e^(C L)epsilon),
 \ abs(lambda_i)<=e^(C L)(norm(W_D)+epsilon)
           quad (abs(J')>=2, D subset.eq J', i in J' without D).
$
For $abs(D)=r<=2$ impose the open restrictions
$
  s_i>g L quad(i in D), quad norm(W_D)<2 delta_r,
                        quad delta_r=exp(-2Q T).
$
Use the corresponding list of (13) and in (21)
take one coordinate of $W_(D without {i})$ for
each $i in D$. If (22)'s hypothesis holds, the
omitted products have norm at least $exp(-T)$.
Thus $abs(lambda_i)>=exp(-2T)$ and
$abs(G_i)<=(2n epsilon e^(2T))^(2/3)$ on $D$.
Indeed the terms outside $D$ are negligible by
the last display, or absent for a singleton $J'$.
This proves the required list bound on page
nineteen since the cross product occurs among
the wedge coordinates, and prevents reaching the
faces $s_i=g L$ on the positive set.

If $norm(W_D)>=delta_r$ at a start or in the
exit band, some new $i in J' without D$ has
$abs(lambda_i)>=exp(-3Q T)$ by the expansion.
Adjoin it and pass to the next stage.

#pagebreak()
= Joining the stages

When $norm(W_D)<delta_r$ is reached, use the
largest available coordinates of the omitted
products. For $r>=1$ these products have norm at
least $exp(-4Q Z_(r-1)' H)$ by the preceding lower
bounds on $abs(lambda_i)$ and the estimate on page
twenty-two, or by the preceding exit for a singleton.
This also covers skipped stages. At every such start
we have (18) by the original assignment or (22).
Thus (13) gives a minor with the required lower
bound. By the scale choices and page eighteen all
factors together give $gamma>=exp(-T/1000)$.

For three contacts use the terminal balls on page
twenty-four of the #tr, of radius
$exp(-C' Q Z_2' H)$ with $C'$ sufficiently large.
Indeed all three $abs(lambda_i)$ are at least
$exp(-3Q Z_2' H)$ at the start. The column estimates,
inverse costs $exp(C L)$ at a triple and the
other denominator bounds there use $s_i>=g L$
as before. The three small squares and omitted
products therefore give the same separation from
the ball boundary for large $A$. Use a locally
constant indicator on the selected branches.
In addition to the variation of $W$ checked there,
use (19) about a start, and the formula for $Z$,
to retain (18) throughout the ball, increasing
$C'$ or the earlier scales as needed. There is
slack from (22) since $U_2=10^18$. This step
again needs only $log(A+1)$ in the extra derivative
costs.

Join the stages in reverse order as on page
twenty-five there. The later weights on all output
packets dominate the earlier one on its exit band
after scaling by twice the earlier bound. Use
the maximum inside and the background alone outside.
There are at most three changes. This proves the
local conclusion of page seventeen above.

#pagebreak()
= Induction in the combined quantity

Fix the component choices in (6). Use thresholds
$
                       -X P_(2)(k)+h/10, quad h=0,1,... .
$
By page five and the upper bound on $Psi$, only
$pol(k)$ levels are needed. At a level and for
each packet we seek a continuous nonnegative test
on the whole actual family with the frozen strengths
fixed, subharmonic on its local holomorphic branches.
Require value at least one on the packet at points
where $cal(P)$ is at least the current threshold.
Use zero above the range.

Proceed downwards. For every choice of tier and
rounding realized at such points use the test on
page seventeen. Let $M_1=exp(pol(k) E_*)$ bound
its values and number of output packets. Use as
background $2M_1$ times the sum of the tests of
the next level for those packets. On
$1/200<=norm(A_0)<1/100$ the background dominates
the local test by (18) and page thirteen. Take
their maximum inside and the background alone
outside. This glues continuous subharmonic tests,
including near zeros of $Y$. Sum over the choices
of tier and rounding. By (14) this covers every
required start.

If $M'$ bounds values and output packet counts
at the next level, the new bounds are at most
$
                  exp(pol(k)L)(M_1+2M_1^2 M').
$
Thus the cost at level zero is $exp(pol(k) E_*)$.
Start with the positive packet and sum over the
component choices. Denote the resulting test by
$V$. The same cost bound holds. By (8) its value
is at least one at every physical start satisfying
(3), with at most $n$ exceptions. The proof uses
no restriction on how often a particular tier or
core can be used within the number of levels.

#pagebreak()
= The two sign averages

As on page twenty-six of the #tr use the frozen
phase lists of page seventeen at the output
packets. This gives a fixed family $cal(W)$ of at
most $exp(pol(k) E_*)$ detectors $W$ on $I_*$
such that
$
  sum_("unfrozen signs") V <=
                    exp(pol(k) E_*) sum_(W in cal(W)) W^2 .
$
Indeed change $a_i,v_i$ together at the unfrozen
labels. Each packet contains at most $2^(D_0)$
such choices and some frozen detector is at least
$1/2$ whenever the left side is positive. No
factor in the right side changes under these
unfrozen sign flips.

On the sign-invariant generic open of the #ann
there are at most $C n^3 2^n$ simple lifts, locally
holomorphic. For each frozen detector (20) on
actual solutions gives
$
                         trace W^2<=2^(n-m_*) exp(pol(k) B_*)
$
by first averaging over frozen signs, then using
the half-annulus comparison in the frozen strengths.
This step uses the full parameter box in (5).
The trace is bounded there on the generic open,
so the finite exceptions on slices through a
generic point admit subharmonic removals.

Now hold the frozen strengths fixed. The preceding
two displays bound the unfrozen sign average of
the trace of $V$ by $exp(pol(k) E_*)$ after
division by $2^(n-m_*)$. Apply the same comparison
in the unfrozen strengths as on page twenty-seven
of the #tr. We obtain this bound on the trace
at the original data. If all strengths are frozen,
the unrotated detector alone suffices by the first
comparison. This proves the generic count after
adding the at most $n$ exceptions on page seven.

#pagebreak()
= Arbitrary data and cost

Take any finite selection of isolated zeros satisfying
(3). The weighted coefficient test is continuous
in the sites, strengths and observation point off
the sites. Choose disjoint small neighborhoods
where it exceeds $e^(-J)/2$, allowing sufficiently
small changes of data. By the #reg, in particular
#raw("Strength.regularize_in"), there are at least as
many regular roots in their union for arbitrarily
close strengths. Its hypotheses hold by separation
and noncollinearity from the four-column margin
with the last column. The initial strengths can
include zeros.

The regular roots persist for small changes of
the sites and strengths. A small contraction permits
choosing affinely spanning sites in the unit ball.
Use nonzero generic strengths, renormalize and
reorder at a maximal label. Use $2L,2J$ in the
generic count, shrinking the changes as needed.
The original $J>=log(n+2)$ leaves room for the
strict test after perturbation.

For $C_(0)(k)$ sufficiently large of size $E(k)$
all labels of $I_*$ are counted in $m$ on page two
for the original strengths. Indeed the generic
cutoff for $D_i$ is $2A H_3 a^N J$. Use twice
this coefficient of $J$ for $C_(0)(k)$ and perturb
sufficiently little. Thus
$
          B_*<=E(k)(m^(2/3)L+J), quad
           E_*<=E(k) (B+sqrt(n L B)).
$
The number of levels and stages and the losses
in multiplying the exponent were polynomial in
$k$. This proves (4), hence (2).

The proof spends $a^N J$ in logarithmic precision.
It gives no estimate here for roots where every
tested jet is smaller than the threshold, and
still uses the four-column margin. In particular
(2) leaves the unrestricted subexponential bound
open.
