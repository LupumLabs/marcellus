#set document(title: "Critical values on contact disks of reflected Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let opp = link("maxwell-reflected-strip.typ")[opposite pair estimate]
#let ml = link("maxwell-mirror-line.typ")[paired line argument]
#let gr = link("maxwell-green-poles.typ")[Green estimate]
#let av = math.op("Avg")
#let ii = math.upright("i")

= When two cancelling pairs meet

Consider the Coulomb field of signed charges on
the parabola $(T,T^2,0)$. Let the nodes be
$plus.minus a_l$ for $0<a_1<...<a_m<=1$ and write the
strengths as
$
            q_(l,plus.minus)=plus.minus b_l+sigma D_l ,
       quad max_l abs(D_l)=1, quad 0<sigma<=1 .
$
We count all equilibria off the site plane with
positive real distances. We allow arbitrarily many
pairs with $D_l=0$. Two such pairs may support a
contact where all four complex distances tend to
zero, with no separation of the quantities on page
seven of the #pa. For $sigma$ tending to zero every
pair approaches cancellation.

For example assume inverse polynomial gaps among
all the signed nodes and inverse polynomial lower
bounds on all absolute strengths, with the largest
at most one. Assume no four distinct nodes sum to
less than an inverse polynomial in absolute value
except for two complete pairs. Take $D_l=1$ on
any one pair and zero elsewhere. We give a polynomial
count for every $m$ sufficiently large, uniformly
over all $0<sigma<=1$. Page twenty-six states
the result including small errors. Exact cancellation
on all pairs is treated in #opp.

More generally we prove a count at all scales under
a test on the exterior pairs. A signed moment can
vanish at a contact. We use a few further coefficients
and both parities in the radial parameter to recover
the motion. A local Jensen estimate for the error of
a smooth cutoff returns the count to the prescribed
input. These are paper results.

#pagebreak()
= Data and contacts

Write $n=2m$, with $n$ sufficiently large. Fix
$A,B>=1$. Assume all gaps among the signed nodes
are at least $n^(-A)$, and
$n^(-A)<=abs(q_(l,plus.minus))<=1$. Use either of
the following assumptions on quartets of distinct
nodes with sum at most $n^(-B)$ in modulus.

+ Each such quartet consists of two full pairs.
  Use $delta=1$ in this case.
+ For each such quartet $I$ which does not consist
  of two full pairs require
  $
     min_(epsilon in {plus.minus 1}^I)
         abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta ,
     quad C h log n<=delta<=1 .
  $
  Here $h$ is the maximum gap of the ordered $arccos T$,
  including the endpoints $0,pi$. Take $C$ sufficiently
  large depending only on $A,B$.

Write $u_l=a_l^2$, $A_l=a_l b_l$. Use $P$ for changing
bounds $n^(O_(A,B)(1))$. For two complete pairs
$i,j$ with $i<j$, say that a contact needs the exterior
test if $D_i=D_j=0$. In that case $abs(A_i),abs(A_j)$
are at least $1/P$. Take each of the three choices
$
                 w^3=-A_j/A_i, quad c=w^2 .
$
For $l!=i,j$ put
$
 L_l=(u_l-u_i)(u_l-u_j), quad
 alpha_l=frac(u_l-u_i,u_j-u_i), \
 mu_l=alpha_l/L_l, quad
 lambda_l=(1-alpha_l)/L_l+c mu_l .
$
The denominators are bounded below by $1/P$.
Choose independently either root $s_l^2=L_l$.

#pagebreak()
= The two tests and the bound

For each two complete pairs impose at least one
of the following conditions.

+ $max(abs(sigma D_i),abs(sigma D_j))>=n^(-A)$.
+ $sigma<=n^(-C_0)$ and
  $
       abs(D_i^3/A_i-D_j^3/A_j)>=n^(-A) .                    quad (1)
  $
  Here $C_0$ is sufficiently large depending on $A,B$,
  so the denominators are bounded away from zero
  by $1/P$.
+ $D_i=D_j=0$. For every choice on page two set
  $
      H_(0)(U)=2 sum_(l!=i,j) frac(A_l,s_l^3)
                             (1+lambda_l U)^(-3/2),           quad (2)
  $
  with powers one at zero. Require either
  $
     max_(0<=k<=3) abs([U^k] H_0)>=e^(-n^A)                   quad (3)
  $
  or the combination
  $
       max_(0<=k<=n) abs([U^k] H_0)>=e^(-n^A), quad
                       sigma<=e^(-n^(C_0)).                    quad (4)
  $

*Theorem.* The number of off-plane physical equilibria
is at most
$
                         n^(O_(A,B)(1/delta)) .               quad (5)
$
They are complex isolated on the positive lifts,
and the bound includes their local multiplicities.

The first two conditions use the collar exclusions of
the #pa. The third condition is the focus here.
An exact zero of $H_(0)(0)$ is allowed even when $sigma$
has no smallness condition. On page seventeen we show
how odd $m$ yields the moment margin in (4) at a
possibly larger fixed exponent. One may always increase
$A$ before choosing $C,C_0$.

#pagebreak()
= Keeping a full set of parameters

Write
$
  Q(T)=T^4+(1-2Y) T^2-2 X T+D, quad
  R_l=u_l^2+(1-2Y)u_l+D .
$
The $D$ without a subscript is a position coordinate,
equal to $X^2+Y^2+Z^2$ on actual space. Work with
all complex $X,Y,D$ and all radicals and use
$
       r_(l,plus.minus)^2=R_l minus.plus 2a_l X!=0, \
             sum_(T) frac(q'_T,r_T^3) (1,T,T^2)=0 .          quad (6)
$
Here subscripts $T$ refer to the corresponding signed
nodes. These are the three derivatives of
$V=sum_T q'_T/r_T$ in the monic coefficients, up
to fixed nonzero factors. At $Z!=0$ they express
the spatial critical point equations by a locally
invertible change, with at most two heights.

For the proof vary independent complex parameters
$z_l,y_(l,+),y_(l,-)$ about zero by setting
$
   q'_(l,plus.minus)=q_(l,plus.minus)(1+z_l)
                              +sigma y_(l,plus.minus).
$
Take all parameters at most $n^(-C_1)$ in modulus
for a sufficiently large fixed $C_1$ after $A,B$.
The deformed strengths retain the decomposition
on page one with
$
     b'_l=b_l (1+z_l)+sigma (y_(l,+)-y_(l,-))/2, \
     D'_l=D_l (1+z_l)+(y_(l,+)+y_(l,-))/2 .
$
Here $abs(D'_l)<=2$. The normalization of the maximum
is imposed only at the original input.
Thus the first two conditions on page three persist
with their margins halved, by the inverse polynomial
bounds on denominators. The third condition will be
used only at zero parameters.

#pagebreak()
= The part of a lift to be modified

Use
$
   S=max(1,abs(X),abs(Y),abs(D)), quad
   u=abs(X)/S, quad d=min_T abs(Q(T))/S .
$
We recall the inputs from pages nine through
eighteen of the #pa. Fix sufficiently large constant
exponents $F,F',G$ in increasing order and put
$
    tau=n^(-F), quad tau_-=n^(-F'), quad eta=n^(-G).
$
For $d<=2tau$ a unique quartet has all four moduli
$abs(Q(T))$ between $d$ and $P d$, the others at
least $1/P$, with $S<=P$. Indeed invert three
Vandermonde columns and interpolate at four nodes.
The powers in $P$ here are independent of $F,F',G$.
All physical lifts have $d>2tau$.

If also $u<=2eta$, this quartet consists of two
complete pairs, by the even-polynomial comparison
there and $delta>=1/n$. On
$
                   u<=2eta, quad d>=tau_- /2
$
require agreement within every pair, meaning
$abs(r_(l,+)/r_(l,-)-1)<1/2$. There is no boundary
of agreement, since the ratios of the squares are
within $O(eta/tau_-)$ of one. Positive lifts in
this region have agreement.

When $tau/2<=d<=2tau$ the agreeing lifts in this
region cannot come from a quartet satisfying the
first or second condition on page three. For the
first use page ten of the #pa and for the second
use pages eleven to fourteen there with zero position
errors. Those arguments for individual quartets use
only the indicated margins, which persist on the
parameter disks. Take $C_0$ large enough also compared
with $F$ for the second exclusion.

#pagebreak()
= An agreeing contact

For $d<=2tau$, $u<=2eta$ fix the two incident pairs
$i,j$ satisfying $D_i=D_j=0$ initially. Work first
on agreeing lifts with $d>=tau_- /2$. Put
$
     R_i=t^2, quad R_j=t^2 (c+z), quad X=t^2 x ,
              quad U=t^2, quad Z_*=t^2 z .
$
The variables $x,z$ are local unknowns, distinct from
the parameter list on page four. In the exterior
$
               R_l=L_(l)(1+lambda_l U+mu_l Z_*).
$
With $c=w^2$ from page two, use internal radicals
$
  t sqrt(1 minus.plus 2a_i x), quad
  t sqrt(c+z minus.plus 2a_j x),
$
where the square roots have values $1,w$ at $x=z=0$.
On the exterior use the roots equal to $s_l$ at the
contact for both members of pair $l$.

Every such lift occurs in one of these charts with
$x,z$ as small as any required fixed inverse power.
Indeed $abs(x)<=P eta/tau_-$, and the sign of $t$
is fixed by the positive-parameter node of pair $i$.
Choose the root $w'$ of $R_j/R_i$ close in relative
value to $r_(j,+)/t$. It and its inverse are bounded
by $P$. Multiplying the odd row of (6) by $t^3$ gives
$
       2 A_i+2 A_j/(w')^3
                  = O(P (abs(x)+abs(t)^3+n^(-C_1))) .
$
This uses the central inputs in the leading terms.
The separated cube roots therefore give the claim,
by taking $C_1,F,G$ sufficiently large, $G$ after
$F'$. The exterior formula uses the specified
agreements. All choices are locally fixed on the
lifts in these bands.

#pagebreak()
= Transverse stationarity

Write $p=t V$ in this chart. It is holomorphic for
small $t,x,z$ and small parameter changes with
polynomial bounds on fixed inverse polynomial disks.
At the original input and $t=0$ the contribution
comes just from the active odd charges. It has form
$
       p_0 (x,z)= x L(z) + x^3 K(x^2,z), \
         L(z)=2(A_i+A_(j)(c+z)^(-3/2)),                         quad (7)
$
where the power uses $w$.
Thus $L(0)=0$, $L'(0)!=0$, $abs(L'(0))>=1/P$.
The Hessian in $x,z$ at zero is invertible with
inverse norm at most $P$.

Throughout a disk $abs(t)<=r_0=1/P$ there is a
unique small solution $x(t),z(t)$ of
$p_x=p_z=0$, holomorphic also in the input parameters.
Here and below the disks may shrink by fixed powers
of $n$ before choosing the collars. This follows
by multiplying the two equations by the inverse
Hessian at the center. On a sufficiently small ball
of radius $1/P$ the resulting derivative differs
from the identity by at most $1/2$ by Cauchy bounds.
Make the constant term sufficiently small on smaller
$t$ and parameter disks and apply contraction.

Write $p_(*)(t)$ for the value after this substitution.
Away from $t=0$ the three stationary equations are
exactly (6) in the new coordinates, with last equation
$
                  t p'_(*)(t)-p_(*)(t)=0 .
$
Indeed $V=p/t$ and the coordinate change is locally
invertible. By page six all agreeing lifts in the
stated contact region lie on the small graphs.
In choosing constants we take $C_1$ large enough
for the graphs and then $F$ large enough for the
whole region to lie in their disks.

#pagebreak()
= Dividing by the amplitude

Set
$
                  cal(R)(t)=frac(t p'_(*)(t)-p_(*)(t),sigma).
$
On the disk, reduced by a fixed factor,
$abs(cal(R))<=P$ uniformly over the parameter
polydisk of page four, however small $sigma$ may be.

To see this, keep the deformed odd components $b'_l$
and replace the even components $sigma D'_l$ by
$a D'_l$, $0<=a<=sigma$. The same implicit graph
works along the whole segment. Indeed at the internal
labels $abs(D'_i),abs(D'_j)<=P n^(-C_1)$ with a
power independent of $C_1$, and all exterior
terms in $p$ carry a factor $t$. At $a=0$ the
solution has $x=0$, since the potential is odd in
$x$ on agreeing signs and $p_x=0$ solves for $z$.
Thus $p_*=0$ there. Its derivative in $a$ on the
graph is simply the partial derivative of $p$, by
stationarity. This is bounded by $P$. Integration
gives $abs(p_*)<=P sigma$ and Cauchy bounds give
the assertion.

At the central strengths $D_i=D_j=0$. Here
the same integration yields a special form
$
         frac(p_(*)(t),sigma t)=f(t)
             =integral_0^1 F(U,Z_*,X^2) dif theta ,            quad (8)
$
where $x,z$ inside the integral are on the graphs
for $a=theta sigma$, with the original $b_l,D_l$.
The function $F$ is the exterior even potential
$
         F=sum_(l!=i,j) D_l (1/r_(l,+)+1/r_(l,-)).
$
It is analytic in $U,Z_*,X^2$ near zero, with the
given signs. We now have $cal(R)(t)=t^2 f'(t)$.
We must bound the size of this function from below
only at the central input.

#pagebreak()
= Two coordinates on a conic

Use
$
             cal(D)(P)=sum_(l!=i,j) frac(2D_l,s_l)
                              P(lambda_l,mu_l).
$
Here $P$ inside $cal(D)$ denotes a polynomial.
For every $l$ on the exterior put
$gamma_l=lambda_l-c mu_l$. With $Delta=u_j-u_i$,
$
       gamma_l=frac(-1,Delta (u_l-u_i)), quad
       mu_l=frac(1,Delta (u_l-u_j)).
$
Consequently $gamma_l mu_l=-(gamma_l+mu_l)/Delta^2$.
Thus at these nodes
$
       c mu^2=lambda mu+frac(lambda+(1-c)mu,Delta^2) .         quad (9)
$
All coefficients, including $1/c$, are bounded by
$P$ and the $mu_l$ are separated from one another
and from zero by $1/P$. Relation (9) reduces
every polynomial of degree $k$ to
$P_0 (lambda)+mu P_1 (lambda)$ of total degree at most
$k$, with coefficient cost at most $P^k$ by substitution.

There is another homogeneous identity,
$
  frac(a_l^2,L_l^2)=
       (u_i gamma_l+u_j mu_l)(gamma_l+mu_l).
$
It follows by the interpolation formula on page six.
Hence in $F$ the coefficient of $U^p Z_*^q (X^2)^j$
is $cal(D)$ applied to a homogeneous polynomial of
degree $p+q+2j$. Indeed expand the two inverse
square roots with perturbations
$
          lambda_l U+mu_l Z_* minus.plus 2 a_l X/L_l .
$
Odd powers of $X$ drop out. At $j=0$ the polynomial is
$
       binom(-1/2,p+q) binom(p+q,q) lambda^p mu^q .
$
All polynomial coefficient sums through degree
$3n$ are at most $exp(P)$ by the binomial expansion.

#pagebreak()
= Parity of the transverse variables

At the central input, throughout (8), the chart
potential before substitution is
$
        p=p_0 (x,z)+t^3 x H(U,Z_*,X^2)
                              +a t F(U,Z_*,X^2) .              quad (10)
$
The exterior odd terms in $V$ are $X H$ by oddness,
with $H(U,0,0)=H_(0)(U)$ from (2).
Write $B=X^2=t^4 x^2$ locally and use subscripts
for differentiation. The stationary equations have
the form
$
 0 &= L(z)+x^2 K_1 (x^2,z)+t^3 (H+2B H_B)+2a t^5 x F_B , \
 0 &= x(L'(z)+x^2 K_2 (x^2,z)+t^5 H_(Z_*))+a t^3 F_(Z_*) .
$
The coefficients are analytic and bounded by $P$ on
sufficiently small inverse polynomial disks.

First suppose $H_0$ starts at $U^h$ with
$0<=h<=3$, coefficient $d_h!=0$. Write
$k=5+2h$. The following orders and coefficients are
uniform in the integration parameter in the sense
that the leading coefficient displayed is independent
of it. For a series $g$ use $g_o,g_e$ for its odd
and even parts in $t$. We claim
$
 Z_* &=O(t^5), quad B=O(t^10), \
 (Z_*)_o &=-frac(d_h,L'(0)) t^k+O(t^(k+2)),
             quad B_o=O(t^(k+4)).                           quad (11)
$
Here the orders are local, with all needed Taylor
coefficients of degree at most $10n$ bounded by
$exp(P)$ from the analytic disks. No estimate in
(11) requires division by $a$.

#pagebreak()
= Checking the orders

Both $x,z$ start in order at least three, by the two
equations on page ten and invertibility of the
linear part. If $h=0$, the coefficient of $t^3$ in
$z$ is $-frac(d_0,L'(0))$. The first two size bounds in
(11) imply the required estimate on $B_o$ as well.

For $h>=1$, the first equation gives $z=O(t^5)$.
In the second equation the parenthesis multiplying
$x$ has nonzero constant and differs from it by
$O(t^5)$. Its inverse has the same property.
Also $F_(Z_*)$ differs from the even function
$F_(Z_*)(U,0,0)$ by $O(t^7)$. Hence
$
              x_e=O(t^8), quad (x^2)_o=O(t^11),
                    quad B_o=O(t^15).
$
Taking the odd part of the first equation through
degree nine now gives
$
             L'(0) z_o + t^3 H_(0)(U)=O(t^11).
$
Indeed the nonlinear terms of $L(z)$ start at order
ten. The odd part of $x^2 K_1$ starts at order
eleven. Replacing $H$ by $H_0$ costs order at least
ten after multiplication by $t^3$. In $t^5 x F_B$
the even part of $x F_B$ starts in order at least
eight. This proves (11) for $k<=11$ including
the case $h=3$.

These estimates allow $H_0$ in the axial restriction
to be modified by subtracting a small polynomial in
$U$ from $H$, leaving $F$ unchanged. In that case
define $f$ by the integral on the right of (8) with
the modified graphs. The same order calculations
hold for that integral. We use this freedom to treat
very small earlier coefficients after the next step.

#pagebreak()
= Recovering the even and odd moments

Assume $abs(d_h)>=exp(-P)$ and (11).
Suppose on a fixed inverse polynomial disk inside the
chart $f$ differs from its constant term by at most
$e^(-M)$. For each $0<=l<=n$ take its coefficients
of degrees $2l$ and $2l+k$. By (8), (9), (11)
and the expansion on page nine these are respectively
$
    binom(-1/2,l) cal(D)(lambda^l), \
   -frac(d_h,L'(0))(l+1)binom(-1/2,l+1)
                              cal(D)(mu lambda^l)
$
plus lower terms described below. For $l=0$ the
first coefficient itself need not be small.

In degree $2l$, all other monomials
$U^p Z_*^q B^j$ have $p+q+2j<l$ since their order
is at least $2p+5q+10j$.
To contribute at odd degree $2l+k$ a monomial needs
an odd part from $Z_*$ or $B$. The former costs
at least $k$, with each additional $Z_*$ costing
at least five and each $B$ at least ten. The latter
costs at least $k+4$, with the same costs for
the remaining factors. Thus $p+q+2j<=l$ except
for the term $U^l Z_*$ already displayed. The
leading odd coefficient is constant in the
integral over $theta$, so it survives integration.

Replace $cal(D)$ by $cal(D)'=cal(D)-f(0) "ev"_0$
with evaluation at $(0,0)$. This replaces $f$ by
$f-f(0)$, since only the constant polynomial is
affected. Relation (9) still holds at the added
node. By reduction the lower terms involve only
earlier moments in the indicated order, with the
even one first at each $l$.

#pagebreak()
= Quantitative inversion

Through these degrees the sum of moduli of coefficients
in each reduced equation is at most $exp(P)$, including
the cost of inversion of the leading scalar. Indeed
the analytic series in (11) are bounded by $P$ on a
disk of radius $1/P$. Cauchy estimates on products,
the binomial bounds on page nine and the substitutions
in (9) therefore cost at most $exp(P)$. The leading
scalars have this reciprocal bound by the assumption
on $d_h$ and the binomial products.

By Cauchy's estimate the right sides after removing
the constant have modulus at most $exp(-M+P)$.
Induction through $2(n+1)$ equations gives the same
bound, increasing $P$, for all
$
           cal(D)'(lambda^l), quad cal(D)'(mu lambda^l),
                           quad 0<=l<=n .
$
Throughout, an exponent written as $P$ is allowed
to increase by fixed powers or polynomial factors
independent of $M$. Reduce $mu^l$ once more to obtain
the bound on $cal(D)'(mu^l)$ through degree $n$.
Lagrange interpolation in $mu$, including zero,
costs $exp(P)$ by separation. Hence
$
                  max_(l!=i,j) abs(D_l)<=exp(-M+P) .
$
This maximum equals one. Thus $M<=P$.

Under (3) this argument also works if some earlier
coefficients of $H_0$ are arbitrarily close to zero.
For each $h=0,1,2,3$, a lower bound
$exp(-n^(a_h))$ on $abs(d_h)$ with earlier coefficients
zero gives a bound $M<=n^(b_h)$ as above, where
$b_h$ can depend on $a_h$ and the fixed disk.
We give the choices on the next page.

#pagebreak()
= Small earlier coefficients

Start with $a_3>=A$. Choose successively
$a_2,a_1,a_0$, each sufficiently large compared to
the preceding choices and the corresponding $b_h$.
Take the first index $h$ in increasing order with
$
                  abs([U^h] H_0)>=e^(-n^(a_h)).
$
It exists by (3). If $h>0$, subtract all earlier
terms from $H$ in (10). The change on the disks is
$O(e^(-n^(a_(h-1))))$. Uniform contraction of the
stationary equations gives a change of at most
$P e^(-n^(a_(h-1)))$ in the graphs, hence also in
the integral defining $f$. For the modified graphs
the preceding bound applies with $b_h$, so the
error can be absorbed. Thus for the actual graph
$
       sup abs(f-f(0))>=e^(-P), quad sup abs(cal(R))>=e^(-P)
                                                                    quad (12)
$
on a fixed sufficiently small inverse polynomial disk.
For the second conclusion use $cal(R)=t^2 f'$.
If its supremum on the disk is $epsilon$, then
$f'$ is bounded by $epsilon$ divided by the square
of the radius, by the maximum principle. Integration along
radii then bounds the first supremum from above.

For use later we recall a propagation estimate.
For any holomorphic $g$ bounded by $exp(P)$ in
a disk of radius $1/P$, a lower bound $exp(-P)$
on the supremum on its inner half implies
$
                  av_(abs(t)=r) log abs(g(t))>=-P
$
on the boundary $r$ of that disk. Indeed subtract
the logarithm of the upper bound. The Poisson
density from a point in the inner half is at least
$1/3$. Use analytic extension to the boundary or
smaller radii. In the same way the mean against
any bounded positive probability density is bounded below,
with loss proportional to its supremum.

#pagebreak()
= Allowing later coefficients

We prove (12) under (4), using the interpolation
device of the #ml. First take $a=0$ in (10), retaining
the original $D_l$ in $F$ for the evaluation to
follow. Then $x=0$ and
$
               L(z)+t^3 H(U,t^2 z,0)=0 .
$
With $B(t)=t^2 z(t)$ on this graph the equation gives
$
       B(t)=t^5 H_(0)(t^2) E(t), quad E(0)=-frac(1,L'(0)).
$
Indeed move the term
$t^3 (H(U,t^2 z,0)-H_(0)(U))$ into the coefficient of
$z$ by analytic division. Thus $E$ is analytic
and $abs(E(t)+E(-t))>=1/P$ on a smaller disk by
Cauchy bounds. By (4) and a Cauchy estimate on
$H_0$ this gives
$
         sup abs(B(t)-B(-t))>=exp(-P)
$
on a fixed inverse polynomial disk, also on its
inner half.

Set $g(t)=F(U,B(t),0)$. If $abs(g-g(0))<=e^(-M)$
there, interpolate $F(U,Z_*,0)-g(0)$ affinely in
$Z_*$ at $B(t),B(-t)$. Write the result as
$G_(0)(U)+G_(1)(U) Z_*$. The coefficients are analytic
even functions of $t$, using the divided difference
as an integral of the derivative. In particular
$
    abs((B(t)-B(-t)) G_(1)(t^2))<=2 e^(-M) .
$
Apply page fourteen to the difference factor.
Taking the Poisson means of the logarithms on
the boundary shows $abs(G_1)<=exp(-M+P)$ on the
inner half. Substitution gives the same for $G_0$.

#pagebreak()
= The same recovery after interpolation

For clarity, the affine remainder of $Z_*^q$ for
$q>=2$ is $U_q+V_q Z_*$ where
$
 V_q=sum_(a+b=q-1) B(t)^a B(-t)^b, \
 U_q=-B(t) B(-t) V_(q-1), quad V_1=1.
$
As even series in $t$ they have orders in $U=t^2$
at least $ceil(frac(5q,2))$ for $U_q$ and
$ceil(frac(5(q-1),2))$ for $V_q$.
For $q=0,1$ use the monomials themselves.
Thus the coefficients of $U^l$ in $G_0,G_1$ have
the leading terms of page twelve with
$-frac(d_h,L'(0))$ replaced by one and with the same
subtraction of the evaluation at zero. For example
at $q>=2$ a contribution from $U^p Z_*^q$ to
$G_1$ requires $p+ceil(frac(5(q-1),2))<=l$,
hence $p+q<=l$. All other bounds for the triangular
recovery still hold. Indeed the displayed products
on the fixed disk cost at most $exp(P)$ through
degree $n$.

Consequently $M<=P$ by the same interpolation in
$mu$. This proves
$
              sup abs(g-g(0))>=e^(-P).
$
Finally the difference of the graphs in (8) from
the one at $a=0$ is at most $P sigma$, again by
uniform contraction. Therefore
$abs(f-g)<=P sigma$. Choose $C_0$ in (4)
sufficiently large to absorb the error and obtain
(12) for the original profile. The constants in
this comparison are independent of $C_0$, since
the graph radii can be chosen before that exponent.

This use of the smallness of $sigma$ permits
later terms of $H_0$ to supply the lower bound,
without comparing all the nonlinear corrections
to the higher odd coefficients in (11).

#pagebreak()
= Odd numbers of pairs

In the range of (4) its moment margin follows for
odd $m$, with a possibly larger fixed exponent.
Here $abs(A_l)>=1/P$ for every label by the small
$sigma$ and the strength lower bounds.

No three exterior $lambda_l$ lie in a disk of radius
$1/P$ for a sufficiently large fixed power. Indeed
replace $lambda$ in (9) by its value at the center.
This gives a quadratic in $mu$ with leading
coefficient $c$, small at three separated points.
Interpolation gives a contradiction to
$abs(c)>=1/P$ when the radius is small enough.
Joining two labels when their $lambda$ values differ
by less than this radius gives degree at most one.
Since $m-2$ is odd there is a label $l_0$ whose
$lambda$ is separated from every other one.

Evaluate the linear combination with coefficients
$2 A_l/s_l^3$ on the polynomial
$
                  product_(l!=i,j,l_0) (T-lambda_l).
$
The result has modulus at least $exp(-P)$ by
separation and the lower bound on $abs(A_(l_0))$.
The coefficient sum is at most $exp(P)$, so at
least one moment through degree $n$ has modulus
at least $exp(-P)$. By the binomial expansion
the multiplier of every such moment in (2) has
modulus at least one. The exponent in this argument
uses only the initial node and strength margins.

With a single nonzero $D_l$, every quartet meeting
the pair with nonzero $D_l$ satisfies (1) for large
enough $A$. First enlarge the exponent for the
moment margin and then take $C_0$ sufficiently
large. All other quartets needing a test use (4).
This argument alone uses odd $m$ and small $sigma$.
It remains to pass from the local analytic estimates
to the global count.

#pagebreak()
= A cutoff in the contact variable

Use the cycle in increasing node order and write
$
                  Y_0=product_(i arrow.r j)
                                      abs((1+r_i/r_j)/2).
$
In the narrow region of page five we add an inner
test, only for $u<=eta$ and agreeing signs.
Use the following conventions.

+ At $d>=2tau$ put
  $V_1=(log Y_0+1/4)_+$.
+ At $d<=2tau$ on a quartet using the first or
  second condition of page three, use this formula
  down to $d=tau$ and zero below. The boundary is
  absent by page five.
+ At $d<=2tau$ on a quartet using the third condition,
  use the formula below for $d>=tau_-$ and zero
  below $tau_-$.

Take a smooth nonnegative function $chi$ equal to one
on $[0,1]$ and zero on $[2,infinity)$. The last formula is
$
       V_1=(log Y_0+1/4-M (log n) chi(abs(t)/r_*))_+ ,         quad (13)
$
with value zero at $Y_0=0$.
For these lifts $abs(t)^2=abs(R_i)$ is between
$d/P$ and $P d$ as on page six. Choose
$r_*=n^(-F_*)$ sufficiently small after $F$ so the
cutoff term vanishes near $d=2tau$. Then take
$F'$ sufficiently large after $F_*$ so $chi=1$
near $d=tau_-$. For sufficiently large $M$ this gives
zero there, since $Y_0<=P d^(-2)$ by page fifteen
of the #pa. In this paragraph all powers use only
fixed polynomial estimates. We take $G$ sufficiently
large afterwards.

#pagebreak()
= The global weight

Let $U_1$ be the outer test on pages fifteen through
seventeen of the #pa. Its construction uses the
quartet geometry alone. Here every reflected quartet
uses exact pairs, and it satisfies $u<=P d$ when
$d$ is small. The angular alternative and mesh
condition on page two give the other required
bounds. Taking $F,F',G$ in the order above, we
can choose the outer collar exponent after $G$,
and the mesh constant $C$ sufficiently large at
the end. In particular we have
$
 U_1>=(Y_0^2-1/2)_+ quad "if" quad
                 eta/2<=u<=2eta, quad d>=tau_- .
$
This dominates the inner test since
$log y+1/4<=y^2-1/2$ for $y>0$, by maximization.

On the selected inner part put $W=max(U_1,V_1)$,
and use $U_1$ elsewhere. There are no other
boundaries by pages five and eighteen. Thus $W$ is
continuous on the solutions of (6) with
$
  W>=1/4 quad "at physical lifts", quad
                  W<=n^(O_(A,B)(1/delta)) Y_0^2               quad (14)
$
above a distance cutoff $d>=n^(-C_2/delta)$,
with zero below. The lower bound is meant at
physical lifts of the original input. Indeed
$Y_0>=1$ there, and $U_1>=1$ at $u>=eta$.
As on page eighteen of the #pa, summing the upper
bound over signs costs only $n^(O_(A,B)(1/delta))$
at each position by threshold integration.

The weight is subharmonic along holomorphic disks
of solutions except for the cutoff in (13). On this
band the negative part of its Laplacian is at most
$
 C (log n) r_*^(-2) abs(dif t)^2
      bold(1)_(r_*<=abs(t)<=2r_*, Y_0>=e^(-1/4)) .          quad (15)
$

#pagebreak()
= Which sign choices are needed?

We use the ordinary Laplacian times area, with
$abs(dif t)^2$ denoting $abs(t')^2$ times area in
local coordinates. To verify (15), on the band
add a sufficiently large multiple of
$(log n) abs(t/r_*)^2$ to each entry of the maximum.
The entries become subharmonic by the second
derivative bound on the cutoff. Where
$Y_0<e^(-1/4)$ the inner term vanishes. This proves
the measure inequality also across ties.

Only polynomially many contact charts can occur
on (15) across the entire parameter polydisk.
There are polynomially many quartets and three
choices of $w$ for each. Consider the exterior signs
$s_l$ specified on page two. Retain the cycle edges
between consecutive positive nodes in the ordered
list, excluding edges meeting the active pairs.
There are at least $m-5$ retained. The product of
*any* omitted factors is at most $P$ on the band.
Indeed the modulus of each is at most
$max(1,abs(r_i/r_j))$ and total logarithmic variation
is $O(log n)$ by $d>=tau_-$ and the quartic degree.

Discard also the retained factors smaller than
$n^(-1)$. There are at most a fixed number of them
if $Y_0>=e^(-1/4)$, by the same bound for the other
factors. There are only polynomially many ways to
make these deletions. On the remaining edges the
product is at least $1/P$. Replacing the radicals
by their center values $s_l$ costs at most a fixed
factor. Indeed the change in each factor is
$O(P tau)$ from page six, with power independent
of $F$, so is at most $n^(-3)$ for our choice of $F$.
This uses the exterior lower bounds and the
polynomial bounds on $x,z$ in the chart.

#pagebreak()
= Counting the charts and isolating the roots

The remaining edges form a forest on the exterior
labels. Under independent choices of the signs $s_l$
their relative signs are independent. Thus the mean
square of the center product is bounded by
$2^(-m) P$ by the same threshold argument as on page
nineteen. At the center omit the two active levels
from the variation bound, using $1/P<=abs(L_l)<=P$
on the exterior. There are $2^(m-2)$ choices of signs.
Markov's inequality and the preceding page give the
polynomial count of needed charts.

It is useful to check isolation separately since
$W$ has lost subharmonicity. On an algebraic curve
of (6) at the original input, use its compact
normalization. If $U_1>0$ somewhere, the usual
maximum principle gives a contradiction. Indeed
$U_1$ is bounded and subharmonic and extends over
the finite omissions. Some ratio of the distance
squares varies since the node values recover the
monic quartic, so $d$ tends to zero somewhere.
There $U_1$ vanishes. Thus $U_1$ is identically
zero on any such curve.

No point on this curve can be in the region of
(13) on the agreeing lifts. Otherwise the local
equation $cal(R)(t)=0$ of page eight holds on
the curve. The coordinate $t$ must vary by uniqueness
of the transverse graph and this contradicts (12).
Here (12) was imposed on every exterior choice at
these quartets. It follows that along the curve $W$
itself is bounded and subharmonic by the other
gluing conditions. The same argument gives $W=0$.
Consequently all physical lifts are complex isolated.

#pagebreak()
= A parameter line

Take a generic center $b^0$ arbitrarily close to
the zero parameters of page four, using $b^0$ for
the whole list of changes. We may take the changes
arbitrarily small compared with $sigma$. For every
chart the lower bound (12) for $cal(R)$ persists
with a larger $P$ on $abs(t)<=r_* /2$, by continuity
and finiteness of the chart list. Indeed (12) applies
on any fixed sufficiently small inverse polynomial
disk. Choose all disk exponents including $F_*$
before the required smallness exponent in (4).

Vary the parameters along
$
               b^0+zeta v, quad abs(zeta)<=2 ,
$
where $v$ has coordinates bounded by $n^(-C_1)/4$.
Except at finitely many $zeta$ all lifts are simple,
finite and continue locally as a full list. This
is the good set from the #pa, since the columns for
$y_(l,plus.minus)$ on page four already span the
strength space. The good set is Zariski open and
the line starts in it. The trace $T(zeta)$ of $W$
on that list is bounded by (14) and the ordinary
degree bound.

On $abs(zeta)<=1$ off the exceptions, write
$Delta T>=-nu$ with the positive measure obtained
by summing (15) on the branches. We claim
$
          integral log frac(2,abs(zeta)) dif nu(zeta)<=P .    quad (16)
$
There is no charge for the chart weight $1/sigma$
in this bound. We prove it using the scalar
equation divided by $sigma$ before estimating
the size on the whole input disk.

#pagebreak()
= Changing the direction of integration

Fix a chart on page twenty. Write the analytic
function on the disks as $cal(R)(t,zeta)$.
By page eight its modulus is at most $P$. On
the part of the line being counted its zero set
contains the corresponding lifts, with at most
one point for each $(t,zeta)$ by uniqueness in
the chart. For fixed $t$ with $cal(R)(t,0)!=0$,
Jensen in $zeta$ on the disk of radius two gives
$
 sum_(abs(zeta)<=1, cal(R)(t,zeta)=0)
          log frac(2,abs(zeta))<= log frac(P,abs(cal(R)(t,0))) .
$
The omitted $t$ form a discrete set by (12).

Integrate over $r_*<=abs(t)<=2r_*$ with plane area.
On each regular branch over $zeta$, the left side
accounts for the needed integral with measure
$abs(dif t)^2$ by change of variables. Constant
$t$ branches have zero such measure. One may use
a countable decomposition into charts of injectivity
off the critical points, taking each branch point
of the original trace only where the input is good.

The integral on the right is at most $P r_*^2$.
Indeed use the lower bound at some point of
$abs(t)<=r_* /2$ from page twenty-two. On every
circle of integration the Poisson density from
this point is at least $1/3$, so the nonnegative
logarithm has mean at most $P$, as on page fourteen.
Now (15) and the polynomial chart count give (16).

For this step the smooth transition is helpful.
Using the logarithm in (13) places the entire error
in the area of the radial parameter, without a
derivative of the other radicals or a bound on the
number of zeros at fixed strengths.

#pagebreak()
= The corrected mean

On the open unit disk the trace satisfies
$
              T(0)<=av_(abs(zeta)=1) T(zeta)+P .              quad (17)
$
Indeed add to $T$ the function
$
         frac(1,2pi) integral log frac(abs(zeta-w),2)
                                                  dif nu(w).
$
It is nonpositive, and the sum is subharmonic away
from the finitely many exceptional inputs. There
the density in (15) is locally bounded, so the
potential is continuous at each good point by
local integrability of the logarithm. Across the
exceptions the sum extends subharmonically since
bounded above. Its value at zero differs from $T(0)$
by at most $P$ by (16). Apply circle submean at
radii tending to one and use the uniform upper bound
on $T$ and continuity at good boundary points.
The finite exceptions do not affect the limit
of the means of $T$.

Average (17) over independent uniform area choices
of the entries of $v$ in their centered disks.
Rotation of all entries by the same unit scalar
does not change the distribution. Thus we need
only the expectation of the trace on the product
of disks centered at $b^0$. Use Theorem 1 of the
#pa with the parameters $1+z_l$ and $y_(l,plus.minus)$.
There are $3m$ columns, each using at most two
radicals, with degrees bounded absolutely. There
is rank three by the independent individual changes
and Vandermonde, and the densities are at most $P$.
Although some columns have size proportional to
$sigma$, the area estimate does not use their
conditioning. Use the Borel majorant from (14) and
its pointwise sign sum to obtain
$
                       T(0)<=n^(O_(A,B)(1/delta)).
$

#pagebreak()
= Returning to the specified strengths

All selected physical lifts at the original data
are complex isolated by page twenty-one. For a
finite selection take disjoint neighborhoods and
use conservation of number at the generic centers
on page twenty-two. The trace is a sum of weights
that are at least $1/4$ at the chosen roots and
continuous on the solution family. Thus at sufficiently
close generic centers they are at least $1/8$ on
the lifts in the corresponding neighborhoods,
after shrinking those neighborhoods. The estimate
of page twenty-four proves (5), allowing at most
two heights for each monic position.

The graph estimate (12) and the choice of centers
can use an arbitrarily small neighborhood of the
given strengths. The mean in (17), in contrast,
uses disks of a prescribed inverse polynomial radius
in the coordinates on page four. This distinction
allows a uniform count even though some of the
physical critical points may be very poorly conditioned.

== Remaining conditions

The test on page three uses exact cancellation at
both active pairs for the cases requiring the exterior
moments. In (3) the odd Taylor coefficients through
degree eleven in (11) suffice. For (4) the whole
difference of two graph values can be used, at the
cost of a much smaller upper bound on $sigma$.
The analysis does not rule out high-order cancellations
for larger amplitudes when (3) fails.

The direction test (1) still permits arbitrary
charges and opposite signs on different pairs subject
to its inequalities. At a failing pair of levels with
at least one of $D_i,D_j$ nonzero, the internal even terms
enter the profile before the exterior sum in (8).
That case would require an additional comparison.
The extension below permits small errors and removes
some restrictions. No estimate for unrestricted
reflected data follows from this paper.

#pagebreak()
= One dominant pair at every scale

*Corollary.* Under the hypotheses of pages one and
two take $abs(D_s)=1$ on any one pair $s$ and
$
           abs(D_l)<=max(n^(-J) sigma^2,e^(-n^J)) quad (l!=s)
$
for a sufficiently large fixed $J$ depending only
on $A,B$. Use no other conditions from page three.
Then the conclusions on page three hold, at every
scale $0<sigma<=1$ and for either parity of $m$.

In proving this we give a more general extension.
Keep the same geometric and strength hypotheses.
Fix an additional exponent $I>=1$. Allow the
following alternatives on each complete quartet
in place of the tests of page three, with constants
in the conclusion now allowed to depend on $I$.
Choose $C_0$ as before and $J$ sufficiently large
after $A,B,C_0,I$.

+ One of $abs(D_i),abs(D_j)$ is at least $n^(-A)$
  and the other at most $n^(-J)$.
+ Both $abs(D_i),abs(D_j)$ are at most $e^(-n^J)$.
  Apply (3), (4) or the new test (18) below, with
  all choices of signs and $w$ as before. These
  tests use only $b_i,b_j$ on the active pairs.

The new test looks at low coefficients of the
profile itself. As with (3), there is no direct
smallness hypothesis on $sigma$. The proof of the
corollary will use it in combination with (4).
A small value of a first coefficient can force a
separated label for use with (4) and a nonvanishing
cubic term for use with (18).

#pagebreak()
= A normalized exclusion

Take $abs(D_i)>=n^(-A)$ and $abs(D_j)<=n^(-J)$,
interchanging labels if needed. Work throughout
the varying disks of page four. Drop the primes,
so $abs(D_i)>=n^(-A)/2$ and $abs(D_j)<=P n^(-C_1)$,
taking $J>C_1$. Also $abs(A_j)>=1/P$.

Consider an agreeing contact with $u<=2eta$ and
$tau/2<=d<=2tau$. As on page six we have
$tau/P<=abs(R_l)<=P tau$ on the two active pairs
and $abs(X)<=P eta$. On each of them write $K_l$
for the contribution of the pair to the first row
of (6). Choose $s_l^2=R_l$ with sign matching the
radicals and set $v_l=X/R_l$. By binomial expansion
$
 frac(s_l^3 K_l,2)=sigma D_l+3 A_l v_l
                       +O(P abs(v_l)^2).
$
The other pairs together cost at most $P(sigma+abs(X))$
in the two even rows by agreement. Invert the two
columns $(1,u_l)$ as on page twelve of the #pa to get
$
           abs(K_l)<=P (sigma+abs(X)), quad l=i,j .
$
Thus on pair $j$, absorbing the quadratic error by
$abs(v_j)<=P eta/tau$ and using $abs(X)<=P tau abs(v_j)$,
$
 abs(v_j)<=P sigma(n^(-C_1)+tau^(3/2)).
$
The same bound holds for $v_i$ by the distance
comparison. Inserting this in the expansion at $i$
contradicts the lower bound on $abs(D_i)$ for
sufficiently large $C_1,F,G$. All powers in $P$
are independent of these choices. We may therefore
use the boundary exclusion at $d=tau$ on this
quartet as in the second clause of page eighteen.

#pagebreak()
= Low even coefficients

In the second alternative on page twenty-six set
$D_i=D_j=0$ temporarily. Use the notation of (7)–(11)
and write
$
   F_j=[U^j] F(U,0,0), quad G=F_(Z_*)(0,0,0),
                      quad h_0=H_(0)(0), \
   L_1=L'(0)=3 A_i/c, quad L_2=L''(0), \
   K_0=K(0,0)=5 A_(i) (u_i-u_j/c^2) .
$
Indeed the odd part from a pair uses the difference
of $(1 minus.plus 2v)^(-1/2)$ whose first two terms are
$2v+5v^3$. Put
$
 E_4=F_4-frac(K_0 sigma^2 G^3,L_1^3)
                      -frac(L_2 G h_0^2,2 L_1^3).
$
The new test is
$
 max(abs(F_1),abs(F_2),abs(F_3),abs(frac(G h_0,L_1)),abs(E_4))
                                    >= e^(-n^I).              quad (18)
$
These are moduli of coefficients of $f$ of degrees
$2,4,6,5,8$ respectively. To check this, the
solutions on page ten have $[t^3]x=-a G/L_1$ and
$[t^3]z=-h_0/L_1$, with no terms of lower order.
There is no term of degree four in $z$, and
$
   [t^6]z=-frac(3K_0 a^2 G^2,L_1^3)
                         -frac(L_2 h_0^2,2 L_1^3).
$
Indeed $K_(1)(0,0)=3K_0$ in the first stationary
equation and $t^3 H_(0)(U)$ contributes only odd
degrees. Now $Z_*=t^2 z$, $B=O(t^10)$, so only
$F(U,0,0)$ and the linear term in $Z_*$ matter
through degree eight. Integrating $a^2$ in (8)
gives $sigma^2/3$, as required.

#pagebreak()
= Returning the small components

Condition (18) gives (12) immediately by Cauchy's
estimate. Thus each chart in the second alternative
on page twenty-six has the required bound for
$cal(R)$ after setting the two indicated $D$ entries
to zero. For (3), (4) use the original proof, noting
that $max_(l!=i,j) abs(D_l)=1$ still holds.

Restore the original entries. The chart disks,
the parameter bounds and the uniform upper estimate
for $cal(R)$ of page eight persist with this change.
Indeed the active even terms are still bounded by
$P sigma n^(-C_1)$ on the input polydisk, and the
odd terms at its center are unchanged. At the center
the change in $p$ due to restoration is at most
$P sigma e^(-n^J)$ on the chart disks. By contraction
and Cauchy estimates the critical graphs and their
values change by at most this bound with a possibly
larger polynomial on smaller disks. The resulting
change in $cal(R)$ is at most $P e^(-n^J)$ there.

Thus (12) for $cal(R)$ on the disk needed on page
twenty-two holds for the actual array once $J$
is sufficiently large. This comparison is local to
each quartet. Different choices of the two entries
to set to zero require no common modified array.
We use the common original array with its full set
of parameters in the Jensen argument. The proof of
pages eighteen to twenty-five now gives the extension.

As in (4) we fix the chart and collar exponents
before choosing the small error bound. In particular
the low coefficient argument requires no change in
the sizes of the parameter disks or in the scales
of the cutoffs.

#pagebreak()
= Proof for a single dominant pair

First assume $abs(D_l)<=e^(-n^J)$ for every $l!=s$.
Use the first alternative of page twenty-six at
each quartet containing $s$. Fix any chart at a
remaining quartet, so $s$ is exterior. Increase
$A$ at the outset to be at least two. Take $C_0$
as required in (4), then $I>C_0+3$ in (18).

Suppose (18) fails. All bounds in $P$ below are
independent of $J$. Since $F_1=-sum_(l!=i,j)
D_l lambda_l/s_l$ and $abs(D_s)=1$, we get
$
      abs(lambda_s)<=P e^(-n^I), quad
      abs(G)>=1/P, quad abs(h_0)<=P e^(-n^I).
$
Indeed $G=-sum_(l!=i,j) D_l mu_l/s_l$ and
$abs(mu_s)>=1/P$. We also have
$abs(F_4)<=P e^(-n^I)$ by the binomial formula.
On the other hand,
$
                 abs(K_0)>=1/P .
$
To see this, $c=w^2$ is positive real or has argument
$plus.minus 2pi/3$. The formula for $lambda_s$
makes $c$ within $P e^(-n^I)$ of the real number
$(u_s-u_j)/(u_s-u_i)$, so it is positive. Now
$
 frac(u_s-u_j,u_s-u_i)-frac(a_j,a_i)
     =-frac((a_j-a_i)(u_s+a_i a_j),a_(i) (u_s-u_i)) .
$
This separates $c$ from $a_j/a_i$ by an inverse
power. The formula for $K_0$ proves the claim.

Thus the smallness of $E_4$ forces
$sigma^2<=P e^(-n^I)$, giving the required small
amplitude in (4). It remains to verify the
moment margin there for this choice of chart.

#pagebreak()
= A separated level without a parity condition

Every exterior level other than $s$ satisfies
$
                     abs(lambda_l)>=1/P .
$
Indeed the numerator of $lambda_l$ over $L_l$
is the affine function
$
              1+(c-1) frac(u_l-u_i,u_j-u_i).
$
It is exponentially small at $u_s$ and one at
$u_i$, hence has slope bounded below in modulus
by an absolute constant. All the $u_l$ are separated
by an inverse power. This proves the bound and
shows that $lambda_s$ is separated from every
other $lambda_l$ by at least $1/P$.

With $sigma$ now small all $abs(A_l)$ are at
least $1/P$. Use page seventeen with $l_0=s$.
In that argument the interpolation product and
its coefficient sum cost at most $exp(O_(A,B)(n log n))$
by the degree and separation, so (4) holds as
$A>=2$ and $n$ is sufficiently large.
This settles each chart where (18) failed.
The extension therefore applies and proves the
corollary in this first case.

The argument uses the available leading even
coefficient when only one exterior pair is appreciable
in the normalized sum. For more general exterior data
its smallness can come from cancellation between
several labels. Then the conclusion about a single
$lambda_s$ need not follow.

#pagebreak()
= Errors proportional to the squared amplitude

It remains to allow the range
$
  e^(-n^J)<=n^(-J) sigma^2, quad
                  abs(D_l)<=n^(-J) sigma^2 quad (l!=s) .
$
The exponent for use in a uniform lower bound
cannot depend on $J$ in a way that enters the
choice of $J$ itself. We separate two cases.

First, if $sigma<=e^(-n^(J_0))$ for a sufficiently
large fixed $J_0$ depending only on $A,B$, take
$J_0$ for the error exponent on pages thirty and
thirty-one. The required $abs(D_l)<=e^(-n^(J_0))$
then holds. Take $J>J_0$ subsequently.

In the remaining case apply page twenty-seven
at all quartets containing $s$. For any other
quartet set $D_i=D_j=0$ as before. We claim the
maximum on the left of (18) is at least
$n^(-I') sigma^2$ for some fixed large $I'$ and
$J$ sufficiently large after $I'$. Indeed repeat
page thirty with $n^(-I') sigma^2$ in place of
$e^(-n^I)$ and error $n^(-J) sigma^2$ in the
other normalized components. Failure gives the same
conclusions, in particular
$
                     sigma^2<=P n^(-I') sigma^2 ,
$
with powers independent of $I',J$. This is impossible.

By $cal(R)=t^2 f'$ and Cauchy's estimate through
degree nine, the supremum needed on page twenty-two
is at least $sigma^2/P$ before restoring the two
small components. The bound on the change on page
twenty-nine is now $P n^(-J) sigma^2$, which can be
absorbed by taking $J$ sufficiently large after all
disk and collar choices. Since
$sigma>=e^(-n^(J_0))$, we obtain (12) for $cal(R)$.
This proves the full corollary by the same argument.
