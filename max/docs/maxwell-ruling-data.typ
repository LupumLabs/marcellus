#set document(title: "Radial tests and the normal coefficient on a Coulomb cone")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let ep = link("maxwell-euler-probes.typ")[differential tests]
#let ah = link("maxwell-active-height.typ")[cone estimate]
#let ng = link("maxwell-null-graph.typ")[null graph proof]
#let fp = link("maxwell-folded-priority.typ")[sign test]
#let ii = math.upright("i")
#let grad = math.nabla
#let wedge = $∧$
#let diag = math.op("diag")

= Data on each null ruling

One charge is distinguished. On the cone
where its squared distance vanishes,
project the other charges' field modulo
its column. This removes a possibly
singular term. It also loses one scalar
coefficient of the field.

We give two estimates to use together
on the exact cone.

+ On *every* ruling, even after removing
  one or two poles by differentiation,
  the projected field has a large Taylor
  coefficient through order $O(n)$.
  No tilt or clearance at the removed
  poles is needed.
+ Knowledge of the projection and its
  first angular derivative controls the
  variation of the lost scalar along the
  ruling, up to a fixed power of the radial
  parameter. This uses the ambient
  Laplace equation.

The first estimate uses the anchor and
at most one other summand. The potentially
exceptional summand has a slope near zero.
We separate its column from the anchor
even after the projection. In particular
the two estimates work with the same
radial variable. This is a paper argument.

#pagebreak()
= Setup

Use the site, charge and chart conventions
of pages two and three of the #ep with
$epsilon=0$. Thus the sites in the real unit
ball have inverse polynomial four-column
margins including infinity. The fixed list
$I$ contains the anchor $1$, with
$abs(q_l)<=abs(q_1)=1$, and omits $j$.
Put
$
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad
                     y_l=b_l/k_l quad(l!=1), \
 nu=nu(t)=(1-t^2,ii(1+t^2),2t), quad
                  z=y_j+y nu, quad abs(y),abs(t)<=n^B
$
in real orthonormal coordinates, $B>=1$
fixed. Use bilinear products and Hermitian
norms. For $u=z dot z$ write
$
 G_l=1-2 b_l dot z+k_l u, quad s_l=-log abs(G_l), \
 C_l=(z-u b_l,z times b_l), quad
                      H_I=sum_(l in I) frac(q_l C_l,v_l^3)
$
with $v_l^2=G_l!=0$ and $v_1=1$.
The square $G_j$ vanishes identically.
Use constants $C$ depending on the fixed
bounds, allowed to increase, and take $n$
sufficiently large.

On this cone $C_j=y B_j$, with
$
 B_j=(P nu,nu times b_j), quad
            P=1_(3 times 3)-2 b_j b_j^t/k_j .
$
Here $1_(3 times 3)$ is the identity.
Importantly $B_j$ depends only on $t$.

#pagebreak()
= Field and probes

Use the row
$
             L(a,b)=frac(1,2) (1,-ii,0) dot P a
$
so that $L B_j=1$. Define
$
          F=H_I wedge B_j, quad
                      lambda=frac(L H_I,y) .                 quad (1)
$
Use $lambda$ only for $y!=0$. Thus a small
$F$ gives a small remainder in
$H_I=lambda C_j+"remainder"$. Subscripts
on $F,H,lambda$ indicating a list change
only the retained terms.

Use the operators (4) of the #ep. Set
$a=5/2$ and put
$
                 E=(F,partial_t F), \
       E_k=(F wedge C_k,partial_t (F wedge C_k)).
$
Use the following tests with the indicated
sets of deleted labels. Include both orders
for distinct $i,k in I without {1}$.
$
   & emptyset && quad E, \
   & {i} && quad L_i (20,a) E, quad E_i , \
   & {i,k} && quad L_k (120,a+20) L_i (20,a) E, \
   & && quad L_i (24,a) E_k .                               quad (2)
$
All terms in $E$ at label $l$ have the
form of a polynomial in $y$ of degree at
most two times $G_l^(-5/2)$ on its branch.
In $E_k$ the corresponding degree bound
is three, and the term at $k$ vanishes.
Here $G_l$ and $C_l$ are affine in $y$.
The operators remove exactly the indicated
terms in the sense that the inputs may
omit all these labels before evaluation.

#pagebreak()
= Lower bound and variation

*Radial estimate.* Fix a center $(y_0,t)$
and take any permitted deletion set $S$
of size at most two, with
$
    s_i>=K/5 quad(i in S), quad K=n^(0.002).
$
Require $G_l!=0$ on $I without S$. There
is no condition on the signs. Let $D_S$
be the operator in (2) for $S$ with only
differentiations, in either order. Use
the identity for the empty set and omit
the terms of $S$ before applying it. Then
$
     max_(0<=m<=C n) norm([w^m] (D_S F)(y_0+w,t))
                          >=exp(-C n ell),                  quad (3)
$
where $ell=log(n+2)$. This holds at the
vertex too. In particular on a disk of
radius $e^(-f)$, $f>=ell$, where the
remaining terms are holomorphic, the
supremum is at least $exp(-C n f)$.

*Variation estimate.* Suppose instead
$abs(y_0)>=n^(-B)$, $r=e^(-f)$ with
$f>=K$, and all retained terms regular
on the closed disk of radius $r$. Use
(1) for just those terms. With suprema on
concentric disks in the $y$ coordinate,
$
   sup_(r/2) abs(y partial_y lambda+3 lambda/2)
                   <=e^(C f) sup_r norm(E) .                quad (4)
$
This estimate allows $u=0$ even at the
center. It needs no anchor on the list.

We prove (3) on pages five through ten,
then derive (4) by a scalar identity.

#pagebreak()
= Nearly constant squares

For $l!=1,j$ let $d_l=y_j-y_l$. We use
$
                  G_l=k_l (norm(d_l)^2+2 y d_l dot nu).
$
The real lengths of $y_j,d_l$ are between
$n^(-C)$ and $n^C$. Moreover the angle
between any two distinct members of the
list $y_j,(d_l)_(l!=1,j)$ has sine at least
$n^(-C)$. For two $d$ vectors use the four
site columns at $1,j$ and the two labels.
Translate by $-p_1$, an invertible row
operation on the five entries with bounded
inverse. Removing the anchor in the first
coordinate gives independence with polynomial
margin of the three columns $(b_i,k_i)$.
Divide each by $k_i$ to get $(y_i,1)$
and subtract the column at $j$. With
infinity use $(0,1)$ for the extra column
after removing the anchor. This gives the
same conclusion for $y_j$ and a $d$ vector.

For every undeleted term define
$
        alpha_l=frac(partial_y G_l,G_l)(y_0,t),
                                    quad alpha_1=0 .
$
For a sufficiently large constant $C_1$,
at most one nonanchor has
$abs(alpha_l)<n^(-C_1)$. In fact its real
$d_l$ then points close to the normal to
the plane of $nu$, since the real and
imaginary parts of $nu$ are orthogonal of
equal length at least one. Use
$abs(G_l)<=n^C$ and the angle bounds.
For this label $G_l$ also has modulus
at least $n^(-C)$ by the constant term.

#pagebreak()
= The exceptional block

Use the anchor and any one such nearly
constant square, indexed by $o$ when
present. In their summands freeze
$v_l^(-3)$ at the center. The resulting
field modulo $B_j$ is the affine polynomial
$
             P_0 (y)=(q_1 C_1 (y)+c_o C_o (y)) wedge B_j,
                quad c_o=frac(q_o,v_o^3)(y_0,t).             quad (5)
$
Omit the second term if absent. The
coefficient norm of $P_0$ is at least
$n^(-C)$, uniformly in $c_o$. Here and
below use the maximum modulus of the
coefficients.

It suffices to evaluate at $y=0$. The
second three entries of the columns
$C_1 (0),C_o (0),B_j$ before taking the
wedge are
$
                 0, quad y_j times b_o, quad nu times b_j .
$
The last has norm at least $n^(-C)$.
Taking its dot product with $nu$ gives
zero, whereas
$
                  abs(nu dot (y_j times b_o))>=n^(-C).
$
Indeed $y_j times b_o=-k_o y_j times d_o$
is a real vector of length at least
$n^(-C)$ orthogonal to $d_o$. It has
projection of comparable length on the
plane of $nu$ by page five. Since the first
three entries of $C_1 (0)$ are $y_j$, the
columns are independent with polynomial
margin. This proves the claim by taking
distance to the span of $B_j$.

#pagebreak()
= Action on polynomials

For every deleted $i$, the slope
$partial_y G_i$ has modulus at least
$n^(-C)$ by the constant term and the
deletion hypothesis. Each factor
$
                 G_i partial_y+(d-l)(partial_y G_i)
$
of (4) of the #ep preserves affine
polynomials. In their monomial basis
it is triangular with diagonal
$
           (p+d-l) partial_y G_i quad (p=0,1)
$
for a nonintegral half integer $d$.
Its inverse costs at most $n^C$. Hence
the coefficients of $D_S P_0$ in $w=y-y_0$
have maximum modulus at least $n^(-C)$.
Translation by $y_0$ in either direction
only costs a polynomial.

Write $r_0$ for the order of $D_S$, so
$r_0<=140$, and put
$
             h=1+r_0, quad d=3/2+r_0 .
$
In the Taylor variable $w$ each term of
$D_S F$ is of the form
$
                 P_l (w)(1+alpha_l w)^(-d),
                              quad deg P_l<=h ,              quad (6)
$
with the analytic power taking value one
at zero. Indeed product differentiation
raises the denominator exponent by one
per factor. Each affine $G_i$ multiplying
a derivative allows an increase of at
most one in the numerator degree.
We now extract the low coefficients of
just the block in (5) from this sum.

#pagebreak()
= Polynomial tests of the coefficients

Write $[x]_k=x(x-1)...(x-k+1)$ with
$[x]_0=1$. For each coordinate, define
a linear functional on polynomials by
$
 cal(L)(X^m)=frac([m+d-1]_h,binom(-d,m))
                     [w^m] (D_S F) .                         quad (7)
$
All scalar multipliers through $m<=C n$
and their reciprocals cost $exp(C' n)$
by the product formulas, since $d$ is
a fixed nonintegral half integer. Use
$D=X partial_X$. The contribution from
$[w^k]P_l$ in (6) to $cal(L)(R)$ is that
coefficient times
$
  (-1)^k (partial_X^k ([D+d-1-k]_(h-k) R))(alpha_l).           quad (8)
$
Indeed on $X^m$, for $m>=k$, the binomial
ratio in (7) from order $m-k$ is
$
                    frac((-1)^k [m]_k,[m+d-1]_k).
$
For $m<k$ both contributions vanish.
Thus (8) only uses derivatives through
order $h$ at the indicated slope.

Fix $C_1$ as on page five. For a large
$C_2>C_1$ take the exceptional nonanchor
into (5) only if $abs(alpha_o)<n^(-C_2)$.
In that case all other nonanchor slopes
have modulus at least $n^(-C_1)$. Otherwise
use just the anchor and the uniform lower
bound $n^(-C_2)$ outside the block.

#pagebreak()
= Extracting the block

For the undeleted labels outside the
chosen block put
$
    Q(X)=product_l (1-X/alpha_l)^(h+1), quad
            R_p=Q(X) [X^p/Q(X)]_(<=h) quad (p=0,1).
$
Here the brackets with an inequality
mean Taylor truncation at zero. These
polynomials have degree at most $C n$
and sum of coefficient moduli at most
$exp(C n ell)$. Indeed all inverse
slopes used have polynomial bounds,
and only bounded order in the inverse
product at zero is needed.

By (8) applied to $R_p$ we kill all
terms outside the block, however large
their coefficients. Also $R_p-X^p$
vanishes to order at least $h+1$ at
zero, so the anchor gives its exact
contribution for $X^p$. If $o$ is used,
every derivative through order $h$ of
this difference at $alpha_o$ is bounded
by
$
                       n^C abs(alpha_o).                    quad (9)
$
Here $C$ may depend on $C_1$ and is
independent of $C_2$ for all sufficiently
large $C_2$. Indeed on $abs(X)<=n^(-C_1-2)$
the product and reciprocal are bounded
by a constant by their factors, hence so
are $R_p$ by Cauchy for the truncation.
Rescale this disk to unit size and use
the vanishing at zero.

All coefficients of $P_o$ are polynomially
bounded independently of $C_2$ since its
square and inverse have polynomial bounds
at the center. Thus (9) in (8) costs just
$n^C abs(alpha_o)$.

#pagebreak()
= Completing the extraction

For $X^p$ the contribution of $o$ can
now be evaluated with its root factor
frozen as in (5), again up to
$n^C abs(alpha_o)$. Indeed in the input
the power series of $(1+alpha_o w)^(-3/2)$
differs from one by terms of this size
through order $p+r_0$. All operator
coefficients through this bounded order
cost at most $n^C$.

For $p=0,1$, it follows that
$
 cal(L)(R_p)=frac([p+d-1]_h,binom(-d,p))
                [w^p] (D_S P_0)(y_0+w)
                   + O(n^C abs(alpha_o)) .                 quad (10)
$
Take the last error to be zero if $o$
is absent. Choose $C_2$ large enough
using these polynomial constants. By
page seven at least one left side in
one coordinate has modulus at least
$n^(-C)$, since the two fixed scalar
multipliers are nonzero. Expanding that
functional by (7) proves (3).

In particular, (3) does not need any
separation of the slopes omitted in the
polynomial test. It uses (5) at the
vertex of the ruling as a coefficient
identity. No analytic path to that vertex
is required.

One may choose $S$ to be exactly the
labels of depth at least $K/2$ in $I$.
Then on the disk of depth $f=n^(0.008)$
all remaining powers are holomorphic.
The $F$ component of (2) gives
$
             log sup norm(D_S F)>=-C n^(1.008) .             quad (11)
$

#pagebreak()
= Coordinates off the cone

For (4) let $e=(1,-ii,0)$ and use
three complex coordinates
$
               z=y_j+y nu(t)+frac(x,4y)e ,
                 quad x=(z-y_j) dot (z-y_j) .
$
The last identity follows from
$e dot nu=2$, since $e,nu$ are null.
We work locally with $y!=0$. In the
order $x,y,t$ the bilinear metric and
its inverse are
$
 mat(0, 1/(2y), 0;
     1/(2y), -x/y^2, 0;
     0,0,4 y^2), quad
 mat(4x,2y,0;
     2y,0,0;
     0,0,1/(4 y^2)).
$
Indeed $nu'$ is orthogonal to both
$nu$ and $e$ and has square four.
The first determinant is $-1$, so
the Jacobian determinant is constant
locally. The ambient Laplacian is
therefore
$
      4 x partial_x^2 +4 y partial_x partial_y
               +6 partial_x+frac(1,4 y^2) partial_t^2 .      quad (12)
$
This follows by taking the divergence
with the inverse metric, or just by
the chain rule.

Put $V=sum_(l in I) q_l/v_l$, using here
whatever terms are retained in (4).
It is harmonic locally off as well as
on the cone since each nonconstant term
is a multiple of an inverse distance.
The same applies to either determination
of $1/sqrt(u)$ at $u!=0$.

#pagebreak()
= Restoring the scalar potential

Fix a point with $x=0$ and $u!=0$.
Through this calculation a bound $P_0$
denotes $n^C (1+1/abs(u))^C$ at this point.
Use the ambient gradient. Put
$
        J=2 z z^t-u 1_(3 times 3), quad
                  D=grad V+V z/u .
$
The first three entries of $H_I$ equal
$J D$, by direct substitution as in the
#ng. Also $J^2=u^2 1_(3 times 3)$. At
$x=0$ the first three entries of $C_j$
are $J(-k_j (z-y_j))$ by the same identity
with the potential contribution $G_j=0$.
Thus on the cone near this point,
$
          D=-k_j lambda (z-y_j)+W,                           quad (13) \
 norm(W)+norm(partial_y W)+norm(partial_t W)
    <=P_0 (norm(F)+norm(partial_y F)+norm(partial_t F)) .
$
Indeed $W$ is $J/u^2$ applied to the
first three entries of $H_I-lambda C_j$.
The latter vector in six entries is
obtained by contracting $F$ with $L$
in its second slot. Differentiate this
expression on the cone and use the chart
bounds. There is no separate cost for
the inverse roots in (13).

Choose a constant $a_*$ equal to the
value of $sqrt(u) V$ at the point and set
$
                U=V-frac(a_*,sqrt(u)).
$
The function $U$ is harmonic and vanishes
at the point. We have $grad U=D-U z/u$
throughout a neighborhood.

#pagebreak()
= A transport identity

Restrict now to $x=0$. From (13) and
$(z-y_j) dot dif z=dif x/2$ we have
$
 U_x=-frac(k_j,2) lambda+(W-U z/u) dot z_x, \
 U_t=(W-U z/u) dot z_t, quad U_y=(W-U z/u) dot z_y .
$
Take one $y$ derivative in the first
and one $t$ derivative in the second.
At the chosen point, using $U=0$ and
the bounds for the two tangent derivatives
from this display, we get
$
 abs(U_x+k_j lambda/2)
  + abs(U_(x y)+k_j (partial_y lambda)/2) + abs(U_(t t)) \
    <= P_0 (norm(F)+norm(partial_y F)+norm(partial_t F)).
$
We need no information about $U_(x x)$,
since it drops out at $x=0$ in (12). Thus
$
 abs(y partial_y lambda+3 lambda/2)
          <=P_0 (norm(E)+norm(partial_y F)) .               quad (14)
$
All derivatives here fix the other two
coordinates. The choice of $a_*$ was made
for evaluation at a single point and was
held constant in differentiating.

For (4) take a circle about $y_0$ of
radius between $r/2$ and $3r/4$, on which
$abs(u)>=r n^(-C)$. This is possible since
$u=norm(y_j)^2+2y y_j dot nu$ is affine with
constant term at least $1/4$. If its slope
is small enough it stays away from zero,
otherwise avoid the root by $r/20$.
Cauchy for $partial_y F$ and (14) bound the
left side there. Apply the maximum principle
inside to conclude (4).

#pagebreak()
= Applying the deletion comparisons

We record the precise use of the #ep
for (2). Keep the ranges, scores (6)
and (7) and hypotheses (8) there. Use
maximum norm on the test vectors.
Then (9), (10) and (11) there hold
unchanged for (2), using just
$
                   norm(F)<=exp(-n^(1.015))
$
at the center for the last conclusion.
One may decrease the constant $gamma$
to $10^(-10) ell^(-4)$. In their joint
estimate replace $F$ in (19) and in
the raw score by $E$. One may weaken
the exponent $1.015$ in the size bound
of (19) to $1.012$.

Here are the changes to the proof.
All the operator comparisons between
orders on a single entry still apply
with $a=5/2$. For the comparisons involving
wedges one uses the matrix
$
 (P_1,P_2) mapsto
    (P_1 wedge C_k,P_2 wedge C_k+P_1 wedge partial_t C_k)
$
in place of the wedge alone. Each entry
has degree at most one in $y$ and
polynomial cost in the chart. Thus both
the right division on page ten and
the insertion on page twelve hold with
the same orders. In particular the
denominator exponents at the first pole
in the double tests are the same for
both entries of $E$.
For inversion on pages fourteen to
sixteen take the first entry, using
$a=5/2$ in (17) there. A half integer
still gives the multiplier lower bound.

#pagebreak()
= The radial launch value

In estimating the recovered coefficient
of the $i$ term use
$
           C_i wedge B_j quad "or" quad
                              C_i wedge B_j wedge C_k .
$
Since $C_j=y B_j$ and $abs(y)<=n^B$,
the same independence proof works when
the indicated squares besides $G_j$ are
small. At $y=0$ those hypotheses on the
other squares cannot hold. This gives
the strength implication.

The joint comparison uses the upper
bound $exp(C n^(0.95))$ on $E$ whenever
the square roots have the clearance in
(19) of that proof, on the same slightly
smaller chart. This follows directly
from (1), (2). The weaker exponent still
exceeds $1.01$ and gives the required
upper endpoint bound on page eighteen
there. The error terms absorbed into
$gamma Lambda$ on pages six to twenty
there are a factor $O(n^(-c))$ smaller
than $Lambda$ for some fixed $c>0$,
except for the displayed terms with
fixed multiples of $gamma$ itself.
Thus the indicated decrease in $gamma$
is permitted.

In this setting write $V_*$ for (20)
of that proof with the new tests and
raw score. By (11) here, with $S$ as
on page ten, everywhere in the chart
$
               V_*>=10^(-5) T, quad T=n^(1.01) .             quad (15)
$
Indeed the bonus at $n^(0.008)$ is
$0.002 Lambda log n$, with
$Lambda=T/(100 ell)$. The losses in
(11), the derivative normalization and
the additive weight are $o(T)$.
Thus one fixed chart direction works
throughout. In particular, the constant
cutoff in that joint estimate is inactive.
