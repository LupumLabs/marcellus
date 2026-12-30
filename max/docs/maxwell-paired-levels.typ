#set document(title: "Paired levels in reflected Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let lc = math.op("coeff")
#let pr = math.op("pr")
#let sgn = math.op("sgn")

= Pairing the levels of a reflected array

Consider signed Coulomb charges on the parabola
$(T,T^2,0)$ with parameters $T=plus.minus a_l$,
$0<a_1<...<a_m<=1$. Write
$
       u_l=a_l^2, quad A_l=a_l b_l, \
       q_(l,plus.minus)=plus.minus b_l+sigma D_l,
       quad max_l abs(D_l)=1, quad 0<sigma<=1.
$
A level $u_l$ thus represents two sites. Count
physical equilibria off the site plane, taking all
distances positive. Set $n=2m$.

We treat an extra cancellation in the method of
#pp. At a contact of two levels the exterior
moments can *all* vanish. For small $sigma$ this
forces an involution pairing the levels. The same
involution can account for contacts at arbitrarily
many of these pairs. We give a uniform estimate
in that case, even when perturbations of the
strengths only affect the critical value to third
order. In particular we allow the following family.

Take any two distinct levels $s,h$, set
$abs(D_s)=1$, $abs(D_h)>=n^(-A)$, and set the
remaining $D_l$ to zero. Assume inverse polynomial
bounds on the node gaps, absolute strengths, and
absolute sums of four distinct nodes except for
two complete levels. Normalize the largest absolute strength to at most
one as on page two. We prove a polynomial count
uniform in $sigma$, with no parity condition on
$m$. We will also allow small errors on the
remaining levels.

The proofs here are on paper. We use the scalar
Jensen estimate in #pp and a calculation on a
line of quadratic polynomials with many independent
radical signs.

#pagebreak()
= Data and tests

Use the geometry of page two of #pp, with fixed
$A,B>=1$ and $n$ sufficiently large. Thus signed
node gaps are at least $n^(-A)$ and
$n^(-A)<=abs(q_(l,plus.minus))<=1$.
At each four distinct nodes $I$ with sum at most
$n^(-B)$ in modulus require two complete levels
or the angular alternative
$
  min_(epsilon in {plus.minus 1}^I)
      abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
If needed take $C h_0 log n<=delta<=1$ where
$h_0$ is the largest gap of the ordered $arccos T$
including $0,pi$. Otherwise take $delta=1$.
The constant $C$ will be sufficiently large.

For now take $sigma<=exp(-n^(C_0))$. Then
$abs(A_l)>=1/P$ where $P$ denotes changing
polynomial bounds in $n$. For each two levels
$i<j$ take every choice
$
   w^3=-A_j/A_i, quad c=w^2, quad
   s_l^2=L_l=(u_l-u_i)(u_l-u_j) quad (l!=i,j).
$
For the exterior labels $l!=i,j$ put
$
 alpha_l=frac(u_l-u_i,u_j-u_i), quad
 lambda_l=frac(1+(c-1)alpha_l,L_l), \
 H_(0)(U)=2 sum_l frac(A_l,s_l^3)(1+lambda_l U)^(-3/2), \
 F_(0)(U)=2 sum_l frac(D_l,s_l)(1+lambda_l U)^(-1/2).
$
The sums here are exterior, with powers one at
zero. Set $L_*=3A_i/c$ and
$
          J_0=2(D_i+D_j/w), quad
          J(U)=F_(0)(U)+frac(D_j,Upsilon) U H_(0)(U),
               quad Upsilon=w^3 L_* .
$

#pagebreak()
= A common involution

Fix $k>=0$ and omit at most $k$ levels from testing.
For all remaining $i,j$ and each choice on page two
require one of the following.

+ *First coefficients.*
  $
       max(abs(J_0),abs([U] J),abs([U^2] J))
                                      >=exp(-n^A).
  $
+ *Exterior moments.* We have
  $
        max(abs(D_i),abs(D_j))<=exp(-n^(C_0)), \
        max_(0<=a<=n) abs([U^a] H_0)>=exp(-n^(C_1)).
  $
+ *Matching.* The moment maximum just displayed is
  smaller than $exp(-n^(C_1))$. Pair $i$ with $j$.
  On the exterior pair each label with its nearest
  neighbor in $lambda$ value, using complex distance.
  The resulting pairing must be the same for all
  uses of this third test, including the omitted
  levels among the exterior labels.

We will prove that in the last case the matching
is unambiguous and comes to high accuracy from
a real projective involution. No separate test
on the $D_l$ is needed in this case.

*Theorem.* For suitable fixed large $C,C_1,C_0$
depending only on $A,B,k$, in this order, all
physical equilibria off the plane are complex
isolated on their positive lifts. Their number
including complex local multiplicities is at most
$
                       n^(O_(A,B,k)(1/delta)).                quad (1)
$
The constants in $P$ may depend on $A,B,k$.
The geometric choices and polynomial scales in
the proof can all be fixed before $C_1,C_0$.

#pagebreak()
= Consequences

*Two levels.* Retain the geometric and strength
hypotheses of page two. Allow any $0<sigma<=1$.
For any two distinct levels $s,h$ take
$
 abs(D_s)=1, quad abs(D_h)>=n^(-A), quad
 abs(D_l)<=n^(-J_*)sigma^2 quad (l!=s,h)
$
with $J_*$ sufficiently large depending on $A,B$.
Then (1) holds with $k=2$, with isolation as above,
without the tests of page three. We prove this
after the theorem.

*Many matched levels.* Write $m=2p$. Choose $p$
levels $u$ in $[1/4,3/8]$ and include their partners
$1-u$. Take $A_l=1/8$ on the first set and
$A_l=-1/8$ on the second. On the first set choose
independent uniform $d_l in [1/2,1]$, dividing by
their common maximum to give $D_l$. Take the
opposite $D$ on each partner.

The levels can be chosen with all signed node gaps
and absolute sums in the example of page one at
least $n^(-10)$. Indeed sample each $u$ uniformly
and independently. Conditional on all but one
variable, any nontrivial gap or sum can be tested
using a variable with nonzero coefficient on at
least one of $sqrt(u),sqrt(1-u)$. Its derivative
in modulus is bounded below on the stated interval,
also for either relative sign when both occur.
A union bound gives the claim. This allows $delta=1$.

For this geometry and sufficiently small $sigma$
as in the theorem, the tests hold with probability
tending to one over the choices of the $d_l$.
Moreover every matched pair of levels uses the
third test for some choices. Take for instance
$A=B=12$ and $k=0$.

#pagebreak()
= Checking the many-level example

The strengths have the required bounds. For two
levels in distinct pairs, $J_0$ before normalization
is a linear combination of two independent continuous
variables with coefficients of modulus two. The
chance of falling below $exp(-n^A)$ in modulus
is $O(exp(-n^A))$. Normalization cannot decrease it
in modulus. This test is independent of the exterior
signs.

At a matched pair $i,j$ we have $w^3=1$ and
$D_j=-D_i$. For $w!=1$ the same test succeeds
automatically. For $w=1$ we have
$lambda_l=1/L_l$, and the labels of every exterior
pair have equal $L_l$. The two equal slopes have
no third companion, by the quadratic formula.

If the radical signs agree in each exterior pair,
$H_0=F_0=0$ identically. The third test is used
and returns precisely the indicated pairing.
If instead one exterior pair has opposite signs,
its contribution to $[U] J$ before normalization
has a coefficient of the corresponding $d_l$ of
modulus $2/abs(s_l)^3$. This is bounded below,
and no other term involves that variable. A union
bound, even over $O(n^2 2^m)$ sign choices, proves
the assertion.

In this example the line of polynomials at the
matching is given by the equality of the two
values in every pair. In the spatial notation
of #pp this is the line $X=0,Y=1$ in the space
of monic coefficients. The base odd potential
and its first derivatives vanish on the line
with agreeing signs. The derivative of the
potential in $sigma$ also vanishes there.


#pagebreak()
= Reduction to functions on small disks

We spell out the changes to the argument of #pp.
Use monic coefficients $X,Y,D$ and put
$
 Q(T)=T^4+(1-2Y) T^2-2X T+D, \
 R_l=u_l^2+(1-2Y)u_l+D, quad r_T^2=Q(T)!=0.
$
For variable strengths $q'_T$ the system is
$
             sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .             quad (2)
$
It gives the stationary points of $V=sum_T q'_T/r_T$.
In actual space $D=X^2+Y^2+Z^2$, so there are at most
two heights, and the change is regular off the plane.

Group the levels according to the matching of the
third test, or singly if unused. Denote the group of
$l$ by $p(l)$. Take independent parameters $z_p,y_T$
in complex disks of a fixed small inverse polynomial
radius about zero and put
$
        q'_T=(1+z_(p(l))) q_T+sigma b y_T,
                 quad T=plus.minus a_l .                     quad (3)
$
We can use any fixed $0<b<=1$, chosen later.
Each column for a group uses at most four radicals.
The individual columns ensure rank three everywhere
by Vandermonde, however small $sigma b$ is.

Write $S=max(1,abs(X),abs(Y),abs(D))$,
$u=abs(X)/S$, $d=min_T abs(Q(T))/S$. By pages
five and six of #pp, near $d=0$ there is a unique
quartet with moduli $abs(Q(T))$ comparable to $d$
up to $P$, and $S<=P$. The other moduli are at
least $1/P$. At sufficiently small $u,d$ the quartet
consists of two complete levels. Physical lifts have
$d>=1/P$.

#pagebreak()
= Omitting a fixed number of levels

Take $tau=n^(-F)$, $tau_-=n^(-F')$ and $eta=n^(-G)$
as on page five of #pp. Choose their exponents
sufficiently large in this order. In the inner
region $u<=eta$, $d>=tau_-$ require agreeing
radicals as there. Use
$
 Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2),
    quad R=(product_T abs(Q(T)))^(1/n)
$
on the cycle of increasing parameters. If $E$ is
the set of omitted levels, replace $Y_0$ in the
*inner* test by
$
          Y_*=n^M Y_0 product_(l in E)
                                abs(Q(a_l)/R)^4.
$
Here $M$ is fixed large before $F$. We have $Y_*>=1$
at physical lifts since $Y_0>=1$, $R<=O(S)$ and
$d>=1/P$. Above $d=tau_- /2$ on (2) the multiplier
of $Y_0$ is bounded by $P$. Indeed on a small quartet
$R/S>=d^(4/n)/P$ and otherwise $d>=1/P$.
In particular the bounds for this multiplier can
be fixed independently of $F,F'$ by taking $n$
sufficiently large after these exponents.

When the quartet contains a level of $E$ we get
on $tau/2<=d<=2tau$
$
                     Y_*<=P d^2
$
by $Y_0<=P d^(-2)$ on page fifteen of the #pa.
Thus use $(log Y_*+1/4)_+$ above $d=tau$ there,
zero below. There is no gluing error at this
cutoff. On all other quartets we use a smooth
cutoff and will estimate its error.

#pagebreak()
= The charts that remain

For a complete quartet $i,j$ outside $E$ take the
choice $w,(s_l)$ on page two and write
$
   R_i=t^2, quad R_j=t^2 (c+z), quad X=t^2 x, \
           U=t^2, quad Z_*=t^2 z.
$
The letter $z$ without a subscript denotes a
transverse variable. With $alpha_i=0,alpha_j=1$
we have
$
    R_l=rho_(l)(U)+alpha_l Z_*, quad
    rho_(l)(U)=L_l+(1+(c-1)alpha_l) U,                          quad (4)
$
using $L_i=L_j=0$. The radicals at $i,j$ are
$t$ times the roots of $1 minus.plus 2a_i x$
and $c+z minus.plus 2a_j x$ with values $1,w$
at the center. At other labels take both signs
from $s_l$.

Pages six and seven of #pp apply also at nonzero
$D_i,D_j$ since the active even charges are now
smaller than every fixed inverse polynomial.
Every agreeing lift with $u<=2eta$ and
$tau_- /2<=d<=2tau$ lies on a small stationary
graph for $p=t V$ in $x,z$ in one of the charts.
Indeed $x$ is small by the scale choice, and the
odd row of (2) picks a small neighborhood of
one of the three roots $w$ as there.

For $sigma=0$ at the central parameters, the
Hessian in $x,z$ at the origin is
$
                     mat(0,L_*;L_*,0).
$
Its inverse norm is at most $P$. Thus $p_x=p_z=0$
give unique small $x(t),z(t)$ on a disk of radius
$1/P$, holomorphic also in the parameters and in
small $sigma$, by the same contraction proof.
Write $p_(*)(t)$ for the stationary value.

#pagebreak()
= What the disk estimates must give

In each chart choose a scalar $theta>0$ fixed
throughout the input disks. We need the following
for the holomorphic function
$
        cal(R)(t)=frac(t p'_(*)(t)-p_(*)(t),sigma theta).
$
On the input disks we require an upper bound
$P$ for its modulus on $abs(t)<=4r_*$, where
$r_*=n^(-F_*)$ is chosen as on page eighteen of
#pp between the two collar scales. At the central
strengths we require
$
            sup_(abs(t)<=r_* /2) abs(cal(R)(t))
                                          >=exp(-P).          quad (5)
$
The exponents in these requirements are fixed
independently of $b$ and of the actual $sigma$.
The function vanishes at the lifts of (2) since
$V=p/t$. We explain the use of the estimates before
proving them.

Take the last inner test (13) of #pp with $Y_*$
and the corresponding cutoff in $t$. With a large
fixed multiple of $log n$ it vanishes near
$d=tau_-$. On $d>=2tau$ use the unmodified
$(log Y_*+1/4)_+$. This glues with both choices
below $2tau$, and agreement has no boundary because
$eta/tau_-$ is sufficiently small.

Use the outer test on pages fifteen through
seventeen of the #pa. Increase its polynomial
multiplier before choosing the angular degree so
that it dominates the inner test at $u=eta$.
Indeed $Y_*<=P Y_0$ where used and one may
dominate $(P^2 Y_0^2-1/2)_+$ by that choice.
Take the maximum of the tests in the inner region
with the specified agreement, using only the outer
test elsewhere.

#pagebreak()
= The count from the disk estimates

Here are details on applying pages nineteen through
twenty-five of #pp. The combined weight is bounded
by $n^(O(1/delta))Y_0^2$ above a cutoff
$d>=n^(-C_2/delta)$ and zero below, with the same
pointwise sign sum bound as there. It is at least
$1/4$ at physical lifts. The logarithm of the
extra multiplier is harmonic along solution disks.
Thus the negative Laplacian error is bounded by
a fixed multiple of
$
    (log n) r_*^(-2) abs(dif t)^2
$
on $r_*<=abs(t)<=2r_*$ where $Y_0>=1/P$.
There are still only polynomially many contributing
charts across all input disks. In the forest proof
on pages twenty and twenty-one there, this threshold
changes the fixed number of small edge factors
discarded and the polynomial in Markov's inequality.

At the original input (5) gives isolation wherever
the smooth transition is used, since a curve on a
small stationary graph would imply identical
vanishing. The compact normalization argument then
applies elsewhere. Take generic centers arbitrarily
near the input so all the lower bounds persist.
On parameter lines through such a center Jensen
in the line variable at fixed $t$, followed by
integration over the annulus in $t$, costs $P$ per
chart by (5) and the upper bound. Thus the corrected
circle submean holds as on pages twenty-two through
twenty-four there. Scalar division by $theta$ does
not change any zero set.

Finally average (3) using the #pa with parameters
$1+z_p,y_T$, whose densities cost $P$. The rank
and column bounds on page six suffice, with a
good Zariski open set by surjectivity onto the
strengths. Conservation of number gives (1).

#pagebreak()
= Ordinary charts

Take $theta=1$ in the first two tests on page
three. We always have the required upper bound.
At $sigma=0$ in (3) the potential is odd in $X$
on the agreeing branches, and the stationary graph
has $x=0$, $p_*=0$. Analyticity in $sigma$ on an
inverse polynomial disk proves the bound by Cauchy
estimates, also for the $t$ derivative.

To check the first test at the central input write
$x=0,z=z(t)$ on the stationary graph at $sigma=0$.
The remaining transverse equation gives
$
 0=2(A_i+A_(j)(c+z)^(-3/2))
        + t^3 H_(0)(U)+O(t^5 z) .
$
Here $z=O(t^3)$ and the power uses $w$. Hence
$
            z(t)=-frac(t^3,L_*) H_(0)(U)+O(t^6).
$
By stationarity, differentiating $p_*$ in $sigma$
amounts to differentiating just the strengths.
Its derivative at zero is
$
 2(D_i+D_(j)(c+z)^(-1/2))+ t F_(0)(U)+O(t^3 z).
$
Its coefficients of orders $0,3,5$ are exactly
the three tested on page three. The operator
$t partial_t-1$ keeps them with factors $-1,2,4$.
The analytic error after dividing out $sigma$ is
$O(P sigma)$. Thus (5) follows by Cauchy's estimate.

In the second test first set $D_i=D_j=0$.
Apply the proof of (4) in #pp, pages fifteen and
sixteen, with $C_1$ as the moment exponent and
$C_0$ sufficiently large after $C_1$. Restoring
the two entries changes $cal(R)$ at the center by
at most $P exp(-n^(C_0))$ as on page twenty-nine
there. This proves (5) also in this case.


#pagebreak()
= Very small exterior moments

Consider a chart in the third test. Put
$epsilon=exp(-n^(C_1))$. We write $P$ for bounds
independent of $C_1,C_0$ in the matching argument.
All estimates of the form $exp(P) epsilon$ can be
made smaller than any needed $exp(-P)$ by fixing
$C_1$ last among the exponents in this argument.

By the binomial expansion
$
          abs(sum_(l!=i,j) frac(A_l,s_l^3) lambda_l^q)
                                     <=epsilon, quad 0<=q<=n.
$
Here and below the same analytic powers are used as
on page two. Every coefficient $A_l/s_l^3$ has
modulus between $1/P$ and $P$.

No three exterior slopes are within a sufficiently
small $1/P$ of one another. In fact at such three
labels the polynomial
$
       1+(c-1) frac(T-u_i,u_j-u_i)-lambda (T-u_i)(T-u_j)
$
would be small for a common $lambda$. Interpolate
at their separated $u_l$ and evaluate at $u_i$,
where it is one. The same argument, or just the
affine numerator, shows that no two slopes both
have modulus below a sufficiently small $1/P$.

Join exterior labels whose slopes differ by less
than the first threshold. This gives degree at most
one. For any one label apply the moment bound to
the product of $T-lambda_l$ over all the others.
The coefficient sum costs $exp(P)$ and all but
at most one of the factors at the chosen slope have
modulus at least $1/P$. Hence each label has a
partner, and their slopes differ by at most
$exp(P) epsilon$. Slopes of distinct pairs are
separated by at least $1/P$, and all slopes are
separated from zero.

#pagebreak()
= The projective involution

Write $l'$ for the partner of $l$, including
$i'=j,j'=i$. On exterior pairs we also have
$
       abs(A_l/s_l^3+A_(l')/s_(l')^3)<=exp(P) epsilon.
$
Indeed replace the slopes by one per pair in
the moments, at cost $exp(P) epsilon$, then use
Lagrange interpolation at the separated slopes.

The slope difference identity now gives
$
   (u_l-u_j)(u_(l')-u_j)-c (u_l-u_i)(u_(l')-u_i)
                                   =O(exp(P) epsilon).        quad (6)
$
To check it, multiply the difference of the two
slopes by $(u_j-u_i)L_l L_(l')/(u_l-u_(l'))$.
It follows from any exterior pair that $c$ is real
to this precision. Since $w^3$ is real nonzero
and $abs(c)>=1/P$, in fact $w$ is real and $c>0$.
In particular $L_l,L_(l')$ have the same sign
by (6). The real projective involution
$
   y mapsto c/y, quad y=frac(T-u_j,T-u_i)
$
exchanges $u_i,u_j$ and takes each $u_l$ within
$exp(P)epsilon$ of $u_(l')$. The inverse change
of coordinate here has polynomial cost at the
specified values by the gaps and (6).
It reverses cyclic order on the real projective
line. Thus the matching also reverses the cyclic
order of the given levels. Such a permutation is
determined by the partner of any one prescribed
label.

The pairing of all levels in this calculation
uses even $m$. In particular the third test cannot
occur for odd $m$.

#pagebreak()
= A line with small errors

Choose one representative $a$ of each matched pair,
using $i$ for the active pair. In the rest of the
matching argument $a$ indexes representatives, not
the signed nodes. Write
$
   nu_a=abs(A_(a')/A_a)^(2/3), quad
   e_a=sgn(-A_(a')/A_a), quad
   d_a=D_(a')+e_a sqrt(nu_a) D_a, \
   r_a^2=rho_(a)(U), quad
   B_(a)(U)=rho_(a')(U)-nu_a rho_(a)(U).
$
Here $r_i=t$, and the other roots use the signs
$s_a$ at $U=0$. These $r_a$ denote roots on the
line, distinct from the site radicals. At the
active pair $nu_i=c$, $B_i=0$, $w=e_i sqrt(c)$.
On the exterior the ratio $s_(a')/s_a$ is real
of sign $e_a$ by the coefficient bound on page
thirteen. Its square differs from $nu_a$ by at
most $exp(P) epsilon$. The slope comparison in
(4) then gives
$
          b_0=max_a norm(B_a)<=exp(P)epsilon ,                quad (7)
$
where the norm takes the largest absolute coefficient
of the affine polynomial. Put
$
         d_0=max_a abs(d_a), quad
         E_0=max(b_0,sigma^2), quad theta=max(E_0,d_0).
$
There is no upper smallness assumption on $d_0$.
We use this $theta$ in the disk estimates of page
nine. The exponents and choices of input radii
will not depend on its reciprocal.

Each $rho_a$ has slope of modulus at least $1/P$
and a real zero of modulus at most $P$. These zeros
are separated by at least $1/P$ by page twelve.
They include the zero of $rho_i=U$.

#pagebreak()
= Transverse coefficients on the line

Use $U,Z_*,X$ from page eight. Work first on the
annulus
$
                   r_* /16<=abs(t)<=8r_* .
$
All quantities $rho_a$ have modulus at least $1/P$
there. At $X=Z_*=0$ use the partner roots
$e_a sqrt(nu_a) r_a$ for the model with $B_a=0$,
with the actual roots given by small analytic
changes. The active pair is included.

Separate the odd and even potentials by writing
$
 V=X H(U,Z_*,X^2)+sigma F(U,Z_*,X^2).
$
The terms are defined by the strengths $plus.minus b_l$
and $D_l$ respectively. Put
$
         m_a=alpha_a-alpha_(a')/nu_a,
                     quad j_a=u_a-u_(a')/nu_a^2.
$
We have $abs(m_a)>=1/P$. In fact the slopes
$n_a=1+(c-1)alpha_a$ obey $n_(a')=nu_a n_a+O(b_0)$
and $alpha_a n_(a')-alpha_(a') n_a=alpha_a-alpha_(a')$.
Define the model coefficients
$
 L &=sum_a ell_a, quad ell_a=-3 A_a m_a r_a^(-5), \
 g &=-sum_a D_a m_a r_a^(-3), \
 K &=5 sum_a A_a j_a r_a^(-7),
                quad N=3 sum_a D_a j_a r_a^(-5).              quad (8)
$
At zero errors these are the $Z_*$ derivatives
of $H,F$ and their $X^2$ derivatives respectively,
at $X=Z_*=0$. Indeed use the two powers
$(1 minus.plus 2v)^(-1/2)$ as on page twenty-eight
of #pp. Also $abs(L)>=1/P$ on the annulus because
the active term has a pole of order five in $t$,
while the others have polynomial bounds independent
of $F_*$.

#pagebreak()
= Changes in the two potentials

The linear changes on the axis $X=Z_*=0$ are
$
   H_1 &=3 sum_a frac(A_a B_a,nu_a) r_a^(-5), \
   F_1 &=sum_a (frac(2d_a,e_a sqrt(nu_a)) r_a^(-1)
                      +frac(D_a B_a,nu_a) r_a^(-3)).           quad (9)
$
In fact, for the odd derivative $H$ the terms at
the two labels are
$
     2 A_a r_a^(-3)
      (1-(1+B_a/(nu_a rho_a))^(-3/2)).
$
For $F$ use the exponent $-1/2$ with coefficients
$2D_a$ and $-2D_a+2d_a/(e_a sqrt(nu_a))$ in units
of $r_a^(-1)$. Thus $H_1,F_1$ have errors in
the axis values bounded by $P b_0^2,P b_0 theta$
respectively. The coefficients in (8) have errors
at most $P b_0$ for $H$ and $P theta$ for $F$.
This uses only affine dependence on the even
strengths, allowing $d_0$ to be of order one.

At the central input, on the stationary graph in
this annulus, we have
$
       X=O(P sigma), quad Z_*=O(P E_0), \
                     X/sigma=-g/L+O(P theta).                quad (10)
$
Indeed at amplitude zero $X=0$, and $H=0$ gives
$Z_*=O(P b_0)$ by the derivative $L$ and the
implicit equation, within the unique graph of page
eight. The symmetry under $(X,sigma) mapsto (-X,-sigma)$
gives the first two estimates by Cauchy bounds.
The equation $V_(Z_*)=0$ now gives the last one.

#pagebreak()
= The expression to be tested

Taylor expansion on the graph gives
$
 frac(V,sigma)= F_1-frac(g H_1,L)
   + sigma^2 (frac(g^2 N,L^2)-frac(g^3 K,L^3))
   +O(P E_0 theta).                                        quad (11)
$
To check the error, write $y=X/sigma$.
Before using (10) the main terms are
$
   F_1+y H_1+(g+y L) Z_*+sigma^2 y^2 (N+y K).
$
The error bounds of page sixteen, and the fact
that $abs(Z_*)+abs(X)^2<=P E_0$, bound the omitted
terms by $P E_0 theta$. The same bound suffices for
the $Z_*$ term and the cost of replacing $y$ by
$-g/L$. In particular it is $E_0$ that multiplies
$theta$ in the error, also for large $d_0$.

At a fixed $t_0=r_* /4$ set $C_*=V(t_0)/sigma$
on the stationary graph. Thus $abs(C_*)<=P theta$.
The derivative in $t$ of $V/sigma$ on this graph is
$theta cal(R)/t^2$. If (5) fails with lower target
$exp(-M)$, then on a small disk of radius comparable
to $r_*$ about $t_0$, by (11),
$
 abs(frac(1,theta) ((F_1-C_*) L^3 -g H_1 L^2
          + sigma^2 (g^2 N L-g^3 K)))<=P(e^(-M)+E_0).        quad (12)
$
We shall contradict this for a fixed large polynomial
$M$. We prove this by extracting coefficients in the
signs of the $r_a$. The degree in these independent
signs is at most four even after clearing $L$.


#pagebreak()
= Continuing a bounded number of signs

Regard the expression inside absolute values in
(12) as a function of $U=t^2$, on the branches
chosen near $t_0^2$. Denote it by $W$. For any
prescribed fixed $D_*>0$ we can ensure
$
             abs(W)<=n^(-D_*)                                quad (13)
$
on a smaller disk there after changing *any at most
four* of the radical signs independently. We take
$M$ and then $C_1,C_0$ sufficiently large.

Indeed the singularities to avoid for $W$ are the
separated real zeros of the $rho_a$, of size at most
$P$. The center $t_0^2$ is at least $1/P$ from all
these zeros. A loop changing one sign uses only
$O(log n)$ overlapping disks, with the fourfold
enlargements staying at least $1/P$ from those
points. To see this, go vertically in the upper
half-plane to a height larger than the full range,
move horizontally, descend to within a sufficiently
small inverse polynomial radius of the chosen zero,
go around it once, and return. On the vertical
segments take radii comparable to a small constant
times the height, with a floor given by the initial
or final clearance. Use successive centers at most
a quarter radius apart and radius changes of at
most a quarter. This gives the stated number of
disks by geometric progression.

On every enlarged disk $abs(W)<=P$ by (7)–(12)
since all terms containing the small divisor
$theta$ have the corresponding factor in their
coefficients. Apply the three-circle theorem at
radii in ratio $1:2:4$ along the path. The
logarithmic gain in (12) retains at least a factor
$2^(-O(log n))$ after the four loops, proving (13)
by $E_0<=exp(P) epsilon$. The path choices and this
factor precede $M,C_1,C_0$.

#pagebreak()
= Extracting a quartic on signs

At each point of the smaller disk, write the
radical choices using signs $s_a=plus.minus 1$
relative to the initial branches, reusing this
letter locally. A multilinear polynomial of degree
at most four on these signs is bounded on all signs
by $P$ times its largest value for at most four
flips. Indeed take successive finite differences
at the starting vertex in the variables
$(1-s_a)/2$, then sum at most $O(n^4)$ coefficients.
Thus we have the same bound as (13) with a
polynomial loss on every sign and on each
coefficient. Taking the even part under reversal
of all signs removes the term with $C_*$.

For scalars $y_a$ let $[y]=sum_a s_a ell_a y_a$,
with $ell_a$ now on the initial branches.
Introduce the rows
$
 xi_a=frac(D_a rho_a,3 A_a), quad
 v_a=-frac(5 j_a,3 m_a rho_a), quad
 w_a=frac(9,5) xi_a v_a, \
 h_a=-frac(B_a,nu_a m_a theta), quad
 f_a=xi_a h_a-frac(2d_a rho_a^2,
                 3 A_a m_a e_a sqrt(nu_a) theta).
$
Thus $g=[xi]$, $K=[v]$, $N=[w]$,
$H_1/theta=[h]$, $F_1/theta=[f]$ on these signs.
Put $b_*=sigma^2/theta$, so $0<b_*<=1$.
The quartic just obtained is
$
 [f][1]^3-[xi][h][1]^2
       +b_* [xi]^2 ([w][1]-[xi][v]).                         quad (14)
$
All rows and the $ell_a$ are bounded by $P$.
The $ell_a$ have modulus at least $1/P$. We
will show that (14) cannot be as small on all
signs as required.

#pagebreak()
= Separation of the rational functions

All but at most one representative satisfy
$abs(j_a)>=1/P$ for a sufficiently large fixed
power. To prove this suppose $abs(j_a)<=zeta$
for a small inverse polynomial $zeta$. Then
$
          nu_a=a_(a')/a_a+O(P zeta).
$
Here $a_a,a_(a')$ are the positive site parameters
at the two levels. Write
$n(T)=n_0+n_1 T=1+(c-1)(T-u_i)/(u_j-u_i)$,
$L(T)=(T-u_i)(T-u_j)$. The slopes and intercepts
of (7) imply
$
 frac(n(u_a),a_a)-frac(n(u_(a')),a_(a'))=O(P(zeta+b_0))
$
and likewise for $L$. Dividing out the nonzero
gap $a_a-a_(a')$ gives, with $d=a_a a_(a')$,
$
   n_1-n_0/d &=O(P(zeta+b_0)), \
   u_a+u_(a')+d-u_i-u_j-u_i u_j/d &=O(P(zeta+b_0)).
$
Since $n(u_i)=1$, both $n_0,n_1$ must have
modulus at least $1/P$ for small enough errors.
Two such pairs would then have their products $d$
and sums $u_a+u_(a')$ equal within $P(zeta+b_0)$.
Evaluating the two monic quadratics at a root of
one contradicts the level gaps for sufficiently
small $zeta$. All polynomial costs precede that
choice.

Consequently $v_a-v_b$ for distinct representatives
has numerator of norm at least $1/P$ over
$rho_a rho_b$. Indeed evaluate at the zero of a
factor with a substantial $j$. In particular this
holds also when one $v$ is zero.

#pagebreak()
= A point for the sign calculation

Choose a large fixed $R_1$. The sign calculation
will use at least one substantial $D_a$ among the
chosen representatives. A large mismatch within
a pair can instead be handled directly.

If $d_0>=n^(-R_1)$, the estimate
(5) follows without the sign calculation. On the
annulus of page fifteen, (10) and Taylor expansion
give
$
    V/sigma=sum_a frac(2d_a,e_a sqrt(nu_a) r_a)+O(P E_0).
$
If (5) fails, the sum is within $P(E_0+e^(-M) theta)$
of a constant on the small disk of page seventeen.
The one-sign continuation on page eighteen and
subtraction give each $d_a$ smaller than $n^(-R_1)$,
a contradiction. This also applies when every
representative component is small.

It therefore suffices to assume $d_0<n^(-R_1)$.
Then at least one $abs(D_a)>=1/P$ by the maximum
normalization and the bounds on $nu_a$, with powers
fixed before $R_1$. Choose $R_1$ sufficiently large
for this. The remaining choices in the sign argument
do not require changing it.

#pagebreak()
= Large and small rows

Take a sequence $R_1,...,R_5$ of successively
large fixed exponents. At the first threshold with
at least five labels above it, keep any five of
them for use as substantial labels. Alternatively
we may have a threshold $n^(-R_j)$ with between
one and four labels above it and none additional
above $n^(-R_(j+1))$. Here “above” includes equality.
These possibilities exhaust the list, since without
such a gap the count increases at every step.

In the first case take $R=R_j$ at the successful
threshold, using *all* rows unchanged. In the
second take $R=R_j$ and set $xi_a,w_a$ to zero
on the remaining, weak labels. Leave $f,h,v$
unchanged. This introduces error at most
$P n^(-R_(j+1))$ in (14), by (8) and the row
bounds. Throughout the calculation let $P_R$ denote
polynomial bounds with exponents also allowed to
depend on $R$. Denote the combined error bound on
(14) by $e$, so
$
 e=P (n^(-D_*)+ n^(-R_(j+1)))
$
in the second case, omitting the second summand
in the first. Here the powers in $P$ are independent
of the exponents being chosen.

It suffices to prove estimates with losses $P_R e$.
After the proof take each successive $R_(j+1)$
sufficiently large compared to the fixed losses
at $R_j$, then $D_*$ sufficiently large for all
five choices. We take $M,C_1,C_0$ of page eighteen
after these choices.

#pagebreak()
= Avoiding small differences

Use points in the small $U$ disk of page eighteen.
We may require at each one the bounds
$
 abs(v_a-v_b)>=1/P, quad
 abs(xi_a-xi_b)>=1/P_R
$
for all distinct labels in the first inequality,
and whenever at least one label is substantial in
the second. We also require
$abs(xi_a)>=1/P_R$ on substantial labels.
Indeed page twenty gives the first numerator bound.
For the second, evaluate the affine difference at
the zero of the other $rho$ to see that its norm
is at least $1/P_R$. This works also when the other
$xi$ is set to zero.

One more exclusion will be useful in the case of
exactly two substantial labels $a,b$. We require
$
           abs(xi_a^2 ell_a^2-xi_b^2 ell_b^2)>=1/P_R .
$
The two terms are nonzero constants times
$rho_a^(-3),rho_b^(-3)$ respectively, with constants
of moduli at least $1/P_R$. Evaluate the numerator
at one of the poles after clearing denominators.

All these conditions can hold at three points
separated by at least $1/P$ in the disk. To see
this, begin with three separated subdisks and
avoid small inverse polynomial neighborhoods of
all roots of the indicated polynomials. There are
only polynomially many and their degrees are bounded
absolutely. The lower bound on a coefficient gives
the required lower bound at such a point by
factoring and comparing with the maximum on the
unit circle. Each ratio of distances to a root
costs at most a polynomial, also for faraway
roots. Denominators are bounded by $P$.

We work at each of the three points in turn.

#pagebreak()
= Four distinct signs

Form the homogeneous quartic on row coordinates
$(l,x,v,w,h,f)$
$
          f l^3-x h l^2 + b_* x^2 (w l-x v).                  quad (15)
$
It gives (14) on the sum of the rows
$
                 (1,xi_a,v_a,w_a,h_a,f_a)
$
with multipliers $s_a ell_a$, after the permitted
truncation. Its symmetric four-linear polarization
on any four *distinct* rows is $O(P e)$.
Indeed take the coefficient of their four signs
in (14) and divide by $24$ and the four nonzero
multipliers $ell_a$. We may take differences of
rows in any slots provided the sets of indices
used in the slots are disjoint.

Suppose first that we reached five substantial
labels. Make five disjoint pairs, each containing
one of the five and one other label. For any four
of these pairs use the four differences. Every
term with $l$ disappears. Dividing the remaining
term by the four differences of $xi$ gives
$
             b_* sum_(a b) frac(v_a-v_b,xi_a-xi_b)
                                              =O(P_R e),
$
where the sum uses the four chosen pairs.
These five equations give $O(P_R e)$ for each
individual summand times $b_*$, by subtraction
and summation. Page twenty-three then gives
$b_*<=P_R e$.

If instead we have three or four substantial
labels, take three differences each between a
substantial and a weak label, then a fourth
difference between two more weak labels. The
fourth has zero $xi$ difference. The remaining
term uses its $v$ difference and the three nonzero
$xi$ differences. We again have $b_*<=P_R e$.
Here and below $n$ is large enough for all the
disjoint choices.

#pagebreak()
= The first two terms

For the cases on the preceding page we can now
omit the last term of (15) at cost $P_R e$. Take
two differences in disjoint slots, with two
remaining distinct rows. This leaves
$
       (xi_a-xi_b)(h_c-h_d)+(xi_c-xi_d)(h_a-h_b)
                                                 =O(P_R e)
$
for each two disjoint pairs. Take three disjoint
pairs with substantial $xi$ differences, as on
page twenty-four. Dividing by the two differences
shows that every two of the three slopes
$(h_a-h_b)/(xi_a-xi_b)$ have sum $O(P_R e)$.
Thus each slope is $O(P_R e)$. For an arbitrary
pair at least one of the three chosen pairs is
disjoint from it. Hence all $h$ values agree to
$O(P_R e)$. Since $B_i=0$, we get
$
                 max_a abs(h_a)<=P_R e .
$
Then four distinct signs in (14) give this same
bound on every sum of four $f$ values, and therefore
on the individual values by subtraction.

We still need the cases of one or two substantial
labels. Here we keep the full quartic and use also
the coefficients of two signs. Call the substantial
set $S_0$, with cardinality one or two. For four
weak labels only the $f$ term contributes, so
$
           abs(f_c)<=P_R e quad (c in.not S_0)
$
by the same argument. For one substantial label
$a$ and three distinct weak labels $c,d,l$, (15)
gives
$
           3 f_a-xi_(a)(h_c+h_d+h_l)=O(P_R e).
$
Indeed the $b_*$ term needs at least two distinct
substantial rows to supply the two $x$ entries.

#pagebreak()
= One or two substantial labels

Consequently for some common $H$ of size at most
$P$, all weak $h$ equal $H$ to error $P_R e$ and
all substantial $f_a$ equal $xi_a H$ to the same
precision. Replace the row $h$ by $h-H$ and $f$
by $f-H xi$, which leaves (14) unchanged.
We can then set all $f$ and all weak $h$ equal to
zero with error $P_R e$.

Abbreviate $X=[xi]$, $T=[h]$ with the shifted row,
and $Y=[w]$. These use just the substantial signs.
For any fixed choice of them take in (14) the
coefficient of two distinct weak signs $c,d$.
The $b_*$ term is at most linear in the weak signs,
so we obtain
$
                   abs(X T)<=P_R e
$
by dividing by $2 ell_c ell_d$. For one substantial
label $abs(X)>=1/P_R$. For two the same holds for
every choice by the difference of squares estimate
on page twenty-three and the upper bounds for the
individual terms. Thus $abs(T)<=P_R e$ for every
choice, giving the same bound on all shifted $h_a$.
The original $h_i=0$ now forces $H=O(P_R e)$,
so all original $f,h$ are small as well.

Finally in the coefficient of just one weak sign
$c$ we have, after division by $ell_c$,
$
                  b_* X^2 (Y-X v_c)=O(P_R e).
$
Subtract for two distinct weak labels and use
the lower bounds on $abs(X)$ and on the $v$
difference. This proves $b_*<=P_R e$ in the
remaining cases.

#pagebreak()
= Contradiction to the scale

We have obtained at all three points
$
     b_* + max_a abs(h_a) + max_a abs(f_a)<=P_R e .
$
Use the original rows for $h,f$, which were never
truncated. By their definitions on page nineteen,
$abs(B_(a)(U))<=P_R e theta$ at the three points.
Affine interpolation then gives $b_0<=P_R e theta$.
Substitution in $f_a$ gives
$d_0<=P_R e theta$ as the $rho_a$ have modulus
at least $1/P$ there. Since $b_* theta=sigma^2$
we contradict
$
                  theta=max(b_0,d_0,sigma^2)
$
by the choices on page twenty-two. This proves (5).

== The upper estimate under variation

Take $b$ in (3) positive and no larger than the
least $theta$ over the matching charts, also
$b<=1$. The choice can depend on all strengths.
In a given chart first vary only the common scales
$1+z_p$. Within each matched pair of levels this
multiplies both odd strengths and both even strengths
by the same scalar. Hence (7) and the comparison
of partner roots are unchanged. The $d_a$ change
by just these factors. The estimates of pages
fifteen through seventeen therefore give
$abs(V/sigma)<=P theta$ on the annulus. In
particular $L$ is still dominated by the active
term since the multipliers are close to one.

The individual changes of size $O(sigma b)$
alter $p_*$ by at most $P sigma b$ there by the
implicit bounds, also by stationarity. Thus
$abs(p_*)<=P sigma theta$ on the annulus and
throughout its outer disk by the maximum principle.
Cauchy estimates give the required upper bound
on page nine. This finishes the proof of (1).


#pagebreak()
= Allowing different involutions

The common pairing hypothesis of page three can
be weakened. Fix $k'>=2$ and form a graph on the
levels. For each use of the third test include the
edges of its pairing *only if*
$
         abs(D_l^3/A_l-D_(l')^3/A_(l'))<=exp(-n^A)           quad (16)
$
for every pair of that pairing. Suppose the
components of the resulting graph have size at most
$k'$. Then (1) holds with constants also allowed
to depend on $k'$.

Indeed (5) used no common choice of pairing.
For (3) group the levels in these components.
Every retained matching now has the common scales
required on page twenty-seven. Each column uses
at most $2k'$ radicals, still allowed by the #pa.
For a matching not retained, $theta>=exp(-P)$.
This follows since
$A_(l')=-e_l nu_l^(3/2) A_l$ and
$D_(l')=-e_l sqrt(nu_l) D_l+d_l$, so the left
side of (16) is at most $P abs(d_l)$.
Use $theta=1$ instead in the disk estimates of
page nine for this chart. We retain (5) by this
lower bound on the previous factor, and have the
ordinary upper estimate of page eleven.

Thus a common involution is needed only for the
upper estimate on very small profiles, and even
there bounded component size suffices. For example,
partition the levels into blocks of bounded size.
If values $D_l^3/A_l$ in different blocks are
separated by an inverse polynomial, no matching
retained in (16) can connect different blocks.

#pagebreak()
= Two specified levels for tiny amplitude

We prove the first consequence of page four.
Omit $s,h$ from the tests of page three, leaving
them as exterior labels. First take the range
$sigma<=exp(-n^(C_0))$ of the theorem.
At every tested $i,j$ we have
$
       max(abs(D_i),abs(D_j))<=exp(-n^(C_0)).
$
The second test therefore succeeds unless the
moment maximum there is small.

Consider any required use of the third test,
when both other tests fail. In $J$ on page two
the correction to $F_0$ has exponentially small
first two nonconstant coefficients from the bound
on $D_j$. Also $F_0$ itself can be restricted to
$s,h$ with this precision. Thus writing
$f_l=D_l/s_l$ for $l=s,h$ we have
$
      abs(f_s lambda_s^q+f_h lambda_h^q)
                       <=P exp(-n^A), quad q=1,2.
$
Here $abs(f_s),abs(f_h)>=1/P$. By page twelve
the slopes are separated from zero. Subtract the
first relation multiplied by $lambda_h$ from the
second. We get
$
              abs(lambda_s-lambda_h)<=P exp(-n^A).
$
Hence $s,h$ are partners in this matching.
All required matchings reverse cyclic order and
send $s$ to $h$, so they agree by page thirteen.
This proves the corollary in this range for either
parity of $m$.

For the other amplitudes we use only the low
coefficients of #pp and one further coefficient.
No assumption of matched exterior signs will be
made.

#pagebreak()
= Two specified levels at larger amplitude

Take $sigma>=exp(-n^(C_0))$. Use the reduction on
pages six through ten with the same two omitted
levels, no grouping, $b=1$ and $theta=1$. At a
tested quartet $i,j$ the active even coefficients
have size at most $n^(-J_*) sigma^2$ before
multiplication by $sigma$. Thus the stationary
graphs and upper estimates apply as on pages six
to eight and twenty-nine of #pp. In detail, the
active odd coefficients $abs(A_i),abs(A_j)$ still
have lower bounds $1/P$. The exterior terms in
$p$ have a factor $t$, and the active even terms
are uniformly small on the input disks by (3).
Integrate the partial derivative in the even
amplitude as on page eight there, keeping the
perturbed odd strengths fixed.

To get (5) first set $D_l=0$ except at $s,h$,
retaining all odd components. Write
$
          f(t)=frac(p_(*)(t),sigma t)
$
at the central input in this modified problem.
It is holomorphic at zero and $cal(R)=t^2 f'$.
We prove, for a sufficiently large fixed $I$,
$
    max_(j in {2,4,5,8,10}) abs([t^j] f)>=n^(-I) sigma^2 .   quad (17)
$
All polynomial costs below are independent of $I$
and $J_*$. Returning the omitted small components
changes $cal(R)$ by at most $P n^(-J_*) sigma^2$
on the disk, by contraction and Cauchy estimates
as on page twenty-nine of #pp. This is absorbed
after (17) by taking $J_*$ sufficiently large,
since the fixed disk costs only a fixed polynomial
by Cauchy's estimate through order eleven. This
proves (5) as $sigma>=exp(-n^(C_0))$.

#pagebreak()
= Consequences of the first coefficients

Use the exterior functions $H,F$ of page ten of
#pp, with arguments $U,Z_*,B=X^2$, and write
$
     F_q=[U^q] F(U,0,0), quad G=F_(Z_*)(0,0,0), \
     H_c=H(0,0,0), quad N=F_(B)(0,0,0), \
     K_c=5 A_(i) (u_i-u_j/c^2).
$
Here $F(U,0,0)$ is the function called $F_0$ on
page two, with just $s,h$ retained.
Suppose (17) fails and put $epsilon=n^(-I) sigma^2$.
By (18) in #pp, $abs(F_1),abs(F_2)<=epsilon$.
Thus
$
           f_s lambda_s^q+f_h lambda_h^q=O(epsilon)
                         quad (q=1,2)
$
as on page twenty-nine above. At least one of
the two slopes has modulus at least $1/P$ by the
affine numerator argument on page twelve. Hence
so does the other, by the first relation. We get
$
      abs(lambda_s-lambda_h)+abs(f_s+f_h)<=P epsilon.
$
Consequently $F_q=O(P epsilon)$ for $1<=q<=5$.
Moreover
$
       G=-f_s alpha_s/L_s-f_h alpha_h/L_h
$
has modulus at least $1/P$, since
$alpha_l/L_l=1/((u_j-u_i)(u_l-u_j))$ and the
two values are separated.

The coefficients of degrees five and eight in
(18) of #pp now give
$
              abs(H_c)+sigma^2 abs(K_c)<=P epsilon .
$
We next show $sigma^2 abs(N)<=P epsilon$ as well.

#pagebreak()
= Degree ten

In (8), (10) of #pp use an integration variable
$a$ ranging from zero to $sigma$, with uniform
average. On each stationary graph in that formula
write $x_q=[t^q]x$, $z_q=[t^q]z$. The orders on
page twenty-eight there give
$
  x=O(t^3), quad x_3=-a G/L_*, quad z_3=O(P epsilon), \
  z=O(t^3), quad z_4=0, quad z_6=O(P epsilon).
$
Also each needed $x_q$ is $O(P a)$, by oddness
in $a$ or the second stationary equation.

In the first stationary equation the coefficient
of degree eight is
$
          L_* z_8+2 a x_3 N=O(P epsilon).
$
Indeed the nonlinear terms of $L(z)$ at this
degree use $z_3 z_5$ or $z_4^2$. The term
$x^2 K_1$ uses $K_(1)(0,0)=3 K_c$ since changes
start at order three and $x^2$ at order six.
The term $t^3 H$ can use only $z_3$ at degree
eight, since $B$ has order ten and powers of
$U$ are even. Finally $2a t^5 x F_B$ gives the
term displayed. Therefore
$
                 z_8=frac(2 a^2 G N,L_*^2)+O(P epsilon).
$

In $F(U,t^2 z,t^4 x^2)$ the term of order ten is
$G z_8+N x_3^2+O(P epsilon)$ using page thirty-one.
Indeed higher powers of $Z_*$ at this degree
use $z_3^2$, and its linear coefficient beyond
the constant uses $z_6,z_4$ or lower even orders.
Averaging $3a^2$ gives $sigma^2$, so
$
          [t^10] f=frac(sigma^2 G^2 N,L_*^2)+O(P epsilon).
$
This proves the claimed bound on $N$.

#pagebreak()
= Incompatible cancellations

Both $abs(K_c)$ and $abs(N)$ are at most $P n^(-I)$.
In particular $c$ is within $P n^(-I)$ of $a_j/a_i$,
using its three allowed arguments and the formula
for $K_c$. Replace $c$ by $a_j/a_i$ in comparing
the two slopes with this accuracy. Put $d=a_i a_j$.
The slope formula becomes
$
            lambda_l=frac(u_l+d,a_(i) (a_i+a_j)L_l) .
$
Thus the two quantities $(u_l+d)/L_l$ at $s,h$
agree up to $P n^(-I)$ and have modulus at least
$1/P$. On the other hand,
$
        N=3(f_s u_s/L_s^2+f_h u_h/L_h^2).
$
Using $abs(f_s+f_h)<=P epsilon$ and the preceding
comparison gives
$
     frac(u_s,(u_s+d)^2)-frac(u_h,(u_h+d)^2)=O(P n^(-I)).
$
Clearing denominators and using the level gap
shows $u_s u_h=d^2+O(P n^(-I))$. Now expand
the equality of the two modified slopes. After
division by $u_h-u_s$ it gives
$
    u_s u_h+d (u_s+u_h-u_i-u_j)-d^2=O(P n^(-I)).
$
Thus also $u_s+u_h=u_i+u_j+O(P n^(-I))$.
This contradicts separation upon evaluating the
two monic quadratics at $u_s$, for sufficiently
large $I$. It proves (17) and the consequence
on page four at all amplitudes.

The estimates require the geometric and strength
margins of page two. They leave open general
profiles at larger amplitude with many appreciable
normalized pair sums, as well as the case of small
amplitude where none of the tests apply.
