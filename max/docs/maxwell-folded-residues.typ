#set document(title: "Residues of the two exterior moments")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let oi = link("maxwell-orbit-interpolation.typ")[orbit interpolation]
#let fc = link("maxwell-folded-curves.typ")[folded curves]
#let fa = link("maxwell-folded-amplitudes.typ")[growing support]
#let pa = link("maxwell-pivot-area.typ")[the largest minor estimate]
#let ii = math.upright("i")

= Two moments at a reflected contact

Put signed Coulomb charges on the parabola at
$(T,T^2,0)$ with $T=plus.minus a_l$,
$0<a_1<dots<a_m<=1$. Write
$
    n=2m, quad u_l=a_l^2, quad
    q_(l,plus.minus)=plus.minus b_l+sigma D_l , \
     max_l abs(D_l)=1, quad sigma>0 .
$
At very small $sigma$ the estimate of #oi uses
tests on contacts involving two levels $u_i,u_j$.
There is a gap when the pair sums are significant
after division by $sigma$, and several of the
first coefficients vanish.

We give a new test. It uses the number of other
levels on *either* side of the contact, meaning
inside and outside the open interval from $u_i$
to $u_j$. It also uses how many initial moments
of the exterior odd strengths are small. If one
nonempty side has only one or two levels, no
moment condition is needed.

We derive two lists of linear equations on each
side and combine them in a rational function with
residues of one sign. This allows the test to work
even when many slopes are extremely close to each
other. At the end we give examples in which a
linear number of disjoint contacts fail the tests
of #oi. We also allow a growing number of omitted
levels throughout the count.

All these results are on paper. They apply to
the off-plane equilibria with positive distances.

#pagebreak()
= Geometry and data

Fix $A,B>=1$. Use the geometric and strength margins
of #pp. Thus for all distinct signed nodes the gaps
are at least $n^(-A)$, and
$
                  n^(-A)<=abs(q_(l,plus.minus))<=1 .
$
If four distinct signed nodes $I$ have sum of
modulus at most $n^(-B)$, require two complete
levels or
$
        min_(epsilon in {1,-1}^I)
             abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
Use $delta=1$ if only complete levels occur.
Otherwise take
$
                   C_* h_* log n<=delta<=1 ,
$
where $h_*$ is the largest gap of the ordered
$arccos T$ including $0,pi$.

Put $A_l=a_l b_l$. Choose a sufficiently large
fixed $M$ and take
$
                   0<sigma<=exp(-n^(2000M)) .
$
We have inverse polynomial margins on all the
$abs(A_l)$. We use $P$ for polynomial bounds in
$n$, with powers allowed to depend on fixed data.
We explain the choices of constants below.

For $i<j$ write $a=u_i$, $b=u_j$, $g=b-a$. Take
all charts
$
    w^3=-A_j/A_i, quad c=w^2, quad
        s_l^2=L_l=(u_l-a)(u_l-b) quad (l!=i,j).
$
Call these $l$ exterior labels, divided into
the two sides
$
          a<u_l<b, quad u_l in.not [a,b] .
$
The sizes are $j-i-1$ and $m-1-(j-i)$.

#pagebreak()
= Tests

In each chart put
$
 mu_l=frac(1,g(u_l-b)), quad
 lambda_l=frac(1,L_l)+(c-1)mu_l , \
 H_0(U)=sum_(l!=i,j) frac(A_l,s_l^3)(1+lambda_l U)^(-3/2), \
 J_0(U)=sum_(l!=i,j) frac(D_l,s_l)(1+lambda_l U)^(-1/2), \
 J(U)=J_0(U)+frac(D_j,3w A_i) U H_0(U).
$
Use powers equal to one at zero. These sums omit
a common factor two from the convention of #pl.
Allow any of the following tests.

+ The maximum of the moduli of
  $D_i+D_j/w,[U] J,[U^2] J$ is at least
  $exp(-n^(5M))$.
+ $max(abs(D_i),abs(D_j))<=exp(-n^(3M))$.
+ There is a nonempty side of size $d$ with
  $d<=2$. For $d=3$ one can also use the condition
  on page five.
+ For some nonempty side of size $d$ and an integer
  $1<=h<=n$ we have
  $
          d<=2h+3, quad
          max_(0<=p<h) abs([U^p] H_0)<=exp(-n^(100M)) .       quad (1)
  $
+ We have
  $
           max_(0<=p<=n) abs([U^p] H_0)<exp(-n^(C_1)) .       quad (2)
  $
  Here $C_1$ is the fixed matching exponent from
  #oi, chosen before $M$.

In the last two tests the coefficients use *all*
exterior labels together.

#pagebreak()
= The bound

*Theorem.* Omit any set $E$ of levels with
$K=1+abs(E)<=n/100$. Assume that for every $i<j$
outside $E$, every chart passes at least one test
on page three. Then every physical equilibrium off
the site plane is complex isolated on its positive
lift. The number of those equilibria, counted with
complex local multiplicities, is at most
$
                       n^(O_(A,B,M)(K/delta)) .               quad (3)
$
Here $C_*$ and $C_1$ can be fixed in terms of $A,B$,
then $M$ sufficiently large in terms of the earlier
choices, then $n$ sufficiently large independently
of $K,sigma,delta$. The count is polynomial for
bounded $K$ and fixed $delta$. It is subexponential
if $K log n=o(n delta)$.

For example suppose, outside $E$, the values
$D_l^3/A_l$ at distinct levels are separated by
$exp(-n^M)$ except possibly for pairs of cyclic
distance two or three in the full list. Then (3)
holds. Indeed
$
 abs(D_i^3/A_i-D_j^3/A_j)<=P abs(D_i+D_j/w)
$
by factoring a difference of cubes. At the allowed
exceptions the smaller side has one or two labels.
There is no limit on how many exceptions occur.

We will also see that (1) can use a side with many
labels without losing any uniformity in the powers.
On pages thirty-three and following the threshold
$d=2h+3$ is attained with unbounded $h$ at more
than $n/(log n)$ disjoint contacts.


#pagebreak()
= The three-label condition

Use this condition when $w$ is real. For exterior
labels set
$
       p=(1-c)/g^2, quad q=(1+c)/g^2, quad
       Y_l=2c mu_l-lambda_l-p, \
       Delta(z)=(z+q)^2-4c/g^4 .
$
For a side of size three, require for every listing
$l,r,s$ of its labels
$
        abs(lambda_l-lambda_r)+abs(Y_s+p)
                                       >=exp(-n^M) .          quad (4)
$
Only the inside can have an exception of this kind.
In fact $Y_s+p=0$ puts $u_s=(b+c a)/(1+c)$.
This follows by substituting the definitions and
using $a!=b$. For an outside label the distance
from this value is bounded below by $1/P$ and
so is $abs(Y_s+p)$. Thus the case $d=3$ outside
is allowed unconditionally for real $w$.

For nonreal $w$ the first or second test of page
three always holds, by the angles of the cube roots
and the reality of the strengths. In the new
parts of the proof we will have $w$ real and
$c>0$. Then
$
                       Y_l^2=Delta(lambda_l).                quad (5)
$
Indeed putting $r=(u_l-a)/(u_l-b)$ gives
$
    g^2(lambda_l+q)=c r+1/r, quad
              g^2 Y_l=c r-1/r .
$
Consequently $Delta'(lambda_l)$ has constant sign
with modulus at least $1/P$ on each side. It is
positive outside and negative inside.

#pagebreak()
= The local problem

The folded quadratic $R(v)$ is monic. Use radicals
$r_l^2=R(u_l)$ and put
$
                G=sum_l A_l/r_l^3, quad F=sum_l D_l/r_l .
$
Use the punctured arc $G=0$ starting at
$R(v)=(v-a)(v-b)$, with
$
          r_i=t, quad r_j/t arrow.r w, quad
                     r_l arrow.r s_l quad(l!=i,j).
$
On a disk of fixed inverse polynomial radius this
arc is unique with $r_j/t$ near $w$. This follows
by multiplying the equation by $t^3$ and using
the nonzero derivative at $w$, as in #fc. In
particular $r_j/t=w+O(P t^3)$ and the exterior
radicals and their inverses are bounded by $P$.

At zero even amplitude, the first derivative of
the stationary scalar in the amplitude is
$2t^2 F'(t)$ by (16) of #fc. We use this formula
before dividing out any amplitude or additional
factor. For charts failing (2), our goal is
$
            sup abs(t^2 F'(t))>=exp(-n^(1000M))              quad (6)
$
on a fixed sufficiently small inverse polynomial
disk. Its exponent and all preliminary radii can
be fixed before $M$. The first test on page three
gives (6) by page eleven of #pl. The second one
gives it by pages fifteen and sixteen of #pp
as applied there. In the latter argument first
take $D_i=D_j=0$, and restore their values with
error at most $P exp(-n^(3M))$. Choose $M$ large
enough that the preceding lower estimate at zero
entries is at least $exp(-n^M)$.

For charts satisfying (2) we will use the full
matching argument, without (6).

#pagebreak()
= A symmetric coordinate

Assume the first two tests fail, (2) fails and
(6) fails. The pole of $F$ has coefficient
$D_i+D_j/w$. Its modulus is at most $exp(-n^(1000M))$
by evaluation of $t^2 F'$ at zero. We have $w$ real
and
$
            abs(D_i)>=exp(-n^(4M)).
$
Set $D_j=-w D_i$ for the remainder of the arc
calculation. This leaves $G$ unchanged and changes
$t^2 F'$ by at most $P exp(-n^(1000M))$. The new
$F$ is regular. By the maximum principle applied
to $F'$ and integration, for $C=F(0)$ we have
$
                 abs(F-C)<=exp(-n^(999M))
$
on a slightly smaller disk. We have $abs(C)<=P$.

Write the actual monic values at $a,b$ as
$
                  R(a)=U'-W', quad R(b)=c(U'+W').
$
At each exterior level, interpolation gives
$
          R(u_l)=L_l (1+lambda_l U'+(Y_l+p)W').
$
Divide the evaluations by $1+p W'$ and put
$
          U=frac(U',1+p W'), quad W=frac(W',1+p W').
$
The new evaluations are $U-W,c(U+W)$ and
$L_(l)(1+lambda_l U+Y_l W)$. Since $U=t^2(1+O(P t^3))$
we can take $U=T^2$ with $T/t$ close to one.
This is an invertible analytic change on smaller
fixed inverse polynomial disks by the derivative
estimate and contraction. Take the square root
of $1+p W'$ near one in the common rescaling.

#pagebreak()
= Two analytic functions

Define exterior coefficients and functions
$
 a'_l=A_l/s_l^3, quad d_l=D_l/s_l, quad
         b_*=D_i/A_i, quad beta=frac(2b_*,3), \
 H(U,W)=sum_l a'_l (1+lambda_l U+Y_l W)^(-3/2), \
 J_*(U,W)=sum_l d_l (1+lambda_l U+Y_l W)^(-1/2)
                                   -C(1-p W)^(-1/2).
$
Here both sums run just over exterior labels.
Thus $H(U,0)=H_0(U)$. The extra term in $J_*$ is
the constant value with the change of scale.
It uses the additional point
$
       (lambda_*,Y_*)=(0,-p), quad d_* = -C,quad a'_* = 0
$
on the same conic (5).

For $s=1,3$ write
$
            H_(s)(y)=(1-y)^(-s/2)-(1+y)^(-s/2).
$
Take $y=W/U$. The two internal terms in the
rescaled $G$ give $A_i T^(-3) H_3(y)$ by the
root choices. Those in the rescaled $F$ give
$D_i T^(-1) H_1(y)$. Hence
$
            A_i H_3(y)+T^3 H(U,W)=0 ,                         quad (7) \
     abs(J_*(U,W)+D_i T^(-1) H_1(y))<=exp(-n^(998M)).
$
All exterior germs have bounds $P$ on fixed inverse
polynomial polydisks with slack. We use Taylor
coefficients and ordinary products through order
at most $20n$ below. Cauchy estimates on these
domains cost at most $exp(n^M)$, with $M$ fixed
large after all the disk exponents.


#pagebreak()
= Removing tiny initial terms

Use $h$ from (1), or $h=0$ for the test with at
most three labels. For $h>0$ modify $H$ in (7)
by subtracting
$
                       sum_(r<h) U^r [U^r] H_0 .
$
Use the resulting $H$ and $H_0$ until page thirteen.
The change is at most $2 exp(-n^(100M))$ on the
disks. The first equation of (7) has a unique small
solution $y(T)$ by $H'_3(0)=3$. The same contraction
works before and after this change, so the change
in $y$ is at most $P abs(T)^3 exp(-n^(100M))$.
In particular with the modified $W=U y(T)$
the second relation of (7) still holds with bound
$exp(-n^(99M))$.

The quotient
$
                   B_*(y)=frac(H_1(y),H_3(y))
                          =1/3+O(y^2)
$
is analytic and even near zero. Thus for
$
     Phi(U,W)=J_*(U,W)-b_* U B_*(W/U) H(U,W)
$
we have
$
              abs(Phi(U,W))<=exp(-n^(99M))                    quad (8)
$
at both values $W_+,W_-$ given by $T,-T$.
In $W$, for fixed small nonzero $U$, use the
series $sum_(j>=0) K_(j)(U) W^j$ of $Phi$. In
particular
$
 K_0=J_*(U,0)-b_* U H_0/3, \
 K_1=(partial_W J_*)(U,0)- b_* U frac((partial_W H)(U,0),3) .        quad (9)
$
Some higher coefficients may have poles at $U=0$.

#pagebreak()
= Separation on a circle

We have the orders in $T$
$
 W_+,W_-=O(T^(2h+5)), quad W_+ + W_-=O(T^(2h+10)) .           quad (10)
$
Indeed the first equation of (7) gives
$
             W_+ = -frac(T^5,3A_i) H_0(T^2) (1+O(P T^5)).
$
To see the factorization use $frac(H_3(y),y)=3+O(y^2)$
and $H(U,W)=H_0(U)+O(P W)$, with the latter
difference divisible by $W$. The small solution
has $y=O(P T^3)$. The analogous formula for $W_-$
has the opposite leading sign.

On a sufficiently small disk of fixed inverse
polynomial radius $r$, all these estimates hold
with slack. Since (2) fails for the unmodified
series, some coefficient through order $n$
survives unchanged with modulus at least
$exp(-n^(C_1))$. Cauchy's estimate and the
factorization give
$
       sup_(abs(T)<=r/4) abs(W_+-W_-) >= exp(-n^(2M)) .
$
Indeed the residual factor after $T^5 H_0$ is
bounded away from zero by $1/P$.

Use the two analytic functions
$
      B_0=frac(Phi(U,W_+)-Phi(U,W_-),W_+-W_-), quad
      A_0=Phi(U,W_+)-W_+ B_0 .
$
Both are regular, including at $T=0$, with
bounds $P$. For the divided difference, take
the integral of the $W$ derivative between the
arguments. The term $U B_*(W/U)$ has bounded
$W$ derivative on this segment and the other
factors have bounded derivatives. This also
proves removability where the arguments agree.

#pagebreak()
= Small divided differences

On the circle of radius $r$ the mean of
$
                 log frac(P,abs(W_+-W_-))
$
is at most $4 n^(2M)$ for $P$ an upper bound,
by the preceding lower estimate and the Poisson
density from the inner quarter disk. The logarithm
is nonnegative, with only integrable singularities.
On that circle (8) gives
$
  log abs(B_0) <= -n^(99M)+log 2-log abs(W_+-W_-)
$
away from the zeros. Subharmonicity and the upper
Poisson density bound two on the inner quarter
therefore give $abs(B_0)<=exp(-n^(98M))$ there.
The definition gives the same estimate with
$97M$ in place of $98M$ for $A_0$. In particular
all their Taylor coefficients through order $20n$
are bounded in modulus by $exp(-n^(96M))$.

We first infer that
$
              abs([U^j] K_0)<=exp(-n^(96M))
                        quad (0<=j<=2h+3) .                  quad (11)
$
Indeed in $A_0$ the linear term in $W$ drops
out, and $W^j$ for $j>=2$ gives a polynomial
of degree $j$ in $W_+,W_-$ divisible by $W_+ W_-$.
Also $K_j=O(U^(1-j))$ for $j>=2$ by the formula
for $Phi$. Thus all contributions to $A_0-K_0$
start at order at least
$
              j(2h+5)+2(1-j)>=4h+8
$
in $T$. These formal order comparisons are
legitimate since $W_+/U,W_-/U$ both tend to zero
and the series used in the divided difference
converge in a neighborhood of the segment.

#pagebreak()
= The linear term

We will need the following sharper part of (11)
and its analogue for $K_1$.
$
 abs([U^j] K_0)&<=exp(-n^(96M))
                        quad (0<=j<=2h+4, quad h>=1), \
 abs([U^j] K_1)&<=exp(-n^(95M))
                        quad (0<=j<=2h+3).                   quad (12)
$
For the first inequality the only possible extra
contribution was from $W^2$. In $K_2$ the possible
pole comes from $H_0/U$, regular for $h>=1$.

For the second inequality we need that $K_2$
starts in degree $h-1$ in $U$, up to errors in
earlier coefficients bounded by $exp(-n^(95M))$.
This holds also for $h=0$. Its terms involve
$[W^2] J_*$, $U[W^2] H$ and $H_0/U$.
In the equation for $[W^2] H$ the earlier orders
use only moments
$
                     sum_l a'_l Y_l^2 lambda_l^p
                     quad (0<=p<=h-3).
$
By (5) these use axial moments before degree $h$.
They are tiny for the original $H$ by (1), even
after division by binomial factors. The modification
does not affect $[W^2]H$. For $[W^2]J_*$ the needed
range is $p<=h-2$, using $d_l$ including the
additional point. By (9), (11), the axial moments
through degree $h$ are tiny as well. All binomial
and multiplication losses here are less than
$exp(n^M)$ for large $n$.

Thus $K_2(W_++W_-)$ in $B_0$ starts at least at
order $4h+8$ by (10), up to small errors. The
term of index three involves $K_3=O(U^(-1))$
by evenness of $B_*$, giving the same order
for $K_3$ times two $W$ factors.


#pagebreak()
= The two lists of moments

For $j>=4$ the contribution to $B_0$ has order
at least $(j-1)(2h+5)+2(1-j)>=4h+8$.
This finishes (12). In the computation for $K_2$
the errors, including the products with the
$W$ expansions, are at most
$exp(-n^(96M)+10 n^M)$, which suffices.

Return to the unmodified $H$. The change in (9)
is smaller than $exp(-n^(99M))$ in the needed
coefficients. Put
$
          l_0=2h+3+bold(1)_(h>=1), quad l_1=2h+3 .
$
For $e=0,1$ and $0<=j<=l_e$ the two lists are
$
 abs(sum_l Y_l^e (d_l lambda_l^j
                 +beta j a'_l lambda_l^(j-1)))<=exp(-n^(94M)).
                                                               quad (13)
$
Use the additional point and interpret the
derivative term as zero at $j=0$. Indeed divide
the coefficients of $K_0,K_1$ respectively by
$
          binom(-1/2,j), quad -frac(1,2) binom(-3/2,j) .
$
The preceding coefficients of the powers in
$H$ give the same multiplier $beta j$ in both
divisions. This is the reason for the symmetry
in (7).

For $w$ real all slopes and $Y_l$ are real.
On the outside the $d_l,a'_l$ are real and on
the inside purely imaginary. Take real or
imaginary parts in (13) according to the side
being used. On that side write $d_l,a'_l$ for
these real components henceforth, taking the same
component at the extra point. The actual labels
still have $abs(a'_l)>=1/P$.

#pagebreak()
= Rational functions on one side

Use just the $d$ labels of the selected side
and the additional point. Set
$
 R(z)&=sum_l (frac(d_l,z-lambda_l)+frac(beta a'_l,(z-lambda_l)^2)), \
 S(z)&=sum_l Y_l (frac(d_l,z-lambda_l)+frac(beta a'_l,(z-lambda_l)^2)), \
 P_0(z)&=product_(l != "*") (z-lambda_l).
$
The lists in (13) give their Laurent coefficients
at $z^(-j-1)$, in the indicated ranges for $e=0,1$.

First assume $h>=1$ and $d<=2h+3$. Consider
$
           Z(z)=z^2 P_0(z)^2 (S(z)^2-Delta(z) R(z)^2) .
$
Its coefficient at $z^(-1)$ at infinity is at most
$exp(-n^(93M))$ in modulus. Indeed on omitting
the small coefficients of (13), $R$ starts
at $z^(-2h-6)$ and $S$ at $z^(-2h-5)$.
The resulting expression is
$
                         O(z^(2d+2-4h-10))=O(z^(-2)).
$
The coefficient estimate follows since the
needed coefficients through order $2d+6$ of both
functions and all coefficients of $P_0^2$ have
modulus at most $exp(n^M)$.

By (5) the poles of $Z$ are at most simple.
For a single occurrence of a nonzero slope
the residue there is
$
            -beta^2 Delta'(lambda_l) (a'_l)^2
                                  lambda_l^2 P'_0(lambda_l)^2 .      quad (14)
$
Indeed $S-Y_l R$ is regular there, so only the
first derivative of $Delta$ contributes after the
double zero of $P_0^2$. A repeated slope or zero
has no pole by the prefactors, and (14) also
gives zero there.

#pagebreak()
= Pairing the slopes

All terms of (14) have one sign by page five.
Their sum is the Laurent coefficient just
bounded, by partial fractions. Since
$abs(beta)>=exp(-n^(5M))$, for every actual label
we get
$
            abs(lambda_l P'_0(lambda_l))<=exp(-n^(90M)).
                                                               quad (14a)
$
There are no three slopes within a sufficiently
small fixed inverse polynomial of one another.
At such three levels interpolate the quadratic
$
       1+(c-1) frac(v-a,g)-lambda (v-a)(v-b)
$
using a common slope $lambda$. A small upper
bound there contradicts its value one at $a$.
Likewise at most one actual slope is within a
sufficiently small $1/P$ of zero, by the affine
numerator alone. These are the comparisons of
page twelve of #pl.

Use one common threshold $1/P$ small enough
that all these assertions hold also for three
times the threshold. In the product in (14a) all
but at most one factor have modulus at least that
threshold. Thus the actual labels are in pairs
of slopes differing by at most $exp(-n^(89M))$,
with at most one single label whose slope is that
close to zero. Different pairs are separated by
at least $1/P$, also from zero.

Replace each pair of slopes by one of its two
values and the single slope if any by zero.
Keep the original $Y_l$. The errors in (13)
after replacement are at most $exp(-n^(88M))$
by the power difference formula. The two $Y_l$
in any pair are separated by $1/P$ since the
$mu_l$ are separated by this much after changing
the exponent, and $Y_l=2c mu_l-lambda_l-p$.

#pagebreak()
= A contradiction for the selected side

After replacement both rational functions have a
common monic denominator of degree $d+1$. Use
double factors for the pairs and a factor $z$ for
the additional point, increased to $z^2$ if there
is a single label. We have $d+1<=2h+4$. Thus all
numerator coefficients are bounded by
$exp(-n^(87M))$, by multiplying (13) out with
the denominator and keeping nonnegative powers.

At each double factor evaluate the numerator at
its root and divide by the remaining factors.
This costs at most $exp(n^M)$ by separation. The
result is the double pole coefficient for either
function. Dividing by $beta$ gives, for each
pair $I$ or single label $I$,
$
    abs(sum_(l in I) a'_l) + abs(sum_(l in I) Y_l a'_l)
                                    <=exp(-n^(86M)) .
$
The additional point contributes nothing here.
As the two $Y$ values on any pair are separated,
we contradict $abs(a'_l)>=1/P$. This proves (6)
under (1), with no dependence of the exponents
on $h,d$.

The test on at most three labels instead uses
only the two lists through $j=3$. We give its
exact algebraic proof first. In these lists
replace (13) by equalities to zero. Require
$beta$ and each actual $a'_l$ nonzero, no two
actual $Y_l$ equal, no three slopes equal and
at most one actual slope zero. For three labels
require also that equal slopes on two do not
allow $Y_s=Y_*$ on the third.


#pagebreak()
= A Wronskian for three labels

Suppose first that all actual slopes are distinct.
Write
$
           R=frac(A_0,z P_0^2), quad S=frac(B_0,z P_0^2)
$
with polynomial numerators, using new letters
$A_0,B_0$ here. Since $R,S=O(z^(-5))$ they have
degree at most $2d-4$. This is impossible for
$d=1$ because of the nonzero double pole.
For $d=2,3$ at every actual slope,
$
               B_0-Y_l A_0
$
has a double zero. Indeed the terms of that label
drop out of $S-Y_l R$, and at zero the factor
$z$ accounts for the possible extra simple pole.
Thus $A_0 B'_0-A'_0 B_0$ vanishes at the actual
slopes. It is identically zero for $d=2$ by
degree, and also for $d=3$ since its degree is
at most two. Hence $S$ is proportional to $R$.
At the actual double poles the ratio of the
leading terms is $Y_l$, contradicting distinctness.

For a repeated slope we have one pair, with a
nonzero common slope. If it is the only pair of
labels and $d=2$, the denominator can be taken
of degree three. Both functions must vanish, so
the two weighted and unweighted double pole
coefficients vanish, which is impossible as on
page sixteen. With a third label the denominator
has degree at most five. Again $S$ is proportional
to $R$ with ratio $Y_s$ from the third label,
since the two numerators are constant and $R$
has that double pole. The degree must be five,
so the third slope is nonzero and there is a
pole of $R$ at zero from the additional point.
Consequently $Y_s=Y_*$, excluded by assumption.

#pagebreak()
= Uniformity at small sides

All the exact exclusions on page sixteen hold
with quantitative margins. For distinct actual
labels on the same side,
$
                            abs(Y_l-Y_r)>=1/P .
$
Indeed if their slopes are close enough this
follows from the $mu$ difference. Otherwise
use (5) and the strict monotonicity of $Delta$
on the relevant real interval with derivative
of modulus at least $1/P$. For the slope
exclusions use the margins on page fifteen,
and for three labels use (4).

Use the integer polynomial box estimate (3) of
#fa. The system here has bounded absolute degree,
number of real variables and coefficient size.
Its variables are the $a'_l,d_l,Y_l,lambda_l$
including the additional point, and $beta$, with
the prescribed zeros fixed. Use one inverse
variable per nonzero test. For the triple and
pair exclusions invert the sums of squares of
the differences or of the quantities required
not to vanish together. For instance for (4)
invert
$
             (lambda_l-lambda_r)^2+(Y_s-Y_*)^2 .
$
Include also the two lists of four zero equations
from page sixteen. There is no real solution.
The actual data and inverses are in an integer
box with log radius at most $n^(6M)$. Their
residuals are zero except for (13). Hence some
residual is at least $exp(-n^(7M))$ by the box
estimate, contradicting (13).

This proves (6) for the remaining charts.
The restriction (4) was used only in this last
argument. The proof allows exact slope coincidences
on any side under (1), since the residue argument
there used the full conic and both moment lists.


#pagebreak()
= The count with omissions

We detail how to use (6) with the matching charts.
The ingredients are the interpolation family of #oi
and the two outer tests on pages nineteen through
twenty-two of #fa. The latter allow us to retain
a mesh constant independent of $K$.

Use the full complex radical graph with
$
 R(v)=v^2+(1-2Y)v+D, quad
 Q(T)=R(T^2)-2 X T, quad r_T^2=Q(T)!=0 , \
             sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .             quad (15)
$
Here $D=X^2+Y^2+Z^2$ at actual positions and
$T$ again denotes a signed node. The three
coefficients can be used as coordinates away
from $Z=0$. For the moment take fixed perturbed
strengths
$
             q'_T=q_(T)(1+z'_l)+sigma y'_T quad (T=plus.minus a_l)
$
on the input disks of #pl. Use (2) of the present
paper as the matching test wherever it holds,
regardless of the other tests.

For all ordinary charts we have the upper
estimate on page eleven of #pl using division
by $sigma$. The scalar after division is
$2t^2 F'(t)+O(P sigma)$ at zero input changes
by page six and Cauchy estimates in the
amplitude. In particular it has supremum at
least $exp(-n^(1000M))/2$ on our fixed disk.
For the matching charts use instead the scalar
divided by $sigma theta$ of page nine of #pl,
with the matching scale $theta$ there. Its
fixed-disk lower estimate $exp(-P)$ is proved
there without a common matching condition.
The uniform upper bound on these charts requires
a different variation of the inputs.

#pagebreak()
= Interpolation scales

Use pages four through twelve of #oi, with its
finite group of the matching permutations on all
levels. In the bounded group case use the common
scales on the orbits from page twenty-eight of
#pl. This also covers no matchings by taking
single levels. In those cases set $B_*=1$ in
the weights below and use the full radical graph
as the interpolation region.

For the large group case let $N$ be the order
of its rotation subgroup and take one orbit
$I$ of that subgroup. Use the Laurent polynomial
$V$ of (6) there, with coefficients $V_2,V_(-2)$,
and the angular values $zeta_l$ for its argument.
Put
$
 S=max(1,abs(X),abs(Y),abs(D)), quad
 d=min_T abs(Q(T))/S, quad u=abs(X)/S .
$
From now on $d$ is this distance. Use the region
$Omega$ and multiplier
$
  abs(V_2)> n^(-L K/delta) S^2, quad
              abs(V_(-2)/V_2)^N < n^(L K/delta), \
        B_*= abs(frac(V_2^N, product_(l in I) V(zeta_l))) .
$
This uses new notation $B_*$ for (13) of #oi.
In the rational family (12) of that paper use
input disks of radius $n^(-L' K/delta)$ with
slack, for $L'$ sufficiently large after $L$.
In the bounded group case one may shrink the
input disks in the same way.

Thus the interpolation estimates use $K/delta$
in place of $1/delta$. This quantity is at most
$n^2$. We record the necessary cost checks,
including the order of the choices involving
$C_1$.

#pagebreak()
= Bounds in the interpolation region

Fix a sufficiently large constant $F_5$ before
$L$. The properties we use from pages eleven
through sixteen of #oi are as follows.

+ On $Omega$ the changes in the parameters of
  page nineteen can be made smaller than any
  prescribed inverse power, including on twice
  the indicated input disks.
+ For $d>=n^(-F_5 K/delta)/2$ we have
  $
                         B_*<=P max(1,d^(-8)) .               quad (16)
  $
  Near the boundary of $Omega$ from within,
  in this distance range,
  $
                         B_*<=n^(-L K/(3delta)) .
  $
+ For $u<=n^(-G K)$ at physical lifts at the
  original strengths, with $G$ sufficiently
  large fixed before $L$, we are in $Omega$ and
  $B_*>=1/P$.

Indeed the ordinary interpolation polynomials in
the squared phases are now bounded by $n^(L K/delta)$
by the same geometric sum. The change when using
the corrected factors costs at most
$exp(P-n^(C_1))$, since at most $n$ factors or
denominators of sizes or reciprocal sizes at
most $n^(O(K/delta))$ occur. The same cost works
in replacing sample angles by ideal angles in
the proof of (13) there, using the new lower
cutoff on $d$. Thus all errors can be absorbed
by fixing $C_1$ sufficiently large. The boundary
estimates follow as on page sixteen there, since
$L$ can be large after $F_5$. The physical
estimate follows directly since the physical
range has only decreased and the region has
increased. The constants in $P$ of (16) can be
fixed independently of $L,F_5$ by (13) there.

#pagebreak()
= The inner weight

Use (15) on $Omega$. In the notation of pages
sixteen through eighteen of #fa put
$
    R_0=(product_T abs(Q(T)))^(1/n), quad
    Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2)
$
on the increasing cycle. Use there
$
        Y_* = n^(A_0 K) B_* Y_0
                       product_(l in E) abs(Q(a_l)/R_0)^16
$
and take the same inner test as (16) of that
paper with the size parameter $K$. Thus on
$u<=eta=n^(-G K)$ use agreement in every level
and the distance cutoffs
$
      tau=n^(-F K), quad r_*=n^(-F_* K), quad tau_- =n^(-F' K)
$
with $A_0,F,F_*,F',G$ sufficiently large in this
order. The transition $r_*<=abs(t)<=2r_*$ is
used on reflected quartets missing $E$.

Here $Y_*>=1$ at the required physical lifts by
page twenty-one and the physical distance margin.
At a small reflected quartet meeting $E$, one
numerator contributes a factor $O((P d)^16)$
after division by $S^16$. The old cycle costs
at most $P d^(-2)$, and $R_0/S>=d^(4/n)/P$.
Thus by (16) the new product is at most
$
                           n^(O(K)) d^(6-64K/n)
$
at $d$ comparable with $tau$, with the power
of $n$ fixed before $F$. This tends to zero
since $K/n<=1/100$. On all $d>=tau_-$ it is
bounded both by $n^(O(K))$ and by
$n^(O(K)) Y_0$. Thus the smooth cutoff of #fa
still works, including the lower threshold
$n^(-O(K))$ on $Y_0$ wherever there is a negative
Laplacian contribution.


#pagebreak()
= The outer weights

In $Omega$ use (17) and the second outer test
on page twenty-two of #fa, with size parameter
$K$. In each product before squaring insert
$B_*^(1/16)$. The extra modulus is nonvanishing
on $Omega$. Thus the subharmonicity arguments
there still apply. We check all interfaces.

+ Near $u=eta$ and for $d>=tau_-$ the new
  intermediate product dominates $2Y_*$ after
  increasing its prefactor $n^(M_1 K)$. Indeed
  $B_*<=n^(O(K)) B_*^(1/16)$ there by (16).
  On the lower collar $d$ comparable with
  $n^(-F_3 K)$ the product costs at most
  $
                       n^(M_1 K) P d^(3/2-16/n)
  $
  instead of $n^(M_1 K) P d^(2-16/n)$, so one
  can choose $F_3$ large after $M_1$.
+ In the angular version the intermediate test
  meets the second outer test at a fixed inverse
  polynomial displacement. The two extra factors
  agree so dominance is unchanged. At the second
  distance collar $d$ comparable with $n^(-F_1)$
  the extra factor costs $P n^(F_1/2)$.
  In the two final exponent estimates on page
  twenty-two of #fa replace $2F_1$ by $3F_1$,
  increasing the independent constants there.
  The negative terms still dominate since the
  angular degree uses $ell=max(K,ceil(F_1))$.
  The choices of angular constants and then $F_1$
  are in the same order. In particular $C_*$
  can still be fixed independently of $K$.

Choose $F_5$ after these exponents. All uses of
(16) are above its stipulated lower cutoff.

#pagebreak()
= Holomorphic graphs and scales

The resulting weight, glued by maxima as on page
twenty-three of #fa, vanishes near the boundary
of $Omega$ when $L$ is sufficiently large. Indeed
without the $B_*$ factors every product before
taking positive parts has size at most
$n^(O(K/delta))$ wherever used, independently of
$L$. Apply the boundary estimate on page twenty-one.
Thus we extend the weight by zero, also using zero
off the domain of the rational family.

On each chart take first a fixed inverse polynomial
disk, with the two transverse variables in fixed
inverse polynomial balls. The local estimates of
pages twenty through twenty-three of #oi are
unchanged. In fact they use
$
             abs(V_2)>=1/P, quad abs(V_(-2)/V_2)<=1+1/n
$
throughout this neighborhood in the large group
case. The interpolation functions and their
derivatives are bounded there by $P$, by the
local estimate on page eleven of that paper.
In particular this neighborhood is in $Omega$.
The same local claim with constant scale functions
suffices in the bounded case.

Use the substituted graph and scalar (17) of #oi,
taking the derivatives at fixed strengths before
substituting. On matching charts this uses the
comparison with scales common to the matched
pairs, giving the uniform upper bound $P$ after
division by $sigma theta$. Elsewhere take
$theta=1$. At zero input changes we have exactly
the scalars of page nineteen. The lower bounds
on a fixed disk persist as $exp(-P)$ on
$abs(t)<=r_* /2$. Indeed use three circles from
this small disk to the fixed disk and to a fixed
larger disk of the upper estimate. The logarithmic
cost is multiplied by at most $O(1+K log n)$.
All fixed disks can be chosen with slack for
this argument, using the local estimates first.

#pagebreak()
= Summing the estimates

The new weight is at least $1/4$ at all original
physical lifts with $u<=eta$. It has a Borel
majorant
$
    n^(O(K/delta)) Y_0^2 bold(1)_(d>=n^(-F_5 K/delta)/2)
$
by the cutoff estimates. This has pointwise sign
sum at most $n^(O(K/delta))$ by the bounded
number of crossings for each threshold of
$abs(Q(T))/S$, as on page twenty-three of #fa.
The same proof of (20) there gives a negative
Laplacian error of at most
$
                       O(K log n) abs(dif t)^2/r_*^2
$
on the smooth transitions. These still use only
$n^(O(K))$ charts by the forest proof on page
twenty-four there and the threshold on page
twenty-two here.

The compact curve argument of #oi gives isolation
at the positive weights. Its area proof uses
rational columns of degree $O(n)$, each with at
most eight radicals in the interpolation case
and a bounded number also in the bounded group
case. The density cost is now $n^(O(K/delta))$
since the number of pivot parameters is three.
The corrected submean on input lines uses Jensen
and the scalar estimates of page twenty-four,
so it costs at most $n^(O(K))$ in all charts
together. All steps in the passage to the
original strengths on pages twenty-three through
twenty-five of #oi therefore give the bound (3)
for $u<=eta$.

For $u>=eta$ use a separate count as there,
with independent strength changes. Use only
the outer weights of page twenty-three here
without the factor involving $B_*$ and with no
restriction to $Omega$. This is exactly the
outer construction of #fa. It has no negative
Laplacian cost and gives (3), including the
two possible heights.


#pagebreak()
= Choice of powers

For clarity, the fixed powers in the geometry,
contact neighborhoods, weight estimates and
interpolation region are taken first. They
depend on $A,B$ alone. The local stationary
charts at zero amplitude use only the inverse
polynomial odd margins. All the upper estimates
in these choices use small input disks and small
amplitude, with no cost from its reciprocal.
Take $C_*$ large enough for page twenty-three.

Next take $C_1$ sufficiently large for matching
in #pl and the interpolation errors as on page
twenty-one. All preliminary costs of the form
$exp(P)$ in replacing the ideal orbit may be
bounded using $K/delta<=n^2$, independently of
$C_1$. Use $M>C_1+10$ sufficiently large for the
lower estimate from #pp on page six and for the
coefficient estimates from the fixed disks.
Also take it large enough that $2000M$ exceeds
the required amplitude exponent of #pl and #oi.
The powers of these papers used here are their
local and matching estimates, with no growing
omission cost before the weights. This is possible
since their smallness requirement on the amplitude
is fixed once the preceding powers are chosen.

All arguments after this choice use only a fixed
number of losses of the form $exp(n^M)$ in the
coefficient comparisons, or bounds displayed
in terms of $M$. In particular we do not make
successive choices of tolerances according to
the first large moment of $H_0$. The division by
a difference of two holomorphic functions on
pages ten and eleven uses just failure of (2)
and does not require a gap between consecutive
coefficients. This concludes the proof of (3).

#pagebreak()
= Many disjoint contacts

We give an example with no omitted levels and
no angular quartets. Take $N$ large, $m=6N$ and
$n=12N$. Use $N$ blocks of six levels
$
     u_l=x_s+epsilon v, quad
     v in {-1,0,1/4,1/2,1,3}, quad epsilon=n^(-10)
$
in block $s$. The centers $x_s$ in $[1/3,2/3]$
are separated by at least $1/n$ and chosen
as on page thirty. Use positive $a_l=sqrt(u_l)$.

Take $A_l=1/10$ on all levels, or equivalently
$b_l=1/(10a_l)$. In each block designate the pair
$i,j$ at offsets zero and one. Work initially
before normalizing the $D_l$. Set
$
              D_i=D_j=d_s=1+frac(s,100N) .
$
We will have every $D_l$ bounded away from zero.
At every designated pair choose $w=-1$ and the
positive square roots outside, positive imaginary
ones inside. Then $D_i+D_j/w=0$, $c=1$ and
$lambda_l=1/L_l$. The two remaining equalities
of the first test, meaning the vanishing of
both coefficients, are
$
     sum_(l!=i,j) frac(D_l+2d_s/3,s_l^3)=0, quad
     sum_(l!=i,j) frac(D_l+4d_s/3,s_l^5)=0 .                  quad (17)
$
These follow by binomial expansion of $J$.
The $s_l$ in each equation use that designated
pair, unrelated to the block index $s$.
The inside gives the imaginary equations and
the outside gives the real ones.

#pagebreak()
= The linear system in the blocks

Multiply the first equation by $epsilon^3$ and
the second by $epsilon^5$. First ignore terms
from other blocks. On each side the two labels
have $abs(L_l)=epsilon^2 z,epsilon^2 t$, where
$
             (z,t)=(3/16,1/4) quad "or" quad (2,6)
$
for the inside and outside respectively. With
$D_l/d_s=B_l-2/3$ on these labels, (17) becomes
$
 B_1/z^(3/2)+B_2/t^(3/2)=0, \
 (B_1+2/3)/z^(5/2)+(B_2+2/3)/t^(5/2)=0 .
$
The two fixed matrices are invertible. The
solutions are
$
       B_1=-frac(2(1+(z/t)^(5/2)),3(1-z/t)), quad
       B_2=-B_1 (t/z)^(3/2) .
$
The four multipliers $B_l-2/3$ are in the
respective intervals
$
          (-4.64,-4.62), quad (5.43,5.45), \
           (-1.74,-1.72), quad (4.85,4.88).
$
These inequalities follow directly by squaring
bounds for the positive roots in the two
formulas. In particular the intervals and the
number one stay separated even after independent
multiplications by numbers in $[1,1.01]$.

Now restore all other blocks. Every $abs(s_l)$
for a different block is at least $1/(2n)$.
Thus in maximum row sum norm the error in the
coefficient matrix and in maximum norm the change
in the right side are
$
                    O(n(n epsilon)^3)=O(n^(-26)) .
$
The uncoupled inverse has bounded row sum norm,
so the geometric series gives exact simultaneous
solutions changing each entry by $O(n^(-26))$.

#pagebreak()
= Strength margins and older tests

The resulting $D_l$ are separated from one another
by at least a fixed positive multiple of $1/n$,
apart from the designated equal pairs. Indeed
within each type the $d_s$ have gaps $1/(100N)$
and all multipliers have moduli bounded away
from zero. Divide all $D_l$ by their maximum
absolute value, preserving (17) and the same
gap estimate with a different fixed constant.

All strengths are within the required margins
for any sufficiently small amplitude in the
theorem. All $D_l^3/A_l$ are separated on the
same scale except at the designated pairs.
At those pairs the inside has size two. Thus (3)
gives a polynomial bound uniformly in these
amplitudes, by the consequence on page four.

At each designated chart all three first
coefficient quantities vanish exactly. Both active
$D$ values have a fixed positive lower bound.
The constant coefficient of $H_0$ also has
modulus bounded away from zero since all its
outside terms are positive and its inside terms
are positive imaginary. Thus those charts fail
all three tests of #oi. To remove them by omitting
endpoints would require at least $N$ levels.
The examples also have full support in the even
strengths, so a low-support condition would not
give this count.

The calculation concerns the hypotheses of these
estimates. It makes no assertion that these
examples have many physical equilibria. In fact
the odd strengths have been chosen for simplicity
in solving (17). We discuss an alternative sign
choice on the next page.


#pagebreak()
= Signs and centers

One may multiply the two strengths of any level
by a common sign, provided the signs at each
designated pair agree with one another. In fact
$A_l,D_l$ both acquire this sign and $D_l^3/A_l$
does not change. For the designated charts multiply
each exterior radical $s_l$ by its own level sign.
The two exterior sums are unchanged, $w=-1$ still
works and the ratio of $D_j$ to $A_i$ is unchanged.
Thus the same witnesses fail the older tests.
In particular the odd strengths need not have
one sign.

Here are details ensuring the geometry. Take
centers successively in intervals of length
$1/(2n)$ in $[1/3,2/3]$, separated by gaps at
least $1/n$. Use a rational grid with denominator
$n^(12)$. At the new block any forbidden zero sum
of four distinct signed nodes not using just two
complete levels would give
$
           c_0+sum_v e_v sqrt(x+epsilon v)=0
$
in the new center $x$, with some $e_v!=0$ unless
only complete levels of this block were used.
In that last case the other two signed nodes
cannot sum to zero without being a complete
level as well. A nonempty sum here with distinct
shifts is nonconstant. For example continuation
around one branch point changes only its term.
Taking a product over the root signs gives a
nonzero polynomial of bounded degree. This rules
out $O(n^4)$ grid points at each step and leaves
a choice.

The gaps have inverse polynomial margins from
the construction. For every required nonzero
sum the product over conjugates gives such a
margin too. Multiply the sum by $4n^(12)$ to get
an algebraic integer of degree at most sixteen.
Each conjugate is polynomially bounded and the
absolute norm is at least one. Thus all the
examples use fixed $A,B$.


#pagebreak()
= A prescribed physical root

We can also impose an off-plane physical root
while keeping all the designated contacts. Use
$n=12N+6$ and place three additional levels above
all blocks in fixed disjoint subintervals of
$(3/4,1)$ with positive gaps. The same grid proof
applies with single offsets zero for these levels.
Omit the three additional levels in the theorem,
so $K=4$. We impose at $(X,Y,Z)=(0,0,1)$ the rows
$
     sum_l A_l h_l=0, quad sum_l D_l h_l (1,u_l)=0, \
                        h_l=(1+u_l+u_l^2)^(-3/2).
$
These are exactly the physical equations (15)
there, removing common factors two and $sigma$.

Take the blocks as on page twenty-seven but scale
the $A_l$ and prescribed $d_s$ by $n^(-3)$.
Write $d'_s=n^(-3) d_s$. At the first two added
levels take $A_l=1/1000$. Solve for $A_l$ on
the third using the first row above. Its modulus
stays between $1/10000$ and $1/10$ for large $n$,
since the blocks contribute $O(n^(-2))$ and
$1/6<=h_l<=1$.

Solve again for the four other $D_l$ per block,
allowing the three added $D_l$ as inputs. In (17)
the two numerator shifts are now
$
               frac(2 d'_s A_l,3 A_i), quad
               frac(4 d'_s A_l,3 A_i) .
$
The coefficient matrix on the block unknowns
is unchanged. The shifts on the three additional
levels are bounded by a constant since $d'_s/A_i$
is bounded. Their real contributions after scaling
by $epsilon^3,epsilon^5$ use the fixed gaps.

#pagebreak()
= Solving the last two rows

Consequently the solution on the blocks is
$n^(-3)$ times the solution of page twenty-eight
plus an affine correction in the three added
$D_l$. The constant and linear parts of this
correction cost $O(n^(-30))$ in maximum norm, by
the fixed gaps and the bounded inverse. This
leaves the last two physical rows a linear system
with constant term $O(n^(-2))$. For the additional
labels its columns are
$
                         h_l (1,u_l)+O(n^(-29)).
$
Any two limiting unperturbed columns have a
uniform inverse bound by the fixed gaps and
the bounds on $h_l$. Prescribe one new $D_l$
equal to one and solve for the other two.
All three have moduli above and below fixed
positive constants, by the same minor bounds
and the small constant term.

Normalize the full $D$ list by its maximum
absolute value. The physical equations and
the designated contact equalities persist by
homogeneity. On the blocks the ratios $D_l^3/A_l$
retain gaps of at least a fixed multiple of
$n^(-7)$ except for the designated pairs.
Every absolute strength has an inverse polynomial
margin. In the designated charts the imaginary
part of $H_0(0)$ is still large by the two
inside labels, since the added labels are
outside. Thus each old test still fails there
and (3) now gives a polynomial bound including
this prescribed root.

The examples so far need only the small sides of
the residue argument. We next give a different
family where both sides grow.


#pagebreak()
= A growing number of vanishing moments

Let $N$ tend to infinity and take an integer
$2<=h<=sqrt(log N)$, for example the integer
part of the upper bound. Set
$
         d=2h+3, quad n=2N(2+2d)+6, quad epsilon=n^(-10) .
$
Use $N$ blocks and the three additional levels
as on page thirty-one. The levels of a block
are $x_s+epsilon v$ with offsets zero and one
designated, and $d$ offsets equally spaced
including endpoints in each of
$
                    [1/8,3/8], quad [2,3] .
$
Use the center construction of page thirty
inside $[0.57,0.65]$, which has room since
$n>=32N$. Take the three additional levels within
$1/n$ of $0.76,0.87,0.98$ respectively.
All offset denominators divide $8(d-1)$, so
in the algebraic integer argument we can use
$8(d-1)n^(12)$ as multiplier. The same count
of excluded grid points holds because at most
four offsets enter at a time.

Again at each designated pair take $w=-1,c=1$,
positive outside roots and positive imaginary
inside roots. The odd weights on its two levels
will be equal, and the two even weights equal.
We impose
$
        [U^j] H_0=0 quad (0<=j<h), quad
                         [U] J=[U^2] J=0                     quad (18)
$
at every designated chart, along with the physical
equations at $(0,0,1)$ from page thirty-one.
In particular the first two $H_0$ coefficients
vanish. This makes the last two equations
independent of the odd weights.

Use scaled unknowns
$
              A_l=n^(-3) alpha_l, quad D_l=n^(-3) beta_l
$
on the blocks only. These symbols for the scaled
unknowns are local to this construction. We
normalize the $D_l$ at the end.

#pagebreak()
= Two block matrices

At each designated pair impose (18) separately
on the two sides by real and imaginary parts.
For $l!=i,j$ put
$
          t_l=epsilon^2/L_l, quad v_l=abs(t_l)^(3/2) .
$
Multiply the odd moment of index $j'$ by
$n^3 epsilon^(3+2j')$ after removing the nonzero
binomial factor. The homogeneous equation then
uses entries $v_l t_l^(j')$, up to a common phase
on each side, with unknown $alpha_l$ on the
blocks and $n^3 A_l$ on the additional labels.
The even equations use the same entries for
$j'=0,1$ on $beta_l,n^3 D_l$. Indeed they are
the two equations in (17) after dropping both
numerator shifts, by the odd equations.

First keep only the other labels of this block.
On either side $t_l=1/(v(v-1))$ at offset $v$,
with the $v_l$ above and below absolute positive
constants. The $t_l$ have absolute upper bounds
and gaps at least a fixed positive multiple of
$1/d$ by differentiation on the two intervals.

On a given side the matrix of $r$ rows, $r=h$
or $r=2$, has every $r$-column inverse of maximum
row sum norm at most
$
                  exp(O(h log(h+1)))=n^(o(1)).
$
This follows by Lagrange interpolation at $r$
of the separated slopes, and the column weights
$v_l$. The estimate is uniform over the choices
of $h$ and the blocks. The same bound holds for
the matrices themselves.

#pagebreak()
= Prescribing the odd strengths

Take $alpha_i=alpha_j=1$ in each designated pair.
On each side use the first $h$ labels to solve
for the $h$ odd moments, set the next $alpha_l$
to one, and set all the others to $n^(-1)$.
For the uncoupled solution every solved modulus
lies between $n^(-o(1))$ and $n^(o(1))$.

Indeed if the final entries $n^(-1)$ are first
set to zero, the solved values are the negatives
of the Lagrange coefficients for evaluation at
the next slope, with the corresponding ratios
of $v_l$. Both the coefficients and their
reciprocals cost $n^(o(1))$ by the product
formula. Restoring $n^(-1)$ costs $n^(-1+o(1))$.
Also
$
                       abs(sum_l alpha_l v_l t_l^h)
                                          >=n^(-o(1))
$
on that side. Without the final entries this is
the next column weight times the absolute product
of differences from the first $h$ slopes, by
monic polynomial division. The same perturbation
estimate applies.

Take the additional $A_l$ as on page thirty-one,
using the last to impose the physical odd row.
We solve the coupled system in a moment. The
displayed lower bound on the inside will ensure
$
                      abs([U^h] H_0)>=1                      quad (19)
$
for large $n$, because of the scaling by
$n^3 epsilon^(3+2h)$, the binomial factor of
modulus at least one and the absence of any
other labels on the inside.

#pagebreak()
= The even coordinates

On each side solve for the first two $beta_l$
and leave the rest free. Also use a single free
entry for the common $beta_i=beta_j$ per block.
In the uncoupled system, the projections of the
solution space on one coordinate or on any two
coordinates other than a designated pair have
right inverses of norm at most $n^(o(1))$ in the
maximum norm.

Indeed, impose those coordinates and use any two
remaining labels on each side to solve its two
rows, setting all unused variables to zero. There
are enough labels since $d>=7$. Include any
equality at the designated pair. The inverse
bound follows from page thirty-four. Reading
out the original free entries gives the same
bound for the right inverses in free coordinates.

In the physical even equations prescribe the
first additional $D_l=1$, solving for the other
two as on page thirty-two. We will choose all
free $beta$ entries in $[-1,1]$. Before coupling,
the block solutions have maximum norm $n^(o(1))$
for this whole box. The physical solutions on
the three added labels have moduli between fixed
positive constants.

The next two steps show that we can solve all
the equations and separate the ratios away
from the designated coincidences. The odd system
has already fixed the ratios of the divisors
$A_l$ before the even choices are made.


#pagebreak()
= Restoring the other columns

Use maximum row sum norms, and for an affine map
include its constant as a column. Every outside
column from another block has
$
       abs(t_l)<=4n^2 epsilon^2, quad v_l<=8(n epsilon)^3.
$
Thus the row sum of the restored block terms is
$O(n^(-26))$. The added labels have a fixed gap
and cost $O(n^3 epsilon^3)$ including the scale
change. On either system, solving all block
equations at fixed additional entries therefore
changes the solution by an affine map of norm
at most $n^(-26+o(1))$ in those entries and the
original free variables. This follows from the
inverse bound of page thirty-four and the
geometric series, since the uncoupled solution
maps have norms at most $n^(o(1))$.

Now substitute into the physical rows. The block
contributions have affine norms at most
$n^(-2+o(1))$ because of the factor $n^(-3)$.
Hence the additional entries are solved with
bounded affine norms and keep their fixed lower
bounds in modulus as on pages thirty-one and
thirty-two. Substituting them back preserves
the estimate $n^(-26+o(1))$ for the change in the
block solutions, including their linear parts.

In particular every block $alpha_l$ now satisfies
$
                      n^(-2)<=abs(alpha_l)<=n
$
for sufficiently large $n$. The moment lower
bound (19) holds. The right inverses on page
thirty-six persist with the same $n^(o(1))$ bound
for the linear parts. Indeed composing the new
projection with an old right inverse gives
the identity plus an error of norm less than
$1/2$, which one corrects by inversion in at
most two coordinates.

#pagebreak()
= Separation and the count

Choose the original free even entries independently
uniform on $[-1,1]$. Use real cube roots and put
$
                         V_l=frac(beta_l,root(3,alpha_l))
$
on the blocks. Each $V_l$, and each difference
$V_l-V_r$ for distinct labels other than a
designated pair, is affine with linear part of
maximum row sum norm at least $1/n$ for large $n$.
In fact apply a right inverse of page thirty-seven
to obtain one at the first coordinate and zero
at the other, then use $abs(alpha_l)<=n$.

Some linear coefficient therefore has modulus at
least $n^(-2)$. Conditioning on the other free
coordinates shows that each affine expression
has probability at most $n^(-4)$ of modulus below
$n^(-6)$. The union of these events has probability
$O(n^(-2))$, which we can avoid together with
the further events below. Thus all block $D_l$ have inverse
polynomial margins and, except on the designated
pairs, so do the gaps of
$
                      D_l^3/A_l=n^(-6) V_l^3
$
by $abs(x^3-y^3)>=abs(x-y)^3/4$ for real numbers.
The maximum modulus on the full $D$ list is above
and below positive constants. Normalize by this
maximum. All equalities, margins and the physical
root persist, with fixed strength and geometry
exponents.

Now omit the three added levels. For each designated
pair the real $w$ equals $-1$. In charts with
arbitrary exterior signs the cancellations (18)
need not hold. We must check those charts as well.


#pagebreak()
= Other choices of signs

Work before the final normalization of the $D_l$.
At the designated pair of a block $s$, consider
sign changes from the indicated chart with
$w=-1$. If on each of its two sides the signs
are constant, independently on the two sides,
the zero equations in (18) persist by separation
of real and imaginary parts. Thus (1) applies.

For every other word we will avoid small $[U] J$.
Use a side with varying signs, and the corresponding
real or imaginary part. In the coordinates of
page thirty-four the first equation for $J$ uses
the column weights $v_l$ on
$
                        n^3 D_l+frac(2 n^3 D_i A_l,3 A_i) .
$
There is also the common nonzero factor of
modulus $1/(2 n^3 epsilon^3)$ in the coefficient
itself. Before the changes of signs the sum is
zero, so the new sum is twice, up to sign, the
sum restricted to the changed labels of the
side. We may replace this subset by its complement.
It suffices to consider the affine expression
$
   sum_(l in I) v_l
        ( n^3 D_l+frac(2 n^3 D_i A_l,3 A_i) )                quad (20)
$
for the chosen subset $I$. The $v_l$ are computed
relative to the designated pair under test.

We show that its constant term or a linear
coefficient has modulus at least $n^(-40)$ for
all large $n$. The proof will use evaluations of
the linear part on vectors where the free entry
$n^3 D_i=beta_i$ has zero variation. The shifts
in (20) then contribute nothing. They also
vanish at zero free entries.

#pagebreak()
= Changes in the current block

Suppose $I$ on this side is neither empty nor
full among the $d$ labels in block $s$. In the
uncoupled system choose a variation supported
on three labels of that side, two with the same
membership in $I$ and one with different
membership. Set the last variation to one and
solve on the first two for the two moment rows.
This costs $n^(o(1))$ in maximum norm. In (20)
the contribution from the three labels is up to
sign the last column weight, bounded below by an
absolute positive constant.

Use the free coordinates of this variation in
the coupled system. All changes in the block
outputs compared with the uncoupled variation
are bounded by $n^(-26+o(1))$ by page thirty-seven.
All contributions from other blocks cost at
most that much by their row sums. The added
levels have bounded variations times $n^(o(1))$
and their row sum costs $O(n^(-27))$. Thus the
linear part is bounded away from zero on the
variation. Since there are at most $n$ free
coordinates and the variation has norm $n^(o(1))$,
a coefficient has the required size.

Henceforth use complementation so that no label
of block $s$ is in $I$. This is possible in
all remaining cases. We are necessarily on
the outside and $I$ is nonempty.

If $I$ meets the three added levels, evaluate at
zero free entries. The other blocks then have
$beta_l=O(n^(-26+o(1)))$ by the coupled estimate,
so they contribute at most $n^(-52+o(1))$.
We check that the constant term from the added
levels cannot disappear.

#pagebreak()
= The remote labels

At zero free entries the three added $h_l D_l$,
with $h_l$ as on page thirty-one, are proportional
to $(1,-2,1)$ up to $o(1)$ errors. The factor is
bounded away from zero since the first $D_l=1$.
Here we used the equally spaced limiting positions
and the two physical rows. After removing the
factor $n^3 epsilon^3$ their contributions to
(20) therefore use the same three signed weights
times the respective values at $v=0.76,0.87,0.98$
of
$
                 f(v)=frac((1+v+v^2)^(3/2),(v-x_s)^3)
$
up to vanishing errors. On $0.57<=x_s<=0.65$,
$
                  f(0.76)>3 f(0.87), quad
                  f(0.87)>f(0.98)
$
by direct substitution, using the smallest $x_s$
for the ratio lower bounds. Thus no nonempty
subset sum vanishes and the constant term has
modulus at least a fixed multiple of $n^(-27)$.

It remains that $I$ uses other blocks but no
added level. Choose such a block. Its column
weights in (20) differ relatively by $O(n epsilon)$
from a common number $W$ with
$
                      c_0 n^(-30)<= W <= C_0 n^(-27)
$
for fixed positive constants. This uses the
center spacing and bounded offsets. If $I$
contains a designated level of that block, vary
the corresponding common free entry alone in
the uncoupled system. The contribution to (20)
has modulus at least $W/2$ since either one or
two such labels contribute with the same sign.

#pagebreak()
= The remaining variations

Otherwise take one side of the chosen remote
block meeting $I$. If at least two labels on
that side are outside $I$, prescribe unit
variation on one label in $I$ and solve on two
outside for the two local rows. This again
gives a contribution of modulus at least $W/2$.

If at most one is outside, take three labels
in $I$ there. Use their slopes $t_1<t_2<t_3$
relative to *their own* block, and set the three
variations to
$
             abs(t_j)^(-3/2)
                      product_(r!=j) (t_j-t_r)^(-1) .
$
They annihilate the two local rows by Lagrange
interpolation. Their sum is the second divided
difference of $abs(t)^(-3/2)$, bounded below by
a positive constant. Indeed all three slopes
are of one sign in a fixed compact interval away
from zero, and the second derivative has a positive
lower bound. The variations cost $n^(o(1))$, so
the $O(n epsilon)$ relative errors still leave a
contribution of modulus at least a fixed positive
multiple of $W$.

In each remote variation read off the uncoupled
free coordinates and use them in the full system.
The difference in (20) costs $n^(-52+o(1))$
by the remote row sum times the bound on the
changes of the block outputs. Thus some linear
coefficient has modulus at least $n^(-40)$ here
as well. This proves the assertion on page
thirty-nine.


#pagebreak()
= All charts in the growing family

If only the constant term of (20) is known to
have modulus at least $n^(-40)$, either the
linear part has sum of absolute coefficients
less than $n^(-40)/2$ or some linear coefficient
has modulus at least $n^(-42)$. In the first
case (20) stays above $n^(-40)/2$ in modulus.
In the second the probability of modulus below
$exp(-n^2)$ is at most
$
                            n^(42) exp(-n^2)
$
by conditioning again. The same bound works
when we already have a large linear coefficient.
There are at most $2 n^2 2^n$ tests, so their
exceptional events and those of page thirty-eight
can all be avoided. Fix these real entries and
normalize the $D_l$ as there.

Every designated chart with a varying sign on
some side now passes the first test by (20) for
$w=-1$, and the other cube roots already pass it.
Every designated chart with $w=-1$ and constant
signs on each side passes (1). All other required
pairs pass by ratio separation. We obtain (3)
with $K=4$, including the root at $(0,0,1)$.

By (18), (19) the displayed designated charts
of page thirty-three have exactly the required
order $h$ in (1) and fail all three earlier tests
of #oi. They have no smaller nonempty side.
Hitting them all by omissions would cost at
least $N$ levels, where $frac(N log n,n)$ tends to
infinity. Thus even the growing omission range
alone would not give a subexponential estimate
by (3) using only the earlier tests.

For unrestricted data both sides may have many
labels but very few of the initial moments may
be small. The residue at infinity is then no
longer controlled by (13). Removing this obstacle
and handling general amplitudes remain open.
