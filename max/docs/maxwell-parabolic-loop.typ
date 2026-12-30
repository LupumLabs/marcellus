#set document(title: "A loop at two neighboring levels of a parabolic array")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pa = link("maxwell-pivot-area.typ")[largest minor estimate]
#let ms = link("maxwell-mixed-strip.typ")[one protected pair]
#let ig = link("maxwell-inversion-grid.typ")[inversion grid]
#let rs = link("maxwell-reflected-strip.typ")[opposite charges]
#let pc = link("maxwell-plane-chart.typ")[plane chart]
#let rr = math.cal("R")
#let av = math.op("Avg")

= Two neighbors at the end of a parabola

Put real charges at distinct points $p_T=(T,T^2,0)$,
$0<abs(T)<=1$. A level $u$ consists of the sites
with $T^2=u$. It is complete if both signs occur.
Take $n$ sites and assume

- $n^(-A)<=abs(q_T)<=1$, with $A>=1$ fixed,
- the largest two levels are complete and equal
  to $s,s+h$, with $n^(-L)<=h<=n^(-B_0)$,
- all levels and all other gaps between levels
  are at least $n^(-A)$,
- the sum of any four distinct signed parameters
  has modulus at least $2n^(-L)$ unless the four
  constitute two complete levels.

Here $B_0$ is sufficiently large depending only
on $A$, then $L>=B_0$ is any fixed constant.
Take $n$ sufficiently large in terms of $A,L$.

*Theorem 1.* If every remaining level is at most
$(1-r)s$ for some $n^(-A)<=r<=1$, the number of
isolated real equilibria of
$
                 sum_T q_T frac(x-p_T,norm(x-p_T)^3)=0
$
in all of space off the sites is at most
$
           exp(O_(A,L)((log n)^2 /sqrt(r)))                    quad (1)
$
when $(log n)/sqrt(r)<=n$. If the levels below
$s$ lie in a fixed number of intervals of length
$s n^(-epsilon)$ with fixed $r,epsilon>0$, the
bound is *polynomial* with constants also depending
on these data.

Both estimates count all real equilibria unless
all levels are complete and the two charges on
every level sum to zero. They hold for arbitrary
signs and for arbitrarily small nonzero departures
from that symmetry.

#pagebreak()
= Why a loop is needed

The upper pair of levels can be a very small
part of the array. For instance, in (1) one can
have a linear number of complete levels in each
of several fixed intervals below $s$ and no
other hypotheses on the charges. At fixed $r$
the estimate is quasipolynomial. Even
$r=n^(-2+epsilon)$ gives a subexponential count.

We use a polynomial in one quotient of two
evaluations of the distance quadratic in $T^2$.
It separates the physical region from contacts
involving neither of the top levels. This is
related to the reciprocal polynomials in #ms.
There a lower bound on an individual charge sum
protects the denominator.

Here the denominator may vanish at the limiting
contact of *both* top levels. Its numerator then
vanishes as well. The quotient stays under control
on solutions, and a smaller distance cutoff suffices.

It remains to treat contacts using only one top
level. At one such contact we may have two nearly
cancelling charge pairs and many more in the
rest of the array. We use the loop of #ig in a
different system of equations. A nearby level
produces a cubic branch. Its contribution enters
both angular equations, with a small coefficient
in one of them. Continuing around the branch
forces two separate tests on the same two charge
sums. The moment argument of #pp finishes the
estimate.

We give a general criterion, including a local
lemma that needs the stronger separation from
just the two incident levels. All arguments are on paper.

#pagebreak()
= General data

Use the strength bounds of page one and distinct
levels $u_l=a_l^2$ with $0<a_l<=1$. Include at
least two complete levels $j_0,k_0$ with
$
    u_(j_0)=s, quad u_(k_0)=s+h,
           quad n^(-L)<=h<=n^(-B_0).
$
They need not be the top levels. Keep the other
gap and size conditions of page one.

For quartets of distinct signed parameters with
sum of modulus at most $n^(-L)$ use either of
the following assumptions.

+ Every tested quartet consists of two complete
  levels. Use $delta=1$.
+ Write $h_*$ for the largest gap of the ordered
  $arccos T$ including $0,pi$. Use
  $C N h_* log n<=delta<=1$ and require
  $
       min_(epsilon in {1,-1}^I)
         abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta
  $
  on every tested quartet $I$ of any other type.

Here $N$ is a size parameter on the next page.
The constant $C$ is sufficiently large after
all the fixed exponents there. The distinct
signed parameters, even including missing
reflections, have gaps at least $n^(-L-2)$
by the level conditions.

Define
$
        R(v)=v^2+(1-2Y)v+D, quad
        G=frac(s,h) (frac(R(s+h),R(s))-1) .
$
At a physical position $(X,Y,Z)$ use
$D=X^2+Y^2+Z^2$. We will work mostly with
independent complex coefficients $X,Y,D$.

#pagebreak()
= A polynomial test on a finite list

Fix $D_0>=1$ and $1<=N<=n$. Omit a set $E$ of
at most $min(N,n/100)$ complete levels other
than $j_0,k_0$. For each two distinct complete
levels outside $E$ and the two distinguished
levels put
$
 g_(i j)=s(
       frac(1,s-u_i)+frac(1,s-u_j)+frac(h,(s-u_i)(s-u_j))
                                                    ) .
$
This is $G$ for $R(v)=(v-u_i)(v-u_j)$.
Suppose there is a univariate polynomial $p$ with

- degree at most $D_0 N$ and coefficient sum in
  absolute value at most $n^(D_0 N)$,
- $abs(p)>=1$ on the real interval $[-7/4,7/4]$,
- $abs(p(z))<=n^(-1-abs(E))$ for
  $abs(z-g_(i j))<=n^(-D_0)$ at every tested pair.

*Theorem 2.* With the hypotheses on page three
and this test, the count of isolated real
equilibria is at most
$
                     n^(O_(A,L,D_0)(N/delta)).                 quad (2)
$
The same exception as on page one applies to
counting all roots. Outside that exception the
off-plane estimate includes complex local
multiplicities on the positive lifts. Constants
in the conditions on $n$ and $C$ may depend on
$A,L,D_0$. The lower requirement on $B_0$ still
uses only $A$.

In particular the count is subexponential if
$N log n=o(n delta)$. The test allows one to
spend extra degree on a list with exceptional
levels. No polynomial needs to be small at
contacts meeting a distinguished level.

#pagebreak()
= Verifying the test at the upper end

At a physical position put $y=Y-s$. Then
$
    G=frac(s(1+h-2y),R(s)), quad R(s)>=s+y^2 .
$
Hence
$
       abs(G)<=frac(1+h+sqrt((1+h)^2+4s),2)<=7/4.
$
This follows by maximizing the quotient with
$abs(y)$ in place of $-y$.

Assume now that apart from $E$ and the
distinguished levels all complete levels lie
at or below $(1-r)s$ with $n^(-A)<=r<=1$.
Thus $2<=g_(i j)<=3/r$ since $h<=r s$ by the
choices of powers. Use
$
             N=ceil(frac((1+abs(E))log n,sqrt(r)))<=n .
$
Map $[2,3/r]$ affinely and increasingly to
$[-1,1]$ by $z mapsto l(z)$. For $z<=7/4$,
$l(z)<=-1-c r$ for an absolute $c>0$. Divide
$T_(d)(l(z))$ by $abs(T_(d)(l(7/4)))$ with
$d=ceil(C_1 N)$, using the Chebyshev polynomial
of the first kind. The quotient has modulus
at least one on the physical interval. Its
denominator is at least $n^(3(1+abs(E)))$
for sufficiently large $C_1$ by
$T_(d)(cosh t)=cosh(d t)$.

In disks of radius $n^(-6)$ at the $g_(i j)$
the numerator has modulus at most two for large
$n$. Indeed $l(z)$ is within $O(n^(-6))$ of
$[-1,1]$. The two roots of
$v^2-2l(z)v+1=0$ are within $O(n^(-3))$ of the
unit circle by evaluating the real-center
polynomial there. Their $d$-th powers average
to the numerator. The polynomial coefficient
bound follows from the recurrence. This proves
(1) by (2), taking $E$ empty.

#pagebreak()
= A fixed number of intervals

If $r$ is fixed and there are at most $b$
intervals as on page one, pick a representative
among the tested levels in each nonempty interval.
For the $b(b+1)/2$ or fewer pairs of representatives,
allowing repetition, take the values $v$ of the
formula for $g_(i j)$. Every tested value is within
$O_(r)(n^(-epsilon))$ of one such $v$ by the
denominator bounds. Each $v>=2$. Thus
$
                    product_v frac(v-z,v-7/4)
$
has modulus at least one on the physical interval
and at most $O_(r,b)(n^(-epsilon))$ in disks of
radius $n^(-epsilon)$ at the tested values.
A fixed power gives the test on page four for
$E$ empty, $N=1$ and a suitable $D_0$. This proves
the polynomial assertion of Theorem 1.

For example take $s=3/4$ and $h=n^(-B)$ with
$B>=B_0$ a fixed integer. Put the other
$n/2-2$ complete levels in intervals of length
$n^(-2)$ about a fixed finite list of points of
$(1/8,1/2)$. One can keep all other gaps at least
$n^(-6)$ and use $L=B+10$ after taking
$A>=6$. Indeed take independent uniform levels
in the intervals. The probability of any smaller
gap is $O(n^(-2))$ by summing over pairs. Each
unintended quartet using a lower level without
its partner has probability $O(n^(2-L))$ of
having sum smaller than $2n^(-L)$, by conditioning
on the other levels and changing variables to
the square root. If none is used without its
partner, the only remaining unintended case
uses the two upper levels once each and a full
lower level. The difference of the two upper
square roots exceeds $2n^(-L)$. This checks
existence for all large even $n$.

#pagebreak()
= The complex equations

The #pc gives a polynomial count of all in-plane
equilibria by the parabola order. With exact
opposition at every level use #rs for the off-plane
estimate. Its gap and strength assumptions hold
with increased fixed exponents by page three,
including the mesh requirement when used. Thus
we may assume at least one noncancelling level.

For an absent sign at a level use zero in the
definition
$
       q_(l,plus.minus)=d_l plus.minus b_l, quad
       sigma=max_l abs(d_l)>0, quad D_l=d_l/sigma,
                         quad A_l=a_l b_l .
$
Vary strengths only at actual labels, with
independent complex disk parameters
$
     q'_T=(1+z_l)q_T+sigma y_T, quad T=plus.minus a_l .
$
Again zero-fill the absent signs. Use the same
notation with primes for the deformed coefficients,
dividing by the original $sigma$. Thus $abs(D'_l)<=2$
on small disks. Take inverse polynomial radii
about zero so $abs(q'_T/q_T)$ stays between
$1/2$ and two, and allow further shrinkage by
fixed powers.

Write $Q(T)=R(T^2)-2 X T$. Use the system
$
      r_T^2=Q(T)!=0, quad
               sum_T frac(q'_T,r_T^3)(1,T,T^2)=0 .            quad (3)
$
The three sums are derivatives up to fixed
nonzero factors of $V=sum_T q'_T/r_T$. At
$Z!=0$ the change to $X,Y,D$ is regular, and
the positive lifts give the physical roots with
two choices of height. We use all signs for
the complex equations.

#pagebreak()
= A local problem

In estimates write $P$ for changing polynomial
bounds in $n$ with powers depending on the fixed
data. Use $P_0$ for such bounds using only $A$.
The choice of $B_0$ will use just the latter.

Take complete levels $i,j$ and a third complete
level $k$. For the local argument assume
$
   0<abs(u_k-u_j)<=n^(-B_0), quad
   max(abs(d_i),abs(d_j))<=n^(-K),
$
where $K$ can be taken arbitrarily large after
$L$. Require the other gaps from $i,j$ to be
at least $n^(-A)$. For this argument allow
arbitrary gaps elsewhere provided they and
$abs(u_k-u_j)$ are at least $n^(-L)$.
Consequently $abs(A_i),abs(A_j)>=1/P_0$.
We will use the result with $j,k$ the two
distinguished levels in either order.

Near $X=0$, $R(u_i)=R(u_j)=0$ put
$
   R(u_j)=t^2, quad R(u_i)=t^2 w^2, quad X=t^2 x .
$
Here $x$ is a local scalar. With
$
  alpha_l=frac(u_l-u_i,u_j-u_i), quad
  L_l=(u_l-u_i)(u_l-u_j), quad H=L_k,
$
we have
$
    R(u_l)=L_l+t^2(alpha_l+(1-alpha_l)w^2).
$
Thus $1-alpha_k=O(P_0 abs(H))$ and
$abs(H)<=n^(-B_0)$. All exterior $abs(L_l)$
except $abs(H)$ are at least $1/P_0$.
At each exterior level choose either square
root $s_l$ of $L_l$, common to both signs
when present. Missing radicals can always
be filled in analytically near this center.

#pagebreak()
= Solving the angular and odd rows

At levels $j,i$ take roots
$
       t sqrt(1 minus.plus 2a_j x), quad
       t w sqrt(1 minus.plus 2 a_i x/w^2)
$
respectively, with square root factors one at
$x=0$. Write
$
     f_j=sum_(T) alpha_l q'_T/r_T^3, quad
     f_i=sum_(T) (1-alpha_l) q'_T/r_T^3, \
                  g=sum_T T q'_T/r_T^3
$
where $l$ belongs to $T$. These rows are an
invertible linear combination of (3).
Choose any root $w_*^3=-A_i/A_j$. Then
$
                        t^3 f_j=t^3 g=0                       quad (4)
$
after analytic extension determines $x,w$
uniquely near $0,w_*$, holomorphically on
fixed inverse polynomial disks for $t$ and
the parameters.

Indeed at $t=0$ with the original odd parts
and zero active even parts the rows are
$
     6 A_j x+O(P_0 x^2), quad
        2 A_i/w^3+2 A_j+O(P_0 x^2).
$
The derivative has inverse norm at most $P_0$.
The rows and all first two derivatives in $x,w$
are bounded by $P$ in small inverse polynomial
disks by the exterior gaps and the bounds on
$w_*$ and its inverse. Multiply by the inverse
linear part and shrink the balls so the
nonlinear part has Lipschitz constant at most
$1/2$. By the implicit contraction, taking $K$
large and shrinking the input and $t$ disks,
we obtain the stated graphs. At zero in the
original input the same construction uses
only $P_0$ estimates.

#pagebreak()
= The scalar claim

On a graph of (4) let
$
                      rr(t)=t^3 f_i/sigma .
$
On the disks, shrinking by a fixed factor if
needed, $abs(rr)<=P$ uniformly. Indeed with
$w$ fixed at its graph value, $t^3 f_j$ at
$x=0$ is $O(P sigma)$ by agreement at each
level and the bound on $D'_l$. Its derivative
in $x$ stays close to $6 A_j$, so
$abs(x)<=P sigma$. The same evaluation and
an upper derivative bound for $t^3 f_i$ prove
the assertion.

*Local lemma.* At the original input for every
choice of exterior signs and $w_*$, on any
sufficiently small disk of fixed inverse
polynomial radius about zero,
$
                       sup abs(rr)>=exp(-P) .                quad (5)
$
The polynomial may depend on the power in
the disk radius. It is independent of $sigma$
and the relative sizes of the $D_l$.

To prove this suppose that $abs(rr)<=exp(-M)$
on that disk for $M$ a sufficiently large
fixed power of $n$. The power will be chosen
last. In particular Cauchy estimates through
order three allow multiplication of this
bound by any of the fixed polynomials used
for the initial disks.

We first prove
$
                   abs(d_k)<= P_(0)(n^(-K)+abs(H)^(3/2)).     quad (6)
$
This absolute bound will make $A_k$ substantial.
The argument to follow will also force an
estimate on $d_i,d_j$ relative to $sigma$.

#pagebreak()
= A third-order calculation

In this and the next five steps use the original
strengths. The internal parts of $t^3 f_j,t^3 f_i$
are
$
     J(x)=sum_(±) frac(d_j±b_j,(1 minus.plus 2a_j x)^(3/2)),
   \
     I(x,w)=sum_(±) frac(d_i±b_i,(w^2 minus.plus 2a_i x)^(3/2))
$
using roots near one and $w$ respectively.
Write $x_a,w_a$ for coefficients of the graphs
at order $a$. We have
$
   abs(x_0)+abs(w_0-w_*)<=P_0 n^(-K).
$
In particular the following estimates hold
at $(x_0,w_0)$ by the displayed formulas.
$
  abs(J'),abs(I_x)>=1/P_0, quad
  abs(I_w)<=P_0 n^(-K) .
$
The graphs have no linear or quadratic terms
since the exterior enters with $t^3$. The
explicit cubic coefficients in (4) at fixed
$x,w$ are bounded by $P_0 abs(H)^(-3/2)$.
Inverting the internal derivative gives
$
           abs(x_3)+abs(w_3)<=P_0 abs(H)^(-3/2).
$
The two angular equations, the second with the
residual bound, now give
$
  J' x_3+2 alpha_k d_k/s_k^3 &=O(P_0), \
  I_x x_3+I_w w_3+2(1-alpha_k)d_k/s_k^3 &=O(P_0).
$
Here $P e^(-M)$ was absorbed into one. Eliminate
$x_3$. The factor
$1-alpha_k-alpha_k I_x/J'$ has modulus at least
$1/P_0$ for $B_0$ large. This proves (6).
In particular $abs(A_k)>=1/P_0$ by the strength
and level margins, for $B_0,K$ large.

#pagebreak()
= A loop and its disks

Put
$
    b=A_k/A_j, quad rho^3=-1/b, quad
          v=rho zeta, quad t=frac(s_k v,sqrt(1-v^2)).
$
Choose a nonreal $rho$ and start the square
root at one. The ratio $b$ is real with
$abs(b),1/abs(b)<=P_0$. Follow the real segment
from $zeta=0$ to $1-r_0$, the positive circle
about one of radius $r_0=1/100$, then the
reverse segment.

As on page nineteen of #ig the three functions
$
   1-v^2=1-rho^2 zeta^2, quad
   1+b v^5=1-rho^2 zeta^5, quad
   1+b v^3=1-zeta^3
$
have moduli between a positive absolute constant
and $P_0$ on a chain of $O_(A)(log n)$ disks,
also on fourfold enlargements. Indeed $rho^2$
has argument $±2pi/3$, and the first two
functions are nonzero even on the disk of
radius $2r_0$ about one. On the segment use
radii a small absolute multiple of
$
           min(r_0,abs(zeta)+min(1,1/abs(rho))).
$
This keeps the argument separation in small
relative disks. On the initial scale one uses
instead the uniformly bounded variation after
rescaling by $min(1,1/abs(rho))$. On the circle
use the same rule. Steps of one eighth the
current radius give the stated length.

Consequently $t$ returns to its original germ,
but the comparison solution
$
           w^3=frac(-A_i,A_(j)(1+b v^3))                      quad (7)
$
starting at $w_*$ returns to a different cube
root. The last denominator has a single simple
zero inside the circle. On the disks $w$ in
(7) and its inverse are bounded by $P_0$.

#pagebreak()
= The two actual equations on the loop

On the enlarged disks $abs(t)<=P_0 abs(H)^(1/2)$.
For $k$ use the radicals
$
   frac(s_k,sqrt(1-v^2)) sqrt(U minus.plus 2a_k v^2 x),
      quad U=1+(1-alpha_k)(w^2-1)v^2 .
$
Indeed $t^2/(H+t^2)=v^2$. Use roots near one
in the second factor. For the other exterior
radicals the relative changes in their squares
from $L_l$ are $O(P_0 abs(H))$. Thus on balls
of radii $1/P_0$ in $x,w$ about zero and the
continued value in (7), the rows in (4) and
$t^3 f_i$ and their first two derivatives in
$x,w$ are bounded by $P_0$.

At $x=0$ the contributions of $k$ to $t^3 f_j$
and $t^3 g$ are exactly
$
             2 alpha_k d_k v^3 U^(-3/2), quad
                      2 A_k v^3 U^(-3/2).
$
Since $U=1+O(P_0 abs(H))$, at the comparison
points the first row is
$O(P_(0)(n^(-K)+abs(H)^(3/2)))$ by (6).
Its $x$ derivative is
$
       6 A_j+6 alpha_k A_k v^5 U^(-5/2)
             + O(P_0 abs(H)^(5/2))
         =6 A_(j)(1+b v^5)+O(P_0 abs(H)) .
$
Its $w$ derivative costs at most $P_0 abs(H)$.
The second row differs from
$
              2 A_i/w^3+2 A_(j)(1+b v^3)
$
by $O(P_0 abs(H))$, also in the $w$ derivative.
The triangular comparison and the lower bounds
on page twelve therefore give inverse derivative
norm at most $P_0$ for (4).

#pagebreak()
= Returning with a new cube root

Apply contraction as on page nine using the
derivative at the comparison points. Choose
radii $1/P_0$ small enough for Lipschitz constant
$1/2$ after linear inversion and less than a
tenth of the comparison root separation. The
errors are absorbed for $B_0,K$ large solely in
terms of $A$. The actual solutions stay within
$
                    P_(0)(n^(-K)+abs(H))
$
of their comparison points. Uniqueness gives
continuation on overlaps. At zero all exterior
signs return by the square root formulas. The
returned $w$ is near a different cube root and
the returned $x$ is $x_0$ by uniqueness of the
small solution of $J=0$.

The argument on page ten still gives
$abs(x)<=P_0 sigma$ on the chain. In fact the
$k$ terms at $x=0$ have the bounded factor
$v^3 U^(-3/2)$ multiplying $2d_k$ in the angular
sums, apart from the bounded interpolation
coefficients. The $x$ derivative of the first
row in (4) stays close to its nonzero comparison
value at each center. Thus $abs(rr)<=P_0$
throughout.

The initial smallness $e^(-M)$ holds on a disk
in $zeta$ of inverse polynomial radius by the
formula for $t$. To increase this disk to the
first chain disk costs $O(log n)$ in the
negative exponent by the three-circle theorem.
From disk to disk the same theorem costs a fixed
factor, using half the next radius inside the
present disk and the fourfold enlargement
outside. The consecutive radius ratios are close
to one. With $O_(A)(log n)$ disks we therefore
obtain at the returned zero
$
                         abs(rr)<=P exp(-M/P).                 quad (8)
$

#pagebreak()
= The active even parts

Use $w_0$ and the returned value $w'_0$ at
$t=0$. For either $w$ the residual bound gives
$
    abs(2d_i+6 A_i x_0/w^2)
          <=P sigma exp(-M/P)+P_0 abs(x_0)^2
$
by multiplying $I$ by $w^3$. The two values
of $1/w^2$ are separated by at least $1/P_0$.
Subtract and absorb the quadratic error using
$abs(x_0)<=P_0 n^(-K)$. Substitution back and
$J(x_0)=0$ give
$
        abs(x_0)+abs(d_i)+abs(d_j)
                          <=P sigma exp(-M/P).                 quad (9)
$
It matters here that the absolute estimate on
$d_k$ was enough to run the loop. The factor
$sigma$ in (9) is available even if every even
part is extremely small.

Set $d_i=d_j=0$ without changing $sigma$ in
the normalization. For $M$ large some exterior
$abs(D_l)=1$. On the original small disk the
two rows (4) change by at most the right side
of (9) up to polynomial factors. Their solutions
and the remaining unnormalized row change by
at most the same order, by uniform contraction.
Thus for the modified graph
$
                    sup abs(rr)<=P exp(-M/P).                  quad (10)
$
All odd strengths are unchanged.

For every initial choice of exterior signs
the sum
$
                         2 sum_(l!=i,j) A_l/s_l^3             quad (11)
$
has modulus at least $1/P_0$. Indeed its $k$
term has modulus at least $abs(H)^(-3/2)/P_0$
by (6) and the other terms together cost $P_0$.
This is the needed starting coefficient of the
odd exterior potential.


#pagebreak()
= Returning to the stationary scalar

We detail the change of chart to use pages
seven through thirteen of #pp. Use the modified
graph and put
$
       T_*=t w(t), quad c=w_*^(-2), \
   R(u_i)=T_*^2, quad R(u_j)=T_*^2(c+z), quad
                          X=T_*^2 y .
$
The signed radical near level $i$ now starts
with $T_*$, and that near level $j$ with
$T_* /w_*$. The change from $t$ to $T_*$ has
derivative $w_*$ at zero. By the polynomial
upper bounds on the initial disk and Cauchy
estimates it admits an inverse on an inverse
polynomial disk by contraction.

At fixed $T_*$, the two transverse derivatives
of $p_*=T_* V$ in $y,z$ are $T_*^3 g$ and
$-T_*^3 f_j/2$. Thus we are on precisely the
stationary graph in #pp. Its initial ratio
$1/w_*$ has cube $-A_j/A_i$. With $p_*$ now
denoting its stationary value, differentiation
gives
$
          frac(T_* p'_* -p_*,sigma)
                       =-frac(T_*^3 f_i,sigma)=-w(t)^3 rr(t).
$
Indeed the partial derivative of $V$ in $T_*$
at fixed $y,z$ is
$
   -T_* f_i-T_(*) (c+z)f_j + 2T_* y g .
$
These identities extend across zero after
multiplication by the indicated powers and
stationary substitution.

Equation (11) is $H_(0)(0)$ of #pp for this
orientation. The proof there is local, uses
the specified exterior choices individually,
and applies with either order of the levels.
Here are details ensuring it also applies in
the presence of singletons.

#pagebreak()
= The moment estimate with missing sites

Interpolate the even parts from zero to
$sigma D_l$ on the exterior, including both
formal radicals at every singleton. The absent
charge need only be zero at the endpoint.
Throughout the interpolation the same stationary
graph exists on an inverse polynomial disk.
Indeed the active data are fixed and all
exterior terms carry a factor $T_*$ in $p_*$.
At zero amplitude the stationary value vanishes
by oddness in $y$. Hence
$
   f=frac(p_*,sigma T_*)=integral_0^1 F dif theta,
   quad F=sum_(l!=i,j) D_l (1/r_(l,+)+1/r_(l,-))
$
with radicals on the stationary graphs for
even parts $theta sigma D_l$. This follows by
differentiation at stationarity.

Put $U=T_*^2$, $Z_*=T_*^2 z$, $B=X^2$. By
the calculation of #pp, (7) and (11), here
with nonzero initial coefficient (11),
$
             Z_* = beta T_*^5+O(T_*^6), quad B=O(T_*^10)
$
with $abs(beta)>=1/P$ independent of $theta$.
Indeed the $y$ derivative of the internal
potential at $y=0$ is
$2(A_i+A_(j)(c+z)^(-3/2))$ with nonzero
derivative in $z$. The exterior $y$ derivative
starts with (11) times $T_*^3$. Both $y,z$
start in order three by the two equations.
This proves the asserted coefficient.

For the exterior put
$
    mu_l=alpha_l/L_l, quad
    lambda_l=(1-alpha_l)/L_l+c mu_l, quad
    cal(D)(P)=sum_(l!=i,j) frac(2D_l,s_l)P(lambda_l,mu_l).
$
Then $F$ is the even expansion in $X$ obtained
from increments
$lambda_l U+mu_l Z_* minus.plus 2a_l X/L_l$
in the inverse square roots.

#pagebreak()
= Finishing the local lemma

Replace $cal(D)$ by
$cal(D)'=cal(D)-f(0) "ev"_0$, subtracting
evaluation at the origin. This gives the
expansion of $f-f(0)$. As on pages nine and
twelve of #pp, the relation at all these nodes
$
 c mu^2=lambda mu+frac(lambda+(1-c)mu,(u_j-u_i)^2)
$
reduces the expansion to moments of
$lambda^p,mu lambda^p$. For $0<=p<=n$, the
coefficients at $2p,2p+5$ in $T_*$ give these
two moments in order, up to earlier terms and
the respective nonzero diagonal factors
$
      binom(-1/2,p), quad beta (p+1) binom(-1/2,p+1).
$
Indeed a term $U^a Z_*^b B^d$ costs order at
least $2a+5b+10d$ and has moment degree
$a+b+2d$ by the homogeneous identity on page
nine there. At odd order the only term of
degree $p+1$ or larger is $U^p Z_*$. This
calculation includes $p=0$ with the constant
already removed.

By (10) and page sixteen, $T_*^2 f'$ has
modulus at most $P exp(-M/P)$ on the disk.
Thus all these coefficients, and then all
moments in the list, have modulus at most
$exp(-M/P+P)$. In fact Cauchy estimates, conic
reduction and diagonal inversion through these
orders cost at most $exp(P)$ even repeated
$O(n)$ times, as on page thirteen of #pp.
Reducing powers of $mu$ and interpolating at
the distinct $mu_l$ and zero costs the same
since
$mu_l=1/((u_j-u_i)(u_l-u_j))$ with polynomial
separation. Hence all $abs(D_l)$ on the exterior
are at most $exp(-M/P+P)$, contradicting their
maximum. This proves (5).

#pagebreak()
= Approaching the contacts

Return to (3) on the input disks. Write
$
 S=max(1,abs(X),abs(Y),abs(D)), quad
 u=abs(X)/S, quad d=min_T abs(Q(T))/S .
$
For sufficiently small $d$ a unique quartet has
all four $abs(Q(T))$ between $d$ and $P d$, all
other moduli are at least $1/P$, and $S<=P$.
These facts use only fixed polynomial powers
independent of $N,delta$ and later cutoffs.
Indeed any three columns $(1,T,T^2)$ have
inverse norm at most $P$. Thus the smallest
modulus forces three others comparably small
by (3). Interpolate the monic quartic at these
four nodes to obtain
$
             Q(v)=product_(T in I)(v-T)+O(P S d)
$
in coefficients. Absorb the error to bound
$S$, and use the gaps at all other labels.
The missing cubic coefficient tests the quartet
sum of page three. No physical solution has
$d$ this small by the four small distances
and the site gaps.

If $u$ is sufficiently small as well, the
quartet consists of two complete levels. Indeed
the values at the reflected nodes are small
by the linear coefficient, and by interpolation
and the gaps on the completed list no reflection
can be missing. For the resulting levels $i,j$
we have
$
        R(v)=(v-u_i)(v-u_j)+O(P d), quad u<=P d .              quad (12)
$
This last estimate also holds for any such
quartet regardless of the assumption on $u$.

Use $tau=n^(-F)$ with $F$ a sufficiently large
fixed power, to be chosen after the local
estimates. All assertions above about small $d$
hold up to $2tau$.

#pagebreak()
= Contacts with one distinguished level

In an inner region $u<=2eta$ we will use only
$d>=tau_c/2$ where
$
                tau_c=n^(-F_c N), quad eta=n^(-G_0 N)
$
for fixed $G_0$ sufficiently large after $F_c$.
Require agreement in every complete level,
meaning $abs(r_(l,+)/r_(l,-)-1)<1/2$. This is
locally constant since all ratios of squares
are within $O(eta/tau_c)$ of one. Physical
lifts have agreement. Also $abs(R(u_l))$ is
comparable with either corresponding $abs(Q(T))$.

Suppose now $d<=2tau$ and just one of $j_0,k_0$
occurs. Name that level $j$, the other one $k$,
and the second contact level $i$. If either
active $abs(d_l)>n^(-K)$ at the input, the
collar $tau/2<=d<=2tau$ has no such agreeing
lift for sufficiently small parameter radii
and large $F$. Indeed each angular row $f_i,f_j$
has only one active level. Its two terms after
multiplication by a corresponding active radical
cubed sum to
$
                      2d'_l+O(P eta/tau)
$
on this collar. The exterior costs $P tau^(3/2)$
after multiplication. Take the parameter changes
smaller than $n^(-K)/4$ in $d_l$, proving the
exclusion.

Otherwise (5) applies. All agreeing lifts with
$
                 tau_- /2<=d<=2tau, quad tau_-=n^(-F')
$
are covered by the graphs of page nine. Here
$F'$ is a fixed large power after $F$ and
before $F_c$. We verify the coverage next.

#pagebreak()
= Signs and chart sizes

In the last case $abs(t)^2=abs(R(u_j))$ lies
between $d/P$ and $P d$. Take the root $t$
consistent with the two agreeing radicals.
Then $abs(x)<=P eta/tau_-$, and $w$ and its
inverse are bounded by $P$ from the corresponding
estimate on $R(u_i)$, with sign fixed by the
radicals at $i$. In the odd row
$
        0=t^3 g=2 A_i/w^3+2 A_j
             +O(P(d^(3/2)+abs(x)+max_l abs(A'_l-A_l))).
$
Here changes in the active factors due to
$x$ use the bounds on $w$ and its inverse,
and exterior terms use (12). The right side
localizes $w$ to a small neighborhood of one
of the three choices on page nine by taking
the input radii sufficiently small and $F$
sufficiently large. For example factor the
cubic after clearing $w^3$ and use its separated
roots. The exterior radicals are uniquely
specified by their signs at the contact, using
(12) and agreement. This proves coverage by
uniqueness of the small solutions.

Set $K$ and the input disk powers after $A,L$
for the contraction, the collar exclusion and
this coverage. Take $F$ large enough also for
the bounds involving the finite list on page
four below. Choose $r_*=n^(-F_*)$ sufficiently
small after $F$ so $abs(t)>=3 r_*$ at $d>=tau$
in these charts, and the charts exist for
$abs(t)<=4r_*$. Then choose $F'$ sufficiently
large so $abs(t)<=r_* /2$ near $d=tau_-$.
The scalar bound (5) is available on
$abs(t)<=r_* /2$. All these choices are
independent of $N$ and $delta$.

The cuts at $tau_c$ will occur only in cases
not needing these graphs.


#pagebreak()
= The inner multiplier

Use the increasing cycle of actual parameters
and put
$
        Y_0=product_(T arrow.r T') abs((1+r_T/r_(T'))/2),
        quad R_0=(product_T abs(Q(T)))^(1/n) .
$
At positive lifts $Y_0>=1$ by arithmetic and
geometric means. Everywhere on (3)
$
             Y_0<=P d^(-2), quad R_0/S>=d^(4/n)/P.             quad (13)
$
For $d$ small the four moduli of the quartet
are comparable up to polynomial powers.
Each entering edge costs at most $P d^(-1/2)$.
The exterior ratios together cost $P$, by the
bounded number of crossings at every modulus
threshold for the degree-eight polynomial
$abs(Q(T))^2$ of real $T$. This bounds their
total logarithmic variation by $O(log n)$.
The same argument without deletions works if
$d>=1/P$. The other assertion follows from
the exterior lower bounds.

Use the multiplier
$
 B=n^(C_(2)(1+abs(E))) abs(p(G))^b
         product_(l in E union {j_0,k_0})
                            abs(Q(a_l)/R_0)^8 ,               quad (14)
$
with $C_2$ sufficiently large and $b$ a large
fixed integer chosen below. This $b$ is unrelated
to the odd charges. On the selected region of
page twenty $R(s)$ is nonzero, so $log B$ is
subharmonic along holomorphic solution disks,
allowing value $-infinity$. The denominators
involving $R_0$ have harmonic logarithms.

At every physical solution $B>=1$ by the
uniform lower bound on $d$, the physical bound
on $G$ and the test on page four.

#pagebreak()
= Three distance cutoffs

For $d<=2tau$ in the selected region use the
following cases, which are locally distinct
by uniqueness of the quartet.

+ *Neither distinguished level, no level in $E$.*
  Here $G=g_(i j)+O(P d)$ by (12) and the gaps.
  Choose $F$ large enough to use the test on
  $tau/2<=d<=2tau$. All factors in $B Y_0$
  except $abs(p(G))^b$ cost together at most
  $n^(C_(3)(1+abs(E)))$ there by (13), with $C_3$
  fixed after $F,C_2$. Hence take $b>C_3+2$
  so $B Y_0<=n^(-2)$. Cut at $tau$.
+ *Both distinguished levels, or neither but a
  level in $E$.* Now $abs(G)<=P$ throughout,
  also for $d$ much smaller than $tau$.
  For the two distinguished levels this uses
  comparability of $abs(R(s)),abs(R(s+h))$
  with $d$ up to $P$. Otherwise it follows
  from the exterior lower bound at $s$. Thus
  $abs(p(G))^b<=n^(C_4 N)$ independent of $F_c$.
  At least one numerator in the product (14)
  is small. It follows from (13) that
  $
        B Y_0<=n^(C_5 N)d^(6-32(abs(E)+2)/n) .
  $
  The exponent of $d$ exceeds four. Choose
  $F_c$ sufficiently large after $F'$ and
  $C_5$ to give $B Y_0<=n^(-2)$ near $tau_c$.
  Cut at $tau_c$.
+ *Just one distinguished level.* Use the
  exclusion or the graph on pages twenty and
  twenty-one even if the other level is in
  $E$. Cut at $tau$ in the exclusion case.
  In the graph case use a smooth transition
  before reaching $tau_-$.

#pagebreak()
= A logarithmic weight

Wherever (14) is needed above these cuts,
$
                         B<=n^(C_6 N).                         quad (15)
$
Indeed in the first and third cases of page
twenty-three and above $2tau$ we need only
$d>=tau_-$, hence $abs(G)<=P$. In the second
case the bound on $G$ remains true down to
$tau_c$. The costs of all the $R_0$ denominators
are then covered by (13) since $N<=n$.

Take
$
              V_1=(log(B Y_0)+1/4)_+
$
at $d>=2tau$ and in all the cases above their
cuts, except in the smooth transition case,
where for $tau_-<=d<=2tau$ use
$
  V_1=(log(B Y_0)+1/4-C_7 N (log n) chi(abs(t)/r_*))_+ .
                                                                    quad (16)
$
Here $chi$ is smooth, nonnegative, one through
radius one and zero beyond two. At zeros of
the product set the positive part to zero.
Take $C_7$ large after (15) and $F'$ so that
(16) vanishes near $tau_-$ by (13). The
correction also vanishes near $2tau$ by the
choice of $r_*$. Thus the formulas glue,
taking zero below every indicated cut.

We use this inner weight only for $u<=eta$
and agreement on complete levels. The contact
variable is unambiguous for this purpose
since $abs(t)^2=abs(R(u_j))$. The weight is
continuous on the selected part and
$
          V_1<=(n^(2C_6 N) Y_0^2-1/2)_+
$
by the elementary inequality
$log y+1/4<=y^2-1/2$ for $y>0$. At physical
lifts on this part $V_1>=1/4$.

#pagebreak()
= The outer weight

Use pages twelve through fourteen of #ms.
We specify the scales to check that the outer
argument there still applies. Take $G_0$ large
after $F_c$ and all earlier choices. Use
$
         U_1=((n^(M_0 N) W^4 J Y_0)^2-1)_+,
         quad W=abs(X)/R_* ,
$
where $M_0$ is sufficiently large after
$G_0,C_6$. In the first quartet alternative
take $R_*=R_0$, $J=1$. In the angular case
use the angular geometric mean and the
multiplier on page twelve there, with degree
$
                  k=ceil(frac(K_1 N log n,delta)).
$
Take $K_1$ sufficiently large after $M_0$
and the mesh constant $C$ after $K_1$.

In that proof use $tau$ as here and $tau_c$
for the smaller threshold $tau_*$ there.
To distinguish the two outer cutoffs take
$u_0=n^(-L_1)$ small enough that all quartets
at $u<=2u_0$, $d<=2tau$ are reflected. Take
$F$ large after $L_1$ so (12) gives $u<u_0/2$
on every reflected quartet in that range of
$d$. These choices depend only on the initial
margins. The geometry used in #ms holds by
(12) with zero reflection error. In particular
no strength condition is used for the outer
weight.

For $u>=u_0$ cut at $tau$, with $U_1=0$ below.
Indeed on this collar no lifts occur or
$J<=exp(-k delta/16)$ in the angular alternative
there, so $U_1=0$ for $K_1$ sufficiently large.
The other factors except $n^(M_0 N)$ cost only
$P$ there. Near $u=u_0$ one has $d>2tau$.

#pagebreak()
= The interface and majorant

For $u<=u_0$ cut instead at
$d_*=n^(-F_1 N/delta)$ with $F_1$ large after
$K_1$, giving $d_*<tau_c/4$. Indeed on the
reflected region $d_* /2<=d<=2tau$ one has
$
      W^4 J<=P exp(O(k)) u^4 d^(-1/2)
$
by page thirteen of #ms or directly by (13)
in the first alternative, using $k=0$ there.
Now apply (12),(13), giving $U_1=0$ near
$d_*$. These bounds and the outer bound there
give $U_1<=n^(O(N/delta)) Y_0^2$ wherever used.

The angular lower bound $J>=1$ there holds
at physical positions and on $u<=2eta$,
$d>=tau_c$. The sampling error uses
$k h_(*) (log n+F_c N log n)$, small compared
with $k delta$ by the mesh assumption. Thus
$U_1$ dominates $V_1$ at $eta/2<=u<=2eta$
by page twenty-four and $R_*<=O(S)$. At
physical solutions with $u>=eta$ we have
$U_1>=1$.

Take the maximum of $V_1,U_1$ where the inner
test applies and use $U_1$ elsewhere. The
result $Z_0$ is continuous on the lifts, at
least $1/4$ at physical lifts, and satisfies
$
         Z_0<=n^(O(N/delta)) Y_0^2 bold(1)_(d>=d_*) .           quad (17)
$
This last expression serves as a position and
sign majorant independently of the parameters.
It sums over all signs to at most $n^(O(N/delta))$.
Indeed the edge signs are independent up to
one product condition. Their independent
mean squared factors are
$(1+abs(Q(T)/Q(T')))/4$, so the halvings
cancel the sign count, and variation on the
cycle costs $O(log(1/d_*))$ in the logarithm.

#pagebreak()
= Controlling the Laplacian

The outer weight is subharmonic along holomorphic
disks of solutions by #ms. For the maximum the
only negative Laplacian error comes from (16).
By page nineteen of #pp it is bounded by
$
    C_8 N (log n) r_*^(-2) abs(dif t)^2
     bold(1)_(r_*<=abs(t)<=2 r_*, Y_0>=n^(-C_9 N)) .          quad (18)
$
Use $C_9>C_6+1$ by (15). Here $abs(dif t)^2$
on a disk means squared derivative times area.
The inequality follows by adding a sufficiently
large multiple of $N (log n) abs(t/r_*)^2$
locally to each entry of the maximum on the
band. At a smaller $Y_0$ the transition term
is identically zero locally. All gluing across
cuts uses strict inequalities or local absence
of lifts.

At the original strengths no algebraic curve
of lifts can pass through any selected graph
region of (16). Indeed on the small graph
$t$ must vary by uniqueness, so identical
vanishing of $rr$ would contradict (5). This
applies to every allowed exterior choice.
Therefore along such a curve the weight is
bounded and subharmonic everywhere. Pass to
the compact normalization, extending over
the finite omissions. Some ratio of $Q(T)$
values varies since five evaluations recover
the monic quartic projectively. A zero or
pole forces $d$ to approach zero, where (17)
gives zero. Constancy implies $Z_0=0$ on
the curve. Thus every physical lift being
counted here is complex isolated.

In order to sum (18) on deformed fibers, we
need only the graphs on which its sign threshold
is met somewhere on the input disks. We next
bound their number.

#pagebreak()
= Counting the exterior signs

For each choice of contact levels, there are
three cube roots and one exterior sign per
exterior level, including singletons. We count
these signs for the band (18) over the entire
parameter polydisk simultaneously.

Delete edges of the increasing cycle incident
to the four active labels. Identify the two
vertices in each complete exterior level.
The resulting graph has at most four connected
components. Choose edges forming a spanning
forest, retaining their original orientations
and actual endpoints. The product of any
discarded factors in $Y_0$ is at most $P$ in
the band by logarithmic variation, since
$d>=tau_-$ there.

Further delete forest edges where the modulus
of the factor is below $1/n$. There are at most
$O(N)$ such deletions under (18), hence at most
$n^(O(N))$ lists. The remaining product is at
least $n^(-O(N))$. Its factors change by at
most $n^(-3)$ each when evaluated at the
exterior center radicals $s_l$. Indeed by
(12) on the band their changes are bounded
by $P tau$ with power independent of $F$, so
choose $F$ large enough for this as well.
Thus the center product is at least $n^(-O(N))$.

If there are $m'$ exterior levels, under
independent signs its mean square is at most
$
                        2^(-m') n^(O(N)).
$
Indeed relative signs on a forest are independent
and there are at least $m'-4-O(N)$ edges.
Logarithmic variation at the center on the
exterior costs $O(log n)$ by polynomial gaps
and the quartic test. Markov's inequality now
bounds the number of possible signs, even summed
over choices of edges, by $n^(O(N))$.
Polynomially many contacts and the three
choices of cube root preserve this bound.

#pagebreak()
= Correcting the mean on a disk

There is a good Zariski open set of input
parameters with finite simple fibers continuing
as a full list. Indeed the $y_T$ columns in
(3) have rank three by Vandermonde and
$sigma>0$. Apply the generic finite fiber
argument on page eighteen of #pa, allowing
empty fibers.

Use a good center arbitrarily close to the
original input such that (5) persists with
increased $P$ on every disk $abs(t)<=r_* /2$,
by continuity and finiteness. Take any parameter
line from that center with variable $z$,
$abs(z)<=2$, lying inside the input disks.
Write $T(z)$ for the sum of $Z_0$ on the good
fibers. It is continuous off finitely many
exceptions and bounded by a fixed algebraic
count times the bound in (17). On the unit
disk $Delta T>=-nu$ off the exceptions, with
$nu$ the sum of (18) on these branches. Then
$
       integral_(abs(z)<1) log frac(2,abs(z)) dif nu(z)
                                                    <=n^(O(N)).
$
In fact in a contributing chart, at fixed $t$
in the band Jensen's formula gives
$
   sum_(abs(z)<=1, rr(t,z)=0) log frac(2,abs(z))
                   <=log frac(P,abs(rr(t,0))) .
$
Omit the discrete zeros of the denominator.
Every contributing lift is among these zeros
in $z$ with at most one lift per $t,z$ on a
chart. Changing variables from $z$ to $t$
covers (18) with plane area in $t$, just as
on pages twenty-two and twenty-three of #pp.
Constant branches in $t$ cost zero. On each
circle of the band the right side has mean
at most $P$ by (5) and the Poisson inequality
from the half disk. This costs $P r_*^2$ per
chart before the factor in (18). Page twenty-eight
gives the stated bound.

#pagebreak()
= Returning to the real input

Add the nonpositive potential
$
             frac(1,2pi) integral log frac(abs(z-w),2)
                                            dif nu(w)
$
to $T$ on the unit disk. The result is
subharmonic off the exceptions and extends by
boundedness above. Indeed near good points
$nu$ has locally bounded density and the
potential is continuous. Apply the submean
inequality at zero, discard the potential on
the circles and let radii increase to one.
By the last bound and bounded convergence
$
               T(0)<=av_(abs(z)=1) T(z)+n^(O(N)).
$

Average the parameter line directions with
independent uniform area entries of radius
one quarter the input disk radius. For centers
sufficiently close to the input the double disks
fit, and common rotations preserve this law.
Apply Theorem 1 of #pa to (3) in parameters
$1+z_l,y_T$. Their densities are at most $P$
and the moduli bounded. Each column uses at
most two radicals with bounded degrees, the
rank condition holds as on page twenty-nine
and (17) gives the required sign sum. Thus
the average and $T(0)$ are at most
$n^(O(N/delta))$.

Conservation of number in disjoint neighborhoods
of any finite selection of physical lifts,
together with continuity of the weight, now
passes the estimate to the prescribed input
with local multiplicities. Allowing both heights
and adding the count in the site plane proves
Theorem 2.

The argument does not remove the need for
the small gap $h$ relative to the other gaps
from a single-marker contact. It also spends
degree on separating the remaining contacts.
The estimates make no assertion for general
reflected arrays without these conditions.


#pagebreak()
= One unpaired level instead

There is a variant with *no close pair of
levels*. Replace $j_0,k_0$ on pages three
and four by one singleton level $s$. Require
all levels and gaps at least $n^(-L)$ and
keep the other margins, including the
quartet assumption. Use
$
                G=frac(s R'(s),R(s))
$
and the same test with $h=0$ in the formula
for $g_(i j)$. Then (2) holds for *all* real
equilibria with the off-plane multiplicities.
This includes the estimates on page one when
the singleton is the largest level, with the
other complete levels subject to the stated
upper bounds. In this version $s$ can be as
small as $n^(-L)$.

Indeed in the selected inner region a small
quartet must consist of two complete levels by
page nineteen. It can never include the singleton.
Thus $abs(R(s))/S>=1/P$ on this region by the
exterior gaps and the comparison with the
actual radical. All physical positions still
give $abs(G)<=7/4$. In (14) take the product
only over $E$. On page twenty-three use the
first cut or the part of the second cut with
a level in $E$. There is no transition case.
Consequently (18) is zero and the count
proceeds without any local lemma. The upper
end examples use pages five and six with
$h=0$.

This last argument is akin to #ms with a
denominator protected by missing reflection
instead of a lower bound on a charge sum.
The single-site estimate of
#link("maxwell-single-anchor.typ")[one protected site]
has other geometric hypotheses. In particular
the angular alternative here still permits
unintended quartets of very small sum at the
singleton.
