#set document(title: "Local sign changes at reflected Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let ar = link("maxwell-arithmetic-levels.typ")[arithmetic grids]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pr = link("maxwell-pivot-precision.typ")[largest minors at exponential precision]
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let sgn = math.op("sign")
#let ii = math.upright("i")

= Local signs on a reflected array

Take $n=2m$ signed charges at $(T,T^2,0)$
with $T=plus.minus sqrt(u_l)$ on each of $m$
levels. In a first example take
$
    1/4<=u_1<dots<u_m<=3/4 , \
         abs(n (u_(l+1)-u_l)-1)<=10^(-4).
$
Write
$
   q_(l,plus.minus)=d_l plus.minus b_l, quad A_l=sqrt(u_l)b_l .
$
Allow independent signs for all $A_l$ and
require for some $a>0$
$
        abs((abs(A_l)/a)^(1/3)-1)<=10^(-4) .
$
There is no equality required between
different spacings or different magnitudes.

Under the size and quartet margins on page
two the number of isolated real off-site
Coulomb equilibria is at most
$
                 exp(O(sqrt(n) (log n)^(3/2))) .             quad (1)
$
The $d_l$ can vary independently, including
zero. If they are not all zero we count
all solutions, with complex local
multiplicities on the positive lifts off
the site plane.

In this example the bound is polynomial if
the $abs(d_l)$ are all equal. It is also
polynomial if every other level attains
the largest magnitude of $d_l$, however
small. Page three gives a more general
condition.

#pagebreak()
= Data

Fix $A,L>=1$, $0<c_0<1$, and put
$epsilon=10^(-4)$. Use increasing $x_l$ in
$[2,3]$ and
$
 abs(frac(x_(l+1)-x_l,h)-1)<=epsilon, quad h>=n^(-A).
$
Allow a real fractional linear map as on
page thirty-seven of #ar, with
$
 lambda_l&=gamma x_l+delta, quad
         u_l=frac(alpha x_l+beta,lambda_l), \
    1&<=lambda_l<=3, quad c_0<=u_l<=1, \
 Delta&=alpha delta-beta gamma, quad abs(Delta)>=n^(-A).
$
Take the exact levels so obtained. Use
$
 A_l=frac(a epsilon_l p_l^3,lambda_l^3), quad
        epsilon_l in {plus.minus 1}, quad abs(p_l-1)<=epsilon .
$
Here $epsilon_l$ is a sign, separate from
the fixed tolerance. Require
$
 a>=n^(-A), quad n^(-A)<=abs(q_T)<=1 .
$
For any four distinct signed parameters
other than two complete levels require
$
                         abs(sum T)>n^(-L).
$
These are the size and quartet margins
used in (1). For the example on page one
take $x_l=2+u_l$, $lambda_l=1$, $h=1/n$,
and the corresponding translation.

Such examples exist at all large $n$. Take
each $u_l$ in its own open interval of length
$epsilon/(4n)$ about
$1/4+(l-1/2)/n$. On the grid of mesh
$n^(-10)$ choose each square root of $u_l$
in its corresponding interval. An unwanted
zero sum rules out at most one choice of
one of the parameters after fixing the
others. A union bound suffices for $L=11$.

#pagebreak()
= The estimates

*Theorem.* Assume page two, with $n$
sufficiently large. For sites $P_T=(T,T^2,0)$
the count (1) holds as stated for
$
             sum_T q_T frac(x-P_T,norm(x-P_T)^3)=0 .
$
Put $sigma=max_l abs(d_l)$. If $sigma>0$ write
$
       D_l=d_l/sigma, quad
            mu_l=frac(epsilon_l lambda_l D_l,p_l).
$
Call $i$ selected when
$
               abs(mu_i)>=0.999 max_l abs(mu_l).             quad (2)
$
If $b$ is the longest run of consecutive
unselected levels, taking $b=0$ for none,
we also have the bound $n^(O(1+b))$.
Thus bounded runs suffice for a polynomial.
A polynomial bound also holds for isolated
real equilibria when $sigma=0$. All constants can depend
on $A,L,c_0$.

We prove the theorem on paper. The new step
concerns real limiting ratios at contacts.
In #ar very small moments could come from
an exact pairing of the entire array.
With independent changes in all the levels,
even moments through many orders could fail
to detect unpaired labels. We use only
a fixed number of sign changes involving
nearby levels. In the final algebraic
comparison every other label is absorbed in
one constant row. In particular there is no
need for a matching of those other labels
in this comparison.

The proof uses a larger transverse chart
than the one needed just for the count.
This lets us take the small-amplitude
threshold to be a fixed inverse polynomial.
In an additional range close to zero, a
different normalization under variation is
necessary. We give the pairing and the cost
of the normalization explicitly.

#pagebreak()
= Reduction to contacts

The case $sigma=0$ and the site plane are
covered as on page sixteen of #pt. Indeed
the levels are monotone and their gaps
are between fixed positive multiples of
$abs(Delta) h$ by the fractional linear
difference formula. All indicated gaps
and signed node gaps are inverse polynomial.
Henceforth take $sigma>0$. Use
$
 R(y)&=y^2+(1-2Y)y+D, quad
          Q(T)=R(T^2)-2 X T , \
 r_T^2&=Q(T)!=0, quad V=sum_T frac(q'_T,r_T), \
      0&=sum_T frac(q'_T,r_T^3)(1,T,T^2) .                    quad (3)
$
Here $X,Y,D$ are independent, with
$D=X^2+Y^2+Z^2$ at real positions and
$D$ independent of the list $D_l$. At
solutions the derivatives of $V$ vanish.
Use (5) of #ar, namely
$
         q'_T=(1+z_(g(l))) q_T+sigma^3 y_T ,
$
with groups $l,m+1-l$ and the possible
middle level singly. All parameters are
independent on complex disks of radius
$exp(-n^2)$ about zero.

Choose $i$ with $abs(mu_i)>=0.999 max abs(mu_l)$.
One always exists and we can use
any such $i$. We have $abs(D_i)>=1/4$. Write
$P$ for changing polynomial bounds with
dependence on already fixed exponents.
For $sigma>=n^(-K)$ with $K$ sufficiently
large and fixed use the absent collar at
every contact meeting $i$, as on page five
of #ar. We give details on the scales at
the end. We focus on $sigma<n^(-K)$.

#pagebreak()
= The graph and the target

For every $j!=i$ put $w^3=-A_j/A_i$, $c=w^2$.
Use each $w$ and take the transverse chart
$
          R(u_i)=t^2, quad R(u_j)=t^(2)(c+z),
                           quad X=t^2 b
$
of pages six and seven of #ar. The active
roots divided by $t$ start at $1,w$ and the
other roots use arbitrary signs. Within each
level take agreeing signs. At central inputs
and zero amplitude the stationary graph
of $p=t V$ in $b,z$ starts at zero. Denote
its stationary value by $p_*$. These are
small holomorphic graphs depending also
on the input parameters and the amplitude.
The off-diagonal Hessian entry at the center
has modulus at least $1/P$ and the diagonal
vanishes there. This uses $abs(A_l)>=1/P$.

Take $r_*=n^(-F_*)$ with $F_*$ a sufficiently
large fixed exponent. We need, per chart,
a constant $theta>0$ fixed as the inputs
vary, with
$
  cal(R)(t)&=frac(t p'_(*) (t)-p_(*) (t),sigma theta), \
 sup_(abs(t)<=4r_*) abs(cal(R)(t))&<=P, \
 sup_(abs(t)<=r_* /2) abs(cal(R)(t))&>=exp(-P) .              quad (4)
$
As in #ar the first estimate is on all
the disks and the second at the prescribed
input. Start with $theta=1$. The first
estimate follows by oddness of $V$ in $X$
at zero amplitude, using Cauchy estimates.
Thus the stationary value there vanishes.
A nonreal $w$ gives the second bound by the
pole coefficient $D_i+D_j/w$ as on page
seven there. Take $w$ real below.

#pagebreak()
= A disk on the scale of the first neighbors

Write
$
      B=abs(i-j), quad rho=h^2 B, quad
                     d_0=abs(Delta) sqrt(rho).
$
At the prescribed input the graph on page
five extends to $abs(t)<=c_1 d_0$ with a
fixed small $c_1>0$ independent of $n$,
for amplitudes in an inverse polynomial
disk and with polynomial bounds there.

To check this first put the amplitude at
zero. Then $b=0$ by oddness and the remaining
equation is
$
    A_i+A_(j)(c+z)^(-3/2)
        +t^3 sum_(l!=i,j) A_l R(u_l)^(-3/2)=0,
$
with the chosen signs. Here
$
   R(u_l) &=(u_l-u_i)(u_l-u_j)
                        +t^2 (1+(c+z-1) gamma_l), \
   gamma_l&=frac(u_l-u_i,u_j-u_i).
$
For any other label $l$ (called exterior,
even between $i,j$) put $k$ equal
to the smaller of $abs(l-i),abs(l-j)$.
Bounds up to fixed positive factors will
be denoted by $asymp$. Then
$
 abs((u_l-u_i)(u_l-u_j)) asymp d_0^2 k(1+k/B), \
                    abs(gamma_l)<=C(1+k/B).
$
Inside the interval use $k<=B/2$, so
$1-k/B$ and $1+k/B$ are comparable there.
All these bounds follow from page four.

Consequently the exterior perturbation
and its first $z$ derivative are bounded by
$C c_1^3 a$ using $sum k^(-3/2)<infinity$.
The active derivative has modulus comparable
to $a$ near the origin. This gives a unique
small solution by contraction.

#pagebreak()
= Extending before expanding

At zero amplitude on this graph the
Hessian in $b,z$ has zero diagonal by
oddness and off-diagonal of modulus at
least a constant times $a$ by the preceding
estimate. The active radicals after division
by $t$ are regular, and the exterior inverse
squared distances are bounded by $P$ at
$b=0$. Thus on uniform inverse polynomial
neighborhoods the usual derivative estimates
and contraction give the stated extension.
The solution agrees with the initial one
by uniqueness.

Suppose the second bound in (4) with
$theta=1$ fails with target $exp(-n^R)$,
for a sufficiently large fixed $R$.
The graph gives a polynomial upper bound
on that scalar on $abs(t)<=c_1 d_0/2$ by
division in the amplitude and Cauchy's
inequality. Three circles now gives on
$abs(t)<=c_1 d_0/4$
$
                        abs(cal(R)(t))<=exp(-n^(R-1)).
$
The attenuation of the logarithmic gain
costs at most a constant times $log n$
since $d_0$ and $r_*$ are bounded below
by inverse powers. Take $F_*$ large enough
that the initial disk is smaller.

Only now expand at zero amplitude. As on
page seven of #ar this yields, with a new
polynomial independent of $F_*,K,R$,
$
 abs(t^2 frac(dif,dif t) sum_l frac(D_l,r_l))
                     <=P(sigma+exp(-n^(R-1))),               quad (5)
$
on the zero-amplitude graph, with
$r_l^2=R(u_l)$ and
$sum_l A_l/r_l^3=0$. The derivative at zero
amplitude uses stationarity. We will take
$K$ sufficiently large and then $F_*$
and $R$ large as specified below.

#pagebreak()
= The inverse change of coordinates

As in the corollary of #ar, use the monic
polynomial $M$ obtained by dividing
$
    (gamma x+delta)^2 R(frac(alpha x+beta,gamma x+delta))
$
by its quadratic coefficient $E$. Take
$
 S_l&=frac(lambda_l r_l,sqrt(E)), quad
             v=S_i/p_i, quad U=v^2, \
 S_l^2&=M(x_l)=L_l+N_l U+C_l W, \
 L_l&=(x_l-x_i)(x_l-x_j), quad
       alpha_l=frac(x_l-x_i,x_j-x_i), \
 N_l&=(1-alpha_l) p_i^2+alpha_l p_j^2, quad
       C_l=alpha_l p_j^2 .
$
In fact $W=U z/c$ and
$S_j=-epsilon_i epsilon_j p_j v sqrt(1+z/c)$.
Use $E>0$ at contact for the square root.
As before subscript zero means evaluation
at $(-delta,gamma)$, so
$
  S_0^2&=Delta^2/E=L_0+N_0 U+C_0 W, \
  L_0&=lambda_i lambda_j, quad
        C_0=frac(-gamma lambda_i p_j^2,x_j-x_i), \
  N_0&=gamma^2 p_i^2+frac(-gamma lambda_i (p_j^2-p_i^2),x_j-x_i).
$
Take $S_0$ initially positive. These are
the homogeneous linear and quadratic terms
of the interpolation, with $N,C$ homogenized
to degree two. In particular
$
   abs(N_0)+abs(C_0)<=frac(C,m h^2 B), \
   E L_0=Delta^2-frac(lambda_i^2,p_i^2) t^2 (N_0+C_0 z/c).
$
Indeed $abs(gamma)<=C/(m h)$ from the
two ends of the grid, and $B<=m$.

#pagebreak()
= Two sums on a disk

On the disk of (5) we thus have
$frac(E L_0,Delta^2)=1+O(1/m)$. The variable $v$
is a constant times $t$ up to a relative
$O(1/m)$, with the same estimate on derivatives
on half the disk by Cauchy's inequality. By
Rouché the image contains $abs(v)<=c_2 sqrt(rho)$
with an analytic inverse for small fixed $c_2$.
There
$
        sum_l frac(epsilon_l p_l^3,S_l^3)=0, quad
       sum_l frac(D_l,r_l)=frac(S_0,abs(Delta))
                                 sum_l frac(epsilon_l p_l mu_l,S_l).
$
Write $e$ for errors bounded by a fixed
polynomial times $sigma+exp(-n^(R-1))$, allowing
the polynomial to change. By (5), after removal
of the fixed factor $1/abs(Delta)$, the pole
coefficient is $e$. Replace $mu_j$ by $mu=mu_i$
at a cost $e$ in the data. The resulting potential
including $S_0$ is within $e$ of a constant
$C_*$ on a smaller disk of the same scale, by
the Laurent coefficient bound. As on page
nine of #ar, $abs(C_*)<=C h^(-1) log n$ since
the active difference tends to zero.

With the sums now excluding $i,j$, set
$
 H(U,W)&=sum_l frac(epsilon_l p_l^3,S_l^3), \
 J(U,W)&=sum_l frac(epsilon_l p_l mu_l,S_l)-frac(C_*,S_0).
$
These have polynomial bounds on
$abs(U),abs(W)<=c_3 rho$ for a fixed small $c_3$,
since $abs(N_l)+abs(C_l)<=C(1+k/B)$ and
$abs(L_l) asymp rho k(1+k/B)$. Use the
bounds on page eight for $S_0$.

#pagebreak()
= A dichotomy

Put $H_(a)(U)=H(U,0)$. We claim there are
fixed $C,c_4>0$ such that
$
  sup_(abs(U)<=c_4 rho) (abs(H_(a)(U))+abs(J(U,0)))
                           <= P (sigma+exp(-n^(R-1)))^(1/C).  quad (6)
$
The constants and polynomial here do not
depend on $K,F_*,R$.

Indeed take $s=v^3/epsilon_i$ and
$
      y=s H(U,W), quad W=U ((1+y)^(-2/3)-1).
$
This is the first equation of page nine.
The second potential gives
$
  E_(1)(v)=J(U,W)-mu U H(U,W) frac((1+y)^(1/3)-1,y)=e .
$
The division at zero uses the analytic value.
With $U,s$ independent the implicit estimates
hold on
$
          abs(U)<=c_5 rho, quad abs(s)<=c_5 rho^(3/2)
$
for small fixed $c_5$. In fact
$abs(H)<=C rho^(-3/2)$ by summation, and
$abs(H_W)<=C rho^(-5/2)$ on a smaller bidisk.
These imply the contraction and the unit
factor on page twelve of #ar by taking
$c_5$ small. Thus on restoring $s=v^3/epsilon_i$
the even and odd parts of $E_1$ are
$
     J(U,0)-frac(mu U H_a,3)+O(P U^4), \
            -frac(2 v^5,3 epsilon_i) H_a B_(1)(U), quad
 B_1=J_W (U,0)-frac(mu U,3) H_W (U,0)-frac(mu,6) H_a+O(P U^3).
$
The errors are holomorphic with the indicated
orders. These formulas use the constant and
linear terms in $s$ and the exact factor
$U s H_a$ in the difference from the constant.

#pagebreak()
= The two equations

On a fixed smaller disk of radius $c_6 rho$
we have $H_a B_1=e$ by division on a circle.
If $H_a$ exceeds $(sigma+exp(-n^(R-1)))^(1/10)$
somewhere on half that disk, the Poisson
comparison on page thirteen of #ar gives
$
         abs(B_1)<=P (sigma+exp(-n^(R-1)))^(1/5)
$
on half the disk. Indeed the circle mean of
$log abs(H_a)$ is bounded below by three
times the logarithm of the threshold minus
$O(log n)$, then apply the upper estimate
for $log abs(B_1)$ with Poisson kernel at
least $1/3$. With $K$ large, the coefficients
of orders three in the even part in $U$
and two in $B_1$ are therefore at most
$n^(-10)$ in modulus by Cauchy estimates.

Write $w_l=epsilon_l S_(l)(0)^(-7)$.
Exactly as on page thirteen there, division
by the Taylor coefficients $-5/16,-15/16$
and taking twice the second result minus
the first give
$
 sum_l w_l p_l N_l^2 (mu_l N_l+2 mu p_l^2)
                   &=C_* N_0^3 L_0^(-7/2)+O(n^(-10)), \
 sum_l w_l p_l N_l (2C_l-N_l)
                           (mu_l N_l+frac(4mu,3)p_l^2) \
 &= C_* (2C_0-N_0) N_0^2 L_0^(-7/2)+O(n^(-10)).
$
In particular the normalized coefficients
at a level before the subtraction in the
second formula are
$
   w_l p_l (C_l N_l (mu_l N_l+frac(4mu,3)p_l^2)
                                     +frac(mu,3) p_l^2 N_l^2).
$
Both right sides are $o(h^(-7)(B+1)^(-7/2))$
by pages eight and nine. The terms containing
$C_*$ cost at most $C h^(-7) m^(-3) B^(-3) log n$.

#pagebreak()
= Bounds at the nearest labels

First take the real parts, thus selecting
labels outside the closed interval between
$x_i,x_j$. Assume at least one such label.
Order each outside list from the nearer
endpoint. Its $k$th label has
$
 (1-epsilon)^2<=frac(L_l,h^2 k(B+k))<=(1+epsilon)^2 .
$
With $z_k=1+2k/B$ we have
$
 abs(N_l-1)<=3 epsilon z_k, quad
  abs(frac(abs(2 C_l-N_l),z_k)-1)<=7 epsilon.
$
Indeed $alpha_l$ is either negative or above
one, with its distance from the nearer of
zero and one within relative $3epsilon$
of $k/B$. The expression $2 C_l-N_l$ has
the sign of $2 alpha_l-1$.

Divide the two sums by $abs(mu)$ times
$h^(-7)(B+1)^(-7/2)$, with an additional
factor $z_1$ in the second divisor. By choice
of $i$, $abs(mu_l)<=1.002 abs(mu)$. At $k=1$
the moduli of the two terms after division
are respectively at least $0.99,0.32$.
For the second, for instance, a lower bound
is
$
 frac((1-epsilon)(1-9epsilon)(1-7epsilon),
      (1+epsilon)^7)
 (frac(4,3)(1-epsilon)^2-1.002(1+9epsilon)).
$
For the first use $(1-9epsilon)^2$ in the
numerator in place of the last two factors
there, and two in place of $4/3$. Both
brackets before taking signs have the sign
of $mu$. We estimate the tails next.

#pagebreak()
= Sum of the later terms

Put $r=(B+k)/(B+1)$. The relative weight
from $L_l$ is at most
$(1-epsilon)^(-7) (k r)^(-7/2)$, with
$
      1<=r<=k, quad z_k<=4r, quad z_k/z_1<=r^2 .
$
The last inequality follows by expanding
$(1+(k-1)/(B+1))^2$. Thus $abs(N_l)<=1+0.0012r$.
The first tail per list is at most
$
   1.002 (1.0012)^2
         (1.002 dot 1.0012+2(1+epsilon)^2)
                           sum_(k>=2) k^(-7/2)<0.4 ,
$
using $abs(N_l)<=1.0012r$. For the second
the bound per list is
$
   1.003 sum_(k>=2) frac(1+0.0012r,k^(7/2) r^(3/2))
           (1.002 (1+0.0012r)+frac(4,3)(1+epsilon)^2).
$
This is below $0.31$. Indeed the numerator
after removing $1.003$ is bounded by
$
                   2.337+0.0041 r+0.000002 r^2 .
$
Use $sum_(k>=2) k^(-7/2)<0.13$ and
$sum_(k>=2) k^(-3)<0.21$, by summing to five
and integrating the rest.

Thus the first equation forces a nearest
label on both sides with opposite signs in
$w_l$. But $2 C_l-N_l$ also changes sign, so
the nearest terms now have like signs in
the second sum and cannot be canceled.
This is a contradiction, with fixed slack.

#pagebreak()
= The two endpoints

If the outside is empty use the imaginary
parts, so $B=m-1$. On each interior half the
absolute weight $abs(w_l)$ is between
$(1+epsilon)^(-7)$ and $(1-epsilon)^(-7)$
times
$
                       h^(-7) (k(B-k))^(-7/2).
$
Normalize using $B-1$ in place of $B+1$
on page twelve and drop the factor $z_1$.
At all interior labels $abs(N_l-1)<=3epsilon$
and $abs(2 C_l-N_l)<=1+3epsilon$ by convexity.
At the first ones on both sides the latter
quantity is at least $1-3epsilon-O(1/B)$
and the signs are opposite. Thus the same
lower bounds $0.99,0.32$ hold at large $n$.
The two tail bounds still hold since
$
    sum_(2<=k<=B/2) (frac(B-1,k(B-k)))^(7/2)
                           arrow.r sum_(k>=2) k^(-7/2)<0.13
$
by domination by $(2/k)^(7/2)$. A middle
label can be counted twice for the bound.
This proves the contradiction in both cases.

We conclude that $H_a$ is bounded by the
threshold on page eleven. Now
$y=s H_a$ times a bounded unit by the
implicit equation, so $W$ has the same
smallness up to polynomial factors. Equation
$E_1=e$ on page ten gives (6) for $J$ too,
decreasing the disk by a fixed factor if
needed. This proves (6). The use of a fixed
fraction of $rho$ will be important.

#pagebreak()
= Very small amplitude

We first dispose of $sigma<=exp(-n^M)$ for
a sufficiently large fixed $M$. On the line
$W=0$, (6) makes the moments of the exterior
odd sum small enough to use pages twelve
through twenty-seven of #pl. We spell out
the implications for the input variation.

Use $T_0=R(u_i)=t^2$ as in #pl. On this line
$
   R(u_l)=rho_(l)(T_0)=frac(Delta^2 (L_l+N_l U),
                                   lambda_l^2 (L_0+N_0 U)).
$
Indeed this is page eight with $W=0$.
The change from $U$ to $T_0$ is fractional
linear with local derivative and inverse
derivative bounded by $P$. In the original
monic coordinates the exterior odd sum is
$H_a$ times a nonvanishing common factor with
polynomial bounds on an inverse polynomial
disk. By Cauchy estimates (6) gives the
upper bound $exp(-n^(M-1))$ on all its
coefficients through order $n$, for $R$
sufficiently large after $M$. These are the
moments used there up to fixed factors.

Thus, if the second estimate in (4) with
$theta=1$ cannot be used, we have a matching
of all the levels with the signs and line
errors of #pl. In detail $i,j$ are partners.
For any partners $l,r$ put
$
        nu_l=abs(A_r/A_l)^(2/3).
$
Then $rho_r-nu_l rho_l$ has both coefficients
bounded by $exp(-n^(M'))$ with $M'$ as large
as needed for that argument, by choosing
$M$ large enough. The partners' radical
ratio uses the real sign of $-A_r/A_l$.

#pagebreak()
= The matching under variation

In the $x$ coordinate these comparisons
give, up to errors below any required
inverse power,
$
     L_r=(p_r/p_l)^2 L_l, quad N_r=(p_r/p_l)^2 N_l
$
by the formula on the last page. Write
$N(q)=p_i^2+(p_j^2-p_i^2)q$ and
$q=alpha_l$, $v=alpha_r$. Eliminating the
ratio and dividing by $(x_j-x_i)^(2)(v-q)$
gives, with the same error convention,
$
       v N(q)=p_i^(2)(1-q), quad
                   N(v)N(q)=p_i^2 p_j^2 .
$
Indeed $L_l=(x_j-x_i)^2 q(q-1)$, and the
division costs only a polynomial. Thus
$abs(N_l)>=0.99$ everywhere since $p_l$
are within $epsilon$ of one. The differences
between successive $N_l$ are at most $0.001$
by the step bounds and $N_i=p_i^2>0$.
It follows that every $N_l$ is positive.
The map
$
                   q mapsto frac(p_i^(2)(1-q),N(q))
$
is strictly decreasing on this range. The
matched permutation therefore reverses the
full list, since gaps are inverse polynomial.
This proves $r=m+1-l$ for every $l$.

Use exactly (5) of #ar with those groups.
The scale of page fourteen of #pl is at
least $sigma^2$, so the additive terms
$sigma^3 y_T$ are admissible. The scalar
estimates (4) follow from that paper with
its scale on these charts. On charts with
the original lower bound the scale stays
one and the same inputs work. This proves
the required estimates at very small
amplitude even if several choices of $i$
are being used.

#pagebreak()
= Local sign changes

It remains to take
$
                    exp(-n^M)<sigma<n^(-K) .                  quad (7)
$
We use $theta=1$ and argue from failure with
the target on page seven. Below, an error
called *small* can be made at most $n^(-D)$
for any required fixed $D$. The exponents of
polynomial losses and fixed powers taken of
these errors will precede the choices of $K$
and $R$. In particular (6) can give such
errors by taking $K$ large.

Set $xi=U/rho$ on the line $W=0$ and use
the radicals $r_l^2=rho_(l)(T_0)$ from page
fifteen. Their normalized linear factors are
$
    f_(l)(xi)=L_l/rho+N_l xi .
$
The common denominator $L_0+N_0 rho xi$ stays
away from zero for $abs(xi)<=500$ at large
$n$ by page eight. On a small fixed annulus
about zero, (6) gives small errors
$
    H^0=2 sum_l A_l/r_l^3, quad F^0-C'=2 sum_l D_l/r_l-C',    quad (8)
$
where $C'=2 frac(C_*,abs(Delta))$. Here the sums
include all labels. The active odd terms
cancel exactly and the active even terms
are small by page nine and the lower bound
on the radius. We use original $mu_j,D_j$
from now on. The factors converting (6) to
(8) are polynomially bounded.

We will change the signs on twelve groups
of exterior labels and on the active pair.
These sign changes concern the stationary
value at the central strengths. No variation
of strengths according to the local groups
will be needed.

#pagebreak()
= Choosing the twelve groups

The inside of the interval from $x_i$ to $x_j$
and the outside together contain $m-2$ exterior
labels. Choose one of these two parts with
at least $m/3$ labels. We specify twelve
disjoint small circles of fixed scale in the
$xi$ plane. For $k=1,...,12$ the $k$th circle
encloses exactly the zeros of $f_l$ for labels
in that part at index distance $k$ from their
nearer endpoint. Each such group contains
one or two labels.

If the inside is chosen, $B>=m/3$. Use
centers $k(1-k/B)$ and radii $1/5$. The
corresponding zeros are within $0.01$ of
their centers for large $n$ by the bounds
on the gaps and $abs(N_l-1)<=3epsilon$.
Larger inside shells have zeros above $12.5$
since $k(1-k/B)$ increases up to $B/2$.
An outside pole at a positive value would
require $N_l<0$. By page twelve its modulus
would be at least
$
    frac((1-epsilon)^2 k(1+k/B),3epsilon (1+2k/B))>1000 .
$

If the outside is chosen, use centers
$-k(1+k/B)$ and radii $z_k/5$ with
$z_k=1+2k/B$. At least one of the two lists
contains all twelve distances. Through
$k=13$ the poles differ from their centers
by less than $0.1 z_k$ by
$
    frac(3epsilon+3epsilon z_k,1-3epsilon z_k)
                         k (1+k/B)<0.1 z_k .
$
The next page checks the gaps.

#pagebreak()
= Paths of bounded length

For outside centers the gap from $k$ to
$k+1$ is $1+(2k+1)/B$. Each such gap
is at least $2/3$ of either corresponding
$z$ value. For $k>=13$ all outside pole
moduli are at least
$
    frac((1-epsilon)^2 k(1+k/B),1+3epsilon z_k),
$
an increasing function of $k$ by direct
differentiation. Thus the circles through
twelve have fixed positive clearance from
all other poles. The inside poles are positive.
Factors of slope zero have no pole.

Choose a base point $xi=ii v_0$ for a
sufficiently small *fixed* $v_0>0$ within
the region of (8). The circles just given
and the circle of radius $v_0$ about zero
can be reached and traversed on a fixed
bounded region with fixed clearance from
the zeros of all $f_l$. For example go up
to height ten, across and down to the tops
of the chosen circles, returning along
the same paths. All zeros are real and
the preceding estimates give uniform
clearance on the circles. The construction
lies in $abs(xi)<500$.

Use chains of disks $B_*$ of fixed sufficiently
small radius on these paths with the same
clearance, reduced by a factor two, on the
enlargements $16 B_*$. Consecutive centers
are within a quarter radius. Any selection
of the thirteen sign changes uses a bounded
number of disks. This does not require any
lower bound on the distance between the
two zeros *within* a chosen circle. All
radicals on the line continue on the disks.
The indicated loops flip the signs in the
enclosed groups independently.

#pagebreak()
= The odd and even parts on the line

On the enlarged disks all line evaluations
and their reciprocals have polynomial bounds.
In fact, on the exterior,
$
                abs(f_l) asymp k(1+k/B).
$
For large $k$ this follows from the constant
term and $abs(N_l)<=C(1+k/B)$. For bounded
$k$ use clearance or, when the slope is too
small to use clearance, the lower bound on
the constant term.

The functions in (8) are bounded by $P$ on
the enlarged disks. Hence the small errors
in (8) propagate along the paths by three
circles, since the number of steps is bounded
and every loss is polynomial or a fixed power
of the initial gain. This holds for all
the indicated sign changes. It also applies
as we return toward zero down to
$abs(xi)=n^(-J)$ with fixed large $J$.
For this last assertion multiply (8) by
$xi^(3/2)$ on the double cover near zero to
remove the two active poles. In the
$xi^(1/2)$ variable use a bounded chain of
fixed disks to a neighborhood of zero inside
the disk without any other pole. The products
are bounded by $P$ and their smallness thus
persists, with polynomial cost to divide at
the stated distance.

The initial annulus and disks can be chosen
so the chart extension on page seven includes
all the approach to the base point, since
$
    T_0=t^2=frac(Delta^2 p_i^2 rho xi,
                            lambda_i^2 (L_0+N_0 rho xi))
$
and $v_0$ is sufficiently small. These
choices may precede $J,K,F_*,M,R$.

#pagebreak()
= The transverse Hessian

Use $T_0$ as the tangential coordinate and
$X,Z$ as transverse coordinates, where
$
             R(u_l)=rho_(l)(T_0)+gamma_l Z .
$
Write locally
$
     V=X H_(*)(T_0,Z,X^2)+sigma F_(*)(T_0,Z,X^2).
$
The axis values of $H_*,F_*$ are $H^0,F^0$
of (8). Their first derivatives in $Z$ and
then in $X^2$, respectively, give
$
  L_*&=-3 sum_l A_l gamma_l r_l^(-5), quad
       g=-sum_l D_l gamma_l r_l^(-3), \
  K_*&=5 sum_l A_l u_l r_l^(-7), quad
       N_*=3 sum_l D_l u_l r_l^(-5).
$
These formulas use both signs of each site
pair by the binomial expansion. At amplitude
zero the Hessian in $X,Z$ at zero has diagonal
zero and off-diagonal $L_*$.

Divide $L_*$ by the common factor
$
  frac(-3 a (L_0+N_0 rho xi)^(5/2),abs(Delta)^5 rho^(5/2)).
$
The resulting function is
$
    L'=sum_l epsilon_l p_l^3 lambda_l^2 gamma_l f_l^(-5/2)
$
with choices of the signs in the powers.
It has an upper bound by a fixed constant
on the enlarged disks. Indeed the exterior
sum is bounded using page twenty and
$abs(gamma_l)<=C(1+k/B)$. At small $xi$
the active $j$ term has modulus comparable
to $abs(xi)^(-5/2)$ and the $i$ term is zero.
Take $v_0$ sufficiently small to give a
constant lower bound throughout the base
disk, for all signs.

#pagebreak()
= A constant cost per loop

On each disk of the paths
$
                        sup_(B_*) abs(L')>=c_7>0
$
for a fixed $c_7$. Indeed arbitrarily small
supremum would imply the same on the starting
disk by three circles in reverse over a
bounded number of enlarged disks with
constant upper bounds, contradicting page
twenty-one.

Apply the comparison on pages twenty-two
through twenty-four of #ar, with fixed
constants in place of the growing cost.
For clarity choose $C$ sufficiently large
that $abs(L')>=exp(-C)$ on at least half
of each disk. This follows by the area
mean for the nonnegative superharmonic
function $log(C_8/abs(L'))$ with $C_8$ a
fixed upper bound at least one, averaging
about a point of large modulus. Remove
$abs(L')<=exp(-C'')$ with $C''$ sufficiently
large after $C$.

If a holomorphic function $f$ has
$log abs(f)<=P_1$ on the remaining open
sets and $log abs(f)<=P_1-M_1$ on the good
part $abs(L')>=exp(-C)$ of one disk, the
gain on the next good part is at least
$M_1/64$. Indeed extend by $-1$ across the
removed set the nonpositive subharmonic
function
$
  max(-1,frac(log abs(f)-P_1,M_1)
                              -frac(log(C_8/abs(L')),C'')).
$
On a disk of four times the radius about a
point of the next disk the mean is at most
$-1/32$, since on half the previous disk
the value is $-1$. The last logarithmic
term costs at most $1/64$ on the next good
part. This proves the comparison. We now
construct the function to which we apply it.

#pagebreak()
= Exact stationary values

Off the removed set $abs(L_*)>=1/P$ by
normalization. All radicals and inverse
radicals are polynomially bounded in a
transverse neighborhood of inverse polynomial
radius. At amplitude zero the two stationary
equations at $X=Z=0$ have residuals $H^0,0$
by page twenty-one. Thus for $K$ large,
at the given amplitude and on a small
inverse polynomial disk about amplitude
zero, there is a unique transverse stationary
solution near zero.

Indeed choose an inverse polynomial ball
so the derivative of these equations differs
from the zero-amplitude Hessian by at most
half the reciprocal inverse norm. Use the
polynomial derivative bounds, taking the
amplitude disk sufficiently small and the
error in (8) sufficiently small for contraction
into this ball with the fixed Hessian inverse.
The stationary values $V_*$ agree on
successive overlaps by uniqueness. They
are polynomially bounded *after dividing
by the amplitude*, since at amplitude zero
the solution has $X=0$ by oddness and
uniqueness, and then $V=0$.

On the starting disk this is exactly the
graph used on page seven. At zero amplitude
the odd equation at $X=0$ has small residual
$H^0$ on the line, so the new stationary
solution has $Z$ as small as needed. Dividing
by $t^2$, of modulus at least $1/P$ here,
puts it in the unique chart of page six.
The same holds at the given amplitude by
continuity and the uniform derivative bounds.
In using these facts the base point and disk
are taken within the extended disk of page
seven. The smallness needed in (8) and the
amplitude bounds involve only fixed powers,
before the choice of $K$.

#pagebreak()
= Returning to small parameters

Take $C^*$ equal to $V_(*)/sigma$ at the initial
point on the chosen signs. On the starting
disk
$
                    f=V_(*)/sigma-C^*
$
has modulus at most $P exp(-n^(R-1))$ by
page seven since the derivative in $t$ is
$cal(R)/t^2$ there. The upper bound on
page twenty-three and the comparison of
page twenty-two give on the whole base
disk after the loops
$
                      abs(f)<=exp(-n^(R-2))
$
with the same $C^*$. Here and below take
$R$ sufficiently large. All points of the
base disk are good by the active pole.

After each choice of loops descend to
$xi=ii n^(-J)$ for a fixed sufficiently large
$J$. Use a disk of radius $n^(-J)/100$ there.
Throughout the descent the normalized
$L'$ is dominated by its active pole and
(8) still holds with small errors by page
twenty. Thus page twenty-three holds there
too. Ordinary three circles with $O_(J)(log n)$
steps gives throughout the last disk
$
                    abs(V_(*)/sigma-C^*)<=exp(-n^(3M)),       quad (9)
$
by taking $R$ sufficiently large after $M,J$.
The polynomial upper bound of $f$ suffices
since the loss in the exponent is polynomial.
One can take disks with radius one hundredth
of the height and centers decreasing in height
by a factor $1-1/500$.

All thirteen sign choices are independent on
this last disk. The stationary *positions*
need not agree between signs. The constant
in (9) is the same because the function was
continued before any expansion in the
amplitude. The disk maps to a region of
inverse polynomial size in $T_0$.

#pagebreak()
= Pair comparisons on the last disk

Every one of the twelve exterior groups
has exactly two labels. Indeed subtracting
(8) after one flip gives that the contribution
to $H^0$ of the group is small, which is
impossible for a single label. Its contribution
to $F^0$ is small as well. Both statements
also hold for the active pair.

Write $s,s'$ for partners in one of these
thirteen pairs, taking $s=i,s'=j$ in the
active one. Put
$
  nu_s=abs(A_(s')/A_s)^(2/3), quad e_s=sgn(-A_(s')/A_s).
$
Up to small errors we have
$
      r_(s')=e_s sqrt(nu_s) r_s, quad
      rho_(s')=nu_s rho_s, quad
      D_(s')=-e_s sqrt(nu_s) D_s .                            quad (10)
$
For the exterior pairs their line evaluations
at $xi=0$ have the same real sign and inverse
polynomial margins. On the last disk the
ratios of radicals are close to the real
axis relative to their moduli. Thus the
small odd contribution chooses the real
cube root, with only polynomial loss by
separation. The comparison of the affine
functions holds in coefficients by using
two points of the disk and the size in
$T_0$ noted on page twenty-four. The last
claim follows from the even contribution.

Set
$
 m_s=gamma_s-gamma_(s')/nu_s, quad
             j_s=u_s-u_(s')/nu_s^2 .
$
As on page seventeen of #ar, $abs(m_s)>=1/P$
by comparison of the affine slopes and
the gaps. Also $abs(j_s)>=1/P$ except for
at most one $s$, by the two-pair argument
on page twenty of #pl. We recall it next.

#pagebreak()
= The geometric margins

Let $b(y)=1+(c-1)(y-u_i)/(u_j-u_i)$,
$L(y)=(y-u_i)(y-u_j)$. These give slope
and intercept in $rho_l$. If $j_s$ is
very small then $nu_s$ is close to
$sqrt(u_(s')/u_s)$. By (10) the evaluations
of $frac(b(y),sqrt(y))$ agree up to small errors
at the two partners, likewise for
$frac(L(y),sqrt(y))$. Put $d=sqrt(u_s u_(s'))$.
Dividing by the difference of the two
square roots gives, with polynomial losses,
$
   b'(0)-frac(b(0),d)=0, quad
   u_s+u_(s')+d-u_i-u_j-frac(u_i u_j,d)=0
$
up to the errors. Both coefficients of $b$
must have inverse polynomial margins since
$b(u_i)=1$. Thus two such pairs have the
same products and sums up to small errors.
Evaluating one monic quadratic at a root
of the other contradicts the gaps. This
requires only sufficiently large fixed
powers in (10) and the threshold on $j_s$.

For our representatives the affine $rho_s$
have nonzero slopes with polynomial reciprocal
bounds. Indeed $N_s$ at the selected shells
is close to one by the bounds on pages
twelve and eighteen. Under the change of
page fifteen the slope uses
$N_s-L_s N_0/L_0$, up to nonzero factors
with polynomial bounds in both directions.
Here $abs(L_s)<=C rho$ for these shells
and $rho abs(N_0)<=C/m$. The zeros of
$rho_s$ are distinct with polynomial gaps,
using the clearances between the chosen
circles, also from zero, and the fractional
linear change. This completes all geometric
checks needed for the sign argument.

#pagebreak()
= Expansion with an unpaired remainder

Work at a point of the last disk, with
the constant $C^*$ of (9). Put
$
 theta_0=max (sigma^2, max_"signs" abs(H^0),
                          max_"signs" abs(F^0-C^*)).
$
This is a pointwise scale in the proof of
the lower estimate only. It is small, as
we now verify. Put $e_0=sigma^2+abs(H^0)$
for each sign choice. At its stationary
point,
$
        X=O(P sigma), quad Z=O(P e_0), quad
                         X/sigma=-g/L_*+O(P e_0).
$
The first two follow by odd and even
dependence on the amplitude, the bound
on $Z$ at amplitude zero by $P abs(H^0)$,
and the implicit estimates. The last follows
by stationarity in $Z$ on page twenty-one.

Consequently
$
 frac(V_*,sigma)= F^0-frac(g H^0,L_*)
    +sigma^2 (frac(g^2 N_*,L_*^2)-frac(g^3 K_*,L_*^3))
    +O(P e_0^2).
$
Indeed before substituting $x=X/sigma$
the main terms are
$
       F^0+x H^0+(g+x L_*)Z+sigma^2 x^(2)(N_*+x K_*).
$
This proves the error bound by Taylor
expansion and also proves smallness of
$theta_0$ using (8), (9). Dividing by
$theta_0$ costs at most $exp(2 n^M)$ by
(7), which is allowed on the right of
(9). Since $e_0<=2theta_0$, the normalized
Taylor error is still small, for arbitrary
ties between the scales in $theta_0$.

#pagebreak()
= A quartic on thirteen signs

Use coordinates for the six quantities
$
 (l,x,v,w,h,f)=
    (L_*,g,K_*,N_*,frac(H^0,theta_0),(F^0-C^*)/theta_0).
$
By the preceding page the quartic
$
          f l^3-x h l^2+beta x^(2)(w l-x v), quad
                     beta=sigma^2/theta_0                    quad (11)
$
is small at the sum of a fixed row and
thirteen signed rows for every choice of
the signs. The fixed row contains all the
other labels and the constant term. Its
entries are bounded by $P$, as are those
of every signed row, by averaging with and
without each sign. In particular errors
in the last two entries before normalization
are never discarded.

Use (10) only in the first four entries of
each changing row. As on page nineteen of
#pl the result, up to small errors, is
$
    ell_s (1,xi_s,v_s,w_s,h_s,f_s), quad
                   ell_s=-3 A_s m_s r_s^(-5), \
 xi_s=frac(D_s rho_s,3A_s), quad
       v_s=-frac(5j_s,3m_s rho_s), quad w_s=frac(9,5) xi_s v_s .
$
The roots in these formulas use the initial
choice, with the sign multiplying the row.
The $ell_s$ have inverse polynomial margins.
Use the exact last two entries divided by
$ell_s$. Importantly $h_i=0$ for the active
representative since the two active odd
terms cancel exactly on the line. Also
$abs(x)>=1/P$ for *all* signs. Indeed the
active $j$ term in $g$ dominates for large
$J$ since $gamma_i=0$, $gamma_j=1$ and
$abs(D_j)>=1/P$ by the active comparison.

#pagebreak()
= Separating the rows

Here are the precision conventions for
the rest of the argument. The dominance
of the active term on page twenty-eight
uses a sufficiently large $J$ fixed before
the accuracy requirements. In fact $D_j$
has a constant lower margin by (10),
$abs(D_i)>=1/4$ and $nu_i$ bounded below
by a constant. The exterior terms have
polynomial bounds independent of $J$ at
these small radii, and the active radical
has modulus comparable to $d_0 n^(-J/2)$.

Use the thresholds of page twenty-two of
#pl. Take five successively large powers
$R_1,...,R_5$. At a threshold $n^(-R_b)$
with at least five $abs(D_s)$ above it,
counting equality, keep all rows and mark
five such representatives. Otherwise stop
when there are between one and four above
the threshold and no additional ones above
the next. The active one qualifies already
at the first threshold, so one of these
rules applies. In the latter case call the
ones above the threshold strong. On all
other changing rows, called weak, set $xi_s$
and $w_s$ to zero at cost $P n^(-R_(b+1))$.
The fixed row stays unchanged. The bound
on $abs(x)$ persists.

At one point of the disk we may use
$
          abs(v_s-v_r)>=1/P, quad
          abs(xi_s-xi_r)>=1/P_b
$
for distinct representatives in the first
inequality and when at least one is marked
or strong in the second. Here $P_b$ can
depend also on $R_b$. We give the selection
and then check the quartic with the fixed
row present.

#pagebreak()
= Selecting a point

The differences of the $v$ entries have
numerators with an inverse polynomial lower
bound on coefficient norm, after multiplication
by the corresponding two affine $rho$ factors.
Indeed evaluate at the zero of a factor with
a substantial $j_s$ and use the other pole's
separation, by page twenty-six. Likewise
each required difference in the $xi$ entries
has affine coefficient norm at least $1/P_b$.
Evaluate at the zero of the other $rho$ when
one row is marked or strong, also if the
other $xi$ was set to zero.

Now avoid small inverse polynomial disks
around all numerator zeros in the disk of
inverse polynomial size available in $T_0$.
There are a bounded number of excluded disks.
On the remaining set each numerator has the
required lower bound with possibly increased
polynomial losses, by factoring and comparing
with the maximum on the unit circle. The
denominators have polynomial upper bounds.
This justifies the simultaneous choice.

Write $e$ for an error consisting of terms
as small as required, together with
$P n^(-R_(b+1))$ if rows were truncated.
In what follows write $approx$ for equality
up to $P_b e$. All operations described
involve only a bounded number of polynomial
losses in $P_b$. Thus the next exponent can
be taken large enough for all losses from
the present one. The test will force
$
                   beta approx 0, quad h approx 0, quad f approx 0
$
at every sign choice at this one point.
That suffices since the maximum of $beta$
and the moduli of $h,f$ over the signs is
one by the definition of $theta_0$.

#pagebreak()
= Five marked representatives

Take the symmetric four-linear polarization
of (11). On four distinct changing rows in
the parentheses on page twenty-eight the
value is $approx 0$. Indeed take the coefficient
of the product of those signs and divide
by $24$ and the four factors $ell_s$. The
fixed row drops out at this degree. We can
subtract rows in any slots with disjoint
index sets used in the different slots.

Pair each of the five marked representatives
with a different unmarked one. Take four
of the five differences in the four slots.
Only the term $-beta x^3 v$ can contribute.
Dividing by the four nonzero $xi$ differences
gives
$
            beta sum_(s r) frac(v_s-v_r,xi_s-xi_r) approx 0
$
on each choice of four pairs. Subtracting
and summing makes each individual summand
times $beta$ approximately zero. Thus
$beta approx 0$ by the choice of point.

Now two differences on disjoint pairs and
two other distinct rows give
$
   (xi_s-xi_r)(h_a-h_b)+(xi_a-xi_b)(h_s-h_r) approx 0 .
$
For any three disjoint pairs with substantial
$xi$ differences every two slopes in $h$
against $xi$ therefore have sum $approx 0$.
All three slopes are $approx 0$. Every
other pair misses at least one of those
three, so all $h_s$ are $approx 0$ since
$h_i=0$. Four distinct signs now give that
every sum of four $f_s$ is $approx 0$ by
the term $f l^3$. Hence all $f_s approx 0$.

#pagebreak()
= The fixed row and the other case

In the case just treated let $h_0,f_0$
denote the entries of the fixed row.
Equation (11) gives
$
                       f_0 l-x h_0 approx 0
$
since the active pole dominates in $l$
and thus $abs(l)>=1/P$ on all the signs.
Take the coefficient of a single changing
sign to obtain $f_0-xi_s h_0 approx 0$.
Two distinct marked representatives give
$h_0 approx f_0 approx 0$ by the separation.
This finishes the first case.

Otherwise there are at most four strong
representatives, one of which is active.
There are at least nine weak ones. Freeze
the strong signs arbitrarily and use just
the weak ones. Both $x,w$ are now constant,
and $abs(x)>=1/P$. The coefficients of
four distinct weak signs give as before
$
                        f_s approx 0 quad "on weak rows".
$
Indeed only $f l^3$ can contribute. Omit
these entries to the allowed precision.
Write $f_c$ for the resulting constant,
which may depend on the strong signs.

The coefficient of three distinct weak
signs now gives
$
                 3 f_c-x(h_a+h_b+h_d) approx 0
$
after dividing by twice the three row
multipliers. The last term of (11) has
degree at most one in the weak signs.
It follows by subtraction that the weak
$h_s$ agree to the allowed precision.
Taking $H_c$ equal to any one of them,
we get $f_c approx x H_c$ for all strong
signs, with the *same* $H_c$.

#pagebreak()
= Two weak signs

Replace $h$ by $h-H_c l$ and $f$ by
$f-H_c x$. This leaves (11) unchanged.
Now $f approx 0$ and $h$ is approximately
a constant, say $h_c$, in the weak signs.
The coefficient of two distinct weak signs
gives $x h_c approx 0$, so $h_c approx 0$
for every choice of strong signs. Changing
the active sign in particular gives
$h_i-H_c approx 0$. Thus $H_c approx 0$.
We have $f approx h approx 0$ before the
replacement too.

Finally the coefficient of a single weak
sign in the remaining term gives
$
                    beta x^2 (w-x v_s) approx 0.
$
Subtract for two distinct weak representatives
and use $abs(x)>=1/P$ and separation of $v_s$.
This proves $beta approx 0$ in the last case,
a contradiction as on page thirty. This
argument, including the fixed row, used only
the thirteen local sign changes. All other
signs could have remained completely
unspecified.

It follows that (4) holds with $theta=1$
in (7). In particular no small denominator
depending on the unpaired labels is used
under variation of the inputs. The scale
$theta_0$ on page twenty-seven was used only
at the center. We record next the order of
the precision choices and then the count.

#pagebreak()
= Order of the choices

First fix the geometry of the scaled disks,
the absolute number of groups and the fixed
paths, using pages six through ten and
seventeen through twenty-two. The Hessian
bounds there are independent of $K$. Fix
$J$ large enough for active dominance and
the return disk margins. Only polynomial
bounds with fixed exponents are required
for these steps.

Next fix the five thresholds in the order
on pages twenty-nine and thirty. The estimates
through page thirty-three require errors
smaller than fixed inverse powers using all
these choices. They come from the Taylor
error in (11), the comparisons (10), and
the very small error in (9). The first two
in turn require only that (8) be sufficiently
small, since the changes of scale in (10)
cost polynomial factors. Propagating (8)
over bounded chains needs just fixed powers
of the accuracy in (6). Thus $K$ sufficiently
large suffices, independently of $F_*,M,R$.
The estimate (9) will use $R$ chosen last.

Fix the cutoff exponents including $F_*$
sufficiently large after $K$. Then take $M$
sufficiently large for the matching argument
on pages fifteen and sixteen. Finally choose
$R$ so that the gain on page seven suffices
for page fifteen and for (9), including
the polynomial loss of the descent and the
cost $exp(2 n^M)$ of the pointwise scale.
In the very small amplitude range the
matching estimate may itself use a larger
fixed power in (4). Thus a single sufficiently
large power works in all cases with the
indicated choices of $theta$. All uses of
near cancellation have allowed errors up
to these fixed thresholds.

#pagebreak()
= Returning to the count

Use the scales on pages four through seven
of #ar with
$
 u=abs(X)/S, quad d=min_T abs(Q(T))/S, \
               S=max(1,abs(X),abs(Y),abs(D)).
$
In these formulas $u$ is a position scale.
Put $tau=n^(-F)$, $r_*=n^(-F_*)$, $tau_-=n^(-F')$.
Take $F$ sufficiently large after $K$, then
$F_*$ and $F'$ sufficiently large in order.
At $d<=2tau$ there is a unique quartet of
two levels. Its four moduli are comparable
to $d$ up to $P$, the remaining moduli have
inverse polynomial lower bounds and $S<=P$,
with these powers independent of $F$.
There are no physical roots at these distances.
These facts follow from the gaps and the
quartet hypothesis by interpolation as there.

First take the cost
$
                       H=sqrt(n) (log n)^(3/2)
$
and use just one selected $i$. Take
$
              tau_c=exp(-F_c H), quad eta=exp(-G H)
$
with large fixed powers after $F'$. In the
strip $u<=2eta$, $d>=tau_c/2$ choose agreeing
radicals as on page five of #ar. For
$sigma>=n^(-K)$ there is no collar
$tau/2<=d<=2tau$ with active $i$. Indeed
the even row isolating that level gives
$
 abs(d_i)<=P(eta/tau+sigma exp(-n^2)
                                  +(sigma+eta)tau^(3/2)),
$
contradicting $abs(d_i)>=sigma/4$.
For smaller $sigma$ our estimates (4)
apply at all such contacts. The charts and
the branch selection are as on page six there.

#pagebreak()
= Using a single selected level

Use the multiplier and cutoffs on pages
twenty-nine through thirty-six of #ar with
the two apertures on pages forty and
forty-one. We check the requirements.
The width $w_*=abs(u_m-u_1)$ is at least
$1/P$ and every level gap is at least
$c_1 w_(*)/n$ by the comparability on page
four here. Thus within $w_* sqrt((log n)/m)$
of $u_i$ there are $O(sqrt(n log n))$ levels.
The same conclusion holds within
$sqrt((log n)/m)$ if $w_*$ is bounded below
by a fixed positive constant.

Hence the Chebyshev polynomial and the
factors vanishing at near levels there have
total degree $O(sqrt(n log n))$ and cost
$O(H)$ in the logarithm. The inverse roots
used in those apertures have only possible
pole $R(u_i)=0$, controlled by (4) or the
absent collar exactly as there. The physical
estimate uses $u_i>=c_0$. The counts at near
and far contact bands missing $i$ use just
the level and strength margins and the
quadratic interpolation estimates, independent
of any symmetry in the list of levels.

Take the increasing cycle over all the signed
nodes as in that proof,
$
           Y_0=product_(T arrow.r T')
                        abs((1+r_T/r_(T'))/2).
$
It is at least one on physical lifts and
at most $P max(1,d^(-2))$ on (3).
With the new scalar bounds this gives the
combined test of page thirty-three there,
with the same input independent majorant
$
     C H bold(1)_(d>=exp(-C H), Y_0>=exp(-C H)).
$
The trace argument there gives (1). We give
details for the second cost below.

#pagebreak()
= Using all selected levels

For the additional bound now take
$
                H=(1+b) log n
$
where $b$ is the longest run on page three.
Use $tau_c,eta$ as on page thirty-five here
with this new cost. Take the same choice of
agreeing radicals in the strip. For every
unselected level $l$ choose a closest selected
level $j(l)$ in index distance. Then
$abs(l-j(l))<=b$. Use the multiplier
$
      B_*=exp(C_1 H)
         product_("unselected "l)
           abs(frac(Q(sqrt(u_l)),Q(sqrt(u_(j(l))))))^5 .
$
All actual sites have nonzero radicals on the
lifts. The logarithm of this multiplier is
harmonic along solution disks.

At physical lifts $B_*>=1$ for large fixed
$C_1$. Indeed the logarithms of the normalized
moduli $abs(Q(T))/S$ have variation $O(log n)$
on the positive nodes in order at any solution
with $d$ at least a fixed inverse polynomial,
including physical solutions. The values
are in an inverse polynomial to constant
range and the squared modulus is a real
polynomial of bounded degree, so only a
bounded number of monotone intervals occur.
Each step of the level list is traversed by
at most $2b$ of the chosen paths from $l$ to
$j(l)$, since the levels are monotone and
the index distances are at most $b$. This
proves the lower bound. The same proof gives
$B_*<=exp(O(H))$ wherever $d>=tau_- /2$,
with constants independent of $F_c,G$.

#pagebreak()
= The other contacts

If $d<=2tau$ and both active levels are
unselected, all selected levels are exterior.
Then
$
                         B_*<=exp(O(H)) d^10 .
$
Indeed replace the two active normalized
moduli used in the product by one. This
list again has variation $O(log n)$ in the
logarithms, since the other entries have
fixed polynomial bounds in both directions.
The same path count applies. Restoring the
two entries gives the factor $d^10$ up to
$P$ since each occurs just as a numerator.

Use the inner test
$
                         (log(B_* Y_0)+1/4)_+
$
down to $d=tau_c$ at these contacts and
zero below. The displayed estimate makes
it zero in the collar of that cut. At a
contact containing any selected level
choose one such $i$ according to a fixed
rule on the quartet. Use the absent collar
of page thirty-five where available, cutting
at $tau$. Otherwise cut at $tau_-$ with
subtraction of
$
                        C_2 H chi(abs(t)/r_*)
$
inside the positive part, as on page
thirty-two of #ar. Here $chi$ is smooth,
nonnegative, one up to one and zero from
two on. Choose $C_2$ large after the
polynomial powers and multiplier bounds.
We have $d/P<=abs(t)^2<=P d$ by agreement
and the active estimates, so the subtraction
vanishes near $2tau$ and gives zero test
at the lower cut. No selection or chart
has a boundary within a band of use.

#pagebreak()
= Gluing and counting the charts

The outer logarithmic test on page
thirty-three of #ar applies unchanged
with this cost. Its multiplier
$
             exp(C_3 H) (abs(X)/R_0)^4 , quad
              R_0=(product_T abs(Q(T)))^(1/n)
$
dominates $B_*$ near $u=eta$ wherever
used, for large $C_3$ after $G$. With
the cycle it gives zero test at its own
cut $d=exp(-C_4 H)$ for sufficiently large
$C_4$ since $u<=P d$ and $R_0/S>=d^(4/n)/P$
at small quartets.
Use the maximum with the inner test up
to $u=eta$. Thus for either cost we have
the majorant of page thirty-six here,
and the weight is continuous and at least
$1/4$ on physical lifts.

For the smaller costs the chart and sign
counts need care. On a band
$r_*<=abs(t)<=2r_*$ where the smooth
cutoff can contribute, $Y_0>=exp(-C H)$.
Every partial product of the cycle factors
costs at most $P$ by the polynomial range
and modulus variation. Delete edges incident
to the quartet and those with factor below
$1/n$. This removes $O(1+frac(H,log n))$ edges
at cost $exp(O(H))$ for the choices.
On the remaining paths replace the radicals
by their center values as on page
thirty-four of #ar, with relative errors
at most $n^(-2)$ in each retained factor.
This uses the fixed exterior gaps and $F$
sufficiently large. The product remains
at least $exp(-O(H))$.

#pagebreak()
= Averaging for either cost

At the center, the sum over exterior signs
of the squared retained product is at most
$exp(O(H))$. Indeed each path contributes
one free initial sign. On its edges summing
over the successive relative signs gives
factors
$
                     frac(1+abs(r_T/r_(T'))^2,2) .
$
Their product costs at most $P$ over all
retained edges by the exterior logarithmic
variation, summing the positive increments.
There are $O(1+frac(H,log n))$ free signs, including
isolated vertices. Thus at most $exp(O(H))$
charts can contribute over the input disks.

As on pages thirty-four through thirty-six
of #ar, (4) excludes solution curves in the
graphs of the smooth cutoff at the original
input. The resulting subharmonic test on
any solution curve vanishes by compactification
and variation of a ratio of quartic values,
proving isolation on the physical lifts.
Pass to nearby good centers preserving (4)
with a factor two. In the trace submean,
the smooth correction costs $P$ per chart
by Jensen in the input line and integration
in $t$ as there. For the final mean over
independent disks of radius $exp(-n^2)/4$
use (2) of #pr with precision $2n^2$.
Its page eleven gives the sign bound
$exp(O(H))$ for the majorant since both
logarithmic thresholds are $O(H)$, also
when $H=log n$. All columns use at most
four radicals and the individual ones give
rank three everywhere. Conservation of
number and the two choices of height now
give the stated estimates.
