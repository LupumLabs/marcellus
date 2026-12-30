#set document(title: "Smooth spacing and strength profiles at reflected contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let ls = link("maxwell-local-signs.typ")[local signs]
#let ar = link("maxwell-arithmetic-levels.typ")[arithmetic grids]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pr = link("maxwell-pivot-precision.typ")[largest minors at exponential precision]
#let pt = link("maxwell-parabolic-triples.typ")[triples of levels]
#let ii = math.upright("i")

= Smooth profiles on a parabola

Place $n=2m$ signed charges at
$(T,T^2,0)$ for $T=plus.minus sqrt(u_l)$,
$1<=l<=m$. Write
$
   q_(l,plus.minus)=d_l plus.minus b_l, quad
          A_l=sqrt(u_l) b_l, quad a_l=abs(A_l)^(1/3).
$
We give a subexponential bound on real
equilibria for varying profiles of the
gaps and of $a_l$. For example take the
$u_l$ from any fixed increasing smooth
function of $l/m$ bounded away from zero,
with derivative between fixed positive
constants, and take $a_l$ proportional to
the values of any other smooth positive
function. Under the margins on page two
the count is at most
$
           exp(O(sqrt(n) (log n)^(3/2))) .                quad (1)
$
We allow all signs of the $A_l$ and arbitrary
$d_l$. At exact opposition throughout, count
only isolated real equilibria.

In other examples the largest and smallest
gaps can differ by *any fixed power* of $n$,
with similar variation in the odd strengths.
We give a neighborhood count about a single
level that controls the bound in these cases.

The proof is on paper. We use #ls with a
scale chosen from the two ends of a contact.
Only finitely many neighbors at either end
need to be close to a lattice. The two
local spacings and the two local magnitudes
can be very different. An extension on
page thirty localizes the smoothness
condition further.

#pagebreak()
= Hypotheses

Fix $A,L,C>=1$, $0<c_0<1$ and
$epsilon,delta>=0$ with
$
                       theta=epsilon+delta<1/3 .
$
Require
$
    c_0<=u_1<dots<u_m<=1, quad a_l>=n^(-A), \
        u_(l+1)-u_l>=n^(-A), quad n^(-A)<=abs(q_T)<=1 .
$
Also require $abs(sum T)>n^(-L)$ on every
four distinct signed parameters except
two complete levels.

Use the right gap $g_l=u_(l+1)-u_l$ at
$l<m$ and put $g_m=g_(m-1)$. Set
$
                       w_l=a_l^2/g_l .
$
For all distinct $i,j$ with $k=abs(i-j)$
require
$
 abs(u_i-u_j)&>=C^(-1) max(g_i,g_j) k^(1-epsilon), \
              w_i/w_j&<=C k^delta .                        quad (2)
$
Finally, for a sufficiently small fixed
$eta>0$, require at consecutive labels
$
  abs(g_(l+1)/g_l-1)<=eta, quad abs(w_(l+1)/w_l-1)<=eta .     quad (3)
$
The choice of $eta$ can depend on the fixed
data on this page. We prove existence of
such a tolerance.

In particular we can take
$epsilon=delta=0$ for gaps within any fixed
factor of one another and magnitudes $a_l$
also within any fixed factor. In that case
(3) holds eventually if the two lists of
consecutive ratios approach one uniformly.
This includes the profiles of page one.
We will not require any smoothness of
$d_l$.

#pagebreak()
= A cost about one level

Count off-site real solutions of
$
     sum_T q_T frac(x-P_T,norm(x-P_T)^3)=0, quad
                 P_T=(T,T^2,0).
$
Set $sigma=max_l abs(d_l)$. At $sigma=0$
count only isolated real solutions.
Otherwise put
$
   D_l=frac(d_l,sigma), quad epsilon_l=frac(A_l,a_l^3), quad
                   mu_l=frac(epsilon_l D_l,a_l).
$
Call $i$ selected if
$
               abs(mu_i)>=0.999 max_l abs(mu_l).             quad (4)
$
With $W_*=u_m-u_1$ take a selected $i$
and $0<r<=r_0$, for sufficiently small
$r_0>0$ depending only on $c_0$. Let
$
 M_(i)(r)&=hash {l!=i:abs(u_l-u_i)<=r W_*}, \
 N&=M_(i)(r)+ceil(frac(log n,r)).
$
Let $b$ be the longest run of consecutive
unselected levels, using zero for none,
and put $J=min(N,1+b)$.

*Theorem.* Under the hypotheses on page
two, for sufficiently large $n$, the count
is polynomial at $sigma=0$. For $sigma>0$
all solutions are counted, including complex
local multiplicities on positive lifts off
the site plane. Their count is at most
$
                         n^(O(J)) .                          quad (5)
$
Moreover if $J=o(n)$ the count is $exp(o(n))$.
The constants are uniform in $sigma,i,r$
and the profiles, with dependence allowed
on the fixed data of page two. One choice
of $i,r$ suffices for the whole array.

#pagebreak()
= Consequences

If for a fixed $D>=1$ and $c>0$ we have
$
          abs(u_j-u_i)>=c W_* (abs(j-i)/m)^D                 quad (6)
$
at the chosen level, take
$r=((log n)/n)^(D/(D+1))$. Then
$M_(i)(r)=O(m r^(1/D))$, and (5) gives
$
        exp(O(n^(D/(D+1)) (log n)^(1+1/(D+1)))) ,           quad (7)
$
with constants depending also on $D,c$.
For the comparable gaps of page two we
may use $D=1$, proving (1).

More generally, for a sequence of arrays
suppose
$
  lim_(r arrow.r 0+) limsup_(n arrow.r infinity)
                              frac(M_(i)(r),n)=0
$
with a choice of selected level on each
array. Taking $r$ slowly decreasing to
zero gives $J=o(n)$ and the subexponential
conclusion. The condition is only on the
density near the selected levels. We have
a polynomial bound if $b$ stays bounded
even without any density condition.

The dependence on $w_l$ in (2) is useful.
It permits the gap to change substantially
when accompanied by a corresponding change
in the odd strength. The $w_l$ themselves
can have ratios growing as a power of $n$.
On the next page we give concrete arrays,
including the margins on signed parameters.

#pagebreak()
= Wide ranges

Take any fixed $D>=1$, $0<=delta<1/3$ and
$0<lambda<1$. Put $h=m^lambda$. For example
start at
$
      u_l=1/4+frac(1,4) ((l+h)/(m+h))^D , quad
                 w_l=c_m (l+h)^delta .
$
Allow errors of size $n^(-D-4)$ in $u_l$ and
use actual gaps in $a_l^2=g_l w_l$. Choose
$c_m$ so that $max_l a_l=1/4$. The ratios of
extremes among the gaps and the $a_l$,
respectively, are comparable to
$
    m^((1-lambda)(D-1)), quad
                m^((1-lambda)(D-1+delta)/2).
$
We use comparability up to positive fixed
factors throughout.

Indeed the gaps are comparable to
$(l+h)^(D-1)/m^D$ by the mean value theorem,
with adjacent ratios tending uniformly to
one. Over any interval of indices its last
half has gaps comparable to the largest
endpoint gap. This gives (2) with $epsilon=0$
since $(j+h)/(i+h)<=1+abs(j-i)$ for $j>i$.
The power difference also gives (6) at
every level by $(x+y)^D>=x^D+y^D$ for
nonnegative arguments. These bounds survive
the indicated errors.

We can choose the square roots on a mesh
$n^(-K)$ for an integer $K>D+12$. Each
allowed interval contains more than $n^6$
choices at large $n$. Every unwanted zero
sum excludes at most one choice of one
parameter after fixing the others. A union
bound gives the quartet margin with $L=K+1$.
Take arbitrary odd signs and any $d_l$
consistent with the strength margins, for
instance $abs(d_l)<=abs(b_l)/2$ with $A$
large. Thus (7) applies.


#pagebreak()
= Contact scales

The case $sigma=0$ and the site plane are
covered as on page sixteen of #pt. Use
$sigma>0$ below. We follow pages four
and five of #ls with
$
    R(y)=y^2+(1-2Y)y+D, quad Q(T)=R(T^2)-2X T, \
    r_T^2=Q(T)!=0, quad V=sum_T q'_T/r_T, \
                    0=sum_T frac(q'_T,r_T^3)(1,T,T^2) .      quad (8)
$
Here $D$ is a position coefficient. Use
exactly the input disks there, namely
$
         q'_T=(1+z_(g(l))) q_T+sigma^3 y_T ,
$
with common $z$ for $l,m+1-l$ and an
individual $y$ at each site. All radii are
$exp(-n^2)$. The group name $g(l)$ is
independent of the gap $g_l$.

Fix any selected $i$ and any $j!=i$. Use
$P$ for changing polynomial bounds in $n$
whose exponents can depend on fixed choices.
By (4), $abs(D_i)>=1/P$ since $max abs(D_l)=1$
and $1/P<=a_l<=1$. This inverse polynomial
margin replaces the constant on page four
of #ls. At $sigma>=n^(-K)$ for fixed large
$K$ the absent collar argument of page
thirty-five there still works. Indeed the
cut powers may be chosen sufficiently
large after $K$ and this margin.

Use smaller $sigma$ for the scalar test.
The initial charts have
$
 R(u_i)=t^2, quad R(u_j)=t^2 (c+z), quad X=t^2 b_* ,
$
for each $w^3=-A_j/A_i$ and $c=w^2$.
The root $w$ is unrelated to $w_l$.
Use agreeing roots within each level with
active initial values $1,w$ after division
by $t$.

#pagebreak()
= The estimate to prove

On the holomorphic stationary graph of
$p=t V$ in $b_*,z$ write $p_*$ for the
stationary value. As on page five of #ls
we need some $theta_*>0$ fixed throughout
the variation in a chart, with
$
   cal(R)(t)=frac(t p'_(*) (t)-p_(*) (t),sigma theta_*), \
   sup_(abs(t)<=4r_*) abs(cal(R)(t))<=P , \
   sup_(abs(t)<=r_* /2) abs(cal(R)(t))>=exp(-P) ,           quad (9)
$
for a sufficiently small inverse polynomial
$r_*=n^(-F_*)$. The first bound is for all
the disks, the second at the original input.
The graph and the first bound for $theta_*=1$
use just the usual inverse polynomial margins.
In fact the transverse Hessian at the center
and amplitude zero has diagonal zero and
mixed derivative of modulus at least $1/P$,
and then one uses oddness at zero amplitude.
Nonreal $w$ gives (9) with this scale using
$D_i+D_j/w$ and $abs(D_i)>=1/P$ as there.

Take $w$ real. Write
$
   B=abs(i-j), quad Delta=abs(u_i-u_j), \
   s_o=frac(Delta g_o,a_o^2)=frac(Delta,w_o) quad (o=i,j),
                      quad S=min(s_i,s_j).
$
Here $S$ is a scale for the local chart.
Later we use a different letter for the
position norm. By (2) both $s_i/s_j$ and
its reciprocal are at most $C B^delta$.
The scale $S$ and its reciprocal are at most
$P$. The initial radius in (9) can be taken
much smaller than $a_i sqrt(S)$.

#pagebreak()
= Exterior estimates

Set
$
 v=t/a_i, quad U=v^2, quad zeta=z/c, quad W=U zeta, \
 alpha_l=frac(u_l-u_i,u_j-u_i), quad
          L_l=(u_l-u_i)(u_l-u_j), \
 N_l=(1-alpha_l)a_i^2+alpha_l a_j^2, quad C_l=alpha_l a_j^2 .
$
Thus $R(u_l)=L_l+N_l U+C_l W$. The term
exterior will mean $l!=i,j$, possibly
inside the interval. Use
$
          k_o=abs(l-o), quad k=min(k_i,k_j).
$
The constants in the next inequalities
are independent of the contact and $n$.
For $o=i,j$,
$
   frac(S a_o^2,Delta abs(u_l-u_o))
             <=C k_o^(-1+epsilon), quad
   frac(S a_l^2,Delta abs(u_l-u_o))
             <=C^2 k_o^(-1+theta) .
$
The first uses the endpoint gap $g_o$
in (2). The second uses $g_l$ and
$w_l/w_o<=C k_o^delta$. Consequently
$
 S frac(abs(N_l)+abs(C_l),abs(L_l)) &<= C_1 k^(-1+epsilon), \
 S frac(a_l^2,abs(L_l)) &<= C_1 k^(-1+theta) .                quad (10)
$
For the first divide the two linear
interpolation terms separately by $L_l$.
For the second use the triangle inequality
for $Delta$.

For a label outside the interval whose
nearer endpoint is $o$, both estimates
also hold with $s_o$ replacing $S$ and
$theta$ replacing $epsilon$. For the
first inequality the other endpoint costs
at most
$
                   C^2 B^delta (k+B)^(-1+epsilon)
                                     <=C^2 k^(-1+theta).
$
For the second use $abs(L_l)>=Delta abs(u_l-u_o)$.

#pagebreak()
= Extending the graph

At central inputs and zero amplitude put
$b_*=0$. Denote the roots there by
$r_l^2=R(u_l)$ and take
$
 r_i=a_i v, quad
       r_j=-epsilon_i epsilon_j a_j v sqrt(1+zeta).
$
The remaining stationary equation is
$
 epsilon_i (1-(1+zeta)^(-3/2))+v^3 H(U,W)=0, \
 H(U,W)=sum_(l!=i,j) frac(A_l,r_l^3) .
$
For $abs(U),abs(W)<=c_1 S$ with $c_1$
sufficiently small, the exterior evaluations
are comparable in modulus with $abs(L_l)$
by (10). Also
$
    S^(3/2) abs(H)<=C_2 sum_(k>=1) k^(-3(1-theta)/2)<=C_3 .
$
There are at most four labels per $k$ and
$theta<1/3$. The derivative in $W$ has
the same bound with one more power of
$S$ on the left on a smaller bidisk.

Hence the graph extends at zero amplitude
to $abs(v)<=c_2 sqrt(S)$ for small fixed
$c_2$, by contraction with the active
derivative in $zeta$. In these coordinates
the mixed derivative in $b_*,zeta$ is
bounded below in modulus by a fixed multiple
of $a_i^3$, since the first equation is the
$b_*$ derivative divided by $2 a_i^3$.
The diagonal still vanishes by oddness.
The radical and inverse radical bounds for
the active terms divided by $t$ and for
the exterior terms are polynomial. Thus the
extension persists with polynomial bounds
in an inverse polynomial amplitude disk,
by the same implicit estimates as on page
seven of #ls.

#pagebreak()
= Two potentials

Argue from failure of (9) with $theta_*=1$
and lower target $exp(-n^(R_*))$ where we write
the large exponent as $R_*$ below. First
apply three circles on the extended disk,
then expand at zero amplitude, as on page
seven of #ls. Shrinking the extended radius
by a fixed factor gives on the graph at
zero amplitude
$
         abs(t^2 frac(dif,dif t) sum_l frac(D_l,r_l))
           <=P e, quad e=sigma+exp(-n^(R_*-1)) .             quad (11)
$
Indeed division by the amplitude has
polynomial cost by Cauchy's inequality.
The ratio of logarithmic radii for the
propagation costs $O(log n)$ for fixed
$F_*$. Differentiation in the amplitude
at zero uses stationarity. Here and in
the next steps the polynomial losses can
be taken independent of $K,F_*,R_*$.

The pole coefficient in the $v$ variable
gives $abs(mu_i-mu_j)<=P e$. Write $mu=mu_i$.
Replace $mu_j$ by $mu$ for the following
calculation. The potential sum in (11) is
then regular, within $P e$ of a constant
$C_*$ on a smaller disk of the same scale.
Indeed the replacement costs $P e$ in
the regular part by the Taylor estimate,
and (11) bounds all nonconstant orders by
Laurent expansion on a circle. The constant
has polynomial size by the exterior bounds.

Define the second exterior function
$
       J_(0)(U,W)=sum_(l!=i,j) frac(epsilon_l a_l mu_l,r_l)-C_* .
$
We claim for fixed $c_3>0$ sufficiently
small,
$
  sup_(abs(U)<=c_3 S) (abs(H(U,0))+abs(J_(0)(U,0)))
                                   <= P e^(1/10).            quad (12)
$

#pagebreak()
= Reduction to two coefficients

Suppose $H(U,0)$ exceeds $e^(1/10)$ in
modulus on a sufficiently small fixed
fraction of the disk on page nine. Apply
pages ten and eleven of #ls with $a_l$
in place of $p_l$, $J_0$ in place of $J$
and the common denominator there equal
to one. We give the precise comparison.

Set $s=v^3/epsilon_i$. Then $y=s H(U,W)$,
$W=U((1+y)^(-2/3)-1)$, and
$
     J_(0)(U,W)-mu U H(U,W) frac((1+y)^(1/3)-1,y)=O(P e)
$
by the two active terms. The needed uniform
unit bound for division of the odd part
follows on $abs(U)<=c_4 S$, $abs(s)<=c_4 S^(3/2)$
from page nine. Hence the even coefficient
of order three in $U$ and the coefficient
of order two after odd division give,
with $h_l=epsilon_l r_(l)(0)^(-7)$,
$
 sum_l h_l a_l N_l^2 (mu_l N_l+2mu a_l^2)&=O(P e^(1/5)), \
 sum_l h_l a_l N_l (2C_l-N_l)
       (mu_l N_l+frac(4mu,3)a_l^2)&=O(P e^(1/5)).              quad (13)
$
Here and through page fourteen sum only
over exterior labels. In detail the odd
part divided by $-frac(2v^5,3 epsilon_i)$ is
$H(U,0)$ times the function $B_1$ there.
Poisson comparison gives the upper bound
$P e^(1/5)$ for $B_1$ on half the disk from
the assumed lower value of $H$. All Cauchy
losses at these orders are polynomial.
The subtracted constant contributes to
neither equation of (13).

If instead $H(U,0)$ is bounded by the threshold,
(12) follows directly from the implicit unit
and the potential, as on page fourteen there.
We will exclude (13).

#pagebreak()
= Uniform nearest terms

Split the exterior into the labels outside
the closed interval and those inside.
Take real parts of (13) if the outside
is nonempty, imaginary parts otherwise.
The real factors in (13) and the phase of
$r_(l)(0)$ select exactly that part.

If using the outside, make one list from
each endpoint, possibly empty, in order
of increasing index distance $k$. If using
the inside, $B=m-1$, and we use the two
lists from the endpoints up to the middle,
putting any common middle label on one
list only.

We justify uniform inequalities by sequences
with $n arrow.r infinity$ and the upper bound
$eta$ of (3) tending to zero. Once proved
with fixed strict slack along subsequences
of every such sequence they hold for some
fixed $eta>0$ and all sufficiently large
$n$. Otherwise choose failures with
$eta<=1/h$, $n>=h$ and $h arrow.r infinity$.
We can assume the choices of lists are fixed
as to emptiness, and that $B$ is constant
or tends to infinity.

The first normalization at each endpoint $o$
is division by
$
  abs(mu) s_o^(-7/2) (B/(B+1))^(7/2) .
$
In the second sum also divide by $1+2/B$.
The factors involving $B$ tend to one for
the inside case. The different divisors
are used to compare *terms* on their
respective lists. Combined units use their
sum over the nonempty lists only.

By (4), $abs(mu_l)<=1.002 abs(mu)$. On the
outside the absolute normalized terms of
both sums are bounded by
$
                         C_5 k^(-7(1-theta)/2)
$
by the last part of page eight, using one
half power of $a_l^2/abs(L_l)$ and three
powers of the indicated ratios in (10).

#pagebreak()
= Comparing scales

First suppose $B$ tends to infinity. For any
fixed $k$ on the list from $o$, the distance
to $u_o$ is $(k+o(1))g_o$ by (3), and
$a_l/a_o arrow.r 1$. The distance divided by
$Delta$ tends to zero by (2). For the other
endpoint $o'$,
$
      frac(k g_o,Delta) frac(a_(o')^2,a_o^2)
              =frac(k g_(o'),Delta) frac(w_(o'),w_o)
                       <= C^2 k B^(-1+theta).
$
Thus $N_l/a_o^2 arrow.r 1$, while
$(2 C_l-N_l)/a_o^2$ tends to $-1$ for $o=i$
and to $1$ for $o=j$. Also
$
                   frac(abs(L_l),Delta g_o) arrow.r k .
$
For each first term the two normalized
moduli have lower limits at least
$2-1.002$ and $4/3-1.002$. The respective
upper limits at $k>=2$ are at most
$
          (2+1.002) k^(-7/2), quad (4/3+1.002) k^(-7/2).
$
Consequently on each outside list the
upper limits of the two absolute tail sums
are strictly below $0.4,0.31$, respectively,
by domination on page twelve and
$sum_(k>=2) k^(-7/2)<0.13$.

For the inside add the absolute tails first
in original units and divide by the sum of
the two corresponding divisors. These
normalized tails have the same upper limits
just stated as bounds. Indeed the finitely
many first places obey the individual bounds
above, and after this combined normalization
(10) gives the summable domination of page
twelve. The combined divisor is at least
a fixed multiple of $abs(mu) S^(-7/2)$.
This reasoning allows either one of the two
scales to dominate the other arbitrarily.

#pagebreak()
= Bounded index distance

If $B$ stays fixed, only outside lists are
used. For fixed $k$ all gaps and magnitudes
involved have respective ratios tending
to one by (3). Thus
$
 frac(L_l,Delta g_o)& arrow.r k (1+k/B), quad
       N_l/a_o^2 arrow.r 1 , \
 (2C_l-N_l)/a_o^2& arrow.r plus.minus (1+2k/B)
$
with the minus sign on the list from $i$.
The normalization on page twelve gives
the same first lower limits as on page
thirteen. The upper limits for later terms
are those on page thirteen times the
respective factors
$
   p^(-7/2), quad p^(-7/2) frac(1+2k/B,1+2/B),
                  quad p=frac(B+k,B+1).
$
Both are at most one since the quotient
is at most $p^2$ by expansion. Thus the
same absolute tail bounds hold, using
domination again.

We have proved uniformly that first terms
on nonempty lists have normalized moduli
at least $0.99,0.32$ with tails bounded
in the combined units by $0.4,0.31$.
Moreover in the first terms $N_l$ is positive
and both brackets in (13) have the sign of
$mu$. The signs of $2 C_l-N_l$ are opposite
on the two lists. The first sum therefore
forces two nonempty lists with opposite
first signs from $h_l$, and the second sum
is then impossible. Indeed $K$ sufficiently
large makes both errors negligible after
the combined normalizations, which have
inverse polynomial margins. This proves
(12) with fixed choices of the tolerance
and the exponents as stated.

#pagebreak()
= Very small amplitude

We first handle $sigma<=exp(-n^M)$ for fixed
sufficiently large $M$. Use $R_*$ sufficiently
large after $M$ in the assumed failure on
page ten. On $W=0$ write
$
 T_0=t^2=a_i^2 U, quad rho_(l)(T_0)=L_l+N_l U.
$
By Cauchy estimates on (12) the exterior
moments through order $n$ in $T_0$ are at
most $exp(-n^(M-1))$, since the scale change
and disk radius cost only $exp(O(n log n))$.
Use pages twelve through fourteen of #pl
as on page fifteen of #ls.

Thus there is a matching of all levels,
including $i$ with $j$. For any partners
$l,p$ we have
$
    L_p=(a_p/a_l)^2 L_l, quad N_p=(a_p/a_l)^2 N_l
$
up to errors below any required fixed
inverse power, and indeed to the exponential
precision needed in #pl by taking $M$ large.
The radical ratios have the prescribed
real signs there.

Write $q=alpha_l$, $v=alpha_p$ and
$N(q)=a_i^2+(a_j^2-a_i^2)q$. As on page
sixteen of #ls, since $L_l=Delta^2 q(q-1)$,
$
            v N(q)=a_i^(2)(1-q), quad N(v) N(q)=a_i^2 a_j^2
$
to the same precision, with only polynomial
losses. In particular
$
                    abs(N_l)=a_i a_j frac(a_l,a_p)
$
up to such errors. All these last moduli
have inverse polynomial lower bounds. We
must show the same matching can be used
in every such chart. Here a large change
of scale has to be taken into account.

#pagebreak()
= A reversal cannot wrap around

The permutation is a reversal in cyclic
order by page thirteen of #pl. This also
follows directly from the fractional linear
map
$
                  q mapsto frac(a_i^2 (1-q),N(q))
$
of negative determinant, which preserves
the required gaps up to polynomial losses.
If the permutation is not the full reversal
$l mapsto m+1-l$ there are two consecutive
levels $l,l+1$ whose partners are the two
endpoints $1,m$ in some order.

Apply the difference formula for the map
at these consecutive labels and the last
comparison on page fifteen. Up to errors
below any required inverse power we get
$
  W_* &=g_l frac(a_i^2 a_j^2,abs(N_l N_(l+1))) \
      &=g_l frac(a_1 a_m,a_l a_(l+1)) \
      &=sqrt(g_1 g_m) sqrt(frac(g_l,g_(l+1)))
                           sqrt(frac(w_1 w_m,w_l w_(l+1))).
$
This is at most $C_6 sqrt(g_1 g_m) m^delta$
by (2), (3), increasing the constant for
the errors. But (2) requires at least
$C^(-1) max(g_1,g_m) (m-1)^(1-epsilon)$.
Thus the matching is the full reversal.

Consequently the groups used on page six
are compatible with every matching required.
Use pages fourteen through twenty-seven
of #pl to obtain (9), just as on page
sixteen of #ls. In particular the fixed
matching scale $theta_*$ of that argument
is at least $sigma^2$, so the individual
additive terms $sigma^3 y_T$ are allowed.
If no failure with $theta_*=1$ occurred
in a chart the same disks still work there.

#pagebreak()
= The twelve circles

Now take
$
                   exp(-n^M)<sigma<n^(-K).                   quad (14)
$
We continue the two functions in (12) along
the line of page fifteen in
$
                              xi=U/S .
$
Here a small error means a bound $n^(-D)$
with any required fixed $D$ by choosing
the subsequent exponents sufficiently large.
We use the original $mu_j$ below.

*Circle lemma.* In addition to a small
circle around zero one may take twelve
disjoint circles, each surrounding the
zeros of $rho_l$ in the $xi$ variable for
a group of one or two exterior labels.
All circles have radii bounded above and
below by positive constants, lie in a
fixed bounded disk, and have fixed positive
clearance from all zeros. The thirteen
closed disks are disjoint with fixed
clearance from one another. Inside each
exterior disk the zeros have fixed positive
distance from its boundary. Exterior label
indices used are within a bounded number
of steps from an active endpoint. They have
$N_l>0$, and each group lies entirely
inside or entirely outside.

Indeed the zeros in question are
$
                     xi_l=-frac(L_l,S N_l)
$
when $N_l!=0$. By (10) their moduli are
at least $c_5 k^(1-epsilon)$, so only a
bounded number can occur in any fixed
region. As on page twelve argue by
subsequences with $n$ tending to infinity
and the tolerance tending to zero. We
may arrange that the availability of any
fixed index distance in each direction is
eventually constant, using a subsequence.
All limits below are of the positions of
available zeros. The estimates will give
uniform choices after reducing $eta$.

#pagebreak()
= Proof of the circle lemma

If $B$ is fixed then $s_i/s_j arrow.r 1$.
At least one outside list has every fixed
distance eventually. By page fourteen
the limits there are
$
                         -k(1+k/B).
$
The other outside list uses the same
limits and the inside gives positive
limits by local convergence to the lattice.
Thus the first twelve negative values are
isolated groups as claimed.

If $B$ tends to infinity, arrange that
$s_i/S,s_j/S$ have limits in $[1,infinity]$
with one equal to one. For each endpoint
$o$ and fixed $k$ the limits from its side
are given by
$
           k lim frac(s_o,S) quad "inside", quad
                   -k lim frac(s_o,S) quad "outside"
$
by page thirteen. In particular a divergent
scale gives no such bounded zeros. The first
twelve positive integers occur on the inside
of the endpoint with limiting ratio one.
Each distinct limit under consideration
has at most one contributing label per
endpoint.

In both cases take small fixed circles
centered at the twelve indicated limits.
There are only finitely many limits nearby
by (10). Thus all the required margins
hold along the subsequence with fixed
positive constants. This proves uniformity.
Indeed in a sequence of failures with
$eta<=1/h$, $n>=h$ one could ask only
for margins $1/h$ and bounds $h$, and
the subsequence just constructed contradicts
failure as $h$ tends to infinity. We can
take the circle at zero arbitrarily small
but fixed. No separation is required
between two zeros within an exterior circle.

#pagebreak()
= The line and its signs

Put $r_l^2=rho_(l)(T_0)$ on the line.
As on pages seventeen through twenty
of #ls start at $xi=ii v_0$ for a sufficiently
small fixed $v_0>0$. The small circle at
zero has this radius. Use loops around
the thirteen circles and back in the upper
half-plane for the approaches, with the
base point on its own circle. For example
use the vertical and horizontal paths of
page nineteen there, with height larger
than every radius. All zeros are real and
we can use bounded chains of disks with
fixed clearance from them on the sixteenfold
enlargements. The loops give independent
changes of sign on the thirteen groups.

On the enlarged disks the exterior terms
satisfy
$
                        abs(rho_l) asymp abs(L_l).
$
Here $asymp$ denotes comparability. For large
$k$ use (10) and bounded $xi$. For bounded
$k$ use clearance from the zeros of
$1+xi S N_l/L_l$ or a small slope in that
expression. The active roots have moduli
$a_i sqrt(S abs(xi))$ and $a_j sqrt(S abs(xi))$.
This gives polynomial bounds in both
directions on all radicals. Take the base
disk within the initial region of (12).
There we have small errors
$
       H^0=2 sum_l A_l/r_l^3, quad
               F^0-2 C_*=2 sum_l D_l/r_l-2 C_*                quad (15)
$
where the sums again include *all* labels.
Indeed the active odd terms cancel and the
active even discrepancy is small by page
ten. By three circles the errors remain
small over all the paths. They also remain
small on the descent at positive imaginary
$xi$ down to modulus $n^(-J_*)$ for any
fixed $J_*$, using multiplication by
$xi^(3/2)$ on the double cover and fixed
disks to zero as on page twenty of #ls.

#pagebreak()
= The transverse derivative

To continue the stationary values, use
$X,Z$ transverse to $T_0$ with
$
                R(u_l)=rho_(l)(T_0)+alpha_l Z .
$
At amplitude zero and $X=Z=0$ the mixed
second derivative of $V$ is
$
       L_*=-3 sum_l A_l alpha_l r_l^(-5).
$
We claim the normalization
$
               L'=-frac(a_j^2 S^(5/2),3) L_*
$
has fixed upper bounds on the enlarged
disks and a fixed positive lower bound in
modulus on the base disk. The term at $i$
vanishes. That at $j$ has modulus
$abs(xi)^(-5/2)$. On the exterior each
contribution has modulus at most
$
     C_7 (frac(S a_l^2,abs(L_l)))^(3/2)
              frac(S abs(C_l),abs(L_l)).
$
This is summable uniformly by (10). Near the
base point the bound on the exterior sum
can be taken independent of the small radius
since all exterior poles are bounded away
from zero. Thus choose $v_0$ sufficiently
small, making the base disk and subsequent
chain radius correspondingly small. This
proves the claim.

These estimates give precisely the comparison
on pages twenty-two and twenty-three of #ls.
In particular, on each disk the supremum of
$abs(L')$ has a fixed lower bound by three
circles in reverse. Discarding
$abs(L')<=exp(-C_8)$ with $C_8$ fixed large,
we have $abs(L_*)>=1/P$. By (15) the residual
of the two stationary equations is small
at zero transverse coordinates and zero
amplitude. Hence the unique small stationary
solution exists on the retained open sets
on an inverse polynomial amplitude disk.

#pagebreak()
= Continuing before division

The stationary value divided by $sigma$
is polynomially bounded on those sets by
oddness at zero amplitude and Cauchy
estimates. The stationary graphs agree
on consecutive overlaps by contraction,
and initially agree with the graph of
page nine since the errors (15) are small,
as on page twenty-three of #ls.

Let $C^*$ be the initial stationary value
divided by $sigma$. Before expanding in
the amplitude use the bound coming from
the assumed failure on page ten. The
derivative of the divided value in $t$
is $frac(cal(R)(t),t^2)$ with $theta_*=1$, so the
difference from $C^*$ is bounded on the
base disk by $P exp(-n^(R_*-1))$. Apply
the subharmonic comparison of page
twenty-two of #ls through the bounded
chains. It requires just the fixed upper
and lower supremum bounds on $L'$ proved
here and the holomorphic graphs on the
retained sets. The logarithmic gain can be
divided by $64$ per disk, irrespective of
the topology of those sets.

Descend to $xi=ii n^(-J_*)$ as on page
twenty-four there. Use a last disk of radius
$n^(-J_*)/100$. On descent $L'$ is dominated
by the active pole, so three circles suffices,
with $O_(J_*)(log n)$ steps and all estimates
of (15) still in force. Thus for $R_*$
sufficiently large after $J_*,M$, on the
last disk the stationary value $V_*$ satisfies
$
                 abs(V_(*)/sigma-C^*)<=exp(-n^(3M))             quad (16)
$
on *all* the sign choices, with a common
constant. This disk has inverse polynomial
size in $T_0$. It is important that no
division by a possibly small residual
was used in the continuation.

#pagebreak()
= The comparisons on the last disk

Every exterior group has two labels,
since the change of sign on a singleton
would contradict (15) for $H^0$. From
(15) the separate contributions of each
pair to $H^0$ and $F^0$ are small. Label
the partners by $s,s'$ and use $s=i,s'=j$
for the active pair. Put
$
   nu_s=(a_(s')/a_s)^2, quad e_s=-epsilon_s epsilon_(s') .
$
The comparisons on page twenty-five of #ls
give, up to small errors,
$
   r_(s')=e_s sqrt(nu_s) r_s, quad
   rho_(s')=nu_s rho_s, quad D_(s')=-e_s sqrt(nu_s) D_s .
$
Indeed the two exterior labels grouped by
a circle have line constants $L_l$ of the
same sign, since the groups on pages
seventeen and eighteen are both inside
or both outside. In those groups $N_l$
is positive by the limits on pages thirteen
and fourteen. Thus near zero the radical
ratio is close to real relative to its
modulus. The cube-root comparison uses
only inverse polynomial margins, and the
line comparison is in coefficients by
the size of the disk.

All thirteen representative affine functions
$rho_s$ have slopes of modulus at least $1/P$.
For exterior representatives use that their
zeros in $xi$ have bounded modulus and
$abs(L_s)>=1/P$. The zeros are separated in
$T_0$ by the same circle clearances and the
scale change. Therefore pages twenty-five
and twenty-six there apply. In particular
$
    m_s=alpha_s-alpha_(s')/nu_s, quad
                   j_s=u_s-u_(s')/nu_s^2
$
have inverse polynomial margins, with at
most one exception for $j_s$. The proof
uses just the line comparisons, level gaps
and positive lower bounds on the levels,
allowing polynomial factors for $nu_s$ and
its reciprocal.

#pagebreak()
= The sign calculation still applies

We check the other margins needed on
pages twenty-seven through thirty-three
of #ls. Use the pointwise scale
$
     theta_0=max(sigma^2,max_"signs" abs(H^0),
                           max_"signs" abs(F^0-C^*)).
$
As on page twenty-seven there the expansion
of $V_(*)/sigma$ uses $X=O(P sigma)$,
$Z=O(P(sigma^2+abs(H^0)))$ and the derivative
$
                  g=-sum_l D_l alpha_l r_l^(-3)
$
with $X/sigma=-g/L_*+O(P(sigma^2+abs(H^0)))$.
It gives small $theta_0$ by (15), (16),
and after division by $theta_0$ the Taylor
error is $O(P theta_0)$. The cost on the
right of (16) is at most $exp(2n^M)$ by
(14). No comparison of the three entries
of the maximum is needed.

Both $L_*$ and $g$ are dominated on the
last disk by the active terms for $J_*$
large. Indeed $abs(D_j)>=1/P$ by page
ten and (4), independent of $J_*$, and the
exterior upper bounds are independent of
$J_*$ too. Use $alpha_i=0$, $alpha_j=1$ and
$abs(r_j) asymp a_j sqrt(S n^(-J_*))$.
Thus in the threshold argument of page
twenty-nine of #ls take the first power
large enough to include the active row
by $abs(D_i)>=1/P$.

With these changes the quartic (11) there
has exactly the hypotheses on pages
twenty-eight through thirty. The fixed row
contains every remaining label. The four-sign
and weak-sign calculations on pages
thirty-one through thirty-three force all
three normalized entries of $theta_0$ small,
contradicting their maximum one. This gives
(9) with $theta_*=1$ in (14).

#pagebreak()
= Order of the exponents

Choose the uniform tolerances, circles and
paths first. Besides (2), only upper bounds
on the adjacent discrepancies in (3) are
used. Compactness on pages twelve through
fourteen and seventeen through eighteen
involves neither the amplitude nor the later
precision parameters. For the comparison
of coefficients this refers to the strict
nearest and tail estimates before bounding
the right sides of (13).

Choose $J_*$ for active dominance using
page twenty-three. Fix the five thresholds
for the sign calculation successively, using
also the geometry of the disk in $T_0$.
The errors in (15) need to be small to
fixed powers depending only on those
choices. This costs only fixed powers in
(12), by the bounded paths and the use
of the double cover on descent. Thus $K$
sufficiently large imposes all these bounds
and those required on (13), assuming $R_*$
sufficiently large at the end. The initial
extensions and (11) cost no powers depending
on the initial test radius $r_*$.

Choose the inverse polynomial cutoffs in
order as on page thirty-five of #ls, first
$F$ large after $K$, then $F_*$ and $F'$.
Take $M$ large for the use of #pl and
finally $R_*$ large for (11), (15), (16).
In particular (16) uses only a polynomial
loss in the exponent on descent. This
gives uniform polynomial bounds in (9),
enlarging the lower-bound exponent if
required by the very small amplitude case.

It remains to check the costs of counting.
No analytic chart, amplitude threshold or
inverse polynomial cutoff needs to depend
on the aperture $r$ or the longest run $b$.

#pagebreak()
= Two costs for counting

Use
$
  S_0=max(1,abs(X),abs(Y),abs(D)), quad
    d=min_T abs(Q(T))/S_0, quad u=abs(X)/S_0 .
$
The position scale $u$ is distinct from
the levels $u_l$. Take
$
 H=J log n, quad tau_c=exp(-F_c H), quad eta_*=exp(-G H)
$
with successive large fixed powers after
$F'$ as on page thirty-five of #ls. We
recall that $1<=J<=1+b<=m$. Use
$
                Y_0=product_(T arrow.r T')
                         abs((1+r_T/r_(T'))/2)
$
on the increasing cycle of the signed nodes.
The small quartet classification, physical
exclusion there, bounds $Y_0<=P max(1,d^(-2))$
and agreement selection in
$u<=2 eta_*$, $d>=tau_c/2$ use just the
level and strength margins with the quartet
hypothesis. They apply as on pages thirty-five
and thirty-six there.

When $J=1+b$ use the multiplier of page
thirty-seven there with the selected levels
of (4), pairing every unselected one to a
nearest selected one in index. The positive
nodes are ordered so at most $2 b$ paths
cross a step. No uniform spacing is needed
in the variation bound. It follows that the
multiplier is at least one physically and
bounded by $exp(O(H))$ on the indicated
regions of use. The additional factor
$d^10$ at contacts without selected levels
gives the lower cutoff at $tau_c$ there.
At all other contacts we have (9) or the
absent collar. Thus the construction of
pages thirty-seven through thirty-nine
there applies.

#pagebreak()
= The aperture cost

Suppose $J=N$ and use only the chosen $i$.
Use the multiplier of pages thirty and
thirty-one of #ar with the two apertures on
pages forty and forty-one there. We specify
the changes. For roots $z$ of $R$ take
$y=1/(z-u_i)$. At physical positions
$abs(y)<=C_9$ with $C_9$ depending only on
$c_0$, by page forty there.

If $W_* C_9<=1/2$ use $Y_*=W_* y$,
$Delta_l=(u_l-u_i)/W_*$ and $r'=r$.
Otherwise use $Y_*=y$, $Delta_l=u_l-u_i$
and $r'=r W_*$. Then $r' asymp r$.
Take the near list $l!=i$, $abs(Delta_l)<=r'$,
of size $M_(i)(r)$ in either case. Use
$
  P_(0)(Y_*)=T_k (A(Y_*))
              product_("near " l) (1-Delta_l^2 Y_*^2)^8 ,
$
with the respective quadratic arguments
$
    1+frac(2(r')^2,1-(r')^2) (1-Y_*^2), quad
      frac(2(Y_*-b_0)^2-M_0^2-l_0^2,M_0^2-l_0^2).
$
Here $M_0=frac(3,r')$ and $b_0,l_0$ are the
center and half length of $[-1/u_i,1]$.
Use a sufficiently small $r_0$ in terms of
$c_0$ throughout.

Multiply the moduli of $P_0$ for the two
roots and divide by $n^(J_0)$ with $J_0$
fixed large. As on page forty-one there,
the physical product of the two Chebyshev
moduli is at least $exp(c_6 k r)/2$, and the
near factors together cost $O(M_(i)(r) r^2)$
in the logarithm. Take
$
                   k=ceil(C_10 (frac(log n,r)+M_(i)(r) r))
$
with $C_10$ large after $J_0$. Thus the
multiplier is at least one physically.

#pagebreak()
= Gluing the weight

The total degree is $O(N)$ and $N<=m$ in
this case. At a contact missing $i$, the
reference values of $Y_*$ are $1/Delta_l$
for its two active levels, with actual
errors $P d$. This uses their gaps from
$u_i$ and the inverse polynomial lower
bound on the width. At far labels both
quadratic arguments in their respective
cases are in $[-1,1]$ at the reference
values, and the near factors there are
at most one in modulus. The estimates
on page thirty-one of #ar apply with
$k=O(n)$ and $1/r<=n$. Thus the multiplier
is $O(n^(-J_0))$ on the far collar. The
cut power $F$ can be fixed before $J_0$
and $C_10$, using $k<=n^2$ for large $n$.

At near contacts missing $i$ we have a
factor $d^8$ in addition to the general upper
bound $exp(O(H))$, since the reciprocal
roots have polynomial bounds wherever
used, as on page thirty-two there. The
only pole is at $R(u_i)=0$, where we have
the polynomial cutoffs and either (9) or
the absent collar. These give exactly the
inner test there with the chosen cost.

For either multiplier use the outer test
and gluing of page thirty-three there.
Thus the resulting continuous weight is
at least $1/4$ on physical lifts and has
the input independent majorant
$
     C_11 H bold(1)_(d>=exp(-C_11 H), Y_0>=exp(-C_11 H)).
$
The only possible loss of subharmonicity is
on stationary graphs in $r_*<=abs(t)<=2r_*$
from the scalar cutoff. The same curve
argument as on page thirty-four there,
using (9), proves isolation of positive
lifts at the original input.

#pagebreak()
= The number of charts

For (5) the count of charts and final
average are exactly on pages thirty-nine
and forty of #ls with $H=J log n$. In
particular on the scalar cutoff bands
$d>=1/P$ and one only counts charts where
$Y_0>=exp(-C_11 H)$ somewhere on the
input disks. Delete the edges incident
to the active quartet and those with
factor below $1/n$. There are $O(J)$
deletions by polynomial variation on all
partial products. Move the other factors to
the quartet center as there. The relative
changes are at most $n^(-2)$, and the retained
product is at least $exp(-O(H))$. The mean
square estimate on the paths gives a total
of at most $exp(O(H))$ contributing charts.

For the stronger conclusion when $J=o(n)$
record the deleted locations as a subset,
at cost $exp(o(n))$, and the free initial
signs on the paths also at this cost.
At the quartet center use the estimate
on page twelve of #pr. Apart from
$O(sqrt(n) log n)$ edges there is a choice
of relative sign giving factor $O(1/sqrt(n))$.
Indeed the quartic is fixed at this center,
all retained node evaluations have polynomial
bounds in both directions, and one may
discard the edges nearest its roots for
the variation argument there.

Only $O(J)$ small choices can occur among
these edges by the retained product and
the polynomial upper bound on any partial
product. Record this subset and all the
exceptional signs. There are $exp(o(n))$
choices by
$
              sum_(0<=k<=h) binom(n,k)=exp(o(n))
                                        quad (h=o(n)).
$
The quartet choices and remaining chart
data cost at most a polynomial. Thus there
are $exp(o(n))$ contributing charts.

#pagebreak()
= The mean

Use nearby good centers preserving the lower
bounds in (9) up to a factor two. The trace
submean correction is polynomial per chart
by Jensen in the input line and integration
in $t$, as on pages thirty-four through
thirty-six of #ar. Here the common upper
and central lower bounds in (9) are for the
*same* normalization throughout each chart.

Use (2) of #pr for the average on independent
disks of radius $exp(-n^2)/4$ with precision
$2n^2$, exactly as on page forty of #ls.
The rank and support conditions hold by
the individual additive parameters and
the groups of at most four sites. Both
logarithmic thresholds of page ten of #pr
are $O(H)$ for the majorant on page
twenty-seven here. Page eleven there gives
the sign cost $exp(O(H))$, and page twelve
there gives $exp(o(n))$ when $J=o(n)$,
by the same binomial bound used on page
twenty-eight here. All other factors are
polynomial. Conservation of number, with
the two heights and the site plane treated
as before, proves both bounds.

The hypotheses of this theorem concern
both the distribution of the levels and
the magnitudes of the odd parts. In (2)
the exponent threshold is what makes the
exterior sum on page nine uniformly
summable on the scale of the first
neighbors. A bound on the overall dynamic
range alone would not give the local limits
used on pages thirteen and fourteen.
Furthermore if $J$ is comparable to $n$,
the cost of the global test here need not
give a subexponential bound.

#pagebreak()
= Local conditions at possible resonances

We give a variant which can also improve
the polynomial conclusion. Use the data on
page two through (2), and replace (3) by
the following conditions. Assume
$
         g_l/g_(l+1)<=n quad (l<m).
$
Use $sigma>0$ and the quantities on page
three. Fix $A_0>=1$ and
$
                    0<=p<frac(7,2)(1-theta)-1 .
$
Mark any nonempty set of labels $i$ with
$abs(mu_i)>=n^(-A_0)$. For each marked $i$
require the tests below only for partners
$j!=i$ satisfying
$
               abs(mu_j-mu_i)<=n^(-A_0-2) .                  quad (17)
$
Take $k=min(abs(l-i),abs(l-j))$ for a label
$l$. For sufficiently large fixed $K_0$
and sufficiently small fixed $eta>0$
require the following at every tested pair.

+ Condition (3) holds for every step with
  some endpoint having $k<=K_0$.
+ For all exterior $l$,
  $
    abs(mu_l/mu_i)<=cases(
           1.002 quad & k<=K_0,
           C k^p quad & k>K_0).
  $

*Variant.* Use the marked labels in place
of selected levels everywhere on pages
three and four. The same conclusions hold.
The constants, including the choices of
$K_0,eta$, can now depend also on $A_0,p$.
In particular if all labels can be marked,
the count is polynomial without any further
density condition.

#pagebreak()
= Proof of the variant

At each marked $i$ the lower bound for
$abs(D_i)$ is still inverse polynomial. For
a partner failing (17), (9) follows just
from the pole as on page seven. Indeed
for real $w$ the modulus of $D_i+D_j/w$
is $a_i abs(mu_i-mu_j)$. The value at zero
of $cal(R)$ with $theta_*=1$ is
$-2(D_i+D_j/w)+O(P sigma)$ by the same
stationary differentiation as in (11).
Take $K$ sufficiently large. This argument
uses only the small initial graph and the
size margins. Nonreal $w$ and the absent
collar are unchanged.

For a tested pair (10) has not changed.
The dominations for the sums (13), on the
outside and in combined units on the inside,
now have exponent
$
                      -frac(7,2)(1-theta)+p < -1 .
$
We can thus take the same subsequences
on pages twelve through fourteen with
$K_0$ tending to infinity and $eta$ tending
to zero. At every fixed index distance the
same first and tail term limits or bounds
apply, including $abs(mu_l/mu_i)<=1.002$.
This gives the same strict inequalities
for suitable fixed choices. Precisely, if
no uniform choices work, take failures with
$K_0=h$, $eta=1/h$, $n>=h$ and let $h$
tend to infinity. We may take $C>=1.002$
in the tail bound by increasing it first,
so that increasing $K_0$ strengthens the
test. The circle proof uses the same
subsequences since it too needs (3) only
at each fixed index distance in the limit.

#pagebreak()
= Matching and an example

For the reversal calculation on page
sixteen the new jump assumption gives
$
                    W_*<=C_12 sqrt(g_1 g_m) m^(delta+1/2)
$
if a reversal wraps around. This is still
impossible by $1-epsilon>delta+1/2$. All
remaining estimates used polynomial size
bounds, the local circle geometry and
the active lower bound, so they give the
assertions as before.

For example use the data on page five. Put
$k_0=floor(m^nu)$ for fixed $0<nu<lambda$
and let $p>0$ be as on page thirty. Choose
$
       P_l=(h+k_0 floor(l/k_0))^p, quad
       D_l=frac(e_l a_l P_l,max_j a_j P_j)
$
for arbitrary signs $e_l$. Take any
$sigma>0$ consistent with the strength
margins. Then $abs(mu_l)$ is proportional
to $P_l$, so all labels have inverse
polynomial margins. Neighboring ratios
of these magnitudes tend uniformly to one,
since $k_0/h$ tends to zero. Also
$
   P_l/P_i <= (1+frac(abs(l-i)+k_0,h))^p
                                  <= C_13 (1+abs(l-i))^p .
$
At (17) the ratio of the two active
magnitudes is within $n^(-2)$ of one.
Thus the profile bounds at either end
hold, enlarging $C$ if needed. Take $A_0$
large, fix the required tolerances and then
take $n$ large. Every label can be marked.

This gives a polynomial count even with a
ratio of extreme $abs(mu_l)$ comparable
to $m^((1-lambda)p)$ and many growing
blocks with exactly equal signed $mu_l$
when $e_l=epsilon_l$. The result allows
all amplitudes with the stated margins.
It leaves open arbitrary unrelated odd
magnitudes and spacings with a large set
of resonant contacts.
