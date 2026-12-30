#set document(title: "One protected pair on a parabolic array")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.73in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let strip = link("maxwell-parabolic-strip.typ")[two-contact estimate]
#let opp = link("maxwell-reflected-strip.typ")[opposite-pair estimate]
#let re = math.op("Re")
#let ii = math.upright("i")

= One protected pair on a parabola

For $n$ sites $(t_j,t_j^2,0)$ with nonzero real strengths
$q_j$ consider all off-plane physical roots. In real
coordinates $x=(X,Y,Z)$ these require $Z!=0$ and
$
       sum_j q_j frac(x-(t_j,t_j^2,0),
                      norm(x-(t_j,t_j^2,0))^3)=0 .
$

Suppose one site parameter is almost the negative of
another and the two charges have sum bounded away from
zero. We give a count in terms of the number of sites
near this pair and the distribution of the quartets
whose parameter sums are very small. Every other pair
may have arbitrarily small or zero charge sum.

For instance, on a reflected array with only the
reflected quartets of small sum, the count will be
$
                    exp(O(sqrt(n) (log n)^(3/2)))
$
under the margins on page two and a local density
bound about one protected pair. The bound includes the
entire strip about $X=0$, as well as $X=0$ itself.
There is no upper bound on the position coordinates.

The #strip asks for a protected pair on each reflection
quartet. The #opp uses exact opposition at every pair.
Here just one pair will supply a denominator on a part
of the complex graph. We use both a Chebyshev polynomial
and explicit factors for the nearby sites. All arguments
are on paper.

#pagebreak()
= Parameters for the count

Fix $A,B>=1$ and $0<c<=1$. Assume $n$ sufficiently
large, $t_j in [-1,1]$, and
$
    abs(t_i-t_j)>=n^(-A) quad (i!=j), quad
                 n^(-A)<=abs(q_j)<=1 .                       quad (1)
$
Select two distinct labels $a,b$ with
$
             s=t_a^2>=c, quad abs(q_a+q_b)>=n^(-A) .
$
For $0<r<=r_0 (c)$, with $r_0$ sufficiently small,
put
$
   E &= {j in.not {a,b}: abs(t_j^2-s)<=r}, quad m=abs(E), \
   N &=m+ceil(frac(log n,r)).
$
Use $N<=n$ below, since the estimate for larger $N$
is of less interest. Choose $0<delta<=1$ as on page
three and require
$
          abs(t_a+t_b)<=epsilon, quad
                    epsilon=n^(-D_0 N/delta)                  quad (2)
$
for a sufficiently large fixed $D_0$ depending only
on $A,B,c$. We call $a,b$ the protected pair.

Test all quartets $I$ with $abs(sum_(i in I)t_i)<=n^(-B)$.
Say $I$ has reflection if it can be partitioned into
two pairs with $abs(t_i+t_j)<=epsilon$ in each.
These partners are unique where they exist. In particular
a reflection quartet meeting the protected pair includes
both its labels. There is no requirement that every
site have a partner.

The cost parameter $N$ allows a dense neighborhood
around the protected pair. For instance if $m<=C_1 n r$
at $r=sqrt((log n)/n)$, then $N=O_(C_1)(sqrt(n log n))$.

#pagebreak()
= The count

*Theorem.* Under the assumptions on page two use
either of the following alternatives.

+ Every tested quartet has reflection. Take $delta=1$.
+ Write $h$ for the largest gap in the ordered list of
  $arccos t_i$, including the endpoints $0,pi$.
  For a sufficiently large $C$ depending on $A,B,c$
  require
  $
                C N h log n <=delta<=1 .
  $
  For each tested quartet without reflection require
  $
              min_(sigma in {plus.minus 1}^I)
              abs(sum_(i in I) sigma_i sqrt(1-t_i^2))>=delta .
  $

Then every off-plane physical root is isolated on its
positive complex lift, and the count with complex local
multiplicities is at most
$
                           n^(O_(A,B,c)(N/delta)).             quad (3)
$
In particular for $delta=1$ the local density example
on page two gives the bound of page one. In general
(3) is subexponential when $N log n=o(n delta)$.

The proof first separates physical roots from reflected
contacts using the quadratic in $T^2$ obtained by dropping
the linear term of the distance quartic. This will be
done in a narrow region where the two signs of the
protected pair agree. One cutoff there will depend on
whether a nearby contact meets the labels in $E$.

The second alternative adds an angular test, with
a degree adapted to $N$. Finally we average all
strength signs except that the two strengths in the
protected pair must vary together. This costs just
one independent sign.

#pagebreak()
= The complex equations

Use $X,Y,D$ as independent complex variables, with
$D=X^2+Y^2+Z^2$ on the original positions. As on
page four of the #opp set
$
 R(T)&=T^2+(1-2Y)T+D, \
 Q(T)&=R(T^2)-2X T, quad Q_j=Q(t_j), \
 S&=max(1,abs(X),abs(Y),abs(D)), quad
 d=min_j abs(Q_j)/S, quad u=abs(X)/S.
$
For complex strengths $b_j$ require
$
    r_j^2=Q_j!=0, quad
      sum_j frac(b_j (1,t_j,t_j^2),r_j^3)=0 .                 quad (4)
$
The symbols $r_j$ always denote radicals, as distinct
from the fixed number $r$ on page two.
Use the parameter range
$
     1/(4n)<=abs(b_j/q_j)<=4n,
                  quad b_a/q_a=b_b/q_b .                    quad (5)
$
Above $Z!=0$ and the original input $b_j=q_j$ these
are precisely the complexified field equations after
a locally invertible change, with at most two positions
per monic solution.

Write $P$ for bounds $n^(O_(A,B,c)(1))$, with constants
that may change from line to line. We choose fixed
exponents successively as needed. In particular no
power implicit in $P$ will depend on $N,delta$ or on
the actual reflection errors. We always have
$delta>=1/n$ since $h>=pi/(n+1)$.

As in the #strip one can take a fixed inverse
polynomial $tau=n^(-F)$ such that whenever $d<=2tau$
there is a unique quartet $I$ with
$
          S<=P, quad abs(Q_i)<=P d quad(i in I),
          quad abs(Q_j)>=1/P quad (j in.not I).              quad (6)
$

#pagebreak()
= Geometry at small distances

Indeed the three columns in (4) on any three labels
have an inverse of polynomial norm. By applying
this to the three smallest distance moduli we get
a fourth within a polynomial factor of the smallest.
Interpolate the cubic difference
$
           Q-Q_I, quad Q_I=product_(i in I)(T-t_i),
$
at its four nodes. Its coefficients are $O(P d S)$.
Since $Q/S$ has a coefficient bounded away from
zero, $S=O(1)$ follows by absorption. Now (1) gives
the exterior bound. All powers in this proof can
be fixed independently of $F$. For large enough $F$
the quartet is tested by the cubic coefficient and
is locally constant on lifts with $d<=2 tau$. Also
all physical lifts have $d>2tau$, since the four
distances cannot all be small at a real position.

In a reflection quartet let $i,j$ be one label from
each pair and put $v_l=t_l^2$. Then
$
 R(T)=(T-v_i)(T-v_j)+O(P(d+epsilon)), quad
                     u<=P(d+epsilon) .                      quad (7)
$
This follows by comparing coefficients to $Q_I$.
One can use either label of each pair. The two
roots of $R$ thus match $v_i,v_j$ within
$P sqrt(d+epsilon)$.

For the second alternative of the theorem, take a
sufficiently large $L$ and then $F$ sufficiently
large compared with $L$. As on page five of the
#strip, if $u<=2n^(-L)$ and $d<=2tau$ then $I$ has
reflection. Indeed $Q_I$ differs from its even part
by $O(n^(-L)+P tau)$, so one angular sum in the
test is $O((n^(-L)+P tau)^(1/8))<delta$. Conversely
(7) gives $u<n^(-L)/2$ at any such small distances
with reflection. This last bound holds in either
alternative.

#pagebreak()
= A real gap in a reciprocal coordinate

For a root $z$ of $R$ use
$
                    y=1/(z-s), quad I_s=[-1/s,1].
$
Every $v in [0,1]$ distinct from $s$ gives $1/(v-s)$
outside the interior of $I_s$. We claim for physical
positions that both roots give $re y in I_s$, with at
least one real part separated from the endpoints by
a fixed positive constant depending only on $c$.
Also $abs(y)<=P_1 (c)$ for a fixed constant.

Indeed at a physical position
$
                    R(T)=(T-Y)^2+T+X^2+Z^2 .
$
Real roots are nonpositive and hence give
$y in [-1/s,0]$. When both are real the discriminant
requires $Y<=1/4$. Their average is $Y-1/2<=-1/4$,
so at least one gives the required strict margin.

For a nonreal root $z=l+ii v$ one has
$
           l=Y-1/2, quad v^2=l+1/4+X^2+Z^2 .
$
Writing $D_s=(l-s)^2+v^2$, we have
$
   s D_s (re y+1/s) &=l(l-s)+v^2 \
       &>= l^2+(1-s)l+1/4>=s(2-s)/4 .
$
Also $re y<=1/2$. This is immediate if $l<=s$, and
otherwise follows by setting $t=l-s>0$ and using
$t/(t^2+t+1/4)<=1/2$. If $abs(z)$ tends to infinity
then $y$ tends uniformly to zero. On bounded sets
the displayed estimates and the formula for $v^2$
give uniform margins and keep $z$ away from $s$,
as claimed.

#pagebreak()
= Separating far levels

Write $b_0$ for the center of $I_s$ and $l_0$ for its
half length. These are bounded in terms of $c$ and
$l_0>=1$. Put $M=3/r$, and take $r_0$ small enough
that all the following estimates hold. Let
$
 A(y)=frac(2(y-b_0)^2-M^2-l_0^2,M^2-l_0^2),
             quad P_k (y)=T_k (A(y))
$
with $T_k$ the Chebyshev polynomial of the first kind.

For $v in [0,1]$ with $abs(v-s)>=r$ one has
$
                l_0<=abs(1/(v-s)-b_0)<=M .
$
Thus $abs(P_k (1/(v-s)))<=1$. Conversely
$re y in I_s$ implies $re A(y)<=-1$, giving
$abs(P_k (y))>=1$. Indeed all zeros of $T_k$ lie
in $(-1,1)$ and taking the real part can only
decrease the product of the distances to them.
For the strict interior margin on page six this
argument gives
$
                 abs(P_k (y))>= e^(c_1 k r)/2
$
for a constant $c_1>0$ depending only on $c$.
In fact $re A(y)<=-1-c_2 r^2$ for a fixed $c_2>0$,
and we use $T_k (cosh t)=cosh(k t)$ and parity.

To deal with the nearer levels put
$
      P_*(y)=P_k (y) product_(j in E)
                              (1-(v_j-s)^2 y^2)^8 .           quad (8)
$
The added factors have modulus at most one at all the
far levels above and vanish at the designated near
levels. No $v_j$ in this product equals $s$ by (1),(2).

#pagebreak()
= Size at physical points

Use the multiplier
$
                 B_*=abs(P_* (y_1) P_* (y_2))
$
where $y_1,y_2$ come from the two roots, including
multiplicity. The product inside is a rational function
with no poles where $R(s)!=0$. Indeed it is symmetric,
and the sum and product of the two reciprocal
coordinates have denominator $R(s)$.

Take $r_0$ small enough for $r_0 P_1 (c)<=1/2$ in
page six. At physical positions each added factor
before the eighth power has modulus at least
$1-r^2 P_1 (c)^2$. Thus
$
                 B_* >= e^(c_1 k r-C_8 m r^2)/2 .
$
For any fixed large exponent $J$ to be specified,
choose
$
                  k=ceil(C_9 (frac(log n,r)+m r))
$
with $C_9$ sufficiently large depending on $J,c$.
Then $B_*>=n^(J+1)$ at every physical position
for large $n$. The polynomial $P_*$ has degree $O(N)$.

At any complex position where $abs(R(s))/S>=1/P$,
the reciprocal roots are bounded by $P$ by the
symmetric formulas. The recurrence for $T_k$ now
gives
$
                           B_*<=n^(C_10 N) ,                  quad (9)
$
with $C_10$ depending on the assumed power in that
lower bound and the fixed constants of the multiplier.
This estimate will be needed on a region with
agreement of just *one* radical pair. We next verify
that the denominator really is safe there, also as
the strengths vary on the annuli.

#pagebreak()
= The protected denominator

Take
$
       tau_*=n^(-F_* N), quad eta=n^(-L_* N)
$
where $F_*$ is sufficiently large and $L_*>2F_*$.
The constants will be fixed in this order, with
$D_0$ in (2) larger still. Work on
$
                  u<=2eta, quad d>=tau_* /2 .
$
Here $abs(Q_a-Q_b)<=O((u+epsilon) S)$ and
$abs(Q_a-R(s))<=2u S$. Hence $r_a/r_b$ is very close
to one of the two signs. Require
$
                       abs(r_a/r_b-1)<1/2 .                   quad (10)
$
This selection has no boundary within the indicated
region. It holds on the positive real lifts there.

Under (10), (5) gives $abs(R(s))/S>=1/P$, with
powers independent of $F_*,L_*$ for large choices.
Indeed at $d>=tau$ this follows directly. Otherwise
use (6). If $a$ is exterior the same argument applies.
If $a$ is incident the quartet has reflection by page
five and contains $b$ as well. Divide (4) by
$b_a/r_a^3$ and use the Vandermonde inverse on the
other three columns. As on page eleven of the #strip
this gives
$
    frac(b_b,b_a) (r_a/r_b)^3
       = frac((Q_I)'(t_a),(Q_I)'(t_b)) + O(P d^(3/2))
       =-1+O(P(epsilon+d^(3/2))) .
$
But $abs(1+b_b/b_a)>=n^(-A)$ by the common scale
and $abs(q_a)<=1$. Also $abs(r_a/r_b-1)$ is at most
$O((eta+epsilon)/tau_*)$ by (10). This contradicts
the formula above for large fixed $F,F_*,L_*,D_0$,
with the inverse and contact bounds independent of
these choices.

#pagebreak()
= Two estimates on contact bands

Still work under (10) with $u<=2eta$ and $d>=tau_* /2$.
Call a reflection quartet near if it meets $E$, and
far otherwise. At $d<=2tau$ the quartet is reflected
and misses $a,b$, so for all its labels
$
            abs(v_j-s)>=1/P
$
by both parameter gaps to the protected pair and
(2). For the two labels of a reflected pair the
squared parameters differ by
$O(epsilon)$. By (7) each corresponding reciprocal
root is within $P sqrt(d+epsilon)$ of $1/(v_j-s)$.
These powers are fixed before the degree in (8).

On a far quartet at $tau/2<=d<=2tau$ we have
$
                            B_*<=O(1).
$
Indeed at the reference levels all added factors
in (8) have modulus at most one. Moving to the
reciprocal roots changes them by at most
$P sqrt(tau)$, since $epsilon<=tau$. There are at
most $n$ of them. Also $A(y)$ is now within
$P sqrt(tau)$ of $[-1,1]$. Its two inverse Joukowski
coordinates have moduli at most $1+P tau^(1/4)$,
by the quadratic formula. Thus $T_k$ stays bounded
by the formula on page eight of the #strip. Here
$k<=O(n)$ and we take $F$ sufficiently large before
the fixed constants in this degree.

On a near quartet with $tau_* /2<=d<=2tau_*$ we get
$
                    B_*<=n^(C_11 N) d^4 .                    quad (11)
$
One factor before powering is at most $P sqrt(d)$
by its zero at the reference value and $epsilon<=d$.
Take its eighth power and bound the other factors
as in (9). In particular the exponent $C_11$ is
independent of $F_*,L_*$.

#pagebreak()
= A test on the narrow strip

Take the cycle in increasing parameter order with
$
                   Y_0=product_(j arrow.r l)
                             abs((1+r_j/r_l)/2).
$
It is at least one at physical lifts with positive
radicals. By page twelve of the #strip,
$
                       Y_0<=P max(1,d^(-2)).                  quad (12)
$
Indeed the logarithmic moduli on the exterior labels
have variation $O(log n)$ by the quartic degree and
the inverse polynomial bounds on the normalized
moduli. At most four edges entering the small labels
cost up to $P d^(-1/2)$ each.

For $u<=2eta$ use
$
                   V=((n^(-J) B_* Y_0)^2-1)_+               quad (13)
$
in the following region, setting it to zero elsewhere.
Require $d>=tau_*$ and (10). For $d<tau$ require also
that the quartet be near. Here $t_+=max(t,0)$.

At a far quartet the expression is zero throughout
$tau/2<=d<=2tau$ by page ten and (12), taking $J$
sufficiently large after $F$. At a near quartet it
is zero throughout $tau_* /2<=d<=2tau_*$ by (11)
and (12), taking $F_*$ large after $C_11$.
The quartet cannot change in $d<=2 tau$ locally
on the lifts. This proves gluing across both cutoffs.

Thus $V$ is continuous and subharmonic on holomorphic
disks in this region, since (13) uses a holomorphic
modulus where applied. It is at least two at physical
lifts in the region. Also
$
              V<=(n^(C_10 N) Y_0)^2
$
wherever the formula is used. We next give an outer
test with a corresponding lower bound on the interface.

#pagebreak()
= The outer scale and angular factor

In the angular alternative of page three use the
quantities $R,J$ of (8) and (9) of the #strip, renaming
them $R_0,J_0$ here. Thus $R_0$ is the geometric mean
of $abs(Q_j)$ with angular cell weights. The multiplier
$J_0$ uses the four choices of inverse coordinates,
one per root, and a Chebyshev polynomial of degree
$
                  k_0=ceil(frac(K N log n,delta)).
$
The constant $K$ is sufficiently large, and $C$ on
page three is taken sufficiently large after $K$.
Thus $k_0<=n$ and $k_0 h$ is as small as needed.

Here are the bounds from pages six to nine of the
#strip with this degree.
$
 J_0 &>=e^(k_0 delta/8) quad
      "at physical lifts and on" u<=2eta, d>=tau_*, \
 J_0 &<=e^(-k_0 delta/16) quad
      "for angular separation on" tau/2<=d<=2tau .             quad (14)
$
Indeed in the first region the logarithmic loss from
sampling is at most
$
      O(k_0 h (log n+F_* N log n))<=k_0 delta/100
$
by the hypothesis on $h$. The comparison with an even
quartic when $u<=2eta$ is valid since the degree is at
most $n$ and $eta$ is sufficiently small. The same
degree bound suffices for the angularly separated
collar. There $R_0/S$ is bounded below by a constant
by (8) there for $C$ sufficiently large.

In the first alternative on page three take $J_0=1$,
$R_0=(product_j abs(Q_j))^(1/n)$. We will not need (14)
in that case.

#pagebreak()
= The outer test and the innermost cutoff

Take $M_0$ sufficiently large compared with $L_*,C_10$.
With $W=abs(X)/R_0$ use
$
                U_1=((n^(M_0 N) W^4 J_0 Y_0)^2-1)_+.         quad (15)
$
For $u>=n^(-L)$ set this to zero below $d=tau$.
Here on $tau/2<=d<=2tau$ the quartet must have angular
separation, by page five. Thus (14) and (12) give
zero on this collar, taking $K$ large after $M_0$.
In the first alternative this collar has no such lifts.

For $u<=n^(-L)$ set (15) to zero below
$
                      tau'=n^(-F' N/delta)
$
with $F'$ sufficiently large and $tau'<tau_* /4$.
There is no ambiguity near $u=n^(-L)$ since there
$d>2tau$. For $tau'/2<=d<=2tau$ in this inner region
the quartet has reflection and $u<=P d$, by (7) and
the choice of $D_0$ large compared with $F'$.

In the angular case (19) of the #strip gives
$
                   W^4 J_0<=P exp(O(k_0)) u^4 d^(-1/2)
$
here, since $k_0 h$ is as small as needed. In the first
alternative $R_0/S>=d^(4/n)/P$ by (6), giving the same
bound even without the exponential. Thus (12) makes
(15) zero for $tau'/2<=d<=2tau'$ with $F'$ sufficiently
large. This proves gluing. The function is continuous
and subharmonic along holomorphic disks by page seven
of the #strip. It satisfies
$
             U_1<= n^(O_(A,B,c)(N/delta)) Y_0^2
$
by the same estimates and, on $d>=tau$, the global
bound (10) there with the angular sampling estimate.

#pagebreak()
= The common interface

We have $R_0<=O(S)$, so at $u>=eta/2$,
$
                   n^(M_0 N) W^4 >= 4 n^(C_10 N)
$
for sufficiently large $M_0$. At physical lifts with
$u>=eta$ we have $Y_0>=1$ and $J_0>=1$ and thus
$U_1>=2$.

Consider $eta/2<=u<=2 eta$. If $V>0$, then $d>=tau_*$
and $J_0>=1$ by page twelve in both alternatives.
Formula (15) applies, since $tau'<tau_*$, and we get
$U_1>=V$ from (9) and (13). Hence we may take
$
             U=cases(
                max(U_1,V) & "if" u<=eta,
                U_1 & "if" u>=eta .
              )
$
The prescriptions agree on the transition. In particular
no boundary term comes from the nonholomorphic scale $S$.
We have a bounded continuous test on the lifts in (5),
subharmonic on holomorphic disks there, vanishing
throughout $d<tau'$ and at least two on all physical
roots at the prescribed input. Moreover
$
               U<=n^(O_(A,B,c)(N/delta)) Y_0^2 .              quad (16)
$

The order of choices is as follows. Take $L$ and then
$F$ as on page five, also allowing for the polynomial
errors on pages nine and ten. Then take $J$ for the far
cutoff and $C_9$ for the physical estimate. This fixes
$C_10,C_11$. Take $F_*$ and then $L_*$ for the near
cutoff and agreement. Now take $M_0,K,C$ for the outer
test, then $F'$ and finally $D_0$. The only restrictions
on $n$ are lower bounds in terms of these fixed choices.

#pagebreak()
= Removing the signs

By the compact normalization argument on page sixteen
of the #opp every lift with $U>0$ is complex isolated.
Indeed $U$ would be bounded and subharmonic on any
curve through it, and constant by removability and
compactness. Some ratio of the $Q_j$ must vary since
they recover the monic quartic by interpolation.
A zero or pole of that ratio forces $d$ to tend to
zero and gives a contradiction.

Sum $U$ over isolated lifts with multiplicities, for
generic strengths in (5) with just one common scale
for labels $a,b$. This gives a nonnegative separately
subharmonic function off a proper algebraic subset
by the quasi-finite locus argument on page seventeen
of the #opp. Intersect the good open set over the
allowed sign changes. The number of isolated lifts
with multiplicities is at most
$
                         27 binom(n,3) 2^(n-3)
$
by page fifteen there, independently of restrictions
on the strengths.

Apply sign changes simultaneously to the radicals
and strengths. The mean of $Y_0^2$ at $d>=tau'$ is
at most
$
                  2^(2-n) n^(O_(A,B,c)(N/delta)).
$
Indeed independent radical signs give the factor
$2^(1-n)$ times a cost from the variation of
$log abs(Q_j)$, which is $O(log(1/tau')+1)$ by
the quartic degree. Requiring the same sign change
on $a,b$ costs at most a further factor two.
Using (16) and the cutoff, we obtain the bound (3)
on the sum in sign average over the strength annuli.
Remove these averages by the #ann with radius $n$,
at cost at most $e^4$ for good inputs arbitrarily
near $q$. These annuli stay in (5).

Finally use conservation of number and continuity
at any finite set of physical lifts, allowing the
two signs of $Z$ as on page four. This proves (3).


#pagebreak()
= A family with exact cancellation and a root

Take $n=2p$ with $p>=5$ odd. Use nodes $plus.minus a_i$
for $1<=i<=p$ with $a_i$ in $[1/2,3/4]$ and consecutive
gaps comparable to $1/n$. Arrange that the only
zero sums of four distinct nodes are reflected and
that all other sums have modulus at least $n^(-10)$.
Indeed choose the $a_i$ independently on the
$n^(-10)$ grid in $p$ equally spaced disjoint slots
of length $1/(10p)$. Any unwanted sum has a nonzero
coefficient on some independent variable. Conditional
on the others, the probability of zero is $O(n^(-9))$,
so the union bound suffices.

Put $v_i=a_i^2$ for these pairs. At $(X,Y,Z)=(0,0,1)$
the common squared distances are $L_i=1+v_i+v_i^2$.
Specify the two strengths divided by $L_i^(3/2)$.

+ On pairs one to three take both entries equal to
  $v_(i+1)-v_(i+2)$, using cyclic indices on the three.
+ On the remaining pairs use
  $(sigma_i/a_i,-sigma_i/a_i)$ with equally many
  $sigma_i=1$ and $sigma_i=-1$.

Rescale all strengths to maximum modulus one. In (4)
the first three pairs give zero by the two cyclic
sums with weights one and $v_i$. The others cancel in
the odd row by the signs and in the even rows within
each pair. Thus this is a physical root. The theorem
applies with $A=B=12$, $c=1/4$, first pair protected,
$r=sqrt((log n)/n)$ and $m=O(n r)$, giving the bound
on page one.

There are $binom(p-3,2)$ reflection quartets with
both pair sums zero. The protected-pair hypothesis
of the #strip and the all-opposite hypothesis of
the #opp both fail.

#pagebreak()
= Exact resonance at every pair

The example also fails the test (5) on page two
of #link("maxwell-quartic-crossings.typ")[quartic crossings].
Indeed *every* reflection quartet is resonant there
with $A_*=0$. To see this use the notation of (3)
there. The polynomial $Q_I$ is even with distinct
roots, so the two entries $xi$ in each pair are
opposite. The strengths have equal moduli within
each pair. Hence taking all the real cube roots
makes the $w_i^2$ equal within each pair. This gives
both $H_I=0$ and $Delta_I=0$.

Consequently that test requires a total-zero vector
whose sums on every two pairs are nonnegative.
Summing over all choices gives zero since each label
appears $p-1$ times, so every such sum is zero.
Each individual pair then has sum zero, using at
least three pairs. The test therefore requires an
integer row for each quartet, also vanishing in sum
on each pair and zero on the quartet. But $Q_I$ is
even and nonzero at all exterior labels, so its
exterior product to those powers is one, and the
required negative sign is impossible.

The upper bound on page one persists under small independent
perturbations of the parameters of the example,
even when the roots themselves change. For instance
take perturbations of size at most
$
                          n^(-2 D_0 n)
$
at fixed strengths. The gaps, margins on nonzero sums
and lower bound on $s$ persist if the slots are set
strictly inside $[1/2,3/4]$ by a fixed margin.
The new $m$ remains $O(n r)$, so $N<=n$ for large $n$
and (2) holds, also for all the other reflected pairs.
No lower bound on the new errors is required.
