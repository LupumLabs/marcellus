#set document(title: "Differential tests across two moving poles on a Coulomb cone")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let ah = link("maxwell-active-height.typ")[cone estimate]
#let pa = link("maxwell-polar-area.typ")[polar area proof]
#let dp = link("maxwell-distance-priority.typ")[distance priority argument]
#let ii = math.upright("i")
#let card = math.op("card")
#let wedge = $∧$
#let ord = math.op("ord")

= Two moving poles

On a cone where one squared distance
vanishes, the other charges give a
field in two complex coordinates. The
#ah gives a lower bound on this field
modulo the contact column. It requires
clearance from the remaining poles.

We give a family of differential tests
that can be used as the other distances
become small. At most two further poles
need to be removed at once. Near one of
them all the competitive tests omit the
corresponding term. A smaller prescribed
list of tests then recovers the maximum
to logarithmic accuracy. In particular
one can make local charts without
recording the signs at the small poles.

The comparison uses the same scale for
the test and its competitor. This matters
for the logarithmic budget in the #dp.
We also show that a very close pole has
small strength relative to the height
being tested. For this we invert one
operator through its singular point.

This is a paper proof on the exact cone.
It does not control the cost of entering
or leaving a neighborhood of that cone.

#pagebreak()
= Coordinates

Use $n>=4$ distinct real sites $p_l$ in
the unit ball of dimension three. Take
a fixed $A>=1$ and require least singular
value at least $(n+2)^(-A)$ for every four
distinct columns among
$
             (1,p_l,norm(p_l)^2), quad (0,0,1),
$
the last with zero middle block. Use nonzero
complex strengths $abs(q_l)<=abs(q_1)=1$.
Fix $j!=1$ and any list $I$ containing
$1$ and omitting $j$. Put
$
 ell=log(n+2), quad D_l=-log abs(q_l), \
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad
                  y_l=b_l/k_l quad(l!=1).
$
Use bilinear dot and cross products and
Hermitian norms, allowing also maximum
norm throughout on the test vectors.
For $z in CC^3$ put
$
 u=z dot z, quad G_l=1-2 b_l dot z+k_l u, \
          C_l=(z-u b_l,z times b_l), quad
          s_l=-log abs(G_l).
$
Use $s_l=+infinity$ at zero. Work on
$G_j=k_j (z-y_j) dot (z-y_j)=0$. For a
list $J subset.eq I$ write
$
             F_J=sum_(l in J) frac(q_l C_l wedge C_j,v_l^3),
                         quad F=F_I ,                        quad (1)
$
with $v_l^2=G_l!=0$ on $J$, $v_1=1$.
Continue these choices locally. Deleted
terms need no choices, even at zeros of
their squares.

#pagebreak()
= One family of lines in the chart

Use a real orthonormal frame. Fix $B>=1$
and write
$
 nu(w)=(1-w^2,ii(1+w^2),2w), \
           z=y_j+y nu(t+epsilon y), quad
            abs(y),abs(t)<=n^B .                             quad (2)
$
Here $epsilon$ is constant with
$abs(epsilon)<=n^(-B')$ for $B'$ sufficiently
large in terms of $A,B$. Bounds below are
for large $n$. The letters $C,c$ may change
and depend on the fixed parameters.
The neighborhood enlarged by one in each
variable still has polynomial bounds for
the coordinates. On the cone $u$ is affine
in $z$, so each $G_l,C_l$ is polynomial of
degree at most three in $y$ at fixed $t$.

By finite contacts in the #pa, among
$I$ at most two squares have $s_l>C ell$.
If one or two do, the corresponding
columns together with $C_j$ have least
singular value at least $n^(-C)$. We also
have
$
       s_l>C ell quad ==> quad
                abs(partial_y G_l)>=n^(-C) .                  quad (3)
$
Indeed for $l!=1,j$ write
$
              G_l=k_l norm(y_j-y_l)^2+y alpha_l (t+epsilon y)
$
with $alpha_l$ a quadratic of polynomially
bounded coefficients. The constant term
is at least $n^(-C)$ by the column margin
and inversion. Thus the value of $alpha_l$
is large enough at a small square, and the
term from its derivative is negligible by
the choice of $B'$.

#pagebreak()
= The operators

For $i in I without {1}$, positive integer
$r$ and positive half integer $d$ use
$
             L_i (r,d) f=G_i^(r-d) partial_y^r (G_i^d f).
                                                               quad (4)
$
Use the same branch in both powers.
This is an operator with polynomial
coefficients, by the product rule.
Indeed it is the composition, in order
$l=0,...,r-1$, of
$
                 G_i partial_y+(d-l) (partial_y G_i) ,
$
where the last term is multiplication
by $(d-l)$ times the derivative of $G_i$.
It kills $G_i^(-d)$ times a polynomial
of degree below $r$ in $y$. On
$G_k^(-d) P$ with $k!=i$, it gives
$
                      G_k^(-d-r) tilde(P)
$
with degree of $tilde(P)$ at most
$deg P+5r$. Each step adds at most five
after bringing the derivative and the
multiplication to a common denominator.

Set $a=3/2$. Use the following tests $U$
with their indicated deletion sets $S$.
Include both orders for every distinct
pair, with $i,k$ in $I without {1}$.
$
   & emptyset  && quad F, \
   & {i} && quad L_i (20,a) F, quad F wedge C_i , \
   & {i,k} && quad L_k (120,a+20) L_i (20,a) F, \
   & && quad L_i (24,a) (F wedge C_k) .
                                                              quad (5)
$
The order $r_U$ is the sum of the displayed
differentiation orders, zero if none.

#pagebreak()
= Holomorphic tests

In each line of (5) we may replace $F$
by $F_(I without S)$. For the two successive
operators the remaining numerator at $k$
after the first operator has degree at
most $6+100<120$. In the last line the
wedge removes $k$ and gives degree at
most nine at $i$. Thus each test depends
only on the roots outside $S$. Its terms
are bounded degree polynomials of polynomial
size in the chart coordinates and the
inverse roots outside $S$.

Put
$
 K=n^(0.002), quad T=n^(1.01), quad
                 Lambda=frac(T,100 ell), \
 gamma=10^(-10), quad sigma=10^(-4), quad eta=10^(-5).
$
Call a test legal at a center if
$
                 s_l<K quad (l in I without S).              quad (6)
$
There is no lower threshold on the
deleted depths. At every center some test
is legal. In comparing tests the choices
on shared undeleted terms must agree.

For a legal test, continuing in $y$ at fixed
$t$, put
$
          M_U (f)=sup_(abs(w)<=e^(-f)) norm(U(y+w,t)).
$
Take $n^(0.006)/2<=f<=2 n^(0.97)$.
Each such test is holomorphic and bounded
by $exp(C K)$ even on a polydisk about the
center of radius $e^(-2 K)$. This follows
by continuation of every indicated root,
since the squares have polynomial bounds
on their derivatives.

#pagebreak()
= Comparison at one scale

Take a constant $C_0$ large enough that
$log abs(G_l)<=C_0 ell$ in the entire
enlarged chart. For a legal test put
$
  W_S=2000 sum_(l in I without S)(log abs(G_l)-C_0 ell)
                              -500 K card S, \
  P_U (f)=log M_U (f)-r_U f+W_S, \
  Q(f)=H+psi+max_U P_U (f) .                                 quad (7)
$
The maximum uses all legal tests.
Here $H$ is real with $abs(H)<=C T$,
and $psi$ is a common real shift with
$abs(psi)<=10^(-6) Lambda$. Keep both
fixed in the scale comparison. We allow
logarithms of zero with value $-infinity$.
Observe
$
           0>=W_S>=-C n K, quad
                     r_U f-W_S=o(gamma Lambda).
$
The weights are pluriharmonic where
used, with derivatives bounded by
$exp(C K)$. The individual $P_U$ are
plurisubharmonic there at each fixed $f$.
Use the submean inequality with one
maximizing evaluation, and continuity
of the supremum before taking logs.

Suppose for some $n^(0.006)<=b<=n^(0.97)$
we have
$
 Q(b)>=-40 gamma Lambda , \
 Q(f)<=2 gamma Lambda-Lambda log(f/b)
              quad (f=b,0.99 b,1.01 b).                    quad (8)
$
These hypotheses refer to one center and
one choice of roots. Later we also explain
how to change tests near the upper end
of the range.

#pagebreak()
= The conclusions

*Theorem.* Under (8), any test within
one of the maximum in (7) at $b$ satisfies
$
        s_l<K/2 quad(l in I without S), \
                       s_l>K/5 quad(l in S).                 quad (9)
$
Here and below the distance to the
maximum is measured in log units.

For *any* set $J$ with
$
    {l in I:s_l>=K-ell} subset.eq J
                         subset.eq {l in I:s_l>=K/2},
$
the vector of tests deleting exactly $J$
satisfies
$
    max_(U:S=J) log M_U (b)
                   >= -H-psi-100 gamma Lambda .              quad (10)
$
Thus on a chart recording all signs
outside $J$, (10) gives a lower bound
for the same list of holomorphic tests,
however the other signs were chosen.

Suppose also that all squares on $I$ are
nonzero and at the center
$
                          norm(F)<=e^(-n^(1.015)).
$
For every $i in I$ we have
$
        s_i>=(1-eta)b quad ==> quad
                        D_i>=H-sigma Lambda .                quad (11)
$
There is no a priori upper bound on $s_i$
in this implication. One application
discards such weak charges before
recording the signs of the others on a
model curve. The factor $v_i^(-3)$ can
still amplify the term in the field.

#pagebreak()
= Dropping one deletion

First consider legal tests deleting $S$,
and a legal smaller set $J$ obtained by
dropping one deletion. Write
$
 E_U (b)=exp(-r_U b) M_U (b), quad
             E_J (b)=max_(U:S=J) E_U (b).
$
The subscripts distinguish a test from
a set. With $Delta=n^(-5)$ we claim
$
              E_U (b)<=n^C E_J (b-Delta) .                  quad (12)
$
Constants can use the fixed orders. One
must take care if the pole left in $J$
is much closer than $e^(-b)$ or lies
at the very center.

Use $r=e^(-b)$ and write the varying
coordinate as $y+r w$. For a label $i$
put
$
                G_i (y+r w,t)=u_i g_i (w),
$
where $u_i$ is the maximum coefficient
modulus and $g_i$ has maximum coefficient
modulus one. We have $0<u_i<=n^C$ by
the constant term in the formula on
page three and the chart bounds.
In fact $u_i>=r n^(-C)$ by (3) or the
value at the center. The rescaled operator
$r^m L_i (m,d)$ becomes
$
         u_i^m g_i^(m-d) partial_w^m (g_i^d dot).
$
Here the dot indicates the argument.
The normalized operator after removing
$u_i^m$ has bounded polynomial coefficients
on $abs(w)<=2$. No root choice is involved.

#pagebreak()
= An operator quotient

For each of the at most two polynomials
in $S$ we can avoid its zeros on one
circle
$
               1+Delta/4<abs(w)<1+Delta/2 .
$
Choose the radius at distance $c Delta$
from every root modulus for both. On
this circle each $abs(g_i)>=n^(-C)$.
Indeed factor the polynomial, bounding
the coefficient norm above by the leading
modulus times the product of $1+abs(zeta)$
over its roots $zeta$. For roots beyond
four, $abs(w-zeta)/(1+abs(zeta))$ is
bounded below by an absolute constant.
For the others use the avoided radii.

Write $B_i (m,d)$ for the normalized
operator on page eight, with leading
coefficient $g_i^m$. Suppose $S={i,k}$
and the test uses
$
                    B_k (120,a+20) B_i (20,a) .
$
If $J={i}$ the right factor is already
available. If $J={k}$, the composition
is also a left multiple of $B_k (20,a)$
over the rational functions. To see this,
on an ordinary disk it annihilates
$g_k^(-a) P$ for all $deg P<20$, since
$19+5 dot 20=119$. Divide on the right
by the stated operator by canceling
leading terms. The remainder has order
below twenty and kills these same
functions. Their jets through order
nineteen span at every ordinary point
by multiplication by a nonzero analytic
factor, so the remainder vanishes.

#pagebreak()
= All comparisons from above

The quotient has polynomial bounds
on the chosen circle. Only a fixed
number of arithmetic operations and
derivatives of bounded polynomials and
inverse powers of $g_k$ occur. Restoring
the factors $u_i,u_k$ costs at most
$n^C$, since the powers left are
nonnegative whichever pole we keep.

For the other double test use
$B_i (24,a)$ after wedging with $C_k$.
When keeping $k$ we have that wedge
already. When keeping $i$ divide on the
right by $B_i (20,a)$. Indeed the operator
including the wedge kills the kernel on
each coordinate since $19+3<24$. The
same division works entry by entry and
leaves the factor $u_i^4$. For dropping
a single deletion simply use the test
on $F$ directly.

These identities apply first on ordinary
disks and then throughout the chosen
circle. We may use $F_(I without J)$ for
the input to both sides, since the
additional deleted term is annihilated.
The undeleted terms there are regular
throughout $abs(w)<=e^Delta$ by legality
of $J$. In particular the tests for $J$
themselves are regular even at zeros of
a remaining deleted square. The comparison
on the circle now follows by Cauchy on
disks of radius $Delta/4$ there for the
needed derivatives of the tests for $J$.
Use the maximum principle for the test
for $S$ inside the circle. Replacing powers
of $r$ for the tests for $J$ by the larger
ones at $b-Delta$ proves (12).

#pagebreak()
= Returning to the same radius

Let $U$ be within one log unit as in (9).
We have
$
                     log E_U (b)>=-C T                      quad (13)
$
by (7) and (8). For each legal $J$
obtained by dropping one deletion,
(12) gives $log E_J (b-Delta)>=-C' T$.
This log is convex as a function of
the depth by the three circles theorem
and the finite maximum. It is bounded
above by $C K$ at $b-1$ by page five.
Consequently
$
 log E_J (b) >=log E_J (b-Delta)-O(T Delta)
                        >=log E_U (b)-C ell .                quad (14)
$
For the first inequality use $b-Delta$
as a convex combination of $b-1$ and
$b$. The term realizing the lower bound
has nonzero supremum at every radius.

Suppose $l in S$ has $s_l<=K/5$.
Take $J=S without {l}$, which is legal.
We have
$
   W_J-W_S=500 K-2000(s_l+C_0 ell)>=90 K .
$
Combining with (14) contradicts the
choice of $U$, proving the second part
of (9). In particular there is room
to insert a further deletion whenever
$s_i>=K/2$ for an undeleted label $i$.
Indeed there are at most two labels
of depth at least $K/5$.

#pagebreak()
= Adding one deletion

Still take $U$ within one unit at $b$.
From (8) applied also at $1.01 b$,
$
 log M_U (1.01 b)-log M_U (b)
 <=(42 gamma-log 1.01)Lambda+1+0.01 r_U b
 <=-0.009 Lambda .
$
By convexity, for $r=e^(-b)$ we have
$
        sup_(abs(w)<=1/2) norm(U(y+r w,t))
                       <=e^(-c Lambda/b) M_U (b).            quad (15)
$
In particular $Lambda/b$ tends to infinity
uniformly in this range.

If $i$ is undeleted with $K/2<=s_i<K$,
append an operator $L_i (m,d)$.
For $F$ use $(20,a)$, for $F wedge C_k$
use $(24,a)$, and for $L_k (20,a) F$
use $(120,a+20)$. In every case the result
$V$ is a test in (5). Write
$
                    g(w)=frac(G_i (y+r w,t),G_i (y,t)).
$
It differs from one by $o(1)$ on
$abs(w)<=1$ since $b>=n^(0.006)$.
Apply Taylor's formula to
$g(w)^d U(y+r w,t)$ at zero through
order $m-1$. By (15) and Cauchy the
polynomial is $o(M_U (b))$ on the unit
disk. Evaluating the remainder along a
radius to a maximum point, the supremum
of the $m$th derivative is at least
$c M_U (b)$.

#pagebreak()
= The guard and the prescribed list

Thus
$
 E_V (b)>=c abs(G_i)^m E_U (b), \
 W_(S union {i})-W_S=2000(s_i+C_0 ell)-500 K .
$
Since $m<=120$, the new score exceeds
the old by more than one. This proves
the first part of (9). The use of the
sum over *undeleted* squares allows the
weights in (7) to stay pluriharmonic
through every zero of a deleted square.

For (10) take a maximizing test $U$.
Its deletion set $S$ contains $J$ by (9).
If needed, drop one or two deletions.
All intermediate sets are legal by the
definition of $J$. Apply (14) each time.
In the second application the input
need no longer be within one unit, but
the proof of (14) only used (13), which
continues to hold by the first application.
We obtain
$
             log E_J (b)>=-H-psi-40 gamma Lambda-C ell
$
by (7), (8) and $W_S<=0$. This implies
(10).

The guard also excludes loss of a
maximizer at a legality boundary. In
applying the argument at such a boundary
one may admit all boundary competitors
using $s_i<=K$ on the exceptional labels.
The proof works without change for the
entire closed convention. Below we give
a precise local version using joint
maximization over the radius.

#pagebreak()
= An upper bound a little farther out

To prove (11), fix such an $i$. Put
$
                f=(1-2 eta)b, quad R=e^(-f).
$
For every legal test, convexity and the
upper bounds of (8) at $0.99 b,b$ give
$
 log M_U (f)
  <= -H-psi+(2 gamma-200 eta log 0.99)Lambda
           +r_U f-W_S
  <= -H+0.3 sigma Lambda .                                  quad (16)
$
Here $200 eta$ is the weight of $0.99 b$.
We used the smallness of the shift and
$r_U f-W_S=o(gamma Lambda)$. In this
calculation a fixed multiple of $b$ is
negligible, whereas the change in the
logarithmic priority costs a fixed
fraction of $sigma Lambda$.

If every other label in $I$ has depth
below $K$, take $U=L_i (20,a) F$ and
write
$
                  V=F_(I without {i}).
$
Otherwise there is just one more label
$k$ at depth at least $K$. In this case
use $U=L_i (24,a) (F wedge C_k)$ and
$
                  V=F_(I without {i,k}) wedge C_k .
$
In either case $U=L_i (m,a) V$ with
$m=20$ or $24$, and $V$ is holomorphic
on the whole disk of radius $R$. We
show that its central value is controlled
by (16), with no cost for the inverse
of $G_i$ at the center.

#pagebreak()
= Inverting at a simple zero

In this paragraph write the varying
coordinate as $y+w$. On $abs(w)<=R$ we
have
$
        G_i (y+w,t)=(w-w_0) h(w), quad
        abs(w_0)<=R/10, quad n^(-C)<=abs(h)<=n^C.
$
Indeed $abs(G_i (y,t))<=R e^(-eta b)$,
the first derivative has the lower bound
(3), and the higher coefficients are
polynomially bounded. Compare the linear
term on the circle of radius $R/10$.
The divided difference from $w_0$ then
gives the claimed bounds.

With $x=w-w_0$ and $D=x partial_x$,
the identity (4) gives
$
      h^(a-m) U=product_(l=0)^(m-1)(D+a-l) (h^a V).           quad (17)
$
Take a holomorphic branch of the powers
of $h$ on this disk. First compute the
formula off the zero by differentiating
$x^a h^a V$ and then use continuation.
On each power $x^p$ the multiplier has
absolute value at least $2^(-m)$ since
$a=3/2$. Thus Cauchy on $abs(x)=R/2$
and summation at $x=-w_0$ show
$
                        norm(V(y,t))<=n^C M_U (f).           quad (18)
$
Only holomorphic terms are being
recovered. A singular summand at $i$
could belong to the kernel, and was
removed before using (17).

#pagebreak()
= The strength of a very close pole

For a single deletion, at the original
center subtract $V$ from $F$. In the
case of two deletions subtract $V$ from
$F wedge C_k$. This cancels the term
at $k$ with no assumption on its size.
In the two cases the remainder is,
respectively,
$
     frac(q_i,v_i^3) C_i wedge C_j , quad
       frac(q_i,v_i^3) C_i wedge C_j wedge C_k .
$
The appropriate wedge has norm at least
$n^(-C)$ by the column bound on page
three, since every column used is at
a small square. As $abs(G_i)<=1$, (16)
and (18) now give
$
   abs(q_i)<=n^C (exp(-H+0.3 sigma Lambda)
                             +exp(-n^(1.015)))
             <= exp(-H+sigma Lambda) .
$
This proves (11).

The last line of (5) avoids a possible
failure of inversion with two successive
operators. The second deleted pole need
not be in the disk at all. Its operator
could have a nontrivial analytic kernel
on this disk. The wedge discards the
whole corresponding column before (17).
In the estimates from above it was
important to take order at least
$20+deg C_k$ after this wedge.

We next give two facts about using these
tests over a range of scales. The first
allows a change to the original field when
the radius is much smaller than all pole
distances. The second supplies a large
initial value at a point of clearance.

#pagebreak()
= Joint maximization

Suppose throughout an open set of the
chart with exterior roots that
$
                s_i<=n^(0.95) quad (i in I), quad
                          norm(F)<=e^(-n^(1.015)).           quad (19)
$
One may work instead on any subset
satisfying (19), with conclusions about
subharmonicity on holomorphic test disks
in that subset. Temporarily include
equality in (6). Write
$
 b_0=n^(0.006), quad b_1=n^(1.02), \
 P(f)=max_U P_U (f), quad
       P^0 (f)=log sup_(abs(w)<=e^(-f)) norm(F(y+w,t)).
$
Use $P$ for $b_0<=f<=n^(0.97)$ and $P^0$
for $n^(0.96)<=f<=b_1$, taking *both*
in the overlap. The latter test uses
the original $F$ with no weights or
derivatives. The field is holomorphic
on these disks by (19). Define
$
  V=max_(f," test") ("score"(f)+Lambda log(f/b_0)),         quad (20)
$
where the score is $P(f)$ or $P^0 (f)$
on its range. At each center the maximum
is attained by compactness.

*Joint estimate.* The function
$max(Lambda/3,V)$ is finite, continuous
and plurisubharmonic in the sense just
described. The same values result with
strict legality. Every maximizing test
for $V>=Lambda/3$ is interior to the
full scale range by a factor $1.01$ on
either side. The following comparisons
hold even at the ends of the overlap.

#pagebreak()
= The overlap comparison

Let $b$ maximize with $V>=Lambda/3$ and
denote the winning score as a function
of depth by $P^*$, so $P^*=P$ or $P^0$.
At $f=b,0.99 b,1.01 b$,
$
     P^* (f)<=V-Lambda log(f/b_0)+o(gamma Lambda) .           quad (21)
$
Evaluate the *same* test family even if
$f$ is just outside its range in (20).
In particular (8) holds in the first
case with $H=-P(b)$ and $psi=0$.

To check the endpoint statements, near
the bottom $P<=C K$ by page five, so
the first $1.02 b_0$ cannot give this
value. At $f>=b_1/2$ the value of $P^0$
is at most $-n^(1.015)/2$, by (19) and
the derivative bound $exp(C n^(0.95))$
on the disk of radius $exp(-2 n^(0.95))$.
The full scale bonus is $O(T)$. Throughout
the range of $P^0$ its upper bound is
$C n^(0.95)$ by the same estimate on the
field. These upper bounds and the formula
for a winning score give $abs(P^* (b))<=C T$.

If $P^*=P$ and $f>n^(0.97)$, Cauchy
applied to the full $F$ on the disk of
depth $f-1$ gives
$
                    P(f)<=P^0 (f-1)+C ell .
$
Indeed the coefficients of the operators
are bounded by $n^C$ and the factors
$e^(-r_U f)$ pay for all derivatives.
Use $Lambda/f=o(gamma Lambda)$ to get (21).

#pagebreak()
= From a smaller disk back to the field

It remains to consider $P^*=P^0$ and
$f=0.99 b<n^(0.96)$. Take for $S$ all
labels in $I$ with $s_i>=K$. Use the
corresponding test $U$ in (5) with only
differentiations, including the empty
one. We claim
$
   P^0 (f)<=max(P(f),P^0 (b))+o(gamma Lambda).               quad (22)
$
Throughout the disk of depth $f$ all
squares on $I$ and their inverses have
modulus at most $exp(C n^(0.95))$ by (19).
For one operation $W=L_i (m,d) V'$,
recover $V'$ from
$
           partial_y^m (G_i^d V')=G_i^(d-m) W .
$
Use the Taylor polynomial of $G_i^d V'$
at the center to order $m-1$ and integrate
the remainder to every point of the disk.
The cost for $W$ in supremum norm is at
most $exp(C n^(0.95))$, including the
division at the end. The central derivatives
of $G_i^d V'$ cost at most
$
                    exp(P^0 (b)+C b+C n^(0.95))
$
by Cauchy on the disk of depth $b$, since
$V'$ is the field or one fixed operator
on it. Do this in reverse order through
the at most two operations. By (7) we
get (22), as $b+n^(0.95)+n K=o(gamma Lambda)$.
Applying (20) to both entries on the
right proves (21).

#pagebreak()
= The local maximum

For a maximizing differential test in
(20) above the cutoff, (9) now gives
$s_i<K/2$ for all undeleted labels, also
with closed legality. Only this first
part of (9) is needed here. In particular
the competitor giving the maximum is
strictly legal and persists locally.
For the original field the same
persistence holds by (19).

For clarity, every fixed test and scale
in a neighborhood where it is legal
gives a continuous score before the log
of the supremum, with continuous additive
weights. The disks used there stay within
a common neighborhood of holomorphy by
pages five and seventeen. With closed
legality, limits of legal choices along
convergent subsequences of centers remain
legal, after fixing the discrete choices
and passing to a convergent subsequence
of scales. Thus the truncated maximum is
upper semicontinuous. It is lower
semicontinuous by persistence or by the
constant cutoff. This also proves equality
of the open and closed versions after
truncation.

At any center strictly above the cutoff,
take a persistent winner. Keeping both
the scale and the maximizing increment
fixed gives the submean inequality on
every sufficiently small circle of any
test disk there, using the holomorphic
test vector and pluriharmonic weights.
At the cutoff use the constant. This
proves the joint estimate.

One may add a common continuous
plurisubharmonic term after truncation.
In particular this causes no difficulty
with a further maximum over a finite
number of choices of the frame or tilt.

#pagebreak()
= A launch with clearance

Take a point of the cone with
$
 n^(-B/4)<=norm(z-y_j)<=n^(B/4), quad
                  s_i<=K/2 quad (i in I).                   quad (23)
$
Use arbitrary exterior signs. There is
a frame among a fixed finite list and
a tilt among $O(n)$ choices in
$[0,n^(-B')]$ such that the test $F$
with no deletion in (20), at $f=2b_0$,
gives
$
             V >=(log 2-o(1)) Lambda .                      quad (24)
$
Use (20) for this lower bound even
without the smallness of $F$ in (19).

To see this, set $R=z-y_j$. In a frame
with $abs(R_1-ii R_2)>=c norm(R)$ use
$
     y=frac(R_1-ii R_2,2), quad
     xi=frac(R_3,2y), quad R=y nu(xi).
$
The last identity follows by nullity.
Signed permutations suffice for the
frames. These two coordinates and the
inverse map have polynomial derivative
bounds near the point, with
$abs(xi)<=C$. They give (2) by taking
$t=xi-epsilon y$ for each tilt.

In coordinates $(y,xi)$ take the polydisk
of radius $e^(-3 b_0)$ about the point.
By (2) of the #ah with $h=K$, $t$ there
equal to $4b_0$, we have
$
                       sup norm(F)>=e^(-C n b_0)
$
on that polydisk. Indeed it contains
the whole indicated cone piece in these
coordinates. The separation hypotheses
follow from page three.

#pagebreak()
= Choosing a tilt

At (23) the function $F$ of $(y,xi)$ has
bound $exp(C K)$ on the polydisk of radius
$e^(-2K)$, using the same root choices.
By Cauchy the terms above total order
$N=ceil(C_1 n)$ in its Taylor series on
the disk of page twenty-one contribute
less than half the lower bound there for
a sufficiently large constant $C_1$.
Thus some coefficient $c_(p,q)$ in one
entry, with $p+q=m<=N$, satisfies
$
             abs(c_(p,q)) e^(-3 b_0 m)>=e^(-C n b_0).
$
On the line with increments $(w,epsilon w)$
the coefficient of order $m$ in this entry
is the polynomial
$
                L(epsilon)=sum_(a+b=m)c_(a,b) epsilon^b .
$
Choose $epsilon$ among $N+1$ equally
spaced points in $[0,n^(-B')]$. Lagrange
interpolation at these nodes bounds each
coefficient by $exp(C n ell)$ times the
maximum there. Indeed each node gap is
at least $n^(-C)$ and the numerator of
every basis polynomial has coefficient
sum in modulus at most $2^N$.

Taking a maximizing tilt and applying
Cauchy on $abs(w)<=e^(-2b_0)$ gives
$
                log M_F (2 b_0)>=-C n b_0 .
$
Here $t$ in (2) is fixed along the line.
The weight loss is $O(n K)$ and
$n b_0=o(Lambda)$. Adding the scale bonus
now proves (24).

#pagebreak()
= Projecting a thin point

We finish by specifying one application
of the precision in (19). This also
explains why (11) is useful even when the
model is built on a different collection
of labels. Suppose a point $z'$ in the
ambient space lies within $exp(-n^(1.019))$
of a center $z$ in (2). At $z'$ take
all the nonzero roots, $v_1=1$, and
assume
$
 norm(sum_l frac(q_l C_l,v_l^3))<=exp(-n^(1.019)), \
  s_l<=n^(0.95)-1 quad (l!=j, D_l<=n^(1.02)), \
         3s_l/2<=D_l/2 quad (l!=j,D_l>n^(1.02)).
$
Here all quantities in the hypotheses
use $z'$. Set
$
                  I={l!=j:D_l<=n^(1.02)} .
$
Then (19) holds after continuing these
roots to $z$. Indeed wedging the full
sum with $C_j$ at $z'$ removes its term
exactly. The omitted terms in that wedge
cost at most $n^C exp(-n^(1.02)/2)$ in
sum. On the segment to $z$ every square
for $I$ changes by at most
$n^C exp(-n^(1.019))$. Hence the roots
continue with $s_l<=n^(0.95)$ and the
derivatives of the sum (1) for $I$ are
bounded by $exp(C n^(0.95))$. This proves
the two bounds.

Neither these conditions nor (23) are
asserted on a general polar curve.
In particular the boundary of a test
involving $G_j$ itself can disappear in
projection to the exact cone.
