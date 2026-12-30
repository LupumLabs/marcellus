#set document(title: "A single protected site in planar Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let gp = link("maxwell-green-poles.typ")[Green estimate]
#let ic = link("maxwell-infinity-chart.typ")[inverse-distance chart]
#let pc = link("maxwell-plane-chart.typ")[in-plane estimate]
#let dh = link("maxwell-distance-hull.typ")[distance hull argument]
#let av = math.op("Avg")

= One protected site

Take $n>=5$ planar sites $(p_i,0)$, $p_i in RR^2$, and
real charges $q_i$ of either sign. We count off-site zeros
of the field
$
             sum_i frac(q_i (x-p_i,Z),r_i^3),
               quad r_i=sqrt(norm(x-p_i)^2+Z^2) .
$
We give two bounds valid at *every* choice of strengths
in the stated range. These include off-plane roots of
arbitrarily small or zero potential.

+ On inverting around one protected site the sum of
  the other source coefficients is fixed and nonzero.
  This bounds all the inverted coordinates in the complex
  problem. When the relevant inverted circumradii are
  comparable we get a quasipolynomial count on boundedly
  many rational carriers with inverse polynomial margins.
+ On the parabola we use a different test. For ordered
  parameters of absolute value at most one we require
  protection at the two endpoints, and some spread
  near each of them. For example, with gaps comparable
  to $1/n$ and inverse polynomial protection, the
  bound for all equilibria is
  $
                   exp(O(sqrt(n) (log n)^(3/2))) .          quad (1)
  $
  It allows a cubic number of exact four-site circles
  and places no lower bound on a nonzero displacement
  from the symmetry plane.

The proofs are on paper. In both results we count
off-plane roots with local complex multiplicities.
The #pc suffices for roots in the plane. The examples
on pages eight and thirteen describe the margins.

#pagebreak()
= The hypotheses

Assume $H>=log(n+2)$,
$
 norm(p_i)<=2, quad e^(-H)<=abs(q_i)<=1,
$
and double triangle areas at least $e^(-H)$.
Fix a label $j$ and translate it to the origin, writing
$e_i=p_i-p_j$, $d_i=norm(e_i)^2$ for $i!=j$.
Call $j$ protected if
$
   abs(det((e_i,d_i)_(i in I))) >= e^(-H)                    quad (2)
$
for every triple $I$ avoiding $j$, with one row per label.
These are the four-site determinants involving $j$,
up to sign. For all other labels put
$
                      h_i=e_i / d_i .
$
Use an ordering of these labels in which every threshold
of $abs(a norm(p_i)^2-2p_i dot y+b)$ has at most
$kappa$ crossings, for all complex $a,y,b$. An edge
between consecutive labels crosses when exactly one
modulus is at or below the threshold. We can take
$kappa=O(sqrt(n))$, or bounded on a bounded number
of rational curves of bounded degree, by the #pc.

Take $e^(-H)<=m<=M<=e^H$. For a triangle on the
$h_i$ with circumcenter $c$ and radius $R$, require
$m<=R<=M$ if some fourth $h_l$ satisfies
$
                 abs(norm(h_l-c)^2-R^2)<=e^(-C_0 H)
$
with a sufficiently large absolute $C_0$.

*Theorem 1.* Put $d=ceil(2 M/m)$. All physical
off-plane roots are isolated on the complex lifts,
and their number is at most
$
                    exp(C kappa d H^2).                      quad (3)
$
Here and in the proof $C$ denotes an absolute constant
that can increase. No precision hypothesis is made on
other four-site determinants.

#pagebreak()
= Keeping one strength fixed

Let $P$ denote a bound $exp(C H)$, with the absolute
constant allowed to increase. We have
$1/P<=d_i<=P$ by the triangle areas and the diameter.
The $h_i$ have norms at most $P$, and all double
triangle areas on them are at least $1/P$ by dividing
the rows in (2) by $d_i$.

Complexify with the bilinear dot product. Put
$Q_i=(x-p_i) dot (x-p_i)+Z^2=r_i^2!=0$, allowing all
signs of radicals. Keep $q_j$ fixed and let the other
strengths $b_i$ be complex with
$
                   1/(2n)<=abs(b_i/q_i)<=2n.
$
Off the plane the vertical row gives $sum b_i/r_i^3=0$
with $b_j=q_j$. Subtracting a multiple of this row
from each horizontal row gives $sum b_i e_i/r_i^3=0$,
with $e_j=0$. Thus use the coordinates of the #ic
$
    lambda=1/Q_j, quad y=(x-p_j)/Q_j, quad sigma_i=r_i/r_j
$
and sum just over $i!=j$ in
$
    g_i=1-2 e_i dot y + d_i lambda=sigma_i^2!=0, \
              sum frac(b_i,sigma_i^3)(1,e_i)=(-q_j,0).       quad (4)
$
Use (4) also at $lambda=0$. At physical roots we have
$
  lambda>0, quad sigma_i>0, quad
                 lambda-y dot y=lambda^2 Z^2 .
$
For $Z!=0$ the change is locally invertible and
preserves multiplicity. Indeed $x=p_j+y/lambda$ and
$Z^2=(lambda-y dot y)/lambda^2$, and the rows were
changed by invertible operations. At most two physical
points give the same tuple in (4).

#pagebreak()
= Boundedness and four small labels

Write $S=norm((1,y,lambda))$. We claim
$
                     S<=P .                                quad (5)
$
For $S$ larger than a sufficiently large $P$, every
triple of the $g_i$ has a member of modulus at least
$S/P'$ for another fixed $P'$. Indeed solve the three
linear equations for $(y,lambda)$ by (2), obtaining
$S<=P''(1+max_I abs(g_i))$ on each triple.
Except at the two smallest labels the coefficients
$b_i/sigma_i^3$ are therefore at most $P S^(-3/2)$
in modulus. The two vector rows of (4) give the same
estimate for the remaining two coefficients, since
their $e_i$ form an invertible matrix with inverse
norm bounded by $P$. Now the scalar row contradicts
$abs(q_j)>=1/P$ for $S$ sufficiently large.

This bound uses protection at $j$. In the original
coordinates of the #gp the affine positions can go to
infinity. Here the inverse coordinate $lambda$ can
go to zero. The possible large inverse coordinates
would instead require small $Q_j$ compared with other
distances. It is that escape which (5) prevents.

Put $u=min abs(g_i)$. If $u$ is sufficiently small
then at least four labels have $abs(g_i)<=P u$.
In fact any three columns $(1,e_i)$ have inverse
bound $P$. Solve for the coefficients
at the three smallest moduli in (4). Thus for
the fourth smallest modulus $v$ one has
$
           P^(-1) u^(-3/2)<=P (1+v^(-3/2))
$
by (4), which gives the assertion. The constants in
(5) and in this assertion are independent of the
small thresholds taken below.

#pagebreak()
= The test and the sign cost

Choose $tau=e^(-C_1 H)$ with $C_1$ sufficiently large
compared to the preceding constants and $C_0$. For
$u<=2tau$, at three of the four small labels solve
$
        g_i/d_i=lambda-2 h_i dot y + norm(h_i)^2 .
$
At three zeros the solution is the triangle's
$(y,lambda)=(c,norm(c)^2-R^2)$. The inverse bound
$P$ and the fourth small label imply that the
triangle is tested and
$
                lambda-y dot y=-R^2+O(P u).
$
Consequently physical points have $u>2tau$.

Let $T_d$ be the Chebyshev polynomial of the first kind.
Use the functions
$
  N=T_d (1+frac(lambda-y dot y+m^2,M^2)), quad
  Y=product_(i arrow.r l) frac(1+sigma_i/sigma_l,2)
$
with the cycle closing the chosen ordering.
On $u<=2tau$ we have $abs(N)<=1.01$ by taking $C_1$
large enough. Indeed the argument is within $P tau$ of
$[0,1]$. For a complex number $t$ within $epsilon$
of this interval, the two numbers $t plus.minus sqrt(t^2-1)$
have modulus at most $1+C sqrt(epsilon)$ for small
$epsilon$, by matching square roots. Their $d$th
powers average to $T_d (t)$ and $d<=3e^(2H)$.
On all of (4), $log abs(N)<=C d H$ by (5).
At physical points
$
       N>=T_d (1+4/d^2)>=5
$
by $T_d (cosh t)=cosh(d t)$ and
$sinh(d t/2)>=d sinh(t/2)$ for $t>=0$.
On this cycle we also have
$abs(Y)>=1$ on the positive lifts, by the arithmetic
and geometric means. Closing costs at most a factor
two in crossings.

#pagebreak()
= A common trace argument

On $u>=tau$, integrating the crossing bound for the
$abs(g_i)$ gives
$
          sum_(i arrow.r l) abs(log abs(g_i/g_l))<=C kappa H .
$
Here $g_i$ has exactly the allowed quadratic form in
$p_i$. Thus $log abs(Y)<=C kappa H$. Also averaging
over independent signs of the $sigma_i$ gives
$
    av_s abs(Y(s sigma))^2<=2^(-n) exp(C kappa H) .
$
Indeed edge signs are independent conditioned on one
product, at cost two, and the unconditioned factor
mean is $(1+abs(g_i/g_l))/4$. These estimates hold
with $H$ replaced by $H+abs(log tau)$ for any smaller
cutoff, with absolute constants.

Take $U=0$ at $u<tau$ and otherwise take
$
 U=(log abs(Y)+C_2 kappa H(log abs(N)-1/2))_+
$
for $C_2$ sufficiently large. Set $U=0$ at logarithmic
zeros. This vanishes on the whole collar $u<=2tau$,
is subharmonic along holomorphic curves of (4), and
is at least two on the physical lifts. It satisfies
$U<=exp(C kappa d H^2) abs(Y)^2$.

In particular each selected point is isolated as a
complex solution. Otherwise take an irreducible
algebraic curve through it. On the compact normalization
$U$ is bounded and subharmonic, extending by zero
at the missing points. Indeed (5) bounds the coordinates
and (4) can only fail there by some $g_i=0$. The
curve must have a missing point, since a compact
affine curve is impossible. Constancy contradicts
positivity at the selected point.

We recall how the same test bounds the count.

#pagebreak()
= Returning to the given strengths

For generic complex strengths $b$ off $j$, the lifts
of (4) are finite and simple. Indeed the three rows
in these strengths have rank three, so the incidence
is smooth of dimension $n-1$. Use regular values and
constructibility, allowing an empty generic fiber.
Clearing the three denominators by the product of
the radical cubes bounds the isolated counts by
$2^(n-1)(3n)^3$ by Bézout. Use a nonempty Zariski
open set of good inputs with simple fibers and
constant cardinality and intersect over all sign
changes of $b$. On a line varying one strength
through a good input there are only finitely many
bad values.

Sum $U$ over all lifts. Simultaneous changes of signs
of $b_i,sigma_i$ preserve (4), so the sign mean of this
sum at good inputs is at most $exp(C kappa d H^2)$
by page six and the crude count. Fix a good input
$b^0$ sufficiently near the given strengths and work
on $1/n<=abs(b_i/b_i^0)<=n$. The sums are separately
subharmonic away from the exceptional values by
local continuation. They are bounded for fixed data,
so the #ann removes the sign averages one at a time
at cost $1+4/(n+1)$ each, as on page seven of the
#dh. In total this costs at most $e^4$.

In disjoint neighborhoods of any finite selection of
target points the full multiplicities persist at
nearby good inputs by conservation of number. There
each simple lift contributes at least one by continuity.
Allowing the two choices of height proves (3).

This proof works for any continuous test subharmonic
on the branches and zero near $u=0$, with the same
lower bound on the targets. The dependence on $d$
and $H$ after (5) enters only in the sign mean and
the upper comparison with $abs(Y)^2$.

#pagebreak()
= A separated exterior charge

Take $n-1$ sites $(t_i,t_i^2)$ with $abs(t_i)<=1$
and gaps at least $n^(-A)$, $A>=1$. Put the remaining
site at $(0,-20)$ and give every site any charge with
$n^(-A)<=abs(q_i)<=1$. Then the number of equilibria
is at most
$
                         exp(O_(A)((log n)^2)).
$
Use a fixed similarity to fit in radius two. The
#pc handles the in-plane count.

Here is the geometry before the similarity. A triangle
on the parabola has double area the product of its
three parameter gaps. At the exterior point the
vertical separation from the secant through parameters
$a,b$ is at least $19$ since its intercept is $-a b$.
This gives all the area margins. A parabolic triangle
has radius between $1/2$ and $5^(3/2)/2$ since each
chord length is between the parameter gap and $sqrt(5)$
times that gap. Its center $c$ has norm at most eight.
Thus for the exterior $p_j$ the defect
$
                    L=norm(c-p_j)^2-R^2
$
is between positive absolute constants. The determinant
(2) is the original double area times $abs(L)$, by
subtracting the affine equation for the squared norms
on this circle. The inverted radius is $R/abs(L)$,
by substituting $e=h/norm(h)^2$ in the translated
circle equation. Hence $d=O(1)$ after the similarity
and $H=O_A (log n)$ suffices.

In particular all the interior circle incidences can
remain exact. A symmetric uniform grid here has
order $n^3$ four-site circles, as on page thirteen.
The four-column gap hypothesis used for the ordinary
planar annulus bound fails at each of them.

#pagebreak()
= An endpoint on the parabola

Now take only sites $(t_i,t_i^2)$ in parameter order,
$abs(t_i)<=1$, $t_l-t_i>=e^(-H)$ for $l>i$ and the
strength margins of page two. Take $j=n$ with $t_j>0$
and suppose
$
        abs(t_j+t_a+t_b+t_c)>=e^(-H)                        quad (6)
$
for distinct $a,b,c$ avoiding $j$. Its determinant in (2) has modulus
the absolute Vandermonde product times the absolute
sum, by subtracting the column of squares from the
last column and using the missing cubic term. Thus
(2) holds with $7H$, and (5) and the four-small-label
bound apply. In all formulas below $P=exp(C H)$ as
before. We no longer require a radius test.

Take $k>=1$ immediate predecessors of $j$, forming
a set $L$, with $t_i>=e^(-H)$ on $L$. Put
$
                   B=sum_(i in L) log(t_j/t_i).
$
*Theorem 2.* Writing $x=(X,Y_0)$, all off-plane
roots with $X<=0$ are isolated on the complex lifts
and their count is at most
$
                exp(C k H max(1,H/B)).                      quad (7)
$
Use reflection to treat $X>=0$ from the left endpoint.
In particular a suitable block on each end gives a
bound for all roots. There is no lower threshold on
$abs(X)$.

We keep the cycle product $Y$ on the $n-1$ labels
with $kappa=O(1)$, and add a harmonic term
$
            F=sum_(i in L) log abs((t_j/t_i)^4 g_i).
$
For a physical point $g_i=Q(t_i)/Q(t_j)$ with
$
             Q(t)=(t-X)^2+(t^2-Y_0)^2+Z^2 .
$

#pagebreak()
= A one-sided derivative gap

At a target and for $0<t<=1$ we have
$
  4Q-t Q' &=4(Y_0-t^2/2)^2+2t^2-t^4-6X t+4X^2+4Z^2 \
          &>= Q/3 .
$
Indeed $-6 X t>=0$, $2t^2-t^4>=t^2$ and
$(t^2-Y_0)^2<=2(Y_0-t^2/2)^2+t^4/2$. Integrating
the logarithmic derivative gives $F>=B/3$.

For small $u<=2 tau_0$ with $tau_0=e^(-C_3 H)$,
$C_3$ sufficiently large, write
$
 G(t)=1-2 e(t) dot y + norm(e(t))^2 lambda,quad
             e(t)=(t,t^2)-p_j ,
$
using the polynomial square. In particular $G(t_j)=1$.
At the quartet $I$ of small labels from page four,
interpolating the cubic difference gives
$
        G(t)=lambda Q_I (t)+O(P u), quad
               Q_I (t)=product_(l in I)(t-t_l)               quad (8)
$
in coefficients. The leading coefficient of $G$ is
$lambda$ and its cubic coefficient is zero.
At $t_j$ all factors in $Q_I$ are at least $e^(-H)$,
so $abs(lambda)>=1/P$. Thus $abs(sum_(l in I) t_l)<=P u$
and (8) implies $abs(g_i)>=1/P$ at every other label
off $j$. All these constants precede the choice of
$C_3$. The quartet is unique and locally constant
in this region. No physical point occurs there since
at two small labels the lower bound on $abs(lambda)$ gives
$
    norm(x-p_i)^2+Z^2=abs(g_i/lambda)<=P u
$
on a physical lift, contradicting pair separation.

#pagebreak()
= Two depths of cutoff

If $I$ avoids $L$ its four parameters lie below every
$t_i$ in $L$. Put $b=sum_(l in I)t_l/4$. On the
interval from $t_i$ to $t_j$ the arithmetic and
harmonic mean inequality gives
$
 frac(Q'_I (t),Q_I (t))=sum_(l in I) frac(1,t-t_l)
                                     >=frac(4,t-b) .
$
Hence $frac(Q_I (t_i),Q_I (t_j))<=((t_i-b)/(t_j-b))^4$.
By (8) and the gap assumptions this gives
$
                       F<=P u .                            quad (9)
$
Indeed $abs(b)<=P u$ and $t_i>=e^(-H)$. The errors
in the log ratios in (8) are at most $P u$ since
the corresponding products have inverse bound $P$.

If $I$ meets $L$ use instead
$
                 F<=log u+C k H                             quad (10)
$
from one small label and (5) on all others. On all
lifts we have $F<=C k H$.

Choose a fixed sufficiently large absolute $C_4$ and
$A=C_4 max(1,H/B)$. Use
$
              U=(log abs(Y)+A (F-B/6))_+
$
except where set to zero below. At the physical
targets $U>=2$. For $tau_0/2<=u<=2 tau_0$ and
$I$ avoiding $L$, (9) gives zero by page six.
Here $B>=e^(-H)$, and $C_3$ is fixed large before
choosing $C_4$. For $I$ meeting $L$, (10) gives zero
on $tau_1/2<=u<=2 tau_1$ with
$tau_1=e^(-C_5 k H)$ and $C_5$ large,
since $log abs(Y)<=C(H+abs(log u))$ and $A>=C_4$.
Set $U=0$ deeper than the corresponding cutoff in
each case.

#pagebreak()
= Counting and choosing the blocks

The only point of the deeper cutoff is to allow
for many factors in (10). At the shallower cutoff
the sign cost is small enough for the one-sided
gap (9). Since the quartet is locally constant in
the region of either cutoff, we have a continuous
subharmonic test on the branches. It vanishes near
$u=0$, and on its support
$
    u>=tau_1/2, quad log abs(Y)<=C k H, quad
                      U<=exp(C A k H) abs(Y)^2 .
$
For the last inequality use $F<=C k H$. Page six
bounds the sign mean with $k H$ in place of $H$.
Thus page seven proves (7).

For (1) take consecutive gaps between fixed positive
multiples of $1/n$ and $H=O(log n)$ satisfying all
margins including (6) at both ends. After a possible
reflection let $a=t_n=max_i abs(t_i)$. The gap
lower bound gives $a>=c>0$ for large $n$.

First suppose $t_1<=-a/6$. Use
$
                k=ceil(sqrt(n H))
$
for large $n$. In each block after reflection when
needed, all parameters are positive and bounded away
from zero. We have
$
          B>=sum_(i in L)(t_j-t_i)>=c k^2/n>=c H .
$
This gives (1), including the in-plane bound by the
#pc.

#pagebreak()
= Arrays concentrated on one side

Suppose instead that $t_1> -a/6$, allowing positive
parameters only. We apply Theorem 1 at $j=n$ with
the enlarged logarithmic margin of page nine.
For a tested triangle of inverted nodes and its
fourth witness let $I$ be the four original labels.
Then
$
               abs(sum_(i in I)t_i)<=a/20 .
$
Indeed the determinant of the four inverted rows
$(1,h_i,norm(h_i)^2)$ has modulus at most the test
tolerance times the double area of the triangle,
by subtracting the circle equation. Multiplying each
row by $d_i$ gives $(d_i,e_i,1)$, with determinant
equal up to sign to the original four-site determinant.
Divide out the Vandermonde as on page nine. All losses
are at most $P$, independent of the large $C_0$.

In particular each tested parameter is at most
$11a/20$. The original circle of the three labels
$J subset I$ of the triangle has defect at $p_j$
$
             (product_(i in J) (a-t_i))
                        (a+sum_(i in J)t_i) ,
$
by factoring its monic quartic with zero cubic term.
Every factor is bounded above and below by positive
constants, since $t_i> -a/6$. By page eight the original
radius and hence the inverted radius have the same
bounds. Thus $d=O(1)$ in Theorem 1 and the count is
at most $exp(O((log n)^2))$, sufficient for (1).

== Many contacts with protected ends

For example start with $t_l=l/N$ for $-N<l<N$ and
add $1-1/(3N)$ and $-1+1/(5N)$ as endpoints. Any
quartet sum involving an endpoint has magnitude at
least $1/(15N)$. Yet a choice of three grid parameters,
one in each of $[.05,.10]$, $[.15,.20]$, $[.25,.30]$,
gives a fourth grid parameter by negating their sum.
They lie on a circle by the zero cubic coefficient
of $Q_I$. There are order $N^3$ such quartets.
