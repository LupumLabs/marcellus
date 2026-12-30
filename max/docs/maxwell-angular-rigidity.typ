#set document(title: "Rigidity of simultaneous angular collisions")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ac = link("maxwell-angular-clusters.typ")[moving angular zeros]
#let pc = link("maxwell-packet-curves.typ")[packet estimate on a curve]
#let ii = math.upright("i")
#let re = math.op("Re")
#let diam = math.op("diam")
#let ord = math.op("ord")

= Two angular collisions

The #ac on the signed Coulomb graph can
have many coincidences simultaneously at
a complex point with zero field. Such a
configuration was given on pages thirty-four
to thirty-six of that note. Here we prove
a restriction on *motion* in such a region.
We allow the two coincident pairs to change
as the point moves.

+ Each pair susceptible to collision gives a
  graph in two complex parameters. Its jets
  through order four recover the ordered
  pair of sites with polynomial losses.
  Thus distinct pairs have quantitatively
  distinct graphs, even if the pairs share
  a label.
+ If at every point of a path two distinct
  pairs are very close to collision, the
  parameters stay in a small ball. In a
  sufficiently small Coulomb field the
  angular coordinate stays close too.

For the second step we prove a scalar
approximation bound of independent interest.
One cannot approximate a nonzero constant
too closely on a disk by a sum of the angular
radicals with linear numerators. The bound
is uniform even over arbitrarily large
coefficients and coalescing poles. It uses
a comparison of Wronskians on a circle
about infinity.

These results are on paper. They do not
exclude travel with only one collision at
a time, or with more moderate accuracies.

#pagebreak()
= Sites and coordinates

As on pages two and three of the preceding
note on #ac, take $n$ distinct real sites
$
 b_1=0, quad c_i=p+epsilon a_i, quad
 b_i=c_i/norm(c_i)^2, quad 2<=i<=n,
$
with $p=(0,0,1)$, $epsilon=n^(-E)$,
$E>=5$ fixed. The $a_i$ lie in a sufficiently
small fixed ball about $(-8,0,15)$. Impose
the same four-column margin with fixed
$C_0>=1$. Every four columns among
$(1,b_l,norm(b_l)^2)$ and the infinity
column $(0,0,1)$ with zero middle block
have least singular value at least
$n^(-C_0)$. For Theorems 1 and 2 we use only
$
        norm(a_i-a_j)>=n^(-C_0) quad (2<=i<j<=n) .          quad (1)
$
This follows for large $n$ by subtracting
site columns and applying inversion.

Take $1/2<=abs(R)<=2$, $abs(S)<=1$, and use
$
     Y=(R,S), quad u=epsilon S, quad v=epsilon/(2R).
$
For $abs(t)<=1$ write
$
 phi(t)=(1-t^2,ii(1+t^2),2t), quad e=(1,-ii,0), \
 z=p+R(phi(t)+u v e), quad s=z dot z, \
 P_(i)(t)=-phi(t) dot a_i, \
 D_(i)(t,Y)=P_(i)(t)+u+v norm(a_i)^2-u v e dot a_i .
$
Products are bilinear and norms Hermitian.
Write $alpha_i,A_(i)(Y)$ for the simple zeros
of $P_i,D_i$ respectively near $1/4$. Their
other zeros are near $-4$. We take the site
ball sufficiently small and $n$ large so
these two neighborhoods may be taken of
radii $1/100$ and $1/2$.

#pagebreak()
= The estimates

Put $K=C_0+E+10$. Call a pair close at
precision $omega$ if
$
                abs(A_(i)(Y)-A_(j)(Y))<=omega,
             quad 0<omega<=n^(-400K).                       quad (2)
$
Use unordered pairs with distinct labels
other than one.

*Theorem 1.* The set of $Y$ where at least
two distinct pairs are close lies in at most
$4n^4$ balls of radius $n^(60K) omega^(1/4)$.
Every connected subset has diameter at most
$n^(70K) omega^(1/4)$. At exact coincidences
of at least two pairs the set of $Y$ is finite.

*Theorem 2.* Take a continuous path in
the chart on page two with continuous roots
$
 v_l^2=1-2 b_l dot z+norm(b_l)^2 s!=0, quad v_1=1.
$
Use arbitrary complex $q_1=1$, $abs(q_i)<=1$,
with no lower bounds. Put
$
         H=sum_l frac(q_l,v_l^3) (z-s b_l,z times b_l).
$
Suppose at each point two distinct pairs
are close at precision $e^(-Q)$, and
$
   norm(H)<=e^(-F), quad T=min(Q,F)>=C n^(5/2).
$
Then the diameter of the angular image is at most
$
                         exp(-c T/n^2).                      quad (3)
$
The constants $C,c>0$ may depend on the fixed
parameters, with $C$ sufficiently large.
The statements are uniform for large $n$.
No Brownian assumption is needed. For example
the field bound $exp(-n^(A+2))$ with $A>=1$
allows the use of (3) at $Q=n^3$.

#pagebreak()
= Which pairs can occur

Write
$
   x_i=e dot a_i, quad z_i=(a_i)_3, quad
   P_(i)(t)=x_i t^2-2 z_i t-overline(x_i).
$
For a pair let $l=norm(a_i-a_j)$. If it is
ever close in (2), then
$
                    abs(alpha_i-alpha_j) asymp epsilon l .   quad (4)
$
Indeed use the site criterion on pages
twenty-eight and twenty-nine of the note
on #ac. Outside these comparable sizes
the corrected gap is bounded below by
$c epsilon l$, which is too large by (1).
All comparison constants are uniform.

Writing $a_i$ in length and direction,
the difference in unit directions is
comparable to the angular difference in
(4), by the same local inverse there.
Thus the difference in lengths has modulus
comparable to $l$. In particular the unit
difference vector is near one of the two
directions $plus.minus (-8,0,15)/17$.
Order the pair so $z_i>z_j$, and put
$
 x=x_i, quad y=x_j, quad d=x-y, quad
 Z=z_i-z_j, quad Delta=y z_i-x z_j .
$
Then
$
 re d<=-c l, quad 0.8<=Z/l<=0.95, quad
                  abs(Delta) asymp epsilon l .              quad (5)
$
For the last estimate, the ratio $z_i/x_i$
gives smooth coordinates on the unit sphere
near this direction with Lipschitz inverse.
Indeed the inverse ratio is just a pair
of real slopes to the third axis.

#pagebreak()
= Solving the incidence equations

Fix a pair as on page four. For a candidate
common angular position $t$ write
$
 D_(i)(t,Y)=(1-v x) (u-f_(i)(t,v)), \
 f_(i)(t,v)=frac(norm(a_i)^2,x)
            -frac(x,1-v x) lr((t-z_i/x))^2 .
$
This is completion of the square in $P_i$.
Use the same formula at $j$ with $y,z_j$.

Equating $f_i$ and $f_j$ and clearing
denominators gives a quadratic with leading
coefficient $d$, linear coefficient
$-2(Z-v Delta)$, and discriminant
$
                4 l^2 B(v), quad B(v)=(1-v x)(1-v y).       quad (6)
$
Indeed use the polynomial
$
  (1-v y)(P_(i)(t)+v norm(a_i)^2)
           -(1-v x)(P_(j)(t)+v norm(a_j)^2).
$
The discriminant has degree at most two in
$v$, equals $4l^2$ at zero, and vanishes at
both $1/x$ and $1/y$ by the completed squares.

Use the root of $B$ equal to one at zero.
The solution close to $1/4$ is
$
           t_(*)(v)=frac(Z-v Delta-l sqrt(B(v)),d).             quad (7)
$
At zero this follows from the direction
of the difference on page four. The other
choice gives the root near $-4$. Both
branches and their first derivatives are
bounded on a fixed small disk about zero
by (5). The designation of the near root
is valid throughout the allowed chart
for large $n$.

#pagebreak()
= The collision graph

Define $U_(i j)(v)=f_(i)(t_(*)(v),v)$. Then near
the origin in $v$,
$
 U_(i j)(v)=a+b v+c sqrt(B(v)), \
 a=overline(x)-x overline(d)/d-2 Z Delta/d^2, \
 b=(Delta^2+x y l^2)/d^2, quad c=2 l Delta/d^2 .             quad (8)
$
Indeed
$
 t_(*)(v)-z_i/x=(Delta(1-v x)/x-l sqrt(B(v)))/d .
$
Substitute in $f_i$ and use $l^2=abs(d)^2+Z^2$.
The coefficients in (8) are uniformly
bounded, with $abs(c) asymp epsilon$.

Exact coincidence in the chart is equivalent
to $u=U_(i j)(v)$. If the two angular positions
are within $omega$ as in (2), then
$
               abs(u-U_(i j)(v))<=C omega/l.                quad (9)
$
Indeed at $t=A_(i)(Y)$ we have $u=f_(i)(t,v)$
and $abs(u-f_(j)(t,v))<=C omega$. The cleared
quadratic has modulus at most $C omega$
there. Its other root is separated by a
fixed amount, so $abs(t-t_(*)(v))<=C omega/l$.
Use the bounded first derivative of $f_i$
in $t$.

Only the pairs which can be close at some
allowed $Y$ need be considered in what
follows. All their functions (8) are
holomorphic with uniform bounds on a
common disk $abs(v)<=4r$ for a fixed $r>0$,
which we take small.

#pagebreak()
= Recovering the sites from jets

For two distinct such pairs let $U$ and
$tilde(U)$ denote the respective functions
in (8). At every $abs(v)<=2r$,
$
       max_(0<=j<=4) abs(U^((j))(v)-tilde(U)^((j))(v))
                                      >= n^(-40 K).          quad (10)
$
We prove this by inverting the formulas with
explicit losses. First put
$
              X=x/(1-v x), quad X_*=y/(1-v y).
$
Differentiating (8) gives
$
 U''=-frac(c d^2,4) B^(-3/2), \
 U'''/U''=3/2 (X+X_*), \
 U^((4))/U''=3/2 (X^2+(X_*)^2)+9/4 (X+X_*)^2 .
$
Here $abs(U'')>=n^(-3 K)$ by (1), (5), (8),
and the ratios are bounded. We choose $r$
so all denominators $1-v x$ are bounded away
from zero.

If (10) fails, the sums and products of
$X,X_*$ differ from their counterparts by at
most $C n^(-37 K)$. Hence the unordered roots
match within $C n^(-37 K/2)$. Evaluate the
other monic quadratic at each root and use
the product of distances, observing that
$abs(X-X_*)>=c n^(-C_0)$. Invert by
$x=X/(1+v X)$ and likewise at $y$. The
matching respects the order by $re d<=-c l$.
The corresponding $x,y$ thus differ by at
most $n^(-17 K)$.

#pagebreak()
= The vertical coordinates

Recover $c$ from the second derivative,
then $b$ from the first and $a$ from the
value of $U$. Their differences are at most
$n^(-13K)$. Indeed $B$, its first derivative
and its chosen powers have differences
$O(n^(-17 K))$, by their explicit formulas
with the roots near one. In dividing by
$d^2$ in the sense of solving for $c$, the
derivative of $1/d^2$ costs at most $C n^(3K)$,
since $abs(d)>=n^(-K)$.

Now
$
     h=Z/l=frac(overline(x)-x overline(d)/d-a,c),
       quad l=abs(d)/sqrt(1-h^2), \
     Delta=c d^2/(2l), quad z_i=(x Z-Delta)/d,
       quad z_j=z_i-Z .
$
We have $abs(c)>=n^(-K)$ and $h$ is bounded
away from $plus.minus 1$. Subtracting the
formulas gives differences at most $n^(-11K)$
for $h$, $n^(-10K)$ for $l,Z$, $n^(-8K)$
for $Delta$ and $n^(-6K)$ for $z_i,z_j$.
For example in comparing divisions one can
multiply the change of the denominator by
the bounded quotient before dividing once.
All the quotients here are bounded.

Thus the corresponding site vectors in the
two ordered pairs agree to within $n^(-5K)$.
By (1) they are the same. This proves (10),
including when the two pairs could have
shared a site or their two horizontal
coordinates could have agreed exactly.

#pagebreak()
= Four zeros suffice

Set $g=U-tilde(U)$ for the two different
pairs. It is not identically zero by (10).
There are at most four zeros with multiplicity
on $abs(v)<=2r$. Indeed take the affine graph
in three variables with two equations of
degree two for the two square roots in (8).
In the disk the chosen graph is smooth with
local parameter $v$. The linear equation
for the difference cuts it at isolated
points with the stated multiplicities.
Use Bézout for isolated intersections.
This also works if a different branch
lies in the hyperplane.

We have $abs(g)>=n^(-41 K)$ somewhere on
$abs(v)<=r/2$ by (10) at zero and the Cauchy
bounds. Remove the zeros in the disk of
radius $2r$ by Blaschke factors there.
The remaining log modulus is harmonic,
bounded above by a fixed constant by the
maximum principle, and at least $-41K log n$
at that point. Harnack's inequality gives
a lower bound $-200 K log n$ throughout
$abs(v)<=r/2$. Indeed the cost comparing two
points through zero is at most $(5/3)^2$.

Each removed factor on this smaller disk
has modulus at least a fixed constant
times the distance to its zero. Thus (9)
for the two pairs requires $v$ to lie
within $n^(52 K) omega^(1/4)$ of one of the
at most four zeros. If there are no zeros,
(9) is impossible for both pairs since
$omega<=n^(-400 K)$.

#pagebreak()
= Proof of Theorem 1

Within each of the last disks, (9) for the
first pair shows that all possible $u$ also
have diameter at most $C n^(52 K) omega^(1/4)$.
Use the bounded derivative in (8). Returning
from $u,v$ to $Y$ costs at most $C n^E$
in distances, since $abs(v)>=epsilon/4$.
This proves the covering in Theorem 1 by
summing over the at most $n^4$ choices of
two pairs.

A connected subset lies in one component
of that finite union of closed balls.
Summing diameters gives the stated bound.
For exact coincidences use the same finite
lists of zeros with $u$ then determined.

In particular, even if one does not know
which pairs are involved, a path under the
hypotheses of Theorem 2 stays within
$
                         n^(70 K) exp(-Q/4)                 quad (11)
$
of its initial $Y$. There is no need to
keep either pair marked along the path.

To deduce the angular bound we will use
a one-variable test on the initial $Y$
slice. The number of functions in the test
is at most $n$. A degree estimate alone
on the full radical cover would be expensive.
We need lower bounds on a *single local
branch*. We next give a direct argument
using logarithmic derivatives of Wronskians,
related to the #pc.

#pagebreak()
= A constant on one branch

*Lemma.* Let $Q_i$ be complex quadratics of
degree two with all roots of modulus at
most five. Fix a disk
$
     cal(D) = {t : abs(t-t_0)<=r}, quad
        abs(t_0)<=1, quad 0<r<=1,
$
on which all $Q_i$ are nonvanishing.
For arbitrary analytic square roots there
and arbitrary complex coefficients set
$
  g(t)=1+sum_i f_i (t), quad
  f_i (t)=frac(lambda_i+mu_i t,Q_i (t)^(3/2)),
$
with at most $n$ terms. Then
$
 max_(cal(D)) abs(g)>=
    exp(-C(n^(5/2)+n^2 log((n+1)/r)))                         quad (12)
$
for an absolute $C$. No separation of roots
is required, even between roots of the
same polynomial.

Choose a maximal linearly independent
sublist $f_1,dots,f_m$, relabeling.
We can take $m>=1$ as the other case is
immediate. Continue the germs along one
path avoiding all roots to a neighborhood
of infinity. All vanish there to order at
least two, since square roots of quadratics
are meromorphic there. Thus the constant
one is independent of the sublist, and the
derivatives of the sublist are independent
too. The common path preserves all linear
relations by analytic continuation.

#pagebreak()
= The monic operators

Write $W$ for a Wronskian, with rows the
successive derivative orders starting at
zero. Set
$
 W_j=W(f_1,dots,f_j), quad W_0=1, \
 h_j=(log(W_j/W_(j-1)))', quad
 L_j=(partial_t-h_j) L_(j-1), quad L_0=1.
$
The $W_j$ are nonzero as germs. Indeed
use constant linear combinations giving
distinct orders at an ordinary point.
Their leading Wronskian coefficient is
nonzero by Vandermonde on these orders.

We have
$
   L_j g = W(f_1,dots,f_j,g)/W_j .
$
Inductively $L_(j-1) f_j=W_j/W_(j-1)$ so
$L_j$ kills the first $j$ functions. The
displayed operator has the same property
and is monic of the same order. Uniqueness
follows on the invertible jet matrix, then
as a meromorphic identity.

In particular
$
      L_m g=L_m 1
        =(-1)^m frac(W(f_1',dots,f_m'),W_m)
        =N(t)/D(t),                                         quad (13)
$
where the last expression is rational with
nonzero polynomial numerator and denominator.
We give degree bounds next. Importantly,
the ratio needs a quantitative lower bound
somewhere, even when the original functions
are nearly dependent.

#pagebreak()
= Pole counts

The $k$-th derivative of $f_i$ is a polynomial
of degree at most $k+1$ times $Q_i^(-k-3/2)$
by induction. Thus
$
       W_j=B_j product_(i<=j) Q_i^(-j-1/2), quad
                      deg B_j<=2 j^2 ,
$
since clearing the denominators in column
$i$ leaves degree at most $2j$ per entry.
Likewise for $W(f_1',dots,f_m')$ the powers
are $-m-3/2$ with polynomial degree $O(m^2)$.
We use $D=B_m product_(i<=m) Q_i$ and the
corresponding signed numerator in (13).
Both degrees are $O(n^2)$.

Each $h_j$ is a sum of simple fractions
$gamma/(t-a)$ with sum of absolute residues
$O(j^2)$. This follows by taking logarithmic
derivatives and counting roots with their
multiplicities.

In the reciprocal variable $zeta=1/t$, write
$
      F_i (zeta)=f_i (1/zeta)
       = zeta^2 (mu_i+lambda_i zeta)
            (zeta^2 Q_i (1/zeta))^(-3/2).
$
These are analytic on $abs(zeta)<=1/8$.
Define $tilde(W)_j,tilde(h)_j,tilde(L)_j$
as on page twelve, now in $zeta$ and for
the list $F_1',dots,F_m'$ of derivatives.
The same argument gives total absolute
residues $O(j^2)$ for $tilde(h)_j$. The
numerators before differentiation have
degree at most three and the denominators
use powers of polynomials of degree at most
two, so the same degree orders apply.

#pagebreak()
= Comparison circle

On the annulus $1/16<=abs(zeta)<=1/10$
choose a circle $cal(C)$ centered at zero
avoiding all Wronskian zeros in the preceding
construction and satisfying
$
   integral_(cal(C)) max_(j<=m) abs(tilde(h)_j) abs(d zeta)
                                                <= C n^(5/2). quad (14)
$
Indeed for a measurable subset $E$ of the
annulus of area $A$ and arbitrary $a$,
$
   integral_E frac(d A(zeta),abs(zeta-a)) <= C sqrt(A)
$
by splitting at distance $sqrt(A)$, with
the null case immediate. Apply this to
the simple fractions on page thirteen.

Partition the annulus into measurable
sets of areas $A_j$ according to which
$abs(tilde(h)_j)$ is maximal, breaking ties
by the first index. The area integral of
the maximum is bounded by
$
        C sum_(j=1)^m j^2 sqrt(A_j) <= C' m^(5/2)
$
by Cauchy-Schwarz. This proves (14) by
averaging in radius. Only finitely many
radii contain any of the zeros to be avoided.

On this circle we will compare the two
Wronskians in (13) after the variable change.
This exploits a common point where all the
primitives $F_i$ vanish. No quantitative
lower bound for an individual Wronskian
is assumed.

#pagebreak()
= Comparing the two determinants

Fix $zeta in cal(C)$ and let $F$ denote the
row vector of the $F_i$. Form the determinant
with rows
$
   V(u) = det lr(( F'(u), F'(zeta), dots, F^((m-1))(zeta) )).
$
For $m=1$ use just the first row. This is
in the span of the $F_i'$ as functions of
$u$. At $u=zeta$ its derivatives through
order $m-2$ vanish, and its derivative of
order $m-1$ is $plus.minus tilde(W)_m (zeta)$.
Set $v_j=tilde(L)_j V$ for $0<=j<=m$.
By monicity the same initial data hold for
$v_0,dots,v_(m-1)$, and $v_m=0$. They satisfy
$
            (v_(j-1))'=tilde(h)_j v_(j-1)+v_j
                quad (1<=j<=m).
$
Along $cal(C)$ the system matrix for the
first $m$ entries in arc length has maximum
row sum bounded by $1+max_j abs(tilde(h)_j)$.
Gronwall's inequality and (14) give
$
       max_(u in cal(C)) abs(V(u))
           <= exp(C n^(5/2)) abs(tilde(W)_m (zeta)) .
$
This holds inside as well by the maximum
principle for $V$ itself. Integrate from zero
to $zeta$ on the radius. By $F(0)=0$ we get
$
  abs(W(F_1,dots,F_m)(zeta))
           <= exp(C n^(5/2)) abs(tilde(W)_m (zeta)) .
$

#pagebreak()
= Returning to the local disk

Under $t=1/zeta$ the factor relating the
Wronskian of the $F_i$ to $W_m$ is
$(d t/d zeta)^(m(m-1)/2)$ by triangular
row operations. For the derivative lists
the exponent is $m(m+1)/2$, using rows of
orders one through $m$. Thus on the
corresponding $t$ circle $cal(C)'$, with
radius between ten and sixteen, (13)
and the comparison on page fifteen give
$
   abs(N(t))>=exp(-C n^(5/2)) abs(D(t)).                     quad (15)
$
The factor with exponent difference $m$
costs only $exp(O(m))$ here.

In $cal(D)$ take a subdisk of radius
$r'=c r/(n+1)^3$ whose distance from
all zeros of $D$ and all poles of the
$h_j$ is at least $r'$. This is possible
by deleting intervals of length $4r'$ from
a diameter in the middle half of the disk,
one per point. There are $O(n^3)$ points,
and $c$ may be taken small.

Throughout the subdisk $abs(h_j)<= C n^2/r'$
by the simple fractions. Shrink it by
$r'/(2m)$ at each of $m$ applications of
a first-order factor, using Cauchy's estimate
on the preceding disk. On the final disk
$cal(D)'$ this gives
$
   max_(cal(D)') abs(N/D)
       <= (C n^2/r')^m max_(cal(D)) abs(g).                  quad (16)
$

#pagebreak()
= Completion of the scalar estimate

The numerator is a polynomial of degree
$O(n^2)$. Expand it at the center of
$cal(D)'$ and apply Cauchy's estimates on
that disk of radius $r'/2$. Since all
points of $cal(C)'$ are at distance at
most eighteen from the center, this gives
$
   max_(cal(D)') abs(N)
      >= (c r')^(C n^2) max_(cal(C)') abs(N).
$
The denominator satisfies
$
     0< max_(cal(D)') abs(D) <= max_(cal(C)') abs(D)
$
by the maximum principle. Now take the
quotient of these estimates. By (15) we
obtain
$
  max_(cal(D)') abs(N/D)
     >= (c r')^(C n^2) exp(-C n^(5/2)) .
$
Together with (16) this proves (12).

One may allow repeated $Q_i$ and even
identically vanishing numerators in (12).
The argument uses only independent germs
after passing to a sublist, and takes no
bound on a change of basis. The independence
of the constant comes from decay on the
continued germ at infinity. This condition
would have to be checked again for more
general choices of powers and numerators.

#pagebreak()
= A disk crossed by the path

We prove Theorem 2. Write $Y_0$ for the
initial parameter. By (11), $norm(Y-Y_0)
<=e^(-T/5)$ on the whole path. Suppose for
a small constant $c_0>0$ that the angular
diameter $d$ satisfies
$
                    d>exp(-c_0 T/n^2).                      quad (17)
$
We extract a subpath starting at angular
position $t_*$, contained in a disk centered
there of radius $rho=c_1 d/(n+1)$ and reaching
its circle, where $c_1>0$ is an absolute
small constant. Moreover all roots of
$
               Q_i (t)=D_i (t,Y_0), quad 2<=i<=n,
$
stay at distance at least $rho$ from the
disk of radius $8rho$ about $t_*$.

Indeed take a portion of the path between
two angular positions at distance greater
than $d/2$. Measure radii from the first
one. In the interval $[d/8,d/4]$ pick a
radius differing by at least $10rho$ from
the radii of all the at most $2n$ roots.
Use the first crossing of this radius for
$t_*$, then stop at the first exit to
distance $rho$ from $t_*$. The second endpoint
ensures such an exit.

For use below note that
$
             log(n/rho)<=C log(n+1)+c_0 T/n^2 .             quad (18)
$
Thus any fixed polynomial loss in $n/rho$
costs $exp(o(T))$ uniformly in this range.

#pagebreak()
= Freezing the field

In the chart we have
$
 s=1+4R t+4R^2 u v, quad e dot z=2R, \
 v_i^2=frac(2 R epsilon D_(i)(t,Y),norm(c_i)^2)
                 quad (i>=2).
$
The last equality follows by squaring
$z-c_i$ bilinearly. At $Y_0$ write $R_0$
for the first parameter, $s_(0)(t)$ for
the resulting affine function, and
$w_(i)(t)$ for the frozen roots of the last
display, analytic on $abs(t-t_*)<=8rho$.

In that disk $abs(Q_i)>=c rho^2$ by the root
distances and the lower bound on the
leading coefficient. On the subpath, the
moving squared roots differ from the
frozen values by $O(e^(-T/5))$. Thus, by
(18), the ratios $v_i^2/w_i^2$ lie within
$C n^E rho^(-2) e^(-T/5)$ of one. Choose
the signs of $w_i$ so $v_i/w_i$ is near
one at the start. Continuity keeps this
choice on the whole subpath.

The frozen version of $(e dot H_1)/(2R)$,
with $H_1$ the first vector of the field,
is
$
  g(t)=1+sum_(i=2)^n q_i
        frac(1-s_(0)(t) (e dot b_i)/(2R_0), w_(i)(t)^3).
$
This is exactly of the type on page eleven.
By the field bound and the errors above,
$
  abs(g)<=e^(-T/6) quad "on the subpath", \
  abs(g)<=(C n/rho)^C quad "on the disk".                   quad (19)
$
Indeed the errors in freezing are at most
$(C n/rho)^C e^(-T/5)$, using $abs(q_i)<=1$.

#pagebreak()
= From the trace to a disk

Rescale by $t=t_*+rho w$ and keep the name
$g$ in the new variable. The trace $J$ in
$abs(w)<=1$ is compact connected, joining
zero to the circle. Take a probability
measure $nu$ on the trace projecting to
Lebesgue measure on $[0,1]$ by modulus.
Use the first hits of radii along the
subpath, with Borel times by monotonicity.
The function
$
     L(w)=integral_J log(3/abs(w-z)) dif nu(z)
$
is harmonic off the trace, bounded above
by an absolute $C_2$ since
$abs(w-z)>=abs(abs(w)-abs(z))$, and is
nonpositive at $abs(w)=4$. For $abs(w)<=1$
it is at least $log(3/2)$.

Take $B=C log(C n/rho)$ bounding $log abs(g)$
above on the disk of radius four by (19).
On that disk minus $J$ consider
$
          log abs(g)-B+T/(6 C_2) L(w).
$
This is subharmonic, with nonpositive
boundary upper limits both at the trace
by (19) and at the outer circle. Thus
on the unit disk, including $J$, we get
$
                         abs(g)<=e^(-c_2 T)
$
for an absolute $c_2>0$ and large $n$,
using $B=o(T)$.

Returning to $t$, (12) on the disk of
radius $rho$ now gives by (18)
$
        c_2 T<= C(n^(5/2)+n^2 log(n+1)+c_0 T).
$
Choosing $c_0$ sufficiently small and the
threshold constant in Theorem 2 sufficiently
large contradicts this. This proves (3).

#pagebreak()
= Packets and the remaining range

Under the full four-column assumption of
the note on #ac, every path component in
Theorem 2, including the root choices, lies
in at most twenty-seven angular packets.
Here a packet restricts each root to an
open half-plane through the origin, chosen
separately for each label.

Indeed at the initial point at most three
$abs(v_i^2)$ can be below $n^(-2K)$. Otherwise
four columns $(1,b_i,norm(b_i)^2)$ have
small pairing with both real and imaginary
parts of $(1,-2z,s)$. Those two vectors are
uniformly independent. The imaginary part
of $z$ has norm bounded below, since $R phi(t)$
is nonzero null with norm bounded below
and the correction is small. The first
coordinates of the two vectors are one
and zero. Orthogonal projection of the
columns off their span thus changes the
columns by $O(n^(-2K))$ and leaves rank at
most three, contradicting the margin.

For all other labels the variation of
$v_i^2$ is $o(n^(-2K))$ along any such path
by (3) and (11). Each of those roots therefore
stays in one fixed open half-plane by
continuity from the initial point. For
each of the at most three exceptional labels
use three open half-planes covering all
nonzero values.

In particular, angular travel of even a
fixed inverse polynomial size at these
field levels requires a point with at most
one pair close at precision $e^(-C n^(5/2))$.
This does not give polynomial separation at
that point. The argument also does not
count components or bound travel with one
persisting collision. These issues remain
for a general count.
