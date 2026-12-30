#set document(title: "The strength threshold for positive Coulomb sign tests")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let old = link("maxwell-cantor.typ")[bidisk example]
#let core = link("maxwell-weak-core.typ")[small core estimate]
#let gap = link("maxwell-deep-gap.typ")[gap theorem]
#let ii = math.upright("i")
#let tr = math.op("Tr")

= The threshold for positive sign tests

At $n$ distinct real sites $p_j$ in the unit ball of
$RR^3$, take nonzero real strengths $q_j$. For complex
strengths $a_j$ in the box $1/2<abs(a_j/q_j)<2$ take
all lifts
$
  r_j^2=(x-p_j) dot (x-p_j)!=0, quad
          sum_j a_j frac(x-p_j,r_j^3)=0.                     quad (1)
$
Use the bilinear dot product. Call a lift simple if the
spatial derivative with the roots locally continued is
invertible. At $a=q$ a physical lift has real $x$ and
positive radii.

Consider a nonnegative weight $U$ on the simple lifts.
On every local graph in the strengths require $U$ to be
plurisubharmonic, so its restriction to each holomorphic
disk is subharmonic. Require the sum over the simple
lifts to be at most one at generic strengths, allowing
a proper algebraic exceptional set.

*Theorem.* Given $0<epsilon<1/2$, for all large $n$
there are positive integer strengths of log ratio
$
    log frac(max_j q_j,min_j q_j) asymp n log n
$
and a simple physical lift $P$ satisfying
$
                     U(P)<=2^(-(1-epsilon)n)                 quad (2)
$
for every such weight. Comparison constants may depend on
$epsilon$. The sites have polynomial geometry.
Their coordinates have common denominator at most $n^A$,
and every four distinct columns among
$(1,p_j,norm(p_j)^2)$ and $(0,0,1)$ have least singular
value at least $n^(-A)$. Here $A=O(1/epsilon)$.
All but four charges are one.

#pagebreak()
= The role of three variables

The #old reaches this strength scale for tests whose
*logarithms* are plurisubharmonic. For ordinary
plurisubharmonic tests its exponential obstruction uses
log ratio $2^n$. Here we reach $O_epsilon (n log n)$
for the ordinary tests. The order is sharp. At log ratio
$o(n log n)$ with fixed polynomial geometry and affinely
spanning sites, pages eleven through thirteen of that
note construct a test of weight at least $exp(-o(n))$
at every physical lift, even in the logarithmic class.

In fact, for each sufficiently large $m<=n-4$ there
are examples with
$
             log max_j q_j=O_epsilon (m log m+log n), quad
                       U(P)<=2^(-(1-epsilon)m).              quad (3)
$
We keep three strengths free. The only inputs we need
on this slice are plurisubharmonicity on the local
simple graphs and the budget on finite lists of distinct
simple lifts at every input. These follow from the full
hypotheses, as checked at the end.

*Method.* Put $m$ sites close to one another.
Hold one squared distance very small and fixed.
Two complex dimensions remain. A maximum principle
forces a visit to another small squared distance.
Exchange the two distances on an annulus by holding
their product fixed. Half a turn on a double cover
flips both roots. The first sign is already being
summed, so we gain a factor close to two. Either
boundary gives us a small distance for the next step.

The construction keeps all squared distances above
$exp(-O_epsilon (m log m))$. In particular the annulus
needs no extension of a test across a missing divisor.
A signed sum of logarithms keeps previously visited
divisors from interfering with the maximum principle.

#pagebreak()
= A model on the parabola

Set $d=ceil(2000/epsilon)$, $L=log m$.
For $0<=j<m$ put
$
 t_j=j/m, quad c_j=(t_j,t_j^2,0), quad
         Q_j (z)=(z-c_j) dot (z-c_j), quad z in CC^3 .
$
Use Hermitian norms. On the open set
$
   norm(z)<m^d, quad abs(Q_j (z))>m^(-1000 d m) quad
                    "for all" j                               quad (4)
$
use the cover $b_j^2=Q_j (z)$. Let $F>=0$ be
plurisubharmonic on this cover with $sum_b F(z,b)<=1$.

Write
$
    rho=m^(-160), quad R=m^(-140), quad
    z_*=(0,0,m^(-80)).
$
We will show, for every choice of roots,
$
             F(z_*,b)<=2^(-(1-epsilon/2)m).                  quad (5)
$
The margin in the exponent allows for the four extra
sites in (2).

Here are two elementary separation facts.

+ Every three planar sites have double triangle
  area at least $m^(-3)$ by the Vandermonde determinant.
+ At most three $abs(Q_j)$ can be at most $m^(-40)$
  anywhere. In the matrix on four sites with rows
  $(1,t_j,t_j^2,t_j^2+t_j^4)$, the last column can be
  replaced by $Q_j$ without changing the determinant.
  The original determinant has modulus equal to the
  product of the six gaps times the sum of the four
  parameters, at least $m^(-7)$. This follows by
  subtracting the third column and reducing the fourth
  power modulo the monic polynomial on the parameters.

#pagebreak()
= A level on a complex sphere

Keep a set $S$ of visited sites, $s=abs(S)$, with a
distinguished $k in S$. Write $sigma=Q_k (z)$. On the sphere with this value
fixed use
$
   abs(sigma)=rho (rho/R)^(s-1), \
   H(z)=sum_(j in.not S) log abs(Q_j (z))
       -frac(1,d) sum_(j in S without {k}) log abs(Q_j (z)).
$
Maintain
$
     abs(Q_j (z))>=rho quad (j in.not S), quad
                H(z)<=400 s L .                             quad (6)
$
Start with $S={0}$, $k=0$, $z=z_*$. Then $Q_j (z_*)$
lies between $m^(-2)$ and three for $j!=0$.
For $1<=j<=m/2$ it is below $1/3$, so $H(z_*)<=0$.

For $m-s>=epsilon m/4$, these conditions inside (4)
keep us in a compact subset of (4). In fact
$abs(Q_j)<=m^(d+1)$ throughout the closed ball on
this sphere, since $Q_j-Q_k$ is affine. A visited
label other than $k$ at the lower boundary in (4)
would give
$
            H >= (1000-160-2)m L >400s L .
$
The fixed $abs(sigma)$ is strictly above that boundary.

If $norm(z)>=m^d/2$, at most one label other than $k$
can have $abs(Q_j)<m^(d-6)$. Indeed two such differences
from $Q_k$ bound the first two coordinates by
$O(m^(d-3))$ by the triangle area bound. The equation
for $Q_k$ gives the same bound on the third. Hence in
that outer region
$
   H>=((m-s-1)(d-6)-160-2m)L>400s L
$
for large $m$. All these estimates allow equality in
the closed constraints.

#pagebreak()
= Reaching a fresh label

Define
$
  M_S (z)=max_(b " off " S) sum_(b " on " S) F(z,b).
$
This lies in $[0,1]$ and is plurisubharmonic on (4).
Locally the choices are holomorphic, and the finite
maximum of sums does not depend on the labeling.

Starting at (6), with $m-s>=epsilon m/4$, we can move
to a point of the same sphere, satisfying (6) with the
same $H$, with $M_S$ at least as large, and with
$
                      abs(Q_l)=rho quad (l in.not S).        quad (7)
$
Indeed keep the complex value
$
       product_(j in.not S) Q_j^d
          slash product_(j in S without {k}) Q_j
$
fixed. Its log modulus is $d H$. On the resulting
compact set in (6), maximize $M_S (z)+tau norm(z)^2$
for $tau>0$. Away from (7) there is a nonconstant
holomorphic disk in the set through the point. Strict
submean on that disk rules out a maximum. Let $tau$
decrease to zero and use compactness and upper
semicontinuity on the closed target set.

To see the disk assertion, the sphere is smooth since
$sigma!=0$. Use local coordinates in two variables.
There is at most one further holomorphic equation.
If it is nontrivial, take a line through the point
on which the zero is isolated. By Weierstrass
preparation in that direction we have a monic
polynomial with all roots tending to zero as the
other coordinate tends to zero, centering at the
point. Remove repeated factors over the field of
meromorphic germs. On a small punctured disk its
roots continue with finite permutation monodromy,
since the discriminant is nonzero there. After a
power substitution a root is single valued and
extends by boundedness. This gives the disk.

#pagebreak()
= Moving two distances

At a visit (7), use $w$ for the current point. There
is a holomorphic choice $z=z(u,v)$ near the closed
bidisk $abs(u),abs(v)<=R$, taking the original values
back to $w$, with
$
                  Q_k (z)=u, quad Q_l (z)=v .
$
Every other $Q_j$ either stays fixed or changes by
relative error at most $m^(-20)$ throughout. In
particular any other value with modulus at most
$m^(-40)$ stays fixed.

Here are the estimates. Put $a=norm(c_l-c_k)>=1/m$.
On subtracting the rows in the derivative of
$(Q_k,Q_l)$ we obtain twice a fixed vector of
length $a$. In real orthogonal coordinates along
this vector and perpendicular to it, write
$w-c_k=(x,y)$ with $y in CC^2$. Orient the axis
towards $c_l$. Then
$
             x=a/2+O(m rho), quad
             y dot y=sigma-x^2 .
$
Thus $norm(y)>=a/3$. The Hermitian area of the two
rows is $4a norm(y)$, while their operator norm is
$O(norm(y))$. There is a linear right inverse of
norm $O(m)$, uniformly even for large $w$.

If a third label $h$ has $abs(Q_h (w))<=m^(-40)$,
there is only one such extra label. Use the three
rows instead, prescribing $Q_h$ unchanged.
The two planar differences place the horizontal
coordinates of $w$ within $O(m^(-37))$ of the real
circumcenter, of norm $O(m^3)$. Its circumradius
is at least $1/(2m)$, so $abs(w_3)>=1/(3m)$ by
$Q_k (w)=sigma$. The third coordinate is also
$O(m^3)$. The three-row determinant has modulus
at least $8 abs(w_3)m^(-3)$ by subtraction.
Thus the inverse has norm $O(m^10)$.

#pagebreak()
= The annulus

In both cases the right inverse has norm at most
$m^12$. Solve for the increment by applying it to
the prescribed changes minus the common quadratic
remainder. This is a contraction on the ball of
radius $m^(-120)$ for $abs(u),abs(v)<2R$.
Holomorphic iteration gives the claimed choice.
In the other distances use the affine differences
from $Q_k$, giving absolute changes $O(m^(-120))$.
This proves the relative bound on the ones allowed
to change. These estimates and the preceding
compactness bounds keep all other distances in
(4), since any small one is fixed. We also stay
inside the spatial ball.

Set $v_0=Q_l (w)$ and choose $gamma^2=sigma v_0$.
Take
$
      u=gamma^2/zeta^2, quad v=zeta^2, quad
      frac(abs(gamma),sqrt(R))<=abs(zeta)<=sqrt(R).            quad (8)
$
The two distances have moduli between
$abs(sigma)rho/R$ and $R$, so (4) holds on (8).
For $zeta_0^2=v_0$ the model returns to $w$.
The logarithmic distances from $zeta_0$ to the boundary
circles in (8) are
$
    frac(1,2) log(R/rho), quad frac(1,2) log(R/abs(sigma)),
$
both at least $10 L$.

Choose maximizing signs at $w$ for $M_S$. Continue
$b_l$ as one of $plus.minus zeta$, and $b_k$ as
$plus.minus gamma/zeta$, summing both choices for
$k$. Each other root continues on the bidisk by
the relative estimate. Continuing the sum on $S$
gives a nonnegative subharmonic $f$ with
$f(zeta_0)=M_S (w)$. Opposite points project to
the same $z$ and
$
              f(zeta)+f(-zeta)<= M_(S union {l})(z).         quad (9)
$

#pagebreak()
= Both ends give the next step

For harmonic measure from $zeta_0$ in (8), the
density on either boundary relative to uniform
probability on that circle differs from its mass
by $O(m^(-10))$. Indeed in log coordinates write
$T$ for the strip width and $x$ for the distance
to that side. The Fourier coefficient at frequency
$j>=1$ has modulus
$
        frac(sinh(j (T-x)),sinh(j T))<=2 e^(-j x).
$
This follows by solving for a single boundary
mode with zero data on the opposite side. The
absolutely summable bounds give the assertion.
Thus by submean, nonnegativity and (9) we may
choose an exit with
$
     M_S (w)<=frac(1+O(m^(-10)),2) M_(S union {l})(z).
$
Here we can take the maximum of the right side
on the two circles. Only the sum of their harmonic
masses has been used.

Add $l$ to $S$. Of the two changing labels take
as distinguished the one of smaller modulus.
The new fixed distance has modulus
$abs(sigma)rho/R$ and the other modulus is $R$.
The remaining unvisited distances still pass (6)
since any close one was held fixed. The increase
in $H$ is at most
$
             160 L+140 L/d+O(m^(-19))<=400 L,
$
from removing the old term at $l$ and inserting
the new term at the larger modulus. Thus (6)
holds again.

Iterate until $m-s<epsilon m/4$, starting from
$s=1$. There are at least $(1-epsilon/4)m-1$
gains, and $M_S<=1$ at the end. Since the product
of the error factors is $1+o(1)$, this proves (5).

#pagebreak()
= Positions for the full system

Take a small fixed rational $delta>0$. Place the model
sites at $delta m^(-d)c_j$. Use four anchors in small
fixed open balls about
$
    e_1/4, quad e_2/4, quad e_3/4, quad
                         -(e_1+e_2+e_3)/4
$
in the standard real basis. If there are $n-m-4$
more sites, place them in a small fixed ball about
$-e_1/2$. These extra sites will always use their
positive branches near the origin. All the balls
can be chosen with closures inside the unit ball
and away from zero.

We may take rational positions of polynomial geometry.
Among the model sites no three are collinear and
no four lie on a circle, by page three. Add the
other sites successively, avoiding all previous
sites, lines through pairs and circles through
triples. On a cubic grid with $10 n^3$ points
per side each forbidden set excludes at most
$20 n^3$ points by slicing with coordinate planes,
choosing a nonconstant coordinate on each line
or circle. A mesh of $n^(-5)$ fits such grids
in all the fixed balls for large $n$.

Thus the positions have common denominator at most
$n^(d+9)$. Four distinct columns as on page one are
independent. With the infinity column this uses
noncollinearity. Without it a dependence would
require four coplanar sites there and the squared
norm affine on those sites, giving a circle.
A nonzero maximal minor has modulus at least
$n^(-8(d+9))$. Bounded column norms thus give
the stated margin with $A=10(d+9)$.

#pagebreak()
= Three free strengths

Map the model to
$
           X=delta m^(-d) z, quad X_*=delta m^(-d) z_* .
$
For this page number the anchors $1,...,4$.
Write $lambda_i (X)$ for the affine barycentric
coordinates in their tetrahedron. Choose
$R_i^2=(X-p_i) dot (X-p_i)$ with positive branch
at the origin. Put
$
                B_i (X)=lambda_i (X) R_i^3 .
$
The anchor field with these strengths vanishes at
$X$. With strengths held fixed, its spatial
derivative at $X$ is uniformly invertible for
small enough anchor balls and $delta$. Indeed
for the displayed central positions and $X=0$
it is
$
          frac(1,4) (I-u u^top), quad u=(1,1,1)^top ,
$
since the four barycentric coefficients are $1/4$.
All anchor distances and coefficients stay
bounded above and away from zero. Shrink the balls
and $delta$ once so that on $norm(X)<=2 delta$,
$
     A_i (X)=B_i (X) frac(B_4 (X_*),B_4 (X))
    quad "satisfies" quad
           abs(frac(A_i (X),B_i (X_*))-1)<1/4.
$
This common rescaling keeps the vanishing and
uniform invertibility. Branches at the extra sites
also exist on this ball with uniform bounds.

Let $N=ceil(n^C m^(C d m))$ for a large absolute
constant $C$. Round $N B_i (X_*)$ to the nearest
integer $q_i$ at each anchor and put
$
         a_i (X)=q_i+N(A_i (X)-B_i (X_*)).
$
Every other site uses $a_j=q_j=1$. We are in
the factor-two box, $a(X_*)=q$ and $a_4=q_4$.

#pagebreak()
= Realizing the cover

For every $z$ in (4), start at $X$ with the chosen
branches and with model roots $delta m^(-d)b_j$.
Put $h=m^(-1100 d m)$. The model squared distances
at $X$ have modulus greater than $h$. Their changes
on the closed ball of radius $h^4$ about $X$ are
$O(h^4)$, so every branch continues by a ratio
near one.

Divide the field by $N$. Relative to the four
anchor field with strengths $A_i (X)$, the errors
on this ball in field and spatial derivative are
at most
$
         O(n N^(-1) h^(-3/2)), quad O(n N^(-1) h^(-5/2))
$
including rounding. Both are $o(h^4)$ for large
enough $C$. The unrounded anchor field has
uniformly bounded second derivatives. Subtracting
the divided field multiplied by the inverse of
the unrounded anchor derivative at $X$ from the
spatial variable is therefore a contraction into
the interior of the ball. It gives a unique
nearby zero with invertible derivative.

The resulting simple lifts are distinct for
distinct model signs, even in case of equal
positions, by the continuation formula. They
vary holomorphically on the model cover by the
implicit function theorem and uniqueness. All
are at the same strengths for each $z$. At
$z_*$ the positive signs give a real zero by
conjugation and uniqueness, with positive
continued distances. Use this lift for $P$.

The log ratio is $log N+O(1)$, as required. In
particular choosing $m=n-4$ gives the scale on
page one.

#pagebreak()
= What the obstruction excludes

For a finite list of distinct simple lifts at
any one input, the budget of one holds also at
exceptional strengths. Continue the list on a
common small ball. The sum is plurisubharmonic.
On a generic line through the center use submean
on a small circle avoiding the algebraic
exception. Nonnegativity bounds this partial
sum by the full budget on that circle.

Pull back $U$ to the model by the simple lifts
on the preceding page. This gives a nonnegative
plurisubharmonic $F$ satisfying the sheet budget.
Only the three varying anchor strengths enter
the pullback. Applying (5) gives (3), and for
$m=n-4$ gives (2) for large $n$.

Thus even if the weight is chosen after seeing
the array and the particular physical root,
giving that root weight one requires a generic
budget at least $2^((1-epsilon)n)$ in these
examples. The same holds with just the three
varying strengths if the budget is required on
finite simple lists throughout that slice.

This is a limitation on the method. For $m=n-4$
the #core gives $n+O(1)$ actual isolated roots.
Indeed the four anchors have strengths comparable
to $N$, the other strengths are one, and any
fixed power of the polynomial inverse geometry
is eventually smaller than $N$.

The argument uses two simultaneous holomorphic
constraints to reach a target in three variables.
It gives no such lower bound on tests confined to
a single specified line of strengths or on tests
varying only the weak strengths as in the #gap.
It also leaves open estimates that exploit
cancellation between complex lifts.
