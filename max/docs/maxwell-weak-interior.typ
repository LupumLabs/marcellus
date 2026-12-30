#set document(title: "Counting Coulomb equilibria with a concentrated cloud of weak charges")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.85pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let gp = link("maxwell-grouped-poles.typ")[grouped moment theorem]
#let nl = link("maxwell-null-lines.typ")[null line argument]
#let sa = link("maxwell-shell-axes.typ")[shell theorem]
#let pm = link("maxwell-positive-moments.typ")[positive moment theorem]
#let pd = link("maxwell-positive-dispersion.typ")[positive count]
#let ap = link("maxwell-active-pivot.typ")[ordinary scale argument]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ee = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let gj = link("maxwell-green-jets.typ")[Green jet test]
#let ac = link("maxwell-active-shells.typ")[active contact estimates]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let card = math.op("card")
#let diam = math.op("diam")
#let Re = math.op("Re")
#let grad = math.nabla
#let dist = math.op("dist")
#let ii = math.upright("i")

= A concentrated cloud of weak charges

Place positive charges and much smaller
charges of either sign at real sites in
three dimensions. We give two conditions
under which the number of real Coulomb
equilibria off the sites is
$
                            exp(o(n))
$
as an upper bound, including singular
equilibria. Both allow a positive fraction
of the sites to lie in one ball of radius
$n^(-1)$ with all their charges arbitrarily
small, subject to a condition on the
directions between them.

In the first condition the number $m$ of
strong charges is $n^(o(1))$. The depth
needed for the weak charges is just above
a cubic in $m$ times a power of $log n$.
The second condition allows even a linear
number of strong charges, in tight groups.
It uses the geometry of the groups.

The proof is on paper. We center at a real
equilibrium, use the #sa to confine a complex
component and the #nl to control signs on
this component. The required line test is on
the potential of the strong charges throughout
a complex ball. Positivity at the real center
will suffice for it, without assumptions on
the leading harmonic terms.

#pagebreak()
= Two sufficient conditions

Fix $A>=1$. Take $n$ real sites $p_i$ in the
unit ball. Every four distinct columns among
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1)
$
must have least singular value at least $n^(-A)$.
Write $ell=log(n+2)$, normalize the nonzero
real strengths by $q_1=max_i abs(q_i)=1$,
and use a partition $S,W$ with
$
  1 in S, quad n^(-A)<=q_i<=1 quad(i in S), \
  D_i>=E>0 quad(i in W), quad D_i=-log abs(q_i).                       quad (1)
$
For every fixed $epsilon>0$ assume
$
 max_v card {i<j " in " W:
    dist([p_i-p_j],v)<=n^(-epsilon)}=o(n^2) .                 quad (2)
$
Here $v$ is a real axis and the distance is
the smaller Euclidean distance between unit
representatives, allowing both signs.

*Theorem.* The conclusion on page one holds
under either of these conditions as $n$ grows.

+ With $m=card S$, require
  $
             m=n^(o(1)), quad m^3 ell^4=o(E) .               quad (3)
  $
+ Fix $delta>0$. Partition $S$ into $b_0$
  nonempty groups $I$ satisfying
  $
   diam {p_i:i in I}<=n^(-delta) d_I , \
   d_I=min({1} union {norm(p_i-p_j):i in I,j in W}).
  $
  Require
  $
             b_0=n^(o(1)), quad b_0^3 ell^10=o(E) .           quad (4)
  $

#pagebreak()
= Reading the hypotheses

We count distinct real off-site solutions of
$
              sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0 .
$
A lower bound $n^(-o(1))$ means a common
bound with a nonnegative exponent tending
to zero. In (4) group sizes can vary freely.
No extra margin between different groups
is required. One can use a different length
scale for each group. Under (3) even this
diameter test is unnecessary.

The #pd can allow any ratios of positive
strengths but charges an exponent for a
large group of very weak sites close to a
solution relative to its strong neighbors.
Here such a group can be present. In (2)
even the directions need only avoid a
positive fraction concentrating to within
an inverse polynomial angle. We will only
use this for pairs in a small neighborhood
of the selected equilibrium.

Our proof works by contradiction on any
subsequence with at least $exp(c_0 n)$
equilibria, $c_0>0$ fixed. All thresholds,
such as the powers of $n$ for confining
a component, may depend on $c_0,A$.
The tolerances in (3), (4) leave room for
every fixed such power.

The underlying comparison in both cases
is the same. At the chosen real solution
$x$ take the scale
$
       R=min(1,min_(i in S) r_i), quad r_i=norm(x-p_i).
$
In the ball of radius $R/64$ we can continue
the potential of $S$ on its physical branches.
The lower bound $R>=n^(-C)$ and the much
smaller radius achieved on the component
will be important.

#pagebreak()
= A mark and three levels

In both cases $ell=o(E)$, so all real
solutions have norm at most two for large
$n$. Indeed on the ray at distance $t>=2$
the outward radial field of label one is at
least $(t-1)/(t+1)^3$. All terms of $S$ have
positive radial part, while the absolute
cost of $W$ is at most $n e^(-E)/(t-1)^2$.
Scale all sites and solutions down by two
for the proof. Increasing $A$ and decreasing
$delta$ if necessary leaves all hypotheses
in force. Thus $norm(x)<=1$, $r_i<=2$.

As in the #pa put
$
 b_i=p_i-p_1, quad u=z dot z, quad v_1=1, \
 G_i=v_i^2=1-2 b_i dot z+norm(b_i)^2 u!=0, \
 A_i=q_i (z-u b_i,z times b_i)/v_i^3, quad
                      H=sum_i A_i .
$
Products are bilinear and norms Hermitian.
Use the normalized polar curve, cut by two
fixed linear forms on $H$, with
$Omega={norm(H)<r}$ at a regular $1<r<2$.
The #pa gives on its closure
$
 norm(z)+max_i (abs(G_i)+norm(A_i))<=n^C, \
 -log abs(G_i)<=D_i+C ell, quad
              card {i:abs(G_i)<n^(-C)}<=3 .                 quad (5)
$
Use the sum $g$ of positive Green functions
with logarithmic poles of coefficient one,
one mark per equilibrium. At the mark for
$x$ we have $z=(x-p_1)/r_1^2$, $v_i=r_i/r_1$.
Thus $r_1>=n^(-C)$ and also $R>=n^(-C)$
by (1), (5).

#pagebreak()
= Fixed orders at the mark

With $c=c_0/8$ take regular levels
$
  e^((2j+1)c n)<F_j<2 e^((2j+1)c n), quad
             V_j={g>F_j}, quad j=0,1,2 .
$
Use Theorem 1 of the #gc at $F_2$.
All but $(1+F_2)n^C$ marks belong to
components with $z$ diameter at least
$n^(-C)$, by the coordinate area bound.
Choose such a mark, also discarding the
$exp(n^(5/6+o(1)))$ exceptions of page five
of the #pd from the #gj. The latter test
is for real charges of either sign.
Let $B_j$ denote the component of $V_j$
containing the chosen mark.

Write $x$ for its real position. Passing to
a subsequence, at every fixed integer $d>=1$
and fixed complex null vector $v$,
$
        sum_(i in S) frac(q_i,r_i)
          lr((v dot frac(p_i-x,r_i^2)))^d=n^(-omega(1)) .    quad (6)
$
Here and below this notation for smallness
bounds the modulus. We justify the use of
(5) of the #pd in the signed case.

The argument on pages five and six there
first gives all fixed orders of the field
smaller than every inverse power with at most
one label removed. Indeed the unweighted
claims (24), (25) of the #gj allow the nearest
label to be removed when the distance is
extremely small. We give the other details
next, since omitting a very close negative
charge requires care.

#pagebreak()
= Which charges to retain

Along a subsequence the nearest distance
either has an inverse polynomial lower
bound or is below every inverse power.
In the first case retain all labels. In the
second remove the nearest label $l$, which
must belong to $W$ by the bound for $R$.
The other distances have inverse polynomial
lower bounds by the site gaps.

If the Green test gives small unweighted
coefficients of the full field when we
remove $l$, argue as follows. At any fixed
order $j+1$ the coefficient along the real
unit direction $(x-p_l)/r_l$ from this label
has norm
$
                          (j+2) abs(q_l) r_l^(-j-3) .
$
The other labels cost at most a polynomial
at this order and so this expression has
a polynomial upper bound. Every order $j$
coefficient from $l$ is therefore at most
$r_l$ times a polynomial by scaling to unit
distance. This is smaller than every inverse
power. In all cases remove the rest of $W$
using (1) and $ell=o(E)$ at the remaining
distances. This proves the fixed order
assertion for the field of $S$ alone.
Restricting its potential to $x+t v$, the
order $d$ coefficient is the left side of
(6) times a fixed nonzero factor by binomial
expansion. This proves (6).

In particular $m>=3$. Indeed the real matrix
$
 M=sum_(i in S) frac(q_i (p_i-x)(p_i-x)^top,r_i^5)
$
has trace at least $1/8$. By (6) at $d=2$,
using $v=e_j+ii e_k$ for coordinate pairs,
its diagonal entries differ by $o(1)$ and
off-diagonal entries are $o(1)$. Thus it
has rank three.

#pagebreak()
= A scale from positive charges

For coordinates on the curve set
$
 Z=z+u(p_1-x), quad T=1+2 z dot (p_1-x)+u norm(p_1-x)^2, \
               M_a=norm((u,Z/a,T/a^2)).
$
Then $Z dot Z=u T$. We have $M_a>=c'>0$
for $0<a<=1$ by recovering $(u,z,1)$
with bounded coefficients. There is a real
harmonic function $h$ on $Omega$, continuous
on its closure, with
$
   h>=log M_R-o(ell), \
   h<=log abs(u)+C quad "if" u!=0, quad norm(Z/u)<=R .       quad (7)
$
This is the construction of (24), (25)
of the #ap. Here only the strong charges
enter the construction.

For details, fix $epsilon>0$ and put
$a=min(1,n^epsilon R)$. Take
$I={i in S:r_i<=2a}$ and apply the #pm to
$
                     y_i=frac(a(p_i-x),r_i^2)
$
for $i in I$, normalizing the positive charges
by their maximum in $I$. These lengths are
between $1/2$ and a polynomial. The required
even moment ratios tend to zero by (6) for
all sufficiently large fixed even orders.
Indeed for $a=1$ use the denominator lower
bound from label one. Otherwise use a label
at distance $R$, of strength at least $n^(-A)$.
The removed terms in the ratio to this
radial summand cost at most
$
             n^(1+A) norm(v)^d (2 n^epsilon)^(-d-1)
$
at order $d$. The common normalization cancels.

#pagebreak()
= Using the weights

Take the probability weights $w_i$ supplied
by that theorem on $I$. Put
$
             h=sum_(i in I) w_i log frac(abs(G_i),r_i^2) .
$
It is harmonic since the distance squares
are holomorphic and nonzero. Direct expansion
gives
$
       G_i/r_i^2=u-2 (Z/a) dot y_i+(T/a^2)norm(y_i)^2 .
$
The coefficients after division by $M_a$
have norm one and satisfy the null relation
in the #pm. For every fixed $eta>0$ the
weight where
$abs(G_i)/r_i^2<=n^(-eta) M_a$ is $o(1)$,
uniformly on the closure. The log loss on
this set per unit weight is $O(ell)$ by
(1), (5) on $I$. Elsewhere it is at most
$eta ell$. Let $eta$ decrease to zero to
obtain
$
                h>=log M_a-o(ell)
                     >=log M_R-2 epsilon log n-o(ell) .
$
Use a diagonal choice with $epsilon$ decreasing
sufficiently slowly to obtain the first part
of (7). For the second part, when $u!=0$
write
$
                    X=p_1+z/u=x+Z/u .
$
Then $G_i=u Q_i (X)$ with
$Q_i (X)=(X-p_i) dot (X-p_i)$. Since
$r_i>=R$ on the support, at $norm(X-x)<=R$
we have $abs(G_i)<=4 abs(u) r_i^2$. This
proves (7) with the same $h$. No signs
outside $S$ were used.

#pagebreak()
= Confinement and a neighbor

We claim that for some fixed $gamma>0$,
throughout $overline(B_1)$,
$
         u!=0, quad norm(X-x)<=R n^(-gamma) .               quad (8)
$
Apply the #sa to $B_0$ and paths in $B_1$
from the mark as far as $norm(X-x)<=R$.
Use ordinary coordinates centered at $x$
with scale $R$. Indeed (7) supplies (4)
there, since $e^(-h)<=n^(o(1))$ and
$
                  1/u=Q_1 (X), quad abs(u)>=1/9
$
on this part. Thus $u$ cannot vanish before
reaching radius $R$. A path reaching radius
$R n^(-gamma)$ for the exponent of that
theorem has inverse polynomial $z$ diameter
by the displayed bound and (5). Hence the
shell conclusion applies. Every selected
chord is in $W$ since its endpoints have
distance strictly less than $R$ from $x$.
This contradicts (2), proving (8) first
in the open component, then on its closure.

At the mark (7) of the #sa also gives,
for some fixed $sigma>0$, a pair with
$D=max(r_i,r_j)$ satisfying
$
                  D^2<=2 n^(-sigma)(R+D)D .
$
Indeed apply its pair calculation to all
of $B_1$ using (8) and the lower bound
on the diameter from $B_2$. This proves
$D<=4 R n^(-sigma)$ at large $n$, so in
particular a weak neighbor is present.
In the grouped case this gives for every
$i in I$ of each group
$
               d_I<=r_i+4 R n^(-sigma)<=2r_i .             quad (9)
$
We will compare diameters with these distances.

#pagebreak()
= The strong potential

Use
$
          V(X)=sum_(i in S) frac(q_i,sqrt(Q_i (X))),
          quad F_S=-grad_X V
$
on the complex ball of radius $R/8$ about
$x$, with positive roots at $x$. They are
defined there by proximity to $r_i$, since
$
            abs(Q_i (X)-r_i^2)<=2r_i R/8+R^2/64 .
$
On the smaller ball of radius $R/16$ all
fixed derivatives of $V$ are polynomially
bounded by Cauchy. In (8) use
$r'_1=sqrt(Q_1 (X))$, $r'_i=r'_1 v_i$.
These are the indicated branches for $i in S$
by continuity from the mark. We have
$
  cal(V)=sum_i frac(q_i,r'_i), quad
  cal(F)=sum_i frac(q_i (X-p_i),(r'_i)^3)=H_1/r'_1,
$
with $H_1$ the first block of $H$.
By the #gc, $norm(H)<=2 e^(-F_j)$ on
$overline(B_j)$. Thus $norm(cal(F))$ on
$overline(B_1)$ is at most $n^C e^(-F_1)$.

For any parameter $J_0$ with
$
         ell=o(J_0), quad J_0=o(E), quad 0<J_0<=n ,
$
we claim on this closure that
$
       abs(V(X)-V(x))<=e^(-8J_0), \
               abs(F_S dot F_S)<=e^(-8J_0) .                 quad (10)
$
The second product is bilinear. The proof
uses pages nineteen through twenty-four of the
#ac. We check the inputs next.

#pagebreak()
= The potential level and two contacts

First $cal(V)^2=u(sum_i q_i/v_i)^2$.
The oscillation of this last holomorphic
function on $overline(B_1)$ is at most
$exp(-n^3)$ by pages nineteen and twenty
of the #ac. Indeed the enclosing regular
field level can be taken between $e^(-2n^4)$
and $e^(-n^4)$, since $F_1$ dominates all
fixed powers. Its total $z$ length is at
most $exp(C n log n)$ there and the differential
costs at most $n^C norm(H)$ per unit length.
This applies without a bound on the largest
strength depth. Taking square roots costs
at most $3 exp(-n^3/2)$ by connectedness.
By (5), for $i in W$,
$
            abs(q_i/r'_i)<=n^C exp(-D_i/2) .
$
Thus discarding these terms at both ends
gives the first bound in (10).

For $i in W$ call the label active if
$
             norm(frac(q_i (X-p_i),(r'_i)^3))
                                      >=exp(-100 J_0) .
$
There cannot be two active labels at the
same point of $overline(B_1)$. Indeed the
tested contribution is the first block of
$A_i$ divided by $r'_1$. Hence activity gives
$norm(frac(q_i (z-u b_i),v_i^3))>=exp(-101 J_0)$
for large $n$.
Apply (16) of the #ee with $B_0$ below
$overline(B_1)$ and thresholds $101 J_0$.
They are $o(D_i)$ and are below $exp(c n/5)$.
The ratio of levels exceeds $exp(c n)$ and
the diameter condition holds by $B_2$.
This argument permits arbitrary signs in $W$.

#pagebreak()
= A single contact

If no label is active, $norm(F_S)<=e^(-99 J_0)$
by the full field bound. If just $i$ is
active put $d=X-p_i$, $a=q_i/(r'_i)^3$.
Then
$
  norm(F_S+a d)<=e^(-99 J_0), quad
             abs(d dot d)<=e^(-E/2) .
$
For the second estimate use activity and
$norm(d)<=3$ to bound $abs(r'_i)^3$ by
$3 e^(-E+100J_0)$. If $norm(d)>=e^(-10 J_0)$
then $abs(a)<=e^(11 J_0)$ by the polynomial
bound on $F_S$. Squaring bilinearly proves
the second estimate of (10) with $9J_0$ in
place of $8J_0$, using $J_0=o(E)$.

Otherwise move within the component to the
first sphere $norm(X-p_i)=e^(-10 J_0)$.
Such a path exists since $overline(B_1)$
is path connected and has inverse polynomial
$z$ diameter. In fact $z=frac(X-p_1,Q_1 (X))$
has polynomial derivative bound throughout
the ball of radius $R/16$ about $x$.
At the sphere no site is closer by the
polynomial gaps, so the preceding estimate
with slack applies regardless of the active
label there. Bringing it back to the initial
point costs at most $n^C e^(-10 J_0)$ by
the derivative bounds in ordinary positions.
This proves (10).

It remains possible for the complex vector
$F_S$ to be large with small bilinear square.
We will use the pair in (10) throughout.

#pagebreak()
= What the line test would give

Put $l=R/64$ and fix a sufficiently large
constant $C_1$ so that
$
               f(Y)=n^(-C_1) (V(x+l Y)-V(x))
$
has modulus at most one for $norm(Y)<4$.
This function is holomorphic and harmonic
by the inverse distance equations. Let $b$
be the absolute exponent from (1) of the #nl.
We will prove that for some
$
 K>=ell, quad K=n^(o(1)), quad K^3 ell=o(E),                 quad (11)
$
every $norm(Y)<=1$ and unit null direction
$v$ satisfy
$
           max_(abs(t)<=K^(-b)) abs(f(Y+t v))>=e^(-K) .     quad (12)
$
We first derive the contradiction from this.

Take
$
           J_0=sqrt(K^3 ell min(E,n)).
$
Then $K^3 ell=o(J_0)$ and the conditions
on page ten hold for large $n$. The data
$Y=(X-x)/l$ on $overline(B_1)$ now satisfy
(20) of the #nl with precision $J_0$ by
(8), (10), (11). Indeed $64 n^(-gamma)$ is
smaller than every fixed inverse power of
$K$, and $grad f=-n^(-C_1) l F_S$. For the
test roots use $r'_i$ and the polynomials
$Q_i (x+l Y)$, which have bounded degree and
size on the unit ball. The roots are nonzero.
At most three of their squared moduli can
be smaller than a sufficiently small fixed
inverse power of $n$, by (5) and the bounds
on $r'_1$.

#pagebreak()
= One launch gives the contradiction

Choose any launch in $B_2$ outside the balls
in (15) of the #ee for exit from $B_1$.
Such a launch exists by connectedness and the
diameter lower bound, since the sum of their
$z$ image radii is at most
$exp(-exp(c n/4))$. At this launch every
packet for the $v_i$ on exit from $B_1$ has
probability below $exp(-c n/2)$.

Take any matching packet for the $r'_i$ at the
launch, specifying open half-planes with boundary
through zero here and below. The sign consequence
on page sixteen of the #nl gives an exit list
of size
$
                        exp(O(sqrt(n) ell^(7/2)))
$
with combined probability at least
$
                        exp(-O(sqrt(n) ell^(5/2))) .
$
To pass back to $v_i=r'_i/r'_1$, a general
half-plane for $r'_i$ would leave no room
for a rotation. Use the angular sectors in
the proof of that consequence. By pages
three through five of the #dp, each output
packet before the last conversion has angular
radius $pi/5$ per root with up to three
exceptions. Record also the argument of
$r'_1$ to within $pi/8$, and record the
unrestricted roots individually to the same
accuracy. This costs a bounded factor and
the quotient directions now fit in open
half-planes through zero. The probability
bounds contradict each other for large $n$.

Only (12) remains. The rest of the proof
will use just the positions and the strong
part of the charge list.

#pagebreak()
= A rational function for the line

Fix $Y,v$ as in (12), and here let $X=x+l Y$.
For $i in S$ define
$
     a_i=frac(l v dot (p_i-X),Q_i (X)), quad
               c_i=frac(q_i,sqrt(Q_i (X))) .
$
By the radius comparison on page ten,
$
   abs(a_i)<=1/16, quad Re c_i>=n^(-C), quad abs(c_i)<=n^C .
                                                               quad (13)
$
Use the branch from the real center. For
$j>=1$ put
$
 M_j=sum_(i in S) c_i a_i^j, quad
   [t^j] f(Y+t v)=n^(-C_1) 2^(-j) binom(2j,j) M_j .
$
Indeed the squared distance is linear in $t$
by the null condition. Thus failure of (12)
gives
$
             abs(M_j)<=n^(C_1) K^(b j) exp(-K) .            quad (14)
$
Use $binom(2j,j)>=2^j$.

On the complex plane take
$
   T(z)=sum_(i in S) c_i lr((frac(1,z-a_i)-frac(1,z)))
               = sum_(j>=1) M_j z^(-j-1)                    quad (15)
$
where the series holds outside the largest
pole modulus. Any circle avoiding the poles,
enclosing at least one $a_i$ and excluding
zero, has
$
              abs(frac(1,2 pi ii) integral T(z) dif z)
                                                >=n^(-C) .   quad (16)
$
The integral is around that circle. Indeed
all the included residues have positive real
parts as in (13), also when several slopes
coincide.

#pagebreak()
= The number of strong terms

Let $A_*=max_(i in S) abs(a_i)$ and take
a maximizing $a_*$. We have $A_*>=n^(-C)$.
Indeed the differences of any three sites of
$S$ from the first of those three give two
real columns of least singular value at least
$n^(-C)$ by the margin with infinity. To
see this subtract suitable multiples of the
first and infinity columns to retain just
the two spatial differences. The coefficients
on the other two columns have not changed.
The real and imaginary parts of $v$ are
orthogonal of norm $1/sqrt(2)$. The projection
onto their span is therefore large on at
least one difference. In detail the span of
the two differences meets this plane in a
unit vector with combination coefficients
bounded by $n^C$. Since $l>=n^(-C)$, subtract
the numerators defining $a_i$ and use the
upper bounds for $abs(Q_i (X))$.

In case (3) take
$
                              K=C_2 m ell .
$
This satisfies (11). Use (14) for $1<=j<=m$.
With sufficiently large fixed $C_2$, this
makes all of these $abs(M_j)$ at most
$exp(-C_2 m ell/2)$, since $log K=o(ell)$.
Multiply (15) by
$
                    D(z)=z product_(i in S) (z-a_i) .
$
The polynomial $D T$ has coefficients at
most $2^m exp(-C_2 m ell/2)$ in modulus by
taking the polynomial part at infinity.
Only the indicated moments are needed even
if $D$ includes repeated factors.

#pagebreak()
= A circle around an extreme slope

In (3) take the circle centered at $a_*$
with radius between $A_(*)/4$ and $A_(*)/2$
at distance at least $A_* /(20m)$ from all
$a_i$, by deleting intervals of radii.
On this circle
$
            abs(D(z))>=exp(-C m ell), quad abs(z)<1 .
$
Thus the polynomial bound gives a contradiction
to (16) for $C_2$ large. This proves (12) in
the first case.

In case (4), we need the stronger bound
$
                          A_*>=n^(-o(1))                     quad (17)
$
uniformly in $Y,v$. Use page seven with any
fixed $epsilon>0$, $a=min(1,n^epsilon R)$
and the same positions $y_i$ on the restricted
list at that scale. Then
$
 v dot y_i-frac(v dot (X-x),a) norm(y_i)^2
          =frac(a,Q_i (x)) v dot (p_i-X)
          =frac(a Q_i (X),l r_i^2) a_i .                    quad (18)
$
The left side as a function of $y_i$ is a
form in the #pm up to normalization.
Indeed its constant is zero, the vector
coefficient is null and the coefficient norm
before normalization is bounded above and
below by positive absolute constants.

#pagebreak()
= Applying the grouped moment bound

By (2) of the #pm, for large $n$ some label
in the restricted list makes the left side of
(18) at least $c' n^(-epsilon)$ in modulus.
This holds for every such choice of the form,
since the estimate there uses a supremum.
The right side is at most $C n^epsilon A_*$
by the definition of $a$ and the distance
comparison. Since $epsilon>0$ is arbitrary
this proves (17).

In each group of (4) the $a_i$ have diameter
at most $C n^(-delta)$. Indeed the derivative
of the projected slope in the real site
coordinate is bounded by $C l/r_i^2$ out
to distance $r_i/8$ from site $i$, using
the quotient rule. Apply (9) and $l<=r_i$.

Now take
$
                           K=C_3 b_0 ell^3 .
$
Condition (11) follows from (4). Use (2) of
the #gp with $R$ there equal to $A_*$, taking
for example exponent $delta/2$ for the group
diameters. This gives some order
$
          1<=j<=d=ceil(C_4 b_0 ell^2)
$
at which $abs(M_j)>=exp(-d) min(1,4 A_*)^d$.
In particular its negative log is at most
$d(1+o(ell))$. If (12) fails, (14) gives
$abs(M_j)<=exp(-K/2)$ for every $1<=j<=d$
since $log K=o(ell)$. This contradicts the
lower bound, completing the proof.

#pagebreak()
= Examples with small derivatives

We give examples for both cases in which the
cloud is present at an actual equilibrium.
Even the first many derivatives can vanish
there. Take
$
 k=ceil(exp(sqrt(ell))), quad b_0=k^8, quad E=k^25 .
$
For (3) use $m=b_0$ and for (4) use
$m=floor(n/2)$. Take $m$ strong sites on
the sphere of radius $1/2$ about zero in
$b_0$ groups of sizes differing by at most
one. We specify them below. Put $N=n-m$
and use the following $N$ weak sites,
$
            p(t)=frac((t,t^2,t^3),20 n), quad
              t=1+j/N, quad 1<=j<=N .
$
All lie within distance $1/n$ of zero, at
least $1/(20n)$ away. None is a strong site.
The first two chord coordinates have ratio
of second to first $t+t'$. The normalized
chord has first coordinate bounded away
from zero up to sign, since the third to
first ratio is $t^2+t t'+(t')^2$. Thus
each cap in (2) contains at most
$O(N+N^2 n^(-epsilon))$ pairs.

We will take all strong charges comparable
to one after normalization, with weak charges
of arbitrary signs and depths at least $E$.
At zero we can arrange that the field vanish
through order $k-1$. Alternatively the origin
can be a simple equilibrium with arbitrarily
small nonzero Jacobian, with orders two
through $k-1$ still vanishing. The construction
only specifies one equilibrium. It makes
no assertion of a large lower bound on the
number of equilibria.

#pagebreak()
= Choosing directions on the sphere

Use the vector $Y(a)$ of an orthonormal real
basis of spherical harmonics of orders zero
through $k$ on the unit sphere, for uniform
probability, starting with the constant one.
Here $Y$ denotes this vector only. Its
dimension is $d=(k+1)^2$ and
$
                         norm(Y(a))^2=d
$
by rotation invariance and integration.
Choose $b_0$ independent uniform directions
$a_j$. With probability tending to one,
$
 norm(frac(1,b_0) sum_j Y(a_j) Y(a_j)^top-I)
                                           <=frac(1,20 sqrt(d)) .
$
Indeed the expected squared Frobenius error
is at most $d^2/b_0$ by independence and the
second moment identity. Apply Markov since
$d^3/b_0$ tends to zero.

For the sites of group $j$ choose independent
directions in the spherical cap of Euclidean
radius $n^(-3)$ at $a_j$, with conditional
uniform law. For a strong site $p_i=b_i'/2$
write $Y_i=Y(b_i')$. Give each group mass
$1/b_0$ split equally within it, denoting
these preliminary weights by $w_i$. Thus
$w_i$ are comparable to $1/m$. The matrix
$
                     G=sum_(i in S) w_i Y_i Y_i^top
$
satisfies $norm(G-I)<=1/(10 sqrt(d))$ in
operator norm on the good event. Indeed on
great circles the basis functions are
trigonometric polynomials of degree at most
$k$ bounded by $sqrt(d)$. Their derivatives
are bounded by $C k^2 sqrt(d)$ by bounding
each Fourier coefficient. The change in
the matrix is at most a polynomial in $k$
times $n^(-3)$.

#pagebreak()
= Margins in the examples

We can also require the full four-column
condition with a fixed exponent. In any list
of up to four sites use first the weak sites
on the moment curve. They have affinely
independent spatial positions with inverse
polynomial volume for their affine simplex
by the Vandermonde determinant. For two
or three sites use just the first one or
two coordinates respectively. Indeed the
parameter gaps are at least $1/N$ and the
spatial scale is $1/(20n)$.

Now add any strong sites in the list one
by one. Given the group centers and earlier
choices, the probability of distance at most
$n^(-20)$ to any fixed affine plane is at most
$C n^6 n^(-20)$ by the cap density bound.
For the unconditional uniform sphere the
coordinate normal to a plane has bounded
density. Use a plane through the earlier
sites, which number at most three, if any.
A union bound over $O(n^4)$ lists proves
the desired polynomial lower bound on all
the successive distances, simultaneously
with the matrix event on page twenty.

Thus the first four rows of four finite columns
have absolute determinant at least $n^(-C)$
by base times height. For three finite columns
and infinity use the triangle area and expand
along infinity, choosing a spatial projection
retaining a constant fraction of that area.
The bounded column norms give the singular
value bounds. The group diameter condition
holds for example with $delta=2$ since the
distances between the strong and weak lists
are bounded below by a positive constant.

#pagebreak()
= Canceling many moments

Write $Y_j$ for the block of order $j$ in
the basis on page twenty. A unit charge at
position $r a$, $norm(a)=1$, contributes to
the potential on a unit direction $u$ at
Taylor order $j$ around zero the coefficient
$
                  frac(Y_j (a) dot Y_j (u),(2j+1) r^(j+1)).
$
To recall the formula, at radius one the
coefficient is a spherical harmonic of order
$j$ invariant under rotations fixing $a$,
and has value one at $u=a$ by the geometric
series. There is only one such normalized
harmonic. In coordinates along the axis write
the invariant homogeneous form in the powers
of the axial coordinate and the transverse
radius squared. The Laplace equation fixes the
successive coefficients from the first.
The basis sum has the same invariance, with
value $2j+1$ on the diagonal by integration.
The dimension $2j+1$ follows also by specifying
a form and its normal derivative on a plane,
of degrees $j$ and $j-1$, and using the Laplace
equation for the remaining coefficients.

Before normalization choose any nonzero
weak charges of either sign with modulus at
most $exp(-2E)$. To cancel all orders one
through $k$, solve for strong weights with
$
    sum_(i in S) q_i Y_i=b, quad
    b_j=-sum_(i in W) q_i (2 r_i)^(-j-1) Y_j (p_i/r_i)
                                             quad (1<=j<=k)
$
where now $r_i=norm(p_i)$, $b_j$ is a block,
and the constant block of $b$ is one.
Thus $norm(b-e_0)<=e^(-E)$ for large $n$,
where $e_0$ is the first coordinate vector.
Indeed $k log n=o(E)$.

#pagebreak()
= Positive weights and the scope of the count

Use the exact solution
$
                 q_i=w_i Y_i^top G^(-1) b quad(i in S) .
$
By the matrix bound,
$norm(G^(-1) b-e_0)<=1/(2 sqrt(d))$ at large
$n$. Since $Y_i^top e_0=1$ and $norm(Y_i)=sqrt(d)$,
all these weights lie between $w_i/2$ and
$3w_i/2$. The cancellation gives the vanishing
orders on page nineteen by differentiation.
For the alternative with a simple equilibrium,
change just the degree two target by an
arbitrarily small nonzero multiple of the
coefficient vector of
$
                       u_1^2+u_2^2-2u_3^2 .
$
This is harmonic with invertible Hessian.
The same weight bounds apply with a sufficiently
small change.

After common normalization the strong weights
are positive and comparable to one, while
the weak depths are at least $E$ since the
normalizing factor is $O(n)$. The choices on
page nineteen give the little-oh comparisons
in (3) or (4) as appropriate. The example
therefore has the desired small derivatives
at zero with an entire weak cloud nearby.
It uses no lower bound on the weak strengths.

Our proof still requires the direction
condition (2) in order to confine the complex
motion. It also uses the interval in strength
between the groups in (1). When a large
fraction of the weak chords approach one
axis at inverse polynomial angles, or many
strengths fill that interval, we have no
general count of this kind here.
