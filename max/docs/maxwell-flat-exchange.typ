#set document(title: "Sign exchange in a flat Coulomb field")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let de = link("maxwell-disk-exchange.typ")[disk exchange construction]
#let sc = link("maxwell-signed-centers.typ")[signed moment example]
#let mp = link("maxwell-marker-promotion.typ")[promotion theorem]
#let cj = link("maxwell-contact-jets.typ")[contact jet tests]
#let po = link("maxwell-pair-omission.typ")[pair omission theorem]
#let card = math.op("card")
#let ii = math.upright("i")
#let jac = math.mat(($tau$, $-3$, $0$), ($-3$, $-2tau$, $0$), ($0$, $0$, $tau$))
#let diag = math.op("diag")
#let TT = math.bb("T")
#let DD = math.bb("D")

= Exchange in a flat field

Can small field and potential error keep
the distance signs concentrated? We start
an analytic disk at a regular equilibrium
of signed Coulomb charges. Every open
half-plane packet of the distance-ratio roots
has probability at most
$
                         2^(-(1-epsilon)n)
$
at exit. Nevertheless the field, potential
error and all their derivatives through a
small linear order are bounded throughout
the disk by $exp(-b n log n)$, for any
prescribed fixed $b>0$.

On the same array the static tests of the
#mp allow a complete graph on the weak
labels at the potential of this equilibrium.
One can even reach the required distances
on paths with the same derivative bounds
as on the disk. A smaller field level of
the form $exp(-C n log n)$ already prevents
this access from the marked equilibrium.

We combine the #de and the #sc. These
are paper examples. The disk does not
impose the exact polar rows. The example
does not give a large count of equilibria.

#pagebreak()
= Variables

Take real sites $p_l$ in the unit ball in
three dimensions, with nonzero real charges
$0<abs(q_l)<=abs(q_1)=1$. Use bilinear
products and Hermitian norms. In physical
coordinates $X in CC^3$ take
$
 T_l=(X-p_l) dot (X-p_l)=r_l^2!=0, \
 V=sum_l q_l/r_l, quad
             F=sum_l q_l frac(X-p_l,r_l^3).
$
At a real start use all positive roots.
Pass to the coordinates of the #mp by
$
 z=frac(X-p_1,T_1), quad u=z dot z, quad
        v_l=r_l/r_1, quad G_l=v_l^2=T_l/T_1 .
$
With $b_l=p_l-p_1$ set
$
 C_l=(z-u b_l,z times b_l), quad
 H=sum_l q_l C_l/v_l^3, quad
                    cal(B)=u lr((sum_l q_l/v_l))^2.
$
Thus
$
  H=r_1 (F,-(X-p_1) times F), quad
                         cal(B)=V^2 .                        quad (1)
$
These identities hold also for a sublist,
keeping the anchor fixed.

Write $D_l=-log abs(q_l)$, $s_l=-log abs(G_l)$.
For a real start at zero put $w=V(0)^2$.
Throughout, derivatives are ordinary partial
derivatives in the three ambient variables
with the local choices of signs. In particular
we do not take derivatives in the parameter
of a disk.

#pagebreak()
= A disk and a regular start

Fix $0<epsilon<1/2$ and $b>0$.
For all large $n$ we construct such arrays
with $F(0)=0$ and $D F(0)$ invertible.
Each four distinct columns among
$
                     (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$,
using the zero middle block at infinity.
We have a partition $S,W$ with
$
 card W>=(1-epsilon/2)n, quad
     D_l<=C " on " S, quad n^2<=D_l<=n^3 " on " W .
$
All constants can depend on $epsilon,b$
but are independent of $n$.

There is a polynomial disk $X$ centered at
zero on the full graph, meaning its roots
are holomorphic and nonzero on a neighborhood
of $overline(DD)$ with positive start. For
every packet $Pi$ of open half-planes through
zero, with $mu$ normalized arclength on $TT$,
$
      mu {zeta in TT : (v_l (zeta))_l in Pi}
                                <=2^(-(1-epsilon)n).          quad (2)
$
At every point of the closed disk the
moduli $abs(G_l)$ lie in $[n^(-C n),n^C]$.
At most three are below $n^(-C)$ at any
one point. For some fixed $gamma>0$ the
following bound holds throughout,
$
 max_(abs(alpha)<=gamma n)
 norm(partial^alpha (V,F,H,cal(B)-w))
                              <=n^(-b n) .                   quad (3)
$
One can use either $X$ or $z$ for (3).

#pagebreak()
= All pairs at one potential

Fix any $2/3<beta<1$, $5beta/6<rho<beta$,
and write $T=n^beta$, $R=n^rho$. For
large $n$ the partition above is precisely
the one at $10T$. The following assertions
hold on the same array.

+ Every pair in $W$ passes the #cj at $w$,
  with a pair point needing no third label.
  It also passes using each of the other
  weak labels in turn as an exact third
  contact. In this case use the triple
  alternative with $d=T$ in that paper.
+ From zero one can reach all these contacts
  to precision $e^(-2T)$ in $G_l$ by paths
  on the full graph satisfying (3). More
  precisely at the endpoint $s_l=2T$ on
  the chosen pair or triple. Thus on that
  set $D_l-3s_l/2>=R$. Throughout the paths
  there are at most $C n^(2/3)$ switches
  on $S$ in the order of the #po.
+ For a sufficiently large fixed $C$, no
  path from zero on the full graph with
  $norm(H)<=n^(-C n)$ can reach even one
  weak distance with $s_l>=T$.

All contact assertions allow sufficiently
large constants in the tests. Only the
path assertion involving (3) relaxes the
field and potential precision in the #mp.
There is no relaxation of the static tests.

#pagebreak()
= The two lists

Put $delta=epsilon/4$ and use an odd
$h=delta n+O(1)$, $m=n-h$. For the $h$
strong labels use the nodes of the #sc
$
 t_j=frac(3+cos(pi j/(h-1)),2), quad 0<=j<h, \
 a(t)=2(t,t^2,0), quad p(t)=frac(a(t),norm(a(t))^2), \
 d(t)=norm(p(t)), quad p_j=p(t_j) .
$
Use local indices on each list until the
choice of anchor. We have
$1/10<=d(t_j)<=1/2$.

For the $m$ weak labels use page eleven
of the #de with this $delta$, putting
$
 d=ceil(1000/delta), quad t_l=l/m, quad
               c_l=(t_l,t_l^2,0), quad 0<=l<m, \
 y_*=(0,0,m^(-80)), quad Q_l (y)=(y-c_l) dot (y-c_l).
$
Write $O=diag(1,-1,1)$. For a sufficiently
large fixed integer $P>d+10$ use
$
 lambda=m^(-P), quad p_l=lambda O(c_l-y_*), \
                 X=lambda O(y-y_*).
$
The weak distance squares are $lambda^2 Q_l$.
We will use the whole domain
$
 cal(U)={norm(y)<m^d, quad
              abs(Q_l (y))>m^(-1000d m) " for all weak " l}. quad (4)
$
On this domain $norm(X)<=2 m^(d-P)$.

#pagebreak()
= Margins across the lists

The strong list alone, including infinity,
has the asserted polynomial margins by
page three of the #sc. For the weak list
use page thirteen of the #de before
scaling. Translation and scaling in the
plane construction preserve the lower
bounds up to polynomial factors. Indeed
a similarity of real space acts on the
lifted columns by a matrix with polynomial
norm and inverse norm here, and preserves
the line of the infinity column.

Three strong sites have projected double
area at least an inverse polynomial, as
do three weak sites. This follows also
by using the infinity column. Thus for
three sites of one list and one of the
other use the volume with height
$lambda m^(-80)$. For a mixed triple and
infinity use the area with this height
and a same-list base.

For two of each, the strong coordinates
in the plane are
$
      frac(1,2t(1+t^2)), quad frac(1,2(1+t^2)).
$
Both decrease with $t$ with derivative
moduli bounded below on $[1,2]$. The weak
differences have opposite component signs
by the reflection $O$. The planar cross
product of the two chords therefore has
modulus at least an inverse polynomial,
using the first weak and second strong
components and the parameter gaps.
Multiplication by the height gives the
volume determinant. All column norms are
bounded, proving the claim.

#pagebreak()
= A flat background

On the strong list start with charges
$
                    d(t_j) mu_j
$
where $mu_j=(-1)^j$ with each endpoint
halved. On a fixed complex ball about
zero the positive branches give a
holomorphic potential of norm at most
$C n$. Its Taylor series vanishes through
degree $k_0-1$, $k_0=(h-1)/2$. Indeed at
$x=0$ the inverted site is $a(t_j)$, so
the degree $k$ coefficient uses a polynomial
in $t_j$ of degree at most $2k$ against
$mu_j$, killed for $2k<h-1$ by page four
of the #sc.

Set
$
            B=b+10, quad eta=n^(-B n).
$
Choose $P$ large enough that on the ball
$norm(X)<=10 m^(d-P)$ the initial strong
potential and field have norms at most
$eta^3$. This uses only the fixed ball
bound and $k_0>=delta n/3$ for large $n$.
For instance take
$
                          P>d+100 B/delta .
$
Cauchy estimates give a bound
$n^C (C' m^(d-P))^(k_0-1)$ also for the
field. At the origin the field and its
derivative are exactly zero. We next
introduce an invertible leading derivative
on the scale $eta$.

#pagebreak()
= Three corrections

Choose three strong nodes with mutual gaps
bounded below by a constant, for example
those at the two ends and the midpoint.
Solve for real $u_j$ supported on these
nodes with
$
    m_1=m_2=0, quad m_3=1, quad
                         m_k=sum_j u_j t_j^k .
$
The matrix is Vandermonde times the
diagonal of the positive nodes. Thus
the solution is bounded, and $m_4=tau$
is the sum of the three nodes by reducing
the fourth power.

Add $eta d(t_j)u_j$ to the strong charges.
The resulting strong field vanishes at
zero because $sum_j u_j a(t_j)=0$.
Its derivative there is
$
 eta sum_j u_j (norm(a(t_j))^2 I-3a(t_j)a(t_j)^"T")
         =4 eta jac.            quad (5)
$
The determinant of the upper block of
the displayed matrix before scaling is
$-2 tau^2-9$. Thus its least singular
value is bounded below. The added
potential, field and their derivatives
through any fixed order on a smaller
fixed ball are bounded by $C eta$.

We still have to impose the exact field
equation for the whole array. In particular
the weak sites lie in a different plane.
We arrange for them to balance normally
before a final correction within the
strong plane.

#pagebreak()
= Restoring the weak charges

Before the final normalization put
$
    q_l=n^(-2n^2) quad (1<=l<m), \
        q_0=-n^(-2n^2) norm(p_0)^3 sum_(l=1)^(m-1) norm(p_l)^(-3)
$
on the weak list. Then every modulus is
between $n^(-2n^2) n^(-C)$ and $n^(-2n^2)n^C$,
and the vertical component of the weak
field at zero vanishes by the common
height. Its first two components and
the full derivative are bounded by
$n^(-2n^2)n^C$ by the site formulas.

For two of the chosen strong nodes,
the vectors $a(t_j)$ in their plane are
independent with bounded inverse. Adjust
the corresponding charges by at most
$n^(-2n^2)n^C$ to cancel these two field
components. Finally divide by the maximum
absolute charge and use any maximizing
label as one. All strong magnitudes are
bounded above and below by positive
constants before and after normalization.
This proves the depth claims, the field
equation and
$
      c eta<=sigma_"min"(D F(0))<=norm(D F(0))<=C eta        quad (6)
$
by (5). In (6) the norm of the derivative
is the operator norm. On
$norm(X)<=10 m^(d-P)$ the strong field
and potential are bounded by $C eta$,
using the final corrections as well.

#pagebreak()
= Flatness on the entire model

On (4) use the strong branches from the
fixed ball, and allow *all* weak choices.
We prove (3) everywhere on this cover.

The strong potential and field are bounded
by $C eta$ on balls in $X$ of radius
$m^(d-P)$ around all the relevant positions.
The anchor square $T_1$ is bounded above
and away from zero. The changes between
$X$ and $z$ are rational with uniformly
bounded derivatives on fixed neighborhoods
of these positions. We therefore have the
same estimates in balls of a fixed constant
times that radius in $z$, using also (1).

For the weak terms every square at the
center has modulus at least $n^(-C_0 n)$
by (4). Its derivatives in either system
of positions are bounded. On balls of
radius $n^(-C_2 n)$ for $C_2$ sufficiently
large the corresponding roots continue,
with each square changing by less than
half its starting modulus. On these balls
the weak field and potential, also in
(1), are bounded by
$
                          n^(-2n^2+C_3 n) .
$
The constants in these bounds absorb the
fixed power $P$. No lower bound on the
distance to the boundary of (4) is needed,
since the continuation is local.

For the strong list, derivatives of
order $k$ thus cost at most
$C eta k! n^(C_4 k)$ by Cauchy. For the
weak list the cost per derivative in this
argument is much larger. We specify the
depth needed for the stated order next.

#pagebreak()
= Derivatives and the disk

The weak derivative estimate is
$
                 k! n^(-2n^2+C_3 n+C_5 n k) .
$
Thus for all $k<=gamma n$ both estimates
are at most $n^(-(b+3)n)$ on choosing
$gamma>0$ sufficiently small. The same
holds before adding the two lists. The
product rule for the square of the
potential costs a factor at most $2^k$.
Since $abs(w)<=C eta^2$ this proves (3).
The pointwise bounds for $G_l$ follow
from (4) and the anchor bounds. At most
three small squares can occur at once
by the four-column margin, or directly
by the determinant on page eleven of the
#de before scaling.

On the domain (4) apply the transfer
on page four of the #de with the rational
functions
$
                 frac(lambda^2 Q_l (y),T_1 (X(y)))
                               quad(l " weak").
$
They have fixed degree with neither
numerator nor denominator vanishing on
the closure. The cover by their square
roots is holomorphically isomorphic to
the one on page eleven there, using the
strong branch $r_1$ and dividing the roots
of $Q_l$ by $r_1/lambda$. Therefore the
plurisubharmonic estimate (4) on that page
holds with $2^(-(1-delta)m)$ also here.

#pagebreak()
= The packet bound

Use the positive lift at $y_*$. This
gives a single disk with polynomial
$y$ and hence polynomial $X$, with
$
      mu {zeta in TT : (v_l (zeta))_(l in W) in Pi_W}
                         <=C m^C 2^(-(1-delta)m)
$
simultaneously for all weak packets.
The strong choices are holomorphic on
the whole model, so the roots on this
disk have the desired starting signs.
Intersecting with any strong packet
preserves the bound. Since
$
             (1-delta)m=(1-delta)^2 n+O(1),
                  quad (1-delta)^2>1-epsilon ,
$
we obtain (2).

In particular even an arbitrary list
depending on the *entire disk*, of size
$exp(o(n))$, costs at most
$2^(-(1-epsilon)n+o(n))$ in exit probability.
This is a bound on the largest packet
mass. There need not be lower bounds on
the probabilities of individual words.

For comparison, if only order zero or
any fixed derivative order $k$ is desired
in (3), one may use $n^(-C_6 n)$ instead
of $n^(-2n^2)$ on page nine, with a
sufficiently large constant after $k$
and the site powers. The errors in (6)
are still negligible and the derivative
cost on this page and the preceding one
is absorbed. The weak strength depths
then have order $n log n$.

#pagebreak()
= Exact pair and triple points

Use the unscaled planar parabola of page
five. For two weak indices $i,j$ take
$
       y_2=frac(c_i+c_j,2)+frac(ii norm(c_i-c_j),2)e_3 .
$
We have $Q_i=Q_j=0$ and
$
     Q_l=(t_l-t_i)(t_l-t_j)
                  (1+(t_l+t_i)(t_l+t_j))
$
for all weak labels, directly by expanding
$(c_l-c_i) dot (c_l-c_j)$. Thus all
other weak squares have modulus at least
$m^(-2)$.

For a triple of weak sites take the
circumcenter in their plane and add
$ii$ times the circumradius along the
third coordinate. This $y_3$ satisfies
the three contact equations. Its norm
is at most $C m^3$ by the determinant
of the two planar differences, an
absolute Vandermonde at least $m^(-3)$.
All other weak squares have modulus at
least $m^(-C)$ by the four-site determinant
on page eleven of the #de.

At each point map back by the affine
relation on page five and then use $z$
from page two. The strong branches still
come from the fixed ball. Outside the
specified contact set $I$ the squares
$G_l$ have modulus at least $n^(-C)$.
These are exact contacts, where only the
exterior field is evaluated. They need
not belong to (4).

#pagebreak()
= The field and potential fits

At the exact contacts take $E=S$ for
the #cj. The strong bounds, including
those for $w$, give
$
              norm(H_E)+abs(cal(B)_E-w)<=C eta .            quad (7)
$
For a pair point the third depth of those
tests is $O(log n)$ in absolute value,
and for a triple take the pair position
also at the triple point so that the
truncated third depth is $T$. Since
$D_k>=n^2$ on $W$ the extra depth test
on the third label holds. The clearance
and errors satisfy (5), (6) there, even
with zero coefficient in the column
fit at the third label.

The sign test has the required margin.
For every strong label, $v_l$ divided
by its initial value is near one, with
angle of modulus below $1/100$. In the
convention $0<=arg G_l<2pi$ its sign
therefore changes between consecutive
labels only when their arguments are on
opposite sides of $pi$. More precisely
the sign is positive for $arg G_l<pi$
and negative for $arg G_l>=pi$ in this
range. The angular crossing bound on
page nine of the #po gives at most
$C n^(2/3)$ switches on $S$, also along
every path to be used below.

We next check the high order conditions,
which involve changes of variables that
can be singular in poorly separated
configurations.

#pagebreak()
= Small entries in all the matrices

At each contact use any of the maximizing
charts and row selections on pages three
and four of the #cj. The local inverses
have polynomial bounds by pages ten and
eleven there, since all contact coordinates
are exact and the spatial positions are
bounded. Equivalently, for $G_l$ use
the Gram determinant of the vanishing
squares' gradients, and for the columns
$C_l$ the four-column estimate. All the
bounds are uniform over the contacts.

Thus for some fixed $C_7$ in a complex
polydisk of radius $n^(-C_7)$ in the
variables after taking contact roots,
the inverse maps are defined, the chosen
column matrix has inverse norm at most
$n^(C_7)$ and $norm(X)<=10 m^(d-P)$.
We may shrink the polydisk by a further
fixed power. Indeed the coordinate maps
before inversion and the column matrices
have bounded derivatives on fixed balls
here. Substitution of the squares of the
contact roots preserves the neighborhood.

It follows that each coefficient function
$E_l$ and each component of $E_perp$ in
the decomposition there is bounded by
$n^C eta$. The exterior potential sum
$sum_(l in E) q_l/v_l$ also has this bound
since it is $r_1 V_E$. Hence every entry
of the function list (2) of the #cj,
including its last, is bounded by
$n^C eta$ on this polydisk. This uses
the same physical value $w$ throughout.

#pagebreak()
= Jet failure through a linear order

Cauchy bounds now give, for some fixed
$gamma'>0$ and large $n$, modulus at most
$n^(-(b+2)n)$ for every Taylor coefficient
of total order at most $gamma' n$ of
every function in that list. For example
$n^C eta n^(C_7 k)$ suffices at order $k$
with the final radius. Multiplication by
the monomials used for the columns just
shifts the entries.

In the Taylor matrix through any of those
orders, the number of rows is at most
$C n^2$. For every positive size $p$,
each $p$ by $p$ minor therefore has
modulus at most
$
           p! n^(-(b+2)n p)<=n^(-b n) .                    quad (8)
$
In particular the degeneracy test (4)
of the #cj holds for all its orders, since
these are $o(n)$ and the required exponents
$J_2,J_3$ are $o(n log n)$. This proves
the complete graph assertion.

The pair witnesses already give a
separated family. At a pair all the
other squares have inverse polynomial
lower bounds, whereas for any different
pair one of them must vanish. Polynomial
derivative bounds give separation at least
$n^(-C)$ in $z$. The same applies to the
family of distinct triples. There are
order $n^2$ and $n^3$ points respectively.

#pagebreak()
= Reaching each contact

Use the same local coordinates before
taking contact roots. Set each $G_l$ for
$l in I$ equal to $e^(-2T)$ and keep the
extra coordinate at a pair unchanged.
This gives a point differing by at most
$n^C e^(-2T)$ in $X$ from the exact
one. In $y$ its norm is still at most
$C m^3$ and it belongs to (4), since
$T=o(n)$ and all other weak squares are
bounded below by inverse polynomials.
Call it $y'$.

Here are explicit paths in (4). On the line
$
                      y=y_*+xi (y'-y_*)
$
use $abs(xi)<=2$. For each weak label,
the restriction of $Q_l$ is a polynomial
of degree at most two whose value at zero
is at least $m^(-160)$. At one it has
modulus at least $n^(-C) e^(-2T)$. The
derivatives are polynomially bounded.
Consequently all zeros have distance
greater than $10m m^(-m)$ from both zero
and one, for large $n$.

Exclude the open disks of radius $m^(-m)$
at the at most $2m$ zeros. Merge any
intersecting closed disks until disjoint,
covering each pair by a disk of radius
the sum of its radii. No merged disk can
contain zero or one by the distance bounds.
Follow the segment with detours on the
boundary circles. This stays in
$abs(xi)<=2$.

#pagebreak()
= Comparing precisions

Along the resulting path
$
                   abs(Q_l)>=m^(-160)(m^(-m)/4)^2 .
$
Indeed write each linear factor relative
to its value at zero. For a zero of
modulus at most four use the excluded
distance, and otherwise use the bound
$1/2$. Thus (4) holds. Lift from the
positive start. Equations (3) and the
switch estimate on page fourteen apply
throughout. At the endpoint all the
specified depths are $2T$.

On the other hand, put
$
                         r=m^(-P-100).
$
On $norm(X)<=2r$ all weak distance squares
have modulus bounded below by an inverse
polynomial, since the nearest weak site
has distance $m^(-P-80)$ at zero. Thus
the positive branches extend to the ball.
There on $norm(X)<=r$ we have
$
                  norm(F(X)-D F(0) X)<=C eta norm(X)^2 .
$
For the correction on page eight use its
fixed ball bound, for the original strong
list use $eta^3$ and polynomial derivative
costs on page seven, and for the remaining
charges use $n^(-2n^2+C)$ bounds with their
polynomial derivative costs.

It follows from (6), (1) that on the sphere
of radius $r$ the norm of $H$ is at least
$c eta r$. This is larger than $n^(-C n)$
for any fixed $C>B$ at large $n$.

#pagebreak()
= Scope

Any path from the marked start on the full
graph stays on the indicated branches up
to its first exit from the ball on page
eighteen. This holds also when starting
in the inverted coordinates. The inversion
is biholomorphic near the closed ball and
the image boundary is the image of its
sphere. The path must leave that image
to reach any $s_l>=T$. This proves the
last exclusion on page four.

Thus replacing the path precision of the
#mp by $exp(-b n log n)$ for prescribed
$b$ can lose the obstruction, even with
uniform control of a linear order of
derivatives along the paths. The required
power in the site margin depends on $b$.
In these examples a larger constant in
that same logarithmic scale already
separates the marked root. The two
statements are consistent.

The witnesses show that the static tests
alone cannot give a uniform sparsity bound,
even on the graphs at regular physical
starts. The small entries in the matrices
here come from a common small scale of
the exterior field. The derivative at
the mark is well conditioned after
division by that scale, by (6). This
leaves open tests using relative sizes,
as well as access on the exact polar
curve or at the much higher precision
in (1) of the #mp.
