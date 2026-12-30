#set document(title: "Exchange of square root signs on a single disk")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ca = link("maxwell-cantor.typ")[cyclic sign test]
#let se = link("maxwell-sign-exchange.typ")[sign exchange argument]
#let cl = link("maxwell-clouds.typ")[cloud estimate]
#let dr = link("maxwell-directional-ratios.typ")[directional estimate]
#let pe = link("maxwell-polar-entropy.typ")[polar entropy examples]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ro = link("maxwell-reserve-obstruction.typ")[harmonic reserve example]
#let ii = math.upright("i")
#let card = math.op("card")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let DD = math.bb("D")
#let TT = math.bb("T")

= Square root signs on a single disk

Take $n$ nonvanishing holomorphic functions
on the closed unit disk, each equal to one at the
center and bounded by a fixed power of $n$.
Follow their square roots from the positive
choices there. If the functions have bounded
linear rank, must some list of open half-planes
for the roots capture at least $exp(-o(n))$
of the exit law?

We give a negative answer already at rank
three. At every point all but two functions
have inverse polynomial lower bounds.
The largest probability of such a packet
can be at most $2^(-(1-epsilon)n)$ for
arbitrarily small fixed $epsilon>0$.
The powers in the bounds may depend on
$epsilon$. We use the entire exit law with
no conditioning or second stopping test.

At rank four we give examples by actual
squared distance ratios for real sites in
three dimensions. We can include a constant anchor. In both ranks
the worst negative logarithm of a modulus
is only $O(n log n)$. We show the order
of this depth is sharp in both ranks.
The distance examples prescribe holomorphic
motion of the spatial point. We impose no
polar equations on it.

We use a version of the #se, followed by a
disk construction. An estimate for all
plurisubharmonic weights on a cover gives
one disk working simultaneously for every
choice of half-planes. The resulting
polynomial degrees need not be small.
All proofs here are on paper.

#pagebreak()
= Two ranks

Write $DD$ for the unit disk, $TT$ for its
boundary, and $mu$ for probability length
measure there, the exit law from zero.
Holomorphic functions on closed sets are
defined on neighborhoods. Rank means the
dimension of the complex linear span of
the functions $f_j$ themselves.

*Theorem.* Fix $0<epsilon<1/2$. For every
sufficiently large $n$, there are holomorphic
$f_1,dots,f_n$ on $overline(DD)$ with
$
        f_j (0)=1, quad 0<abs(f_j)<=n^C .
$
At each point at most $b$ have modulus
below $n^(-C)$. Write $v_j^2=f_j$ with
$v_j (0)=1$. For every packet of open
half-planes $P_j$ through zero we have
$
 mu {zeta in TT : v_j (zeta) in P_j " for all " j}
                      <=2^(-(1-epsilon)n).                  quad (1)
$
One can also use half-open half-planes,
including just the first bounding ray in
counterclockwise order. We can achieve
either of the following.
+ Rank three with $b=2$, polynomial $f_j$
  and $abs(f_j)>=n^(-C n)$.
+ Rank four with $b=3$, rational $f_j$,
  one constant anchor, and $abs(f_j)>=n^(-C n)$.
  We give the distance interpretation next.

The constant $C$ and thresholds for $n$ can
depend on $epsilon$. For a fixed choice of
half-open conventions and their opposites,
the min entropy in bits of the sign list is
at least $(1-epsilon)n$. It is at most $n$
by the number of lists.

#pagebreak()
= The distance version

For the second example take $n$ distinct
real sites $p_j$ in the unit ball of $RR^3$.
Every four distinct columns among
$
                  (1,p_j,norm(p_j)^2), quad (0,0,1)
$
have least singular value at least $n^(-C)$.
The middle entry of the last column is
the zero vector. With a polynomial spatial
point $x$ on the disk, real at zero, and
anchor $a$, put
$
 T_j=(x-p_j) dot (x-p_j), quad
        G_j=T_j/T_a, quad f_j=frac(G_j,G_(j)(0)).
$
The product is complex bilinear, and all
$T_j$ are nonvanishing. We will have
$G_j (0)>=n^(-C)>0$. Thus one may instead
use $G_j$ with positive square roots at the
start. This only rescales each entry by a
positive constant. The bounds including
the count of the small moduli persist with
an increased $C$.

The estimate concerns concentration in a
packet, even a packet chosen after the disk
is known. It implies the corresponding upper
bound multiplied by $N$ for arbitrary unions
of $N$ packets. The #pe obtained large Shannon
entropy on actual polar curves, with much
smaller min entropy. The #ro obtained small
packet probability on a selected part of
the exit law in a model with one projective
coordinate. Neither restriction on the
exit event nor a field equation is used
in (1).

#pagebreak()
= From weights to exit laws

We first prove a transfer statement.
Use a bounded open $U subset CC^3$ with
$m$ rational functions $Q_j$ having no
zeros or poles on its closure. Use
presentations by polynomials nonvanishing
there, of degree at most a fixed constant.
On the unramified cover
$
 M={ (z,b) : z in U, quad b_j^2=Q_j (z)
                                quad (1<=j<=m) }
$
write $pi$ for projection to $U$. No
connectedness is needed. Fix a lift $y$
over $z_*$.

Assume for some $A>0$ that
$
                         F(y)<=A                            quad (2)
$
for every nonnegative plurisubharmonic $F$
on $M$ with
$
                   sum_(b " over " z) F(z,b)<=1
                              quad (z in U).
$
Then there is a holomorphic disk in $M$,
centered at $y$, with polynomial projection
to $U$, such that every packet on its
$b_j$ has exit probability at most
$
                       C m^C A .                            quad (3)
$
Here and in this transfer the constants can
depend on the fixed degree. The disk can
also be chosen so the estimate persists,
with a changed constant, after sufficiently
small perturbations in $M$ fixing the center.
We will use finitely many continuous tests
to ensure this.

The essential point is the order of the
quantifiers. The same disk must work
for all packets. We will use a finite
convex separation and give the analytic
gluing argument explicitly.

#pagebreak()
= Continuous majorants for signs

Choose reference phases $alpha_j$. Define
the reference sign of $b_j$ to be the sign
of $Re(e^(-ii alpha_j) b_j)$ off its zero
line. On that line choose positive for
positive imaginary part after rotation and
negative otherwise.

We may choose the phases so at most six
boundaries meet anywhere over
$overline(U)$. Indeed a zero real part
requires $Q_j/abs(Q_j)=-e^(2ii alpha_j)$.
For any seven labels their phase map
from $overline(U)$ has image of measure
zero in the seven-torus, by smoothness
in six real variables. For example cover
the compact set by $O(r^(-6))$ small cubes
of side $r$ and use a uniform derivative
bound. Take the finite union of the
exceptional events. By compactness, for
some $tau>0$ at most six entries at a
time have
$
  abs(t_j)<=tau, quad
        t_j=Re(e^(-ii alpha_j)b_j)/abs(b_j).
$
There is no lower estimate required on $tau$.

Take continuous $chi$ with values in $[0,1]$,
equal to one on $[0,infinity)$ and zero on
$(-infinity,-tau]$. For each sign list
$s in {plus.minus 1}^m$ put
$
            Phi_s=product_j chi(s_j t_j).
$
The indicator of the reference list $s$ is
bounded above by $Phi_s$. At any base point
the sum of $Phi_s$ over the fiber is at most
$2^6$, by multiplying the sums for opposite
roots. This estimate holds for every $s$.

#pagebreak()
= How many lists for one packet

For an arbitrary packet, the reference sign
list on the part of $M$ in that packet has
at most $C m^C$ possible values. To see this,
first extend open half-planes to half-open
ones. At a base point the half-open choice
for $j$ specifies exactly one of the two
roots. Its reference sign is determined by
the angular position of $Q_j$ on the circle
cut at the squared boundary directions of
the reference and chosen half-planes.

Indeed, on any open arc between cuts both
selections of root are continuous so their
comparison is constant. At a cut use the
assigned boundary values. This includes
coincident cuts. One can refine this arc
information by the signs, including zero,
of the real and imaginary parts of $Q_j$
rotated to put each cut on the positive
real axis. The resulting sectors and rays
distinguish the needed cases.

These are $O(m)$ real polynomial tests of
bounded degree in the six real coordinates
of $z$, after multiplying by squared
denominator moduli. Their number of sign
lists is polynomial in $m$. Indeed use the
monomial map into a space of fixed dimension,
where the tests become linear. Among the
vanishing rows choose a basis of bounded
size. In their common kernel use the open
regions for the remaining nonzero rows,
ignoring rows vanishing on the whole
kernel. The number of regions for $N$
hyperplanes in dimension $D$ is at most
$sum_(j=0)^D binom(N,j)$ by adding one
hyperplane at a time and bounding the
number of new regions by the number on it.
Summing over the basis choices suffices.

Thus it will suffice to bound all the exit
integrals of $Phi_s$ by $O(A)$ on one disk.

#pagebreak()
= Gluing disks

For a bounded continuous function $P$ on
$M$ define
$
     I_P (x)=inf_(g(0)=x) integral_TT P(g(zeta)) dif mu(zeta),
$
using disks $g$ holomorphic on $overline(DD)$
into $M$. Then $I_P$ is plurisubharmonic.
Also for any finite vector $Phi$ of such
continuous tests and fixed $x$, the closure
of the vectors of averages at $x$ is convex,
even restricting to disks with polynomial
projection.

We prove both claims here. The lifted disks
are obtained by taking a disk in $U$ and
prescribing the roots at its center. Indeed
the projection remains in $U$ on a slightly
enlarged disk, and the holomorphic roots
there are unique from the center. For fixed
$x$ one may approximate the projected disk
by its Taylor polynomials keeping the
center. The lifts converge uniformly by
taking roots of the ratios near one.
Translation of a fixed projected disk by
a sufficiently small constant also gives
close lifts at nearby centers. In particular
$I_P$ is upper semicontinuous as an infimum
of locally available continuous costs.

Fix an initial disk $g$ with $g(0)=x$.
At each boundary point $zeta$ a secondary
disk with center $g(zeta)$ can be specified
by its projection
$
         pi g(zeta)+B(w), quad B(0)=0,
$
where we may use only vector polynomials
$B$ with rational real and imaginary
coefficients, by approximation. The admissible
set of $zeta$ for each such $B$ is open and
the lifts vary continuously there.

#pagebreak()
= Boundary families

For the submean inequality, enumerate these
$B$ starting with zero. The minimum of the
available costs among the first $N$ is
measurable and decreases to $I_P (g(zeta))$.
By bounded convergence use a finite list
whose integrated minimum differs from the
integral of $I_P (g(zeta))$ by arbitrarily
little. Select the first minimizer at each
point to obtain a measurable partition.

For convexity use a constant initial disk
$g=x$. Take finitely many secondary disks
with center $x$ and polynomial projection.
Partition $TT$ into arcs of prescribed
relative lengths for a convex combination,
using the respective secondary disk on
each arc. The integrated vector of costs
is the desired combination.

In either case, on each piece take a compact
subset, with total discarded measure as
small as desired. Give these compact sets
disjoint open neighborhoods in $TT$ where
the respective choices of $B$ remain
admissible. On each neighborhood use
$
             pi g(zeta)+B(chi_(0)(zeta)w)
$
where $chi_0$ is continuous with values in
$[0,1]$, one on the compact set and zero off
a closed subset of the neighborhood.
Elsewhere use $pi g(zeta)$.

This gives a continuous family on
$TT times overline(DD)$, polynomial in $w$,
with a continuous lift fixed by $g$ at
$w=0$. Its double boundary averages for the
tests differ from the requested values by
arbitrarily little by boundedness. This
step does not require uniform continuity
on all of $M$.

#pagebreak()
= One frequency for the whole circle

Approximate the continuous coefficients of
the positive powers of $w$ in that family
uniformly by Laurent polynomials in $zeta$.
The new family
$
     h(zeta,w)=pi g(zeta)+sum_(l>=1) B_l (zeta) w^l
$
has a finite sum. On $TT times overline(DD)$
it maps into $U$ with close lifts by compactness
and the ratios near one. It still maps into
$U$ for $1-delta<=abs(zeta)<=1$ with a
sufficiently small $delta>0$ and $abs(w)<=1$.
The continuous lift on this collar is again
fixed at $w=0$, by lifting along radii in $w$.

Set $w=zeta^N$ for a sufficiently large
integer $N$. The new map $h_N$ is holomorphic
across zero with the original center because
all the Laurent powers in the added terms
become positive. For $abs(zeta)<=1-delta$
the added terms tend uniformly to zero, so
$h_N$ is a disk in $U$. Its lift from $x$
agrees with the collar lift along the
substitution. Indeed on the interior disk
the lift is close to $g$, and on the circle
of radius $1-delta$ the collar lift is also
close to $g$ as $w$ tends to zero. Use
uniqueness of continuation from there.

On $TT$ the averages of the lifted tests
converge to the double averages for the new
family. For any continuous function on the
two-torus this follows by uniform trigonometric
approximation, since the average of
$zeta^k w^l$ after substitution is zero for
large $N$ unless both exponents vanish.

#pagebreak()
= One disk for all the lists

Consequently $I_P (x)$ is at most the average
of $I_P$ along the boundary of any initial
disk $g$ through $x$. Together with upper
semicontinuity this proves the asserted
plurisubharmonicity. The construction with
$g=x$ gives polynomial projections, proving
the convexity assertion too.

Let $p_s$ be any nonnegative weights summing
to one on the reference sign lists, and use
$
                     P=sum_s p_s Phi_s .
$
The constant disks give $0<=I_P<=P$.
Therefore $I_P/2^6$ meets the hypotheses
of (2) by page five, and $I_P (y)<=2^6 A$.

The closed convex hull of the disk averages
of $(Phi_s)_s$ at $y$ is compact. It meets
the set where all entries are at most
$2^6 A$. Otherwise strict separation from
this closed downward box gives a linear
functional smaller on the box than on the
hull. Its coefficients have to be nonnegative
by downward closure. Normalize them to sum
to one, contradicting the last bound on
$I_P (y)$.

By the convexity and approximation just
proved, take one disk with polynomial
projection and all the averages at most
$65 A$. This proves (3) using page six.
Under sufficiently small uniform changes
to the projected disk fixing the center
the averages on its lift are still at most
$66 A$. There are only finitely many tests,
all continuous. No bound is asserted on
the needed degree or approximation tolerance.

#pagebreak()
= The rank four model

Fix $delta=epsilon/4$. For $m=n-1$ use the
model on pages three through eight of the
#se, with parameter $2delta$ there. Write
$
 d=ceil(1000/delta), quad
 t_j=j/m, quad c_j=(t_j,t_j^2,0), quad 0<=j<m, \
 Q_j (z)=(z-c_j) dot (z-c_j), quad z in CC^3 .
$
The starting point is
$z_*=(0,0,m^(-80))$. The domain is
$
 U={ norm(z)<m^d, quad
          abs(Q_j (z))>m^(-1000 d m) " for all " j }.
$
On this cover (2) holds with
$
                   A=2^(-(1-delta)m)                       quad (4)
$
by (5) there. The cited estimate is for
every choice of roots at the starting
point and needs exactly the nonnegativity,
plurisubharmonicity and fiber budget in
(2). Also, at most three $abs(Q_j)$ can
be at most $m^(-40)$ anywhere, by the
four-row determinant there.

For the distance ratios use the additional
site
$
     c_a=(t_a,t_a^2,0), quad t_a=m^(d+1),
       quad Q_a (z)=(z-c_a) dot (z-c_a).
$
Throughout the closed domain
$
   Q_a (z)=norm(c_a)^2 (1+O(m^(-d-2))) .
$
This follows by expansion and the size
bound on $z$. Thus $Q_a$ has a single
holomorphic square root determined by the
positive choice at the start, using the
factor near one.

#pagebreak()
= Including the anchor

Apply the transfer with the $m$ functions
$
       Q_j (z) slash Q_a (z), quad 0<=j<m,
$
relabeled from one if needed. Indeed the
cover is isomorphic over $U$ to the one
on page eleven, by division of the roots
by the fixed root of $Q_a$. Thus (4) still
holds. Choose the positive signs over
$z_*$. We obtain a polynomial disk $z$
with every packet of the ratio roots
having measure at most $C m^C A$.
The constant anchor root one can only
preserve or reduce the measure. For large
$n$ this gives (1), also after the positive
rescalings by the starting values.

We check the bounds and rank. On $U$
the $Q_j$ for finite sample indices are
bounded above by $m^(2d+2)$ in modulus.
Their starting values are at least
$m^(-160)$ and at most three. Together
with page eleven these facts give the
bounds on page two, and the starting and
size bounds on page three for the ratios.

All $Q_j$, including $Q_a$, are combinations
of
$
                      1, z_1, z_2, z dot z
$
from the polynomial in $t_j$ with coefficients
$z dot z,-2z_1,1-2z_2,1$ in degrees zero,
one, two and four respectively. These rows
span by the same four-row determinant
as before. Make the four displayed
functions independent on the disk, if
needed, by adding arbitrarily small
monomials of distinct higher degrees to
the three coordinates of $z$, highest in
the third. Division by $Q_a$ and the
normalizations preserve the rank. Use
the perturbation allowance on page ten.

#pagebreak()
= Real sites and margins

Use the same scale $m^(-2d-3)$ on all the
$c_j$ including $c_a$ and on the polynomial
disk $z$, obtaining $p_j,p_a$ and $x$ in
the notation on page three. The sites are
in the unit ball. The scale cancels from
the ratios, the initial point is real and
all the previously stated bounds hold.

For clarity, the columns for four distinct
sites have rank four before scaling. Take
the determinant with rows corresponding to
$1,t,t^2,t^2+t^4$. Its absolute value is
the product of the six absolute gaps times
the sum of the four parameters. Indeed the
alternating determinant with powers zero,
one, two and four is the Vandermonde times
a symmetric homogeneous linear polynomial,
with coefficient one up to orientation by
the highest power of the last variable.
The parameters are distinct and nonnegative.
With the infinity column one needs only
the three-parameter Vandermonde in powers
zero through two.

Scaling preserves these ranks. All entries
after scaling have common denominator
bounded by a fixed power of $m$ and are
bounded in modulus. It follows by a
nonzero maximal minor that the least
singular values are at least $m^(-C)$.
This gives the stipulated four-column
geometry.

We next prove a version of (2) with fewer
linear coordinates. In this version two
old labels can become very small together
during the search for a new one. We keep
the product of the old forms fixed, allowing
the smallest one to change freely.

#pagebreak()
= The rank three model

Here $m=n$. Keep $delta=epsilon/4$ and
$t_j=j/m$ for $0<=j<m$. Use new constants
$
 L=log m, quad d=ceil(5000/delta), \
 K=100(d+200), \
 rho=m^(-160), quad R=m^(-140).
$
For this construction put
$
 Q_j (z)=z_1+t_j z_2+t_j^2 z_3, quad
                  z_*=(rho,0,1).
$
Take the bounded open set
$
   U={norm(z)<m^d, quad max_j abs(Q_j (z))>m^(-1), \
                abs(Q_j (z))>m^(-K m) " for all " j}.
$
The start belongs to it. Any three rows
form a Vandermonde matrix with determinant
of modulus at least $m^(-3)$ and bounded
entries. Thus for any three distinct labels
$
      norm(z)<=C m^3 max_(j " in the three") abs(Q_j (z)).
                                                               quad (5)
$
In particular throughout $U$ at most two
forms can have modulus below $m^(-8)$.

Take any weight $F$ as in (2) for this
cover. We will prove at every lift $y$
of the starting point
$
                F(y)<=C 2^(-(1-delta)m) .                    quad (6)
$
We may assume $m$ sufficiently large in
terms of $delta$ throughout. All numerical
thresholds below apply uniformly in $F$.

#pagebreak()
= Summing over visited signs

For a set $S$ of labels define
$
 M_S (z)=max_(b " off " S) sum_(b " on " S) F(z,b)
$
using all choices of roots on the indicated
labels. This is a plurisubharmonic function
of $z$ on $U$ since locally it is a finite
maximum of sums, with the same definition
regardless of the local labeling of the
branches. Also $0<=M_S<=1$.

Start with just label zero in $S$.
From a state $S$ we seek a new label at
small modulus and use a two-label exchange.
The new sign joins the sum, with a factor
nearly one half in the upper bound on the
current value.

Write
$
 s=card(S), quad s_* =ceil((1-delta)m), \
 H_S (z)=sum_(j in.not S) log abs(Q_j (z)), quad
 B_S (z)=sum_(j in S) log abs(Q_j (z)).
$
We end at $s=s_*$. Fixing the two complex
products over the visited and unvisited
lists separately leaves room to search
along a complex curve. Their separate
moduli will force a small visited form and
a large unvisited form to coexist. Neither
of these two labels needs to stay fixed
during the search.

#pagebreak()
= Restart bounds

Take the following closed constraints on
$z in CC^3$ for $1<=s<=s_*$.
$
 abs(Q_j)>=rho quad (j in.not S), \
 -4m<=H_S<=160 s L+s, \
                 abs(B_S+160 s L)<=s/m .                      quad (7)
$
Use only points with all entries nonzero,
equivalently writing these logarithmic
bounds as inequalities on product moduli
with strictly positive lower limits.

At $s=1$ with only label zero visited, the
point $z_*$ satisfies (7). Indeed $Q_0=rho$
and $Q_j (z_*)=rho+(j/m)^2$ for $j>=1$.
For the logarithmic lower bound sum
$2 log(j/m)$, using right endpoints of
the integral of $2 log x$ on the unit
interval including the zero contribution
at $j=m$. The upper bound follows from
$m rho<=1$.

Throughout (7), since $m-s>=delta m/2$,
$
  max_(j in.not S) abs(Q_j)>=e^(-8/delta), quad
  min_(k in S) abs(Q_k)<=rho e^(1/m)<=2rho .                  quad (8)
$
Use the respective geometric means.
In particular the maximum is above $1/m$
for sufficiently large $m$, and there
is always a small visited form. The two
bounds follow from the products alone.

#pagebreak()
= Compactness at linear depth

The constraints (7) give a compact subset
of $U$. First $norm(z)<m^d/2$. Otherwise
(5) and the small visited form in (8)
would require all but at most one unvisited
form to have modulus at least $m^(d-5)$.
Then
$
 H_S>=((m-s-1)(d-5)-160)L >160 s L+s
$
as any exception still has modulus at
least $rho$. This proves the norm bound.

Now each form has modulus at most $m^(d+1)$.
Thus for any $k in S$
$
 log abs(Q_k)>=-160 s L-s/m-(s-1)(d+1)L
                             > -K m L/2 .                    quad (9)
$
This gives the remaining lower bound for
$U$ with room to spare. Unvisited forms
have their own lower bound in (7).
Closedness follows from the equivalent
product conditions.

Individual visited forms are allowed to
be much smaller than $rho$. Their movement
does not require a restart or any further
cost in (9). That estimate uses the whole
product at once. We next use the old forms
to ensure that reaching a small unvisited
one leaves just two small labels.

#pagebreak()
= The search for a new sign

Take $z$ satisfying (7), with $s<s_*$.
In the compact set for (7) impose the
two complex equations
$
 product_(k in S) Q_k (w)=product_(k in S) Q_k (z), \
 product_(j in.not S) Q_j (w)=product_(j in.not S) Q_j (z) .
$
A hit means $abs(Q_l (w))=rho$ for some
$l in.not S$. We have
$
            M_S (z)<= max_(w " at a hit") M_S (w) .           quad (10)
$
Indeed add $tau norm(w)^2$ with $tau>0$ to
$M_S$ and maximize on this compact set.
At a point away from hits the two polynomial
equations in three variables admit a
nonconstant holomorphic disk through that
point. Their common germ has dimension at
least one by the dimension theorem for
hypersurface intersections. Take a curve
germ through the point by linear sections
if needed, then a local parametrization of
a reduced branch. The two logarithmic sums
stay fixed, so a small disk lies in the
compact set. Strict submean on that disk
gives a contradiction. Let $tau$ decrease
to zero to obtain (10).

At any hit select by (8) a visited $k$ with
$abs(Q_k (w))<=2rho$. All other forms than
$Q_k,Q_l$ have modulus at least $m^(-8)$
by page fourteen. In particular the hit
label and this small visited label are
unique there.

#pagebreak()
= The two varying forms

Consider a hit at $w$ with label $l$ and
set $sigma=Q_k (w)$, $tau=Q_l (w)$, so
$abs(sigma)<=2rho$ and $abs(tau)=rho$.
Locally prescribe
$
             Q_k=u, quad Q_l=v .
$
Use the first two coordinates of $w$ to
make the change. They give a matrix with
determinant $t_l-t_k$, of modulus at least
$1/m$. Keep the third coordinate fixed.
This defines an affine map $Z(u,v)$ with
$Z(sigma,tau)=w$ on the bidisk
$abs(u),abs(v)<2R$, with
$
     norm(Z(u,v)-w)<=C m R .
$
All other forms originally have modulus
at least $m^(-8)$, so each has relative
change at most $m^(-120)$ there and carries
its chosen square root throughout the
bidisk.

Choose $gamma^2=sigma tau$ and take the
closed annulus
$
     abs(gamma)/sqrt(R)<=abs(zeta)<=sqrt(R), \
   u=gamma^2/zeta^2, quad v=zeta^2, quad
                         z'=Z(u,v).                          quad (11)
$
It returns to $w$ at $zeta_0^2=tau$.
The moduli of the varying forms stay
between $abs(sigma tau)/R$ and $R$.
In particular their negative logarithms
are at most $K m L/2+20L<K m L$ by (9).
All images remain in $U$ since the norm
bound and (8) have slack and the large
form in (8) is among the unchanged or
slightly changed ones.

#pagebreak()
= Reading the exits

Throughout (11) the product of the varying
forms is $sigma tau$. The sum $B_S$ will
therefore change in a controlled way when
we put $l$ into the visited set. Indeed for
$S'=S union {l}$ we have
$
 B_(S') (z')=B_S (w)-160L+O(m^(-119)), \
 H_(S') (z')=H_S (w)+160L+O(m^(-119)) .
$
There are at most $m$ other terms, all
changing by relative errors at most
$m^(-120)$. All the new unvisited forms
have modulus at least $m^(-8)/2>rho$.

Thus (7) holds again with $S'$ and $s+1$,
in particular on either boundary of (11).
The old logarithmic sum meets the new
tolerance because the allowed absolute
error grows by $1/m$ per step. For the
unvisited sum the positive increment
keeps the lower bound, and the allowed
upper bound grows by $160L+1$.

At the hit we have
$
 M_S (w)<=c max_(partial "annulus") M_(S') (z'), \
                 c=1/2+C_1 m^(-10) .                        quad (12)
$
Here $C_1$ is an absolute constant, and
the maximum refers to the parameter
annulus of (11). We justify the gain on
the next page.

#pagebreak()
= The parity on the annulus

At a hit choose maximizing roots off
$S$ at $w$ and sum over all choices on $S$.
Continue each contribution to (11).
Use $plus.minus zeta$ for the root at $l$
with the fixed choice at $zeta_0$, and
$plus.minus gamma/zeta$ for the two choices
at $k$. Other roots use the bidisk.
This gives a nonnegative subharmonic sum
$h(zeta)$ with $h(zeta_0)=M_S (w)$.
At opposite points the projections $z'$
agree. The sign at $l$ changes, both signs
at $k$ are summed and all other signs use
the same bidisk choices. Hence
$
        h(zeta)+h(-zeta)<=M_(S union {l})(z') .
$
The harmonic measure from $zeta_0$ on
either circle in (11), relative to uniform
probability there, has density equal to
its mass plus $O(m^(-10))$. Indeed the two
logarithmic distances to the boundaries
are
$
  1/2 log(R/abs(tau)), quad 1/2 log(R/abs(sigma)),
$
at least $10L-1$ each. On the logarithmic
cylinder of width $T$, the modulus of the
Fourier coefficient of order $j>=1$ for
the circle at distance $x$ is
$
            frac(sinh(j(T-x)),sinh(j T))<=2 e^(-j x)
$
by solving the Dirichlet problem for that
mode. Summation gives the stated bound.
Integrating the opposite point inequality
against uniform probability on each circle
and using submean for $h$ proves (12).
Only the sum of the two masses is needed.

#pagebreak()
= Iterating the exchange

Let $V_s$ be the supremum of $M_S$ over
all sets of size $s$ and all states in (7).
Use zero for an empty supremum. We have
$V_(s_*)<=1$ by the budget. By (10), (12)
and the restart check
$
             V_s<=c V_(s+1) quad (1<=s<s_*).
$
There is no loss for choosing the two
labels at the hit. The estimates there
are uniform, and the old sign is already
included in the sum no matter which old
label was selected.

It follows that
$
 V_1<=c^(s_*-1)
                <=(1+O(m^(-9))) 2^(-(s_*-1)) .
$
Each starting value of $F$ is bounded by
$M_({0})(z_*)$, where the subscript is the
singleton set containing label zero. This
proves (6).

The entire search including its exchanges
used the lower bound $m^(-K m)$ on the forms.
The available total negative logarithm
on the old list grows by order $log m$
at each step. The product constraint allows
that depth to move between old labels. This
avoids having to add the depth of a new
search for every previous label.

#pagebreak()
= The rank three disk

Apply pages four through ten with (6),
using the positive roots at $z_*$. The
polynomial projection $z$ gives
$
                     f_j=frac(Q_(j)(z),Q_(j)(z_*)) .
$
The starting values of $Q_j$ are between
$rho$ and two. Division by them is by
positive constants, so the packet estimate
for the continued roots is unchanged.
The disk and (3), (6) give (1) since
$delta<epsilon$.

Page fourteen gives $abs(f_j)<=m^(d+161)$
and $abs(f_j)>=m^(-K m)/2$. It also gives
$abs(f_j)>=m^(-8)/2$ for all but at most
two labels at any point. If necessary
perturb the three coordinates of $z$ by
small monomials of distinct higher degrees
as on page twelve. The three coordinates
are then independent, and since any three
site rows form a nonsingular matrix the
$f_j$ have rank three. The continuous
tests still give (1).

This completes the theorem. In both examples
we can take $C=O(1/epsilon)$ in the powers of
$n$ by the explicit choices of $d,K$ and the
fixed sizes of the determinants. This
observation concerns exponents, with the
threshold for $n$ still allowed to depend
on $epsilon$.

We now compare the lower modulus bounds
with a general estimate at smaller depths.

#pagebreak()
= The converse for smaller depths

Consider nonvanishing holomorphic $f_i$
of rank at most a fixed $d$ on a compact
connected bordered Riemann surface with
smooth nonempty boundary. Assume holomorphic
data on a neighborhood, including prescribed
roots $v_i^2=f_i$ with $v_i=1$ at the marked
interior point. Use harmonic measure from
that point. Put
$
           L=log n, quad D_0=max_i log^+ (1/abs(f_i)), quad
  D=bb(E) D_0 .
$
Thus $D_0$ is a boundary function and $D$
its expected value. Suppose that on the boundary $abs(f_i)<=n^C$
and at most a fixed $b$ of them at a time
are below $n^(-C)$, with $C$ fixed.

*Proposition.* If $D=o(n log n)$, a list of
$exp(o(n))$ open packets captures probability
$1-o(1)$. In particular one packet has mass
at least $exp(-o(n))$. All assertions are
as $n$ tends to infinity with $d,b,C$ fixed.

We adapt the #ca on pages eleven through
thirteen of the cited note. We use the
logarithm directly at the marked point.
The order of the labels will depend on
the span of the functions but will work
throughout the boundary.

Together with the theorem this shows the
order $n log n$ for the depth cannot be
reduced in these examples. The converse
only needs the stated boundary bounds,
whereas the examples have their size
bounds on the whole closed disk.

#pagebreak()
= An order for a finite-rank list

Write the values $f_i$ as $a_i dot y$ with
fixed complex rows $a_i$ of length $d$
and a common vector $y$ varying on the
surface. We use a cyclic order such that
for every $y$ and every real threshold
each of the three tests
$
      abs(a_i dot y)<=t, quad
           Re(a_i dot y)<=t, quad Im(a_i dot y)<=t
$
changes truth value at most $O(n^(1-gamma))$
times in the order, for some $gamma>0$
depending on $d$ only.

Here are details of the order construction.
View the rows as points in $2d$ real
coordinates. These tests define subsets
of the indices by real polynomial
inequalities of degree at most two, with
the empty modulus test allowed for $t<0$.
The family of distinct subsets has polynomial
size by the hyperplane count on page six in
the space of polynomial coefficients.
Conversely $N$ particular tests distinguish
at most $C_0 (N+1)^p$ membership lists on
points, by the same count in the monomials
of the point coordinates. Fix an integer
$p>=2$ sufficient here.

Give the distinct subsets initial weight
one. Start a forest with $n$ single vertices.
With $k$ components, take one representative
index in each. Some two representatives
are separated by subsets of total weight
at most the fraction
$
                     C k^(-1/p) log n                         quad (13)
$
of the current total, where a subset
separates two indices if it contains just
one of them.

#pagebreak()
= Building the cycle

For bounded $k$ the fraction in (13) may
be taken above one. For larger $k$, draw
$N=floor(c k^(1/p))$ independent subsets
with probabilities proportional to their
weights, choosing $c$ small so
$C_0 (N+1)^p<k$. Two representatives always
agree in all tests drawn. If every pair
had separating fraction greater than
$3 frac(log n,N)$, the chance of any agreeing
pair would be at most $n^2 n^(-3)<1$.
This proves (13).

Join the two representatives from (13)
and double the weights of the subsets
separating them. Iterate down to one
component. The final log total weight
is at most
$
             O(log n)+C sum_(k=2)^n k^(-1/p) log n
                            =O(n^(1-1/p) log n) .
$
Thus each subset changes membership on
at most this many tree edges. Tour the
tree using each edge twice and retain
the first occurrence of each vertex in
the cyclic tour. Shortcuts cannot increase
the number of changes. This gives the
required cyclic order with, for instance,
$gamma=1/(2p)$.

The argument is uniform over all rows,
including repeated rows. There is no
conditioning assumption on the choice
of coordinates for the linear span.

#pagebreak()
= Neighboring moduli

Use directed edges $(i,j)$ along this cycle.
At any boundary point we have
$
    sum_((i,j)) abs(log abs(f_i)-log abs(f_j))
                   <= C_1 (n^(1-gamma) L+D_0).                  quad (14)
$
First truncate the logs from below at
$-C L$. Their variation is bounded by
integrating the numbers of crossings of
levels on $[-C L,C L]$. Now restore the at
most $b$ smaller entries, each costing
at most $2D_0$.

Put $a=gamma/4$. At all but $O(n^(1-2a))$
edges we also have
$
                   abs(f_i/f_j-1)<=C_2 n^(-a) .             quad (15)
$
Ignore edges incident to the small entries.
For each dyadic band $[r,2r]$ meeting
$[n^(-C),n^C]$, put thresholds with spacing
$r n^(-a)$ on each of the real and imaginary
axes, starting below $-2r$ and ending above
$2r$. We may take $O(n^a)$ thresholds per
axis and band. Use $O(L)$ such bands.

If $abs(f_j)$ belongs to the band and no
threshold is crossed on either axis, the
coordinate differences are at most the
spacing, giving (15). The order bounds
the total number of discarded edges by
$O(n^(1-gamma+a)L+b)=O(n^(1-2a))$.
All these estimates are pointwise. The
exceptional edges may depend on the point.

#pagebreak()
= Expected changes of sign

At edges with (15) the ratio $v_i/v_j$ lies
within $C_3 n^(-a)$ of one or minus one by
factoring the difference of squares.
Let $B$ count those near minus one among
these edges. Use the holomorphic product
$
                W=product_((i,j)) frac(1+v_i/v_j,2).
$
The logarithm of the modulus of one factor
is at most $C_4 n^(-a)$ near one and at most
$-a L/2$ near minus one for large $n$.
At every edge it is bounded above by
$
               1/2 abs(log abs(f_i)-log abs(f_j)).
$
Consequently (14) gives
$
 log abs(W)<=C_5 (n^(1-a)+n^(1-gamma)L+D_0)-a L B/2 .
$
At the marked point $W=1$. Apply submean
to $log abs(W)$ to get
$
                  bb(E) B<=C_6 (n^(1-a)+D/L).
$
One may truncate $log abs(W)$ from below
at a constant below $-n L$ first. The
upper estimate persists, and the truncated
function is continuous subharmonic.

Use shortest angular distance on the
unit circle. The total variation of the
directions of $v_i$ along the cycle then
has expectation $O(n^(1-a)+D/L)$. The
edges near one contribute $O(n^(-a))$
each, and every remaining edge costs
at most $pi$.

#pagebreak()
= From variation to packets

Under the depth hypothesis the expected
variation is $o(n)$. By Markov's inequality
we may restrict to variation at most some
$V_n=o(n)$ at loss $o(1)$ in probability.
For example take $V_n$ equal to the square
root of the product of $n$ and the expectation, with
the zero case immediate.

Cut the cycle at a fixed place. Traverse
the labels in order, starting a new interval
just before including an entry that would
raise the variation within the current
interval above $pi/4$. Each cut uses more
than $pi/4$ variation since the preceding
one, including the cutting edge. Thus
there are at most $1+4 V_n/pi=o(n)$ intervals.

In each interval choose one of eight equally
spaced directions within $pi/8$ of the first
entry. All entries in the interval lie in
the open half-plane centered at that
direction. Recording the intervals and
directions gives at most
$
      sum_(j<=1+4 V_n/pi) binom(n,j) 8^j=exp(o(n))
$
possibilities by the binomial estimate.
These are the desired packets. This proves
the proposition.

Conversely, if every packet has probability
at most $2^(-c n)$ for fixed $c>0$, use the
recording above with $V_n=eta n$ for fixed
sufficiently small $eta>0$. The number of
records is then at most $2^(c n/2)$ for
large $n$. The expected variation is at
least $eta n/2$. By page twenty-eight this
forces $D>=c' n log n$ for fixed $c'>0$.
In our two examples $D_0<=C n log n$, so
$D_0>=(c'/2)n log n$ with probability bounded
below by a positive constant.

#pagebreak()
= Scope of the obstruction

The rank three example uses three independent
linear coordinates. It does not supply the
single projective parameter required in the
#dr. In particular writing the forms with
coefficients $1,t_j,t_j^2$ gives a quadratic
in the *label*. This is different from
a common projective direction of the motion
with prescribed zero lists for the individual
functions.

The #cl obtains a fixed saving from the
full exponent in the Coulomb problem at
each fixed polynomial margin. The saving
can depend on that margin. In our estimates
for (1), the polynomial exponents in the
sizes, and in the rank four site margins,
grow as $epsilon$ decreases. We assert no
limit of full min entropy rate with all
those exponents fixed.

Finally, the #pa uses specific holomorphic
curves with fixed strengths, with area and
boundary flux estimates in each packet.
Our disks have no such requirement. The
gluing proof may use very high frequencies
and gives no area control. It only shows
that bounded rank, polynomial upper bounds
and a bounded number of small denominators
at a time, even with all initial roots
positive, do not by themselves give
subexponential cost for a packet.
