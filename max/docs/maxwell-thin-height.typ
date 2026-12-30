#set document(title: "A scalar for a thin Coulomb contact without an activity bound")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.05pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.87em)
#show heading: set text(fill: rgb("#18494a"))
#let ah = link("maxwell-active-height.typ")[active height argument]
#let am = link("maxwell-active-minors.typ")[active pole argument]
#let ng = link("maxwell-null-graph.typ")[null graph argument]
#let nl = link("maxwell-null-lines.typ")[null line argument]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let pj = link("maxwell-pair-jensen.typ")[pair comparison]
#let ii = math.upright("i")
#let grad = math.nabla
#let av = math.op("Avg")
#let Res = math.op("Res")
#let wedge = $∧$

= A small square at arbitrary activity

Suppose a Coulomb field of precision
$exp(-n^(1.01))$ is tested near the cone
where one distance square vanishes. We
use a depth of $n^(0.995)$ in this square.
The other denominators used in the field
should have controlled inverses. We give
a scalar test on the exact cone with no
activity hypothesis on the term at the
contact. The scalar agrees across local
charts with a fixed projection.

An almost stationary graph can have
a very small second derivative in the
normal direction. We use a recurrence
for the harmonic potential instead.
A small normal square costs an inverse
factor in each step. Fortunately, it
also gives just the right improvement
in straightening a path on the graph.

To eliminate the thin coordinate we
add one high power to a polynomial,
pay for a few small roots by the
recurrence, and charge all further
roots by one low coefficient. We give
the precise normalization needed and
a conditional application to sign
transport. This leaves a question
about the boundary of a moving region.
The results are on paper.

#pagebreak()
= Data

Use at most $n$ real sites $p_l$ of norm
at most one in three dimensions. Fix
distinct $1,j$ and a list $I$ containing
$1$ and omitting $j$. Use only these
labels for the field. Put
$
 ell=log(n+2), quad ell<=h<=n^(0.0002), \
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad
                  y_l=b_l/k_l quad(l!=1).
$
For the indicated nonanchor labels
require $k_l>=e^(-h)$ and for $l in I$
other than one, $norm(y_l-y_j)>=e^(-h)$.
Use complex $abs(q_l)<=abs(q_1)=1$.
All assertions are for sufficiently
large $n$. We use changing absolute
constants $C$.

For complex $z$ use bilinear products
and Hermitian norms. Put
$
 u=z dot z, quad R=z-y_j, quad
   G_l=1-2b_l dot z+k_l u, \
 C_l=(z-u b_l,z times b_l), quad G_j=k_j R dot R, \
 H_I=sum_(l in I) frac(q_l C_l,v_l^3), quad
                        F=H_I wedge C_j .
$
Here $v_l^2=G_l!=0$ on $I$ with $v_1=1$.
When $x=G_j!=0$ use either root at $j$
and set
$
                     H=H_I+frac(q_j C_j,v_j^3).
$
In particular no lower bound on
$abs(q_j)$ will be imposed.

#pagebreak()
= The cone and its charts

On the graph with $G_j=0$ and roots
on $I$, a center $Z$ is required to satisfy
$
    norm(z)<=e^h, quad abs(R_1)>=e^(-h), \
                 abs(G_l)>=e^(-h) quad (l in I).             quad (1)
$
The subscript on $R$ is spatial. Use the
same first coordinate throughout. Write
$y$ for the last two spatial coordinates.
On a polydisk about each such center use
$x=G_j,y$ with
$
              R_1^2=x/k_j-R_2^2-R_3^2.
$
Continue this root and the exterior
roots on the branch of the center.
There are bounds $exp(C h)$ for the
coordinates, $F,H_I,C_j$ and any needed
fixed order derivatives on polydisks of
radius $exp(-C h)$. This follows from (1)
as on page ten of the #ah. Also
$norm(C_j)>=e^(-C h)$ since its first
block on the cone is a real orthogonal
reflection of $R$.

Take
$
 S=n^(0.995), quad t=n^(0.0008), quad
 K=ceil(n^(0.014)), quad X=e^(S/3)x .
$
We use maximum norm for polydisks.
Define $M(Z)$ to be the supremum of
$norm(F)$ on the closed chart with
$
          abs(X)<=2, quad norm(y-y(Z))_infinity<=e^(-t).
$
By (2) and page nine of the #ah
$
                      e^(-C n t)<=M(Z)<=e^(C h).            quad (2)
$
These bounds hold for all the exterior
signs, without separation among the
exterior sites.

#pagebreak()
= Scalar theorem

Take any nonempty collection of centers
satisfying (1). Choose $M>=sup_Z M(Z)$
and one center $Z_0$ in the collection
with
$
                      M(Z_0)>=M exp(-n^(0.993)) .            quad (3)
$
In particular one can use the supremum
and take an approximate maximizer.

There is a holomorphic scalar $f$ on the
cone graph, on neighborhoods of *all*
points satisfying (1), with
$
                   log abs(f)<=n^(1.0152).                 quad (4)
$
This holds also on chart disks of radius
$exp(-C h)$ there. At $Z_0$ for some unit
direction $d$ in $y$ the mean satisfies
$
 av_theta log abs(f(y_0+e^(-t/2+ii theta)d))
                            >=-n^(1.0077),                   quad (5)
$
where $y_0=y(Z_0)$ and we take the cone
sheet through $Z_0$.

Suppose an actual point in one of these
charts projects to a center $Z$ in the
chosen collection by taking $x$ to zero
with $y$ fixed, continuing the same
exterior roots. Require
$
               0<abs(x)<=e^(-S), quad norm(H)<=e^(-n^(1.01)).
                                                               quad (6)
$
Then
$
                    log abs(f(Z))<=-n^(1.0088).              quad (7)
$
This holds for arbitrary signs at $j$.
In fact (7) uses only $M(Z)<=M$ and (1).
The direction, scalar, coefficients and
normalization in this theorem are fixed
for the whole comparison.

#pagebreak()
= Why the exponents differ

The upper bound (4) allows a larger
exponent than (7). Indeed we may have
to normalize one equation by $1/M$, at
log cost $O(n t)$, and take a determinant
of size $O(K)$. The saving in (5) over
$K n t$ uses two facts.

+ At most $O(n t/S)$ of the $K$ roots
  will need a separate test for small
  field along a graph. The cost of this
  test per root will be at most
  $n^(1.0014)$ on the log scale.
+ All the other roots together will
  use the mismatch in (3) multiplied
  by $K$, with small additional losses.

We will also give a sign consequence.
There the product of precision and
budget in the #dp needs a modification.
Raising just the precision to a fixed
large power will let (5) dominate the
larger upper bound at earlier scales.

First we prove the graph estimate. Use
the coordinates on page three on one
chart about a center $Z$. Choose a unit
row $L$ on $CC^6$ with
$
                    abs(L C_j)>=exp(-C h)
$
there, using the column lower bound and
shrinking the chart by a fixed power if
needed. Put
$
    A=L H_I, quad J=L C_j, quad
                   B=x^3 A^2-q_j^2 J^2 .                   quad (8)
$
The value $B$ eliminates the unknown
sign, and $F$ will account for the
remaining field entries.

#pagebreak()
= A graph with small normal coordinate

Take a polydisk in $y$ of radius at least
$e^(-C t)$ inside the $e^(-t)$ disk of
the chart. Let $x=x(y)$ be holomorphic
and nonvanishing there with
$
                 abs(x)<=exp(-S/4) .
$
Take all functions on this graph in the
given chart. We claim
$
  sup max(norm(F),abs(B)) >=e^(-W), quad W=n^(1.0014).        quad (9)
$
A fixed power in the radius and a fixed
constant in the bound on the inverse of
$J$ are allowed, with sufficiently large
$n$ depending on them. Subsequent
subdisks may always cost a further fixed
power.

Write $P_0$ for changing bounds $exp(C t)$
and put
$
                           T=n^(1.001).
$
Thus $n t=o(T)$ and $T=o(W)$. We argue
by contradiction. If $abs(x)<=e^(-T)$
throughout the disk, then at $x=0$ in
the same fibers we have
$norm(F)<=e^(-T/2)$ by (9) failing and
the derivative estimate. This contradicts
the cone bound (2) of the #ah on a ball
of radius $1/P_0$ inside this base,
since $C n t=o(T)$. Indeed the disk center
on the cone has the same chart estimates
with an enlarged constant in $h$, and
a small ball in the cone is covered by
the chart by (1).

In the rest of the proof it will be
useful to have the same alternative on
a smaller concentric disk.

#pagebreak()
= Stabilizing the distance and the central square

Use the same argument on the concentric
quarter disk to take a point where
$abs(x)=e^(-d)$ with
$
                            S/4<=d<=T .
$
Put $eta=e^(-d)$. On a subdisk about this
point of radius $1/P_0$, the ratio of
$x$ to its central value stays within a
tenth of one. Indeed use the positive
harmonic $log(1/abs(x))$ on complex lines.
On half the original disk it is at most
$C T$ by Harnack and its first derivatives
cost at most $P_0$ there by the interior
estimate. Holomorphy gives the same
bound for the derivatives of a local
logarithm. Recall $T<=exp(C t)$.

Use $z=(gamma(y),y)$ for this graph.
The functions $gamma$ and $x/eta$ and
their derivatives through any fixed
order have bounds $P_0$ on slightly
smaller disks. With
$
           N=(1,-grad gamma), quad
                  norm(N-R/R_1)<=P_0 eta                    quad (10)
$
the second estimate follows by
differentiating $k_j R dot R=x(y)$.
We may work on a subdisk of radius
$1/P_0$ on which $abs(u)>=1/P_0$, with
one root of $u$. This is the argument
on page thirteen of the #ah. In fact
half the gradient of $u$ on the graph
equals
$
 (y_j)_"rest"-(y_j)_1 R_"rest"/R_1+O(P_0 eta).
$
If its main term has norm $b$ then
$1/4<=norm(y_j)^2<=P_0 (eta+b)$ by
squaring. Use Cauchy and the upper
derivative bound.

#pagebreak()
= A single sign and a virtual pole

On the last disk take both choices
of $sqrt(x)$, with fields $H_+,H_-$.
From (8) and failure of (9),
$
      abs(L H_+ L H_-)=abs(B/x^3)<=exp(-W+3d+C).
$
Thus at every point one row value has
modulus below $e^(-W/3)$. Since
$H_+ wedge C_j=H_- wedge C_j=F$, for
one sign the whole field has norm at
most $e^(-W/4)$. Use $J$ to eliminate
the column as on page ten of the #ah.

One sign works on a concentric subdisk,
with bound $e^(-W/1000)$ for the field.
Indeed both fields have log norm at
most $C T$. For one, the bound $-W/4$
on the logarithm holds on at least half
the concentric quarter disk in volume.
Use submean from every point in the
concentric eighth, with polydisks of
half the original radius containing
this set. The relative volume is at
least $1/32$. This proves the assertion
also if a field vanishes identically.

Take this sign throughout. For a complex
constant $a_*$ use the ambient function
$
          U=sum_(l in I union {j}) frac(q_l,v_l)
                                -frac(a_*,sqrt(u)).
$
It is harmonic for the complex Laplacian
$sum_l partial_l^2$ on every local branch.
We will choose $a_*$ so that *both* $U$
and its ambient gradient are small
along the graph.

#pagebreak()
= Converting the field

The field identity for this $U$ is
$
 H=((U+2z dot grad U)z-u grad U,z times grad U).              quad (11)
$
Indeed for the potential before the
subtraction use the sum $(a',b',c')$
of $q_l/v_l^3$ times $(1,b_l,k_l)$.
The potential and gradient are
$a'-2z dot b'+u c'$ and $b'-c'z$.
Substitution gives (11), and the
subtracted function contributes zero
by its derivative.

For $V=sum_(l in I union {j}) q_l/v_l$,
the small field and the inverse bound
on $u$ therefore give
$
             norm(grad (sqrt(u) V))<=P_0 e^(-W/1000).
$
For detail take the dot product of
the first block with $z$, obtaining
$u (V+z dot grad V)$. Use that block
again to estimate $grad V+V z/u$.
Integrating on the graph and taking
as $a_*$ the central value of $sqrt(u) V$
gives
$
         abs(U)+norm(grad U)<=e^(-W/2000)                    quad (12)
$
on a smaller disk by the derivative
bound for $gamma$. Here $abs(a_*)<=e^(C d)$
by the root estimates.

In the cylinder with coordinate
$
             r=z_1-gamma(y), quad abs(r)<=eta/P_0
$
over this smaller disk all roots continue
by ratios close to one. In this cylinder
$abs(U)<=e^(3d)$ for large $n$, using
$abs(a_*)<=P_0 exp(d/2)$ from its formula.

#pagebreak()
= The normal square

Use
$
               b=N dot N=1+grad gamma dot grad gamma .
$
We will need one of the following two
conditions on a further subdisk.
$
   abs(b)<=exp(-100T),                                      quad (13) \
   beta/2<=abs(b)<=2 beta, quad
                 exp(-100T)<=beta<=P_0 .                    quad (14)
$
The subdisk has radius at least $1/P_0$
as before. Take an interior disk of this
size with the preceding bounds on its
double. If (13) fails there, take a point
$y'$ of failure. Use a closed polydisk
of radius $r'$ about this point inside
the double, with $r'$ half the initial
radius. Maximize on it
$
             abs(b(y))(1-norm(y-y')_infinity/r')^m,
                    quad m=ceil(100T).
$
The maximum is at least $exp(-100T)$ by
the test at $y'$. As $abs(b)<=P_0$, the
maximizer stays a fixed fraction of $r'$
from the boundary.

On a disk of radius a small fixed fraction
of $r'/m$ around the maximizer the modulus
is at most twice that at the maximum, by
the weight formula as on page eleven of
the #ah. Thus Cauchy on this disk gives
(14) on a further fixed fraction, with
$beta$ the modulus at the maximizer.

#pagebreak()
= The harmonic recurrence

Assume (14). Expand
$
            U=sum_(m>=0) U_m (y) r^m
$
in the cylinder. Harmonicity gives
$
 (m+2)(m+1)b U_(m+2)
   = & 2(m+1) grad gamma dot grad U_(m+1) \
     & +(m+1)(Delta gamma) U_(m+1)-Delta U_m .              quad (15)
$
Here all spatial derivatives on the
right use $y$ alone, and $Delta$ is
the sum of pure second derivatives in
the two coordinates. Indeed the ambient
tangential derivatives in the new chart
are $partial_(y_l)-(partial_l gamma) partial_r$.

Use
$
     m_0=ceil(20 T/d), quad beta'=min(1,beta).
$
On the concentric half disk of (14) we
obtain
$
   abs(U_m)+norm(grad U_m)
       <=e^(-W/3000) (P_0/beta')^m
                             quad (0<=m<=m_0+2).            quad (16)
$
Start with (12) for $U_0,U_1$.
At each step shrink by a fraction
$1/(4(m_0+4))$ of the initial radius.
The needed Cauchy estimates through
order two cost at most $P_0$ since
$m_0<=C T$. Thus (15) gives the stated
bound for the coefficients by induction
with an enlarged fixed power in $P_0$.
Use remaining room for first derivatives.
The losses at order zero and one are
absorbed by the change in the denominator
of $W/2000$.

#pagebreak()
= Continuing the exterior product

First suppose (14) holds with
$
                              beta>=exp(-4d).
$
Then $m_0 d<=21 T$. The estimates (16)
give coefficients through order $m_0$
of the full field in $r$ smaller than
$exp(-10T)$ by (11), since
$W/T$ tends to infinity. Indeed the
ambient derivative uses one additional
order and a factor bounded by $P_0$.
We get the same bound with $9T$ for
the coefficients of $F=H wedge C_j$.

But $F$ is holomorphic in $r$ on a disk
of radius $1/P_0$ and has bound $P_0$
there. The exterior roots are the
specified choices throughout, and the
wedge product eliminates the possibly
singular charge. The value of $r$ giving
$x=0$ on our original chart has modulus
at most $P_0 eta$ by the inverse
derivative bound for $R_1$. Thus the
tail past $m_0$ there costs at most
$
                    P_0 (P_0 eta)^(m_0+1)<=e^(-15T)
$
since $d>=S/4$ and $t=o(S)$.
This makes the supremum of $norm(F)$
on $x=0$ over a disk of radius $1/P_0$
less than $e^(-8T)$. The contradiction
is the same as on page six.

Here (16) needed only $O(T/d)$ normal
derivatives. Going to order $n$ in this
step could cost more than the original
precision.

#pagebreak()
= Evaluating near the graph

It remains to consider (13), or (14)
with $beta<exp(-4d)$. Set
$
       sigma=cases(
         exp(-100T) & "in" (13),
         beta & "in" (14). )
$
Throughout a smaller base disk we have
$
             abs(b)+norm(grad b)<=P_0 sigma
$
by Cauchy. Over that disk, with a fixed
further reduction if needed, we have
$
            abs(U)<=exp(-8T) quad
                      "for" abs(r)<=P_0 sigma .             quad (17)
$
Here any fixed power $P_0$ required in
the radius can be used. Indeed in (13)
the change from $r=0$ costs at most
$P_0 exp(4d-100T)$ by the cylinder on
page nine and Cauchy. In (14) use (16).
The partial sum through $m_0$ now costs
at most
$
       e^(-W/3000) (m_0+1) exp(C (m_0+1)t)
                              <=exp(-10T).
$
Each factor $1/beta$ cancels against
one power of the allowed displacement.
The tail is bounded by
$
           exp(3d) (P_0 beta/eta)^(m_0+1)
                              <=exp(-15T)
$
with a sufficiently large fixed $P_0$
in this upper bound. This follows from
$beta/eta<=exp(-3d)$ and $m_0 d>=20T$.
This proves (17). In particular no
lower bound on the Hessian of the
ambient potential was used.

#pagebreak()
= Finding a direction

Use the construction on pages six and
seven of the #ah on the cone chart with
$x=0$, inside the final disk in $y$ on
page thirteen here. We can take the point
in the middle half by applying it with
radius a sufficiently small $1/P_0$ at
the center. At this point with position
$z'$ and $R'=z'-y_j$, we have
$
         abs((y_j-y_l) dot R')>=1/P_0
$
for $l in I without {1}$ and for the
virtual label $*$ with $y_*=0$.
Indeed the argument varies one spinor
coordinate and avoids the zeros of the
quadratic dot products. The use of a disk
of radius $1/P_0$ preserves those bounds
in the form $1/P_0$.

At the same $y$, return to the graph
$z=(gamma(y),y)$ and denote its position
and radial vector by $z^1,R^1$. They
differ from $z',R'$ by at most $P_0 eta$.
By (10), (13) or (14) there is an exactly
null direction $D$ with
$
  norm(D-R_1^1 N)<=P_0 sigma, quad
                        norm(D-R^1)<=P_0 eta .              quad (18)
$
Indeed one of the two components of
$N$ other than the first has modulus
at least $1/2$ since $N dot N$ is small.
Change this component by $O(sigma)$
by the square root formula to obtain
a null vector and multiply by $R_1^1$.

#pagebreak()
= A straight line

As on page eight of the #ng, the segment
$
                  z^1+tau D, quad abs(tau)<=1/P_0
$
is within $P_0 sigma$ of a path on the
graph, with corresponding points matched
continuously. For detail run the equation
$y'=-grad gamma$ from the chosen point
in complex time. Bounds $P_0$ on this
vector field and its first derivatives
give existence on a disk of radius
$1/P_0$ by contraction. Along the path
$
        y''=grad b/2, quad frac(d,d tau) gamma(y)=1-b .
$
Thus the path in ambient space differs
from the line with velocity initial $N$
by at most $P_0 sigma$. Rescale time by
$R_1^1$ and use (18). The line therefore
satisfies the bound on $abs(r)$ in (17)
by the first derivative bound on $gamma$.
Take the time disk small enough to stay
over the required base. All roots continue
on the line by the cylinder construction.
In particular $abs(U)<=e^(-8T)$ there.

For all nonanchor labels, including
$j$ and $*$ with $k_*=1,G_*=u$, the
squared distances have ratios to their
values at $z^1$ equal to $1+tau alpha_l$
where
$
             alpha_l=frac(2(z^1-y_l) dot D,
                         (z^1-y_l) dot (z^1-y_l)).
$
For $l!=j$ these slopes have modulus
between $1/P_0$ and $P_0$ by page fourteen
and $R' dot R'=0$.

#pagebreak()
= The slope at the thin square

For $j$ use
$
       alpha_j-1=-frac((R^1-D) dot (R^1-D),R^1 dot R^1).
$
The numerator costs at most $P_0 eta^2$
by (18), and the denominator has modulus
at least $eta/P_0$. Thus this slope
obeys the same two bounds.

Consequently the interpolation on page
eight of the #ah applies on our line,
now including the term at $j$. Take
$alpha_1=0$ and use
$
                   product_(l!=1) (1-X'/alpha_l)
$
in the moment test with variable $X'$,
including $*$ with coefficient $-a_*$.
The polynomial has degree at most $n$
and coefficient norm at most $exp(C n t)$.
Dividing each Taylor coefficient of
$U$ in $tau$ by the corresponding
binomial coefficient, this combination
recovers $q_1$ exactly. Yet its modulus
is at most
$
                           exp(C n t-8T)<1
$
by (17) and Cauchy on the line.
This contradicts the normalization.
It completes the proof of (9).

Only the anchor had to be separated in
the slope test. We used no reality or
positivity on the continued roots. The
term at $j$ may be smaller than every
precision used in the proof.

#pagebreak()
= A monic polynomial on the graph

Return to (3). Use the first spatial
coordinate to define every coefficient
below, by varying it with $x=e^(-S/3)X$
at fixed $y$. These coefficient functions
are holomorphic on the cone graph on a
neighborhood of the controlled set in
(1). Indeed $R_1$ and the exterior roots
are nonzero, and the local inverse for
$x$ with these roots is unique through
the given point. The series agree where
charts describe the same cone sheet.

Take one entry $F_0$ of $F$ with
supremum at least $M(Z_0)/4$ in the
definition on page three. Use the
standard orthonormal wedge coordinates.
Choose $L$ in (8) for the launch chart.
Bounds for its inverse will be needed
only there.

Use $[g]_K$ for the Taylor truncation of $g$ in
$X$ to degrees *below* $K$. Put
$
           p(X)=X^K+tau+frac(1,16 M)[F_0]_K,                quad (19)
$
where $abs(tau)<=e^(-2 n^(1.01))$ is a
constant chosen so that the polynomial
at $Z_0$ has distinct, nonzero roots.
Avoid its finitely many critical values
and its value at zero when choosing the
additive shift. We suppress the cone
argument in writing this polynomial.

On the entire closed launch disk
$norm(y-y_0)_infinity<=e^(-t)$ all
$K$ roots satisfy $abs(X)<1$ by Rouché.
Indeed the coefficients of $F_0/M$ in
degree $l$ cost at most $2^(-l)$ by the
comparison with $M$.

#pagebreak()
= A second row

Use the vector polynomial in $X$
$
             Q=([F]_K,[B]_K,X^K)
$
with $B$ of (8). For one constant complex
unit row $L'$, to be chosen later, set
$
                       f=Res_X (p,L' Q).                    quad (20)
$
This is the product of $L' Q$ over the
roots of $p$, counted with multiplicity.
Use the determinant of size $2K$ padding
the second polynomial by zeros through
degree $K$. This gives a holomorphic
function on the indicated graph. Since
$p$ is monic, the formula holds even when
the second degree drops.

On all the charts of (1) the coefficients
of $Q$ cost at most $exp(C h)$, and those
of $p$ cost at most $exp(C n t)$ by (2).
Indeed before the factor $1/M$ the three
analytic functions have bounds $exp(C h)$
for $abs(X)<=exp(S/4)$. These estimates
continue on chart disks of radius
$exp(-C h)$ with room to spare, by the
chart estimates on page three. The
determinant thus costs at most
$
                    exp(C K n t)<=exp(n^(1.0152)),
$
proving (4). In the $X$ disk of radius
one every truncation error before
division by $M$ is at most $exp(-K S/5)$
by Cauchy on the large disk.

On the collection of centers under
consideration we have the additional
bound of two on the coefficients of
$p$. This uses $M(Z)<=M$.

#pagebreak()
= The upper bound on actual data

At an actual point of (6) the value
$X_*=e^(S/3)x$ has modulus at most
$e^(-2S/3)$. We have
$
   norm(F)+abs(B)<=exp(C h-n^(1.01)).
$
Indeed wedge with $C_j$ for the first
term. For the second use
$abs(A+q_j J/v_j^3)<=exp(-n^(1.01))$,
multiplying by $v_j^3$ and taking a
difference of squares. Thus at the
projection $Z$ we have
$
      abs(p(X_*))+norm(Q(X_*))<=e^(-K S/6)
$
by (2), (19) and the truncation estimates
on page eighteen. Here
$n t=o(K S)$ and $K S=o(n^(1.01))$.

Change the constant terms of $p,L' Q$
to make them vanish at $X_*$. The
resulting determinant vanishes. Since
the entries before and after the change
are bounded by $exp(C h)$ at this center,
the difference of the determinants costs
at most
$
                  exp(C K h-K S/6)<=exp(-n^(1.0088)).
$
For this bound expand by rows or use
the permutation formula, with
$log K<=C h$. This proves (7) for any
unit row $L'$.

To prove the launch lower bound we
only need one suitably chosen row.
A bound for (20) at a single point in the
launch disk will suffice, by a Poisson
comparison on a considerably larger
circle.

#pagebreak()
= A low coefficient

Put
$
        k=ceil(C_1 n t/S), quad lambda=n^(0.993) .
$
Here $C_1$ is sufficiently large after
(2). This gives $1<=k<K$ for all large
$n$. On the launch disk, for $abs(X)<=2$,
the tail of $F_0/M$ starting with order
$k$ costs at most
$
                   exp(C n t-k S/5)<=e^(-2 lambda)
$
by the same argument as on page eighteen.
By (3) and the choice of $F_0$ we have
a point in the closed launch disk
where some coefficient of $p$, of
degree $m<k$, satisfies
$
                        abs(p_m)>=e^(-2 lambda).             quad (21)
$
Indeed evaluate the first $k$ terms at
the point of large value, allowing the
factor $2^k$ and the tiny shift, with
$k=o(lambda)$.

We will take a small regular disk where
the roots are holomorphic. To guarantee
its radius with little preparation, first
replace the coefficients of (19) by
polynomials in $y$ on the launch disk.
Use Taylor approximation at $y_0$ through
total degree $ceil(n^3)$ with error below
$exp(-n^2)$ by page eighteen, since
$t/h$ tends to infinity. Write $hat(p)$
for the resulting monic polynomial. Its
roots on the closed launch disk still
have modulus below one by the same
strict Rouché estimate. The genericity
at $y_0$ in (19) is preserved exactly.

#pagebreak()
= A regular disk

There is a polydisk of radius at least
$e^(-C t)$ inside the launch disk on
which
$
   abs(hat(p)_m)>=e^(-3 lambda),
$
the leading coefficient is one and
all roots are nonzero and simple.

Here are details of the size estimate.
Use the observation on page seven of
the #nl. On a real cube of side $s$ in
the four real coordinates of $y$, for
a complex polynomial of degree bounded
by a fixed power of $n$, a point of
maximum modulus has a neighborhood of
radius $s n^(-C)$ relative to the cube
where at least half that value persists.
Indeed rotate the value to the positive
axis and apply the real interval Markov
inequality in each coordinate.

First choose a point of (21) for
$hat(p)_m$ with a factor two allowed.
One may move it a distance $e^(-t)n^(-C)$
inside the closed polydisk and still have
at least one quarter of the bound in
(21) at some such point. For example
start at a maximizer and apply the
interval inequality along its segment
to the center. Apply the same bound
on a small cube inside the polydisk
there to obtain a cube of comparable
size up to powers of $n$ with the
required coefficient bound.

On this cube use the product of the
discriminant and the constant coefficient
of $hat(p)$. This is a nonzero polynomial
by the choice at $y_0$, with polynomial
degree by the determinant formula.
The same argument gives the desired
polydisk, since $t$ dominates $log n$.

#pagebreak()
= Spending the low coefficient

Throughout this regular disk write the
roots of $hat(p)$ as holomorphic functions
$X_1,...,X_K$ by simple connectivity.
At its center $y'$ order them by increasing
modulus, leaving that numbering fixed
throughout. Then
$
     sum_(l>k) log frac(1,abs(X_l (y'))) <=3 lambda+C K .    quad (22)
$
Indeed the coefficient in (21) for
$hat(p)$ is, up to sign, an elementary
symmetric polynomial of order $K-m$ in
the roots. Each of its at most $2^K$
products has modulus at most the product
of the $K-m$ largest moduli at the center.
Use the preceding page, $m<k$, and that
all moduli are at most one.

Take means over the concentric quarter
disk in $y$, using volume. For $l>k$,
$
 av log norm(Q(X_l))>=K log abs(X_l (y'))
$
since the polynomial vector includes
$X^K$ and $X_l$ is holomorphic and nonzero.
No modulus ordering is needed away
from the center.

For each $l<=k$ use (9) with
$x(y)=e^(-S/3) X_l (y)$ on the concentric
sixteenth disk. This is an admissible
graph. By the truncation errors on page
eighteen, somewhere there
$
                      log norm(Q(X_l))>=-2W .                quad (23)
$
The charge at $j$ enters here only through
the coefficient in (8). In particular
a zero strength would not require a
different argument.

#pagebreak()
= A row and a common point

The mean on the quarter disk for each
of the first $k$ terms is at least
$-C W$. Indeed log norm is bounded above
by $C h$ there and on the regular disk.
Take a polydisk centered at the point
in (23) with half the original radius,
containing the quarter disk. Apply submean
to the log norm and integrate its deficit
from $C h$. Thus by (22) and addition
there is a common point in the quarter
disk with
$
        sum_l log norm(Q(X_l))>=-C(k W+K(lambda+K)).
$
Choose $L'$ there so that on all these
vectors it attains at least a factor
$c/K$ of the norm. This follows by taking
a uniform complex unit row since the
dimension is fixed and a fraction $s$
or less of the norm costs probability
$O(s^2)$ for small $s$. Therefore
$
   log abs(Res_X (hat(p),L' Q))>=-C(k W+K(lambda+K))
$
at this point. This bound is enough since
$
           k W=O(n^(1.0072)), quad K lambda=O(n^(1.007)).
$
Replacing $hat(p)$ by $p$ again changes
the determinant in modulus by at most
$exp(-n^2/2)$ by the coefficient error
and the determinant argument of page
nineteen. In particular $log abs(f)$
at this point is at least $-n^(1.0075)$
for all large $n$.

#pagebreak()
= From one point to a circle

Choose $d$ so that the line from $y_0$
in this direction contains the preceding
point. At distance at most $sqrt(2)e^(-t)$
from the center in a circle of radius
$e^(-t/2)$ the Poisson kernel, normalized
against probability, is at least
$1-C e^(-t/2)$. On the disk of this circle
the scalar has the upper bound (4).
Consequently by submean
$
 av_theta log abs(f)
    >=-n^(1.0075)-C e^(-t/2)(n^(1.0152)+n^(1.0075))
$
on the circle. For example apply the
comparison to the log modulus cut below
and take limits. This proves (5).

The same claim works at every intermediate
radius from $e^(-2t/3)$ through $e^(-t/3)$.
The scalar constructed on page eighteen
is now fixed on all charts. Only the
launch calculation used the polynomial
approximation $hat(p)$. There is no
continuation of its root numbering
between charts, and no need to select
the branch of an equation satisfied
by an actual point.

The size of the allowed location error
in (3) is useful when using nested sets.
We give an elementary choice rule before
turning to transport.

#pagebreak()
= Choosing a normalization

For $ceil(n^(0.008))$ successive inclusions
of nonempty collections of centers in
decreasing order, consider the suprema
of $M(Z)$ on them. The sum of drops of
their logs is $O(n t)$ by (2). Hence
for one inclusion the drop is
$
                    O(n^(0.9928))=o(n^(0.993)).
$
We can take the larger collection in
the theorem, and an approximate maximizing
launch in the smaller one with additive
log error one. This justifies (3) for
that choice. In this observation keep
fixed the coordinate, retained list,
$t,S$ and field. Root signs may of
course vary on the graph.

In particular one can start with one
center and use the scalar on the region
where $M(Z)$ does not exceed the input
value times $exp(n^(0.993))$. This region
always contains an open neighborhood
of that center if the upper bound is
taken with this factor. Indeed the
envelope is continuous by holomorphic
continuation on the compact test polydisk.
This gives no width claim for such a
neighborhood.

Here and below the normalization in
(3) concerns a *supremum on a disk*.
A small value of the field at the center
alone gives no corresponding upper bound
on that supremum.

#pagebreak()
= A conditional sign consequence

We specify the additional requirements
for an application of pages thirteen
to thirty-four of the #am. Fix $A'>=1$.
Assume the four-column hypothesis there
with exponent $A'$, for all $n$ sites
including also those omitted from the
equations. Suppose we have the following
data on our cone graph.

+ An open set $cal(Y)$ satisfying (1),
  $norm(z)<=n^(A')$, and a continuous
  function $0<=cal(A)<3$ with compact
  sublevels below three. For its sublevel
  $cal(A)<=5/2$ require chart neighborhoods
  in $cal(Y)$ of radius $exp(-C h)$
  with Lipschitz bound $exp(C h)$ on
  $cal(A)$.
+ A nonpositive continuous plurisubharmonic
  function $psi$ on $cal(Y)$ with the
  same local Lipschitz bound. On
  $psi>=-3$ require a covering of the
  roots on $I$ by at most $exp(C X_0)$
  windows, where
  $
                        X_0=n^(2/3) ell .
  $
  One window specifies angular tolerance
  $pi/5$ from one direction per root.
  The constants for this application may
  use $A'$ and the fixed constants in
  these bounds.

These are hypotheses on the model graph.
There is no coordinate for the actual
value of $G_j$ on that graph. On it
$G_j$ is zero, and the test functions of
the previous pages all use that model.

#pagebreak()
= Actual data and the conclusion

On a compact metrizable space take
continuous actual points of (6) as on
page four. Their projections are in the
chosen collection of centers, inside
$cal(Y)$ with $cal(A)<=1$. Use continuous
nonzero actual square roots for all $n$
labels, the indicated choices for
$I union {j}$ and any choices for the
rest. Test on open disks with holomorphic
$z$ in these data. The projection is
holomorphic there by the chart formula.
A closed set of actual points may be
designated as walls.

Use an actual launch over the $Z_0$
of (3). Require at the projections
$
      psi(Z_0)>=-n^(-0.008), quad
                       psi<=-3 " at walls".                 quad (24)
$
For an input window containing the
actual launch there is a continuous
test valued in $[0,1]$, subharmonic
on these disks, zero on the walls,
such that
$
       "launch value" >=e^(-E_0), \
       "output window count" <=e^(E_0), \
                        E_0=O(n^(5/6) ell^5).
$
The windows cover the positive set and
refer to all labels. Thus on a compact
bordered surface with $z$ holomorphic
inside, the covered boundary outside
the walls has harmonic measure at least
$e^(-E_0)$ from an interior launch.

We prove this by checking the changes
to the #am. In particular we must allow
a larger log upper bound on our scalar
than the available negative log precision.

#pagebreak()
= Raising the precision factor

Use
$
         U=n^(1.0152), quad T_0=n^(1.0085), \
              b_0=n^(0.0004), quad p=40 .
$
Choose a unitary frame in the two
coordinates $y$, writing them as $(v,w)$
with the $v$ direction given by (5).
Here $w$ is a base coordinate, and $v$
is unrelated to the labeled roots.
Over $cal(A)<=2$ set for $b>=b_0$
$
 D_b=T_0+U psi+
         av_theta log abs(f(v+e^(-b+ii theta),w)) .
$
The functions use the same sheet of the
chart and are defined on a neighborhood
of this compact part. As on page thirteen
of the #am these functions are continuous
with $-infinity$ allowed, plurisubharmonic,
and bounded above by $2U$. On fibers
where $f$ is not identically zero use
the local count $m_s$ of its roots
within radius $e^(-s)$ of $v$, with
multiplicity. Then
$
                    D_b-D_c=integral_b^c m_s dif s
                             quad (c>=b>=b_0).
$
On actual projections $D_(4U)<=0$ by
(7), since the derivative of $f$ costs
at most $exp(U+C h)$ there by (4).
On walls every $D_b<0$ by (24).

On the other hand $D_b>=T_0/2$ at $Z_0$
for $t/3<=b<=2t/3$ by (5), page twenty-four
and $U n^(-0.008)=o(T_0)$.

#pagebreak()
= An interior maximum

Use a geometric grid of $b$ starting
at $b_0$ with ratio $r_*=1.0001$ through
its first value above $4U$. On actual
projections put
$
                      Phi=max(0,max_b b^p D_b).
$
This is continuous. The last value cannot
give positive priority by monotonicity.
The first contributes at most $2 b_0^p U$.
At the launch we have
$
             Phi>10 b_0^p U
$
since $(t/b_0)^p=n^(0.016)$ and
$U/T_0=n^(0.0067)$. For all actual points
we have $Phi<=2 (5U)^p U$. This is the
use of the power $p$.

Take $gamma=kappa=10^(-9)$ and bands
$[P,(1+gamma)P)$ covering the priority
range from $10 b_0^p U$ through its
upper bound, with the same successive
ratio $1+gamma$. For one band and any
interior grid scale put
$
 h_b=frac(b^p D_b,P), quad d=frac(p P,b^(p+1)), \
                     R_l=e^(-(1+l kappa)b).
$
Every actual point in a band hence
has an interior maximizing scale.
For each such scale call it a launch.
At any actual projection with
$
         Phi<(1+2gamma)P, quad h_b>=1-11gamma
$
we have
$
     m_((1-10kappa)b)<1.04 d, quad
              m_((1+10kappa)b)>0.97 d .                    quad (25)
$
We check the constants because the
scale comparison now uses a high power.

#pagebreak()
= Majority and the witness surface

Apply the integral formula on page
twenty-eight from $b/r_*$ to $b$.
The first count divided by $d$ is
at most
$
      frac((1+2gamma)r_*^p-(1-11gamma),
                            p(1-1/r_*-10 kappa))<1.01 .
$
From $b$ to $r_* b$ use at most $1.04d$
on the first $10 kappa b$. The second
count divided by $d$ is at least
$
  frac(1-11gamma-(1+2gamma)r_*^(-p)-1.04 p dot 10 kappa,
                    p (r_*-1-10 kappa))>0.99 .
$
This proves (25).

Use (17) on page fifteen of the #am
with our $cal(A)$ in place of its
$cal(A)_*$ and $v,w$ in place of its
$y,t$. Thus require
$
     cal(A)<2, quad 1-10gamma<h_b<1.5 ,
$
more than $0.80d$ zeros at distance
less than $R_6$ and fewer than $1.35d$
at distance at most $R_(-6)$. Here
$psi>=-3$ by (4) and positivity of $D_b$.

Use the embedded coordinates consisting
of $z$ and the roots on $I$. Write $J_0$
for changing bounds $exp(C h)$. The
graph charts have a common radius at
least $1/J_0$ and derivatives bounded by
$J_0$. Two embedded points sufficiently
close on the scale $1/J_0$ over close
base coordinates use the same local
graph by the inverse bounds (1).

#pagebreak()
= Stability at a witness

Identify witnesses over the same $w$ on
the same chart sheet within $R_(-3)$ in
$v$. Even five times this distance gives
distance below $2R_6$ by disjointness
otherwise of the inner lists in one
outer list. Hence the quotient surface,
compact parts $K_0,K_1$ and relatively
compact domain $O$ work as on pages
sixteen and seventeen of the #am. Use
exactly the two rows of compact tests
there with our parameters. In particular
the launches project into $K_1$ by (25).

For the local root estimates on pages
seventeen and eighteen there use $U$ in
place of their $T$. The scalar has log
modulus at most $U$, and at a witness
at least $-U$ somewhere within $e^(-b)$
in the fiber. Thus for a sufficiently
small fixed radius $r=exp(-C h)$ we have
$O(U)$ zeros within $8r$ by Jensen and
a circle of radius between $3r,4r$ at
distance at least $c r/U$ from those
zeros. The Blaschke and Harnack proof
there gives a lower bound $e^(-n^C)$
on this circle. The truncated logs of
distances to the zeros are Lipschitz
with bound $e^b$. The zero-free part
and denominator terms have log modulus
gradient bounded by $O(U/r)$ inside.

Thus over movement of the averaging
center in a fiber by at most $r$, the
Lipschitz cost for $h_b$ is $J_0 e^b$
as before. The coefficient $b^p/P$
is polynomially bounded and $psi$ has
the required Lipschitz bound.

#pagebreak()
= Projection disks and area

Over $w$ displacements below $10e^(-V)$
for a sufficiently large fixed polynomial
$V>=1000U$, the matching to $e^(-100U)$
and stability of $h_b$ to $e^(-50U)$
follow as on page eighteen of the #am.
Indeed $exp(U+C h)$ for derivatives
of $f$ fits the choice of $V$, and the
polynomial multiplier of $D_b$ fits the
stability slack.

Apply pages nineteen through twenty-four
there with our embedded graph, bounds
$J_0$ and exponent $X_0$. Each spatial
box of side $e^(-C h)$ and each of the
specified windows on $I$ give at most
one sheet at the scale of the net by
(1). The chart count and fiber bound
are $exp(C X_0)$. The local polynomial
approximations to $f$ used there have
polynomial degree by the upper bound
$exp(U)$ and the target error $exp(-2V)$.
The number of disks per chart, neighbor
count and reciprocal net scale cost at
most $J_0$. Polynomial factors fit since
$h>=ell$.

Thus for the averaged embedded map
$Z_*$ on $O$ and the local sum $cal(R)$
of inverse squared disk radii with
cutoffs one has (21) there. In that
comparison $J_0 R_3$ and all derivative
errors still have the asserted slack
because $b>=b_0$ and $h=o(b_0)$ even
with our fixed small $kappa$. In
particular
$
                       integral_O cal(R)<=exp(C X_0).
$

#pagebreak()
= Carrying the boundary test

Pages twenty-five to twenty-seven of
the #am give for each Green pole $q$
in $O$
$
                     integral_O g_q cal(R)<=J_0 .
$
The local count per chart and a
polynomial bound for log inverse
disk radii are the inputs to the
occupation estimate. The map size and
its error still allow absorption since
$J_0 e^(-b/2)$ tends to zero.

Use there the bump average of $h_b$ on
representatives. The error against
any witness is at most $e^(-3 kappa b)$
by the Lipschitz estimate on page
thirty-one. Its mean at the boundary
from a launch is at least
$1-J_0 e^(-3 kappa b)$ by local submean
with the expected switch count from
the occupation estimate. The boundary
cutoff of page twenty-seven there has
mean at least $gamma$ as before.

For the spatial part $z_*$ of the average
use all squares $G_l (z_*)$. They meet
the four-column test there since $z_*$
has polynomial norm. Apply pages
twenty-eight through thirty-one there
with the same angular tolerances.
The bounds for the Green proof only
use the two area estimates, (21)
there, the short sections from stability
and the polynomial sector count of these
squares. All remain valid. In particular
the two costs for signs, log reciprocal
launch value and log window count, are
$
                O((X_0+sqrt(n X_0) ell) ell)
$
per band, with constants using the fixed
$gamma,kappa$.

#pagebreak()
= Attachments and scope

Finally use pages thirty-two through
thirty-four of the #am. The implication
(25) and the compact tests give the same
majority overlap and interior attachment
at every launch. The only change for the
root choices is the projection to $x=0$.
The difference of *every* actual square
from its projected square is bounded by
$exp(C h-S)$ by (6) and the chart formula.
This is below every inverse power used
there. Include $j$ itself, even though
the projected square is zero. The sign
test ignores choices at sufficiently
small squares, allowing the at most
three exceptional directions at the
end. Thus the pullback is continuous
and subharmonic on the indicated disks.
It vanishes where $Phi=0$, including
the walls. There are $O(ell)$ bands.
The maximum and iteration of page
thirty-four there give the conclusion
on page twenty-seven.

This argument allows changing charts,
but needs their common normal coordinate,
a retained list with good denominators,
the comparison (3), and the additional
test on page twenty-six with (24). For
example the #pj can supply some upper
bounds on other depths near a maximum
of the depth at $j$. It does not supply
all these hypotheses for an arbitrary
inactive charge.

In particular, a wall given by a depth
of $G_j$ on the original graph need not
be a wall detected by $psi$ on the
cone. Controlling this loss or giving
another way to stay in the tested
region is left open.
