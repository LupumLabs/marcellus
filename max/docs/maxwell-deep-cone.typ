#set document(title: "Coulomb contact cones without a strength margin")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain theorem]
#let ap = link("maxwell-active-pivot.typ")[pivot argument]
#let cc = link("maxwell-cone-capacity.typ")[cone capacity argument]
#let wc = link("maxwell-weak-collars.typ")[sphere collar argument]
#let cw = link("maxwell-critical-windings.typ")[stationary winding argument]
#let pc = link("maxwell-packet-curves.typ")[one-variable packet theorem]
#let ct = link("maxwell-contact-transfers.typ")[cyclic order]
#let mt = link("maxwell-majority-transfer.typ")[majority construction]
#let ps = link("maxwell-packet-surface.typ")[packet surface estimates]
#let pd = link("maxwell-projection-disks.typ")[projection disk estimates]
#let gl = link("maxwell-green-levels.typ")[Green level estimates]
#let ii = math.upright("i")
#let grad = math.nabla
#let card = math.op("card")
#let diam = math.op("diam")
#let pr = math.op("Pr")
#let dist = math.op("dist")
#let dc = $dif dif^c$
#let wedge = $∧$
#let dbar = math.overline(math.partial)
#let poly = math.op("poly")

= A distance much smaller than the other scales

Suppose one squared distance in a complex
Coulomb field is extremely small. On the cone
where it vanishes, delete this charge and allow
an arbitrary coefficient of its field column.
We prove a concentration estimate for the
remaining equations at inverse polynomial site
margins. All nonzero strengths are allowed.

We obtain a bound also on a path *near* the
cone, where the actual contribution of the
marked charge may be very large compared with
the residual field. On a large Green component
of a polar curve this excludes a substantial
contribution from any charge whose negative
logarithm exceeds
$
                 exp(C n^(5/6) log^C (n+2)) .
$
There is no such bound here on an inactive
charge's logarithmic distance.

The #cc gave concentration with a cost
exponential in the largest retained logarithmic
strength depth. To remove that dependence we
adapt the #wc. Its radius hypotheses exclude the
cone. We give the geometric and analytic arguments
needed here, including the vertex and the case of
a second very small distance. We use the analytic
transfer and Green estimates of that proof,
specifying the inputs and their verification.

These are paper results. A further result on pages sixty-five and
sixty-six counts exact zeros on the cone in
a single packet of signs at the same cost.

#pagebreak()
= Graph and cone

Let $n>=4$, $N=n+2$, $L=A log N$ with $A>=1$
fixed. Take real sites $p_i$ in the unit ball
of three-space. Any four distinct columns among
$
                  (1,p_i,norm(p_i)^2), quad (0,0,1)
$
must have least singular value at least
$e^(-L)$. Use nonzero complex charges normalized
by $abs(q_1)=max_i abs(q_i)=1$. Use bilinear
products and Hermitian norms, including the
induced norm on exterior powers. Write
$
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad u=z dot z, \
 G_l=1-2 b_l dot z+k_l u, \
 C_l=(z-u b_l,z times b_l), quad D_l=-log abs(q_l).
$
Choose $j!=1$. Take any list $S$ containing
$1$ and omitting $j$. Set
$
      v_l^2=G_l!=0 quad (l in S), quad v_1=1, \
   H_S=sum_(l in S) frac(q_l C_l,v_l^3), quad
              F_S=H_S wedge C_j .                            quad (1)
$
We allow either $G_j=0$ or $G_j$ small. No root
at $j$ is needed. A packet gives one open
half-plane through zero for each $v_l$.
Put $d_l=-log abs(G_l)$ with value $+infinity$
at a zero.

All estimates below are for sufficiently large
$n$ depending on $A$. Write $n^C$ for changing
polynomial bounds and $n^(-C)$ for their
reciprocals. Constants can depend on $A$.

#pagebreak()
= Concentration theorem

*Theorem 1.* There is a number
$
                 E=exp(C N^(5/6) log^C N)
$
with the following property. For $P>=E$
consider a continuous path in (1) with
$
           abs(G_j)<=e^(-P), quad norm(F_S)<=e^(-P) .        quad (2)
$
Then
$
                    diam z<=exp(-P/E) .                      quad (3)
$
On the whole path at most two labels other
than $j$ ever have $abs(G_i)<=n^(-C_1)$, for
a sufficiently large fixed $C_1$. This last
assertion includes labels outside $S$.

For (3) we allow enlargement of $C$ in $E$,
including to make $P/E$ large compared with
any fixed polynomial used in intermediate
bounds by first proving an estimate with a
smaller cost. We will in fact have (3) with
$E$ replaced on the right by $sqrt(E)$.
The constants do not depend on $P$ or on the
strengths.

For $G_j=0$ the statement applies on the
exact cone, even at its vertex. For the full
field $H$ with all distance roots nonzero,
$H wedge C_j=F_S$ when $S$ is the whole list
other than $j$. Thus (2) holds on that graph
if $abs(G_j)<=e^(-P)$ and
$norm(H)<=e^(-2P)$, by the polynomial position
bounds of the #pa.

#pagebreak()
= Green application

Use the normalization of the polar curve in
the #gc. Take one mark per physical equilibrium,
let $g$ be the sum of their positive Green
functions on a regular domain
$Omega={norm(H)<r}$ with $1<r<2$, and use regular
levels
$
             F_0>=e^(c n), quad F_1>=e^(c n) F_0
$
for any fixed $c>0$. Let $B_1$ be a component
of $g>F_1$ with $diam z(B_1)>=n^(-C_2)$ for
a fixed $C_2$, contained in a component $B_0$
of $g>F_0$.

*Theorem 2.* For $E$ as in Theorem 1, every
$j$ with $D_j>=10 E$ satisfies throughout
$B_1$, for all sufficiently large $n$,
$
           norm(frac(q_j C_j,v_j^3))<e^(-a_j), \
                  a_j=min(D_j/5,e^(c n/2)) .                 quad (4)
$
In particular such a label has contribution
below $e^(-E)$. This holds on all complex
sign sheets in this component, irrespective
of the other strengths. There is no assumption
that the real equilibria are simple.

We will use the probability estimate
$
 pr lr([inf norm(q_j C_j/v_j^3)<=e^(-b)])
                              <=frac(a+C log N,b+C log N)   quad (5)
$
for Brownian motion up to exit from $B_0$
starting at contribution at least $e^(-a)$,
for $0<=a<b$. This is (R) on page thirteen
of the #link("maxwell-active-shells.typ")[active shell estimates].
It follows by stopping the harmonic log
modulus of a unit functional attaining the
initial norm. The upper bound is polynomial
on the whole domain by the #pa.

#pagebreak()
= Coordinates resolving the vertex

For $l!=1$ put $y_l=b_l/k_l$ and
$G_l=k_l (z-y_l) dot (z-y_l)$. On the exact
cone use
$
     z=y_j+Psi(w), quad
     Psi(s,t)=(s^2-t^2,ii (s^2+t^2),2s t), quad w=(s,t) .
$
The map is onto, two to one off the vertex
and satisfies $norm(Psi(w))=sqrt(2) norm(w)^2$.
These follow from recovering $s^2,t^2,s t$
by linear combinations. Every continuous path
on the cone lifts, using the covering on each
open interval off the vertex and the norm
identity at each visit to it. The surface
with coordinates $w,(v_l)_(l in S)$ is smooth
over $w$, since all its retained radicals
are nonzero. We will use the vector
$
                  Y=(1,s,t,s^2,s t,t^2) .
$
Here $u=2 y_j dot z-norm(y_j)^2$, so $z,u$
and all $G_l$ are linear in $Y$ with polynomial
coefficients. Euclidean coordinates on
the surface locally mean $w$.

Three different descriptions will be used.

+ Near an extra contact, use the *direction*
  of $Psi(w)$ and the small squared distance.
+ To control signs of very weak charges, take
  a linear projection in the $w$ plane. The
  lines of this projection avoid a degeneracy
  at the vertex.
+ For local integration use both coordinates
  and all small denominators simultaneously.

#pagebreak()
= Compactness and independence

In (1) with $abs(G_j)<=n^(-C_0)$ and
$norm(F_S)<=3$, taking $C_0$ sufficiently
large, one has
$
 norm(z)+abs(u)+max_l abs(G_l)<=n^C , \
  card{l!=j:d_l>C log N}<=2, \
         abs(q_l/v_l^3)<=n^C quad (l in S) .                 quad (6)
$
This also holds on every subarray retaining
the anchor $1$, with the contact count for
the full geometry.

Here are the details from the compactness
argument on pages nine and ten of the #cc.
For $M=max(1,norm(z),abs(u))$ sufficiently
large in polynomial units, the columns with
$abs(G_l)/M$ sufficiently small in inverse
polynomial units include $1,j$. By pages
four through six of the #pa there are at
most three, and the corresponding $C_l/M$
have a polynomially bounded left inverse.
The other terms in $H_S$ cost $n^C/sqrt(M)$
in all. The anchor of strength one forces
$
       dist(H_S,CC C_j)>=M n^(-C)-n^C/sqrt(M),
$
while $norm(C_j)>=M n^(-C)$, excluding this
range. At polynomially bounded positions the
same finite contact estimate gives the count
and independence with polynomial costs for
two or three small columns. In this case use
$norm(F_S)=norm(C_j) dist(H_S,CC C_j)$ to
bound the coefficients in the small list.
When only $j$ is small the other denominators
already suffice. This proves (6), including
compactness on the exact cone for fixed
nonzero retained charges.

#pagebreak()
= The ruling at another contact

For $l!=1,j$ put $h_l=y_l-y_j$,
$r_l=norm(h_l)^2$. Include an auxiliary symbol
$*$ with $y_*=0$, $k_*=1$, $G_*=u$ and the
same conventions. All lengths here and their
inverses are polynomially bounded. On writing
$z=y_j+lambda D$ with $D=Psi(x)$ for homogeneous
direction $[x] in CC PP^1$ we have
$
       G_l=k_l (r_l-lambda B_l), quad B_l=2 h_l dot D .
$
Fix an extra contact index $i!=1,j$.
Use $xi=G_i$. Then
$
        lambda=frac(r_i-xi/k_i,B_i), \
      G_l=a_l+b'_l xi, quad
        a_l=k_l frac(r_l B_i-r_i B_l,B_i),
      quad b'_l=frac(k_l B_l,k_i B_i) .                      quad (7)
$
Use also $a_1=1$, $b'_1=0$.
In the range (6) with $abs(xi)$ sufficiently
small in inverse polynomial units we stay
away from the vertex. We also stay at least
an inverse power from the two projective
zeros of $B_i$, by the bound on $z$ and the
formula for $lambda$ with unit $x$.

Use a unitary change placing one of those
two zeros at infinity and write the direction
parameter as $t$ in the resulting affine
chart, distinct from the spinor coordinate
above. On this part $t$ is holomorphic and
polynomially bounded. The formulas for
$z,a_l,b'_l$ and their fixed-order derivatives
have polynomial bounds.

#pagebreak()
= Separation of the marked points

The numerators in (7) for $l!=1,i,j$ including
$*$ are binary quadratics with two simple
zeros each. All these zeros and the two
zeros of $B_i$ have inverse polynomial
projective separation. To see this use the
real vectors
$
        u_l=h_l/r_l .
$
The quadratics are nonzero real-vector
evaluations on $Psi$ up to real factors.
The vectors, before scalar factors, are
$u_i-u_l$ and $u_i$. Their lengths have
polynomial inverse bounds, as do the areas
for every pair from this list.

Indeed an inversion on augmented site columns
first translates the center to zero and
then exchanges the two scalar entries.
Rescale each new finite column to first entry
one. The column of the center goes to infinity
and vice versa. These linear changes and
column scalings have polynomial costs since
all gaps have inverse polynomial bounds, also
after inversion. Apply this first at $p_1$
and then at $y_j$. We obtain the finite sites
$u_l$, including $u_*$ and zero, with the
column at infinity. The four-column bounds
with infinity imply the triangle bounds by
eliminating the scalar last row.

For a real unit vector $a$ the quadratic
$a dot Psi(x)$ has discriminant of modulus
four, in the displayed coordinates. This
gives separated roots and a uniform lower
bound on the factor with unit linear factors.
Two independent real rows of the stated
quality cannot both be very small on
$Psi(x)$ for unit $x$. They would put this
null vector close to the complex span of
their real normal. This proves the separation.

#pagebreak()
= Directions for a stationary trial

The two zeros of $a_l$ for each $l!=1,i,j,*$
will be the marked points of $l$. Take them
for the desired list of labels. They have
polynomial affine moduli and inverse polynomial
separations, including from the roots for $*$
and the denominator as just proved.

On a circle of radius $2r$ about any such
point take $r=n^(-C_3)$ sufficiently small
that all disks of radius $100r$ are disjoint
and avoid the other excluded points. For every
list of at most $k=ceil(C_4 log N)$ marked
labels, outside arc fraction $e^(-c k)$,

+ all $a_l$ for $l!=i,j$ including $*$, and
  their reciprocals, have polynomial bounds,
  as do the inverse pairwise gaps of the slopes
  $b'_l/a_l$,
+ every nonempty sublist $I$ of these marked
  labels satisfies, for arbitrary branches,
  $
     abs(sum_(l in I) frac(plus.minus q_l,sqrt(a_l)))
           >=e^(-C k^6 log N) max_(l in I) abs(q_l) .         quad (8)
  $

For the slope gaps clear denominators. For
$l,m!=1,i,j$ the numerator of
$a_l b'_m-a_m b'_l$ after removing polynomially
controlled factors is $r_l B_m-r_m B_l$.
With the anchor it is $B_l$. Each such
quadratic has the same simple-root and size
bounds as before. Exclude sufficiently small
inverse polynomial disks about these extra
roots, which need no mutual separation.
Choose their exponent after $C_4$.

#pagebreak()
= A one-variable input

We recall why (8) has this precision.
Factor out the common square root of the
denominator. Each remaining quadratic has
two finite distinct zeros with inverse
polynomial separation from the zeros of
all others. Its leading coefficient has a
polynomial inverse bound by separation at
infinity. As in pages ten and eleven of the
#cw, normalize the coefficients of the sum
by their maximum modulus. On disks with
fixed enlargements avoiding all the roots,
small enough to put each chosen radical in
a fixed half-plane, this function takes any
one value at most $C k^5$ times.

We use here and below the #pc. For a sum of
$O(n)$ terms with bounded-degree rational
coefficients times inverse first or third
powers of square roots of bounded-degree
rational functions of one variable, it gives
at most $n^C$ isolated solutions per packet
after subtracting a constant. One may extract
rational factors and impose half-planes on
the remaining radicals. Total divisor and
common pole degrees are $O(n)$ in these
applications. For (8) use the $C k^5$ estimate
there for $k$ terms. No branch is constant
in (8) by the unshared singularities.

On a unit disk with valence $v$, the supremum
of the modulus on the half disk is at most
$e^(C v)$ times that on the inner eighth.
Indeed the angular average of
$log abs(g-e^(ii theta) M)$ for $M$ the
latter supremum is $log max(abs(g),M)$.
By Jensen the increase of its radial mean
from $1/8$ to $3/4$ is at most $v log 6$.
Use the Poisson upper bound on the half disk
after subtracting $log M$.

#pagebreak()
= Moving the lower bound

Connect the test disk for (8) to within a
small inverse power of a root belonging to
a largest coefficient. There its term dominates
on every sheet. A chain of $O(k log N)$
overlapping disks suffices, keeping their
fixed enlargements free of roots. Use a line
with small circular detours and integrate
reciprocal distances to the roots as in
page eleven of the #cw. More generally on
the sphere with $O(n)$ excluded points and
endpoint clearances and disk sizes at least
$e^(-b)$, $b>=log N$, one may use $O(n b)$
disks by the paths on pages five and six of
the #wc. No pairwise gap is needed for this
latter fact. One can detour a geodesic around
the union of disks of radius $e^(-b)/(100 N^2)$,
at total detour length bounded by their
circumferences. Off them the integral of each
reciprocal distance is $O(b+log N)$.
Use small enough fractions of the local
clearance in taking successive steps.

By the growth bound we get log supremum
at least $-C k^6 log N$ in an inner eighth
on the test circle, covered by a bounded
number of such disks. Divide out the Blaschke
factors of the zeros in radius $3/4$ in each
rescaled disk. After division and normalization
by a common polynomial upper bound, Harnack
gives the same type of lower bound on the log
modulus of the quotient in the half disk.
Excluding disks of rescaled radius $e^(-C' k)$
at the zeros proves (8). There are only $3^k$
coefficient choices to test, absorbing signs,
so the excluded fraction is as claimed.

#pagebreak()
= A deep second contact

Before constructing any sign weight, fix a
sufficiently large polynomial $T=n^C$. Its
power will depend only on site costs and may
be increased for the following assertion.
For any $i in S$ other than $1$, on the set
$
        d_j>=4T, quad d_i>=T/2, quad
                               norm(F_S)<=e^(-2T)              quad (9)
$
every continuous path has $z$ diameter at
most $exp(-sqrt(T)/4)$. This includes $G_j=0$.
The assertion does not impose any further
bounds on other retained depths.

To prove it consider the exact pair conic
$G_j=G_i=0$, given by (7) with $xi=0$.
On the normalization in its parameter $t$
take the scalar
$
 R_i=det lr((sum_(l in S without {i})
            frac(q_l (z-u b_l),v_l^3),
                                z-u b_j,z-u b_i)) .           quad (10)
$
Here $v_1=1$ and the other squared distances
are $a_l$. The determinant uses the first
blocks only. At infinity on this conic,
the term of the anchor dominates on every
branch, with a polynomial quantitative bound.

In fact near a zero of $B_i$, with unitary
local representatives for the direction,
$z=y_j+lambda D$, $lambda=r_i/B_i$, and
$u=2 y_j dot z-norm(y_j)^2$. At the zero
$D$ is nonzero null and perpendicular to
$y_i-y_j$. We have
$
             abs(y_j dot D), quad abs(det(D,b_j,b_i))
                                              >=n^(-C) .
$

#pagebreak()
= Lower bound on the conic

For the two inequalities use a real orthonormal
frame with first axis along $y_i-y_j$ and
second in the plane spanned by $y_i,y_j$.
The second and third entries of $D$ have
equal modulus bounded below, and the rows
$y_i,y_j$ have polynomial independence by
the translated site margins. The two lower
bounds persist near the zero. The anchor
determinant is $u^2 det(z,b_j,b_i)$ up to
the charge of modulus one, hence has size at
least $n^(-C) abs(lambda)^3$ for sufficiently
large polynomial $abs(lambda)$. The other
$abs(G_l)$ there are at least
$n^(-C) abs(lambda)$ by the marked point
separations, giving the dominance.

Take disjoint inverse polynomial disks at
the marked points, with fixed enlargements
still disjoint, away from the zeros of $B_i$.
On the polynomially bounded part separated
from these latter zeros that will be used,
cover the complement of the inner marked
disks by $n^C$ ordinary disks with fixed
enlargements avoiding the singularities.
In their inner eighths the supremum of (10)
is at least $e^(-n^C)$ by the path and
valence argument above from the dominance
circle. In a disk about a marked point of
one retained label, use a coordinate $v$
whose square is displacement from that point.
Then $v^3 R_i$ is holomorphic with polynomial
upper bound. The same lower bound on the
supremum holds in an inner eighth, by using
a test disk on an annulus there. Enlarge
the ordinary cover to meet these inner disks.

#pagebreak()
= Transfer to the near pair

There are at most $n^C$ zeros on each smaller
disk. At a mark extract the factor $v$ from
the vanishing root, keeping the remaining
unit in a fixed half-plane, and apply the
#pc with the bounded degree substitution.
The estimates by Blaschke factors and Harnack
therefore show that
$
                    abs(R_i)<=e^(-T/4)
$
requires distance in $t$ at most
$e^(-sqrt(T))$ to a list of at most $exp(C n)$
points, including all choices of signs. Indeed
outside such disks every factor on the half
disk costs at most $C sqrt(T)$ in negative log
modulus, also in the square root coordinate
after increasing the constant. Here $T$ has
large enough power for the fixed polynomial
losses above.

At a point of (9) first correct to $G_j=0$
within $n^C e^(-2T)$ continuously. For
$Z=z-y_j$, give the real matrix of its real
and imaginary columns equal singular values,
both the smaller one. Namely for this matrix
$M$ of full rank and smaller singular value
$d$ use $d M (M^top M)^(-1/2)$, and zero
otherwise. This is continuous and changes
the matrix in Frobenius norm by at most
$sqrt(abs(Z dot Z))$ by the two by two Gram
formula. The corrected point is far from
the vertex in inverse polynomial units by
$G_i$ small. Formula (7) gives a continuous
$t$ and changing $xi$ to zero moves $z$ by
at most $n^C e^(-T/2)$. The bounds on $t$
and separation from zeros of $B_i$ follow
from (6), (7), since only the position
bound is needed.

#pagebreak()
= Diameter and fixed signs

If at this $t$ some retained $abs(a_l)$,
$l!=i$, is below $e^(-3 sqrt(T))$, the
parameter is within $e^(-sqrt(T))$ of a
marked point. Otherwise continue the roots
near their actual values to the exact pair,
omitting the $i$ term entirely. The determinant
in (10) at the original point is bounded
by $n^C norm(F_S)$, by taking the exterior
product with $C_i$ and projecting to the
first three coordinates. The correction
costs at most
$
                  exp(-T/2+C sqrt(T)+C log N)
$
by differentiation of the retained terms
with the other squared distances bounded
below by $e^(-3 sqrt(T))/2$ on the short
segment. Thus the list on the preceding page
applies also here.

The connected image in $t$ lies in one
component of this union of disks. The number
of centers including all marked points is
at most $exp(C n)$, so the diameter is at
most $exp(-sqrt(T)/2)$ by choosing the
power of $T$ large. Returning by (7) proves
the assertion about (9).

On such a connected path, all retained roots
except at most two have fixed local references.
Indeed at the first point use (6), and the
position variation then gives relative change
below $1/100$ on those ordinary labels.
Moreover all components of an open region
of the exact cone satisfying (9) and meeting
one packet fit together in $n^C$ packets.
To see this, split the starting root
half-planes into sectors of width $pi/8$
and allow arbitrary directions at up to
two labels. The joint sector lists cost
$n^C$ since the $G_l$ are linear in $Y$.
Use a real hyperplane arrangement with all
faces included. This argument also allows
a further angular error of $1/100$.

#pagebreak()
= Where we will need an integral

We now work entirely on the exact cone.
Let
$
 f=1/2 log lr(( norm(F_S)^2+
                e^(-2P) sum_(l in S) abs(v_l)^(-2))) ,
       quad T_f=dc f .
$
Use $dif^c=ii (overline(partial)-partial)/(2pi)$.
This $f$ is smooth plurisubharmonic, bounded
below by $-P$ by the anchor. For a linear
map $A'$ on the six coordinates of $Y$ with
$norm(A')<=1$, $norm((A')^(-1))<=e^U$,
$1<=U<=n^C$ with any prescribed fixed power,
set
$
       beta=dc log norm(Y)+dc log norm(A' Y),
                         quad S_f=T_f+beta .
$
We prove uniformly on each packet
$
  integral_(f<=0, max_(l in S) d_l<=3T)
                ((1-f) beta+T_f) S_f <= cal(E),              quad (11)
$
where the packet restriction is understood
and throughout the proof
$
              cal(E)=exp(C N^(5/6) log^C N)
$
can increase, independently of $P$. Choose
the final $E$ larger than all needed fixed
powers of these costs. We use $P>=E$.

We will construct on $f< -T_0$ a continuous
nonnegative plurisubharmonic function for
any input packet, at least one on that packet
when $max_(l in S) d_l<=3T$, bounded by
$cal(E)$ and positive in at most $cal(E)$
packets. Here $T_0$ is a precision with
$log T_0<=C N^(1/3) log N$. The cost of the
moderate range will be polynomial in $T_0$
and $n$, per packet.

#pagebreak()
= The visible list and the model list

Use the following choices from (10) of the
#wc. Put $B_0=N^(2/3) log^3 N$. For a large
fixed $c$ there are
$
    n^c<=R, quad log R<=C_c N^(1/3) log N,
                  quad R<=W<=2R , \
   I={l in S:D_l<=W}, quad S_0={l in S:D_l<=n^c R}, \
   U_0=S without S_0, quad
     card(S_0 without I)<=C N^(2/3), \
                  D_l>=W+R/(2N) quad (l in S without I).      quad (12)
$
Indeed use $ceil(N^(1/3))$ consecutive
intervals $(R,n^c R]$ starting with $R=n^c$,
selecting one of smallest occupancy. Take
the left endpoint of an empty half-open
subinterval of $[R,2R]$ among $2N$ equal
ones, with right end included in the test.
We choose $c$ finally after all fixed powers
in the construction of $T_0=poly(n) R$.

Use the graph of $S_0$, called the retained
list in the model construction. We will first
test the labels in $I$, called visible.
Throughout this part we require
$
 norm(Y)<n^C, quad norm(F_(S_0))<e^(-3R), \
 d_l<2a_0 quad(l in S_0), quad
                      d_l<2a_1 quad(l in U_0),                quad (13)
$
with $a_0,a_1$ fixed polynomials independent
of $c$, $a_1$ large after $a_0$, $a_0$ large
after $T$. Take the position bound larger
than the one in (6), also in spinor coordinates.

#pagebreak()
= The field for visible signs

On (13) and slightly larger regions
$
             norm(F_I)<=exp(-W-R/(3N)) .                      quad (14)
$
Indeed $S_0 without I$ costs at most
$n^C exp(-W-R/(2N)+4a_0)$ by (12).
Throughout, the slight enlargements allow
replacing $3R$ by $5R/2$, the depth bounds
by three times their respective parameters,
and the polynomial position bound by twice
that bound. The gap in (12) suffices since
$R/N$ is larger than all the required powers.
The labels omitted from the model cost
at most $exp(-n^c R/2)$ where their roots
are restored with these depth bounds.

Fix any visible label $i!=1$. We need
a sign estimate on the part with
$
           d_i>K=C_5 (sqrt(N)+log^8 N) log N .
$
Use a sufficiently large fixed $C_5$. Start
in any one visible packet. On this open
part of the enlarged region run a finite
chain of analytic disks with closed images
there. Each step starts at the disk center
and runs to its boundary by projected
Brownian motion. Disk choices and early
stops may depend measurably on the history.

For every fixed $C_6$ the endpoint, except
for probability $n^(-C_6)$, belongs to a
common list of
$
                        exp(C log^3 N)                       quad (15)
$
visible angular packets of tolerance $pi/8$.
We next verify the winding proof of this
fact in these coordinates. The constant
in (15) may depend on $C_6$.

#pagebreak()
= Potential on the exact cone

Use
$
        V=sqrt(u) sum_(l in I) q_l/v_l .
$
Adjoin the root on each disk, on the normalized
cover, carrying the choice between steps.
The projected exit law is unchanged by uniqueness
for the Dirichlet problem. If $u$ vanishes
identically on a disk use zero there.
For $l in I$ write $a_l'=q_l/v_l^3$ in this
paragraph, and adjoin a free coefficient
$a_j'$ so the full sum with this column has
norm $dist(H_I,CC C_j)$. This is at most
$n^C norm(F_I)$ by the two small contacts
and their independence in (6).

Let $A_0',B',C'$ be the sums of $a_l'$,
$a_l' b_l,a_l' k_l$ including the free term.
The following identities hold on each sheet,
$
 sum_(l in I) q_l/v_l=A_0'-2 z dot B'+u C', \
 dif V=(A_0'-2 z dot B') dif sqrt(u)
                               +sqrt(u) B' dot dif z .         quad (16)
$
In the first identity the extra contribution
is $a'_j G_j=0$. In the second use
$dif G_j=0$ on the cone when differentiating
the sum before adding the free coefficient.
Thus (16) uses only pointwise choices.
The small vector is
$
               (A_0' z-u B',z times B') .
$
Write $B'=lambda z+B''$ with $B''$ Hermitian
orthogonal to $z$. We have $norm(z)>=n^(-C)$
by $G_j=0$, so
$
     norm(B'')+abs(A_0'-lambda u)<=n^C norm(F_I) .
$

#pagebreak()
= Stationary values in one variable

In (16) the $lambda$ terms cancel since
$z dot dif z=sqrt(u) dif sqrt(u)$.
The remaining coefficients are bounded by
$n^C norm(F_I)$ even at $u=0$. The expected
squared variations of $z,sqrt(u)$ along
the disk chain are polynomially bounded by
the martingale square identity, telescoping
across the steps. Hence with probability at
least $1-exp(-c' R/N)$ the potential stays
within half
$
                         eta=exp(-W-R/(8N))
$
of its starting value throughout, by (14),
(16) and the martingale maximal inequality.

At a typical parameter $t$ of page nine,
fixed for the moment, use $w'=v_i$ and
$xi=(w')^2$. Fix the branches at every
visible label except $i$ and a prescribed
list of at most $k$ marked labels, and choose
a branch of $sqrt(u)$. All except $w'$ are
holomorphic units in $xi$ on
$abs(w')<=e^(-K/20)$ by (7). For a word
$sigma$ of signs at the listed labels let
$V_sigma (w')$ denote the corresponding
potential. At a possible endpoint over this
$t$,
$
   abs(w')<=e^(-K/2), quad abs(V_sigma' (w'))<=eta/2             quad (17)
$
where the prime is differentiation in $w'$.
Indeed in the $w'$ direction $z,sqrt(u)$
have polynomial derivative bounds there by
(7), so use (16). This derivative is ambient
to the cone, without requiring the disk
image to contain the ruling.

#pagebreak()
= The critical value count

For any prescribed $V_*$ at most $C n$ words
can have a witness with
$
    0<abs(w')<=e^(-K/2), quad
       abs(V_sigma (w')-V_*)+abs(V_sigma' (w'))<=eta .          quad (18)
$
We give details to check the use of the
stationary value bound on pages twelve
through seventeen of the #cw. By (7),
$
 (w')^2 sqrt(u) V_sigma' =
     -q_i a_*+(w')^3 sum_(l in I without {i})
       frac(q_l (b'_* a_l-a_* b'_l),v_l^3) .                 quad (19)
$
The expression on the right is holomorphic
and polynomially bounded in the disk
$abs(w')<=e^(-K/20)$. Some coefficient
through degree $2n+1$ has modulus at least
$e^(-C n log N)$. Indeed the odd coefficients
from degree three, divided by
$binom(-3/2,l)$ at step $l$ from zero, are
moments on the slopes from page nine.
The weight at the anchor is $q_1 b'_*$,
of modulus at least $n^(-C)$ by the slope
gap with the anchor and the bound on $a_*$.
Use the inverse Vandermonde by interpolation.
Consequently (19) has at most $C n$ zeros
inside $abs(w')<=e^(-K/8)$. At some point
within a quarter of that smaller radius its
modulus is at least $e^(-C n K)$ by Cauchy,
and each such zero costs a factor $e^(-c' K)$
there by its Blaschke factor on the larger disk.

#pagebreak()
= Splitting the words

On some circle of radius
$e^(-2K/5)<=r'<=e^(-3K/10)$ the oscillation
of $log abs(V_sigma')$ is at most $K/100$.
Divide (19) on the disk of radius $e^(-K/8)$
by its Blaschke factors and a polynomial
upper bound. The negative log modulus of
the quotient is harmonic, at most $C n K$
somewhere in the quarter disk. Harnack
bounds its oscillation on any candidate
circle by $C n K r' e^(K/8)$. Each linear
factor of a Blaschke numerator or denominator
has log oscillation with bounded integral
in $dif r'/r'$ by scaling. The remaining
root $sqrt(u)$ has bounded log oscillation
by (7). Average and use $K^2>>n$, increasing
the constant in $K$.

Take a group of successful words with at
least one differing sign. Let $delta$ be the
largest strength modulus on which they differ.
Compare every word to a reference word from
the group. Each potential difference is a
constant plus an error of modulus at most
$delta n^C abs(w')^2$ with derivative at
most $delta n^C abs(w')$, by (7). Split
the group by fixing all signs above an empty
logarithmic gap of width $K/(30(k+1))$ in
$
                 [delta e^(-K/30),delta] .
$
Use the open gap, fixing at the upper end too.
At all witnesses the reference derivative
has modulus below $delta e^(-9K/20)$, since
$eta<=delta e^(-2K)$. Its values at witnesses
in different children differ by at least
$delta e^(-K/20)$ by (8), including the common
$sqrt(a_*)$ factor. Here $K$ dominates
$k^6 log N$ with the required constants.

#pagebreak()
= Charging the derivative zeros

On the chosen circle for the reference we
have $abs(V')>2delta e^(-K/5)$. Otherwise
the maximum is at most $M=delta e^(-K/6)$.
The polar part $c'/w'$ of $V$ then has
$abs(c')<=(r')^2 M$ by Laurent integration,
and the holomorphic part has derivative
bounded by $2M$ in the disk. At any witness
$abs(c'/w')<=3M abs(w')$ by the derivative
bound there. The separated values would be
impossible.

Choose a regular threshold $theta$ between
$delta e^(-K/5)$ and twice that value. On
each component of $abs(V')<theta$ in this
circle the derivative maps properly to its
disk with some degree $b'>=1$. The components
are compactly contained away from the pole.
The oscillation of $V$ on each is at most
$C(b')^2 r' theta$ by (17) of the #cw.
Indeed there are at most $2b'-2$ ramifications
by the Euler characteristic formula for
a planar domain with at most $b'$ boundary
circles. Lift a star in the target joining
the branch values and the images of two
tested points. Its preimage is connected by
monodromy about the branch values. A path
on the lifted tree of segments has variation
of $V'$ at most $C(b')^2 theta$. Integrate
$dif V=dif(w' V')-w' dif V'$.

Thus components with witnesses cannot serve
two children. Rouché preserves the derivative
count on them on changing words within the
group. The next components containing witnesses
stay inside the preceding ones by the gap,
the derivative error and the old circle bound.
Thus the total number of terminal words is
bounded by the initial $C n$ zeros, proving
(18), with a singleton immediate.

#pagebreak()
= Disk chains and parities

For clarity we describe the use of (18) in
the probability argument of pages nineteen
to twenty-six of the #cw. The parameter $t$
in (7) along the chain is planar Brownian
motion up to a change of clock and stopping,
by the common quadratic variations of its
two harmonic coordinates with zero cross
variation. This holds across the joins,
allowing constant segments. Extend it by
independent Brownian motion up to exit from
a polynomial disk containing all the tested
positions and marked disks well inside.

Use a trial at first entry into a radius $r$
disk of a new marked visible label, ending
at first exit from its concentric double.
Use either of its two points, whichever comes
first. Omit the possible initial label.
In a batch of $k$ completed trials the chance
of survival of the original motion through the
batch is at most $exp(-c' k)$.

Indeed use the free planar path. Conditional
on its parts outside the trial segments,
including their endpoints but excluding
durations, the parities about the respective
centers are independent with both probabilities
bounded below by an absolute constant. This is
the strong Markov property with the trial
kernels disintegrated at the endpoints. The
two lifts of an endpoint by the square root
relative to the center have Poisson densities
on a disk bounded above and below at starting
relative radius $1/sqrt(2)$. Avoiding the
concentric $e^(-K/2)$ disk during each such
trial preserves a constant lower bound, by
the annulus probability $O(1/K)$ and the
Poisson bound after reaching the small disk.

#pagebreak()
= Limiting the visits

A label is affected if its small disk about
either point is hit before completion. Apart
from the initial label, the probability of
at least $epsilon k$ affected trial labels
is at most $(frac(C k log N,K))^(ceil(epsilon k))$
for any small fixed $epsilon>0$. At each new
small disk hit, all other labels are at least
$r$ away. Use the annulus probability up to
the large disk exit for the at most $k$
already tried labels and again upon each of
the at most $k$ future first entrances.
This also accounts for returns between trials.

Except on this event and the small exceptional
events of (8), (17) and the potential variation,
consider a surviving path. The trial list is
known at the last entrance, so the last endpoint
is typical except for the stated small probability
by its Poisson density. Condition further on
hit or avoidance during each trial. For each
unaffected label the continued radical agrees
up to a near-one factor with a continued
$sqrt(a_l)$, since (7) has relative error
at most $e^(-K/3)$ along this path. Each
unaffected trial therefore supplies one
independent bit, up to the fixed exterior
data. Other trial disks do not meet its zeros
or poles. The bits outside trials are fixed
except for the affected and initial labels
and the sign of $sqrt(u)$.

By (18) with the batch starting potential,
the conditional probability of the necessary
endpoint test is at most
$
            C n 2^(epsilon k+2) (1-c')^((1-epsilon) k) .
$
These estimates use the free path, bounding
the event of survival without conditioning
on it. Choose $epsilon$ small and $C_4$ large.
This proves the batch bound. Restarting from
completed batches gives $O_(C_6)(log N)$
distinct disk visits except for probability
at most $n^(-C_6)/2$.

#pagebreak()
= From visits to a list

The subdivision argument for (22) of the
#cw now gives $O_(C_6)(log^3 N)$ visited
occupied squares on all dyadic scales, with
the remaining failure probability $n^(-C_6)/2$.
Use a square of polynomial side covering the
large disk, bisecting both axes until the side
is between $r/10$ and $r/5$. Occupation means
containing an assigned marked point. A visit
is to the tenfold enlargement. At one scale
of side $l$ start an attempt at a new visit
and run to exit from the disk of radius $100l$
there, continuing the planar motion as needed.
Only boundedly many squares at that scale
can be newly visited per attempt. The conditional
chance of reaching the $r$ disk at a point in
the selected square is at least $frac(c',log N)$
by the harmonic logarithm. Use distinct assigned
points on successive attempts. The conditional
exponential bound on failures gives
$O_(C_6)(log^2 N)$ attempts per scale, allowing
one unfinished attempt.

Record the visited subdivision tree and one
parity bit for each unvisited occupied leaf.
Outside its enlargement the factors $t-a$
for its points $a$ are within a small relative
factor of the corresponding factor for its
center. Thus one bit fixes all their parities
from the endpoints. Visited leaves at the
smallest scale contain at most one point,
which may use a free sign. Include the common
denominator parity, the sign of $v_i$ and
free signs at the initial or final trial
disks. For the other labels use the correction
near one in (7). Record the two $t$ endpoints on a grid of
sufficiently small inverse polynomial mesh.
The root factors for the unvisited leaves and
the denominator have inverse polynomial
clearance there. Resolve initial boundary
ambiguities by subdividing the input
half-planes into sectors of width $pi/8$,
at cost $n^C$ by the linear tests on $Y$. This
is the recording step on pages twenty-five
and twenty-six there, proving (15).

#pagebreak()
= A visible plurisubharmonic test

On (13) there is, for every prescribed visible
packet, a continuous nonnegative plurisubharmonic
function $V_0$ with
$
  V_0<=poly(n), quad V_0>=1 quad "on the packet" ,
$
and positive in at most $exp(C B_0)$ visible
packets with angular slack after subdivision.
Its Lipschitz cost in local charts is at most
$exp(poly(n)R)$. The first polynomial is
independent of $a_1$.

Here are details of the passage from (15), as
on pages nineteen to twenty-two of the #wc.
On $d_i>K$ use a continuous payoff between
zero and one, equal to one in the output
windows of (15) and zero outside windows of
radius $pi/6$. Iterate the infimum of averages
on analytic disks centered at the point in
the enlarged open region, including constant
disks. The decreasing limit is plurisubharmonic.
Indeed translating disks in the two spinor
coordinates, with radicals continued by ratios
near one, gives upper semicontinuity by reverse
Fatou. The disk inequalities follow by taking
limits. To approximate each infimum measurably,
for each rational upper threshold cover the
eligible points by local translating disks
meeting that threshold. Take a countable subcover
and use the first available rule on a rational
mesh, as on page nineteen there. Iterating
backwards gives the infimum to any prescribed
accuracy by disk chains. Thus the limit is at
least $1-n^(-C_6)$ in the input packet by (15).

Average by small translations of radius
$exp(-poly(n) R)$ with a smooth radial density,
on $d_i>3K/2$ in (13). This retains the lower
bound by submean, enlarges windows to at most
$pi/5$, and gives the stated Lipschitz cost
by differentiation of the density.

#pagebreak()
= The cyclic weight

On the visible labels take the #ct, restricted
by shortcutting after up to two deletions away
from $1$. It has $C N^(2/3)$ crossings for
each modulus threshold and for argument cuts
by lines, using the original $G_l$. Set
$
 W_0=product_(l arrow.r m)
      abs(frac(alpha_l v_l+alpha_m v_m,2))^2
                exp lr((sum_l m_0 (d_l))) .
$
The exponential is outside the product.
Use unit phases and the smooth concave
truncation $m_0$ of the identity at $2K+1/2$
in (28) of the #cw, constant above $2K+1$,
unchanged below $2K$, with bounded second
derivative. On (13) we have
$
         sum_"packets" sup W_0<=exp(C X_0), quad
                 X_0=N^(2/3) log N+K .                       quad (20)
$
The packets here partition by complementary
half-open half-planes for every visible sign.

Indeed (6) bounds the total variation of
$m_0 (d_l)$ on the cycle by $C X_0$, by
integrating the threshold crossings and
restoring at most two deep labels. This bounds
the product after replacing squared factors
by $(abs(v_l)^2+abs(v_m)^2)/2$, by telescoping
the log bound with the truncation. The
normalized factors are
$(1+epsilon_l epsilon_m b_(l m))/2$ with
$abs(b_(l m))<=1$, using sign changes from
reference half-planes. Round each $b_(l m)$
to mesh $1/N$, allowing an added $1/N$ at
each factor. The joint lists have size $n^C$
by bounded-degree tests in $Y$, eliminating
at most two roots per test. The sum over
signs costs a constant by expanding around
the cycle, where only the empty and full
mixed edge sets survive. The deleted signs
cost a constant. This proves (20).

#pagebreak()
= Repairing the cutoffs

Use $n^C$ choices of deletions and phases to
ensure at least one $W_0>=c_0>0$ at every point
in the input packet. Delete the at most two
deep labels of (6) and rotate each remaining
root within $1/n$ of positive real, using the
sector arrangement of page fifteen. Then
use the geometric mean at each edge, losing
at most the factor $cos(1/n)^2$. Take $c_0<=1$.

For one choice take $W'=W_0^(1/X_0)$. It is
bounded, and on $W'>c_0/4$
$
 dc W'>= -C sum_i bold(1)_(2K<=d_i<=2K+1) dc (d_i^2)
$
by differentiating its log. For each $i!=1$
apply the smoothed disk test of page twenty-seven
at every partition packet where $sup W'>=c_0/4$,
at most $exp(C X_0)$ of them. Use the resulting
functions $H'$ on $d_i>K'=3K/2$ to set
$
  B_i=max_(H') sum_(l in {1,1/2})
     (10a_0 (H'-1)+l(d_i-K'))_+^2 ,
$
zero if the maximum is empty, or if $d_i<=K'$.
These are plurisubharmonic by composition and
pasting. Their support is within the enlarged
lists since $d_i<2a_0$. Choose $C_6$ for
$10a_0 n^(-C_6)<1/100$. On the indicated
curvature strip with $W'>c_0/4$, at least
one candidate exceeds $1.1(d_i-K')^2$.
Every maximizing term therefore has both
parts positive. Subtracting a sufficiently
small fixed multiple of $d_i^2$ preserves
plurisubharmonicity locally there, since
the two squared differential terms control
the square of their difference.

#pagebreak()
= A transverse equation in the spinor plane

Thus $(W'-c_0/2)_++C sum_i B_i$ is
plurisubharmonic for large $C$, including
at the clipping threshold by taking the
maximum locally. Sum over product choices
and multiply by $2/c_0$ to get $V_0$.
The support lists and size follow from
(15), (20) and the polynomial bounds on
$B_i$. The clipping threshold avoids any
singular Lipschitz cost from the small power,
using $W_0>=exp(-C X_0)$ where needed.
All differentiation costs of radicals in
(13) are covered by the stated local bounds.

For the next step choose a fixed unit vector
$b in CC^2$ such that
$
            abs(h_l dot Psi(b))>=n^(-C)
                                  quad (l!=1,j) .             quad (21)
$
Such a choice exists by avoiding small
inverse polynomial disks at the two roots
of each quadratic, using the simple-root
bound of page eight. Use unitary coordinates
$(y,t)$ in the spinor plane with direction
$b$ for $y$. This $t$ is unrelated to (7).
On every fiber at a polynomially bounded
$t$ the leading quadratic coefficient of
each nonconstant $G_l$ is bounded below in
modulus by an inverse power.

Choose a unit complex row $c'$ on the exterior
product space detecting the leading coefficient
of $C_1 wedge C_j$ as a polynomial of degree
four in $y$. Its norm is at least $n^(-C)$.
Indeed its blocks come from
$
  (D,0), quad (D-2(y_j dot D)b_j,D times b_j),
                                      quad D=Psi(b) .
$
For real $b_j$, $norm(D times b_j)>=
c'' norm(b_j)$ since $D$ is null of fixed
norm. This leading coefficient does not
depend on $t$.

#pagebreak()
= Uniform fiber bounds

Use $g=c' F_(S_0)$. On each fiber with
$abs(t)<=n^C$ as needed in (13), at a
sufficiently large polynomial $abs(y)$
the anchor term dominates. Indeed it
has modulus at least $n^(-C') abs(y)^4$
and all others together cost at most
$n^(C') abs(y)$ by (21) and their degrees.
This works on every sheet, even for just
the anchor, and gives a fixed polynomial
test distance independent of the strengths.

At any model point of (13), including its
indicated enlargements, the individual
retained radicals persist on a ball of
radius $e^(-n^C)$ for a sufficiently large
fixed power, with polynomial bounds in
the exponent for values, inverse values and
derivatives. In particular on an affine fiber
disk of that radius and any fixed enlargement
we may use one packet. We have
$
          sup abs(g)>=e^(-n^(C'))                            quad (22)
$
on its inner eighth. Apply the disk growth
and path argument of pages ten and eleven
from the test distance. There are $O(n)$
excluded zeros of quadratics in the fiber,
and the endpoint clearances are at least
$e^(-n^C)$, with larger powers if needed.
This also follows at a multiple root nearby
by the polynomial derivative bound. The
valence on the disks is polynomial by the
#pc. Thus (22) holds with fixed powers for
all these points, including the vertex.

In particular the model curve $g=0$ on
the retained graph has no vertical component.
For any fixed $t$ the same dominance argument
works at some sufficiently large modulus.
The projection to $t$ is nonconstant on
each component of the reduced algebraic curve.

#pagebreak()
= Local roots and the size cutoff

On a slightly smaller fiber disk choose a
circle avoiding the moduli of the local
zeros by an inverse polynomial fraction
of the radius, using their count $k_0<=n^C$.
We take a common upper bound $k_0>=2$,
including multiplicities. By Blaschke factors
and Harnack using (22), the modulus of $g$
on this circle is at least $e^(-n^C)$
with enlarged powers. On its interior the
unit left after dividing by the enclosed
linear factors has size and reciprocal at
most $e^(n^C)$ by the boundary bounds.
On moving $t$ slightly the selected circle
persists. At parameter displacement $delta$
the roots match within
$
                 C k_0 (e^(n^C) delta)^(1/k_0) .             quad (23)
$
Use the unit bound at the original parameter
and Cauchy. At each intervening parameter
the roots remain in the union of the resulting
small disks about the original ones, with
constant count in each connected group by
the argument principle. Enlarge the exponent
for the retained radicals.

In the model use a plurisubharmonic weight
$
            h=V_0-delta' sum_(l in U_0) (d_l+C log N) .
$
Choose the fixed constant making all summands
nonnegative and $delta'>0$ an inverse power
small enough for $h>=1/2$ on the visible
input packet when all depths are at most $3T$.
Choose $a_1$ large enough after this that
$h<0$ if any omitted depth exceeds $a_1/4$.
There is no circularity. The upper bound for
$V_0$ depends on $a_0$ and not on $a_1$.
The fixed powers in the transverse estimates
may now be chosen with both cutoffs fixed,
before $c$ in (12).

#pagebreak()
= Comparison and transfer

On (13) use the size
$
 A_0=max lr({e^(4R) norm(F_(S_0)), n^(-C') norm(Y),
         max_(l in S_0) e^(d_l-a_0), max_(l in U_0) e^(d_l-a_1)}) .
$
Drop an empty maximum. Take $C'$ larger than needed for (6) and
then enlarge the polynomial bound on $Y$
in (13) accordingly. Thus $A_0<=3$ defines
a compact part of (13). On the full graph
use the region
$
   f< -T_0, quad d_l<3a_0/4 quad (l in S_0),
                      quad d_l<a_1/2 quad (l in U_0) .         quad (24)
$
Here $T_0=poly(n) R>=10 R$ will be fixed below.
Projection to the model gives $A_0<=1/100$
and $abs(g)<=2e^(-T_0)$ if $n^c R>=4T_0$,
by (6) and the omitted term bound. These
inequalities need only an upper bound on $f$.

We use the analytic transfer on pages
twenty-three through forty-six of the #wc.
We describe the construction with the
required estimates to justify its application
on this affine plane. The comparison distance
within a fiber is Euclidean in $w$, on one
retained sheet. In all root counts below
use multiplicities. The base coordinate is
the ordinary complex coordinate $t$.
The additional vector $Y$ will be used to
represent the distance squares on the
quotient by linear functions, also when the
approximating coordinates fail to be exactly
holomorphic.

#pagebreak()
= The mass and priority

Write $A_2=poly(n) R$ large enough that
$A_0,h$ have Lipschitz bound $e^(A_2)$ on
charts of radius at least $e^(-A_2)$ on
the compact part. Include in $A_2$ all
log costs of (22), (23) and their root
disks, with slack. Take $P'>=n^C A_2$ large with $C k_0 A_2/P'<10^(-9)$
for all comparison constants used below. Put
$
 M_(P')=10^(-7)-frac(1,P') log max_(0<=l<=k_0)
                (e^(-l P') abs([v^l] g(y+v,t))) .
$
This is continuous positive plurisuperharmonic
and within $10^(-6)$ of
$
            sum_r min(1,frac(log(1/abs(y-r)),P'))
$
on the local root disk centered at the point,
summing over its roots $r$. A coincidence
contributes one. Indeed the maximum modulus
on radius $e^(-P')$ is comparable up to
$exp(C k_0 A_2)$ to the product of the larger
of that radius and each root distance, by
the unit bound, the mean log of a linear
factor and the direct upper bound. Cauchy
bounds the tail beyond $k_0$ by
$e^(-(k_0+1)P'+C k_0 A_2)$, negligible.
Use the same bound on a doubled disk to see
that moving the center by at most $e^(-5P')$
along that fiber changes the displayed mass
formula by at most $e^(-2P')$. In fact each
weighted derivative of a coefficient costs
at most $e^(P'+C k_0 A_2)$ times the maximum.
These are (19) and the comparison on pages
twenty-four to twenty-six there, with a
constant unit ruling direction. Roots outside
radius $e^(-2A_2)$ may be dropped at cost
at most $2 k_0 A_2/P'$.

#pagebreak()
= The bands

Take $c_*=1.005$,
$
   s_*=ceil(frac(log(10 k_0),log(c_*))), quad
          P_s=1000^s P_0 quad (0<=s<=s_*),
$
where $P_0=n^C A_2$ is sufficiently large.
Set $T_0=100 k_0 P_(s_*)$. This has the
promised size $poly(n) R$ and fixes the
choice of $c$ in (12). By (23) and the unit
lower bound after (22), each actual point
in (24) has a model root on its retained
sheet at the same $t$ within $e^(-40P_(s_*))$.
In particular the masses there are between
$0.99$ and $k_0+1$.

Use the priority
$
         S_s=log(c_*^s M_(P_s)/h^2), quad S_* = min_s S_s
$
where $h>0$, and $+infinity$ otherwise.
Use bands $b<=S_*<b+0.01$ with $b in 0.01 ZZ$,
$abs(b)<=C log N$ covering all points with
$h>=1/2$ and down to a global lower bound in
(24). A launch in a band uses a minimizing
scale $s<s_*$ by the mass bounds. Write
$
           P'=P_s, quad d=e^b c_*^(-s) h^2 .
$
At this launch $d<=M_(P')<=1.011d$. More
generally, if $S_*>=b-0.04$ and
$M_(P')<=1.41d$ at an actual point with
$h>0$, at least $0.92d$ roots have distance
below $e^(-20P')$. Indeed $d>=0.70$ and
$M_(P_(s+1))>=e^(-0.04)d/c_*$. Subtract
$0.02$ times the shorter-scale mass from
the next mass, using that more distant
roots contribute at most zero after this
subtraction and the stated comparison errors.

#pagebreak()
= A surface over the parameter

Use the #mt with open witnesses satisfying
$
      A_0<2, quad h>0, quad S_s<b+0.30, \
          card{"roots closer than" e^(-8P')}>0.75d .
$
Use closed witness sets with the following
bounds for $K_0,K_1$, keeping $h>0$,
$
 A_0<=1.5, quad S_s<=b+0.25, quad
          card{"within" e^(-10P')}>=0.80d , \
 A_0<=1, quad S_s<=b+0.20, quad
          card{"within" e^(-12P')}>=0.85d .
$
These sets are compact. One root is required,
so $M_(P')>=0.99$ and hence $h>=1/poly(n)$.

Identify open witnesses over the same $t$
at distance below $e^(-2P')$ on the same sheet.
At up to five times that distance $d$ changes
relatively by less than $0.001$ and the two
root groups must intersect. Otherwise more
than $1.49d$ would contribute to the approximate
mass instead of at most $1.36d$. Therefore
the witnesses are within $2 e^(-8P')$.
This gap proves transitivity and gives the
Hausdorff quotient with local coordinates $t$
as on pages seven to nine of the #mt.
The quotient map is open by moving a second
nearby witness at fixed $y$. Distinct points
over the same parameter have disjoint charts
by the gap. Denote also the images of the
compact sets by $K_0,K_1$. Then
$K_1 subset op("int") K_0$, with open
witness sections on disks of radius at least
$e^(-poly(P'))$ around the compact parts, by
(23), the Lipschitz estimates and the slack
in the bounds.

#pagebreak()
= Attachment and area

Choose a smooth relatively compact domain
$Omega'$ of the quotient with
$
 K_1 subset Omega', quad overline(Omega')
                                      subset op("int") K_0 .
$
Use a regular value of a smooth cutoff.
There is no compact component since $t$ is a
local coordinate. When $S_*>=b-0.04$ attach
an actual point of (24) to a point of the
closure if over the same $t$ a witness there
is within $e^(-3P')$ on the same retained sheet.
Even twice this distance implies
$M_(P')<=1.41d$ at the actual point. Its
$0.92d$ roots intersect the witness group,
by the same mass bound. Thus attachment
is unique, within $2 e^(-10P')$ of any
corresponding compact $K_0$ witness, and
persists under limits. In the interior it is
locally holomorphic by the coordinate $t$.

On $A_0<=3$, $h>0$ on the reduced model
curve $g=0$, there is an area bound
$
                  integral norm(grad Y)^2<=exp(C B_0) .       quad (25)
$
Indeed the visible sign list and (12)
allow $exp(C B_0)$ retained packets. Project
to each spinor coordinate. On almost
every line used, each packet costs at most
$n^C$ points by the #pc, since $G_l$ and
the coefficients in $g$ have bounded degree.
A component contained in a fiber is avoided
at almost every level. Use the area formula
on the normalization of the reduced curve
over the polynomially bounded range of $w$,
then the polynomial derivative bound of $Y$.

#pagebreak()
= Holomorphic representatives

The reduced model and its fiber square over
$t$ have algebraic degree at most $exp(n^C)$.
Use the root equations and inverse roots,
then Bézout and plane projection. Their
normalized projective closures have genus,
coordinate degrees and parameter degree
bounded by the same type of estimate. Use
the one-dimensional components containing
ordinary points. By (21), (22) there are
no vertical components of the model over $t$.
Thus the induced maps on these closures
are finite. All degree bounds are independent
of $R$, and we take $P_0$ large relative to
their logarithms.

Apply the #pd as on pages thirty-one
through thirty-three of the #wc, to the
coordinates $(w,(v_l)_(l in S_0))$. Here
only a disk in the affine $t$ plane of
polynomial radius is needed. We recall the
estimates. Mark the projections of missing,
singular and ramification points, coordinate
poles and the finite value tests in the #pd
for each coordinate and each difference on
the fiber square. There are $exp(C A_2)$
marks. The tests on a difference use a
bounded number of values at each of a fixed
number of scales, and the individual tests
use polynomial coordinate ranges with mesh
$e^(-C A_2)$. On disks whose fixed enlargements
miss the marks use the regular conclusions of
that result, in particular propagation of
closeness from $e^(-7.9P')$ to $e^(-7.5P')$
and from $e^(-6.9P')$ to $e^(-6.8P')$.
Take the fixed enlargement large for all
these exponents. On terminal disks of radius
$e^(-(P')^C)$ use matching by (23) in groups
of diameter at most $e^(-40P')$ with constant
counts near each tested witness.

#pagebreak()
= Local sections and smoothing

Clamp a small multiple of distance to the
marks between the terminal radius and
$e^(-C A_2)$. A disjoint selection at one
tenth scale gives covering by thirds, bounded
overlap of doubles and comparable radii on
overlaps. At each scale below the largest,
packing costs a constant per mark. Thus the
number of disks is at most
$exp(C A_2)(P')^C<=e^(P'/10)$.

At each disk center join model points within
$e^(-7P')$ into blocks, each of diameter
at most $e^(-6.9P')$ by the full degree.
Over this disk on $op("int") K_0$, assign
the block given by one close witness root
continued to the center, or by its terminal
group. It is locally constant and independent
of choices by the witness gap, (23) and the
regular difference test. For each such block
take a holomorphic representative from a
fixed member over the center, using on terminal
disks constant $y$ with the retained roots
continued. On the doubles these are defined,
and on the disk every assigned witness has
distance at most $e^(-6P')$ from the section
in the graph coordinates. No two surface
points at the same parameter use the same
block.

Use a smooth partition of unity by bumps
$zeta_D$ equal to one on the concentric thirds
and supported on the two thirds of disks
$D$, normalizing by the sum. Put $Y_*$
equal to the partition average of the vectors
$Y_D$ of the representatives. Put
$R_*=sum_D chi_D/r_D^2$ with smooth cutoffs
between zero and one on the disks, equal to
one on the two thirds, and radii $r_D$.

#pagebreak()
= The estimates on the surface

We have, with planar metric,
$
 abs(dbar Y_*)^2+norm(Delta Y_*)<=e^(-4P') R_* , \
       integral norm(grad Y_*)^2<=exp(C B_0), quad
                       integral R_*<=C e^(P'/5) .            quad (26)
$
Use the overlap derivative estimate on page
eight of the #ps. On a common disk of a small
fixed fraction of the radius, two regular
representatives stay close by the difference
tests. With a terminal disk the regular root
stays in one terminal group, by continuity
and the transverse gap, and the section with
constant $y$ has negligible variation.
Cauchy thus bounds differences of first
derivatives by $e^(-5P')/r_D$, also after
passing to the polynomial vector $Y$.
Differentiate the partition, subtracting a
common value or derivative, for the first
bound in (26). For the energy use (25)
and bounded overlap. Each regular branch
is used at most once per disk and parameter,
at $A_0<=2$, $h>0$ by the compact witnesses.
Terminal sections contribute negligibly by
their radii. The final bound counts disks
and the at most $e^(P'/10)$ surface points
over each parameter.

In the affine parameter use
$
 Lambda=abs(t)^2+C sum_D log(r_D^2+abs(t-t_D)^2)
$
with centers $t_D$. Then
$Delta Lambda>=1+R_*$ and $abs(Lambda)<=e^(P'/3)$
by the disk count and the log inverse radius
bound. This replaces (24) of the #wc without
a curvature correction at infinity.

#pagebreak()
= Two functions on the quotient

Use the representatives with their retained
roots to evaluate
$
        B_D=c_*^(-s) h^2 / M_(P') .
$
They have $h>0$ and $B_D$ is subharmonic,
by convexity of $x^2/y$ for $x>=0,y>0$,
increasing in $x$ and decreasing in $y$.
Set
$
    hat(B)=max_(D:t in D)(B_D+e^(-P') zeta_D)
                                      + C e^(-P') Lambda .
$
At any compact witness over the same surface
point, $B_D$ differs from $e^(-S_s)$ by at
most $e^(-1.8P')$ by the fiber comparison.
Thus the maximum drops all terms with zero
bump, by covering with thirds. It gives a
continuous subharmonic function after the
correction, with
$
          abs(-log hat(B)-S_s)<=0.005
$
on the closure of $Omega'$ for every compact
witness there. The comparison uses $S_s<=
b+0.25$. Take smooth boundary payoff $a$ between
zero and one, one when $-log hat(B)<=b+0.15$,
zero when $-log hat(B)>=b+0.18$.

At a launch in the band at this scale the
attachment lies in $K_1$ by the root count,
and
$
                      integral a dif omega>=p=n^(-C)         quad (27)
$
for harmonic measure on $Omega'$ from the
attachment. Indeed $hat(B)>=e^(-b-0.02)$
there, its boundary maximum is polynomial,
and where $a<1$ it is at most $e^(-b-0.15)$.
Use submean. For the second function take
the vector $Y_*$ in (26), which retains all
coordinates needed for the omitted signs.

#pagebreak()
= Omitted squares

Apply the linear forms $G_l$ of $Y$ to
$Y_*$ for $l in U_0$, denoting the results
by $G$. This uses the quadratic coordinates
in $Y$ before averaging. By (26) and the
comparisons with compact witnesses,
$
   abs(dbar G)^2+abs(Delta G)<=eta'=e^(-3P') R_* , \
              sum_G integral norm(grad G)^2<=exp(C B_0), \
            e^(-2a_1)<=abs(G)<=e^l, quad l=C log N .
$
Here $l$ on the right and in the estimates
below denotes a log bound. At most two moduli
are below $e^(-l)$ by (6) on the retained
graph, since the errors are at most $e^(-5P')$.
Joint sector lists cost $n^C$ by linear tests
on $Y_*$. For each pole $x$ satisfying (27)
the ordinary Green function $g_x$ on its
component gives
$
      integral g_x (1+R_*)<=C e^(P'/3), quad
      g_x<=log frac(n^C,abs(t-t(x))) .                        quad (28)
$
Use $Lambda$ and Green's formula for the
first bound. For the second compare the log
poles using the ordinary holomorphic local
coordinate $t$, bounded by a polynomial.

These are the inputs on pages thirty-seven
through forty of the #wc. We detail the use
of the Green argument to track the exponent,
in particular the dependence on the polynomial
lower bound (27). Use the cover adjoining both
square roots of each omitted $G$, a smooth
cover with complex coordinates pulled back
from the surface. The square roots themselves
need only be smooth.

#pagebreak()
= Changing harmonic measure

Take $r=e^(-l)$ and let $Z_G$ be the smooth
bounded cutoff of the direction of a root
from page six of the #gl. It equals that
direction at modulus at least $sqrt(r)$ and
vanishes below $sqrt(r)/2$. For constants
$abs(c_G)<=1$ set
$
                   K_c=sum_G abs(Z_G-c_G)^2 .
$
As in (27) of the #wc, for a smooth
nonnegative base density $F_*$,
$
   abs(Delta K_c)<=F_*, quad
         norm(grad K_c)<=C sqrt(N F_*), \
 F_*= C sum_G frac(chi(abs(G)/r) norm(grad G)^2,
                                       (abs(G)+r)^2)
                         + C N eta'/r .
$
Here $chi$ is one from $1/4$ on, zero up
to $1/5$. These follow by differentiation
and Cauchy–Schwarz. In particular
$integral F_*<=exp(C B_0)$.

Let $u'$ be harmonic with boundary values
$a+p/100$. Use the weighted Laplacian
$
  cal(L) v=frac(Delta(u' v),u')
           =Delta v+2 grad log u' dot grad v
$
in measure $dif mu=(u')^2 dif A$, with $dif A$
ordinary area. Its Green function is
$G_x=g_x/(u'(x)u')$ for source $2pi$. Its
exit law weights ordinary harmonic measure
by $u'/u'(x)$. We have $p/100<=u'<=2$ and
$u'(x)>=p$ by (27). Green's formula for
$u' log u'$ gives
$
           integral G_x norm(grad log u')^2 dif mu
                                    <=C log(4/p).
$

#pagebreak()
= Energy and the grid of levels

Consequently
$
     integral G_x F' dif mu <= C N l^2 log(4/p), \
       F'=F_*+C sqrt(N F_*) norm(grad log u') .              quad (29)
$
Indeed, for $y=log abs(G)$ use a smooth
symmetric convolution $Phi$ of $(y+l+3)_+^2$
at radius $1/4$. For $y<=l$ its square
derivative is bounded by $C l^2 Phi''$.
The log derivative bound from page eleven
of the #ps gives
$
 cal(L) Phi(y) >= Phi''(y) norm(grad y)^2/4
      - e^(C l) eta'-C l^2 norm(grad log u')^2 .
$
Where $Phi$ can vary the logarithm costs
only $e^(C l)$ on the derivative errors, and
$Phi''=2$ above $r/5$ in modulus. The Green
integral on the left costs at most $C l^2$.
Use (28) and $u'/u'(x)<=2/p$ to absorb the
first error. Summing and using Cauchy–Schwarz
for the mixed term proves (29).

Choose a regular upper level of $G_x$ of size
at most $poly(P')/p^2$ high enough that the
whole upper piece lies in the local buffer
of the attachment, by (28). The piece is
connected by the maximum principle for
$cal(L)$ and thus stays on the single local
section by open and closed agreement. The
witness can move at fixed $y$ in spinor
coordinates on a sufficiently small such disk,
so $G$ varies by at most $e^(-4P')$. The
lifted angle changes are at most $1/100$.
Choose a final regular level below
$e^(-C B_0)$ so (29)'s integral on twice
this bottom range is at most one, by the
area of $F_*$ and the log energy bound.

#pagebreak()
= The Green cost

Use $b'=ceil(N^(1/6))$ and descend regular
levels by factors $1-1/b'$ down to the first
below $e^(-C B_0)$, then to zero. Choose
the first level in a factor-two interval
to ensure regularity of all positive bounding
and middle levels. This uses
$O(b' B_0)$ jumps since $log P'<=C B_0$.
On each symmetric band with middle level
$s$ and half width $d'$ equal to the jump,
use the Poisson penalty $P_D$ solving
$-cal(L) P_D=F'$ with zero boundary values.
It satisfies
$
       sum_D nu_s (P_D)<=C(1+frac(N l^2 log(4/p),b')) ,
$
where $nu_s$ is the middle exit law from
$x$. Indeed (31) of the #wc integrates $F'$
in $dif mu$ against the tent function
$(d'-abs(G_x-s))_+$ divided by $4 pi$.
Use bounded overlap and (29), with the last
jump charged separately. This identity follows
by Green's formula for the divergence form
operator with coefficient $(u')^2$.

Now use the band recursion of pages eight
to thirteen of the #gl as in pages forty-one
through forty-three of the #wc. Explicitly,
start with $a/(a+p/100)$ on the boundary,
of weighted mean at least a fixed constant
by (27). In each band, from bottom to top,
extend the next lower data harmonically for
$cal(L)$ with zero upper value, obtaining
$A_D$. Use the middle data
$(2A_D-2P_D/B')_+$, with
$
                 B'=C (1+frac(N l^2 log(4/p),b')) .
$
The middle law transfers half to each end,
with the corresponding exit laws from $x$.
Thus the total mean loss is at most a small
fixed constant by the penalty bound.

#pagebreak()
= Lifting and recording

On the cover, for histories reaching a lifted
middle point $X$ with cost $r'$ already used,
put on its band
$
  2^(-m') lr(( A_D-l_D r'/B'-(K_X+P_D)/B' ))_+ ,
$
where $l_D=(s+d'-G_x)/(2d')$, $m'$ counts
subsequent bands and $K_X$ uses the directions
$Z_G (X)$ for the constants. This is
subharmonic for $cal(L)$ since
$abs(cal(L) K_X)<=F'$. At the lower edge
append its endpoint to the history and add
its cost $K_X$ there. The next middle test
dominates since $l_D$ at the new middle
is $1/2$. On the upper edge use zero.
Maximize over histories on the compact
middle levels and over overlapping bands,
and use the upper harmonic extension with
initial middle data scaled by $2^(-m'-1)$.
These are precisely the pasting inequalities
(12), (14) of the #gl. In the upper piece
use the lift with the prescribed initial
directions. The small variation proved above
makes that a single copy over the entire piece.

Multiply by $u'$ to get an ordinary continuous
subharmonic function, bounded by two with
boundary values at most $a$ and lower bound
$exp(-C b' B_0)/poly(n)$ at the specified
start. Its positive set uses only histories
of cost at most $B'$ after an absolute factor
increase, since $A_D<=l_D$. In fact each
positive history has preceding cost below
$B'$ and last cost below $B'$.

#pagebreak()
= The common lists and gluing

Record a sector list of squares at each
point of a history. To predict the next
root sector from its preceding one take
the nearer direction of the two choices,
using 32 sectors for the squares and 64
for roots. Apart from at most four small
labels per step, an error requires squared
cost at least $1/4$. A wrong bit propagates
as a bit on that label. Initial directions
specified to within $pi/4$ allow a unique
choice over each initial sector list, using
the upper piece variation. As in (33) of
the #wc the list with tolerance $pi/8$
therefore has size at most $exp(E_1)$,
$
                E_1=C (b' B_0+B') log N
                                <=C N^(5/6) log^C N .
$
This counts the polynomially many sector
records per step and final error bits on
at most $C(b' B_0+B')$ labels. It is common
over all starts, even though individual
tests use different Green poles.

Impose input tolerance $pi/5$ on the actual
omitted roots at launches. The corresponding
lifts are close in angle by the approximation
on pages thirty-nine to forty-two and the
attachment bound. Their closure lies over
$K_1$ with (27), so finitely many individual
tests combined by maximum suffice to cover
the compact set at half the lower bound,
with no further list cost. If there are no
omitted labels use the trivial cover.

For $S_*>b-0.04$ pull this test back by
interior attachment, identifying radicals
by the near-one root of the ratio of squares.
This is locally plurisubharmonic since $t$
is holomorphic and the lifted coordinates on
the cover are pulled back from the surface.
The identification costs less than $1/100$
in angle. Use zero if there is no interior
attachment.

#pagebreak()
= Completing the sign test

At a boundary attachment with $a>0$ we would
have $S_s<b+0.20$ at the actual point. By
the $0.92d$ estimate this point itself
meets the compact witness tests for $K_1$,
a contradiction. Thus the extension by zero
is continuous and plurisubharmonic. Sum over
scales after multiplying by $2e^(E_1)$ with
$C$ sufficiently large. The test in the band
is at least one at matching launches and
costs at most $M'=exp(C E_1)$ in size and
omitted output lists, now at tolerance $pi/5$.
At positive values $h>=1/poly(n)$, so by
(12) the retained signs cost $exp(C B_0)$.

Glue in order of increasing $b$ as on page
fourteen of the #mt. Use as background the
preceding test for the input plus $M'$ times
the sum of preceding tests for this band's
omitted output lists, keeping the visible
input fixed. Here the preceding tests are
constructed for the same $h$ and priorities,
with the lower bound required at all earlier
launches in (24) matching the respective
omitted directions. Start with zero. On
$b-0.04<S_*<b$ the background dominates
the band test wherever positive. Take their
maximum where both are defined, and the
background elsewhere. Both costs grow by
at most $1+2(M')^2$ per band, absorbed in
$cal(E)$ since there are $O(log N)$ bands.

Sum over polynomially many subdivisions of
the omitted input half-planes. This gives a
test on (24) at least one on the original
packet when every depth is at most $3T$,
by the choice of $h$. Extend by zero at
the omitted depth walls, valid by $h<0$
near those walls.

#pagebreak()
= Passing the retained depth walls

Denote the last test by $V'$. It is defined
on $f< -T_0$ with $d_l<3a_0/4$ for the model
labels. For each such label $i!=1$ use all
components of $d_i>a_0/2$ in $f< -T_0$ meeting
its output lists. On their union take
$
                       cal(E) (d_i-a_0/2)
$
and zero elsewhere on $f< -T_0$, choosing
$cal(E)$ at least the bound for $V'$.
Here $d_i$ is pluriharmonic. This gives
continuous plurisubharmonic functions by
pasting. The list bound after (10) applies
by (9) since $a_0>T$ and $T_0>2T$. Thus all
these functions cost at most $cal(E)$ packets
after enlarging constants. The size is of
the same order because on this set
$
                     d_i<=C(log N+D_i)
                              <=C(log N+n^c R)
$
by (6) and (12). This uses the upper depth
of the model labels only.

Take the maximum with $V'$ where defined
and with zero elsewhere. At positive points
of $V'$ where a model depth exceeds $2a_0/3$
its new test dominates, so the interface is
valid. We now have the claimed continuous
test $V_1$ on $f< -T_0$, including arbitrary
depths for omitted labels. The support size
and supremum are at most $cal(E)$ with larger
constants. This finishes the sign part of
the proof of (11).

#pagebreak()
= Moderate field levels

We give the integral argument, keeping the
dependence on very small distances explicit.
For any packet
$
 integral_(-4T_0<=f<=1) (S_f+dif f dif^c f) S_f
                                <=n^C T_0^C .                 quad (30)
$
There is no depth condition here. Cover
the polynomial range in $w$ of (6) by $n^C$
balls of sufficiently small inverse polynomial
radius, centered in the region being tested.
In each put aside the at most two retained
labels with very small $abs(G_l)$ at the center,
using the fixed threshold of (6). All other
roots extend analytically with relative variation
below $1/100$ on a quadrupled ball by taking
the radius exponent large enough. At most
$n^C$ lists of choices for those extensions
meet the packet, by the sector tests as on
page fifteen.

Use also, for each put-aside label, the
coordinates
$
          v_l, quad b'_l=q_l/v_l^3, quad c'_l=e^(-P)/v_l .
$
All are polynomially bounded on the region of
(30), by (6) and the regularizer in $f$.
Their equations over $w$ are algebraic of
bounded total degree since there are at most
two labels. Include $Y$ as polynomial
coordinates too. In this graph take nested
smooth cutoffs on the base balls and the
bounds of these extra coordinates with
fixed enlargements. The supports are compact
over the enlarged balls, since $b'_l v_l^3=q_l$
keeps $v_l$ nonzero for this fixed array.
On them $f<=C log N$ and the cutoffs have
first and second ambient derivative costs
bounded by a polynomial.

#pagebreak()
= Stokes on the cone

With $omega$ the ambient Euclidean form of
this small graph, all mixed masses of two
factors of $omega,beta$ on these supports
are polynomially bounded. For a projective
factor average hyperplane sections by the
Fubini–Study formula. The tests are linear
in $Y$ even with $A'$. For Euclidean factors
use the area formula on coordinate projections.
Every resulting isolated degree is bounded
by Bézout independently of $A'$.

Replace $f$ by a smooth convex increasing
truncation $f_*$ equal to $f$ above $-4T_0$
and constant below $-5T_0$. The derivative
term on our range is dominated by
$dc(f_*+C T_0)^2$ for a large constant.
Integrate by parts with the cutoffs, one
factor at a time. Each replacement costs
at most $n^C T_0^2$ and one Euclidean factor,
since the other factor is positive closed.
This proves (30) as in (34) of the #wc.

On $f< -T_0$ take
$
 B=C (U+log N)-log norm(Y)-log norm(A' Y),
            quad V_2=(U+log N)V_1^2/B .
$
There $B$ is between positive multiples
of $U+log N$ by (6) and $norm(Y)>=1$.
Since $dc B=-beta$, the convex perspective
gives
$
                    dc V_2>=c' V_1^2 beta/(U+log N) .
$
Differentiate for smooth plurisubharmonic
$V_1$ and then smooth locally and pass to
currents. This uses only the continuous
function $V_1$ and smooth forms.

#pagebreak()
= The integral and a projection bound

Use a smooth probability density $psi<=C/T_0$
supported in $(-3T_0,-2T_0)$ and
$lambda(t)=integral (r-t)_+ psi(r) dif r$.
Then $lambda(f)$ is compactly supported in
$f< -T_0$ by (6), and Stokes gives
$
   &integral lambda(f) (dc V_2) S_f
       +integral V_2 (-lambda'(f)) T_f S_f \
   &quad = integral V_2 psi(f) dif f dif^c f S_f
                                                        <=cal(E).
$
Indeed the right side uses (30) on at most
$cal(E)$ packets with $V_2<=cal(E)$.
Use the lower bound on $V_1$ in the input
packet at the specified depths for $f<=-4T_0$.
Then $lambda(f)>=c'(1-f)$ and $-lambda'(f)=1$.
On the rest use (30) directly. This proves
(11) since $U$ is at most polynomial. It
works equally for any regularizer parameter
above $10 T_0$, independently of the final
path precision $P$.

We need the following local consequence.
Use any two affine linear functions of $Y$
as complex coordinates on a chart with
polynomial coefficient, derivative and
inverse derivative bounds. Include the
original $w$ as an option. Use a ball of radius
$
                          r=e^(-C' T)
$
in these coordinates with fixed large $C'$,
centered at $norm(F_S)<=e^(-Q)$ and
$max_(l in S) d_l<=2T$. Here and below $Q$
is sufficiently large compared with $cal(E)$
times fixed polynomials, with the precise
choices made below.

#pagebreak()
= Small projections at a tested depth

On the chart use the central branches and
take the regularizer with exponent $2Q$
in place of $P$. The explicit formulas bound
first derivatives of the field and the
roots by $exp(C T)$. For large $C'$ the chart
therefore lies in one packet, with depths
below $3T$ and $f<=0$. In rescaled unit
coordinates the gradient of $f$ is at most
$exp(2Q+C T)$ by the regularizer. We can
choose $A'$ in (11) so $beta$ dominates
a fixed multiple of the unit Euclidean
form. Take coordinates on $Y$ consisting of
one, the two affine functions centered and
divided by $r$, and three small remaining
linear coordinates completing the basis,
then normalize the operator by an overall
scalar. Independence with polynomial costs
follows from the chart derivatives. The
three remaining coordinates may be inverse
polynomial multiples of unit rows orthogonal
to the span of the first three. Their values
are bounded. Thus the log inverse cost is
$O(T)$ and the assertion follows from the
bounded affine Fubini–Study chart.

Pages five to eight of the #cc now apply with
$M<=cal(E)$ in (1) there and depth $3Q/4$.
Indeed $norm(F_S)<=e^(-Q)$ implies
$f<=-3Q/4$ on this chart, and
$exp(2Q+C T)<=exp(3Q)$. Every compact
connected part of this small-field set in
the inner tenth has diameter at most
$
                          r exp(-Q/cal(E)) .                  quad (31)
$
We will also need an estimate of the same
size for the length of a set of radii, with
no connectedness assumption.

#pagebreak()
= Testing many radii at once

For a compact subset of the same inner
small-field set, take the set of moduli
of its first coordinate, before translating
and rescaling. Its one-dimensional Lebesgue
measure is at most
$
                         r exp(-Q/cal(E)) .                   quad (32)
$
Indeed in rescaled coordinates let $s>0$ be
the length of the radius set divided by $r$.
The projected compact set in the unit disk
supports a probability $mu$ assigning to each
disk of radius $t$ at most $2t/s$.
Lift normalized Lebesgue measure of the
radii to the projected points. For example
approximate by finite measures on the radii,
choose lifts, and take a weak limit. Use
that the original modulus divided by $r$
is one-Lipschitz on the rescaled plane.

The logarithmic potential of $mu$ is
continuous with modulus at most $C log(4/s)$
on the unit disk, by integration of the
disk bound. In the proof on pages seven and
eight of the #cc this yields the upper bound
$C cal(E) log(4/s)$ in (4) there. Each inner
slice through the compact projection has a
point with $f<=-3Q/4$, so that proof gives
a lower bound $c' Q$ for each slice, proving
(32). Thus the whole union of these radii
is small, even for many connected pieces.

In particular in any fixed inverse polynomial
coordinate box with these charts and a fixed
packet, testing depths at most $2T$ costs
at most $exp(C T)$ such bounds. Cover the
projected small-field points by inner tenths
of balls as above by packing. At most $n^C$
choices of continued signs per ball suffice
by the sector tests, since all retained
depths are at most $2T$ at a tested center.

#pagebreak()
= Why another argument is needed

An entire path could have a second contact
much deeper than $T$. The conic argument of
(9) would give diameter $exp(-sqrt(T)/4)$,
which suffices for the Green application.
We give a local elimination retaining the
much smaller diameter in Theorem 1. The
reason this works uniformly in the strengths
is that the deleted array can itself be tested
by (32).

Here is the order of constants. Choose the
fixed polynomial powers in the next local
charts and in their transverse bounds using
only the geometry and the one-variable input.
We use $M=n^C$ below for a polynomial larger
than these log costs. Next take $T$ large
compared with $M$ and its indicated fixed
powers, also satisfying (9). This fixes the
constants for the integral proof above.
Use one common bound $cal(E)$ for the
applications of (31), (32) and take
$
             Q_0>=n^C cal(E)
$
with sufficiently large fixed power so that
$Q_0/cal(E)$ is much larger than $T$ and
all the polynomial costs for the disk
covers in (32). This choice still has the
form $exp(C N^(5/6) log^C N)$. In the
remainder that type of upper bound can
again increase. Choose $E$ sufficiently
larger than the resulting bounds at the end.

Fix $i in S$ other than $1$. Suppose we
start on (2) with $d_i>T$. The next charts
depend only on the presence of these two
small distances and a possible third. In
particular their geometric sizes do not
depend on $T$. We first describe them on
the exact cone.

#pagebreak()
= The local coordinates at a deep pair

At most one more retained label $l$ can
have $abs(G_l)<n^(-C_7)$ initially. Choose
$C_7$ sufficiently large. With such an $l$
use coordinates $G_i,G_l$ on $G_j=0$.
There is a chart about the nearby exact
triple with both coordinates zero, on an
inverse polynomial bidisk, in which all
other retained roots have geometric bounds
on sizes and reciprocals. Here geometric
means polynomial. Their signs are fixed
locally by continuation. In the absence
of this $l$ use $G_i$ and a remaining
linear coordinate of $z$, centered at the
launch value for this coordinate.

Indeed the gradients of small $G_m$ are
$2k_m (z-y_m)$ for $m!=1$. For two or three
such labels the bilinear Gram matrix of
$z-y_m$ has off-diagonal entries
$
 frac(G_m/k_m+G_r/k_r-norm(y_m-y_r)^2,2)
$
and diagonal $G_m/k_m$. It is invertible
with geometric cost by the pair gaps,
using the negative square or twice the
product for the limiting determinant.
This gives the charts with $G_j$ included
as a third coordinate in the ambient
space by the quantitative inverse function
theorem. One can use a fixed inverse
derivative and contraction on a small
inverse polynomial ball. For three labels
the inverse costs hold with exponents
fixed before $C_7$ by first taking a
sufficient contact threshold in (6).
Thus the chart about the exact triple
contains the launch well inside. In the
two-label case shrink the radii after $C_7$
to preserve all other roots. Near either
chart the vertex is excluded with geometric
margin, so the spinor coordinates have the
required local bounds as well.

#pagebreak()
= Two scalar equations

On the exact cone set $xi=v_i$ now, so that
$G_i=xi^2$. Use $eta=v_l$, $G_l=eta^2$ at
a triple, and for a pair let $eta$ be the
remaining centered linear coordinate.
Let $H_0$ denote the sum in (1) without
$i$ and also without $l$ in the triple case.

The columns $C_m$ lie in the three-dimensional
image of
$
             (a,b) mapsto (a z-u b,z times b) .
$
For nonzero $z$ the kernel consists exactly
of $(a,b)=(u t,t z)$. The three nonzero
singular values have geometric lower bounds
since $norm(z)$ does. Indeed take $(1,0)$
and two unit orthogonal directions in $b$
Hermitian perpendicular to $z$, where
$z times b$ has norm $norm(z) norm(b)$.
Also $C_i,C_j$ are independent with geometric
bounds throughout by (6), using the column
estimate there. Extend them to a frame
$C_i,C_j,C'$ for the image with geometric
inverse cost. For the triple take $C'=C_l$.
For the pair use the image of a coordinate
vector with distance to their span at least
an inverse power, which exists by the singular
value bounds. Shrink the charts if necessary.
A fixed nonsingular minor gives holomorphic
coefficients
$
                       H_0=a C_i+b C'+c C_j
$
with polynomial bounds and first derivatives
on fixed smaller charts. Only the roots
with geometric bounds are used. These choices
are also possible near $u=0$.

#pagebreak()
= Counting transverse roots locally

In these coordinates put
$
  g=q_i+xi^3 a, quad
  h=cases(q_l+eta^3 b & "at a triple", b & "at a pair".)
                                                               quad (33)
$
These are holomorphic through $xi=0$ and
through $eta=0$. For nonvanishing radicals
the small field condition $norm(F_S)<=e^(-P/2)$
implies
$
                  abs(g)+abs(h)<=n^C e^(-P/2)
$
by the frame bound. In fact the projected
coefficients before clearing are $g/xi^3$
and $h/eta^3$ at a triple, $g/xi^3$ and $h$
at a pair.

At $xi=0$ the function $h(0,eta)$ has
supremum at least $e^(-n^C)$ on an inverse
polynomial disk well inside the transverse
chart, centered at zero. Indeed multiply
(10) by $eta^3$ in the triple case. It is
now $h$ times the determinant of the
first blocks of $C',C_j,C_i$, up to sign.
The determinant is polynomially bounded.
The lower bound for the product follows
from page thirteen, including on an annulus
at this mark. For the pair use (10) directly.
In both cases the coordinate along the conic
has geometric conversion costs to (7), at
the triple before the square root change.
This follows also by recovering the direction
of $z-y_j$ off the vertex. The annulus may
be taken within any prescribed smaller
inverse polynomial disk, by the same growth
proof with larger powers.

Likewise at a triple $a(xi,0)$ has supremum
at least $e^(-n^C)$ on such a disk in $xi$.
Use the conic for $j,l$ on the array with
$i$ removed, with the first-block determinant
now a multiple of $a$. The anchor remains.

#pagebreak()
= A finite map for the transverse equation

Use fixed inverse polynomial disks about zero
in both variables inside the preceding charts.
Choose them with room for fixed enlargements
and for the supremum bounds in much smaller
disks. In the triple case require the initial
$abs(eta)$ to lie within the latter inner
range. The geometry at the triple, with
radii chosen before $C_7$, permits this by
taking $C_7$ large. In the pair case $eta$
starts at zero.

The lower supremum and polynomial upper
bound for $h(0,eta)$ give at most $n^C$
zeros on a fixed smaller disk by Jensen.
On a circle in its interior, with radius
an inverse polynomial and separated from
all these zero moduli by an inverse power,
$
                        abs(h(0,eta))>=e^(-n^C)
$
by Blaschke factors and Harnack as on page
eleven. Choose this circle with the initial
$eta$ well inside. For all $abs(xi)<=r=e^(-M)$
the same circle has lower bound $e^(-M)$
by Cauchy, for sufficiently large polynomial
$M$. We thus have at most $m<=n^C$ roots
in $eta$, with constant count $m$ including
multiplicities. Dividing out their linear
factors leaves a unit with modulus at least
$e^(-2M)$ by the boundary bound, increasing
$M$ or shrinking the fixed chart if necessary.

Consider the holomorphic function
$
             R(xi)=product_(eta:h(xi,eta)=0) g(xi,eta)       quad (34)
$
using just these $m$ roots. Holomorphicity
follows by the argument principle for their
power sums, or by Weierstrass preparation.
There is a polynomial upper bound on
$log^+ abs(R)$. At $xi=0$ we have $R(0)=q_i^m$.
If $m=0$, the unit bound already excludes
the small field in the chart.

#pagebreak()
= Testing the deleted array

We claim that somewhere on $abs(xi)<=r/8$
the function in (34) has modulus at least
$exp(-n^C Q_0)$. For $D_i<=4Q_0$ this holds
at zero. Suppose $D_i>4Q_0$. Consider
$r/16<=abs(xi)<=r/8$.

At a triple first remove a set of radii of
length below $r/1000$ to have on the remaining
circles
$
                         abs(a(xi,0))>=e^(-n^C).
$
Indeed the fixed-disk upper and lower bounds
on page fifty-eight give at most polynomially
many zeros on a smaller fixed disk. Avoid their
moduli by an inverse polynomial times $r$
and apply the same Blaschke bound. Its log
cost is polynomial since $-log r=M$. By
choosing $T$ large after this power we get
$
                       abs(a(xi,eta))>=e^(-T)
                          quad "for" abs(eta)<=e^(-T)
$
on the remaining circles by the polynomial
derivative bound.

For the other transverse roots in (34), and
for all of them at a pair, use (32) on the
array $S'=S without {i}$. At a root we have
$
                         F_(S')=a C_i wedge C_j .
$
Indeed $h=0$, with $eta!=0$ at a triple
because $q_l!=0$. All depths on $S'$ are
at most $2T$ in the part being tested.
All ordinary roots belong to fixed packets
on the chart, and the single other possible
root $eta$ uses at most four half-planes.

#pagebreak()
= A lower bound for the product

Use $G_i$ as first coordinate in (32).
It is affine linear in $Y$, and the chart
with geometric bounds is the one on page
fifty-six before adjoining either root.
Thus the moduli $abs(G_i)$ on this tested
set where $abs(a)<=e^(-2Q_0)$ have length
at most
$
             exp(C T) exp(-Q_0/cal(E))<r^2/10^5 .
$
Use (32) with $Q=Q_0$, since here
$norm(F_(S'))<=e^(-Q_0)$. These estimates
can be applied to compact sets by keeping
closed disks within the larger charts, with
the depth bounds and using closed sectors
inside the finitely many open packets.
Alternatively take compact exhaustions.
Since $abs(G_i)=abs(xi)^2$, the cost in
radii of $xi$ is below $r/1000$.

We can therefore choose one circle on
which every transverse root satisfies
$abs(a)>=e^(-2Q_0)$. On it
$
           abs(g)>=abs(xi)^3 e^(-2Q_0)-e^(-4Q_0)
                                                 >=e^(-3Q_0)
$
by the choice of $Q_0$. This proves the
claim about (34), with no lower bound on
$q_i$ or $q_l$ required. Importantly the
precision for the deleted array is fixed
before the final $P$. It suffices to avoid
a single set of radii collectively over all
transverse roots.

#pagebreak()
= Small values in the local chart

Use the disk $abs(xi)<r$ for (34). Its
upper bound and the lower bound somewhere
in the inner eighth give at most $cal(E)$
zeros in the three-quarter disk and the
lower bound
$
       abs(R(xi))>=e^(-cal(E))
                product_h frac(abs(xi-xi_h),2r)
                       quad (abs(xi)<=r/2)                  quad (35)
$
by the same Blaschke and Harnack argument.
For $norm(F_S)<=e^(-P/2)$ and $eta$ inside
the transverse circle, (33) and the unit
bound put $eta$ within $e^(-P/(4m))$ of
a transverse root for this $xi$. At this
root $abs(g)<=e^(-P/(5m))$ by the derivative
bound. Thus $abs(R)<=e^(-P/n^C)$ with
fixed exponent, by all the other upper
bounds. It follows from (35) that $xi$
is within $exp(-P/cal(E))$ of one of those
at most $cal(E)$ zeros, increasing the cost
constant.

Along a path starting at $d_i>T$ this bounds
the diameter in $xi$ by $exp(-P/cal(E))$
again, since each component of the disk
union costs at most twice the sum of the radii.
Thus $h(xi_0,eta)$ at the initial $xi_0$
has modulus at most $exp(-P/cal(E))$
along the motion. The unit bound at $xi_0$
confines $eta$ to at most $m$ disks, giving
the same type of diameter bound. Here and
below fixed powers of $n$ and $cal(E)$
are absorbed in $cal(E)$. The path cannot
reach the boundary of the inner chart by
these estimates. They apply up to a first
hit, and it starts well inside.

#pagebreak()
= Correcting a path with a deep pair

We now check that (2) on an approximate
cone suffices in these arguments. If the
path has any point with $d_i>T$ for a
retained $i$, start there and use the
local chart in both directions along the
path. In the ambient coordinates on page
fifty-six set $G_j$ to zero *holding fixed*
$G_i$ and, at a triple, $G_l$. Keep the
roots of these fixed quantities unchanged.
The displacement costs at most $n^C e^(-P)$.
The remaining roots continue on this chart
and have polynomial derivative bounds.

In particular
$
              norm(F_S " after correction")<=e^(-P/2) .
$
The coefficients of the held radicals are
unchanged, regardless of depth, and bounded
by (6) at the original points. The other
coefficients and the columns change by at
most $n^C e^(-P)$. All statements hold
through a possible first hit of the chart
boundary, with a fixed margin in the larger
coordinate domain. The coordinate $eta$ at
a pair means the unaltered third coordinate
there. Thus the preceding proof precludes
this hit also in the approximate case.
The inverse coordinate estimates imply
$
                        diam z<=exp(-P/cal(E))               quad (36)
$
on the whole path. This argument does not
require a continuous choice of coordinates
across charts with different sets of small
radicals. One chart about the tested point
suffices.

#pagebreak()
= Correcting a path with no deep pair

In the other case every retained $d_i<=T$
throughout. Use the continuous matrix
correction on page fourteen to move $z$
to the exact cone, now by at most
$n^C e^(-P/2)$. Along the segments use
the roots with ratios near one, since the
change of each $G_i$ is at most a polynomial
times that displacement. Derivatives cost
at most $e^(C T)$, so the corrected path
has depths at most $2T$ and
$
                       norm(F_S)<=e^(-P/3) .
$
Lift it continuously to the spinor plane
as on page five. Use (31) with $Q=P/3$
and the central spinor coordinates. Up to
a first hit of the inner tenth boundary
the branches belong to one chart, and
(31) precludes such a hit. We get (36)
by the polynomial derivative of $z$ in
these coordinates and the smallness of the
correction. These arguments apply on compact
subpaths and hence without a compactness
restriction on the original parameter
interval.

All costs in (36) are bounded by $sqrt(E)$
with the final choice of $E$. This proves
(3). If three further labels, retained or
not, ever have $abs(G_i)<=n^(-C_1)$, then
at a single point all three have
$abs(G_i)<=2 n^(-C_1)$ by the diameter and
polynomial derivative bounds. For large
$C_1$ this contradicts (6). This proves
Theorem 1.

#pagebreak()
= Counting exact cone zeros

As another consequence, on $G_j=0$ the
zeros of $F_S$ in any packet number at most
$cal(E)$, even without a secondary depth
restriction. We count distinct points and
can work on the spinor lift. The whole zero
set is finite for a fixed array, by compactness
from (6) and the maximum principle for a
compact analytic set in affine space.

For the zeros with retained depths at most
$T$, use (11) and let the regularizer exponent
tend to infinity. In a separate small chart
around each of these zeros the depths are
below $2T$ and the input packet persists.
There is a fixed positive lower bound for
the limiting lower mass of $(T_f)^2$ there,
as follows. In centered coordinates $w'$
use
$
          g_e=1/4 log(norm(w')^2+e)-C', quad 0<e<1 .
$
Take $C'$ large so $g_e<f$ on the boundary
of a small closed ball with no boundary
zeros. For sufficiently small $e$, on
$norm(w')<=sqrt(e)$ we have $f<g_e-1$
for all sufficiently large $P$ by the
linear upper bound for the holomorphic
tuple vanishing at the center. Stokes with
a smooth convex maximum of $f,g_e$ therefore
bounds the mass below by that of $(dc g_e)^2$
in this smaller ball. This is an absolute
positive constant by rescaling. Use disjoint
charts in the packet with $f<=0$ and sum.

For a half-open packet one can rotate each
half-plane slightly after fixing the finite
list of zeros it contains, keeping all roots
within the resulting open packet.

#pagebreak()
= Counting near another contact

For a zero with $d_i>T$ use (33) and (34).
In the half disk of the product and the
transverse disk the number of zeros is at
most $m cal(E)$, since (35) bounds the
number of possible $xi$ and there are at
most $m$ choices at each. The radicals
used in the coordinates are part of the
point, so no choice of sign at a vanishing
radical has been introduced. The other
branches remain the ones specified on the
chart.

Only polynomially many such charts per packet
are needed. Indeed for each possible triple
the exact base centers are the two marked
points of (7) for that triple. Take the
transverse disks there as on page fifty-nine,
containing every $eta$ in the sufficiently
small triple range, with $C_7$ chosen after
the initial geometric radii. The disk in
$xi$ may be very small, but all $d_i>T$
are covered in that variable. For the pair
charts without the extra small label, the
transverse radii have polynomial inverse
bounds uniformly. On the exact pair conic
use a net of inverse polynomial mesh small
compared to these radii and the coordinate
costs. Equivalently select centers successively
among the tested points separated by this
mesh in $z$. The projection to the exact
conic moves them negligibly by (7). The
polynomially bounded range and fixed dimension
bound the number. Shrink the mesh so every
tested point nearby lies well inside the
coordinate chart and its inner transverse
disk. The other retained branches on each
chart meeting the packet cost at most $n^C$
choices by the simultaneous sector tests.
This proves the claimed count after summing
also over the labels.

#pagebreak()
= The high Green level

We finish Theorem 2. Suppose a point $Q in B_1$
has contribution at least $e^(-a_j)$ for
$j$ as in (4). Put $a=a_j$ and take the set
$W$ in $B_0$ above the closed $z$ ball of
radius
$
                             r'=e^(-3a)
$
about $z(Q)$ prescribing the branches at $Q$
of all $v_l$ with $abs(G_l (Q))>=n^(-C')$,
for a sufficiently large fixed $C'$.
The remaining at most three signs are free.

Everywhere on $W$ the $j$ contribution is
at least $e^(-a)/2$. Indeed the argument on
pages seventeen through nineteen of the #ap
gives a variation bound
$
                       n^C (r'+exp(-F_0)) .
$
The norm of $H$ on $B_0$ is at most
$2exp(-F_0)$ by the #gc. The prescribed
terms have polynomial derivatives. The
small list includes $j$ since the large
contribution forces
$
              d_j>=2/3 (D_j-a-C log N) .
$
If only $j$ was set aside use subtraction,
and for two or three labels use the polynomial
left inverse of their six-entry columns as
in (6). This proves the variation bound with
no dependence on $D_j$. It is negligible
compared with $e^(-a)$ since $a<=e^(c n/2)$,
$F_0>=e^(c n)$ and $a>=2E$ for large $n$.

#pagebreak()
= A common packet event

From any point in $W$ use (5) with launch
cost $a+log 2$ and $b=D_j/2$. With probability
at least $1/2$ the contribution stays above
$e^(-b)$ through exit from $B_0$.
Consequently on this event
$
              d_j>=2/3 (D_j-b-C log N)>=E
$
throughout. Take $S$ all labels except $j$.
Then $F_S=H wedge C_j$ is small enough for
(2) with $P=E$, by the polynomial column
bound and $F_0>=e^(c n)$. Theorem 1 gives
diameter at most $exp(-sqrt(E))$ in $z$.
Thus the prescribed roots at exit stay in
their common half-planes by continuity. A
constant number of packets covers the free
labels. We have a common union with probability
at least $1/2$ throughout $W$.

Use (13) of the #link("maxwell-active-shells.typ")[active shell estimates]
with the present radius. The same comparison
gives
$
              F_1-F_0<= n^C (1+F_0)(1+a) .                  quad (37)
$
We include the dependence on radius because
$-log r'$ can be much larger than a polynomial.
Let $theta$ be twice the harmonic measure of
the packet event at exit from $B_0$. We have
$theta>=1$ on $W$ and the sum of $theta$ at
all marks in $B_0$ is at most $n^C (1+F_0)$
by (5) of the #gc.

#pagebreak()
= Cost of the comparison radius

In $B_1 inter W$ choose $Q'$ at every radius
$t=norm(z(Q')-z(Q))$ in $(0,r'/2)$. This is
possible by connectedness and the diameter
hypothesis, using paths until first hit of
the radius. The sum of the Green functions
of $B_0$ between $Q'$ and the marks in $B_0$
is $g(Q')-F_0>F_1-F_0$.

For a mark $P'$ in $W$, its summand is at
most
$
       theta(P') log frac(n^C,
           abs(t-norm(z(P')-z(Q)))) .
$
Indeed compare with the log reciprocal
of a unit linear projection attaining the
distance in $z$, allowing infinity at
coincidences. For a mark outside $W$ use
$
                    theta(P') log(2n^C/r') .
$
This follows by the maximum principle off
$W$, using the same projection bound where
the prescribed branches reach the sphere
of radius $r'$ and the nonnegative boundary
limits at the external boundary. No other
relative boundary occurs, since the
prescribed roots cannot switch inside the
ball.

The first logarithmic cost averaged uniformly
over $0<t<r'/2$ is at most $log(12 n^C/r')$
by integration on the centered interval
of equal length. Sum and average to get
(37), which contradicts $F_1/F_0>=e^(c n)$
and $a<=e^(c n/2)$. This proves (4).

The depth threshold remains subexponential.
Even before the omitted labels, (20) pays
an exponential in the crossing budget.
The cost after (29) also includes both
$b' B_0$ and $N/b'$ in the exponent. Merely
retuning $b'$ does not yield a polynomial
threshold.
