#set document(title: "Algebraic approximation at folded Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let fc = link("maxwell-folded-curves.typ")[the common curve theorem]
#let oi = link("maxwell-orbit-interpolation.typ")[orbit interpolation]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let fp = link("maxwell-folded-potential.typ")[the fourth-order contact estimate]
#let dd = math.dif
#let ii = math.upright("i")
#let dl = math.op("dlog")
#let dist = math.op("dist")

= Approximate curves at a folded contact

The first amplitude test for a reflected array
compares two radical sums on a small analytic arc.
If one vanishes and the other is constant, #fc
forces a pairing of the levels. We give an estimate
when the second comparison has a small error.
The extra hypothesis is a polynomial of bounded
degree and unit coefficient norm with a very small
restriction to the arc.

There is no condition on the geometry of the
polynomial curve. It can be arbitrarily close to
reducible or nonreduced curves. We need a precision
whose logarithmic cost is polynomial in the degree,
the number of levels and the input logarithmic
bounds. No lower bounds on the individual nonzero
even strengths are needed.

For a fixed angular gap this gives a polynomial
count when just $O(log n)$ pair sums are nonzero
and the largest is sufficiently small. For $o(n)$
such sums and corresponding smallness it gives a
subexponential count if $(log n)/delta=o(n)$. The
usual margins on the reflected geometry are retained.
We also allow much smaller errors in the normalized
direction of the pair sums.

The proof is on paper. Its continuation step uses
one orbit of sheets over a region with holes.
Inside a hole, sheets may join others on which
neither comparison is available.

#pagebreak()
= The contact arc

Take a sufficiently large integer $N$. Let
$2<=m<=N$, with real levels $u_1<dots<u_m$,
nonzero real $A_l$ and real $D_l$ satisfying
$
 max_l abs(D_l)=1, quad
 abs(u_l), abs(A_l), 1/abs(A_l), 1/abs(u_i-u_j)<=e^N
$
for all labels and all $i!=j$. For monic
$Q(v)=v^2+B v+D$ write
$
 R_l=Q(u_l), quad r_l^2=R_l, quad
    G=sum_l frac(A_l,r_l^3), quad F=sum_l frac(D_l,r_l) .
$
The coefficient $D$ is independent of the list $D_l$.

At two labels $i,j$ fix $w^3=-A_j/A_i$,
$c=w^2$, and use the arc
$
 R_i=t^2, quad R_j=t^2 (c+z(t)), quad
      z(0)=0, quad G=0 .                                     quad (1)
$
Choose $r_i=t$, $r_j/t$ near $w$ and any
$s_l=r_(l)(0)$ on the exterior $l!=i,j$. Set
$
 L_l=s_l^2=(u_l-u_i)(u_l-u_j), quad
 beta_l=frac(u_l-u_i,u_j-u_i), \
 lambda_l=frac(1+(c-1)beta_l,L_l), quad
 R_l=L_(l)(1+lambda_l t^2)+beta_l t^2 z(t).
$
The arc is unique on $abs(t)<=s=e^(-N^2)$ in
the small chart. Indeed $t^3 G$ at zero parameter
is $A_i+A_(j)(c+z)^(-3/2)$, with derivative
$3A_i/(2c)$ at zero. Inverse derivative, analytic
bounds and inverse available radii here cost
$e^(O(N))$. Contraction gives $z(t)=O(e^(O(N)) t^3)$
on twice the indicated disk.

#pagebreak()
= The estimate

*Theorem.* There is an absolute $C$ with the
following property. Suppose that for some complex
homogeneous polynomial $P(a,B,D)$ of degree
$1<=d<=N$, with maximum coefficient modulus one,
we have on $abs(t)<=s$
$
       abs(P(1,B(t),D(t)))<=eta, quad
       abs(t^2 F'(t))<=eta, quad eta=e^(-N^C) .              quad (2)
$
Then $w$ is real. For
$
 H_(0)(U)=2 sum_(l!=i,j) frac(A_l,s_l^3)(1+lambda_l U)^(-3/2)
$
with powers one at zero, we have
$
            max_(0<=p<=2m) abs([U^p] H_0)<=e^(-N) .          quad (3)
$
In fact all levels pair. On a pair $l,k$ use the
real ratio $v_(l k)=s_k/s_l$ for exterior labels,
and $v_(i j)=w$ on the starting pair. Then
$
  abs(A_k+v_(l k)^3 A_l)+abs(D_k+v_(l k) D_l)<=e^(-N).
$
The real projective involution
$y mapsto c/y$, in $y=(v-u_j)/(v-u_i)$,
takes every level to within $e^(-N)$ of its partner
in the original affine coordinate.

For the proof keep $N$ as an upper bound even
when the degree is small. The polynomial need only
be small in value as in (2). We will find a part
of its zero set close to the arc and continue
the comparisons on that part. Equations (1), (2)
are used at the original data, with no deformation.

#pagebreak()
= Precision and projection

Use $M$ for increasing bounds $exp(N^(O(1)))$
with absolute powers independent of two large
constants $K,C$ chosen in that order. Call a
modulus visible if it is at least $1/M$. This
convention permits a polynomial number of factors
bounded by $M$ in a product. Put
$
                 tau=e^(-N^K), quad rho=tau^(N^6) .
$
For continuation only we allow bounds
$M_K=exp(N^(O_(K)(1)))$ independent of $C$.

In homogeneous coordinates $q=(a,B,D)$ write
$g_(l)(q)=a u_l^2+B u_l+D$. Let $p_(l k)$ be the monic
quadratic with roots $u_l,u_k$ for each unordered
pair. Project from a unit vector $W$ to a projective
line. Require the following moduli to be visible.
+ $abs(P(W))$, $abs(a(W))$ and $abs(g_(l)(W))$.
+ The distance of $W$ from each complex plane
  spanned by two distinct $p_(l k)$, and from each
  plane of a line through $p_(l k)$ given by
  $
        g_k=c' g_l, quad (c')^3=(A_k/A_l)^2 .
  $

Indeed a coefficient estimate on the unit polydisk
gives a unit vector where $abs(P)>=3^(-d/2)$.
This remains visible on a ball of visible radius
by the derivative bound on twice the unit ball.
There are polynomially many planes. Inside that
ball tubes of a sufficiently small visible radius
about them occupy less than half
the volume by orthogonal projection. Normalize the
resulting vector. The spans used above have
visible conditioning by the level gaps, for the
monic points and for each of the indicated lines.

#pagebreak()
= Algebraic sheets and exceptional values

Choose an orthonormal frame $V_0,V_1,W$ and use
$
               q=V_0+b V_1+Y W .                            quad (4)
$
The frame in $W^perp$ can still be rotated.
$P(q)/P(W)$ is monic in $Y$. For bounded $abs(b)<=M$
all its coefficients and all its roots are bounded
by $M$, increasing powers. Work with the distinct
irreducible components, ignoring those contained
in $a=0$ or $g_l=0$. Every component is finite over
the projection line, of degree at most $d$.

Form a list $Z$ on the base projective line.
Include all projected $p_(l k)$, all branch values,
images of singularities and meetings of distinct
components, and all images of zeros of $a$ or $g_l$
on the retained components. This costs at most
$N^(O(1))$ values by Bézout, using a derivative in
the direction $W$ to detect ramification on the
smooth locus.

On each retained component consider two lists
of analytic germs at a regular sheet,
$
      g_l^(-3/2), quad "and separately" quad
                  g_l^(-1/2), a^(-1/2) .                     quad (5)
$
Use arbitrary consistent radicals. For each list
take an ordered basis from its members for their
linear span over the constants. Every initial
Wronskian of that basis is nonzero as a germ.
Indeed one may take constant linear combinations
with distinct orders, for which the leading
Wronskian is a nonzero Vandermonde times a monomial.
Independence of a sublist is preserved on all
regular sheets by continuation on the connected
normalization with finitely many points removed.
Sign changes do not affect it.

#pagebreak()
= Completing the list

Add to $Z$ the projections of all zeros and poles
of those initial Wronskians, using their squares.
These squares are rational on each component.
After taking out each undifferentiated column
factor, differentiation uses just rational functions
of $b,Y$. In detail, if $J(b,Y)=0$ defines the
component, take the derivative by
$
         partial_b-frac(J_b,J_Y) partial_Y .
$
Starting with $f=g^p$ from (5), the ratios
$f^((j))/f$ have denominator dividing
$g^j J_Y^(2j)$ and numerator degree $O((j+1)d)$.
This follows by differentiating the previous ratio
and adding its product with $p g'/g$. Thus a common
denominator per column and then the determinant
give polynomial degrees through size $m+1$.
Bézout bounds the number of added values by
$N^(O(1))$, including possible points over the
infinity of the preliminary coordinate.

Under a change of base frame the Wronskians
acquire only factors from the coordinate derivative
and homogeneous rescaling. This follows by triangular
row operations since the factors in each list
have equal homogeneity. Thus the completed list
works in every finite chart away from the previous
infinity. Include that infinity in $Z$.

Now rotate the base frame unitarily so that
$Z$ lies in $abs(b)<=R/2$ with $R=N^(O(1))$.
Indeed avoid polynomially many spherical caps of a
sufficiently small inverse polynomial radius when
choosing the new infinity. In (4) the projected
values $b_(l k)$ of $p_(l k)$ have visible pairwise
separations, and the projection derivative along
each line on page four is visible there. These are
the determinant tests on $W$ divided by bounded
coordinate factors.

#pagebreak()
= Choosing the starting disk

Write $b(t)$ for the projection of (1).
In a neighborhood of $p_(i j)$ the affine base
coordinate is a quotient of linear forms with
visible denominator. Indeed the projection of the
monic vector to $W^perp$ has visible norm by
page four, and $abs(b_(i j))<=R/2$. Thus
$
       b(t)=b_(i j)+gamma t^2+O(M abs(t)^4)
$
on a visible disk, with $1/M<=abs(gamma)<=M$ by
the derivative test. All bounds here precede $K$.
Choose a positive visible $t_0<s/16$ sufficiently
small. On $abs(t-t_0)<t_0/4$ the derivative differs
from $2 gamma t_0$ by less than half its modulus,
by the expansion on a larger disk. Hence the map
is injective there and its image contains a disk
of visible radius by the boundary distance estimate.

Choose a smaller disk still of visible radius whose
double lies in this image, inside $abs(b)<R$ and
at visible distance from $Z$. This is possible
by the polynomial size of $Z$. On the double disk
use the inverse $t=t(b)$ and represent the true
arc by (4), with coordinate $Y_(*)(b)$. All linear
forms $a,g_l$ there have visible modulus and
are bounded by $M$, by (1) and the bounds on
rescaling. Put $f_0=F(t_0)$. Integrating the
second estimate of (2) in the original $t$ disk
about $t_0$ gives
$
            abs(F(t(b))-f_0)<=M eta, quad abs(f_0)<=M .
$
On the same arc $G=0$ and $abs(P(q))<=M eta$
by homogeneity.

#pagebreak()
= One sheet with both comparisons

All $d$ roots $Y_(j)(b)$ of $P(q)$, counted with
repetition, can be taken holomorphic on this disk.
Here we include the discarded line components.
If any root agrees identically with $Y_*$ choose
it. Otherwise the sum over the roots of
$
                      log frac(M,abs(Y_*-Y_j))
$
is at least $log(1/eta)-log M$, increasing $M$
as needed. This follows by the product formula and
the lower bound on $abs(P(W))$. Choose the common
numerator large enough to make all terms positive.

On the circle of the smaller disk some summand
has mean at least $(log(1/eta)-log M)/d$.
By the Poisson inequality for the logarithm of a
holomorphic function, this summand throughout
its half disk is at least one third of that mean.
We obtain a single sheet with
$
               abs(Y_*-Y_j)<=M eta^(1/(3N)) .                quad (6)
$
It belongs to a retained component by the visible
moduli of $a,g_l$ on the true arc.

On this sheet choose signs by proximity to the
radicals on the arc, multiplying each monic radical
by a common square root of the homogeneous scale.
The following two functions are bounded in modulus
by $M eta^(1/(3N))$ on the half disk,
$
      cal(G)=sum_l A_l g_l^(-3/2), quad
      cal(F)=sum_l D_l g_l^(-1/2)-f_0 a^(-1/2) .              quad (7)
$
Indeed the two homogeneous expressions on the
true arc are respectively zero and a visible
rescaling of the error on page seven. Perturbing
all arguments as in (6) costs at most the indicated
bound by differentiation. We call this half disk
the starting disk and use its center as base point.

#pagebreak()
= A continuation estimate

We give the details for propagating smallness in
(7) without a lower bound on a nonzero Wronskian.
Let $W_j$ be the first $j$ column Wronskian of a
basis from (5), put $W_0=1$ and take
$
       v_1=W_1, quad
       v_j=frac(W_j W_(j-2),W_(j-1)^2) quad (j>=2).
$
The squares are rational of degree at most $N^(O(1))$
on the component in the sense of number of preimages
of a general value, unless constant. This follows
from the same degree estimates as on page six.
They are nonzero and regular off $Z$ for finite $b$.

If a zero-free holomorphic function $v$ on a disk
of radius $r$ takes each value at most $L$ times,
then at the center $abs(v'/v)<=O(L/r)$.
Here is a proof. Rescale a half disk to the unit
disk and let $g$ be a logarithm. Take a maximizer
$z$ of $(1-abs(z)) abs(g'(z))$ after this rescaling.
On the disk at $z$ of radius $(1-abs(z))/2$ the
derivative is bounded by $2 abs(g'(z))$. On a
sufficiently small absolute fraction of this disk,
Cauchy's estimate bounds its variation by half
$abs(g'(z))$. Linear comparison on the boundary
shows the image under $g$ contains a disk of radius
at least a fixed multiple of $abs(g'(0))$.
Exponentiation would give more than $L$ preimages
of one value for $abs(g'(0))$ sufficiently large
compared with $L$. This proves the estimate.
A constant function needs no estimate.

Apply this to $v_j^2$ on a regular sheet over a
disk of radius $dist(b,Z)/2$. On any continuation
$
      abs(v_j'/v_j)<=N^(O(1))/dist(b,Z) .
$

#pagebreak()
= Normalized divisions

Starting from the base point consider paths in
$abs(b)<=2R$ with
$
                integral frac(abs(dd b),dist(b,Z))
                                    <=N^(O_(K)(1)) .           quad (8)
$
Their ordinary lengths are polynomial with powers
allowed to depend on $K$. By page nine, each $v_j$
divided by its initial value, and the reciprocal,
are bounded by $M_K$ along such a path. This holds
also on a smaller starting disk of visible radius,
using straight segments from the base point.

Write $u_j$ for these normalized divisors locally
on this page only. For a function $f$ in the span
of the basis of size $l$ let
$
         f_0^*=f, quad f_j^*=(f_(j-1)^* / u_j)' .
$
Then $f_l^*=0$. Indeed before normalization each
successive divisor is the result of applying the
previous steps to the next basis member. To check
this, the operator after $j-1$ steps annihilates
the first $j-1$ members and has leading coefficient
$1/(v_1 dots v_(j-1))$. The monic operator with
that kernel is the Wronskian with a final function
column divided by $W_(j-1)$. Using
$v_1 dots v_(j-1)=W_(j-1)/W_(j-2)$ for $j>=2$
gives the stated recursion. Normalization changes
the operators by constants only.

For $f$ either function of (7), the initial values
through all the steps are bounded by
$M_K eta^(1/(3N))$, by Cauchy on nested disks with
visible radius losses per step. Integrate backwards
in the recursion along the path. Each step costs
at most $M_K$, including path length. Thus the
same bound holds for $f$ at the endpoint.
The identities use analytic continuation of the
chosen germs, including signs, along that path.

#pagebreak()
= The region with holes

About each $b_(l k)$ delete an open disk of radius
between $tau$ and $2 tau$, choosing the radius so
that its boundary stays at distance at least
$tau/(10(abs(Z)+1))$ from $Z$. Here $abs(Z)$
denotes cardinality. This is possible by deleting
short radial intervals. The disks are disjoint
by visible separation.

Around the remaining points of $Z$ outside these
disks make a second family of deletions. Use
$rho<=rho_*<=M rho$ such that no pairwise distance
of those points is between $rho_*$ and $100 rho_*$.
Indeed one of the first $abs(Z)^2+1$ successive
scales with ratio $101$ starting at $rho$ works.
Distance at most $rho_*$ then groups the points
into classes of diameter at most $rho_*$. Use
one open disk of radius $2 rho_*$ centered at a
member of each class. They are disjoint from one
another and from the earlier disks. We call these
the small disks and the earlier ones the contact
disks. The starting disk is clear of all deletions,
shrinking it by a fixed factor if needed.

Let $Omega$ be the closed complement of the holes
on the sphere. Take the connected part $S$ of the
retained covering over $Omega$ containing the sheet
of (6) at the base point. This is an unramified
cover of degree $1<=d_0<=d$, a compact surface with
boundary. We will integrate only on this surface.
In particular a branch value inside a deleted
disk might exchange one of its sheets with one
not belonging to $S$. No individual meridian
inside the disk is used.

#pagebreak()
= Short paths to every sheet

Over $Omega$ truncated to $abs(b)<=R$, each point
of $S$ is reachable from the chosen base sheet by
a path in the covering. Indeed the outside disk
including infinity contains no exceptional value
and lifts to disjoint disks. Paths there can be
moved to their boundary. We explain why we may
use (8) to reach the same sheet, allowing paths
in the regular locus off $Z$.

Cover the truncated region by polynomially many
open disks, with powers depending on $K$, each
centered in the region and of radius at most
$dist(b,Z)/4$ at its center. To see this, divide
the distances to $Z$ into dyadic ranges $[r,2r]$
between $rho$ and $2R$. There are $N^(O_(K)(1))$
ranges. Each range lies in a union of $abs(Z)$
disks of radius $2r$. In each, a square grid of
mesh $r/100$ permits a disk of radius $r/8$ per
occupied square, centered in the required set.

Take all lifts of these disks to the same
algebraic component over the regular locus.
A path as above gives a chain of intersecting
lifted disks. Erase repetitions in the chain,
keeping intersections and the two specified
endpoints. There are at most $d$ lifts per disk.
Joining intersection points by projected chords
within each disk gives (8), at bounded cost per
disk, and reaches the required sheet. The new path
need not give prescribed radical signs. We need
only one common choice giving both small values
at that sheet.

Thus (7) holds with bound $M_K eta^(1/(3N))$
there, also on each continued disk of radius
$dist(b,Z)/8$ at a boundary point by one extra
segment. Choose $C$ after $K$ so this bound is
at most $tau^100$.

#pagebreak()
= Two small evaluations

The remaining estimates use only $M$, independent
of $K$. Work along each lifted boundary and on its
local extensions of radius $tau/(1000(abs(Z)+1))$
for contact disks, $rho_(*)/16$ for small disks.
The conclusion on (7) applies there. In (4) the
vector norm is at least one and at most $M$.

If the smallest modulus $abs(g_l)$ is sufficiently
small on a visible scale, a second $abs(g_k)$ is
at most $M abs(g_l)$. Indeed otherwise the one
term of largest required size cannot be balanced
in $cal(G)$, by the bounds on the $A_l$.
In this case $a$ and all other evaluations have
visible modulus, by interpolation of the quadratic.
For example
$
        q=a p_(l k)+O(M abs(g_l))
$
in coefficient norm, by linear interpolation after
removing the leading term. This first bounds $a$
from below, then gives the other lower bounds.

Use the monic coordinates $x=g_l/a$, $y=g_k/a$.
Writing $v$ for the chosen ratio of radicals of
$g_k,g_l$, we have
$
 abs(A_l+A_k/v^3)<=M abs(x)^(3/2), quad y=v^2 x .
$
Here $abs(v)$ and its reciprocal are at most $M$.
Consequently, for some $c'$ on page four,
$
 y=c' x+O(M abs(x)^(5/2)), \
 b-b_(l k)=gamma' x+O(M abs(x)^2), quad
                   1/M<=abs(gamma')<=M .                    quad (9)
$
The first estimate uses the separated cube roots
and the second uses projection along this tangent.
All constants and the required smallness threshold
are fixed before the deletion scales.

#pagebreak()
= Boundary alternatives

On a contact circle at $b_(l k)$ any such two
small labels must be $l,k$ by projected separation.
In (9) we then have
$
                    tau/M<=abs(x),abs(y)<=M tau .
$
This also holds on the indicated local extensions.
By continuity on each connected lifted circle
we have exactly one of two cases.

+ It stays near $p_(l k)$, satisfying (9)
  with one fixed $c'$.
+ All $abs(g_j)$ are visible everywhere on it.

In detail, fix a visible threshold for the preceding
page. A minimum below it on the collar is at most
$M tau$, smaller than half the threshold. The same
gap applies to the distinct possibilities for $y/x$
by separation of the three slopes. One can exchange
the order of $l,k$ in (9) by inversion. These
alternatives hold on the attached extensions as
well. On a small circle and its extensions, all
$abs(g_j)>=tau/M$, since in (9) the distance from
the projected contact is now at least $tau/2$.

Select an active set of labels as follows. Put
$alpha_l=abs(A_l)^(2/3)$. For a lift near $p_(l k)$,
(7) gives
$
              abs(D_l+D_k/v)<=M tau^(1/2) .                  quad (10)
$
Use the visible bounds on $a$ and the exterior
evaluations, and $abs(f_0)<=M$. Sort the nonzero
$abs(D_l)$ in decreasing order starting at one.
Stop before the first consecutive drop by a factor
larger than $J$, taking all if there is no such
drop. Here $J$ is a bound of size $M$ larger than
four times the bounds on $abs(v),1/abs(v)$.
Use the labels before the drop as the active set.

#pagebreak()
= The multiplicity matrix on the region

Every active modulus is at least $J^(-m)$, hence visible.
By (10) a near crossing involving an active label
has both labels active. On it
$
                        c'=alpha_k/alpha_l .                 quad (11)
$
Indeed $v$ is within $M tau^(1/2)$ of a real
number and within $M tau^(3/2)$ of a cube root
of $-A_k/A_l$. The two nonreal roots have visible
imaginary parts. This proves (11) with no use of
the signs away from the boundary.

Relabel the $h$ active indices in increasing order.
Let $M_(l k)$ count the sheets near $p_(l k)$
over the corresponding contact circle, for two
distinct active labels. Thus each lifted circle
of covering degree $e$ in the first alternative
contributes $e$. Use zero diagonal. The matrix
$sans(M)$ with these entries is symmetric and
nonnegative integral. We claim
$
                     sum_k M_(l k)=d_0 .                     quad (12)
$
In particular $h>=2$. To prove this and the next
identity we record a boundary variation estimate.

On any continued sheet with $b$ confined to a disk
of diameter $r<=1$ in $abs(b)<=2R$, each of $Y,a,g_j$
varies from its starting value by at most $M r^(1/d)$
along any connected path there. Indeed evaluating
the monic polynomial in $Y$ at the initial base
coordinate and current root gives modulus at most
$M r$ by the coefficient bounds. Hence the current
root is within $M r^(1/d)$ of some initial root.
A connected union of the resulting disks has
diameter at most $2d$ times the radius, which is
absorbed in $M$. The linear forms follow from (4).

#pagebreak()
= Winding and variation

Use positive base orientation for circles about
the holes. A lifted circle of degree $e$ makes $e$
base turns. By page fifteen on the local extensions,
followed by Cauchy's estimate, the total variations
of $a,g_j$ along the lifted circle are at most
$
          M tau^(1/d) quad "or" quad M rho^(1/d)
$
for contact or small circles respectively. In fact
one may take $r$ a fixed multiple of $tau$ or
$rho_*$, then the derivative costs the reciprocal
extension radius and the length is at most $2 pi d$
times the circle radius. The bounds absorb the
polynomial factor from the contact extension.

Thus every small circle contributes zero winding
to $g_l$ since $M rho^(1/d)$ is much smaller than
$tau/M$. The same holds on a contact circle for a
visible $g_l$. Near a contact involving $l$, the
factor $a$ in $g_l=a x$ has zero winding while
$x$ winds $e$ times by the second formula of (9).
On the outer circle $abs(b)=R$, the total winding
of $g_l$ is $d_0$. Indeed the exterior disks are
regular through infinity and $g_l/b$ is nonzero
there in the rescaled frame since all projected
zeros were included in $Z$. Apply the argument
principle on $S$ truncated at this outer circle.
There are no zeros or poles inside the region.
This proves (12).

Now take ordered distinct active labels $l,j$.
On $S$ use the holomorphic differential
$
        omega=frac(a dl g_l-dd a,g_j) .                  quad (13)
$
It is invariant under changing the representative
of the projective vector, including at infinity.
Where $a!=0$ it equals $R_j^(-1) dl R_l$ in monic
coordinates $R_p=g_p/a$ with $dl x=frac(dd x,x)$.

#pagebreak()
= Boundary integrals

The sum of integrals of (13) around the lifted
circles is zero by Stokes. A small circle costs at
most $M tau^(-2) rho^(1/d)$ by the bounds just given.
A contact circle where $g_l,g_j$ are both visible
costs at most $M tau^(1/d)$.

Near $p_(l j)$ write $x=R_l$, $y=R_j$. Then
$
    omega= -dd(1/(c' x))+
                    O(M tau^(1/2)) dl x .
$
The exact term has zero integral and $dl x$ has
total absolute integral at most $M$. For the
latter use $abs(x)<=M tau$ also on the extensions
and $abs(x)>=tau/M$ on the circle. So this case
costs at most $M tau^(1/2)$.

At $p_(l k)$ with $k!=l,j$ the coefficient
$1/R_j$ in front of $dl x$ is
$
       frac(1,(u_j-u_l)(u_j-u_k))+O(M tau) .
$
Thus the integral divided by $2 pi ii$ is $e$
times this leading coefficient up to $O(M tau)$.

At $p_(j k)$ with $k!=l,j$ use $x=R_j$,
$Delta=u_j-u_l$. Then
$
  R_l&=L+T x+O(M tau^(5/2)), \
  L&=Delta (u_k-u_l), quad
  T=frac(u_k-u_l-(alpha_k/alpha_j) Delta,u_k-u_j) .
$
This is monic interpolation with (9), (11). The
remainder has total variation at most $M tau^(5/2)$
by the same Cauchy argument on the extensions.
Hence the integral of $omega= x^(-1) dl R_l$
divided by $2 pi ii$ is $e T/L+O(M tau)$.

#pagebreak()
= Opposite parities

Multiply the sum of the integrals divided by
$2 pi ii$ by $-Delta$. We have proved
$
 sum_(k!=l,j) frac(M_(l k),u_k-u_j)
  &= sum_(k!=l,j) M_(j k) (
          frac(1,u_k-u_j) -
          frac(alpha_k Delta,alpha_j (u_k-u_l)(u_k-u_j))) \
  &quad + O(M tau^(1/(2d))) .                                quad (14)
$
There are only polynomially many summands, and
$rho=tau^(N^6)$ permits the losses above. Relation
(14) applies even when $M_(l j)=0$.

Use the matrix argument on pages nine through
fourteen of #fc. Specifically (12), (14) are
(5), (8) there on the active indices with degree
$d_0$. The degree bound used at the end of that
argument can be replaced by $d_0<=N$. To recall
the error dependence, the skew matrix with entries
$
                  frac(alpha_l+alpha_j,u_l-u_j)
$
off the zero diagonal is compressed to the
orthogonal complement of the constants. On the
complement of its kernel it has inverse norm at
most $M$ by the Cauchy determinant estimates there.
The compression anticommutes with $sans(M)/d_0$ up
to $O(M tau^(1/(2d)))$ by (14), whereas the latter
restriction has trace $-1$. Thus $h$ is even and
the kernel is spanned by a unit vector $k$ with
alternating entries of visible moduli. The same
trace calculation gives
$
          sum_(l,j) M_(l j)(k_l+k_j)^2<=M tau^(1/(2d)) .
$
Since every positive entry is at least one, every
near crossing involving active labels joins
opposite parities, for $K$ sufficiently large.

#pagebreak()
= An energy estimate

Using just the ordered active labels define on $S$
$
             Pi=frac(product_(l " odd") g_l,
                      product_(j " even") g_j).
$
The labeling for this product follows page fifteen.
It is holomorphic, including at infinity by the
equal number of factors. On a small circle we have
$
            abs(Pi)<=M tau^(-m), quad
       integral abs(dd Pi)<=M tau^(-m-1) rho^(1/d) .
$
Indeed differentiate the product and use the
lower bounds and variations of pages fourteen
and sixteen.

On a contact circle all factors are visible unless
two active labels are involved in a near crossing.
In that case they appear on opposite sides, and
their quotient is $c'$ or $1/c'$ up to $O(M tau^(3/2))$
on the extensions too. Its total variation costs
$M tau^(3/2)$ by Cauchy's estimate. Consequently on
every lifted contact circle
$
            abs(Pi)<=M, quad
          integral abs(dd Pi)<=M tau^(1/d) .
$
Stokes gives for the Dirichlet integral, using the
boundary orientation on $S$,
$
  frac(1,2 ii) integral_S dd overline(Pi) ∧ dd Pi
      =frac(1,2 ii) integral_(partial S) overline(Pi) dd Pi
      <=M tau^(1/d) .                                       quad (15)
$
The integrand on the left including its factor
is $abs(Pi')^2$ times ordinary area in any local
holomorphic coordinate. We used the small-circle
bound with $rho^(1/d)=tau^(N^6/d)$ to absorb all
losses there. Neither extension of $Pi$ into the
holes nor degree control on a filling is needed.

#pagebreak()
= Back to the contact arc

Use (15) on the sheet of (6) on the starting disk.
The mean inequality for the squared derivative
on its inner half shows $Pi$ differs there from
its central value by at most $M tau^(1/(2d))$.
This value $k_0$ and its reciprocal have modulus
at most $M$, by visibility on the disk and (6).
From now on $i,j$ again denote the original pair.

On the true arc take the products $P_+,P_-$ of
the monic evaluations on the odd and even active
labels. In view of (6) and the equal homogeneities,
on a $t$ disk of visible radius about a point
$t_*$ of $abs(t-t_0)<t_0/4$,
$
                 abs(P_+-k_0 P_-)<=M tau^(1/(2d)) .
$
Indeed we may shrink the initial base disk by
a fixed factor and pull it back using the derivative
bound on page seven. The products are bounded by
$M$ on $abs(t-t_*)<=4 abs(t_*)$, inside $abs(t)<s$.

In what follows write $epsilon$ for bounds
$
                     M tau^(1/N^J)
$
with an absolute $J$ allowed to increase a fixed
number of times, independently of $K,C$.
Hadamard's three-circle estimate at $t_*$ now gives
$
              abs(P_+-k_0 P_-)<=epsilon
                               quad (abs(t)<=abs(t_*)) .     quad (16)
$
Indeed enlarge to radius $2 abs(t_*)$ about $t_*$
using outer radius $4 abs(t_*)$. The logarithmic
weight on the original small disk is at least
$1/N^(O(1))$ by the visible radius. The resulting
disk contains the indicated disk about zero.
Cauchy estimates through $O(N)$ orders on visible
disks cost only $M$.

#pagebreak()
= Detecting both signs of the parameter

The orders of $P_+,P_-$ at zero are twice the
numbers of starting labels $i,j$ in their respective
products. The leading coefficients are visible.
By (16) these orders agree. Thus either both labels
are active on opposite sides, or both are inactive.

Use $x=R_i$, $y=R_j$ as coordinates at the contact
and write $T(x,y)=P_+-k_0 P_-$ for the polynomial
in these coordinates. We claim
$
                        abs(T_(y)(0,0))>=1/M .                 quad (17)
$
In the first case exactly one product contains
$R_j$ and all its other factors have visible modulus
at the contact. The other product has a factor $x$.

In the second case put
$
   phi(v)=frac(product_(l " odd")(v-u_l),
                      product_(l " even")(v-u_l))
$
on the active labels. For roots $v_1,v_2$ of $Q$,
$
                 P_+/P_-=phi(v_1) phi(v_2) .
$
The partial fractions of $phi$ have constant term
one and strictly positive residues at the even
levels, by interlacing and the monic polynomials.
Each residue is visible by the gap bounds.
Thus $abs(phi'(u_j))>=1/M$, since all terms of the
derivative have the same sign there. Also
$abs(phi(u_i))>=1/M$. Along $x=0$ the roots are
$u_i$ and $u_j-y/(u_j-u_i)$. Hence the derivative
in $y$ of the quotient has visible modulus.
Since $P_-$ is visible and the quotient differs
from $k_0$ by at most $epsilon$ at the contact,
this proves (17) also in the inactive case.

#pagebreak()
= The moment estimate

By (17) on a smaller visible bidisk every divided
difference in $y$ at fixed $x$ has modulus at least
$1/M$. Indeed bound the second derivatives by $M$
and compare with the derivative at zero.
Apply (16) at $t,-t$. We obtain on a visible disk
$
           abs(t^2 (z(t)-z(-t)))<=epsilon .
$
Dividing on the boundary and using the maximum
principle gives $abs(z(t)-z(-t))<=epsilon$ there
and inside. On the same disk write (1) as
$
       0=A_i+A_(j)(c+z)^(-3/2)+t^3 H(t^2,z), \
  H(U,z)=sum_(l!=i,j) frac(A_l,s_l^3)
       (1+lambda_l U+beta_l U z/L_l)^(-3/2).
$
Average the equations at the two parameters.
All functions of $z$ in this expression have
derivative bounded by $M$. Hence the first two
terms sum to at most $epsilon$ in modulus.
Their derivative at zero is visible. On a smaller
visible disk this gives $abs(z(t))<=epsilon$.
Using the equation again, dividing on the boundary
by $t^3$ and returning to the interior gives
$
              abs(H_(0)(t^2))=2 abs(H(t^2,0))<=epsilon .
$
Cauchy's estimates give (3) with $epsilon$ in
place of $e^(-N)$.

The second inequality in (2) now yields
$
  abs(D_i+D_j/w)<=epsilon, quad
  abs(sum_(l!=i,j) frac(D_l,s_l) lambda_l^p)<=epsilon
                         quad (1<=p<=2m).
$
Indeed all Laurent coefficients of $F$ from
order $-1$ through $4m$ except order zero are
bounded by $M eta$. In $t F$ replace $z$ by zero
at cost $epsilon$ through these orders, and use
the binomial expansion.

#pagebreak()
= Pairing the levels

Divide (3) with the improved precision by the
nonzero binomial coefficients at cost $M$ to get
$
  abs(sum_(l!=i,j) frac(A_l,s_l^3) lambda_l^p)<=epsilon
                         quad (0<=p<=2m) .
$
As on pages eighteen and nineteen of #fc, no three
slopes lie in one disk of sufficiently small visible
radius. Indeed interpolate the quadratic
$
     1+(c-1) frac(v-u_i,u_j-u_i)-lambda (v-u_i)(v-u_j)
$
at the three levels with a common slope and evaluate
at $u_i$. Likewise at most one slope is that close
to zero by the affine numerator. For each exterior
$l$ test the displayed moments with
$product_(k!=i,j,l) (v-lambda_k)$. All factors at
$lambda_l$ but at most one are visible, and
$abs(A_l/s_l^3)$ is visible too. Thus there must
be a unique partner $k$ with slope difference at
most $epsilon$. This pairs the exterior with
visible separations between pairs and from zero.

If the exterior is nonempty, the slope difference
at a pair gives
$
    (u_l-u_j)(u_k-u_j)=c (u_l-u_i)(u_k-u_i)+O(epsilon) .
$
Since all four factors are real and visible, $c$
cannot be the square of a nonreal cube root.
If the exterior is empty use $max_l abs(D_l)=1$
and the starting comparison on page twenty-two.
In both cases $w$ is real. Thus $c>0$ and $L_l,L_k$
have the same sign in every exterior pair, so
$s_k/s_l$ is real. The displayed relation gives
the stated involution to accuracy $epsilon$ by
the visible denominators in the fractional linear
change and its inverse.

#pagebreak()
= Finishing the estimates

Use a single slope for each exterior pair in
both moment displays, a change of at most $epsilon$.
Lagrange interpolation at the separated slopes
costs at most $M$ using their product denominators.
For the $D_l$ use also a factor $v$ in the test
polynomial, dividing by the selected slope.
Thus on each exterior pair
$
     abs(frac(A_l,s_l^3)+frac(A_k,s_k^3))
    +abs(frac(D_l,s_l)+frac(D_k,s_k))<=epsilon .
$
Multiplying by the appropriate powers of $s_k$
gives the coefficient comparisons. The starting
pair uses (1) and the Laurent coefficient on
page twenty-two.

To specify the order of the constants, first fix
all powers in $M$ and $J$ on pages four through
eight and thirteen through twenty-four. The
Wronskian degree and list size bounds are absolute
polynomials. The dependence on $K$ of the length
of a disk chain on page twelve enters only through
the continuation estimate. Thus we can take $K$
large enough to have all required smallness
comparisons with $1/M$ and finally $epsilon<=e^(-N)$.
Then fix the powers in $M_K$ on pages nine through
twelve and choose $C$ sufficiently large that
$M_K eta^(1/(3N))<=tau^100$, also absorbing (6).
This completes the theorem.

In particular the argument tolerates all branch
values coalescing at arbitrary rates. A component
of the covering over the punctured region may
change if one changes the radii. All its sheets
in the proof refer to the same fixed deletion,
and the integer $d_0$ is used only for that
deletion.

#pagebreak()
= Few significant even strengths

Here is one situation where no approximation
hypothesis has to be imposed. In the theorem take
a set $I$ of $k>=1$ labels containing a label $h$
with $abs(D_h)=1$. Assume
$
     k 2^(k-1)<=N, quad
     abs(D_l)<=e^(-N^(C+1)) quad (l in {1,...,m} without I).
$
By increasing $C$ in the theorem if necessary, the
single condition
$
             sup_(abs(t)<=s) abs(t^2 F'(t))<=e^(-N^(C+1))
                                                                    quad (18)
$
implies all its conclusions.

Indeed choose $f_0$ to be the value of $F$ at $t=s$.
On $abs(t)=s$ we have $abs(f_0)<=M$ and the sum
restricted to $I$ differs from $f_0$ by at most
$M e^(-N^(C+1))$ by integration. With $g_l$ as
before take the product over $epsilon in {1,-1}^I$
of
$
 sum_(l in I) epsilon_l D_l sqrt(a)
        product_(p in I,p!=l) sqrt(g_p)
             - f_0 product_(p in I) sqrt(g_p) .
$
This is a homogeneous polynomial of degree
$k 2^(k-1)$. Changing the sign of $sqrt(a)$ permutes
the factors. Changing the sign of any $sqrt(g_p)$
permutes them up to a common minus sign, which
cancels in the product. At $Q(v)=(v-u_h)^2$ the
modulus is
$
                      product_(p in I,p!=h) abs(u_p-u_h)^(2^k),
$
visible since $2^k<=2N$. Hence the maximum
coefficient modulus is visible as well.

#pagebreak()
= A bound for reflected arrays

On the circle one factor of this product is at
most $M e^(-N^(C+1))$ in modulus, taking the signs
of (1), and the rest together cost at most $M$.
Divide by the maximum coefficient modulus and use
the maximum principle to get (2). This proves the
claim on page twenty-five.

Use the reflected sites $(T,T^2,0)$ and strengths
$
   T=plus.minus a_l, quad 0<a_1<dots<a_m<=1, quad n=2m, \
   q_(l,plus.minus)=plus.minus b_l+sigma D_l, quad
      max_l abs(D_l)=1, quad u_l=a_l^2, quad A_l=a_l b_l .
$
Assume the geometric hypotheses of page two of
#oi with fixed $A,B>=1$ and no omissions.
Thus $n^(-A)<=abs(q_(l,plus.minus))<=1$, the signed
node gaps are at least $n^(-A)$, and any four
distinct nodes $I$ with sum of modulus at most
$n^(-B)$ are two complete levels or satisfy
$
  min_(epsilon in {1,-1}^I)
         abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta .
$
Use $delta=1$ if only complete levels occur.
Otherwise require $C_* h_* log n<=delta<=1$,
where $h_*$ is the largest gap of the angles
$arccos T$ including the endpoints $0,pi$ and
$C_*$ is sufficiently large in terms of $A,B$.

*Corollary.* There are fixed $L,E$ depending only
on $A,B$ such that for every sufficiently large $n$
and integer $N>=n^L$ the following holds. Suppose
$
       0<sigma<=e^(-N^E), quad k 2^(k-1)<=N
$
and at most $k$ of the $abs(D_l)$ exceed $e^(-N^E)$,
where $1<=k<=m$. Then the off-plane physical
equilibria are isolated on their positive complex
lifts and their number with local multiplicities
is at most $N^(O_(A,B)(1)) n^(O_(A,B)(1/delta))$.

#pagebreak()
= Applying the disk estimates

In fact we may replace the restriction on the
$D_l$ in the corollary by the following alternative
on every arc (1). Take every $i<j$, every $w$ and
all exterior signs.
+ Either (18) fails,
+ or the polynomial in (2) is available on that arc
  with the stated precision.

Take $C$ as on page twenty-five. Since the
amplitude is small, the $abs(A_l)$ and the level
gaps have inverse polynomial lower bounds. Thus
the hypotheses on page two hold. In the second
case with (18) we have (3) by the theorem. Fix
the powers of #oi including $C_1,C_0$ there and
take $L>C_1+C_0+1$. Thus this case uses the matching
test on page two there, with no common matching
assumption. It has both disk estimates on page
nine of #pl, using the matching scale and the
variation in #oi.

In every remaining chart take the ordinary scale
$theta=1$. At the central input the scalar
$(t p'_(*) -p_*)/sigma$ on the small stationary graph
is
$
                    2t^2 F'(t)+O(n^(O(1)) sigma) .
$
This is (16) on page twenty-one of #fc and the
uniform analytic estimate on page eleven of #pl.
It holds on the fixed inverse polynomial disk
there. That disk and its smaller disk in (5)
there contain $abs(t)<=e^(-N^2)$ for large $n$.
Take $E>C+2$ so the error is absorbed by failure
of (18). We have the required lower estimate
with right side replaced by $e^(-N^(C+1))$. The
ordinary upper estimate under input variation is
unchanged since it uses no lower test, as on pages
twenty and twenty-one of #oi.

#pagebreak()
= Dependence on the degree

For clarity the lower bounds enter the count in
two ways on pages twenty-three through twenty-five
of #oi. First, nonvanishing of the disk function
at some point suffices for the isolation argument.
Second, Jensen's formula in the input parameter
and the Poisson estimate in $t$ use the logarithm
of the upper to lower ratio, with a polynomial
loss. The lower bounds persist up to a factor two
at sufficiently close good centers by continuity.
There is no lower bound on their displacement.
There are polynomially many charts contributing
to the negative Laplacian estimate there. Thus
the new cost is polynomial in $N$ after summation.
The positive area estimate, sign sum, mesh and
the separate outer count are unchanged. This
proves the corollary, including the alternative.

In particular take $N=ceil(n^L)+k 2^(k-1)$. For
$delta=1$, a fixed multiple of $log n$ significant
pair sums costs a polynomial and $k=o(n)$ costs
$exp(o(n))$. The latter also holds for the angular
version if $(log n)/delta=o(n)$. The required
smallness of the amplitude and tail depends on
$N$ as stated. For fixed support and arbitrary
amplitude one may instead use #fp.

For unrestricted directions the product on page
twenty-five can have exponential degree. Taylor
approximation on the disk alone gives no precision
of the size (2) relative to the allowed degree.
Consequently the argument leaves open both the
general small-amplitude bound without an
approximation test and the maximum for arbitrary
signed arrays.
