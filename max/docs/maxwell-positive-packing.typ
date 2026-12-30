#set document(title: "Linear packing for comparable positive Coulomb charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let area = math.cal("H")
#let logunov = "https://sites.math.washington.edu/~blwilson/Nodal/LogunovYauconjecture.pdf#page=3"
#let simon = "https://lwmath.github.io/files/Simon_GMT.pdf#page=71"
#let legendre = "https://dlmf.nist.gov/18.12.E11"
#let addition = "https://dlmf.nist.gov/14.30.E9"

= Linear packing for comparable positive charges

Take $N>=2$ distinct sites $p_i in RR^3$ with positive strengths
$q_i$. Away from the sites set
$
 d_i=norm(x-p_i), quad d=min_i d_i, quad V=sum_i q_i/d_i,
 quad F=-nabla V, \
 S=sum_i q_i/d_i^3, quad D=sqrt(V/S), quad q_* = min_i q_i.
$
At a finite selection of zeros of $F$ off the sites take pairwise
disjoint open balls with radii $0<r_x<=d(x)/2$.

*Theorem (paper proof).* For an absolute constant,
$
    sum_x (r_x/D(x))^2 <= C sum_i (q_i/q_*)^(2/3). quad (1)
$
In particular the bound is linear in $N$ for equal charges or for
any fixed bound on their ratios. The order in $N$ is sharp by
widely separated pairs of equal charges. There is no restriction on
$d/D$, the sizes of the selected balls, the separation of the sites,
or the order or isolation of the zeros.

For arbitrary ratios one can take the smaller of (1) and the
$C N log^3(2N)$ bound of #link("maxwell-residue-packing.typ")[Near-linear
packing by projected Coulomb moments]. The latter uses a signed
version of the cost. Positivity enters twice here, in a test by a
nonnegative polynomial on the sphere and in estimating the force
of a concentrated group of charges. The proof below makes no use
of the line bound for radicals.

*Stronger theorem.* For comparable positive charges and each fixed
$3/2<alpha<=2$ we have $sum_x (r_x/d(x))^alpha <= C_alpha N$,
with the constant also depending on the ratio bound. Page eleven
gives the general statement. Neither estimate drops the size weight.

#pagebreak()
= Detecting a moment at a nearest site

Normalize $q_*=1$ by common rescaling, which leaves $D$ and the
zeros unchanged. At *any* point $x$ off the sites put
$
    B=d V, quad v_i=frac(d(p_i-x),d_i^2), quad
    lambda_i=frac(q_i,d_i V) .
$
Then $norm(v_i)<=1$ and the positive $lambda_i$ sum to one.
For a nearest site $p_a$ the vector $omega=v_a$ is a unit vector
and $lambda_a=q_a/B>=1/B$. In particular $B>=1$.

Use Legendre polynomials with $P_(k)(1)=1$. On the unit sphere
with uniform probability, the nonnegative polynomial
$
  Q(u)=frac(1,(l+1)^2)
       (sum_(k=0)^l (2k+1) P_(k)(omega dot u))^2
$
has mean one since the $P_k$ are orthogonal with squared norms
$1/(2k+1)$. Its value at $omega$ is $(l+1)^2$. Write
$Q(u)=sum_(k=0)^(2l) c_k P_(k)(omega dot u)$. Thus $c_0=1$
and $abs(c_k)<=2k+1$ by positivity and $abs(P_k)<=1$ on $[-1,1]$.
The latter norm bound also follows from the
#link(addition)[spherical harmonic addition formula].

Extend each term harmonically to the ball by multiplying by
the radius to its degree. Denote the result by $H$. By the maximum
principle $H>=0$ on the closed ball. For
$l=ceil(sqrt(2B/q_a))$ we therefore have
$
       sum_i lambda_i H(v_i)>=lambda_a (l+1)^2>=2. quad (2)
$
Only the nearest site's weight is needed here. Other sites nearer
the center of the inverted ball can have arbitrary radii.

#pagebreak()
= A quantitative field value

Fix $0<tau<=1/2$ and put
$
      delta=frac(d,V(x)) sup_(B(x,tau d)) norm(F).
$
We claim
$
        delta>=exp(-C_tau sqrt(B/q_a)). quad (3)
$
For $norm(y)<1$ the normalized potential
$
  W(y)=frac(V(x+d y),V(x))=
    sum_i frac(lambda_i,sqrt(1-2 v_i dot y+norm(v_i)^2 norm(y)^2))
$
has homogeneous harmonic terms $W_k$. By the
#link(legendre)[Legendre generating function],
$
    W_(k)(omega)=sum_i lambda_i norm(v_i)^k
             P_(k)(omega dot v_i/norm(v_i)).
$
Consequently $sum_i lambda_i H(v_i)=sum_k c_k W_(k)(omega)$.
The constant term is one.

On the sphere of radius $tau$ we have $abs(W-1)<=tau delta$.
By orthogonal projection and the addition formula,
$
   abs(W_(k)(omega))<=(2k+1) tau^(1-k) delta quad (k>=1).
$
Indeed the reproducing kernel for the degree $k$ part under
uniform probability has modulus at most $2k+1$. Insert the
last estimates in (2) to get
$
    1<=delta sum_(k=1)^(2l) (2k+1)^2 tau^(1-k),
$
which proves (3).

The estimate will be used on balls with one fixed small $tau$.
At a root a refinement gives a finite-order bound as well.


#pagebreak()
= A nearest-site bound on the field order

At a root let $k$ be the field order, the first degree with a nonzero
homogeneous term. This is finite by (3) and analyticity. Then every
nearest site $p_a$ satisfies
$
   (floor(k/2)+1)(ceil(k/2)+1)<=frac(d V,q_a). quad (4)
$
Indeed $W_1,dots,W_k$ vanish. Hence for any zonal polynomial
of degree at most $k$ and mean one on the sphere, its harmonic
extension $H$ satisfies $sum_i lambda_i H(v_i)=1$.

For $k=2l$ use $Q$ from page two. For $k=2l+1$ set $m=l+1$
and use the polynomial in $t=omega dot u$ given by
$
     Q(u)=frac((1+t) (P'_(m)(t))^2,m(m+1)/2) .
$
Its mean is one. In fact integration by parts and orthogonality
give the expansion
$
   P'_m=sum_(0<=j<m, m-j " odd") (2j+1) P_j ,
$
since the test against $P_j$ gives the boundary difference
$1-(-1)^(m+j)$ in unnormalized Lebesgue measure.
Thus both $P'_(m)(1)$ and the mean of $(P'_m)^2$ are $m(m+1)/2$,
and its product with $t$ has mean zero by parity.
In the odd case $Q(omega)=m(m+1)$. Positivity of the harmonic
extension in either case proves (4).

If equality holds, every other inverted point is a zero of $H$,
which is strictly positive in the open ball by the maximum
principle. Hence all sites have the same distance from the root.
For equal charges, $d V/q_a<=N$, so $k<2 sqrt(N)$ even without
the common sphere assumption. A pair of equal charges attains (4)
at the midpoint, as does a regular tetrahedron of equal charges
at its center, with field orders one and two respectively. For
the latter the second moment is isotropic and the mixed third
moment is nonzero.

#pagebreak()
= A local estimate on the root balls

At a root $x$ let $d,V,S,B=d V$ denote the values there. Put
$s_0=d/128$. Consider a subcollection of the disjoint balls from
page one whose centers $y$ lie in $B(x,s_0)$. We will prove
$
    sum_y (r_y/D(y))^2 <= C frac(d^3 S,sqrt(B)). quad (5)
$
We give the harmonic argument directly to keep (5) independent of the
analytic estimates for singular line profiles.

For each of the four vertices of a regular tetrahedron centered
at $x$ with circumradius $4s_0$, use (3) with $tau=1/10000$
at the vertex. Every site distance at these vertices is within a
factor two of its value at $x$, and the nearest strength is at
least one. Thus within $s_0/10$ of each vertex we may choose
a point $a$ with
$
              norm(F(a))>=frac(V,d) exp(-C sqrt(B)).
$
The four choices still make a tetrahedron with inradius at least
$c s_0$. For instance its support function relative to $x$ drops
by at most $s_0/10$ from that of the original tetrahedron,
whose inscribed radius is $4s_0/3$.

There is one unit vector $u$ with
$abs(u dot F(a))>=norm(F(a))/8$ at all four points. For a uniform
unit vector each exception has probability $1/8$ by the uniform
height distribution on the sphere. Take $f=u dot F$. On the ball
$B(x,d/2)$ this harmonic function satisfies $abs(f)<=4V/d$,
by the individual site bounds and the triangle inequality.

#pagebreak()
= Counting by four projections

On any line through an observation point $a$, the restriction of
$f$ in the distance coordinate centered at $a$ extends to a
holomorphic function bounded by $C V/d$ on the complex disk of
radius $16 s_0$. Indeed expand in homogeneous harmonics on the
sphere of radius $32 s_0$ centered at $a$. This sphere is inside
$B(x,d/2)$. The degree $j$ term on the complex line disk is
bounded by $(2j+1) 2^(-j) 4V/d$ as on page three.

Since $abs(f(a))>=(V/d) exp(-C sqrt(B))$, the number of zeros
on the concentric disk of radius $8 s_0$ is at most $C' sqrt(B)$.
For example each such zero allows division by a disk Blaschke
factor of modulus one on the larger circle and at most $1/2$ at
the center. Apply the maximum principle. This counts every zero
on the line inside $B(x,2s_0)$.

For each point $z$ of a smooth surface chart with unit normal
$nu$, radial projection to the unit sphere about $a$ has area
factor $abs(nu dot (z-a))/norm(z-a)^3$. On $B(x,2s_0)$ the sum
of these factors over the four points is at least $c/s_0^2$ by
the tetrahedron inradius. The nodal set of $f$ is covered by
countably many smooth surface charts, since at each zero some
derivative vanishes with nonzero gradient by analyticity. Partition
it into measurable pieces of the charts. Thus the
#link(simon)[area formula] and the line counts bound the nodal area
in $B(x,2s_0)$ by $C sqrt(B) s_0^2$.

Shrink the given balls by a factor $128$, putting them inside
$B(x,2s_0)$ since $r_y<=d(y)/2$. Each center is a zero of $f$.
By #link(logunov)[Logunov, Theorem 1.2] each shrunk ball contains
nodal area at least $c r_y^2$. The constant includes the fixed
shrinkage. Sum by disjointness and use $1/D(y)^2<=C S/V$ by
distance comparison. This gives (5).


#pagebreak()
= Good scales at a site

For a site $p_i$ and radius $R>0$ put
$
  w_(i l)(R)=min(1,R/norm(p_l-p_i)), quad w_(i i)(R)=1, \
  A_(i)(R)=sum_l q_l w_(i l)(R), quad
  T_(i)(R)=sum_(norm(p_l-p_i)>R/8) q_l w_(i l)(R).
$
Use the value one on the diagonal. These quantities refer to the
sites alone. Fix $epsilon=2^(-12)$ and $gamma=epsilon^2/1024$.
Call $R$ good at $i$ if $T_(i)(R)>=gamma A_(i)(R)$. Then
$
  A_(i)(R/16)<=(1-gamma/2) A_(i)(R).
$
Indeed each weight in $T_i$ drops by at least half, and the rest
cannot increase. Consequently
$
    sum_(R " good at " i) A_(i)(R)^(-1/3)<=C q_i^(-1/3) quad (6)
$
when $R$ ranges over powers of two. In each of four classes of
exponents modulo four, the good radii have geometrically increasing
$A_i$ by monotonicity and the last inequality. Start with
$A_(i)(R)>=q_i$. This proves (6) over any finite selection, which
is all we need.

The next step ensures that (6) can be used even when the field
at a root involves a tight group of sites. For each root, partition
the sites by $R<=d_i<2R$ with dyadic $R$. Call the whole shell bad
if $R$ fails to be good for even one of its members. We claim
$
            sum_("bad shells") sum_(R<=d_i<2R) q_i/d_i^3 <= S/2 . quad (7)
$
Here $S$ is evaluated at that root.

#pagebreak()
= A concentrated group needs opposing force

Take a bad shell and a member $p_i$ at which $R$ fails the test.
Let $P$ be the sites within $R/8$ of $p_i$ and $Q$ their total
charge. Write $T=T_(i)(R)$. Then
$
          T<gamma(Q+T), quad T<=2 gamma Q .
$
All members of the shell are within $4R$ of $p_i$, so the total
shell charge is at most $Q+4T<=2Q$.

Project the field onto the unit direction from $p_i$ to the
root $x$. Every member of $P$ has displacement to $x$ with
projection at least $7R/8$ and length at most $17R/8$. The
force contribution along this direction is therefore at least
$Q/(16 R^2)$. For an outside member $p_l$ with $d_l>=epsilon R$,
$
                frac(1,d_l^2)<=frac(4,epsilon^2 R^2) w_(i l)(R).
$
For $d_l<=2R$ use $norm(p_l-p_i)<=4R$ and for $d_l>2R$ use
$norm(p_l-p_i)<=2d_l$. Thus these outside members together
contribute at most $4T/(epsilon^2 R^2)<=Q/(128 R^2)$ in absolute
value. The remaining charges must oppose the field of $P$ since
the total vanishes. In particular
$
  frac(Q,32 R^2) <= sum_(d_l<epsilon R) frac(q_l,d_l^2).
$
Using the shell charge bound we get
$
   sum_(R<=d_i<2R) frac(q_i,d_i^3)
       <= 64 sum_(d_l<epsilon R) frac(d_l,R) frac(q_l,d_l^3).
$
For each $l$ the sum of $d_l/R$ over the indicated dyadic radii
is at most $2 epsilon$. This proves (7), since $128 epsilon<=1/2$.
Only positivity and equilibrium were used in this step.

#pagebreak()
= Grouping by clearance

For each dyadic $s>0$ consider the selected roots with
$s<=d<2s$. Among these choose a maximal subset with mutual
distances strictly greater than $s/256$. Use its members as group
centers and assign every root in this band to one center within
$s/256$. Fix a center $x$ and its values $d,V,S,B$. By (5) and
(7) the cost of its group is at most
$
   C sum_i frac(q_i,sqrt(B)) (d/d_i)^3, quad (8)
$
where we need only the sites $i$ whose distance $d_i$ belongs
to a shell with dyadic radius $R$ good at $i$. Indeed the sum over
all those sites includes every shell not declared bad. The radii
of the original disjoint balls play no role in this assignment.

== The price per incidence

Fix $i,R$ and a contributing group at scale $s$. Here $R>=s$ so
$R=2^j s$ for an integer $j>=0$. Put $A=A_(i)(R)$. The triangle
inequality gives $d_l<=2R+norm(p_l-p_i)$ and thus
$
      B=d V>=frac(s,3R) A.
$
The term for $i$ in (8) is therefore at most
$
                       C q_i 2^(-5j/2) A^(-1/2). quad (9)
$
The number of such group centers at this scale is at most
$
                        C min(2^(3j),A). quad (10)
$
Indeed all lie in $B(p_i,2R)$ and are separated by more than
$s/256$. Disjoint balls of radius $s/512$ give the first bound
by volume. For the other bound assign each center to a nearest
site, within $2s$. Each such site receives at most a constant
number of centers by the same comparison, and lies within $4R$
of $p_i$. As $q_l>=1$ it contributes at least $1/4$ to $A$.

#pagebreak()
= Summing over distances and sites

Multiplying (9) by (10) and summing over $j$ costs at most
$
 C q_i A^(-1/2) sum_(j>=0) 2^(-5j/2) min(2^(3j), A)
      <= C' q_i A^(-1/3).
$
Indeed up to $2^j<=A^(1/3)$ the geometric sum of $2^(j/2)$ is
at most $C A^(1/6)$, and the tail of $A 2^(-5j/2)$ has the same
bound. Now sum over $R$ good at $i$ using (6), and then over the
sites. This gives $C sum_i q_i^(2/3)$ when $q_*=1$. Reversing the
normalization proves (1).

== Sharpness and scope

Take $N=2m$ unit charges in pairs at $j T e_2 plus.minus e_1$
for $1<=j<=m$. For fixed $m$ and $T$ tending to infinity, near
each midpoint the field converges in $C^1$ to that of the isolated
pair. Its derivative at its midpoint is $"diag"(-4,2,2)$. A root
persists by the inverse function theorem, since the other terms
extend smoothly to parameter $1/T=0$ from the right. These roots
have $d,D$ tending to one, so disjoint balls of radius $1/4$ give
cost at least $c N$ for large $T$.

The proof uses the strength floor in the nearest-site amplitude
bound and in (10). It gives no sharpness assertion for the ratio
dependence. A single tiny site may lower the floor for every group
without contributing much to $V$ or $S$. On the other hand, a
large group packed into a tiny region could fail the good-scale
test at many successive radii. The force estimate (7) is what
permits dropping such shells. It applies even when all the omitted
shells use the same sites to supply the opposing force at different
scales in the estimate.

This argument is a paper proof. In particular the passage from
analytic estimates to disjoint root balls uses the harmonic nodal
area lower bound on page six.


#pagebreak()
= Packing in units of clearance

We strengthen the location dependence of (1). For arbitrary positive
charges and every $3/2<alpha<=2$ we prove
$
    sum_x (r_x/d(x))^alpha <= C_alpha sum_i (q_i/q_*)^b , quad (11)
$
where one can take $b=3/4$ for $alpha>7/4$. For
$3/2<alpha<=7/4$ one can take any $b$ with $5/2-alpha<b<1$,
allowing the constant to depend also on $b$.

For equal charges this uses the full clearance even if $D/d$ tends
to infinity. For instance with $alpha=2$ and $r_x>=epsilon d(x)$,
the number of selected balls is at most $C epsilon^(-2) N$.
The same separated pairs as on page ten show the linear power
of $N$ is necessary. We retain (1) because it has the smaller
exponent on the charge ratios.

== Two changes

Normalize again by $q_*=1$. At a point $x$ off the sites define
$
        M(x)=sum_i q_i (d/d_i)^4 >= 1.
$
The first change is a test polynomial insensitive to the first two
orders of the potential. A large affine field coming from distant
sites is harmless for local growth. The local area estimate will
cost only $O(sqrt(M))$ after dividing by $d^2$.

The second change is to sum using the fourth inverse power in
the site counts. A distant field may be large even when this count
sees little exterior mass, so the force argument from page eight
needs refinement. We keep its full affine part. The key fact is
that a monopole and a fixed affine field with symmetric derivative
can balance even *approximately* on only a bounded number of
dyadic scales.

#pagebreak()
= Removing low degrees from the test

Keep the notation of pages two and three. For each of three
mutually perpendicular axes, one along $omega$, use the two
directed unit vectors. Average the polynomial $Q$ on page two
over these six choices of axis, with the same $l$ in each.
The result has no terms of degrees one and two in its spherical
harmonic expansion. This follows from antipodal symmetry and
$P_(2)(t)=(3t^2-1)/2$ with the sum of the squared coordinates
equal to one.

Use $H$ now for this average extended harmonically. As before
$H>=0$ and $H(omega)>=(l+1)^2/6$. Moreover for $norm(v)<=1$
$
                H(v)-1 >= -C norm(v)^3 .
$
For $norm(v)<=1/2$ sum the coefficient bounds $2j+1$ from
degree three onward. Elsewhere positivity suffices.
Use $b_i=q_i d/d_i$. Then
$
    sum_i b_i (H(v_i)-1)
      >= q_a (l+1)^2/6-C M .
$
Choose $l=ceil(C_0 sqrt(M/q_a))$ with a large fixed $C_0$ to
make the right side at least $M$.

For $U(y)=d V(x+d y)$ write $U_j$ for the homogeneous terms.
By the same generating function as before, the left side is
$
      frac(1,6) sum_n sum_(j=3)^(2l) c_j U_(j)(n),
$
where $n$ runs over the six directions and $abs(c_j)<=2j+1$.
For fixed $0<tau<1/2$, bound each term by projection on the
sphere of radius $tau$ as on page three. This proves
$
    sup_(norm(y)<tau) norm(nabla U(y))
        >= M exp(-C_tau sqrt(M/q_a)). quad (12)
$
The estimate concerns only derivatives, so a large constant
potential makes no contribution.

#pagebreak()
= Comparing the entire field on a ball

Fix a root $x$ and put $s_0=d/128$ as before. Write $G=nabla U$
in the scaled unit ball of page twelve and
$T=sup_(norm(y)<1/2) norm(G(y))$. Then
$
            norm(G(y)-G(0)-D G(0)y)<=C M quad (norm(y)<=1/2).
$
Indeed the potential terms of each degree $j>=3$ are bounded by
$M$ on the unit sphere by their explicit formulas. On the ball of
radius $3/4$ the sum costs $C M$ by homogeneity and the derivative
estimate gives the displayed bound.

Consider any ball of a fixed small radius $a>0$ in the half unit
ball. The maximum norm of the affine part on it controls that
part on the whole half ball up to a constant depending only on
$a$, by differences along the coordinate directions. Thus if
$T>=C_a M$ for sufficiently large $C_a$, then the supremum of
$norm(G)$ on the small ball is at least $c_a T$.

If $T<C_a M$, apply (12) centered at the corresponding physical
point, using $tau=a/2$. Its clearance is within a factor two of $d$
and its $M$ within a fixed factor of $M(x)$, by distance comparison.
Since $nabla U(y)=-d^2 F(x+d y)$, in either case
$
       sup_("small ball") norm(G) >= T exp(-C'_a sqrt(M)).
       quad (13)
$
Repeat pages five and six with the same tetrahedron and observing
points, using (13) with a small fixed $a$. The upper bound is now
$T$ in scaled units. For the same subcollection of roots $y$ with
$norm(y-x)<s_0$, this yields
$
                 sum_y (r_y/d(y))^2 <= C sqrt(M). quad (14)
$
Here the ball area bound before dividing by the squared local
clearances is $C sqrt(M) d^2$.

#pagebreak()
= Improving the exponent on the radii

For the weaker powers in (11) we also use the critical point packing
estimate on page seven of #link("maxwell-residue-packing.typ")[Near-linear
packing by projected Coulomb moments], formula (5). For a harmonic
potential in a ball of radius $2r$, put
$
     K=1+log frac(sup_(B(x,2r)) norm(F), sup_(B(x,r)) norm(F)).
$
The number of disjoint balls of radius $t r$ centered at critical
points within $r/4$ of $x$ is at most
$C t^(-1) (K log(2/t))^3$ for $0<t<1/8$. This result includes
isolated zeros. Its proof uses a truncated gradient energy, the
area formula on two-dimensional slices, and Bézout.

Take $r=d/8$, so (13) gives $K<=C sqrt(M)$. In the subcollection
of (14) shrink all radii by $128$, putting them below $r/8$.
For the shrunk radii in $[t r,2t r)$ use the quoted estimate after
reducing them further to $t r$. Since $d(y)$ is comparable to $d$,
summation over dyadic $t$ gives, for every $delta>0$,
$
             sum_y (r_y/d(y))^(1+delta)<= C_delta M^(3/2).
$
Indeed $sum_t t^delta log^3(2/t)$ converges. By Hölder interpolation
with (14), for $3/2<alpha<2$ we get
$
    sum_y (r_y/d(y))^alpha <= C_(alpha,beta) M^beta
      quad #text("whenever") quad 5/2-alpha < beta < 1. quad (15)
$
The exponent given directly by interpolation is
$1/2+(2-alpha)/(1-delta)$. Take $delta$ sufficiently small and use
$M>=1$. For $alpha=2$ use (14) with $beta=1/2$.

Use the clearance groups on page nine. It remains to sum $M(x)^beta$
over their representative roots $x$. The rest of the proof only
uses the sites, the root equation and separation at each scale.


#pagebreak()
= The affine balance test

Fix $Q>0$, a vector $b$ and a real symmetric matrix $H$.
Only a bounded number of dyadic $R$ admit a vector $z$ with
$r=norm(z) in [R,2R)$ and
$
       norm(Q z/r^3+b+H z)<= Q/(16 r^2). quad (16)
$
The constant is independent of all the data, including eigenvalue
gaps. Diagonalize $H/Q$ with eigenvalues $a_i$, and write $c_i$
for the coordinates of $b/Q$ and $u_i$ for those of $z/r$.
For every coordinate,
$
          abs((1+a_i r^3)u_i+c_i r^2)<=1/16 .
$
First allow the boundedly many bands where some
$1/2<=abs(a_i) r^3<=2$ is possible. Else choose $i$ with
$abs(u_i)>=1/sqrt(3)$. Then
$
        abs(c_i) r^2 asymp max(1,abs(a_i) r^3).
$
Thus $c_i!=0$ and $r$ lies within constant factors of
$abs(c_i)^(-1/2)$ or, for a nonzero eigenvalue, $abs(c_i/a_i)$.
This proves the assertion.

== Site counts using the fourth power

For each fixed site $p_i$ and all relevant dyadic $R$ set
$
   A_(i)(R)=sum_l q_l min(1,(R/t_l)^4), quad t_l=norm(p_l-p_i),
$
taking the kernel to be one at zero. The remaining pages use
only this new $A_i$. The relevant radii at $i$ are the dyadic
shells $R<=d_(i)(x)<2R$ for group centers $x$, a finite list.
Divide them into bins
$
      (1+lambda)^k<=A_(i)(R)<(1+lambda)^(k+1), quad
             k in ZZ, quad lambda=2^(-60).
$
These narrow bins will let us use just one triple $(Q,b,H)$
per bin. No regular spacing of the relevant radii is required.

#pagebreak()
= A fixed approximation throughout a bin

Fix a nonempty bin at $i$ and write $r_-,r_+$ for the smallest
and largest radii in it. Mark as active all its radii except those
with
$
              2^20 r_- <= R <= 2^(-20) r_+ . quad (17)
$
This first step marks at most forty radii. If there are any left,
partition the sites at distances $t_l$ from $p_i$ into three groups.
$
    t_l<=2 r_-, quad 2r_-<t_l<=r_+, quad t_l>r_+ .
$
Let $Q$ be the total strength of the first group, including site $i$.
The sum
$
    E=sum_("middle") q_l + sum_("far") q_l (r_+/t_l)^4
$
is bounded by $4 lambda Q$. Indeed the increase of $A_i$ from
$r_-$ to $r_+$ is at least $15E/16$, by the factor of two at
the middle group's near boundary. It is at most
$lambda A_(i)(r_-)<=lambda(Q+E)$, as required.

Write $b+H z$ for the first-order Taylor polynomial about $p_i$
of the field of the far sites, in displacement $z$. Its matrix is
symmetric. Finally mark active any remaining $R$ in the bin
passing (16) for *this* triple. The number of active radii per
bin remains bounded by an absolute constant. Consequently
$
       sum_(R " active at " i) A_(i)(R)^(-a) <= C_a q_i^(-a)
                        quad (a>0). quad (18)
$
Indeed $A_(i)(R)>=q_i$, and summing the geometric bounds by bin
costs at most a fixed multiple of $q_i^(-a)$. The dependence on
the fixed bin ratio is included in the constant.

#pagebreak()
= The cost of inactive shells

Fix a group center $x$. Declare a shell $R<=d_(l)(x)<2R$ inactive
if some member $p_i$ has this $R$ inactive at $i$. Use its bin
and write $z=x-p_i$, $r=norm(z)$. Thus (17) holds and the test
(16) fails. Put $epsilon=2^(-12)$. We claim
$
       sum_(d_(l)(x)<epsilon R) frac(q_l,d_(l)(x)^2) >=
               frac(Q,256 R^2). quad (19)
$
Indeed the first group on page sixteen contributes
$Q z/r^3$ up to error at most $(2^(-14) Q)/R^2$. The derivative
norm of the unit kernel $K(y)=y/norm(y)^3$ is $2/norm(y)^3$.
The displacements of the sites are at most $2r_-$, leaving
distance at least $R/2$ along each displacement segment.

The far contribution equals $b+H z$ up to an error bounded by
$
   C R^2 sum_("far") q_l/t_l^4 <= C R^2 E/r_+^4
                          <= 2^(-14) Q/R^2 .
$
For example one can take $C=2048$ by Taylor's formula, since
$norm(D^2 K(y))<=24/norm(y)^4$ by differentiation, the segments
stay at distances $>=t_l/2$ and $r<=2R$. The middle terms with
$d_(l)(x)>=epsilon R$ have sum of norms at most
$E/(epsilon R)^2<=2^(-14) Q/R^2$. The remaining terms are all
at distances below $epsilon R$. If (19) failed, the equilibrium
equation would therefore give (16), since
$3 dot 2^(-14)+1/256<1/64$ and $r<2R$. This is a contradiction.

Every member of the shell has $t_l<=4R<=r_+$. Its total charge
is therefore at most $Q+E<=2Q$. Thus (19) implies
$
  sum_(R<=d_l<2R) frac(q_l,d_l^4) <=
       512 sum_(d_l<epsilon R) (d_l/R)^2 frac(q_l,d_l^4).
$

#pagebreak()
= Summing the new local cost

In the last bound sum over the inactive dyadic shells at $x$.
For each $l$ the factors $(d_l/R)^2$ sum to at most
$4 epsilon^2/3$. As $512 dot 4 epsilon^2/3<1/2$, at least half
of $M$ is accounted for by sites $i$ with $R$ active at $i$.

Fix $1/2<=beta<1$ with $beta!=3/4$. In estimating $M^beta$
we may now sum at most twice
$
             frac(q_i (d/d_i)^4,M^(1-beta))
$
over such sites. Fix $i,R$ and consider representatives at
clearance scale $s=2^(-j)R$, $j>=0$. Set $A=A_(i)(R)$.
The triangle inequality gives
$
            M>=max(1,3^(-4) 2^(-4j) A).
$
Indeed $d>=s$ and $d_l<=2R+t_l$. By volume comparison there
are at most $C 2^(3j)$ representatives as in (10). Summing over
$j$ therefore costs at most
$
   C q_i sum_(j>=0)
       2^(-j) min(1,(2^(4j)/A)^(1-beta)) <= C_beta q_i A^(-a),
$
where $a=min(1/4,1-beta)>0$. Split at $2^j=A^(1/4)$.
Below it the terms have geometric ratio $2^(3-4 beta)$ and above
it the sum costs $O(A^(-1/4))$. This explains the excluded value
of $beta$. Sum over active $R$ by (18), then over $i$, to obtain
$
         sum_("group centers " x) M(x)^beta <= C_beta sum_i q_i^(1-a).
$
For $alpha>7/4$ choose $beta<3/4$ as in (14) or (15). Otherwise
choose $beta=b$ as in (11). These estimates and a return to the
original charge scale prove (11).


#pagebreak()
= Two tests of the geometric argument

*Repeated demands on one source.* Let $e$ be a fixed unit vector.
For $0<=j<m$ take a site at $R_j e$ with strength $Q_j$ where
$
     R_j=2^(80 j), quad Q_j=2^(38 j).
$
At $-2^(-24)e$ put strength $2^(-48) sum_j Q_j/R_j^2$.
The origin is an equilibrium. For each $j$ the shell at $R_j$
fails the good-scale test on page seven at its own site. Indeed
relative to $Q_j$ the earlier sites contribute at most
$sum_(h>=1) 2^(-38h)$ to the outside count, the later ones at
most $2 sum_(h>=1) 2^(-42h)$, and the last added site less than
$2^(-47)$. The sum is below $gamma$. Every such shell relies on
the same opposing source for equilibrium. A proof discarding them
by a separate comparison with the full $S$ in each shell could
lose a factor $m$. The geometric factor on page eight avoids it.

*Why retain exactly an affine field?* Replacing $b+H z$ in
(16) by a quadratic gradient can invalidate the test even when
its potential is harmonic. For example take the potential
$
   P(x,y,z)=y-frac(x,2)(y^2-z^2)
$
and the points $v=(t,1/t,0)$ for $t>0$. Then
$nabla P(v)=(-1/(2 t^2),0,0)$. With $Q=1/2$,
$
      frac(norm(Q v/norm(v)^3+nabla P(v)),Q/norm(v)^2) -> 0
              quad (t -> oo).
$
This gives approximate balance on all sufficiently large scales.
It concerns the auxiliary test with a polynomial background.
It makes no assertion of exact zeros for finite point charges.

== Verification scope

The nearest-site order and equality assertions (4) are formalized
in #link("../proofs/Max/Hypotheses/PolyMax/Spatial/Nearest.lean")[#raw("Spatial.nearest_order") and #raw("Spatial.nearest_rigidity")].
The packing results here are paper proofs. The smaller exponents
in (11) use the argument on page fourteen.
