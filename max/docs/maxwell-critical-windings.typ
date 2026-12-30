#set document(title: "Windings and stationary values on a Coulomb sphere")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let surf = link("maxwell-angular-surfaces.typ")[sphere localization lemma]
#let sc = link("maxwell-sphere-collars.typ")[sphere collar argument]
#let cap = link("maxwell-cone-capacity.typ")[cone capacity estimate]
#let ct = link("maxwell-contact-transfers.typ")[ordering argument]
#let pv = link("maxwell-packet-curves.typ")[one-variable packet bound]
#let pe = link("maxwell-polar-entropy.typ")[entropy examples]
#let ii = math.upright("i")
#let grad = math.nabla
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dc = $dif dif^c$
#let dist = math.op("dist")
#let card = math.op("card")
#let pr = math.op("Pr")
#let calP = math.cal("P")
#let calM = math.cal("M")

= Windings and stationary values

A Coulomb potential restricted to a sphere has two
angular stationarity equations. On its complexification
each distance has two possible signs. Near a very weak
charge a small angular field can allow an exceptionally
small distance. A test for the signs using ratios of
these distances can then grow exceptionally large.

We estimate an integral in two complex variables and
deduce a bound for the concentration of the angular
equations. With inverse polynomial geometry and an
ordinary radius margin, we get a subexponential bound
even when the smallest charge has magnitude
$
                      exp(-exp(n^alpha))
$
for any fixed $0<alpha<1$, with at least one charge
of inverse polynomial size. There is no partition
hypothesis on the intermediate magnitudes.

*Idea.* Look at a complex curve where the angular field
is extremely small and one distance stays small.
Motion on the curve can wind around many other distance
zeros. But during Brownian motion the potential itself
hardly changes. Independent changes of signs would then
give many almost stationary points of functions of
one variable, all at essentially the same value.

We show that these points require distinct critical
points in an iterative count. This works even for signs
of charges at vastly different scales. We use the
result to restrict the probable windings before leaving
the small field range. This is separate from a claim
that motion on a general polar curve preserves signs,
which would face the #pe. All our proofs are on paper.

#pagebreak()
= Sites and the sphere

Besides the probe at zero take $n>=1$ distinct fixed
real sites $p_i!=0$ of norm at most two. Write $N=n+2$
and take $H>=L>=log N$. All gaps and all triangle double
areas, including those involving zero, are at least
$e^(-L)$. Use nonzero complex strengths
$
  abs(q_i)<=1, quad abs(q_m)>=e^(-L)
$
for one marked label $m$. The probe strength does not
enter the equations. Use bilinear dots and crosses and
Hermitian norms.

For the complex squared radius $s$ assume
$e^(-H)<=abs(s)<=e^H$. Require separation by at least
$e^(-H)$ from the following numbers.

+ The $norm(p_i)^2$.
+ The bilinear squares of $c plus.minus ii R v$ for
  each triple of fixed sites with circumcenter $c$,
  circumradius $R$ and unit normal $v$.
+ For each pair of fixed sites, the roots of
  $Y_0 (s) dot Y_0 (s)-s$, where $Y_0 (s)$ lies in
  their complex linear span and solves
  $2p_i dot Y_0 (s)=s+norm(p_i)^2$ for both labels.

Drop the last requirement for real positive $s$, by
page twelve of the #surf.

Fix a cyclic order of the sites having at most $kappa$
crossings of every threshold of
$abs(a+b dot p_i+c norm(p_i)^2)$ for complex coefficients.
One can use $kappa=O(n^(2/3))$ by the #ct, since the
tests have bounded polynomial degree in three real site
coordinates. Deleting labels and shortcutting preserves
this bound.

#pagebreak()
= The integral

Put $Y=(X,tau) in CC^4$ and
$
 G_i=(s+norm(p_i)^2)tau-2p_i dot X, quad C_i=X times p_i .
$
Work on the smooth affine surface $calM$ given by
$
 X dot X=s tau^2, quad G_m=1, quad
              w_i^2=G_i!=0, quad w_m=1.
$
Use all choices of roots. A *packet* $calP$ specifies
one open half-plane through zero for each $w_i$.
One can also use half-open choices by including just
the counterclockwise initial ray of each half-plane.

Let $dif^c=frac(ii (overline(partial)-partial),2pi)$,
with products of forms denoting exterior products.
For $P>=1$ write
$
 F=sum_i frac(q_i C_i,w_i^3), \
 f=frac(1,2) log lr((
    norm(Y) lr((norm(F)^2+e^(-2P) sum_i abs(w_i)^(-2)))
                      )), quad T=dc f .                      quad (1)
$
Here $f$ is smooth plurisubharmonic as a sum of
logarithms of norms of nonvanishing holomorphic
tuples. For a linear map $A$ on $CC^4$ with
$norm(A)<=1$, $norm(A^(-1))<=e^U$, $U>=1$, put
$
 omega_A=dc log norm(A Y), quad omega=dc log norm(Y),
             quad beta=omega+omega_A, quad S=beta+T .
$
These are positive forms. We keep the dependence on
$U$ even for very small test neighborhoods.
The expressions in (1) for $f,T$, and the projective
forms, are invariant under common changes of homogeneous
scale and coherent changes of the roots.

#pagebreak()
= Statement

Write
$
 J=L+H, quad D=C_0 N^2 J+max_i log frac(1,abs(q_i)), \
 E=exp lr(( C lr(( (kappa+sqrt(N)+log^8 N) J
                              + J^2 log(N D) )) )) .          quad (2)
$
Here $C_0$ is a sufficiently large absolute constant.
All unspecified constants $C,c$ are positive and
absolute and can change between estimates.

*Integral theorem.* With a sufficiently large $C$ in
(2), for every packet, $P$ and $A$ as on page three,
$
  integral_(calP inter {f<=0})
              ((1-f) beta+T) S <= U E .                       quad (3)
$
In particular $F=0$ has at most $E$ points in a packet,
after adjusting $C$. We will give the local projection
consequence in ordinary coordinates at the end.

For $H=O(log n)$ and $kappa=O(n^(2/3))$ the exponent
is sublinear when $log D=o(frac(n,log^2 N))$. The bound
works at larger $H$ as written. In particular it can
lose subexponential growth if the sphere approaches
a triple contact very closely. The #sc has a different
dependence on $H$ with stronger assumptions on the
fixed strengths.

By page fourteen of the #surf, using $H$ also in place
of its site parameter $L$, on $f<=2$ we have
$
 norm(Y)+max_i (abs(G_i)+frac(abs(q_i),abs(w_i)^3))
                               <=e^(C J), \
              -C J<=d_i=-log abs(G_i)<=D.                    quad (4)
$
Indeed $norm(Y)>=e^(-C J)$ from $G_m=1$, so (1) bounds
$norm(F)$ by $e^(C J)$ here. This sublevel
is compact in $calM$, with at most two $abs(G_i)$
below $e^(-C J)$ for a sufficiently large fixed $C$.

#pagebreak()
= Proof plan

Use a depth
$
                  K=C_1 (sqrt(N)+log^8 N) J                  quad (5)
$
with a sufficiently large absolute $C_1$. Choose
$C_0$ in (2) large enough after $C_1$ that $D>=100K$.
We first prove a statement about curves. Put $B=C_2 D$
with $C_2$ sufficiently large.

*Exit lemma.* Let a compact bordered Riemann surface
with piecewise smooth boundary map holomorphically into
$calM$ on a neighborhood of its closure. Suppose it is
in
$
                  f<=-B, quad d_i>=K                         quad (6)
$
for one fixed $i!=m$. From any point in a specified
packet the exit by harmonic measure belongs, except
with probability at most $1/(100D)$, to a union of
$
                  exp(C J^2 log(N D))                        quad (7)
$
packets. The list is common to all these starting
points and surfaces, for fixed data, label and input
packet. We can require membership in sectors of angular
radius $pi/8$ inside the output packets.

We use this on curves obtained by slicing the form
$S$ of (3). A harmonic function with the packet data
on the boundary will bound an integral containing
$dif dif^c (d_i^2)$ on $d_i>=2K$. That integral pays for the
error in cutting off a cyclic sign product at depth
$2K$. Elsewhere local integration by parts at logarithmic
precision $O(D)$ suffices. Thus no derivative estimate
of size $e^(C D)$ enters the final bound.

#pagebreak()
= Two coordinates near a contact

We now prove the exit lemma. Call any size at most
$exp(C J)$ bounded for the geometry estimates, with
absolute constants fixed before $C_1$. We specify when
a reciprocal is also bounded.

Use the rank-one matrix
$
 mat(sqrt(s) tau+X_3,X_1+ii X_2;
     X_1-ii X_2,sqrt(s) tau-X_3)
                  =vec(1,t) (a,b) .                        quad (8)
$
The right side is a column times a row. Equivalently use a homogeneous unit
column $z in CC^2$ before taking the affine coordinate
$t$ on its projective line. A unitary change of column
coordinates is allowed, acting inversely on the matrix
representation. The linear change on $CC^4$ and its
inverse are bounded. Each form $G_j$ becomes a row
$g_j (z)$ applied to $(a,b)^top$, with coefficients
linear in $z$. Use also a label $*$ for $tau$.

All the row maps $z mapsto g_j (z)$ including $*$ are
invertible with bounded norms and bounded inverses.
For $G_j$ the determinant has modulus
$
                     frac(abs(s-norm(p_j)^2)^2,4 abs(s)).
$
Indeed in the matrix entries the diagonal coefficients
are $(s+norm(p_j)^2)/(2sqrt(s)) minus.plus (p_j)_3$,
and the off-diagonal product is
$(p_j)_1^2+(p_j)_2^2$. The determinant for $tau$
has modulus $1/(4 abs(s))$.

Write $D_(j l)(z)=det(g_j (z),g_l (z))$, a binary
quadratic. For every pair of distinct labels, including
$*$, it has two distinct projective roots, with
quantitative bounds as follows.

#pagebreak()
= Separation in the ruling parameter

A root of $D_(j l)$ gives a simultaneous contact on
the quadric. Indeed on $G_j=0$ take the row variables
to be the perpendicular $(-(g_j)_2,(g_j)_1)$. This
gives a parametrization by the column line, with $G_l$
equal up to sign to $D_(j l)$. The homogeneous representative
for unit $z$ has norm and inverse norm bounded.
Local derivatives in unitary projective coordinates
are bounded, with the projective speed bounded below
by $e^(-C J)$. The column line can be recovered by
taking a nonzero column of the rank-one matrix,
choosing one of maximal norm at the point.

For two site labels the two cuts are transverse on
the quadric with least singular value at least
$e^(-C J)$ by (9) of the #surf. The same holds for
$G_j,tau$. Indeed at $tau=0$ the vector $X$ is null
of unit length after normalization and $p_j dot X=0$.
It is quantitatively independent of $p_j$, as is also
seen in real coordinates along $p_j$. Thus these
pairs too have the required row bound. Restricting
the second form to the first cut gives derivative
at least $e^(-C J)$ at any zero. This follows by
restricting its row to the kernel of the quadric
and first rows, then removing the radial direction
which it annihilates.

Consequently none of the quadratics is identically
zero. Factoring into two unit linear forms times
a scalar, the scalar and its inverse are bounded
and the roots have projective separation $e^(-C J)$
or better. This follows from the derivative lower
bound and the coefficient upper bound. The roots
for a common first label $i$ are also separated
from each other. Otherwise three forms would be small
together, excluded by the localization lemma or,
with $tau$, by independence of $p_i,p_j$ since
a null $X$ cannot be nearly parallel to their real
cross product.

#pagebreak()
= The affine pencil

Choose a root of $D_(i m)$ at infinity by a unitary
change. Throughout (6) the unit column stays at
distance at least $e^(-C J)$ from *both* its roots.
Indeed the row variables for that column are bounded
by (4). If the determinant is sufficiently small,
$g_m$ is close to a bounded multiple of $g_i$ by
the lower row bound. This contradicts $G_m=1$ and
$abs(G_i)<=e^(-K)$.

Use the affine column in (8) in the new frame.
The parameter $t$ is bounded and, writing
$
                          u=G_i=w^2, quad w=w_i ,
$
the two equations for $G_m,G_i$ determine $Y$ affinely
in $u$, with bounded coefficients. With all binary
quadratics now evaluated at $(1,t)$,
$
       G_j (t,u)=a_j (t)+b_j (t)u, quad
                   a_j=frac(D_(i j),D_(i m))                quad (9)
$
also for $j=*$, with $G_*=tau$. The coefficients
$b_j$ are likewise ratios of determinants. In
particular $a_m=1$, $b_m=0$.

For each $j!=i,m$ call the two roots of $D_(i j)$
the marked points of label $j$ in the $t$ plane.
They are bounded and all have mutual separation
at least $e^(-C J)$. We reserve $*$ for a separate
calculation and do not include its points in this
list. Choose a common disk radius
$
                          r=e^(-C_3 J)
$
small enough that the disks of radii $10r$ at the
marked points are disjoint and avoid all roots of
$D_(i m)$ and $D_(i *)$. Their centers have separation
at least $100r$ from each other and these other roots.
Fix $C_3$ before $C_1$.

#pagebreak()
= A typical point on a small circle

Set
$
                  k=ceil(C_4 log N)
$
for a sufficiently large absolute constant $C_4$.
All the following estimates involving $k$ are needed
only when there are at least $k$ distinct marked
labels. We can fix $C_4$ before $C_1$. Consider the
circle of radius $2r$ about any marked point, with
normalized arc length measure. Fix any list of at
most $k$ marked labels. Outside a set of measure
$e^(-c k)$ the following estimates hold.

+ All $a_j$, $j!=i$ including $*$, and their inverses
  are bounded. The slopes $b_j/a_j$ for these labels,
  using *all* site labels other than $i$ and also $*$,
  have pairwise gaps at least $e^(-C J)$.
+ For every nonempty sublist $I$ of the chosen list,
  every choice of signs and all choices of roots,
  $
    abs(sum_(j in I) frac(plus.minus q_j,sqrt(a_j)))
           >= e^(-C k^6 J) max_(j in I) abs(q_j).             quad (10)
  $

For the first assertion remove disks of radius
$r e^(-C_5 J)$ about all finite roots of all the
quadratics. A disk removes measure at most
$C e^(-C_5 J)$. Projective distances to all roots
are then at least $e^(-C J)$, including to roots
outside the bounded affine range. Use page seven
and the identity
$
        a_j b_l-a_l b_j=plus.minus frac(D_(j l),D_(i m))
$
from the change of row variables in (9). The constants
can be fixed for sufficiently small exceptional measure
since $k<=C log N$.

#pagebreak()
= A one-variable estimate

For (10) factor out a common root of $D_(i m)$.
We recall the needed quantitative estimate. In a
collection of $p<=k$ quadratics $P_j=D_(i j)$ with
distinct labels from the list, each has two finite
simple roots. Leading coefficients and their inverses
are bounded, as are the roots, and the roots have
mutual gaps at least $e^(-C J)$. For
$
          g=sum_j frac(c_j,sqrt(P_j)), quad max_j abs(c_j)=1
$
on a disk avoiding the roots, every branch is
nonconstant, by the unshared singularities.

On disks of radius a small fixed fraction of the
distance to the nearest root, $g$ takes each value
at most $C k^5$ times counting multiplicity. Indeed
every chosen radical there fits in a prescribed
half-plane. Apply the #pv on the projective line,
with one extra constant term to subtract the target.
The degree sums and the degree of the common polar
bound after extracting parities are $O(k)$.

Here is the growth consequence. On the unit disk
suppose the valence bound is $v$ and put
$M_0=sup_(abs(z)<=1/8) abs(g)$. Then
$
                   sup_(abs(z)<=1/2) abs(g)<=M_0 e^(C v).
$
Indeed $log^+ abs(g/M_0)$ is the angular average of
$log abs(g/M_0-e^(ii theta))$. By Jensen the increase
of each radial mean from $1/8$ to $3/4$ is at most
$v log 6$. This also holds for the average by integration,
or by first taking radii avoiding boundary zeros
for almost all phases. The inner average is zero.
Use the submean bound from the Poisson kernel on
the disk of radius $3/4$ for the nonnegative function.

#pagebreak()
= Lower bounds with arbitrary phases

Cover the test circle by an absolute number of disks
of radii comparable to $r$ whose fixed enlargements
avoid all roots and satisfy the preceding valence
condition. Use inner eighths for this cover. In an
inner eighth the supremum of each branch of $g$ is at
least $exp(-C k^6 J)$.

Indeed connect its center to a point at distance
$e^(-C_6 J)$ from a root of a label with $abs(c_j)=1$.
At that point its term dominates all others by the
root gaps if $C_6$ is large enough. Use a path with
$
                  integral frac(abs(dif t),dist(t,Z))<=C k J
$
where $Z$ is the set of roots. A straight segment with
small circular detours suffices. Take disjoint holes of
radius $e^(-C_6 J)/2$, increasing $C_6$ if needed.
On the retained segment integrate the reciprocal of
the distance to each root separately, at cost $O(J)$
per root by the hole radius and the length bound.
Each detour costs $O(1)$ with the nearest-root distance.
A chain with step a small fixed fraction of that distance
uses $O(k J)$ disks, by the Lipschitz bound for distance.
At the test end include $O(J)$ concentric changes of
radius if needed. A smaller disk at the next center
fits in the current half disk. Iterating the growth
bound proves the assertion, since the dominance at the
far end holds for every continuation.

On each test disk rescaled to unit size normalize by
a common upper bound $exp(C J)$. Divide out the Blaschke
factors of the at most $C k^5$ zeros in radius $3/4$.
The quotient has modulus at most one and the negative
logarithm of its modulus is harmonic on that smaller
disk. By the lower bound somewhere in the inner eighth
and Harnack, this logarithm is at most $C k^6 J$
throughout the half disk.

#pagebreak()
= Small exceptional sets

Outside disks of rescaled radius $e^(-C_7 k)$ about
the removed zeros, the factors together cost at most
$C k^6$ in the logarithm. Each disk removes at most
$C e^(-C_7 k)$ in normalized arc length. On each
test disk at most $3^k$ choices of coefficients
are needed after normalizing by the largest charge,
allowing all signs and sublists. Indeed one may fix
the branches independently there and absorb changes
into those signs. Restoring the common factor,
whose modulus and reciprocal are bounded, proves
(10) with exceptional measure at most $e^(-c k)$
by taking $C_7$ large.

== Stationary values at that endpoint

Fix such a typical $t$ and the signs of all site roots
except $w=w_i$ and the chosen list of at most $k$
labels. Also choose a sign for $sqrt(tau)$. In the
disk $abs(w)<=e^(-K/20)$ all roots except $w$ are
holomorphic units as functions of $w^2$, by page nine.
For each sign list $sigma$ on the chosen labels use
the meromorphic function
$
      V_sigma (w)=sqrt(tau)
                 lr((frac(q_i,w)+sum_(j!=i) frac(q_j,w_j))) .
$
The index on $V$ specifies the signs in the sum.
We will use the following assertion for any prescribed
complex value $v_0$.

*Critical value bound.* At most $C n$ sign lists admit
a witness
$
    0<abs(w)<=e^(-K/2), quad
      abs(V_sigma (w)-v_0)+abs(V'_sigma (w))<=e^(-B/3).        quad (11)
$
The counting constant here can be taken independent of
$D,C_4$ by choosing $C_1$ large enough after $C_4$.
We prove it using zeros of the derivatives. An estimate
for one fixed list alone would not suffice.

#pagebreak()
= The derivative in a ruling

For each list separately, differentiation in $w$ gives
$
 w^2 sqrt(tau) V'_sigma
     =-q_i a_*+w^3 sum_(j!=i)
                  frac(q_j (b_* a_j-a_* b_j),w_j^3).          quad (12)
$
Here and below $a_*,b_*$ are the coefficients of $tau$
in (9). The right side is holomorphic and bounded by
$e^(C J)$ on the disk on page twelve. Some coefficient
through degree $2n+1$ has modulus at least $e^(-C n J)$.
Indeed on dividing the odd coefficients from degree
three by the binomials $binom(-3/2,l)$ we have the
moments with slopes $b_j/a_j$ and weights
$
          frac(q_j (b_* a_j-a_* b_j),w_j (0)^3).
$
These weights have maximum modulus at least $e^(-C J)$
by the marked charge $m$ and page nine. The slopes
have gaps at least $e^(-C J)$. Use inverse Vandermonde
by polynomial interpolation.

Consequently the number of zeros of (12) in
$abs(w)<=e^(-K/8)$ is at most $C n$.
For detail set $R=e^(-K/8)$, first using the disk
of radius $e^(-K/20)$. At some point of $abs(w)<=R/4$
the modulus is at least $e^(-C n K)$ by Cauchy.
Each Blaschke factor for a zero of modulus at most
$R$ in the larger disk has modulus at most $e^(-c K)$
there. This proves the count by the maximum principle.

The coefficient lower bound only uses the stronger
site $m$, which is distinct from the contact $i$.
We have imposed no margin on the unmarked strengths
in these derivative estimates.

#pagebreak()
= A circle with small oscillation

For each fixed list there is a radius
$
                e^(-2K/5)<=rho<=e^(-3K/10)
$
on whose circle the oscillation of $log abs(V'_sigma)$
is at most $C n/K+1$. To see this divide (12), on
the disk of radius $R$, by the Blaschke factors for
its interior zeros and by $e^(C J)$ to bound the
quotient by one. Its negative log modulus is harmonic
with a value at most $C n K$ in the quarter disk by
page thirteen. Its oscillation on any of the proposed
circles is at most $C n K rho/R$ by Harnack. The factor
$sqrt(tau)$ has oscillation of log modulus less than
$1/10$ by (9) and the small radii. The power of $w$
has constant modulus on each circle.

For a linear factor with zero $a$ the oscillation is
$
                   log frac(rho+abs(a),abs(rho-abs(a))) .
$
Its integral in $dif rho/rho$ over all positive radii
is bounded absolutely, by substitution and integrability
of the logarithmic singularity, also with zero cost
if $a=0$. Apply this to numerators and denominators
of the factors and average over the indicated interval.
By (5) we may make $C n/K+1<=K/100$.

We also record that on $abs(w)<=e^(-3K/10)$, for two
lists differing only on charges of modulus at most
$delta$, the difference of their potentials has the
form
$
              V_sigma-V_(sigma')=c_(sigma sigma')+R_1 (w), \
  abs(R_1 (w))<=delta e^(C J) abs(w)^2,
              quad abs(R'_1 (w))<=delta e^(C J) abs(w).       quad (13)
$
Use holomorphic dependence on $w^2$ and (9).
The constant is the sum of the signed differences
at zero, with the common term $q_i sqrt(tau)/w$
removed.

#pagebreak()
= Separating groups of sign lists

Take one witness for each successful list in (11).
At a group of at least two such lists let $delta$ be
the largest modulus of a charge on which they differ.
Partition the group by fixing the signs of the larger
charges as follows. There is an open gap between two
thresholds
$
    delta e^(-K/30)<=l<r_1<=delta, quad
                     r_1/l >= exp(frac(K,30(k+1)))
$
containing no differing modulus, by logarithmic
subdivision. Fix all signs at moduli at least $r_1$
to obtain the children, of which there are at least two.
Differences within a child now have moduli at most $l$.

Take one reference list in the group and call its
function $V$. At every witness in the group,
$
                     abs(V')<=delta e^(-9K/20).
$
By (10), (11) and (13), values of $V$ at witnesses
from different children differ by at least
$
                           delta e^(-K/20).                   quad (14)
$
Indeed for the two lists the difference of the constants
in (13) has modulus at least $r_1 exp(-C k^6 J)$,
including the common root factor and the factor two.
The nonconstant errors and the tolerance in (11)
are negligible, since $delta>=e^(-D)$, $B=C_2 D$
and $K>=C k^6 J$ with a sufficiently large constant.

We use one more property of this partition. The
largest differing modulus in any child is smaller
than the parent's by at least the factor
$exp(K/(30(k+1)))$. In particular the derivative
thresholds chosen next decrease by a factor greater
than ten at each proper descent.

#pagebreak()
= Confinement on the chosen circle

For the reference list take the circle of page fourteen.
On the entire circle
$
                        abs(V')>2 delta e^(-K/5).             quad (15)
$
Indeed otherwise the maximum there would be at most
$M_1=delta e^(-K/6)$ by the oscillation bound.
Write $V=c/w+V_0$ with $V_0$ holomorphic. Laurent
integration gives $abs(c)<=rho^2 M_1$. Hence
$abs(V'_0)<=2M_1$ throughout the disk. At each witness
the small derivative then gives
$abs(c/w)<=3M_1 abs(w)$, so all values of $V$ there
are within $5 M_1 e^(-K/2)$ of $V_0 (0)$.
This contradicts (14).

Choose a regular threshold $theta$ for $abs(V')$
between $delta e^(-K/5)$ and $2 delta e^(-K/5)$.
Use the components
$
                 abs(w)<rho, quad abs(V')<theta .             quad (16)
$
Each is relatively compact in the disk away from
the pole, with smooth boundary. The map $p=V'$ on
it is proper onto the open disk of radius $theta$,
by the boundary values and the open mapping theorem.
Its degree $b$ is the number of derivative zeros
with multiplicities there. In particular $1<=b<=C n$.

On each component
$
                         "osc" V<= C b^2 rho theta ,          quad (17)
$
where oscillation is the diameter of the image.
We give the details to allow arbitrary branching
of the derivative.

#pagebreak()
= Accounting for the critical points

The component in (16) has at most $b$ boundary circles
since each maps onto the boundary circle without
ramification. Thus the total interior ramification is
at most $2b-2$ by the Euler characteristic formula
for a branched cover of a disk. Take an embedded tree
in that disk joining the branch values and the images
of any two chosen points. One can use a star of
straight segments with a generic center, of total
length $O(b theta)$. Its preimage is connected.
Indeed the loops going out along the star, around
a branch value and back generate the monodromy and
act transitively on the fiber over the center. Each
lifted loop connects two sheets whose lifted segments
meet over that branch value, by the local power map.
All remaining points of the lifted tree are connected
to the central fiber along their segments.

Thus a path in the lifted graph joins the points with
total variation of $p$ at most $C b^2 theta$, by
using no edge twice. Integrate
$dif V=p dif w=dif(w p)-w dif p$ on it. The paths
are rectifiable at the branch points by the local
power coordinates. This proves (17). By (14), (16)
and (17) a component cannot contain witnesses of
two different children.

For each child keep those components containing
its witnesses. The derivative zero count on each
is unchanged on switching to any list in the group,
by (13) and Rouché. At the next split the components
used there containing witnesses are inside the kept
ones. Indeed throughout the new component the old
derivative has modulus below the old threshold by
(13) and the factor ten. It cannot cross the old
circle (15). Thus the sum of the counts passed
to children never increases and every terminal list
costs at least one zero. The first sum is $O(n)$
by page thirteen. This proves the critical value bound,
including the trivial case of a single successful list.

#pagebreak()
= The potential during motion on a curve

Return to the exit lemma. Run Brownian motion from the
given start until exit from the bordered surface.
We use a smooth conformal metric, so the exit law is
harmonic measure. Holomorphic maps to a plane send
this motion to ordinary planar Brownian motion up to
a change of clock, unless they are constant. This
follows from the equal quadratic variations and zero
cross variation of the two harmonic coordinates. One
can continue the planar motion by independent Brownian
motion after the stopping time.

Pass if necessary to the normalized double cover for
$sqrt(tau)$ on the curve. The projected exit law is
unchanged by uniqueness for the Dirichlet problem.
For example one can first stop inside the surface at
smooth boundaries avoiding zeros and then take limits.
Interior branch points have the ordinary local power
coordinates. If $tau$ vanishes identically simply
use zero for its root.

On this cover set
$
        V=sqrt(tau) sum_j frac(q_j,w_j),
             quad Z=sum_j frac(q_j p_j,w_j^3) .
$
On the sphere cover adjoining this root we have the identity
$
             dif V=sqrt(tau) Z dot dif X
                         -2(X dot Z) dif sqrt(tau).           quad (18)
$
Indeed differentiate $G_j$ and use
$sum_j frac(q_j,w_j)=sum_j frac(q_j G_j,w_j^3)$.
The right side is unchanged if any multiple of $X$
is subtracted from $Z$, by $X dot X=s tau^2$.
Since $norm(X)>=e^(-C J)$ by the sphere equation
and (4), the remaining vector can have norm at most
$e^(C J) norm(F)$, using $X times Z=F$.
This works in Hermitian distance also for null $X$.
Thus no reciprocal of $tau$ occurs in the estimate.

#pagebreak()
= The probability estimate for one batch

On (6), $norm(F)<=e^(-B+C J)$. The expected total
quadratic variations of the bounded holomorphic
coordinates $X,sqrt(tau)$ before exit are at most
$e^(C J)$ by the martingale square identity. By (18)
the expected total quadratic variation of $V$ is at
most $e^(-2B+C J)$. Indeed in a conformal coordinate
the variations are given by the squared derivatives
with the same clock. It follows by the maximal
inequality that
$
     pr[ sup abs(V-V("start"))>e^(-B/2)] <= e^(-c B).        quad (19)
$
Here the supremum is over the stopped path. All
calculations may first be stopped on compact interior
subsets.

Use $t$ as planar Brownian coordinate, continuing the
planar path to the boundary of a disk of radius $e^(C J)$
containing all the indicated positions, the marked
disks, and their fixed enlargements well inside.
Take a *trial* at first entry into a closed disk of
radius $r$ at a new marked label, ending at first
exit from the concentric disk of radius $2r$.
Use each label once, whichever of its two points is
encountered first. Omit the label of a disk of radius
$r$ containing the initial position, if any.

A batch consists of $k$ completed trials at distinct
labels. The probability that a batch finishes before
the original exit in (6) is at most
$
                              exp(-c k) .                    quad (20)
$
This is automatic if $t$ is constant or the list is
too short. In the proof consider the first batch
on the continued planar path, requiring completion
before its large disk exit. The test of survival
on the original curve will impose an additional
restriction on that path.

#pagebreak()
= Random parities at separated disks

For a trial centered at $a$ record the parity of
continuation of $sqrt(t-a)$, using any fixed starting
and ending choices. Condition on the portions of the
planar path outside the trial segments, including
the start and end locations of all segments. Do
not retain their durations. The trial parities are
conditionally independent and each alternative has
probability at least an absolute $c_0>0$.

Indeed apply the strong Markov property at successive
entrances and exits. A trial meets no disk of another
label. The selection rule uses only the remaining
path pieces, so conditioning on completion in the
large disk introduces no additional restriction inside
any trial with its endpoint fixed. More formally the
joint integrations factor into the exterior transition
laws and the trial kernels from entrance to exit,
which one disintegrates over the exit locations.

Lift one trial by $z^2=t-a$ to the disk of radius
$sqrt(2r)$ starting at modulus $sqrt(r)$. The two
possible lifts of the exit point have probabilities
proportional to the Poisson kernel values, bounded
above and below in normalized arc measure by absolute
constants. A point in the plane is polar for Brownian
motion, so passage exactly through the center need
not be considered.

We must allow for motion of the other roots with
$u=G_i$. Mark a label as affected if either of its
points comes within
$
                             r_*=e^(-K/2)
$
of the path up to completion. Only trial labels and
the possible initial label are relevant. When a
trial avoids this smaller disk its two parity choices
still have probabilities at least $c_0/2$ conditional
on that avoidance and the exterior data. In fact
the probability of hitting $r_*$ before $2r$ from
$r$ is $frac(log 2,log(2r/r_*))$ by the harmonic logarithm.
Conditioning on the exit point increases this by at
most an absolute factor by the Poisson kernel.

#pagebreak()
= How many affected trials

For any fixed small absolute $eta>0$, the probability
of completing a batch in the large disk with at least
$eta k$ affected trial labels is at most $exp(-c k)$
when $C_1$ is large enough. Here is the estimate
including repeated returns outside trial times.

From a point at distance at least $r$ from one marked
point the probability of approaching it to $r_*$
before the large disk exit is at most $C J/K$.
Use the annulus up to twice the large disk radius
centered at that point, increasing the outer radius
by another constant if needed. This also bounds the
probability starting at the first trial entrance,
for either of that label's points, with a factor two.

After first reaching the small disk of a new affected
trial label, the path is at distance at least $r$ from
the points of all other labels. The conditional
probability of acquiring another affected trial label
before completion or large disk exit is at most
$C k J/K$. Indeed use the annulus bound on the at
most $k$ previously tried labels, and use the strong
Markov property at each future first trial entrance,
of which there are also at most $k$. The same bound
holds initially, excluding the possible initial label.
Iterating gives $(C k J/K)^(ceil(eta k))$, sufficient
by (5). No conditioning on a completed batch is used
in this estimate.

In addition to the exterior data on page twenty,
condition on the individual events of hitting or
missing the small disk during each trial. Then the
affected labels are determined. On the unaffected
trial labels the stated parity lower bound and
independence persist. Nothing about the signs at
affected labels will be assumed.

#pagebreak()
= Using stationarity at the last exit

The last trial exit is typical as on page nine except
on an event of probability at most $C e^(-c k)$.
Apply the Poisson kernel bound upon entry to this
trial. The list of trial labels is already known
there. This estimate, like (19) and page twenty-one,
can be used by a union bound before conditioning.

Consider a completed batch surviving on the original
curve, with a typical endpoint, fewer than $eta k$
affected trial labels and the good event of (19).
Throughout the path, at each unaffected label $j$
other than $i,m$,
$
               G_j (t,u)=a_j (t) (1+O(e^(-K/3))) .
$
In fact $abs(u)<=e^(-K)$, the coefficients in (9)
are bounded and at most one of the two numerator
roots can be closer than $e^(-C J)$. The other
gap is at least $r_*$. Thus continuation of its root
is determined by that of $sqrt(a_j)$ and the small
single-valued correction. Treat the possible initial
label as affected as well.

For fixed exterior data this gives exactly the
recorded parity choice at each unaffected trial
label up to a fixed sign. Other trial disks contain
no zero or pole of that label's rational function.
Each label neither tried nor initially omitted has
its sign determined by the exterior data, since it
stayed outside its two trial disks. We allow
an arbitrary final sign at the initial label.

At the final $t$, (19) and (18) give (11) with
$v_0=V("start")$. Indeed $abs(w)<=e^(-K/2)$.
For the derivative use (18) on the ruling at that
point, where $X$ and $sqrt(tau)$ have bounded
$w$ derivatives by (9) and the typical endpoint
bounds. This is a derivative in the sphere and
does not require the ruling to lie in the curve.

#pagebreak()
= A bound on the number of visits

There are at most $2^(eta k+2)$ choices for all
undetermined signs apart from the unaffected trial
bits and $w$ itself, including the choice for
$sqrt(tau)$. For each, page twelve allows at most
$C n$ successful lists of unaffected trial signs.
This uses only a necessary condition for survival,
so the original path need not be recoverable from
its projection. The conditional probability is
bounded by
$
             2^(eta k+2) C n (1-c_0/2)^((1-eta) k) .
$
Choose $eta$ sufficiently small in terms of $c_0$,
then $C_4$ large in $k=ceil(C_4 log N)$. This
expression is at most $exp(-c k)$. Together with
the exceptional probabilities this proves (20),
adjusting constants. All tests on the continued
path were estimates for a free Brownian motion
until the large disk exit. Survival was never
assumed in its law.

Restart at the end of each completed batch by the
strong Markov property on the original surface,
using new trials and the new starting value of
$V$. The bounds are uniform over these starts.
After $ceil(frac(C log(1000D),k))$ batches the chance
of having continued that long before exit is below
$1/(1000 D)$ for a suitable absolute $C$. Each
batch and any unfinished final part meet at most
$k+1$ distinct labels in their radius-$r$ disks.
Thus except for that probability the path meets at
most
$
                            C log(N D)                        quad (21)
$
different marked disks. The count uses the two points
per label. It applies also to the path up to and
including the original exit by continuity, allowing
an extra contact at the final point.

#pagebreak()
= An adaptive subdivision of the plane

A path can wind around a point without entering its
small disk. We record larger groups of marked points
to handle such windings.

Take a square containing the large disk, of side at
most $e^(C J)$. Subdivide dyadically down to side
between $r/10$ and $r/5$, for a total of $O(J)$
levels. Assign edge points consistently to a single child at each split.
Call a square occupied if it has an assigned marked
point, and visited if the path up to the original exit
meets its concentric enlargement by a factor ten.

Except with additional probability $1/(1000D)$,
on the event (21) the total number of visited occupied
squares over all levels is at most
$
                         C J^2 log(N D) .                     quad (22)
$
Fix one scale of side $l$. Use an attempt starting
at a first visit to an occupied square, choosing
one if necessary. Continue the planar Brownian motion
until leaving the disk of radius $100l$ about that
square's center. During this attempt only an absolute
number of squares at this scale can be newly visited.
Use the next new visit after this time to start
another attempt. For estimates extend the motion
as necessary beyond the original and large disk exits.

In each attempt pick a point assigned to that square.
The conditional chance of hitting its $r$-disk before
the attempt ends is at least $c/J$. Indeed the initial
distance is at most $10l$ and the outer radius about
the point can be taken as $50l$. Use the planar annulus
probability, with immediate success inside $r$.
The assigned points for different attempts are distinct.

#pagebreak()
= Recording the packets

Consequently $b$ attempts with fewer than $c b/(2J)$
successes have probability at most $exp(-c' b/J)$.
This follows by the conditional exponential moment
of minus the success indicator, supplying independent
extra trials with probability $c/J$ if no further
attempt starts. There can be only one unfinished
attempt at the original exit. Use
$b=ceil(C J log(N D))$ and (21), then sum over scales.
Here $J<=D$. This proves (22). If $t$ is constant,
only a bounded number of squares per level are visited
and (22) is automatic.

Keep the subdivision tree, splitting only visited
occupied squares above the last level. Its size is
bounded by a constant times (22) plus one. The number
of possible trees is at most exponential in this size,
by recording the four child slots at each node in
depth-first order. We may include the visit flags.

Every unvisited occupied leaf needs only one parity
bit. Indeed for its center $a$ and every assigned
point $a'$ the factors $t-a'$ have a common factor
$t-a$ times
$
                         1+frac(a-a',t-a)
$
with the fraction of modulus less than $1/4$ on the
path. The latter factor has a single choice of root
near one. Thus one choice for continuation of
$sqrt(t-a)$ suffices, given the two path endpoints.
At visited occupied leaves on the last level allow
the affected label an arbitrary final sign.
Also allow an arbitrary sign of $w_i$ and one bit
for the common denominator in (9), which stays away
from zero. These rules use the root factorization
of each $a_j$ from (9). For labels with both points
in unvisited leaves the small correction from $u$
is single valued as on page twenty-two, since each
point stays at distance at least $c r$.

#pagebreak()
= Uniformity in the two endpoints

Record both $t$ endpoints on a grid of mesh
$exp(-C_8 J)$, needing only $exp(C J)$ possibilities.
The initial and final angles of the roots used for
unvisited leaves can be calculated to within $1/100$
from these data, up to the stated choices. Indeed
all endpoint distances used in the factorizations
are at least $c r$ or $e^(-C J)$ for the common
denominator, and the $u$ errors are negligible.
Choose local reference roots at the grid points
and continue within the small grid cells. Each
site uses only two numerator factors, even when
their points lie in the same leaf.

For the input packet this determines the initial
choice at each ordinary label except near a boundary
ray. To remove a possible ambiguity, first subdivide
each input half-plane into a fixed number of sectors
of width at most $pi/4$. There are only $N^C$
joint sector lists, since the squares $G_j$ are
complex linear forms on $CC^4$. Indeed within the
given half-planes the sector is determined by the
ray tests on the square, with consistent endpoint
choices. The real hyperplane arrangement for these
tests has polynomially many faces of all dimensions.
Thus the initial sector determines which of two
opposite approximate directions to use. At the end
also record any free signs by a bounded number of
sectors of width at most $pi/8$.

This supplies output packets covering the endpoints
within angular radius $pi/8$ at cost (7), with the
same list for all the allowed starts and curves.
Together with (21) and (22) this proves the exit
lemma.

#pagebreak()
= Local integration at moderate precision

We return to the whole surface $calM$. We will write
$R_0$ for changing bounds of the form
$
                        e^(C J) D^C .
$
In particular these are independent of $U$ and $P$.
For each packet, on $-4B<=f<=1$,
$
   integral (S+dif f dif^c f) S <= R_0 .                      quad (23)
$
The same bound holds with a factor
$dif dif^c (d_i^2)$ in place of the first parenthesis,
on the same region. We detail the charts and the
use of the projective metric.

Work first in the base affine quadric with $G_m=1$.
On the projected range (4) we may use at most
$e^(C J)$ coordinate neighborhoods as follows.
At a center choose the at most two labels with
$abs(G_i)<=e^(-C_9 J)$, for a fixed large $C_9$,
as part of two coordinates given by affine linear
forms. They can be completed by coordinate projections,
with linear change and inverse derivative bounded by
$e^(C J)$ on the quadric. This follows from (9) of
the #surf. In passing to the section $G_m=1$ use
the radial direction, on which $G_m$ has derivative
one and the quadric differential vanishes. More
explicitly one can first work at the unit representative
with contact thresholds much smaller than the row
bounds there. The radial derivatives of the contact
forms are then negligible compared with the row bounds
and the lower bound $1/norm(Y)$ for $G_m$ at that
representative. This gives the asserted independence
on adjoining the row of $G_m$.

#pagebreak()
= The integration charts

The inverse function charts just obtained exist on
complex disks of radius $e^(-C J)$ with first derivatives
bounded by $e^(C J)$. Indeed complete to four coordinates
using the quadric equation and $G_m$. Use an invertible
linearization and contraction for the quadratic error.
Shrink them to keep every nonselected form within
a tenth of its central modulus, using its lower
bound $e^(-C_9 J)$. They contain relative ambient
balls of radius $e^(-C' J)$ and the asserted number
suffices by packing in bounded dimension using (4).

For each selected coordinate $G_i$ split into dyadic
shells down to $e^(-D)$ and cover by disks of radius
at most a small fixed fraction of the modulus.
Only $O(D+J)$ disks up to an absolute factor are needed
per coordinate inside a fixed centered chart if the
coordinate range reaches zero. More generally use
the smaller of this size and a small fraction of
the chart radius. Shells larger than the chart radius
together need only a bounded number of disks on the
part at distance comparable to or greater than that
radius from zero. Work with inner charts so all the
fixed enlargements remain available. Thus at most
$R_0$ polydisks suffice. Rescale each to a unit polydisk
with a fixed larger disk of definition.

Each such patch has at most $N^C$ branches meeting
the packet. In fact all the forms change by at most
a fixed small fraction. For fixed reference roots,
comparison with the packet rays at a variable point
uses a bounded number of polynomial sign tests of
bounded degree in the real base coordinates per
label. One can square the ray tests, using the
reference half-plane to choose the root. The sign
condition count in fixed dimension gives the bound.
Here comparison is with one prescribed half-plane for
each label. At a boundary use the specified half-open
rule, or omit the point for the open rule.

#pagebreak()
= A local mass estimate

On the enlarged polydisk all $d_i$ change by at most
an absolute constant. Thus in the rescaled coordinates
$dif dif^c (d_i^2)$ is bounded by a constant times
the Euclidean form $omega_0$ by harmonicity and
derivative bounds. Also $f<=C D$ by the explicit
formula, since all logarithmic depths are at most
$D+C$. Replace $f$ by a smooth convex nondecreasing
truncation $g$ equal to $f$ on $f>=-4B$ and constant
below $-5B$. Then $abs(g)<=C B$.
For the derivative term one may use
$
        dif g dif^c g <= frac(1,2) dif dif^c (g+C' B)^2
$
with $C'$ large since $g$ is plurisubharmonic.

All mixed masses of two of $omega_0,omega,omega_A$
are bounded absolutely on the enlarged disk.
For the projective forms use the integral of
hyperplane sections for the Fubini–Study form.
Its normalization follows by averaging the logarithm
of the modulus of a random unit linear form and
using the one-variable logarithmic pole formula.
The intersections of two general such sections
on the quadric number at most two. For a mixed
mass with $omega_0$ use levels of one rescaled
affine coordinate and integrate over its bounded
range. These too are hyperplanes, giving the same
degree bound. Each patch is on a single branch
over the base. This explains the independence
from the condition number of $A$.

For remaining factors $dif dif^c g$ or the displayed
upper bound integrate by parts one factor at a time
using nested smooth cutoffs. The other factor is
closed and positive. Each transfer costs at most
$C B^2$ and one factor $omega_0$ by the second
derivative bound for the cutoff. This proves (23)
and the asserted variants.

#pagebreak()
= The integral at a deep contact

For each packet and each label $i$ we claim
$
 integral_(calP inter {d_i>=2K, f<=1})
       (2-f) dif dif^c (d_i^2) S <=exp(C J^2 log(N D)).       quad (24)
$
This includes the part $f< -4B$ not covered by (23).
For $i=m$ it is empty. Use the common list of output
packets from the exit lemma for this $i$ and input
packet. Let $theta$ be a smooth function on the surface
with $0<=theta<=1$, equal to one at all points matching
the stated inner sectors of one of those packets,
supported in the union $W$ of the output packets.
Use smooth angular cutoffs between the two opening
angles and a smooth union such as one minus the
product of their complements.

Represent $S$ as a positive weighted average of curve
integrations, using the logarithms in (1) and page
twenty-nine. Specifically each logarithm of the norm
of a holomorphic tuple with no common zero contributes
the average zero current of a unit linear combination.
This follows in coordinates from the logarithmic pole
formula by averaging, since the difference of the
averaged logarithm from the log norm is constant.
Local integrability for the averaging follows directly
from integration on the unit sphere of coefficients.
The tuple for $T$ uses $F$ and $e^(-P)/w_i$ for all
labels, and there is also the term $omega/2$.
For almost every row the zero set is smooth or empty
by the regular value theorem with parameters, since
the tuples never vanish simultaneously.

Fix one such curve. We restrict all forms to it in
the next two steps. Take $b in (B,2B)$ and
$l in (K,11K/10)$, using regular values such that
the two levels meet transversely. Almost every pair
works by Sard, allowing levels not met at all.

#pagebreak()
= Two tests on the same curve

On
$
                       Omega={f< -b, d_i>l}
$
take $h$ harmonic with boundary data
$
               1-frac(d_i-l,D)(1-theta).
$
This is between zero and one and equals one on
$d_i=l$ and on the inner sectors. Work on each
component. Its closure is compact by (4), with
piecewise smooth boundary. There is no compact
boundaryless component on an affine surface in
these coordinates. By the exit lemma,
$
       h>=1-frac(1,100D)
                  quad "on" quad calP inter Omega .           quad (25)
$
We will not differentiate the angular cutoff.

For $c=1/2,1$ put
$
            b_c=lr(( h+c frac(d_i-l,D)-1 ))_+^2 .
$
These functions are bounded by one and subharmonic
because $d_i$ is harmonic and the arguments are
harmonic. They are zero on $d_i=l$ and on the boundary
outside $W$. On the input packet at $d_i>=2K$
both arguments are strictly positive by (25).
There the two squared differentials give
$
        sum_c dif dif^c b_c >= c' D^(-2) dif dif^c (d_i^2).
                                                               quad (26)
$
Indeed the difference of the arguments is
$(d_i-l)/(2D)$, and the sum of the squares bounds
half the square of the difference. This removes
the mixed derivatives of $h$.

On the curve the boundary flux for each test satisfies
$
 integral_Omega (-b-f) dif dif^c b_c
       <= integral_({f=-b,d_i>l} inter W) dif^c f .            quad (27)
$
Orient the level as boundary of $f< -b$, so the flux
is nonnegative.

#pagebreak()
= Transferring the two derivatives

Here are details of (27) at the corners. First replace
the multiplier on the left by
$
                    (-b-epsilon-f)_+ chi_delta (d_i-l),
$
where $chi_delta$ rises smoothly from zero to one
between $delta$ and $2delta$, with derivatives of
orders $j=1,2$ bounded by $C delta^(-j)$.
This has compact support in $Omega$. Transfer the
two derivatives to the multiplier. The term from
$-T$ in the interior is nonpositive. The other term
from the positive part gives the outward flux at
$f=-b-epsilon$ with weight $b_c chi_delta$. These
identities follow directly by smooth approximation
of the positive part. Take $epsilon$ down to zero
first, using regularity of the level and continuity
up to the boundary of the Dirichlet solution.

The terms with derivatives of $chi_delta$ tend to
zero as $delta$ tends to zero. Indeed
$b_c<=(d_i-l)^2/D^2$ and the other functions and
their first derivatives in these error terms are
bounded for the fixed curve on the relevant compact
set. The shrinking strip has area tending to zero.
On the boundary use $b_c<=1$ and its vanishing
outside $W$, and on the left use nonnegativity
or Fatou. This proves (27).

Use (26), sum (27), then average over $b$ in $(B,2B)$
and over the indicated $l$. On $f<=-4B$ we have
$-b-f>=(2-f)/4$. On the right the integral in $b$
is bounded by
$
        integral_(W inter {-2B<=f<=-B}) dif f dif^c f
$
on the curve, by the level formula. Average the
resulting inequality over the curves for $S$.
All remaining tests are fixed nonnegative integrands
independent of the curve, so this uses just the
current representation of page thirty and Tonelli.

#pagebreak()
= The deep estimate and a truncated weight

The right side after averaging costs at most
$
            C D^2 R_0 exp(C J^2 log(N D))
$
by (23) and (7), even dropping the factor $1/B$
from averaging. The part $-4B<=f<=1$ on the left
is covered directly by (23) and $2-f<=2+4B$.
Increasing the absolute constant proves (24).

We now use a cyclic product as in the #sc.
Choose any sublist $I$ by deleting at most two
labels, retaining $m$. For arbitrary unit numbers
$alpha_j$, $j in I$, set
$
 W_0=product_(j arrow.r l)
         abs(frac(alpha_j w_j+alpha_l w_l,2))^2
                  exp lr((sum_(j in I) m_0 (d_j))) ,          quad (28)
$
where only the squared factors are in the product.
Here $m_0$ is smooth concave, equal to the identity
below $2K$ and constant above $2K+1$, with
$0<=m'_0<=1$ and $abs(m''_0)<=C$. One can smooth
the minimum with $2K+1/2$ by a symmetric convolution.
The edges use the cyclic order on $I$.

Put
$
 Z_0=W_0 exp lr((frac(log norm(Y)+log norm(A Y),U+J))) .
$
On $f<=1$ the last factor and its inverse are bounded
absolutely by (4), the normalization $G_m=1$ and
the bounds on $A$. Since each $d_j$ is pluriharmonic,
$
 dif dif^c Z_0 >= Z_0 lr((
     frac(beta,U+J)-C sum_(j in I) bold(1)_(d_j>=2K)
                                dif dif^c (d_j^2) )) .         quad (29)
$
Use the log Hessian where the product is nonzero
and the nonnegative Hessian at a zero of the smooth
nonnegative weight.

#pagebreak()
= Summing suprema of the weights

Use a fixed partition of the sign cover into
half-open packets by the two opposite half-planes
for each label. Then
$
         sum_calP sup_(calP inter {f<=1}) Z_0
                           <=exp(C(kappa J+K)).               quad (30)
$
Use zero for an empty supremum.

To see this, split off from each edge in (28) the
factor $(abs(w_j)^2+abs(w_l)^2)/2$. The product
of these factors times the exponential in (28)
has logarithm bounded above by
$
  sum_(j arrow.r l) lr((
        frac(m_0 (d_j)+m_0 (d_l),2)
               -min(m_0 (d_j),m_0 (d_l)) )) .
$
Indeed $abs(w_j)^2=e^(-d_j)$ and $m_0 (d_j)<=d_j$.
In a common range $[-C J,C J]$ for the depths the
total variation around the cycle is at most $C kappa J$
by integrating the crossing counts. At most two
labels lie above this range by (4). Restoring their
clipped values adds $O(K)$.

For the normalized factors choose the roots in the
first half-plane as reference roots. Write $epsilon_j$
for changes of sign, including only $epsilon_m=1$
if the reference at $m$ is the fixed one. Each factor
has the form
$
                    frac(1+epsilon_j epsilon_l b_(j l),2),
                  quad -1<= b_(j l)<=1 ,
$
with $b_(j l)$ the normalized real cross term at the
reference roots. Dropping any restriction at $m$
only enlarges a nonnegative sum. We need control of
these products throughout the projected region, since
(24) is a packet estimate.

#pagebreak()
= Uniform choices in the weight bounds

Round each $b_(j l)$ to a grid of mesh $1/N$ in
$[-1,1]$. The number of joint grid choices is at most
$N^C$. Indeed each comparison is a semialgebraic
test in $Y$ of bounded complexity, using just two
specified square roots. Eliminate their bounded
number of real variables in fixed degree, or square
with the sign conditions retained. Apply the real
polynomial sign bound in the eight real coordinates
of $Y$ to $O(N^2)$ tests.

For each grid choice majorize the factors by replacing
$b_(j l)$ by the grid value and the numerator constant
one by $1+1/N$. Summing the products over all signs
leaves just the empty and full choices of cross terms
in the expansion, since their edge sets must have even
degree at each vertex. This costs at most
$2(1+1/N)^n$ on the cycle, also for a loop or two
parallel edges. The two omitted signs cost at most
four. The grid count and the previous page prove (30).

Conversely on any specified packet and $f<=0$ a
family of $N^C$ weights suffices to have one
$Z_0>=c$ at each point. Delete every label with
$d_j>2K$, at most two. Subdivide each packet angle
into intervals of length at most $1/N$ with $O(N)$
intervals per label. As on page twenty-six the number
of joint words is polynomial, also allowing the
deletion choices. Rotate each retained root by the
negative midpoint of its interval. On this list
$m_0 (d_j)=d_j$, and each edge modulus in (28)
before squaring is at least
$
                    sqrt(abs(w_j w_l)) cos(1/N)
$
by the real parts and the arithmetic-geometric mean.
The geometric factors cancel against the exponential,
giving the assertion.

#pagebreak()
= Completing the integral proof

Use a smooth probability density $chi$ supported in
$(0,1)$ with mean $1/2$, and put
$
 g(t)=integral (v-t)_+ chi(v) dif v, quad lambda=g(f).
$
This is a fresh use of $g$. Now $lambda$ has compact
support by (4), $g''=chi$ and $g'<=0$.
Transfer the derivatives in
$integral lambda (dif dif^c Z_0) S$ to $lambda$ by
Stokes. By (29),
$
 &integral Z_0 lr((
       frac(lambda beta,U+J)+(-g'(f)) T )) S \
 &quad <= integral Z_0 chi(f) dif f dif^c f S \
 &quad quad +C sum_(j in I) integral_(d_j>=2K)
                       Z_0 lambda dif dif^c (d_j^2) S .       quad (31)
$
The right side is at most
$exp(C(kappa J+K+J^2 log(N D)))$ by (23), (24)
and (30), since $lambda<=(2-f)$ on $f<=1$.
No derivative of the weight occurs on that side.

On $f<=0$ we have $lambda>=(1-f)/2$ and $-g'=1$.
Use the polynomial family just constructed and sum
(31). Finally $U+J<=U(1+J)$, so the factor $1+J$
is absorbed in (2). This proves (3).

In particular the only use of the large logarithmic
depth $D$ in the exponential loss, beyond polynomial
factors, is in (7). In that argument it sufficed to
make the exceptional probability smaller than $1/(100D)$.

#pagebreak()
= Counting and projections

Take $A$ the identity and $U=1$. For fixed data
$F=0$ is finite by the #surf. Take disjoint closed
coordinate balls about any finite selection of its
zeros in an open packet, contained in it and with
no further zeros. For a half-open packet rotate each
half-plane slightly so that all the selected points
are in the open packet. On any one ball with centered
coordinates $z$ set
$
         v=frac(1,8) log(norm(z)^2+e^(-6P))-C_3' ,
$
with $C_3'$ large enough for $v<f$ on the boundary.
The choice may depend on the ball and the data,
uniformly for large $P$. We can ensure $v<0$
throughout. On $norm(z)<=e^(-3P)$ we have
$f<=-P+O(1)$ while $v>=-3P/4-C_3'$.

On the region where $v-f$ exceeds a small positive regular value,
the integral of $T^2$ is at least the integral
of $(dif dif^c v)^2$ by boundary comparison, as
on page fifteen of the #cap. Indeed apply Stokes
to the difference of squares and use the outward
derivative of $f-v$ against the sum of the two
positive forms. The region is inside $f<=0$
and contains the small ball for large $P$.
The latter integral there is a positive absolute
constant by rescaling. Summing and applying (3)
proves the count claimed on page four.

== A local consequence

Suppose $s>0$ and $x_0$ is real with
$
  norm(x_0)^2=s, quad min_i norm(x_0-p_i)^2
                                  >=e^(-L) max(1,s).
$
Choose real orthonormal axes $e_1,e_2,e_3$ with
$x_0=sqrt(s)e_3$.

#pagebreak()
= A metric at the prescribed scale

Take $R>=C_3'' (L+abs(log s))$, $r=e^(-R)$, and write
$
 x(z)=z_1 e_1+z_2 e_2+sqrt(s-z_1^2-z_2^2)e_3
$
using the root positive at zero. Fix one analytic root
per site on this chart and put
$
 h(x)=sum_i frac(q_i x times p_i,((x-p_i) dot (x-p_i))^(3/2)).
$
For $C_3''$ sufficiently large, increasing $C$ in (2)
if needed, take $P>=E R$ and consider
$
          norm(z)<=r/10, quad norm(h(x(z)))<=e^(-P).          quad (32)
$
*Projection bound.* Every interval contained in the
projection of (32) onto $Re z_1$ has length at most
$
                             r exp(-P/(E R)).                 quad (33)
$
The same holds for the other coordinate and imaginary
parts. In particular it controls diameters of connected
subsets up to an absolute factor.

Use the section $Y(y)=(x(r y),1)$ on the complex unit
ball. Scaling by $1/G_m$ gives a chart on $calM$
with roots divided by the chosen root at $m$. The
variations relative to the central values of the
squared distances can be taken below $1/(100 N)$.
The chart belongs to one packet. By homogeneity
$f$ can be computed in the indicated section with
$F=h(x(r y))$.

Choose $A$ equal to the identity on the Hermitian
orthogonal complement of $Y(0)$, multiplying its
line by $r/norm(Y(0))$. Then $U=C R$ suffices and
$
                       omega_A>=c dif dif^c norm(y)^2 .
$

#pagebreak()
= Using the local integral

Indeed $frac(A Y(y),r)$ is
$
       frac(Y(0),norm(Y(0)))+y_1 (e_1,0)+y_2 (e_2,0)
                              +O(r/sqrt(s))
$
in first derivatives as well as values. Use the
orthonormality of the three displayed directions,
as in the #sc.

If (32) is nonempty we have $f<=0$ throughout the
unit ball and $f<=-P/2$ on the indicated set after
rescaling. Also
$
             norm(grad f)<=exp(P+C (L+abs(log s))) .
$
These follow from (1), the denominator bounds on
page thirty-seven and the derivative bounds for the
chart. In particular the regularization involves
only the distance roots, with upper and inverse
upper bounds $exp(C(L+abs(log s)))$. It contains
no inverse charges. Write $omega_0=dif dif^c norm(y)^2$.
By (3) on this chart,
$
      integral ((1-f) omega_0+T)(omega_0+T)<=C E R .
$

Apply the local capacity estimate on pages five
to eight of the #cap at depth $P/2$, in the interval
form at the end of the #sc. Its gradient condition
holds by the preceding estimate. An interval of
length $l$ after rescaling gives
$P<=C E R log(2/l)$. Increasing $C$ in (2) after
this estimate and restoring the factor $r$ gives
(33).

The result requires the radius separations on page
two. It also retains $D$ in (2). For example, deleting
all charges below a prescribed accuracy would require
comparing that accuracy with the bound obtained for
the retained list. The hypotheses here do not ensure
the needed gap for arbitrary strengths.
