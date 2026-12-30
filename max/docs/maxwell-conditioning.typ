#set document(title: "Counting separated regions of small Coulomb field")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Counting separated regions of small Coulomb field

Take $N>=1$ distinct sites $p_i$ in $RR^3$ with nonzero real charges
$q_i$ of either sign. On the complement $X$ of the sites write
$
  d_i (x)=norm(x-p_i), quad d(x)=min_i d_i (x), quad
  S(x)=sum_i abs(q_i)/(d_i (x)^3),
$
$
  F(x)=sum_i q_i (x-p_i)/(d_i (x)^3), quad
  f(x)=norm(F(x))/(d(x) S(x)), quad
  U_tau={x in X : f(x)<tau}.
$
Here $S$ gives a scale for the derivative of the field. The ratio $f$
is unchanged by a common rescaling of the charges or a change of
length unit.

*Theorem (paper proof).* For $0<tau<=1$, at most
$
  (2+8192 dot 131^3) N (16m+18)^3, quad
  m=ceil(log_2 (160/tau)), quad (1)
$
connected components of $U_tau$ meet the set $f<=tau/16$. In particular
the number of components containing any equilibria is
$O(N (1+log(1/tau))^3)$. The bound is independent of the diameter,
the smallest site separation and the relative charge strengths.
It includes components containing degenerate equilibria or curves.

*Consequence for isolated zeros.* Count one zero in each of any
pairwise disjoint open neighborhoods in $X$ with $f>=tau$ on their
relative boundaries. Their number satisfies (1), since a connected
component containing such a zero stays in its neighborhood.
In particular the number of equilibria satisfying
$
  sigma_min (D F(x)) >= kappa S(x), quad 0<kappa<=1,
$
is $O(N(1+log(1/kappa))^3)$. The least singular value gives the
required boundary estimate on a ball, as shown on the last page.

== Why a bound linear in the site count is possible

We cover space by $O(N)$ boxes and spherical shells. A shell can
span an arbitrarily large ratio of radii. On each piece we choose
a chart covering any prescribed finite list of witnesses. Within
that chart a polynomial test in three parameters accepts all points
with $f<=tau/16$ and rejects all points with $f>=tau$. Its degree is
$O(m)$. Counting its positive components costs a cube of this degree.
Both the cover and the component estimate have elementary proofs.

#pagebreak()
= Covering every distance scale

We use two kinds of open sets. A box centered at $a in X$ lies in
$norm(y-a)<=d(a)/10$. A shell centered at a site $a$ has a fixed
partition of the sites into an inner group $C$ containing $a$ and
its complement. With $t=norm(y-a)>0$ its defining inequalities are
$
  10 norm(p_i-a)< t quad (p_i in C), quad
  10 t < norm(p_i-a) quad (p_i in.not C).
$
An empty outer group gives no upper bound on $t$.

For each $x in X$ choose a nearest site $p$ and the dyadic length
$L$ with $L<=d(x)<2L$. First suppose no site is at distance in
$[L/32,64L]$ from $p$. Let $C$ be the sites within $L/32$ of $p$.
Its diameter is less than $L/16$ and every outside site is farther
than $63L$ from $C$. Any two such groups are disjoint or nested.
Indeed if they meet, the diameter at the smaller scale is less than
the separation at the larger one. Hence there are at most $2N-1$
distinct groups. Adjoin singletons and the full set to see this by
counting nodes of the inclusion tree, whose internal nodes have at
least two children. Fix one center $a in C$ per group. Since
$L<=norm(x-a)<(2+1/32)L$, its shell covers $x$.

== The other scales cost a bounded amount per tree edge

For each $L$ take a maximal $L/32$-separated subset $Y_L$ of the
remaining points at that scale. This exists by packing in a bounded
set. Only finitely many scales remain, by the pair distance condition.
Use open coordinate boxes of half side $L/32$ centered at the selected
points. These cover by maximality and have radius at most
$sqrt(3)L/32<d(a)/10$.

Fix a Euclidean minimum spanning tree of the sites. For each $x in Y_L$
there is a site $q$ at distance in $[L/32,64L]$ from its nearest $p$.
All edges on the tree path from $p$ to $q$ have length at most $64L$,
since replacing a longer edge by $p q$ saves length. Stop at the first
vertex outside the open ball $B(p,L/32)$. The prefix has length at
least $L/32$. Each edge starts at a vertex within $(2+1/32)L$ of $x$.
For a fixed vertex at most $131^3$ selected points are this close, by
packing disjoint balls of radius $L/64$. Allowing both endpoints gives
$
  abs(Y_L) <= 64 dot 131^3 sum_(e : ell_e<=64L) ell_e/L,
$
where $ell_e$ is edge length. For each edge the dyadic sum of $ell_e/L$
over $L>=ell_e/64$ is at most $128$. Thus the boxes cost at most
$8192 dot 131^3 (N-1)$ in total.

#pagebreak()
= One test for a whole shell

Write $u=y-a$, $v_i=p_i-a$, $t=norm(u)$. On a shell put $h=t$
and $R_i=t$ for inner sites, $R_i=norm(v_i)$ for outer sites.
On a box take $h=d(a)$ and treat all sites as outer. Then
$
  0.9R_i<=d_i (y)<=1.1R_i, quad 0.9h<=d(y)<=1.1h.
$
For the second estimate on a shell use the site $a$ and the outer
separation. On a box use the Lipschitz property of $d$. Consequently
$
  W=h sum_i abs(q_i)/R_i^3 quad "satisfies" quad
  1/2 d(y) S(y) <= W <= 2d(y) S(y). quad (2)
$
Indeed $W/(d S)$ lies between $0.9^3/1.1$ and $1.1^3/0.9$.

Set $z_i=(d_i (y)^2)/R_i^2-1$. The smaller of $norm(u)$ and
$norm(v_i)$ is at most one tenth the larger, so $abs(z_i)<=0.21$.
For an outer site we also have $abs(z_i)<=2.1 t/R_i$. Let $B_m$
denote the Taylor polynomial of $(1+z)^(-3/2)$ at zero through
degree $m$. Its series coefficients have absolute value at most
$2^j$ at order $j$, by the successive ratios $(j+3/2)/(j+1)$.
Thus for $abs(z)<=1/4$,
$
  abs((1+z)^(-3/2)-B_m (z)) <= 4 abs(z) 2^(-m).
$
Use the vector approximation
$
  A=sum_i q_i (u-v_i)/R_i^3 B_m (z_i).
$
The error per site is at most
$4.4 abs(q_i) abs(z_i) 2^(-m)/R_i^2$. For an inner site $R_i=h$.
For an outer site the extra factor $t/R_i$ in $abs(z_i)$ is essential,
since $R_i/h$ may be arbitrarily large. In either case $t<=h$ and
summing gives
$
  norm(F-A)<=10 dot 2^(-m) W <= tau W/16.
$

== Separating two levels

Use the strict test $norm(A)<tau W/4$. If $f<=tau/16$, then (2)
gives $norm(F)<=tau W/8$, so the test passes. Conversely passing
implies $norm(F)<5 tau W/16$ and hence $f<tau$. The same degree $m$
works on every piece of the cover.

#pagebreak()
= Counting the accepted regions

Select one witness with $f<=tau/16$ in each of any finite collection
of distinct components under consideration. Assign each witness to
a covering piece containing it. A box already has three coordinates.
For each occupied shell rotate coordinates so that the north pole
misses all its assigned directions. Write
$
  u=t frac((2s,2r,s^2+r^2-1),1+s^2+r^2), quad (s,r) in RR^2.
$
The parameter domain is a product of three open intervals, allowing
infinite endpoints. The map to the shell is continuous.

On a box $A$ has degree at most $2m+1$ and $W$ is constant. On a
shell clear both expressions by the positive multiplier
$M=t^(2m+3)(1+s^2+r^2)^(2m+1)$. Indeed before substitution each term
in $A$ has numerator degree at most $2m+1$ in $u$ and denominator
a constant times $t^j$ with $0<=j<=2m+3$. Here use
$z_i^k=(norm(u-v_i)^2-R_i^2)^k/R_i^(2k)$ and $t^2=norm(u)^2$
in the numerator. After clearing, the degree in $t$ is at most
$4m+4$ and the joint degree in $s,r$ is at most $4m+2$. The same
bounds hold for $M W$. With $M=1$ on boxes, the test is
$
  G=(tau M W/4)^2-norm(M A)^2>0, quad deg G<=16m+12.
$
Any connected accepted set maps into one component of $U_tau$.

== An elementary component estimate

Enclose the assigned parameters in the interior of a closed box
$product_(j=1)^3 [a_j,b_j]$ inside the domain. In coordinates $w$
put $P=G product_j (w_j-a_j)(b_j-w_j)$, $D=16m+18$. The witnesses
lie in distinct components of $P>0$ in the box interior. On the
boundary of each such component $P=0$ by continuity and local
connectedness of open sets. Subtract $epsilon sum_j w_j^(D+1)$ from $P$,
with $epsilon>0$ so small that the subtracted term is uniformly less in
absolute value than one third the smallest witness value of $P$.
On each component closure the perturbed polynomial has a maximum
in the component, where all three partial derivatives vanish.

At these maxima each $w_j^D$ equals a polynomial of degree $<D$,
since $deg P<=D$. Induction on total degree reduces all polynomial
evaluations there to the span of the $D^3$ monomials with each
exponent $<D$. Polynomials interpolate arbitrary values on a finite
set of distinct maxima by projecting onto a line separating them.
Thus there are at most $D^3$ witnesses per piece. Summing gives (1).

#pagebreak()
= From derivative bounds to separating spheres

At a zero $x$ with $sigma_min (D F(x))>=kappa S(x)$ put
$rho=kappa d(x)/256$. The second derivative of $g(v)=v/norm(v)^3$
has bilinear norm at most $24/norm(v)^4$. Indeed its value on unit
vectors $b,c$ is
$
  -3 ((v dot c)b+(v dot b)c+(b dot c)v)/norm(v)^5
  +15 ((v dot b)(v dot c)v)/norm(v)^7 .
$
For $norm(y-x)<=d(x)/4$ we therefore have
$
  norm(D^2 F(y)) <= 24 (4/3)^4 S(x)/d(x) < 76 S(x)/d(x).
$
Throughout the closed ball of radius $rho$ this bounds the change of
$D F$ from its central value by $kappa S(x)/2$. Integrating along
segments gives $norm(F(y))>=kappa S(x) norm(y-x)/2$. Thus the ball
contains just one zero. On its sphere, $d(y) S(y)<=3 d(x) S(x)$,
so $f(y)>=kappa^2/1536$. At $tau=kappa^2/2048$ the component of
$U_tau$ through $x$ stays in this ball. Applying (1) proves the
derivative consequence.

== Why a single threshold can miss even regular zeros

Place unit charges at $plus.minus e_1$ and charges of strength $w$
at $plus.minus e_3$. For $abs(z)<1$ the field on the third axis
has only a third component,
$
  F_3 (z e_3)=2z ((1+z^2)^(-3/2)-(2w)/(1-z^2)^2).
$
For $0<w<1/2$ the bracket decreases strictly for $0<z<1$ from
a positive value to negative infinity. There are three simple axial
zeros $0, plus.minus z_w$ and $z_w -> 0$ as $w$ increases to $1/2$.
Reflection symmetry makes the derivative diagonal along the axis.
At the origin its diagonal is $(2w-4,2+2w,2-4w)$. Hence all three
zeros are regular near the limit by continuity of the first two
entries. At the limit the origin is still isolated, since the first
two equations locally force the axis by the implicit function theorem.

The maximum of $f$ on the segment joining the outer zeros tends to
zero by continuity. Thus at any fixed positive threshold all three
eventually belong to one component. Even at $tau=exp(-N^k)$ for
fixed $k>0$, (1) bounds the number of regions containing zeros by
$O(N^(1+3k))$. A polynomial bound on the full isolated count by this
route still needs control of how many zeros can share a region.

*Verification boundary.* Lean checks the box estimate in #raw("Components.lean")
and the transfer to the Coulomb field in #raw("Field.lean").
With $d=8m+6$ the chart bound $(2d+6)^3$ gives the factor in (1).
The cover, approximation estimates and derivative argument are on paper.
