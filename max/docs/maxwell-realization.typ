#set document(title: "From a harmonic polynomial to physical Maxwell clusters")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.73in), numbering: "1")
#set text(size: 12.3pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.91em)
#let teal = rgb("#18494a")
#show heading: set text(fill: teal)
#show raw: set text(size: 9.1pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let lean(file, name) = link(base + "Realization/" + file + ".lean", raw(name))
#let poly(file, name) = link(base + file + ".lean", raw(name))
#let jet(file, name) = link("../proofs/Max/Hypotheses/Electrostatics/" + file + ".lean", raw(name))

= How many equilibria fit in a cap?

Take $N$ distinct sites on the unit sphere in three dimensions.
Count the zeros away from the sites of $F=-nabla V$, where
$V(X)=sum_i q_i / norm(X-p_i)$. Fix an integer $D>=3$. Write
$
  K=frac(D(D-1)(D-2),3), quad
  delta=cases(D-1 & D " odd", 0 & D " even").
$
The following are *lower bounds* for configurations with every
equilibrium regular. They are Lean theorems. The sites and strengths
can all be rational. The last two rows have even $N$.

#set table(inset: 5pt, stroke: (x: none, y: 0.5pt + rgb("#b7c9cb")),
  fill: (_, row) => if row == 0 { rgb("#edf5f4") })
#table(columns: (1.23fr, 1fr, 1.09fr),
  [*Charges*], [*Sites needed*], [*Total count*],
  [Positive], [$N>=P(D)$], [$N-1+K+delta$],
  [Mixed signs], [$N>=4D-4$], [$2K$],
  [Unit signs in a cap], [$N>=4D+4$], [$2(K+delta)$],
  [Unit signs, near and far], [$N>=4D+8$], [$2(K+delta)$],
)
Here $P(D)$ is the smaller of $(D+1)^2$ and
$4 floor(D/4) (floor(D/2)+1)+4(D+1)$.

*The cap can be arbitrarily small.* Choose the signs before the
cap. Exactly half are positive. Given $b<1$ and $r>0$, all sites can
have $y>b$ while the ball of radius $r$ about $e=(0,1,0)$ contains
at least $K$ equilibria inside the sphere and $K$ outside. The
additional $2 delta$ in the total need not lie in that ball.
For $D=29$, $120$ sites suffice for $14 thin 672$ regular equilibria.

*The global question.* Any upper bound $B(N)$ on the isolated
count for arbitrary nonzero signed strengths satisfies
$
  (N-3)^3 <= 96 B(N)+16N quad (N>=3).
$
A polynomial upper bound would have degree at least three.
Whether such a bound exists is open here.
See #lean("Bounds", "cubic_linear") and
#lean("Unit/Certificate", "unit_superquadratic").

#pagebreak()
= The polynomial that supplies the roots

Use coordinates $X=(x,y,z)$, $i^2=-1$ and $alpha=exp(i pi /4)$.
The harmonic pieces and the polynomial are
$
  H_d (X) &= cases(Re(alpha (x+i y)^d) & d " even",
    Re(alpha (y+i z)^d) & d " odd"), \
  T(j) &= j(j-1)/2, quad
  U_t (X)=sum_(d=2)^D t^(T(D-d)) H_d (X).
$
Fix $3<=d<=D$. Evaluate at $t^(D-d) X$ and divide by the
smallest power of $t$. The exponents left on terms of degree $k$
are $(k-d)(k-d+1)/2$. Only degrees $d-1$ and $d$ survive as
$t$ decreases to zero.

For those two adjacent degrees the real and imaginary coordinates
give a grid of $(d-2)(d-1)$ nonzero critical points. One may label
them by the two ratios $x/y$ and $z/y$. The $x$ and $z$ derivative
equations select the slopes. Then the $y$ equation fixes the one
nonzero height. The Hessian is invertible at every selected point.
The phase and the alternation are part of this argument.

The implicit function theorem continues these points for small $t>0$.
Since the original grid points are nonzero, adjacent stages lie on
different scales. A single $t$ works at every stage. The number selected
and the Hessian sign imbalance are
$
 sum_(d=3)^D (d-2)(d-1) = K, quad
 "#" " negative" - "#" " positive" = delta .
$
This count makes no assertion about the critical point at zero.

== Lean entry points

The grid, the determinant test and the sign calculation predate the
physical realization. See #jet("HarmonicJetGrid","HarmonicJet.root"),
#jet("HarmonicJetIndex","HarmonicJet.twice_neg") and
#jet("NestedJet","HarmonicJet.nested_roots"). The last statement
selects an injective family and records the sign count for the same
family. Tracking just the total would lose the index improvement.

#pagebreak()
= A contract for physical realization

Let $s$ tend to zero through positive values, independently of the
already chosen $t$. Allow the sites and charges in $V_s$ to vary.
Use a spatial chart $Phi$ near zero. The key identity is
$
 lambda V_s (Phi(s X)) = m + s^D W(s,X), quad lambda>0,
 quad W(0,X)=U_t (X).
$
The constant $m$ may be nonzero. The chart must avoid the limiting
sites at its center, be injective and $C^2$ there, and have invertible
derivative nearby. The positions are continuous at zero scale.
The function $W$ must be jointly $C^2$ near $(0,X)$ for $X!=0$.
The identity with the physical potential is used only at nonzero
scale. These are the hypotheses of #lean("Model","LimitProfile")
and #lean("Model","Model").

At each selected polynomial root the spatial gradient of $W$ has
invertible derivative. Continue its zero to $X(s)$ and put
$Y=Phi(s X(s))$. The chain rule makes $Y$ an equilibrium. Writing
$J=D Phi(s X(s))$, the second derivative identity at that zero is
$
  s^D D_X^2 W = -lambda s^2 J^top D F_s (Y) J.
$
The second derivatives of the chart are multiplied by the vanished
gradient. The determinant of the congruence contributes a square,
even for an orientation-reversing chart. In dimension three the minus
sign reverses the determinant sign.

Thus the selected $K$ equilibria include exactly $(K+delta)/2$
positive field determinants. All lie in any prescribed neighborhood
of $Phi(0)$ once $s$ is small enough. This is a
#lean("Cluster","Cluster"). Different charts can share the same
physical input. Finiteness of the selected family lets the argument
impose all neighborhood and separation requirements at once.

See #lean("Gradient","Gradient.lean"),
#lean("Transfer","Model.branch") and #lean("Cluster","clusters").
No limiting root at a charged site is counted.

#pagebreak()
= Cancel first, then rescale

For unit sites $u_j$ and real coefficients $v_j$ set
$M_k (v,X)=sum_j v_j (X dot u_j)^k$.
For each $2<=d<=D$ choose a vector $v_d$ such that
$M_k (v_d,X)=0$ for $k<d$ and $M_d (v_d,X)=H_d (X)$.
For small $s$ the Newton kernel is
$
  norm(s X-u)^(-1)=(1+s(s norm(X)^2-2 X dot u))^(-1/2).
$
The first $d$ Taylor terms in the parenthesized displacement vanish
on summing against $v_d$. Factoring $s^d$ from the exact remainder
leaves a smooth function whose limit is $c_d H_d (X)$, where
$c_d=(-2)^d binom(-1/2,d)>0$.
This is the step from polynomial data to the physical kernel.

On one great circle write the sites as distinct unit complex numbers
$z_j$ in the chosen coordinate pair. For $2d+1$ nodes let $l_j$ be
their Lagrange polynomials. Use real weights
$
  v_j = Re(alpha 2^d l_j (0) z_j^d).
$
Indeed, if $w$ is the complex coordinate of the observation point,
twice its dot product with the site is $w/z_j + overline(w) z_j$.
Multiplying its $k$th power by $z_j^d$ removes the negative powers
for $k<=d$. The resulting polynomial has degree at most $2d$.
Evaluation at zero vanishes for $k<d$ and leaves $w^d$ at $k=d$
before undoing the factor $2^d$.

Now put
$
  q(s)=B w_0 + sum_(d=2)^D
       s^(D-d) frac(t^(T(D-d)),c_d) v_d + s^(D+1) bold(1).
$
Here $w_0$ is normalized spherical quadrature exact through degree $D$
whenever $B!=0$. It contributes the constant $B$ with a remainder
divisible by $s^(D+1)$. The last term activates unused sites when
the other weights are nonnegative. It disappears in the limit.

See #lean("Circle","sampleWeight_exact"), #lean("Expansion","Expansion.lean"),
#lean("Latitude","Latitude.lean") and #lean("Weights","Family").

#pagebreak()
= Why the positive rule needs fewer sites

Choose $4(floor(D/4)+1)$ equally spaced longitudes around the
$y$-axis. Use the four coordinate longitudes for the two great
circles supporting the modes. Each of these four receives $D+1$
interior Gauss nodes in height. Each other longitude receives
$floor(D/2)+1$ nodes. These two resolutions give the same integral
for the tests that survive a quarter turn average.

To see this, take a monomial in $x+i z$, $x-i z$ and $y$ with
exponents $a,b,c$ summing to at most $D$. Its angular frequency
is $a-b$. Quarter turns cancel the monomial unless $4$ divides
$a-b$. In the remaining case $a+b$ is even, and the height factor
$
  (1-y^2)^((a+b)/2) y^c
$
is polynomial of degree at most $D$. Either Gauss rule integrates it
exactly. Averaging over all longitudes then kills every nonzero
frequency, since their number exceeds $D$.

Every weight is positive. Each coordinate circle has $2(D+1)$
available sites for interpolation. Choosing $B$ sufficiently large
makes all charges positive at $s=0$ and hence for small $s>0$.
This gives the second count in $P(D)$ on page one.

== A second support bound

The evaluation functionals on the sphere through degree $D$ span
at most $(D+1)^2$ dimensions. In a redundant rule a linear dependence
allows deletion of a node while preserving all these moments. Choose
the deletion by the usual minimum ratio for nonnegative weights.
There are finitely many choices, so one works at scales arbitrarily
close to zero. The same linear map acts on every signed mode. Iterate
and, if needed, pad with new sites before adding $s^(D+1) bold(1)$.

The original real sites can be fixed before the neighborhood is chosen.
The later rational approximation can depend on it.
See #lean("Meridians","meridians"), #lean("Compression","Compression.lean"),
#lean("Positive","positive_family") and #lean("Cluster","positive_cluster").

#pagebreak()
= Two clusters from one array

Let $0<a<1$, $r=sqrt(1-a^2)$ and $e=(0,1,0)$. Write
$I_(c,R) (X)=c+R^2 (X-c)/norm(X-c)^2$ away from its center.
Use two charts
$
  J &= I_(e/a,r/a), quad
  Psi = sigma_a compose I_(a e,r), \
  h_J (X) &= frac(r/a,norm(X-e/a)), quad
  h_Psi (X) = frac(r,norm(X-a e)),
$
where $sigma_a$ reflects in the plane $y=a$.
The charts agree on the unit sphere and take zero to $a e$ and
$e/a$, respectively. The first is an involution preserving the sphere.

For either $Phi=J,Psi$ and any unit physical site $p$,
$
  norm(Phi(Y)-p)=frac(h_Phi (Y),h_J (p)) norm(Y-J(p)).
$
Thus assigning physical charge $frac(q_j,h_J (p_j))$ makes the physical
potential in that chart equal the virtual potential with sites
$J(p_j)$ and weights $q_j$, divided by $h_Phi (Y)$.

*Why zero background matters.* Use the previous construction with
$B=0$. After division by $s^D$ the new profile differs from the
old one by the factor $frac(h_Phi (0),h_Phi (s X))$, which tends to one
smoothly. A nonzero background would produce additional lower-order
terms. Both limits have the same $K$ selected critical points.
Their centers are distinct. This argument uses one physical array
and never assumes that plain inversion sends equilibria to equilibria.

== Fixing the sites before the scales

For $N>=4D$ take $2D+1$ rational sites on the circle of the highest
mode and $2D-1$ on the other. They can lie on arbitrarily short
arcs near $e$. Each $J$ preserves both circles and distinctness, so
the transformed nodes still suffice for interpolation as $a$ varies.
Take $a$ small for one cluster near zero and one beyond any specified
radius. Rationalizing the strengths preserves both clusters.

See #lean("Inversion/Model","Chart.transformed"), #lean("Pair","pair_clusters")
and #lean("Examples","signed_example").

#pagebreak()
= Saving four sites

The phase in $H_d$ saves one interpolation node per circle.
The two common poles save two more. This version fixes the rational
number $0<a<1$ first. The output sites depend on $a$ and can
subsequently serve arbitrarily small neighborhoods of the two centers.

Choose $2d$ distinct unit nodes $z_j$ in the virtual circle with
$product_j z_j=i$. Add one dummy unit node $w$ distinct from them.
Its interpolation weight on page four is the real part of
$
  A=alpha 2^d w^d frac(product_j z_j, product_j (w-z_j)).
$
Conjugation gives $overline(A)/A=overline(alpha)/(alpha i)=-1$.
Thus the dummy node can be dropped. Lower degrees can simply use a
subset of the nodes. The product condition is required only at the
largest degree on that circle.

Use $2D$ nodes on one circle and $2(D-1)$ on the other. The poles
$plus.minus e$ belong to both. On the $x y$ circle these poles
have product $1$ and on the $y z$ circle product $-1$. Two more
rational unit coordinates on each circle can impose the required
product, and subsequent conjugate pairs leave it unchanged. Adding
the two signed rules at their common nodes now uses
$
  2D+2(D-1)-2=4D-4
$
distinct sites. Extra sites, if requested, can be added on the
circles. The inversion $J$ is rational on rational sites for rational
$a$, since only the squared radius enters.

The virtual rule need not have nonzero strength at every site.
Approximate the physical weights after both clusters are regular.
The final rational weights are nonzero with both signs present and
nonzero total. One of the clusters contains a point beyond the
supporting plane $y=1$, impossible for a one-sign array.

See #lean("Tight/Interpolation","Interpolation.lean"),
#lean("Tight/Nodes","Nodes.lean") and #lean("Tight","tight_example").
At $D=25$ the resulting $96$ sites yield at least
$9 thin 200>95^2$ regular roots.

#pagebreak()
= Keeping the charges equal in magnitude

Instead of adjusting the physical charges, move the sites. In the
virtual meridian coordinate $z=y+i x$ or $y+i z_"spatial"$ the
desired virtual weight at node $z_j$ is
$
  sigma_j frac(sqrt(1-2a Re z_j+a^2),sqrt(1-a^2)),
  quad sigma_j in {+1,-1}.
$
The fraction is exactly $h_J (J(u_j))$ for the virtual point $u_j$.
Both charts therefore use the physical charge $sigma_j$.

For each list of $2L$ signs choose equal numbers of each sign. The
moment data consist of real mass and $D$ complex Fourier coefficients.
These determine every real monomial through degree $D$ on the circle.
Solving locally for these data permits matching a small common positive
multiple of the two reference rules. The multiple is absorbed into
$lambda$ on page three. The difference of the potentials starts in
degree $D+1$ with smooth remainder.

*Near the pole.* Multiply all data by $sqrt(1-a^2)$ before taking
$a$ to one. Use the $(2L+1)$st roots of unity except $1$, with
alternating signs in order. The limiting signed chord at node $z$
is a constant multiple of $z^L-z^(L+1)$. Frequencies $0$ through
$D$ sum to zero for $L>D$. Differentiating the chord times each
mode couples adjacent Fourier coefficients. A triangular solve
gives a right inverse, and a constant shift keeps the omitted
vertex stationary. The implicit function theorem supplies the
nearby smooth rules.

Every retained node stays a fixed distance from the shared axis
for fixed $D,L$. Hence $J$ sends the nodes uniformly toward $e$
as $a$ increases to one. The centers $a e$ and $e/a$ also converge
to $e$ from opposite sides. Both lists may have $L=D+1$, giving
$4D+4$ sites. The cap and the two root neighborhoods are imposed
before the final rational approximation.

See #lean("Weighted/Pole/Shift","Shift.lean"),
#lean("Weighted/Pole","realizable_one"), #lean("Unit/Assembly","pair")
and #lean("Unit/Cap","near_pole").

#pagebreak()
= Moving the centers apart

When $a$ decreases to zero, the problem is different. The virtual
weights tend to the physical signs. The mass equation then has
zero angular derivative. Leaving that row in the limiting system
would invalidate the rank argument.

Let $y=a(a-2 Re z)$. Write the inverse square root as a polynomial
through degree $D$ plus $y^(D+1) R(y)$. Multiplying by the virtual
weight and summing gives zero because the physical signs balance.
The polynomial part is a linear function of the available moment
data. Divide the remainder by $a^(D+1)$ to obtain a new scalar row,
$
   sum_j q_j (a-2 Re z_j)^(D+1) R(a(a-2 Re z_j)).
$
Here $q_j$ denotes the virtual weight. For $a>0$ close to zero
the row and the positive modes recover the original mass. At zero
the row detects a real component of frequency $D+1$ after the lower
frequencies have been fixed. On a regular $2L$-gon with alternating
signs the angular system has a right inverse for $L>D+1$.

Each list can now use $L=D+2$. For any $r>0$ and any prescribed
outer radius, $a$ can be chosen to place one cluster strictly between
zero and $r$ and the other beyond that radius.

== Why every root can be made regular

A vector annihilating the field variations from moving one site
along a meridian must satisfy a quartic equation in its circle
coordinate. Five distinct positions force the polynomial to vanish
identically. Applying this on both meridians eliminates every
nonzero annihilator. The parameter version of Sard's theorem gives
regularity after small angular perturbations. Keep the dipole nonzero.
The neutral field then has a stable exterior, so rational rounding
on the same two circles preserves regularity and the full count.

See #lean("Weighted/Kernel","divided"), #lean("Weighted/Rule","realizable_zero"),
#lean("AngularRank","AngularRank.lean"), #lean("Unit/Regular","Regular.lean")
and #poly("NeutralStability","neutral_stability").

#pagebreak()
= What the index adds

For a globally regular configuration with nonzero total charge or
nonzero dipole, write $P$ and $Q$ for the numbers of positive and
negative field determinants. The #poly("Index/Signed","signed_balance")
identity gives
$
 P-Q = "sign"(sum_i q_i) - sum_i "sign"(q_i).
$
With positive charges a single cluster yields $2P>=K+delta$, so
$P+Q=N-1+2P>=N-1+K+delta$. With balanced neutral unit charges
the classes have equal size. Both clusters contribute, giving
$P+Q=2P>=2(K+delta)$.

At $N=8k+8$ and $D=2k+1$, $k>=1$, the unit count becomes
$
  96 dot 2(K+delta)=(8k)^3+32(8k).
$
Thus no fixed multiple of $N^2$ works even in a prescribed cap.
The sites can be scaled to integers on a common sphere with all
charges still unit. For variable strengths clear their denominators
independently. #lean("Lattice","Lattice.lean") transfers regularity and
#poly("Witness","Witness.lean") gives existence of separated rational
boxes. No bound on their precision follows from that transfer.

== Relation to the literature

#link("https://shivakintali.github.io/papers/Maxwell-Superlinear.pdf")[Kintali]
uses positive cubature and a harmonic local limit.
#link("https://hexagonmath.org/pdf/2611.01137v2")[Besevic]
gets $K$ interior roots with $(D+1)(floor(D/2)+1)$ positive sites.
Our formal positive rule has the same leading term in site count
and a different finite budget. For signed charges
#link("https://shivakintali.github.io/papers/Maxwell-Cubic.pdf")[Kintali]
obtains coefficient $1/48$ without a sphere constraint.
#link("https://hexagonmath.org/pdf/2611.01370v1")[Besevic]
uses two circles and Kelvin inversion to obtain coefficient $1/96$
with variable neutral strengths. The Lean constructions here separate
the fixed-site and unit-strength requirements. See also
#raw("maxwell-unit-signs.typ") for a distinct paper construction with
angular separation and precision estimates.

#text(size: 10pt)[Build #raw("Max.Hypotheses.PolyMax.Realization") from
the proofs directory. The overall upper bound remains open.]
