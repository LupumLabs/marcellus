#set document(title: "Rigidity and splitting at high-order Coulomb zeros")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= The flattest possible equilibrium

Let $n>=2$ distinct sites $p_i$ in three dimensions carry real strengths
$q_i$, at least one nonzero. An equilibrium $x$ lies off the sites and
has $F(x)=0$ for
$
  V(x)=sum_i q_i / norm(x-p_i), quad F=-nabla V.
$
Its order $k$ is the degree of the first nonzero Taylor term of the
field. The first nonconstant potential term has degree $k+1$.

*Theorem (Lean).* We have $1<=k<=n-1$. At most one equilibrium
attains $n-1$. If it does, all sites and $x$ lie on one line, every
strength is nonzero, $V(x)!=0$, and for each $i$,
$
 abs(q_i) product_(j!=i) norm(p_i-p_j)=abs(V(x)) norm(x-p_i)^n. #h(1em) (1)
$
These conclusions hold without assuming isolation. See
#raw("JetOrder.lean") and #raw("Extremal.lean") in
#raw("proofs/Max/Hypotheses/PolyMax").

== Why a collision matters

Put $w_i=(x-p_i)/norm(x-p_i)^2$ and $c_i=q_i/norm(x-p_i)$.
For perpendicular real vectors $u,v$ of equal length, write
$L(y)=u dot y + i v dot y$. Contraction along $u+i v$ kills the
numerator $L(x-p_i)$ when differentiating the projected field.
Each differentiation of the radial factor contributes one power of
$L(w_i)$ and a nonzero odd factor. Thus
$
  sum_i c_i L(w_i)^j = 0 quad (1<=j<=k).
$
Choose $L$ separating the $w_i$ and zero. Vanishing through $n$
would force every $c_i$ to vanish by Vandermonde inversion.

At equality adjoin $w_0=0$ with $c_0=-V(x)$. Now moments zero through
$n-1$ vanish on $n+1$ nodes $t_i=L(w_i)$, including for projections
with collisions. Testing the monic polynomial
$product_(j!=i) (T-t_j)$ shows
$
  c_i product_(j!=i)(t_i-t_j)=sum_j c_j t_j^n.
$
A separating projection proves all weights are nonzero. If two nodes
collide, the common right side vanishes, so *no node can be alone in
its fiber*. In particular every direction of a secant occurs through
every augmented point, by projection along that secant.

#pagebreak()
= Rigidity, uniqueness and attainment

Choose a real linear coordinate $X$ separating the augmented points,
and let $a$ minimize $X$. If the set is noncollinear, choose another
coordinate $Y$ so the slopes from $a$ differ. The line joining the
least and greatest slope points has a direction missing at $a$.
Indeed its projected slope lies strictly outside that interval by
subtraction, since both horizontal increments from $a$ are positive.
This contradicts the secant property. The line contains zero, and
inverting back gives a site line through $x$.

== The only possible strengths

Write $p_i=x+a_i u$ for a unit vector $u$, with all $a_i$ distinct and
nonzero. The moments state that $sum_i c_i f(-1/a_i)=V(x) f(0)$ for
all polynomials of degree below $n$. Lagrange interpolation gives
$
  q_i = V(x) abs(a_i) frac(a_i^(n-1), product_(j!=i)(a_i-a_j)). #h(1em) (2)
$
Taking magnitudes gives (1). Conversely choose any such positions and
use (2) with any common nonzero value in place of $V(x)$. The
#link("https://dlmf.nist.gov/18.12.E11")[Legendre generating function]
gives the homogeneous potential term of degree $j$ at displacement $y$ as
$
 norm(y)^j P_j ((u dot y)/norm(y)) sum_i c_i a_i^(-j).
$
Thus (2) really attains order $n-1$. This converse is a paper argument.
For $n>=3$ at least two successive ordered coordinates have the same
sign. Their strengths have opposite signs in (2). Hence positive
charges cannot attain the bound in this range.

== Why there cannot be two

At a second extremal point $y$, (1) makes all distances proportional,
$norm(y-p_i)=r norm(x-p_i)$ for a common $r>0$. Subtract the field
equations after multiplying the second by $r^3$. For $y!=x$ this gives
$sum_i q_i/norm(x-p_i)^3=0$. Weighting the squared distance equations
by those same inverse-cube weights now gives $(r^2-1)V(x)=0$.
The cross term vanishes by $F(x)=0$. Hence $r=1$. The perpendicular
bisector of $x,y$ would contain the entire site line through $x$,
which is impossible.

#pagebreak()
= Linear splitting on a line

*Theorem (paper proof).* Suppose all sites are collinear, with nonzero
signed charges. At an axial field zero of order $k$, any sufficiently
small motion of one site along a fixed nonaxial direction produces
*exactly $k$ nearby regular roots for each sign* of the motion. The
direction can be arbitrarily close to axial. This improves the general
quadratic bound on the average in #raw("maxwell-splitting.typ").

Translate the zero to the origin and take the vertical axis along the
line. By the preceding expansion the leading potential is a nonzero
multiple of $norm(y)^(k+1) P_(k+1)(y_3/norm(y))$. Its gradient $G$
on the unit sphere, up to a nonzero common factor, is
$
  (-u_1 P'_k (w), -u_2 P'_k (w), (k+1)P_k (w)), quad w=u_3.
$
This follows by differentiating the generating function, or by
#link("https://dlmf.nist.gov/14.10")[the Legendre recurrences].
The #link("https://dlmf.nist.gov/18.2.vi")[simple zeros] of $P_k$
are interior. Hence $G$ never vanishes there or at the poles.

== Count preimages of a transverse target

Fix a target $b=(b_1,0,b_3)$ with $b_1!=0$, rotating horizontally if
needed. Parallelism to $b$ forces $u_2=0$, $u_1!=0$, and $P'_k (w)!=0$.
On the half meridian $u_1>0$ the remaining equation is
$
  b_3 sqrt(1-w^2) P'_k (w)+b_(1)(k+1)P_k (w)=0.
$
At the two endpoints and the $k-1$ critical points of $P_k$ the left
side has alternating signs. These $k$ intervals each give a solution.
The equation is the restriction of a nonzero homogeneous binary form
of degree $k$ to representatives of distinct projective points. Thus
these are all the solutions on this half and each is simple. The
$u_2$ derivative of the other equation is nonzero there.

For odd $k$ antipodes have opposite images. For even $k$ antipodes
have equal images, but the sign of $-u_1 P'_k (w)$ alternates over the
$k$ intervals. In both cases exactly $k$ directions map to positive
multiples of $b$ and $k$ to negative multiples. Radial homogeneity
gives exactly $k$ simple solutions of each of $G(y)=plus.minus b$.

#pagebreak()
= From local splitting to a whole axis

The displacement derivative of a single axial charge at the zero is
invertible and acts by a nonzero scalar on the horizontal plane. Thus
the target produced by either sign of a nonaxial motion is transverse.
For a displacement of magnitude $t^k$ put $x=t y$ in the translated
field equation and divide by $t^k$. Analyticity gives a regular family
at $t=0$ with limiting equation $G(y)=plus.minus b$, absorbing the
constant factors into $b$. Each simple solution continues uniquely.
The initial field norm is bounded below by $c norm(x)^k$ near zero,
since $G$ never vanishes on the unit sphere. The perturbation is
$O(t^k)$ there, so all nearby solutions have bounded $y$. Compactness
excludes any others and also gives isolation before the motion.

== A projective Rolle bound

*Theorem (Lean).* The sum of the original axial orders is at most $n(n+1)/2-1$, with one further unit saved for even $n$. See #raw("Axial.lean").
Indeed on the axis the field has one component, and its one-variable
order is exactly $k$ since $P_k (1)=1$. Include the point at infinity
in the zero count of the following family on the real projective line,
defined for $m>=1$, nonzero $c_i$ and pairwise nonproportional linear forms by
$
  sum_(i=1)^n c_i op("sgn")(L_i) L_i^(-m).
$
In the initial affine chart use $m=2$ and $L_i (z,1)=z-a_i$. A change
of representatives scales every term by the same nowhere-zero factor,
so the multiplicities are intrinsic.

Choose the chart $L_1=1$. The other forms are affine with nonzero
slopes $alpha_i$ and distinct zeros. On the $n$ complementary intervals
differentiate to obtain
$
  sum_(i=2)^n (-m alpha_i c_i) op("sgn")(L_i) L_i^(-m-1).
$
This belongs to the same projective family with one fewer term. Each
interval has only finitely many zeros since its fixed rational formula
has genuine poles for $n>=2$. By Rolle with multiplicity we lose at
most one per interval. Thus the bound follows by induction from zero
for one term, adding $n$ at step $n$. For even $n$ subtract one more
because the two-term stage then has even exponent and only one zero.

*Sharp bound (Lean).* For the Coulomb exponent, interpolation
improves this sum to $n-1$. See #raw("maxwell-cauchy.typ"). Thus the
local argument on page three gives at most $n-1$ roots born near all
axial zeros together. Circles and infinity are separate issues.

#pagebreak()
= Planar sites and the role of potential

*Theorem (Lean).* Let $n$ distinct sites with nonzero signed strengths
lie in a plane. Take a point $x$ away from the sites and let $k$ be
the order of the field there, allowing zero for a nonzero field.
Put $M=n$ if $V(x)=0$ and $M=n+1$ otherwise.

- If the sites and $x$ do not lie on one line, then $2k+2<=M$,
  except possibly when $V(x)=0$ and they lie on one circle.
- If adjoining $x$ to the sites makes the set noncoplanar then
  $2k+2<=M$ unconditionally. The stronger $3k+2<=M$ holds unless
  $V(x)=0$ and the sites alone are concyclic.

#raw("Planar.lean") exhibits a nonzero field jet within each bound and
a nonzero potential jet one degree higher.
The tests concern vanishing and allow nonisolated equilibria.

== From null moments to affine cuts

Invert the sites about $x$ and add the balancing mass $-V(x)$ at zero
when nonzero, as on page one. The new support has $M$ points. Because
the original sites were planar, the augmented set lies on a plane or
sphere through zero. There the null moments through degree $k$ imply
annihilation of *all* polynomials of degree at most $k$. On the sphere
the quadratic equation eliminates the traces in the harmonic
decomposition. On a plane, the first two coordinates of a complex
null vector are unrestricted. The formal proof in
#raw("Planar/Moments.lean") uses the same quadratic parametrization
for both cases.

Multiplying by a linear equation of a plane removes its points at a
cost of one degree. Repeated cuts give $2k+2$ for noncollinear
support and $3k+2$ for noncoplanar support on a sphere. The possible
collinear and coplanar cases after inversion account for the two
different circle exceptions.

== Two sharp examples

#raw("Planar/Sharp.lean") checks both cases at the origin. In the plane
$z=12$ put sites at horizontal offsets $(plus.minus 5,0)$ and
$(0,plus.minus 9)$ with respective strengths $13^3$ and $-15^3$.
Here $V(0)=-112$ and $k=1$. At zero potential take both axis pairs
at each of the radii $5$ and $9$. On the first square take opposite
weights $81 dot 13^5$ and $-81 dot 13^5$ on the two axes. On the second
use $-25 dot 15^5$ and $25 dot 15^5$. Now $k=2$ at $M=8$.

*Why nonzero strengths matter.* Put strengths $1,-16,27$ on the
first coordinate axis at $1,2,3$, and a zero strength at $(0,1,0)$.
At the origin the first three inverse powers of axial position give
weighted sums $2,0,0$, and the fourth gives $1/3$. Thus $V(0)=2$ and
$k=2$. Counting the inactive site would spuriously rule out the line
exception and give the false inequality $6<=5$.

#pagebreak()
= The sphere improves both estimates

*Support theorem (Lean).* A nonzero relation among evaluations of
polynomials through degree $d$ on a real sphere in three dimensions
has at least $max(3d+2,4d)$ active points if its support is noncoplanar.
The coefficients can be complex. Thus $4k<=M$ also holds in the
off-plane case on page five under the same circle exception.

Here is the obstruction behind the fourth point per degree in
#raw("Spatial/Support.lean"). A plane containing at least four points
gives the induction step by cutting. If the remainder is flat, cut
with its plane as well. The two disjoint remainders require at least
$2d$ points each. Otherwise assume no four are coplanar.

In that case the induction proves simultaneously that on at most
$4d+1$ points the space of real relations has dimension at most one.
Indeed, on fewer than $4d$ points, the four affine multiples of a
full-support relation of degree $d$ give four independent relations
of degree $d-1$. Deleting two points leaves at least two, impossible
by induction. Start with affine independence on four points at $d=1$.

For the dimension claim, two independent relations would require
$4d+1$ points. Choose them with full support and with pointwise ratios
$t_i$. The ratios are distinct since canceling two positions would
contradict the size bound. Their affine multiples span at least six
dimensions. Otherwise the four-dimensional space $A$ of multiples of
the first relation satisfies $dim(A+t A)<=5$. Successive intersections
give a nonzero $f$ with $f,t f,t^2 f,t^3 f$ in $A$. For $d>=2$ at least
four values of $f$ are nonzero, so these vectors form a basis.
The points now have homogeneous coordinates given by four independent
binary cubics evaluated at the ratios. Seven samples force the sphere
equation identically by degree. The homogeneous denominator, of odd
degree, vanishes at some real projective point. There the three other
coordinates must also vanish, impossible for a basis. Hence six
relations survive before deleting four points, which again contradicts
the induction hypothesis.

== Signed charges on a sphere

For distinct noncoplanar sites of nonzero strength and zero potential
off their sphere, inversion gives $max(3k+2,4k)<=n$. On the sphere a
field zero forces zero potential by the normal component. Here inversion
gives a plane and $k<floor(n/2)$. See #raw("Spatial/Spherical.lean").

#pagebreak()
= Only one sign needs to be counted

*Interior theorem (Lean).* Suppose the sites lie on a sphere of
center $o$ and radius $R$. Fix $x$ strictly inside, with $V(x)!=0$.
Let $m$ count the indices whose strength has the sign of $V(x)$.
Then, allowing repetitions and inactive sites,
$
  (floor(k/2)+1)^2 <= m, quad k < 2 floor(sqrt(m)).
$
Every equilibrium of positive charges lies strictly inside their
sphere since each term of the outward field component is strictly
positive on or outside the sphere away from the poles. In particular
the second inequality holds there with $m=n$. This conclusion does
not require isolation.

== From inversion to a positive test

Write $a=(x-o)/R$, $L=R^2-norm(x-o)^2$, and put
$
 u_i = a - frac(L,R) frac(p_i-x,norm(p_i-x)^2),
 quad w_i = frac(q_i,norm(x-p_i)).
$
The $u_i$ have norm one. The null moments give
$
 sum_i w_i H(u_i) = V(x) H(a)
$
for every harmonic polynomial $H$ of degree at most $k$. A translation
and dilation preserve the space spanned by the null powers, giving
this formula directly after inversion.

Suppose a polynomial $f$ of degree at most $floor(k/2)$ vanishes on
the transformed sites with $V(x)w_i>0$. Extend the boundary values
$f^2$ harmonically to the ball by a polynomial of degree at most $k$.
If the boundary values are not identically zero, its extension $H$ is
strictly positive at $a$. But
$
  0 < V(x)^2 H(a) = sum_i V(x) w_i f(u_i)^2 <= 0.
$
Thus those sites determine every restriction of that degree on the
sphere. Their number is at least the dimension of the restriction space.

== What the proof needs

#raw("Spatial/Extension.lean") builds the extension on a finite
determining grid. A functional killing the null powers kills all
polynomial restrictions there by trace recovery.
#raw("Spatial/Minimum.lean") proves strict positivity with a finite
positive mean rule. At a local minimum all its translated and rescaled
nodes take the minimum value. Unisolvency propagates equality over each
small sphere, then polynomiality gives constancy. The physical
translation is #raw("Spatial/Interior.lean").
