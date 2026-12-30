#set document(title: "Equilibria born from a Coulomb mirror")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let bezout = "https://www.maia.ub.edu/~sombra/publications/MixedHeightsAndNss/MixedHeightsAndNss.pdf#page=12"
#let bertini = "https://klein.mit.edu/~poonen/papers/bertini_irred.pdf#page=2"

= Equilibria born from a Coulomb mirror

Let $n=2m$, $m>=3$. Put charges $q_i,-q_i$ at $(a_i,b_i),(a_i,-b_i)$
respectively, with $a_i in RR^2$, $b_i>0$, $q_i!=0$. For any array
the potential is $U(x)=sum_p q_p / norm(x-p)$. Count isolated
off-site zeros of $nabla U$ in three dimensions. For this reflected
array, on writing $x=(y,z)$ we have $U(y,0)=0$ and
$
 D_(i)(y)=norm(y-a_i)^2+b_i^2, quad c_i=2b_i q_i, quad
 Phi(y)=partial_z U(y,0)=sum_i c_i D_(i)(y)^(-3/2).
$
Every zero of $Phi$ gives an equilibrium on the mirror. Assume

+ The $a_i$ are distinct. Each pair $D_i,D_j$ has two distinct transverse
  common zeros in $CC^2$, and no three have a common zero there.
+ The following complex affine curve is irreducible,
  $
    Y= {(y,u) in CC^2 times CC^m : D_(i)(y)u_i^2=1 " for all " i,
        sum_i c_i u_i^3=0}. quad (1)
  $
  Complex squared lengths use the bilinear dot product.

*Tube theorem.* For every compact $K subset {y : Phi(y)=0, nabla Phi(y)!=0}$
there exist an open neighborhood of the array and $rho>0$ such that
each array in that neighborhood has at most
$
 M_m = 3(2m dot 2^(m-1)+10 binom(m,2) dot 2^(m-2)) quad (2)
$
isolated equilibria within distance $rho$ of $K times {0}$. Both
positions and strengths may change independently. The estimate includes
degenerate isolated roots. There is no need for a perturbation path.

*Slab theorem.* If in addition every real zero of $Phi$ is regular
and $sum_i c_i != 0$, the same conclusion holds in a whole slab
$abs(z)<rho$. These hypotheses hold generically as detailed on pages six and seven.

The bound is $O(n^2 (sqrt(2))^n)$. The neighborhoods can depend on
the starting data. These are paper results. They leave open the count
away from the mirror and the exponential base for unrestricted arrays.

*Additional sites.* Pages eight through twelve extend the argument to
arbitrarily many added weak charges. In that regime the full-space
bound is polynomial if $m=O(log n)$, with $n$ now the total site count.

#pagebreak()
= The motions that keep a critical curve

Write $frak(P)$ for the $8m$-dimensional space of local array parameters
and $U_0$ for the starting potential. Vary the two strengths of pair
$i$ at velocities $s_i^+,s_i^-$ and its two positions at velocities
$(v_i^+,w_i^+),(v_i^-,w_i^-)$, with the last component vertical.
The first variation of $U$ on the fixed plane is
$
 G(y)=sum_i c_i P_(i)(y) D_(i)(y)^(-3/2), quad (3)
$
where
$
 c_i P_(i)(y) = (s_i^+ + s_i^-)D_(i)(y) +
 q_i (y-a_i) dot (v_i^+ - v_i^-) - q_i b_(i)(w_i^+ + w_i^-).
$
Thus each $P_i$ is an arbitrary member of the four-dimensional
space $E="span"{1,y_1,y_2,y dot y}$. The linear map to $E^m$ is
onto. Its kernel consists of the $4m$ velocities of arrays retaining
the reflection and charge symmetry about this plane.

There are four further independent motions. Translate the plane
vertically and tilt it about the two horizontal axes, transporting
the charges rigidly. Finally let $e$ be the vertical unit vector and put
$
 d_(tau)(p)=1-2 tau e dot p+tau^2 norm(p)^2, quad
 T_(tau)(p)=frac(p-tau norm(p)^2 e,d_(tau)(p)).
$
Move each site to $T_(tau)(p)$ and divide its strength by
$sqrt(d_(tau)(p))$. This is defined near the identity on all the
sites and on any fixed compact observation region. The identity
$
 norm(T_(tau)(x)-T_(tau)(p))^2 =
 frac(norm(x-p)^2,d_(tau)(x)d_(tau)(p))
$
follows by expansion. The moved potential at $T_(tau)(x)$ equals
$sqrt(d_(tau)(x)) U_(0)(x)$. Hence zero critical values and the
corresponding equilibria move together.

At a point $(y,0)$ the four velocities of the plane have vertical
components spanning $E$, the last being $-y dot y$. Differentiating
the potential identity *for each pair* shows that each motion of
vertical speed $h(y)$ gives $P_i=-h$ for every $i$. The four
directions therefore span the diagonal in $E^m$.

#pagebreak()
= Detecting every other first variation

*Contact lemma.* If (3) is constant on any open arc of the regular
real locus of $Phi=0$, then all the $P_i$ are equal. In particular
the constant is zero.

Lift the arc by the positive inverse distances. The regular function
$sum_i c_i P_i u_i^3$ equals the same constant on the whole of $Y$,
since a proper closed subset of an irreducible algebraic curve is finite.
Fix distinct $i,j$ and either affine common zero $y_*$ of $D_i,D_j$.
These two polynomials are local holomorphic coordinates there. For
each $l != i,j$ choose a holomorphic branch of $D_l^(-1/2)$ near $y_*$.

Set $D_i=t^2$, $D_j=t^2 s^2$, recovering $y=y(t,s)$ in these coordinates.
Take $u_i=1/t$ and $u_j=1/(t s)$. The equation of $Y$ becomes
$
   c_i+c_j s^(-3)+t^3 sum_(l != i,j) c_l u_l^3=0.
$
At $t=0$ there are three distinct nonzero choices of $s_0$ and the
derivative in $s$ never vanishes there. Each extends to a holomorphic
$s(t)$ by the implicit function theorem. For $t!=0$ small these are
actual points of (1). Subtract $P_j$ times the last equation of (1)
from the constant identity. All the remaining terms except
$c_(i)(P_i-P_j)/t^3$ stay bounded, giving
$
  (P_i-P_j)(y(t,s(t)))=O(t^3).
$
In the local coordinates the path has initial term
$t^2 (1,s_0^2)$. Thus $P_i-P_j$ vanishes at $y_*$ and its differential
kills all three of these directions. Already two are independent,
because the three squares are distinct. Its differential is zero.

This holds at *both* common zeros. The gradient of a member of $E$
has the form $2 A y+B$. Vanishing at two distinct points forces
$A=0$ and $B=0$, so the original difference vanishes identically.
All pairs have now been compared. Conversely a common $P$ gives
$G=P Phi$, which vanishes on every such arc.

#pagebreak()
= Normalizing an arbitrary perturbation

Take as parameters $s$ the $4m$ freely varied reflected data and
the four motions on page two, composed in a fixed order. Denote the
resulting array by $A(s)$, with $s=0$ at the start. Its differential
has rank $4m+4$ by the computation there. Choose a complementary
linear space $V$ of velocities, for example a linear lift of all
tuples with $P_1=0$ under the surjection to $E^m$. By the inverse
function theorem
$
 (s,v) mapsto A(s)+v, quad v in V,
$
gives analytic coordinates on an open neighborhood in $frak(P)$.

At any point of $K$ take local coordinates $(t,w,z)$, with $t,w$
orthogonal coordinates in the plane and $partial_w Phi != 0$.
The Hessian of $U_0$ in $(w,z)$ has zero diagonal by oddness and
off-diagonal entries $partial_w Phi$. Thus it is invertible. For the
perturbed potential solve $partial_w U=partial_z U=0$ near the point
for $(w,z)$ as analytic functions of $(t,s,v)$. Write $f(t,s,v)$
for the value of $U$ there. All nearby equilibria are exactly the
zeros of $partial_t f$ on this graph.

For $v=0$ the reflected critical curve persists. Indeed varying the
reflected data keeps a regular zero graph of the normal derivative,
then the four motions carry the curve to a zero critical curve.
The final curve still projects locally diffeomorphically to $t$.
Uniqueness in the preceding implicit function theorem gives
$f(t,s,0)=0$ on a common smaller chart. At $s=v=0$ let $gamma(t)$
be the planar part of the graph. Differentiating the reduced potential
in any $a in V$ gives
$
 partial_v f(t,0,0)[a]=G_(a)(gamma(t)),
$
since the spatial gradient vanishes there. Here $G_a$ is (3) for
the velocity $a$. For $(s,v) -> (0,0)$ with $v!=0$ and $v/norm(v) -> a$,
$
 frac(partial_t f(t,s,v),norm(v)) -> frac(d,d t) G_(a)(gamma(t)). quad (4)
$
Convergence holds with all fixed orders of derivatives on every
compact subinterval. Integrate $partial_v partial_t f$ on the segment
from zero to $v$. The contact lemma and the choice of $V$ make the
limit nonzero as a germ on *every* chart.

#pagebreak()
= One count over all the charts

Fix a unit $a in V$. A stationary point of $G_a$ on a regular arc
of $Phi=0$ is a zero of $Theta=det(nabla Phi,nabla G_a)$. Its order
as a zero of the derivative in (4) equals the order of $Theta$ on
the arc. In fact $Theta$ there is that derivative times the nowhere
zero factor $plus.minus partial_w Phi$, by implicit differentiation.

Add $h=y dot y$ to the spatial variables and replace $y dot y$ in
$D_i,P_i$ by $h$. Then (1) and the stationary equation have degrees
in the two blocks $(y,h)$ and $u$ bounded by
$
 (2,0), quad m times (1,2), quad (0,3), quad (2,10).
$
Indeed, with $d_i=y-a_i$, take the gradients before adjoining $h$,
$
 nabla Phi &= -3 sum_i c_i d_i u_i^5, \
 nabla G_a &= sum_i c_i ((nabla P_i)u_i^3 - 3 P_i d_i u_i^5).
$
In the determinant $det(d_i,d_j)$ is affine in $y$, so multiplying
it by $P_j$ still costs at most two spatial degrees. The equations
before $Theta$ cut out a smooth complex curve locally at every
counted point, since $u_i$ are nonzero and $nabla Phi!=0$.
Each finite order therefore gives that many nearby simple complex
zeros after a small generic shift of $Theta$ by a constant. All these
zeros survive small generic perturbations of the whole system.
For the shifted equation this follows from the one-variable local
factorization in a coordinate on the curve, and for the system from
the implicit function theorem.

The #link(bezout)[multiprojective Bézout theorem of D’Andrea, Krick and
Sombra, Corollary 1.12], bounds the number by the coefficient of
$X^3 Y^m$ in $2X (X+2Y)^m dot 3Y (2X+10Y)$, namely $2 M_m$.
Indeed generic equations of the indicated bidegrees on
$PP^3 times PP^m$ intersect properly, since each linear system has
no base point and can successively avoid containing any component.
This argument bounds any finite list of isolated contributions even
with excess components in the original system. Each positive lift
also has a distinct partner $-u$ of the same order, as both gradients
change sign. The sum of the physical orders is at most $M_m$.

#pagebreak()
= Uniformity, genericity and the slab

If the tube assertion failed, there would be arrays converging to the
base and $M_m+1$ distinct isolated roots for each, all approaching $K
times {0}$ in distance. Pass to a subsequence with all the roots
converging. No late array has $v=0$, since near each limit such an
array has a curve of roots exhausting the graph. Take a common limit
$a$ of the unit normal velocities $v/norm(v)$. By (4) each limiting
point is stationary for $G_a$ on the curve. If $l$ selected roots have
that limit, they have distinct $t$ coordinates in one chart. Repeated
Rolle and convergence of derivatives force order at least $l$ there.
Summing over distinct limits contradicts page five.

If $sum_i c_i!=0$, the planar zero set is compact by the leading term
$norm(y)^(-3) sum_i c_i$ at infinity. If it is regular we can take all
of it for $K$. No roots can escape in a fixed bounded-height slab as
the data converge. For $r=norm(x)$, total charge $Q$ and vertical
dipole component $p$, uniformly on $abs(z)<=1$ the field satisfies
$
  -r^3 partial_z U(x)=Q z-p+O(1/r).
$
This follows term by term from $r^3/norm(x-p_i)^3=1+O(1/r)$ for
bounded sites. Here $Q -> 0$ and $p -> sum_i c_i$. Any sequence of
roots with heights tending to zero therefore has a subsequence limiting
to $K times {0}$, since the sites stay away from the mirror. This
proves the slab assertion, also when $K$ is empty.

== Why the hypotheses are generic

Distinct $a_i$ give two transverse complex contacts per pair by
restricting to the real radical axis, where the minimum of $D_i$ is
positive. Avoiding triples is a nonempty open algebraic condition,
as seen with $a_i=(i,0)$ and $b_i=1$. For each such fixed geometry
the surface $D_i u_i^2=1$ is irreducible over $CC$. Indeed each $D_i$
is a distinct irreducible conic, and valuation at its divisor detects
its square class independently. The coordinate ring is free over the
base localized at $product_i D_i$, with squarefree monomial basis
in the $u_i$, and its generic fiber is the corresponding field of degree
$2^m$. Thus the ring embeds in that field.

#pagebreak()
= A generic hyperplane and a real example

On the surface the morphism $[u_1^3 : dots : u_m^3]$ has
two-dimensional image closure. At a contact of $D_1$ and $D_2$
the ratios $D_1/D_3,D_2/D_3$ have independent differentials. Hence
these rational functions on the plane are algebraically independent,
also on the finite cover. They are the squares of $u_3/u_1,u_3/u_2$,
whose cubes therefore remain algebraically independent.

Apply #link(bertini)[Jouanolou’s Bertini irreducibility theorem,
Théorème 6.3(4), as stated by Charles and Poonen on page two].
The field is $CC$, the source is geometrically irreducible of finite
type, and the target is projective with image closure of dimension at
least two. Thus on a dense Zariski open set of coefficient hyperplanes
the pullback (1) is geometrically irreducible. A general hyperplane
meets the image and its pullback has dimension one. The good set
contains a dense real Zariski open set of coefficients, since real
tuples are Zariski dense. The restriction $sum_i c_i!=0$ excludes
one more hyperplane.

For regularity of the real locus, the map $(y,c) mapsto Phi(y)$
is a submersion because its derivative in $c_1$ is
$D_1^(-3/2)$. Sard's theorem applied to the projection of its zero
set onto the coefficients gives regularity for almost every real $c$.
Consequently the slab theorem holds for almost every strength vector
at each fixed geometry above.

The real curve can be nonempty on an open set of strengths. Pick two
distinct planar points where $D_1/D_2$ takes different values and
choose opposite $c_1,c_2$ so that $c_1 D_1^(-3/2)+c_2 D_2^(-3/2)$
has opposite signs there. This persists after adding small nonzero
remaining coefficients. The genericity conclusions apply within
this open set as well.

The argument uses the common radical for each pair only on the
limiting mirror. It gives no uniform lower bound for the thickness
of the slab or for the size of the admissible perturbations. The
distance to the curved symmetry family can be arbitrarily small
compared with the total parameter change.

#pagebreak()
= Adding weak charges

Start with a reflected array satisfying the slab hypotheses. Append
$r>=0$ distinct extra sites $(A_j,B_j)$ off the mirror and different
from the original sites, initially of strength zero. Take $n=2m+r$ and
$
 R_(j)(y) = norm(y-A_j)^2 + B_j^2.
$
Assume each $R_j$ has a simple zero at a smooth complex point of
$Y$ where all other $R_l$ are nonzero. This condition holds generically.
For each fixed starting array the following bounds hold on some
open neighborhood of the enlarged data. They apply to all arrays
there with nonzero strengths. Either sign is allowed for each extra
charge.

*Slab.* The number of isolated roots in some fixed slab $abs(z)<rho$
is at most
$
 L_(m,r)=M_m ((r+1)^2+2 sum_(j=1)^r j^2). quad (5)
$
If $Phi$ has no real zero the slab can be kept empty, and the
assumption on the $R_j$ is unnecessary.

*All space.* Assume also that all off-plane equilibria of the starting
reflected array are regular and none lies at an extra site. Then the
total number of isolated roots is at most
$
 L_(m,r)+r+1+sum_(j=0)^3 binom(3,j) 3^j binom(2m,j) 2^(2m-j).
 quad (6)
$
These additional assumptions hold for almost every choice of starting
data in the reflected family and extra positions, as shown below.

== Dependence on the number of active pairs

The bound (6) is $O(n^3 m^2 2^m + m^3 4^m)$. If $r>=epsilon n$
for fixed $epsilon>0$, the exponential base is at most $2^(1-epsilon)$
up to polynomial factors. For $m=O(log n)$ the bound is polynomial.
Here the weak charges can vary at unrelated rates. The upper limit on
their sizes and the permissible variations of the core may depend
on the entire starting configuration. This does not give an estimate
for arrays specified by a fixed strength ratio alone.

#pagebreak()
= The extra terms in the variation

To see the assumption on $R_j$ for generic positions, adjoin $h=y dot y$
to the curve $Y$. For generic $A_j$, the function $h-2 A_j dot y$
is nonconstant there, since $y$ varies on $Y$. A nonconstant rational
function on a complex algebraic curve takes all but finitely many
values at smooth affine points and has simple fibers there outside a
finite set of values. Indeed it defines a finite map to the projective
line on the smooth completion, with finitely many branch values and
finitely many points lost. Thus generic $B_j$ give simple zeros.
Choose the sites successively, also avoiding zeros at the finitely
many points already selected, and avoiding the previous zero sets
when selecting new points.

In the coordinates on page four, add the positions of these sites to
the free parameters $s$ and their strengths to the transverse variables
$v$. All sites stay away from the mirror in a common slab. Formula
(4) holds with $G_a$ replaced by
$
 G_a + sum_(j=1)^r e_j R_j^(-1/2), quad (7)
$
where $a$ now denotes a unit vector in the enlarged transverse space,
$G_a$ uses its old part and $e_j$ are its strength coordinates.
The first variation in the new positions alone is zero there.

The $R_j$ have independent square classes in $CC(Y)$, by taking
orders at the chosen points. To recall the field argument, independent
square classes give an extension of degree $2^r$ on adjoining their
square roots. Inductively the earlier roots admit independent sign
changes. A square root of a base element in that earlier extension
is an eigenvector of all the changes, hence a base multiple of one
squarefree monomial. This proves the induction step and also justifies
the square-class argument on page six.

A constant relation on a regular real arc holds in the field of
meromorphic germs there. The function field of $Y$ embeds in these
germs by irreducibility, and the chosen square roots generate the
extension just described. Reversing each sign separately forces all
$e_j=0$. The contact lemma then forces the old part of $a$ to vanish.
Thus (7) is nonconstant on every arc.

#pagebreak()
= Counting on the original lifted curve

Work on the positive lift of the entire real locus $Phi=0$. This is
a compact smooth one-manifold, a finite union of circles. Let $T$ be
differentiation along the nowhere zero tangent field obtained by
rotating $nabla Phi$ by a right angle. Extend it to the added coordinates
by the chain rule,
$
 T h = 2 y dot T y, quad T u_i = -u_i^3 (y-a_i) dot T y.
$
The bidegrees of $T y,T h,T u_i$ are at most $(1,5),(1,5),(1,8)$,
respectively. For the last two use the affine determinants on page
five. Thus $T$ raises polynomial bidegrees by at most $(1,7)$.
For the new sites $T R_j$ has degrees at most $(1,5)$ by the same
determinant calculation.

Retain the terms of (7) with nonzero velocities, absorbing each
coefficient. Write $g_1,dots,g_d$ for this list, with $1<=d<=r+1$.
The functions $f_i=T g_i$ are independent over constants on every arc
by the argument on page nine. With $W_0=1$, put
$
 W_k = det((T^l g_j)_(1<=l,j<=k)).
$
Each is nonzero as a germ on every arc. In a coordinate with
$T=frac(d,d t)$, reduce the Taylor series of the $f_i$ to distinct leading
orders by constant column operations. The leading Wronskian coefficient
then contains their nonzero Vandermonde determinant.

For a radical column, write $T^l R^(-1/2)=R^(-l-1/2) C_l$. Starting
from $C_0=1$, use
$
 C_(l+1)=R T C_l-(l+1/2)(T R) C_l.
$
This gives degrees at most $(2l,7l)$. Multiply the column by
$R^(k+1/2)$ to obtain polynomial entries of degrees at most $(2k,7k)$.
For the old column $T^l G_a$ the degrees are at most $(1+l,3+7l)$.
Thus a positive factor times $W_k$ has degrees at most $(2k^2,10k^2)$.
The stationary equation on page five can be replaced by this polynomial.
Changing $u$ to $-u$ reverses $T$ on the curve and negates the old
column before differentiation, so the partner orders still match.
Consequently $W_k$ has at most $k^2 M_m$ real zeros with multiplicity.

#pagebreak()
= Rolle with multiplicities on the circles

Write $Z(H)$ for total real zero order and $P(H)$ for total real
pole order of a meromorphic function on these circles. Functions
being counted are never identically zero on any arc. Put $f=sum_i f_i$
and let $U_k$ be the Wronskian with the last $f_k$ replaced by $f$.
These too are nonzero as germs, since $f$ and the preceding columns
are independent. In particular $U_1=f$ and $U_d=W_d$. For $1<=k<d$,
$
 T(U_k/W_k)=W_(k-1) U_(k+1)/W_k^2.
$
This follows by differentiating the last row of each determinant,
since all other differentiated rows duplicate the next one, then
using the complementary two-row, two-column minor identity in
$U_(k+1)$.

Set $H=U_k/W_k$. On a circle with poles, cut at the poles.
Rolle on each resulting interval gives a derivative zero between
successive zeros, and a zero of order $l$ contributes $l-1$ more
at the same point. On a circle without poles use cyclic order,
with no loss. The right side above ensures the derivative never
vanishes identically on any interval. It follows that
$
 Z(H) <= Z(T H) + P(H).
$
Since $Z(H)-P(H)=Z(U_k)-Z(W_k)$, the identity yields
$
 Z(U_k)<=Z(W_k)+Z(W_(k-1))+Z(U_(k+1)).
$
Iteration bounds the total stationary order in (7) by
$
 M_m (d^2 + 2 sum_(j=1)^(d-1) j^2) <= L_(m,r).
$
Here a nonzero analytic factor relates the derivative along $T$
to the chart derivative. This argument uses a single sum of orders
over the real locus, regardless of its number of components.

Page six now applies verbatim with (7) and this budget. In the
exterior estimate the added charges tend to zero and their positions
remain bounded. This proves the extended slab estimate (5).

#pagebreak()
= Counting away from the mirror

At a regular off-plane zero of the base, adjoin $h=x dot x$ and the
$2m$ inverse distances $u_i$. With $p_i,Q_i$ listing the original sites
and strengths, impose $u_i^2(h-2p_i dot x+p_i dot p_i)=1$ and
$sum_i Q_i u_i^3 (x-p_i)=0$. The lift is simple by solving first for
$h,u$ and using regularity. Its partner $-u$ is simple too. Half
the coefficient of $X^4Y^(2m)$ in $2X(X+2Y)^(2m)(X+3Y)^3$ gives
the last term of (6), by the same Bézout argument. Each such root
continues uniquely. Near an original active pole its divergent field
excludes a zero. Near a weak site $p$ of strength $q$, the remaining
field $B$ stays away from zero, and the equation is
$
 x-p=-"sgn"(q)sqrt(abs(q)) B(x)/norm(B(x))^(3/2).
$
The right side has derivative norm less than one on a fixed small
ball for small $q$. Thus at most one root approaches each extra site.
At infinity the nonzero limiting dipole gives at most one further
root by #link("../proofs/Max/Hypotheses/PolyMax/Conditioned/Exterior.lean")[`exterior_unique`].
Indeed normalize the bounded positions by a common dilation and
divide all charges by their total absolute strength, keeping a fixed
positive lower bound on the dipole norm. Compactness outside these
regions and the slab excludes any other roots. This proves (6).

== Generic off-plane regularity

Fix an observation point of height $z>0$ away from the sites. Vary one
reflected pair of height $b$ and strength $q$ at horizontal distance
$r$. Write $d_+,d_-$ for its upper and lower distances. At $r=0$
horizontal translation and strength already span all outputs, since
$d_+^(-3)!=d_-^(-3)$ and the vertical field is nonzero. At $r>0$
the outward radial component is $q r(d_+^(-3)-d_-^(-3))$.
Vary its angle and scale. The vertical to radial ratio is
$
 (z-b coth(3u/2))/r, quad u="artanh"(xi), quad xi=2 z b/(r^2+z^2+b^2).
$
It varies strictly with $b$ with nonzero derivative. Indeed
$b partial_b xi < xi$ implies
$3 b partial_b u < (3/2) sinh(2u) < sinh(3u)$, so
$partial_(b)(b coth(3u/2))>0$. Reflection treats $z<0$. The field
is therefore a submersion in the joint parameters. Sard applied to
its zero set gives regularity for almost every reflected array. The off-plane roots are then finite
by the count above and generic extra sites avoid them.
