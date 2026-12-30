#set document(title: "Angular surfaces and generic finiteness for one Coulomb probe")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let cj = link("maxwell-conic-probe.typ")[angular jet theorem]
#let rp = link("maxwell-robust-probe.typ")[robust count]
#let op = link("maxwell-one-probe.typ")[one-probe estimate]
#let cc = link("maxwell-contact-curves.typ")[contact analysis]
#let ii = math.upright("i")
#let dd = math.upright("d")

= Angular surfaces for one Coulomb probe

Put a variable real charge $t$ at $p_0=0$ in $RR^3$.
Keep $n>=1$ distinct fixed sites $p_i!=0$ with nonzero
real strengths $q_i$. Define
$
 Q_i (x)=(x-p_i) dot (x-p_i), quad
 V=sum_(i=1)^n frac(q_i,sqrt(Q_i)), \
 F=sum_(i=1)^n q_i frac(x-p_i,Q_i^(3/2)), quad
 h=x times F, quad a=-norm(x) x dot F .
$
Use positive roots on real space and omit all sites.
The full equilibrium equations are exactly
$
                        h=0, quad t=a(x).                     quad (1)
$
Call $h=0$ the angular set. It is independent of $t$.

We classify when the angular set has dimension two
and when varying $t$ gives a finite set of *all*
equilibria except at finitely many values. No spacing,
angle or size assumptions are needed. The result is
qualitative in the geometry, with exponential degree
bounds. At the end we give uniform estimates near the
poles of the angular equations on a complex sphere,
including its points at infinity.

Extra sites of strength zero merely delete finitely
many points. They do not affect the classification or
the generic finiteness criterion. If there are no active
fixed sites, every $t!=0$ gives an empty equilibrium set.
In this note we work with the active list only.

#pagebreak()
= Classification

First suppose the fixed sites are *not* all on one
line through the probe. For $s>0$ call the array
paired at $s$ if the whole list partitions into pairs
with
$
   p_j=lambda p_i, quad lambda=frac(s,norm(p_i)^2),
              quad q_j=-sqrt(lambda) q_i .                   quad (2)
$
Thus the sites are paired by inversion in the sphere
$norm(x)^2=s$. There is at most one such $s$, the product
of the smallest and largest fixed site norms.

*Theorem.* In this case the angular set has dimension
at most one except for the entire sphere of (2) when
present. In particular every smooth surface patch of
the angular set lies in that sphere. On the sphere
$a$ has range a nondegenerate closed interval $I$.
Every $t$ in the interior of $I$ gives infinitely many
equilibria. Use $I=emptyset$ if there is no pairing.

For some finite set $E subset RR$ of size at most
$
                        B_n=3 dot 2^(n+1) (3n)^2,             quad (3)
$
every $t in.not E$ gives at most $3n B_n$ equilibria
away from that sphere. Thus outside $E union I$ this
bounds all equilibria. In particular without (2) the
total count is finite for generic $t$, meaning here
outside a finite set.

The criterion concerns finiteness. It does not assert
that all the equilibria at generic values are regular.
The #op addresses isolated zeros on prescribed loci.
For quantitative stability and polynomial counts under
additional hypotheses see the #cj and the #rp.

#pagebreak()
= When the probe is on the line

In the remaining case write $p_i=b_i e$ for a real unit
vector $e$ and distinct nonzero $b_i$. Put
$
 s=norm(x)^2, quad z=e dot x, quad
 D_i=s+b_i^2-2b_i z, \
 A(s,z)=sum_i frac(q_i b_i,D_i^(3/2)), quad
 U(s,z)=sum_i frac(q_i,D_i^(3/2)).
$
The angular set consists of the axis together with all
circles obtained from
$
                       s>z^2, quad A(s,z)=0.                 quad (4)
$
Define the semialgebraic set
$
               I={-s^(3/2) U(s,z) : (s,z) "satisfies" (4)} .
$
Every $t in I$ gives a circle of equilibria. Outside $I$
all equilibria are on the axis and their number is
$O((n+1)^2)$.

*Line criterion.* If all $q_i b_i$ have the same sign,
(4) is empty. If both signs occur, the angular set
has dimension two and $I$ contains a nonempty open
interval. Thus in this case, too, a two-dimensional
angular set is exactly the obstruction to finiteness
for generic $t$.

In (4) each point of the planar parameter set gives
the entire orbit by rotations. Removing finitely many inactive sites
can puncture some of these orbits.

All proofs below are on paper. We first treat the
case without a common line through the probe.

#pagebreak()
= Exceptional radii for angular curves

Use the bilinear dot product over $CC$. Fix a real
$s>0$ and write
$
           x dot x=s, quad L_i=s+norm(p_i)^2-2 p_i dot x .
$
On this sphere $Q_i=L_i$. Take the finite cover of
the open sphere $product_i L_i !=0$ with
$r_i^2=L_i$. Use these roots in $h$. We claim that
the angular set on this cover is finite except possibly
at the following $O((n+1)^3)$ values of $s$.

+ For any pair on a line through zero, write
  $p_i=b_i e$, $p_j=b_j e$ with $e$ a unit vector.
  Include $s=b_i b_j$ if positive.
+ For any three noncollinear fixed sites let $c$ be
  their circumcenter in their affine plane, $R$ their
  circumradius and $u$ either unit normal. Include
  the real positive values among
  $
             (c plus.minus ii R u) dot (c plus.minus ii R u)    quad (5)
  $
  using equal signs in the two factors.

Indeed three simultaneous cone contacts $Q_i=0$ at
a finite point are possible only at $c plus.minus ii R u$.
Subtracting equations first gives the complex line
$c+CC u$, then the square determines the coefficient.
For three distinct collinear sites no finite point
gives three contacts, by the monic quadratic in their
line coordinate.

We use the compact curve principle of the #cc, here
with an additional constant radius. The restriction
to a sphere also gives a scalar potential constant
along any angular curve, with no condition on the
radial force.

#pagebreak()
= Ruling out poles

Fix $s>0$ outside the list on page four. If the angular set on the cover were infinite it would contain an irreducible algebraic curve. On the normalization
of its projective closure, $x$ and the $r_i$ are
meromorphic. The image $x$ varies because the cover
is finite over the open sphere. On the curve $F$ is
parallel to $x$, so
$
       dd V=-F dot dd x=0
$
by $x dot dd x=0$. Thus $V=sum_i q_i/r_i$ is constant.
At any pole of one $1/r_i$ there must consequently be
at least two such poles.

At a finite limit of $x$ there can be only two, by
(5). For two collinear site vectors the equations
$L_i=L_j=0$ give $s=b_i b_j$. Otherwise the angular
columns $x times p_i,x times p_j$ are independent at
this limit. Indeed if $x$ were in the complex span
of the two real vectors, the two linear equations
would determine a real $x$ there. Two distinct sites
cannot both be at squared distance zero from a real
point. The two divergent terms of $h$ therefore cannot
be canceled by the bounded remaining terms.

At a pole of $x$, take its nonzero leading coefficient
$X$ in a local coordinate. It is null by $x dot x=s$.
All labels with $1/r_i$ having a pole satisfy
$p_i dot X=0$ by the affine expression for $L_i$.
The real and imaginary parts of $X$ are orthogonal,
nonzero and of equal length. Hence all these $p_i$
are on a single real line through zero. For two such
labels $e dot x$ has finite limit and again
$s=b_i b_j$, excluded.

Now all $1/r_i$ are holomorphic on the compact
normalization, hence constant. Two independent fixed
site vectors put $x$ on an affine line of real non-null
direction. This line meets the sphere in at most two
points, a contradiction.

#pagebreak()
= Constant radius surfaces

Near a real point off the sites all the square roots
have holomorphic branches. An open angular patch of
the real sphere $norm(x)^2=s$ makes $V$ constant
there by tangential differentiation. Real analyticity
then gives a constant on the sphere minus the sites,
which is connected. No active fixed site can be on
that sphere, since its own term would diverge there.

For $norm(p_i)^2!=s$ the section $L_i=0$ of the complex
sphere is a smooth irreducible conic. In orthonormal
coordinates with one axis along $p_i$ it fixes that
coordinate and gives an equation $u^2+v^2=d$ with
$d!=0$. Two sections agree only if the affine forms
are proportional, since a conic spans its plane.
Comparing coefficients of $L_j=lambda L_i$ gives
$
 p_j=lambda p_i, quad
                   (1-lambda)(s-lambda norm(p_i)^2)=0 .
$
For distinct sites only the ratio in (2) is possible.
In particular each proportionality class has at most
two entries.

The identity for $V$ extends locally to the complex
sphere by holomorphic uniqueness in real coordinates.
A small loop transverse to one of the distinct conics
at a point away from all the others changes precisely
the signs in that class. Transport it to the original
germ by a path avoiding all the conics. Such paths
exist since removing finitely many complex curves
does not disconnect the smooth connected complex
sphere. Subtracting the continued identity shows
that each class sum vanishes individually. For the
positive real roots this forces exactly (2), since
no fixed coefficient is zero.

Conversely each pair in (2) cancels in the potential
on the sphere, giving the whole sphere in the angular
set. Inversion permutes the list and reverses the
order of the norms, proving uniqueness of $s$.

#pagebreak()
= The range and the other components

On the paired sphere take one representative $i$
from each pair, with ratio $lambda_i$ as in (2).
The pair contribution to $F$ there is
$q_i (1-lambda_i^(-1)) x/L_i^(3/2)$, so
$
          a=-s^(3/2) sum_i
                      frac(q_i (1-lambda_i^(-1)),L_i^(3/2)).
$
This is nonconstant by the same single-conic loop
argument, since all displayed coefficients are nonzero
and the representative conics are distinct. The range
is a closed interval of positive length. For every
interior value its level set is infinite, since deleting
finitely many points cannot disconnect a sphere into
the two nonempty open sign regions.

For the other components use all complex variables
$x,r_0,...,r_n$ with
$
 r_i^2=Q_i (x), quad product_(i=0)^n r_i!=0 .
$
On this open algebraic set impose $h=0$. A component
of complex dimension at least two must have constant
$x dot x$. Otherwise its image under this regular
function contains all but finitely many complex
values, with positive-dimensional generic fibers, by
constructibility and the fiber dimension theorem.
This contradicts pages four and five at a generic
positive value, since adding $r_0$ is finite.

If such a component contains a physical point, its
constant value is positive. The inverse image of this
sphere near that point is a smooth complex surface
because each $r_i$ is a holomorphic function of $x$
there. A component of dimension at least two fills
the surface locally, giving an open physical angular
patch and hence (2). This argument also handles
components defined over $CC$ whose real parts might
otherwise have smaller dimension.

#pagebreak()
= Counting exceptional strengths

The remaining components have dimension at most one.
For a degree bound use the three charts $x_j!=0$.
Two entries of $h$ suffice on each chart, since
$x dot h=0$. Multiply them by
$D=product_(i=1)^n r_i^3$ to get polynomials of degree
at most $3n$. Start with the $n+1$ quadrics for the
roots and cut by these two polynomials. The sum of
degrees of components over all three charts is at
most $B_n$ from (3), counting their projective closures.

Indeed at each cut a component contained in the next
hypersurface is retained at its old degree. On every
other component use the degree inequality of Bézout,
then remove repetitions and components outside the
open set. These steps never cost more than multiplying
by the chosen degree bound. One can take closures
after each affine cut.

On the graph use $a=-r_0 x dot F$. Put in $E$ the
real constant values of $a$ on the remaining components,
including the points. There are at most $B_n$ values.
On each nonconstant curve, a given level of $a$ is
cut out by $D(a-t)$ of degree at most $3n$. A final
Bézout bound gives $3n B_n$ points in total for
$t in.not E$, away from the paired sphere. The real
positive lifts are among these points. The same
remaining components show that the angular set away
from the sphere has real dimension at most one.

As a consequence, for a probe on a fixed real interval
of positive length, if the pairing is absent or the
interiors of the interval and $I$ are disjoint, the
count of all equilibria has mean at most $3n B_n$ under
uniform sampling. With overlapping interiors the count
is infinite with positive probability.

#pagebreak()
= Proof of the line criterion

For $p_i=b_i e$ the angular field is $-A(s,z) x times e$,
which gives (4). On the axis the axial field on each
gap is a rational sum of inverse squares with fixed
sign choices. It is nonzero as a rational function by
any active pole. Clearing the squares gives degree at
most $2n$ and there are at most $n+2$ gaps.

Suppose the $q_i b_i$ have both signs. In the open
region $s>z^2$, $A$ takes both signs by approaching
$(b_i^2,b_i)$ from within, since the other summands
stay bounded. Its zero set is infinite because this
open region stays connected after deleting any finite
subset. The zero set has semialgebraic dimension one
by analyticity and the sign change. Lifting the circles
gives dimension two in space.

We check that the map to $t$ in (4) has finite fibers.
Fix $t$ and include the probe in the active list with
$b_0=0$, $q_0=t$ when $t!=0$. In the two variables
$s,z$ each fiber point satisfies
$
                  sum_i frac(q_i,(D_i)^(3/2)) (1,b_i)=0 .    quad (6)
$
If infinitely many points occurred, use an algebraic
curve on the cover by the nonzero square roots. Again
pass to its compact normalization. At any finite point
of $(s,z)$ at most two denominators vanish by the monic
quadratic in $b_i$. At a pole of $s$ or $z$, at most
one $D_i$ stays bounded, since two distinct affine
forms $D_i,D_j$ recover $s,z$ by an invertible map.
Any two columns in (6) are independent, so no inverse
root has a pole. Constancy of the inverse roots fixes
$s,z$ by two of the fixed labels. This contradiction
proves finiteness. The image $I$ is therefore infinite
and semialgebraic, hence contains an open interval.

#pagebreak()
= Quantitative localization on the projective sphere

We give a separate estimate for complex squared radii.
It needs no conic hypothesis. Suppose $L>=log(n+2)$,
$H>=1$, $norm(p_i)<=2$, and assume all site distances
between distinct sites and all triangle double areas,
including those involving zero, are at least $e^(-L)$.
Keep the real sites and allow complex $abs(q_i)<=1$.

Take $s in CC$ with $e^(-L)<=abs(s)<=e^L$.
Require separation by at least $e^(-H)$ from

+ all $norm(p_i)^2$ and all complex values in (5),
+ for each fixed pair $i,j$, the two roots with
  multiplicity of
  $
                       Y(s) dot Y(s)-s=0 ,                    quad (7)
  $
  where $Y(s)$ lies in the complex span of $p_i,p_j$
  and solves $2 p_l dot Y(s)=s+norm(p_l)^2$, $l=i,j$.

The pair requirement can be dropped for positive real
$s$. We also explain stability on a complex disk about
each such real start. The total list has size $O((n+1)^3)$.

Write
$
 X dot X=s tau^2, quad norm((X,tau))=1, \
 G_i=(s+norm(p_i)^2) tau-2 p_i dot X, quad C_i=X times p_i .
$
The normalization selects homogeneous representatives.
It is not an additional holomorphic equation. For
$tau!=0$, $x=X/tau$ gives $Q_i=G_i/tau$ and
$
                 h=-sqrt(tau) sum_i frac(q_i C_i,G_i^(3/2))   quad (8)
$
with coherent choices of roots. The sum in (8) has
a norm independent of the unit phase of the representative
when the roots are transported together.

#pagebreak()
= One and two near contacts

*Localization lemma.* There is an absolute $C$ such that
for $delta=exp(-C(L+H))$ the list
$
                       J={i:abs(G_i)<=delta}
$
has at most two entries. The columns $C_i$, $i in J$,
have least singular value at least $delta$ when the
list is nonempty. Moreover the rows
$
              (2X,-2s tau), quad (-2p_i,s+norm(p_i)^2)
                                      quad (i in J)           quad (9)
$
are quantitatively independent with the same lower bound
after increasing $C$. Thus the near contacts are transverse
on the projective sphere, also at infinity.

In particular, if all $G_i!=0$ and the norm of the sum
in (8) is at most one, then
$
          max_i frac(abs(q_i),abs(G_i)^(3/2))
                                    <=exp(C'(L+H)) .          quad (10)
$
Indeed the other terms cost at most $2n delta^(-3/2)$
in total, and one can invert on the indicated columns.
This bound allows arbitrarily small charges. The smallness
test concerns the homogeneous sum itself. The prefactor
in (8) degenerates at infinity.

For the proof use changing bounds $P=exp(C_0 L)$ with
absolute $C_0$ and take $C$ large after these bounds.
The sphere equation and normalization give $norm(X)>=1/P$.
The linear maps taking a vector in the span of a pair to
its two dot products have inverse norms at most $P$ by
the triangle bounds. The same holds for any two site
differences from a common site. All these estimates
use the complexification of real orthonormal coordinates.

#pagebreak()
= Excluding tangency

With $abs(G_i)<=delta$ suppose
$norm(X times p_i)<=sqrt(delta)$. Then $X$ is within
$P sqrt(delta)$ of
$frac(tau (s+norm(p_i)^2) p_i,2 norm(p_i)^2)$ by projection
and the equation for $G_i$. Hence $abs(tau)>=1/P$.
The sphere equation gives
$
                   abs(s-norm(p_i)^2)^2<=P sqrt(delta),
$
contradicting separation.

For two near contacts suppose instead
$abs(det(X,p_i,p_j))<=sqrt(delta)$. Then
$X=tau Y(s)+O(P sqrt(delta))$, by the pair estimate.
Again $abs(tau)>=1/P$, and
$
                abs(Y(s) dot Y(s)-s)<=P sqrt(delta).          quad (11)
$
Write $Y(s)=Y_0+s Y_1$ with real vectors. The leading
coefficient of the quadratic on the left before taking
modulus is $norm(Y_1)^2>=1/16$, since $2p_i dot Y_1=1$.
Thus (7) and separation contradict (11).

For positive real $s$ the defining equations instead give
$
 Y(s) dot Y(s)-s=norm(Y(s)-p_i)^2
     =norm(Y(s)-p_j)^2>=frac(norm(p_i-p_j)^2,4),
$
without any additional radius test. This also gives a
lower bound $1/P$ on a complex disk of radius $1/P$
about that real value, by the coefficient bounds.

The wedge of the two angular columns has norm
$norm(X) abs(det(X,p_i,p_j))$ by the vector triple
product. The three spatial columns of (9) have a
determinant of modulus $8 abs(det(X,p_i,p_j))$ in the
pair case. The single case uses the spatial wedge.
The resulting singular value bounds are at least
$sqrt(delta)/P>=delta$, as asserted.

#pagebreak()
= Excluding three near contacts

Suppose three $abs(G_i)<=delta$. Write $c,R,u$ as in
(5) for their triangle. The triangle lower bound gives
$norm(c),R<=P$ by solving the linear equations in its
affine plane. Subtract the three forms in pairs. By
the difference vector estimate of page eleven,
$
                X=tau c+b u+O(P delta), quad abs(b)<=P.
$
For any one of the three sites,
$
             (X-tau p_i) dot (X-tau p_i)=tau G_i .
$
Since $c-p_i$ is perpendicular to $u$ and has norm
$R$, this gives $abs(b^2+tau^2 R^2)<=P delta$.
One of the two factors has modulus at most
$P sqrt(delta)$. Hence
$
          X=tau (c plus.minus ii R u)+O(P sqrt(delta)).
$
Normalization gives $abs(tau)>=1/P$, and the sphere
equation puts $s$ within $P sqrt(delta)$ of (5).
This contradicts the triple separation and proves
the lemma.

For a positive real squared radius with the single and
triple separations, the same conclusions thus hold for
all complex squared radii in a disk of radius
$exp(-C_1 (L+H))$ about it. Use the pair lower bound
on page twelve, keep at least half the other separations
and enlarge the absolute constants for the modulus bounds.

The lemma locates possible poles and treats tangencies.
It does not give a polynomial bound on the logarithmic
precision at which a small angular sublevel must become
one-dimensional in general. In particular the exact
compact curve argument does not estimate continuation
from just one local patch.

#pagebreak()
= Setting one strong form to one

Keep the radius and geometry hypotheses of page ten.
Suppose $0<abs(q_i)<=1$ at every fixed site and
$abs(q_j)>=e^(-L)$ for one label. Drop unit normalization
and take the affine chart and cover
$
  X dot X=s tau^2, quad G_j=1,
        quad w_i^2=G_i!=0, quad w_j=1, \
  K=sum_i frac(q_i C_i,w_i^3).
$
This includes $tau=0$. For $norm(K)<=1$ we have
$
 norm((X,tau))+max_i (abs(G_i)+frac(abs(q_i),abs(w_i)^3))
                                    <=exp(C(L+H)).             quad (12)
$
Consequently the preimage of the closed unit ball is
compact for the fixed nonzero strengths. Every fiber
there is finite, since a compact analytic subset of
affine space is finite.

To check the scaling let $N=norm((X,tau))$. At the unit
representative the forms become $G_i/N$, the columns
$C_i/N$, the roots $w_i/sqrt(N)$ and the sum $sqrt(N) K$.
The proof of (10) with this last norm in place of one
gives
$
        N^(3/2) max_i frac(abs(q_i),abs(w_i)^3)
                 <=exp(C(L+H)) (1+sqrt(N) norm(K)).
$
Using $w_j=1$ bounds $N$ from above. Also $N>=exp(-C L)$
since $G_j=1$. This proves (12). For fixed nonzero
strengths (12) separates every root from zero and gives
the claimed compactness. The same proof works with
$1+norm(K)$ bounded by $exp(C_2(L+H))$, allowing the
constant to depend on $C_2$.

The separation of each individual root from zero in this
compactness statement can depend on its own strength.
Only the weighted bound (12) is uniform in those sizes.
