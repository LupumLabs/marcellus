#set document(title: "Contact multiplicities on the radical cover of the Coulomb quadric")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = math.bb("P")
#let mu = math.op("mult")
#let quadric = math.cal("Q")
#let surf = link("maxwell-contact-surface.typ")[the contact interpolation note]
#let inc = link("maxwell-resonant-incidence.typ")[the resonance incidence bound]
#let curves = link("maxwell-contact-curves.typ")[the equilibrium curve argument]
#let duality = link("https://stacks.math.columbia.edu/tag/0AX4")[Stacks, Tag 0AX4]
#let stacks = link("https://stacks.math.columbia.edu/tag/0AZU")[Stacks, §43.15]
#let koll = link("https://web.math.princeton.edu/~kollar/book/chap2.pdf#page=49")[Kollár, Theorem 95]

= Contact multiplicities on the radical cover

How many prescribed contacts of the complex distance functions
can a curve or surface meet when the square roots are included
as coordinates? We work over $CC$ throughout.

Take $n>=5$ distinct real sites in $RR^3$, no three collinear
and no five concyclic. Let $T$ be a finite set of points where at
least three of the bilinear squared distances vanish. A fourth
distance can be zero, arbitrarily small, or unrestricted.
Suppose a nonzero polynomial of integer degree $b>=1$ in the three
position coordinates vanishes on $T$. Mark any $N>=1$ distinct
projective lifts of these points, keeping any choices of signs.

*Theorem.* On any irreducible closed subvariety $Y$ of positive
dimension $m$ in the projective radical cover, the sum of
multiplicities at the marked points is at most
$
       C_m (b + log (2+N))^m deg_L Y . quad (1)
$
Here $L$ is the hyperplane class from the quadric of positions.
The constants are absolute. This includes varieties contained
in distance divisors and curves with many branches over one
position.

For the lists in #surf, the right hand side is
$o(n^m) deg_L Y$ whenever $log N=o(n)$. The logarithm can refer to
the number of marked lifts *across all centers*. No hypothesis
on coherence among the marked signs is required.

This is a paper proof. We give a consequence for interpolation
at the end and distinguish it from the norm bounds that would be
needed in a counting argument.

#pagebreak()
= The radical cover

Use the threefold and linear forms
$
  quadric &= { [h:y:w] in pp^4 : h w=y dot y }, \
  g_(i)(Z) &= w-2 p_i dot y + h norm(p_i)^2 .
$
At $Z=(1,x,x dot x)$, $g_i$ is the squared distance to $p_i$.
Write $H_i=quadric ∩ {g_i=0}$. These are distinct irreducible
quadric cones. At infinity a common zero of three would give
$y dot y=0$ with $y!=0$ orthogonal to two independent real
differences, which is impossible. At a finite point three vanishing
labels put $x$ at one of the two contact centers
$
         x_0=c plus.minus upright(i) R u
$
of the corresponding triangle, with circumcenter $c$, radius
$R$ and unit normal $u$. All vanishing labels lie on this same
circle. The three $g_i$ in this chart are local coordinates,
since the three vectors $x_0-p_i$ are independent. In particular
there are at most four vanishing labels at each center.

The $g_i$ have no common zero. Define $X$ by the fiber product
in $quadric times pp^(n-1)$ given by
$
            [r_1^2:...:r_n^2]=[g_(1)(Z):...:g_(n)(Z)] .
$
Write $pi:X arrow.r quadric$ and $L=pi^* cal(O)_(quadric)(1)$.
Then $pi$ is finite flat, as seen by fixing $r_o=1$ on
$g_o!=0$ and adjoining square roots of all $g_i/g_o$, $i!=o$.
On the generic fiber the square classes are independent by
their orders along the $H_i$. Thus $X$ is integral of degree
$2^(n-1)$ over $quadric$. In particular $L$ is ample.
It is twice the class from the radical coordinates. For an
$m$-dimensional $Y$ the notation $deg_L Y$ means $L^m dot Y$.

#pagebreak()
= Multiplicities under finite maps and cuts

Write $S=pi Y$, $H=[CC(Y):CC(S)]$, $d=deg S$, so
$deg_L Y=H d$. Use Hilbert–Samuel multiplicities at closed
points, set to zero off the variety. We need
$
         sum_(P in Y, pi P=z) mu_P Y <= H mu_z S . quad (2)
$
In a sum indexed by a fiber we mean all its distinct points.
The same assertion holds for any finite surjection of integral
complex varieties. Indeed the finite algebra over the local
ring of $z$ has generic rank $H$. Its multiplicity for the
maximal ideal downstairs is $H mu_z S$ by additivity in top
dimension. This multiplicity splits over the points upstairs,
by taking lengths modulo powers of the extended ideal. At each
point the extended ideal lies in the maximal ideal, so its
multiplicity dominates the ordinary one. See #stacks for the
additivity and associativity formulas.

For a proper hypersurface cut through a point, the multiplicity
of the resulting cycle there dominates that of the original
variety. In a local ring $A$ with maximal ideal $frak(m)$,
multiplication by a nonzero local equation $f in frak(m)$
maps $A/frak(m)^(j-1)$ to $A/frak(m)^j$. The difference of
the two lengths, target minus source, bounds the length of
$A/(f,frak(m)^j)$ from below. Comparing leading terms of the
Hilbert polynomials proves the assertion, using associativity
to pass to the cycle.

We use this for hyperplanes and their pullbacks. Degrees of
cycles include their component multiplicities. In particular
$mu_z S<=d$ by successive general hyperplane cuts through $z$.

#pagebreak()
= The signs on one component

Let $J$ consist of the labels vanishing identically on $S$.
Then $abs(J)<=2$, since three hyperplanes $H_i$ have finite
intersection. Choose $o in.not J$. On the generic fiber of
$Y arrow.r S$ the ratios $r_i/r_o$, $i in.not J$, generate a
multiquadratic extension. Its Galois group $G$ has order $H$,
a power of two. It acts by changing signs modulo a simultaneous
change on all the surviving labels. Each such change preserves
$Y$, by taking closures from the generic point.

At a mark, at most four additional labels vanish. The stabilizer
in $G$ has size at most $16$, since every sign on a nonvanishing
label must be the same for a point to be fixed. Thus (2) bounds
an individual multiplicity on $Y$ by $16 mu_z S$. In proving
(1) we can suppose
$
                        H <= 16 N . quad (3)
$
Otherwise the sum is at most $16 N d<=H d$, as required.

For later use, over the generic point of any irreducible base
variety $S$ in the quadric, the same construction gives degree
$2^r$, where $r$ is the rank over $bb(F)_2$ of the nonzero
ratios $g_i/g_o$ modulo squares in $CC(S)$. This assertion
concerns any one component dominating $S$. To recall the
elementary argument, adjoining square roots of independent
classes doubles the degree for each class. In the field
already constructed, the products of distinct generators form
a basis of distinct sign characters. A square root of an
element downstairs must transform by a character, hence must
be a scalar multiple of a basis product.

#pagebreak()
= Which contact branches can be unramified?

First let $Y$ be a curve. Write $C=pi Y$ for its projected
curve, of degree $d$. Define
$
       B=b+ceil(log_2 (2+N)), quad
       M=sum_("marked" P) mu_P Y .
$
We will prove $M<=1000 B H d$. Suppose to the contrary that
the inequality fails. Thus (3) holds.

For a label $i in.not J$, the sum of the marked multiplicities
above $H_i$ is at most $H d$, by a proper cut. We may discard all
marks above any $l$ such hyperplanes at cost at most $l H d$.

On the normalization of $C$ at a branch over a marked center,
record the parities of the orders of the $g_i$ in the affine
chart for $i in.not J$. The corresponding vector of signs
modulo simultaneous reversal belongs to $G$. Indeed continuation
around the branch changes the square roots of the ratios by
exactly these relative signs. Start on the punctured branch
where the cover component is unramified. Equivalently, every
square relation among the ratios gives a zero parity sum by
its valuation, which characterizes the Galois sign group.

Choose a basis of the span of these parity vectors from among
the vectors themselves. Each has a representative supported on
at most four labels. Take the union $U$ of those supports, so
$abs(U)<=4 log_2 H$. Discard the marks above those hyperplanes.
At any remaining center every branch has all orders even,
provided $n>4 log_2 H+6$. Indeed the representative supported
on $U$ cannot be complementary to a vector supported on at most
four of the $n-abs(J)$ labels. The size condition is automatic
here. All marks are above one of at most $n$ hyperplanes with
$i in.not J$, so $M<=n H d$ and hence $n>1000 B$.

#pagebreak()
= A surface through the projected curve

Since $M>b H d$, the affine interpolating polynomial in the
theorem must vanish on $C$. Otherwise homogenize with $h$ and
pull back for a proper cut. Choose a nonzero polynomial $f$
in three variables of least total degree vanishing on the
affine curve, of degree at most $b$. This polynomial is
irreducible and at least one first derivative does not vanish
identically on $C$, by minimality in characteristic zero.

Let $S$ now denote the closure on $quadric$ of the affine
surface $f=0$. Then $S$ is an integral complete intersection
of the quadric and a hypersurface of degree $e<=b$. To see
this, homogenize $f$ using $h$ and remove all factors $h$
in the coordinate ring of the quadric. The element $h$ is
prime since $y dot y$ is an irreducible quadratic form in three
variables. The remaining equation defines the reduced affine
surface and contains no component at infinity. A hypersurface
on the smooth quadric has no embedded components.

Discard the marks with centers singular on $S$. They cost
at most $b H d$ by cutting with the chosen derivative after
homogenization. There are now more than $900 B H d$ marked
multiplicities left. In particular the smooth locus of $S$
meets the projected curve densely.

We also have $abs(J)<=1$. Otherwise $C$ is locally the smooth
coordinate curve cut out by two of the three $g_i$ at each
remaining center. The third is a parameter of order one,
contrary to the parity conclusion on the preceding page.

#pagebreak()
= Many square classes on this surface

At every remaining center at least two of its three local
coordinates $g_i$ have nonzero differential on $S$. Choose
one with $i in.not J$. It cuts a reduced divisor locally at
the center on $S$. Choose the irreducible component through
the point. It defines a valuation in $CC(S)$, since $S$ is
smooth at its generic point. The corresponding $g_i$ has
order one there in the affine trivialization.

Let $I$ be the set of chosen labels. Since the cut cost per
label is $H d$, we have $abs(I)>900 B$. The matrix of orders
modulo two of the functions $g_i$, $i in I$, along these
chosen prime divisors has no zero column. Every row has at
most two nonzero entries, since a curve cannot be contained
in three of the $H_i$. A basis of rows must meet every
column, so the rank is at least $abs(I)/2$. Replacing all
$g_i$ by the products $g_i g_o$ costs at most one in rank
since a single column vector is added to every column.

Put $k=4 B$. Choose $k$ labels in $I$ such that the $g_i g_o$
are independent modulo squares in $CC(S)$. In particular none
is $o$. Discard all remaining marks above these $k$ hyperplanes
and $H_o$. Denote the surviving set by $E$. It satisfies
$
             sum_(P in E) mu_P Y > 800 B H d . quad (4)
$
The point of using only a few classes is that we can keep the
surface smooth above these centers. On the curve the degree
of the new extension will be at most $H$, even though on the
surface it is $2^k$.

#pagebreak()
= A partial cover with two different degrees

Construct $Sigma$ over $S$ by adjoining one projective coordinate
$u_i$ per chosen label, with the equations
$
                            u_i^2=g_i g_o .
$
Here the five old coordinates and the $k$ new ones all have
degree one. This is an integral complete intersection surface
in $pp^(4+k)$, with degree and dualizing sheaf
$
    A = 2 e dot 2^k , quad
    omega_Sigma = cal(O)_Sigma (e+k-3). quad (5)
$
Indeed the map is finite flat on the standard coordinate charts
by the monic equations, and the generic algebra is a field by
the square classes. Formula (5) follows from complete
intersection adjunction. The cover is étale over the smooth
centers retained in (4).

On $X$ the products $r_i r_o$ are sections of $L$ in the common
scaling where $r_j^2=g_j$. In coordinates with $g_l!=0$ write
them as $g_l r_i r_o/r_l^2$, independently of this choice.
Using the selected products maps $Y$ finitely onto an integral
curve $C'$ in $Sigma$. Call its degree over $C$ by the letter
$a$. Then $a$ divides $H$ and
$
                         D=deg C'=a d .
$
In fact all these maps are over the quadric, and the hyperplane
bundle on $Sigma$ comes from the quadric. The generic degree
of $Y arrow.r C'$ is $H/a$.

Let $E'$ be the set of distinct images of $E$ on $C'$. For
$z in E'$ put $m_z=mu_z C'$. Using (2) on this last finite map
gives
$
             W=sum_(z in E') m_z > 800 B D . quad (6)
$
In particular we do not bound the number of points lying
over a singular point of $C$ by the generic degree.

#pagebreak()
= An adjunction estimate with marked points

We record the surface estimate used here. Let $Sigma$ be an
integral complex projective surface of degree $A$ whose
dualizing sheaf is $cal(O)_Sigma(c)$, with $Sigma$ Gorenstein.
Let $C'$ be an integral curve of degree $D$ meeting the smooth
locus, and mark any finite set $E'$ of points on $C'$ smooth on
the *surface*. With notation as above and $g$ the geometric
genus of $C'$, we have
$
  2g-2+sum_(z in E') m_(z)(m_z-1) <= D^2/A + c D . quad (7)
$
The surface may be singular or nonnormal away from the marks.

Take a minimal resolution $rho:tilde(Sigma) arrow.r Sigma$ of the
normalization, composed with normalization, and let $L'$ be
the pulled-back hyperplane class. We use the usual resolution
of projective surfaces, contracting exceptional smooth rational
curves of self-intersection $-1$ until none remain. Write
$
 K_(tilde(Sigma))=rho^* K_Sigma - T + sum_i b_i E_i ,
$
where $E_i$ are the contracted curves, and $T$ has no contracted
components. Then $T$ is effective and supported over the singular
locus. Indeed at generic points of curves on the normalization
the canonical module there, pushed down to the original surface,
is the homomorphism module from the normalization algebra to the
original canonical module, by finite duality (#duality). With
a local generator of the original invertible module, these
homomorphisms are multiplication by rational functions taking
the normalization algebra into the original ring. Evaluating on
one shows these multipliers are regular downstairs, hence on the
normalization. This gives the sign of $T$ and is equality over
the smooth locus.

#pagebreak()
= The sign of the exceptional part

Every contracted curve has negative self-intersection. In fact
the intersection matrix of the $E_i$ is negative definite
by #koll, applied locally over the images. By adjunction
$K_(tilde(Sigma)) dot E_i>=0$. The only way it could be negative
is arithmetic genus zero with self-intersection $-1$, excluded
by minimality. Thus $sum_i b_i E_i$ has nonnegative intersection
with each $E_j$, since $T dot E_j>=0$.

All the $b_i$ are nonpositive. Otherwise the positive part
of this exceptional sum has negative square and nonnegative
intersection with the absolute value of its negative part,
so has strictly negative intersection with the full sum.
This contradicts the preceding paragraph.

For the strict transform $C''$ it follows that
$K_(tilde(Sigma)) dot C''<= c D$ since the curve is not supported
over the singular locus. The Hodge index theorem with
$L'^2=A$ gives $(C'')^2<=D^2/A$. Blow up the marked points
on this smooth model. At a blowup with multiplicity $m_z$,
the square of the strict transform decreases by $m_z^2$
while its intersection with the canonical class increases by
$m_z$. Adjunction and the lower bound of arithmetic genus by
geometric genus prove (7).

In applying (7) it would be insufficient to count only smooth
branches over distinct projected centers. The quadratic term
on the left pays for many branches arriving together even at
a *single* point in the partial cover. We will combine this
term with ramification at the points where $m_z=1$.

#pagebreak()
= Closing the curve estimate

Apply (7) with $c=e+k-3<=5B$. On the normalization of $C'$ take
the function to $pp^1$ given by a general pencil of hyperplanes
of the original quadric. Its degree is $D$, since the axis of
a general pencil misses $C$ and the map to $C$ has degree $a$.
Every point $z in E'$ with $m_z=1$ contributes at least one
to ramification. Indeed the branch projects to a branch of
$C$ where all three local coordinates $g_i$ of the quadric
either vanish identically or have even positive order.
Pullback to the new normalization preserves order at least
two. Thus the differential of the projection vanishes.

Riemann–Hurwitz bounds the number of these points by
$2g-2+2D$. For all other points use $m_z^2<=2m_(z)(m_z-1)$.
With (7), $g>=0$ and $D>=1$ this gives
$
  sum_(z in E') m_z^2
    &<= 2(D^2/A+5 B D) - (2g-2) + 2D \
    &<= 2D^2/A + 14 B D . quad (8)
$
The left side is at least $W$ and at least $W^2/N$. Since
$A>=2^k>=N$, (6) gives
$
      2D^2/A <= 2 W^2 / ((800 B)^2 N),
      quad 14 B D < 14 W/800 .
$
The two terms together are strictly smaller than the left
side of (8), a contradiction.

This proves the claimed bound $M<=1000 B H d$ with all
multiplicities. The use of the square classes only on the
auxiliary surface is important. They do not have to be
independent in the function field of the curve.

#pagebreak()
= The surface estimate

Now let $Y$ be a surface, again writing $S=pi Y$, and suppose
(3). A proper cut of $Y$ by the pullback of a degree $l$
hypersurface through some marks costs at most
$
                         1000 B l deg_L Y
$
in the sum of multiplicities at those marks. Indeed apply the
curve estimate to every component, with its multiplicity in
the cut. If the original interpolating polynomial cuts properly,
this proves the desired estimate. If there are no marks there is nothing to prove.
We can therefore suppose $S$ lies in that zero set and meets
the affine chart. In particular its affine equation has degree at most
$b$ by irreducibility. A nonzero first derivative gives a
proper cut through the centers singular on $S$.

It remains to cover the smooth marked centers. Use the same
notation $J,o$ as for a general variety. In this case $abs(J)<=1$.
For each smooth marked center choose a label $i in.not J$
with nonzero differential on $S$, using again the three
coordinate functions. As on page seven the rank of the products
$g_i g_o$ modulo squares in $CC(S)$ is at least half the
number of chosen labels minus one. On this surface the rank is
at most $log_2 H$, since these products give the same square
classes as the ratios defining the generic cover. Thus at most
$2+2 log_2 H$ proper hyperplane cuts suffice for these marks.
Together with the derivative cut and (3) this proves a bound
of $O(B^2 deg_L Y)$.

Finally for dimension three the projection is the whole
quadric. The affine interpolant gives a proper cut, and applying
the surface estimate to all components proves (1).

#pagebreak()
= Specialization to near resonance

For a finite set $T$ as in the theorem one may always take
$b=O(1+abs(T)^(1/3))$ by counting monomials in three variables.
If all centers lie on a known plane or sphere one can instead
take $b<=2$.

Apply this to the centers in #surf, page two, with the stated
polynomial margins there. Include both centers of each listed
near-resonant quartet. We have
$
                  abs(T) = O(n^(3-epsilon))
$
by #inc, with an absolute $epsilon>0$. Only the first three
squared distances have to be zero at a center. For the fourth
one uses its actual square roots there, including both signs
if it is nonzero. For any choice of $N<=exp(C n^gamma)$ lifts
with $gamma<1$ and $C$ fixed, (1) gives
$
 sum_("marked" P) mu_P Y
          <= O_(C)(n^(m lambda)) deg_L Y ,
   quad lambda=max(1-epsilon/3,gamma)<1 . quad (9)
$
In particular marking a set of exterior sign tuples on each
radial disk and including all internal choices is permitted
within this budget. A tuple and its global negative can give
the same projective lift. Such points are marked only once.
The conclusion is about the original contact centers, with
no assumption that the lift solves the field equations there.

If centers move after marking, (1) still applies to any new
list satisfying the hypotheses, with its own $b$ and $N$.
It gives no continuity assertion for interpolation constants
under a motion of the centers or labels.

#pagebreak()
= An asymptotic interpolation consequence

Here is the content of the curve estimate for linear systems.
Blow up the ideal of the reduced set of marked points of $X$, writing
$rho:W arrow.r X$ and $E$ for the exceptional Cartier divisor,
so that the pulled-back ideal is $cal(O)_W(-E)$. Then
$
                      1000 B rho^* L - E
$
is nef. Indeed for a curve not contracted by $rho$, the
intersection with $E$ is the sum of the multiplicities of its
image curve at the marks. On the normalization of the curve
each branch contributes the minimum order among generators
of the maximal ideal. Their sum at each point is the ordinary
multiplicity, by the same length computation as (2) for the
normalization, this time using the extended ideal. On contracted
curves $-E$ is relatively ample.

Consequently for any integer $l>1000 B$ the divisor
$l rho^* L-E$ is ample. This follows by writing it as a
positive rational combination of the displayed nef divisor
and $l' rho^*L-E$ for sufficiently large $l'$, which is
ample by relative ampleness. For all sufficiently large
integers $j$, sections of $j l L$ vanishing to order $j$ at
the marks therefore have no further base points. Indeed high
powers upstairs are globally generated, and the pushforward
of $cal(O)_W(-j E)$ is the $j$th power of the ideal for all
large $j$ by the projective construction of the blowup.

Thus for small lists the asymptotic degree per unit order is
sublinear in $n$, including at the marked points of a singular
cover. This does not bound the first useful $j$ or the cost
of normalizing a section at a prescribed real lift. For a
subharmonic sign test one would also need control on other
sheets and at the unmarked lifts. No bound for the number of
physical equilibria follows here from nefness alone.
