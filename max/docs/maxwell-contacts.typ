#set document(title: "A contact obstruction to bounded Coulomb multipliers")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let ann = "maxwell-annulus.typ"
#let surv = "maxwell-survival.typ"
#let proj = math.bb("P")

= A contact obstruction to bounded multipliers

The sign averaging of #link(ann)[the annulus argument] exploits
a holomorphic multiplier that is large on the positive lifts of
physical roots. Its bound there uses quantitative independence of
the site columns. How far could a different multiplier remove
that assumption?

Here is a limitation valid in *every degree*. For each $n>=21$
we construct distinct real sites of full affine span in $RR^3$.
Write
$
 z=(1,x,x dot x), quad g_i=(x-p_i) dot (x-p_i)
$
with the bilinear dot product on $CC^3$. On the complex lifts
$
 r_i^2=g_i!=0, quad sum_i a_i (x-p_i)/r_i^3=0 quad (1)
$
allow arbitrary signs for the square roots. The complex strengths
vary over any fixed open product annulus
$
         1/R<abs(a_i)<R, quad R>1.
$
One may omit a proper algebraic subset of strength space and
consider only simple solutions.

*Theorem.* Take a polynomial $P(z,r)$ homogeneous of weighted
degree $d$, giving weight two to each coordinate of $z$ and one
to each $r_i$. For nonnegative integers $m_i$ with
$d<=sum_i m_i$, suppose
$
              frac(P(z,r),product_i r_i^(m_i)) quad (2)
$
is bounded on those solutions. Then (2) is constant on *all*
lifts off the distance quadrics, and is zero if the degree
inequality is strict. The coefficients of $P$ can depend on the
sites. They must stay fixed as the strengths vary.

#pagebreak()
= How to read the obstruction

This rules out bounded homogeneous quotients with poles only on
the distance divisors as a source of sign contrast on these
arrays. It includes sums of such expressions of the same weight
by clearing a common denominator. The argument first treats
forms in $z$ alone, then separates sign characters before squaring.
The exponent vector can be arbitrarily unbalanced.

For example, the multiplier $product_(i=1)^(n-1)(1+r_i/r_(i+1))$
has degree zero after division. On the examples below it must be
unbounded on every such family of complex strength annuli, in
every ordering. Indeed over a typical real $x$ away from all
sites its value at all positive distances exceeds its absolute
value with just the first distance sign reversed.

A final argument deals with nearby arrays and fixed degree bounds.
It permits the coefficients to change with the array. It does
not give a uniform obstruction for degrees tending to infinity
as the array changes.

The theorem concerns a particular class of tests. It allows no
dependence in the numerator on the varying strengths. It puts
no restriction on less algebraic subharmonic functions, such as
the local cutoffs in #link(surv)[the sign-group argument].
It does not show large physical equilibrium counts for these sites.

We use projective coordinates $(h,y,w)$ on $proj^4$ over $CC$.
The basic quadric and its tangent sections are
$
 Q={h w=y dot y}, quad
 g_i=w-2 p_i dot y+norm(p_i)^2 h, quad
 H_i=Q ∩ {g_i=0}.
$
The point above $p_i$ is $P_i=(1,p_i,norm(p_i)^2)$. The affine
chart $h=1$ is the original $z$. A *contact* of several sites
means a point on all their sections. Only ordinary polynomial
division and orders of vanishing on smooth charts of $Q$ are
needed for the interpolation argument.

#pagebreak()
= An ellipse and its inverse

Fix positive $a!=b$ and let $j$ run over $ZZ/n ZZ$.
In the plane of height zero put
$
 y_j=(a cos(2 pi j/n), b sin(2 pi j/n), 0).
$
No three points are collinear. Four distinct points are concyclic
precisely when their indices sum to zero modulo $n$, and no five
are concyclic. Indeed substitute $zeta=exp(i theta)$,
$
 (X,Y)=(a(zeta+zeta^(-1))/2, b(zeta-zeta^(-1))/(2i))
$
in the circle equation $X^2+Y^2+u X+v Y+w=0$ and multiply by
$zeta^2$. The leading and constant coefficients of this quartic
are both $(a^2-b^2)/4$. Its roots multiply to one. Applying this
to the circle through any three of the points proves both
directions, including the possibility of a repeated fourth root.

Use the full-span array
$
          p_j=(y_j-e_3)/norm(y_j-e_3)^2, quad e_3=(0,0,1).
$
It lies on the sphere $norm(p)^2+p dot e_3=0$ and has no three
collinear points. Substituting $p=(y-e_3)/norm(y-e_3)^2$ in the
equation of a plane $v dot p=c$ gives
$
   v_1 X + v_2 Y - v_3=c(X^2+Y^2+1).
$
Thus any plane through three image points comes from a circle in
the original plane, and conversely. The plane cuts the sphere
in a circle. Concyclic quadruples are consequently unchanged.
No five images lie in one plane, so the sites affinely span
$RR^3$.

For fixed distinct $i,j$, take a third index $k$. Its partner
$l=-i-j-k$ fails to be distinct from the triple for at most four
choices of $k$ since $l=i,j$ each costs one and $l=k$ costs
at most two.

#pagebreak()
= Contact counts on a conic

The bilinear form
$
 B((h,y,w),(h',y',w'))=h w'+w h'-2 y dot y'
$
is nondegenerate, $Q$ is its null quadric, and $g_i=B(dot,P_i)$.
The real span of any two $P_i,P_j$ is nondegenerate since their
pairing is the squared site separation. Any three are independent
since their three-by-three Gram matrix has nonzero determinant,
twice the product of its three off-diagonal entries.

It follows that $C_(i j)=H_i ∩ H_j$ is a smooth plane
conic. Each triple of distinct sites has just two contacts,
one conjugate pair. To see this explicitly, let $c$ and $r>0$
be the circle center and radius in their common plane and let
$e$ be a real unit normal to it. Both points
$
                     x_0=c plus.minus i r e
$
have zero squared distance to all three sites. There are no
further contacts. The orthogonal complement of the three lifts
is nondegenerate of dimension two, with exactly two null lines
over $CC$. A real fourth site has zero squared distance to $x_0$
precisely if it lies on that same circle, by real and imaginary
parts.

Fix $i,j$ and let $K$ be the indices $k$ giving a quadruple as
on page three. Then $t=abs(K)>=n-6$. The partners partition $K$
into pairs, each giving two points on $C_(i j)$. These give
exactly $t$ distinct contacts on the conic, since no circle
contains five sites. At each of those points we prescribe a
multiplicity
$
                      m_i+m_j+m_k+m_l. quad (3)
$
For the next two pages the $m_i$ are ordinary nonnegative integer
multiplicities. We will justify these conditions from actual
solutions of (1) afterward.

#pagebreak()
= Normal coefficients of a form

*Interpolation lemma.* Put $mu=sum_i m_i$. Suppose a homogeneous
form $P$ of ordinary degree $d<=mu$ on $Q$ vanishes to at least
the order (3) at both contacts of every listed quadruple. Then it
is zero or a nonzero scalar times $product_i g_i^(m_i)$.
In the latter case $d=mu$.

Assume $P!=0$. Fix distinct $i,j$. With $u=g_i,v=g_j$ one can
choose three other linear coordinates $s,t',w$ on the ambient
five-space so that the quadric equation becomes
$
                 w^2=s t'+c u v
$
for some constant $c$. Indeed split off the nondegenerate span
of the two null columns and put the remaining nondegenerate
ternary form in standard coordinates over $CC$.

Divide by the monic equation in $w$. The unique remainder has
degree at most one in $w$ and can be written
$
               sum_(a,b) u^a v^b P_(a b)(s,t',w).
$
Let $j_0$ be the least $a+b$ with nonzero coefficient. At that
order a nonzero coefficient restricts to a nonzero binary form
of degree $2(d-j_0)$ on the conic via
$
             (s,t',w)=(xi^2,eta^2,xi eta).
$
The terms with and without $w$ have opposite parity in $xi$.

At a contact of order at least $M$, the binary form vanishes
to order at least $M-j_0$. On $s=1$ substitute
$t'=w^2-c u v$. The coefficients of order $j_0$ in $(u,v)$
are precisely the restrictions to the conic, and in the local
coordinates $(u,v,w)$ they must vanish to that order in
$w-w_0$. The chart $t'=1$ gives the same conclusion at the
remaining point.

#pagebreak()
= Forcing a tangent section

Suppose $mu>0$ and choose $i$ with $m_i=m_(star) = max_l m_l$.
For each other $j$, apply the preceding calculation on
$C_(i j)$, writing $j_0=j_(0)(i,j)$ for the resulting order.
The sum of (3) over its $t$ contacts is
$
 t(m_i+m_j)+2 sum_(k in K)m_k
         >= t(m_i+m_j)+2 mu-12m_(star) .
$
Counting the zeros of the nonzero binary form gives
$
 2(d-j_0)>=t(m_i+m_j-j_0)+2 mu-12m_(star) .
$
Since $d<=mu$ and $t>=n-6$, we get
$
      j_(0)(i,j)>=m_i+m_j-12m_(star)/(n-8).
$
Summing over $j!=i$ yields
$
 sum_(j!=i) j_(0)(i,j)
 >=mu+((n-2)-12(n-1)/(n-8)) m_(star) > d
$
for $n>=21$, since $n^2-22n+28>0$ in this range.

In the homogeneous coordinate ring of $H_i$, the restriction
of $P$ is divisible by $g_j^(j_(0)(i,j))$ for every $j!=i$,
by setting $u=0$ on page five. This ring is a domain since
$w^2=s t'$ defines an integral cone. Each $g_j$ is prime there,
since setting $v=0$ gives the integral conic. They are pairwise
nonassociate by independence of any three columns. Thus their
product with the indicated powers divides the restriction. Its
degree forces the restriction to vanish.

Hence $P$ is divisible by $g_i$ on $Q$. This factor has order one
at each listed contact involving $i$ and zero at the others,
by page four and smoothness of $H_i$ off its vertex $P_i$.
Divide it out and reduce $m_i$ by one. The hypotheses persist.
Induction ending at $mu=0$ proves the lemma.

#pagebreak()
= Simple solutions are dense for this test

First we can use a bound assumed only at generic simple lifts
also at every solution inside the open annulus. Here and below
a *generic* condition on strengths excludes a fixed proper
algebraic subset. Enlarge this set by its finitely many sign
changes if needed.

Indeed, in the complement of all the distance quadrics use the
variables $l_i=a_i/r_i^3$ and the equation
$
                 sum_i l_i (x-p_i)=0 . quad (4)
$
The vectors $x-p_i$ span $CC^3$ at every $x$, by full affine span.
In fact a fixed linear right inverse for the three equations
can be chosen independent of $x$. On vectors of coefficients
summing to zero they are just $-sum_i l_i p_i$. Thus one can
use $x$ and $n-3$ free coordinates for (4), solving linearly
for the other three coordinates in a fixed basis.

The spatial derivative with strengths fixed is
$
    sum_i l_i (I-3 (x-p_i)(x-p_i)^top/g_i).
$
Its determinant in these parameters is rational and nonzero
somewhere. Use a real interior point of the segment between two
sites and positive $l_i$ there satisfying (4), all other $l_i$
zero. The derivative is a positive multiple of a matrix with
eigenvalues $-2,1,1$. No third site lies on this segment.
This test for a nonzero rational function need not satisfy
the strength annulus.

Consequently simple solutions are dense in the indicated
coordinates. Locally choose the signs of the analytic square
roots and recover $a_i=l_i r_i^3$. Near a simple solution the
strengths are local coordinates by the implicit function theorem,
so we can also avoid the exceptional algebraic set. Continuity
gives the claimed bound anywhere inside the annulus.

#pagebreak()
= Every contact sees open directions

Fix a quadruple $I$ and one of its two contacts $x_0$. Write
$u_i=x_0-p_i$, $i in I$. Any three of the four vectors are
independent, since their differences span the circle plane
directions and the common normal component is nonzero.
Thus up to scale there is one relation
$
                 sum_(i in I) c_i u_i=0.
$
All $c_i$ are nonzero and $sum_(i in I)c_i=0$ by the common
normal component. Along $x=x_0+t xi$,
$
       g_i=t lambda_i+t^2 xi dot xi, quad lambda_i=2u_i dot xi.
$
The $lambda_i$ range over the whole complex hyperplane
$sum_(i in I)c_i lambda_i=0$.

We may choose a direction with
$abs(lambda_i)=abs(c_i)^(-2/3)$ simultaneously. Indeed the four
lengths $abs(c_i)^(1/3)$ satisfy the strict polygon inequalities
by $sum c_i=0$ and strict subadditivity of the cube root on
positive numbers. Four planar vectors of these lengths can close
up. The possible resultant lengths for one pair fill the interval
between the difference and the sum of their lengths, and the
intervals for complementary pairs overlap. Take these four
vectors as the complex numbers $c_i lambda_i$.

For $t>0$ small, choose the roots continuously and use $r_i^3$
with $r_i^3/t^(3/2)$ tending to a chosen square root of
$lambda_i^3$. We seek strengths tending on $I$ to
$c_i sqrt(lambda_i^3)$, of modulus one. Keep one strength at
this value and set all strengths outside $I$ equal to one.
Solve (1) linearly for the other three. After multiplication by
$t^(3/2)$ their coefficient matrix tends to an invertible matrix
and the outside contributions vanish, proving the desired limits.
The argument still places all strengths in the open annulus
for an open neighborhood of directions $xi$.

#pagebreak()
= Multiplicity and sign characters

Suppose first that $P(z)$ is an ordinary homogeneous form and
$
                        frac(P(z),product_i g_i^(m_i))
$
is bounded on the stated solutions. By pages seven and eight,
$P$ vanishes at each contact to at least the order (3).
Indeed the denominator vanishes to exactly this order in an
open set of directions. Each lower Taylor term of $P$ vanishes
there, hence identically. This justifies the interpolation
conditions at the two *complex* contacts of every circle.
The same annulus works for all of them, however close its
radii are to one.

For the original weighted form (2), reduce even powers using
$r_i^2=g_i$ to write
$
       P(z,r)=sum_(e in {0,1}^n) P_(e)(z) product_i r_i^(e_i).
$
Each summand divided by the denominator of (2) is itself bounded.
Indeed changing $r$ to $s r$ and $a$ to $s a$ preserves (1).
Average against the distinct sign characters
$product_i s_i^(e_i-m_i)$ to extract the terms.

Squaring a single extracted quotient gives
$
     frac(P_(e)(z)^2 product_i g_i^(e_i),product_i g_i^(m_i)).
$
The numerator is an ordinary form of degree $d$ on $Q$ for
every nonvanishing term. By the interpolation lemma this square
is constant, necessarily zero if $d<mu$. If nonzero, orders along
each $H_i$ give $e_i=m_i mod 2$. There is at most one such
character, and in it all remaining powers of $r_i$ are even.
The quotient is thus a rational function on $Q$ with constant
square and is itself constant. This proves the theorem.

#pagebreak()
= Nearby full-span arrays

Fix $n,R$ and an upper bound on all $m_i$. Let arrays converge
to the one on page three. For each array take any quotient
(2) of the indicated degree, and assume a *uniform* upper
bound on its modulus at generic simple solutions in the annulus.
The exceptional algebraic sets may vary. Then the sign contrast
tends to zero uniformly over any compact set of affine $x$
missing the limiting distance quadrics. More precisely the
maximum absolute difference between values over the same $x$
with different signs tends uniformly to zero.

Pass to any subsequence, then fix the exponents and degree by
a further subsequence. Write the reduced coefficients $P_e$
on page nine in fixed bases of the spaces of ordinary forms
on $Q$. Every incidence point of the limiting array inside
the annulus can be approximated by incidence points of the
new arrays with the same $x$ and continuously chosen roots.
Indeed the distance squares vary continuously, and three
independent columns of (4) allow a correction of the $l_i$
tending to zero. The density argument of page seven still
works for the nearby arrays, which have full affine span and
no three collinear sites.

The coefficient vectors are bounded. Otherwise divide by their
diverging norms and pass to a unit limit. The limiting quotient
vanishes at every incidence point inside the open annulus by
the preceding approximation. Such points project onto an open
set of $x$ by page eight. All signs occur there, by simultaneous
sign changes of the strengths. Character extraction would make
every limiting coefficient form zero on that open set, impossible.

Thus some subsequence of coefficients converges. The limiting
quotient obeys the same bound by approximation and so is constant
by the theorem. The compact set in the claim has all distance
squares bounded away from zero, so convergence along this
subsequence gives uniform decay of the sign contrast. One can
also see this by taking convergent subsequences of the lifts of
any proposed counterexamples. This proves the assertion for
the full sequence.

#pagebreak()
= Consequences and limits

The nearby arrays may be chosen with no four concyclic sites and
no three collinear. Indeed the four-column conditions of the
annulus note fail only on a finite union of proper algebraic sets.
At fixed $n$ and bounded degree, normalizing by a finite positive
supremum over the generic complex lifts in the annulus gives
the uniform bound used on page ten. Any fixed positive contrast
after this normalization must disappear as these sites approach
the example, on compact regions missing the limiting quadrics.

For both the exact and nearby statements the boundedness
hypothesis may be given as a bound for a *sum of nonnegative
terms* over all lifts in a generic fiber, containing the squared
modulus of the proposed quotient. Such a bound immediately gives
the pointwise hypothesis. The exact statement applies to each
of any finite list of these terms. The nearby statement controls
each quotient and hence a bounded number of terms separately.

The argument uses the two complex contacts in an essential way.
Their multiplicities over a given pair of labels force a high
normal order along the entire conic. Summing these orders at
one maximal label then forces the whole tangent section.
A count of dimensions of spaces of forms alone would not give
the exact equality case.

The theorem uses pointwise bounds on open complex strength
annuli. Forms with additional poles and estimates using only
integrability fall outside it. The following extension allows
a scalar polynomial of the strengths as a damping factor.

#pagebreak()
= A transverse perturbation

One could try to suppress precisely the bad strengths by
multiplying (2) by a scalar polynomial in $a$. A transverse
perturbation of the ellipse changes the obstruction. The new
contact branches occur even at *fixed* strengths.

Choose real vectors $v_i$ and use the sites
$
                 p_(i)(t)=p_i+t v_i, quad t>0
$
for small $t$. For every listed circle $I$, take its real unit
normal $e$ and the relation $c_i$ of page eight. We choose
$c_i$ real since it is the real affine relation of the four
sites. Require
$
                     sum_(i in I) c_i e dot v_i !=0 . quad (5)
$
Such choices avoid only finitely many proper linear subspaces.
In particular the four sites of each listed circle become
noncoplanar. To see this, the first derivative of their affine
determinant is proportional to the left side of (5), by
expansion in the normal coordinate using the nonzero
three-point minors in the circle plane. All other quadruples
were already noncoplanar. Thus all small positive perturbations
have independent four-column lists including those with
$P_infinity=(0,0,1)$.

Fix one of the two contacts $x_0$ and again put $u_i=x_0-p_i$.
At $x=x_0+t xi$ the squared distances on $I$ are
$
 g_i=t lambda_i+t^2 (xi-v_i) dot (xi-v_i),
 quad lambda_i=2u_i dot (xi-v_i).
$
Now the $lambda_i$ run over the affine hyperplane
$
      sum_(i in I) c_i lambda_i=E:=-2 sum_(i in I) c_i u_i dot v_i .
$
The constant $E$ has nonzero imaginary part by (5). The
map from $xi$ to that hyperplane is an affine isomorphism.

#pagebreak()
= A complex branch at each fixed strength vector

Fix any $a$ in the open annulus. We can solve
$
           a_i=B c_i R_i^3, quad R_i^2=lambda_i, quad i in I
$
for nonzero $B,R_i$ and some $xi$. Choose cube roots
$d_i$ of $a_i/c_i$ so that $sum c_i d_i^2!=0$, possible by
varying just one of the choices. Set
$
 h^2=E/(sum c_i d_i^2), quad R_i=h d_i, quad B=h^(-3).
$
Then $sum c_i R_i^2=E$ as needed.

Take $t=s^2$ and choose $r_i/s$ analytically near $(xi,s)=(xi_0,0)$
with value $R_i$ at the indicated solution $xi_0$. Choose the
remaining roots analytically as well, with either sign.
Multiply the force by $s^3$. At $s=0$ the result vanishes and
its derivative in $xi$ is
$
          -3B sum_(i in I) (c_i/lambda_i) u_i u_i^top .
$
This is invertible. A vector $w$ in the kernel must have
$u_i dot w=C lambda_i$ by uniqueness of the relation.
Summing with $c_i$ gives $C E=0$, hence $C=0$ and $w=0$.
The implicit function theorem now supplies a simple lift for
every sufficiently small $t>0$ at exactly the fixed strengths
$a$, with $x=x_0+t(xi_0+o(1))$.

In this calculation $xi$ can equally be solved locally as the
strengths vary. Conversely $a_i=B c_i lambda_i^(3/2)$ with the
chosen branches gives a local change of coordinates from
$(xi,B)$ to the four strengths. A tangent in its kernel has
all $dif lambda_i$ proportional to $lambda_i$ by the same
scalar, which must be zero since $E$ is fixed and nonzero.

#pagebreak()
= Poles at the same input

On this branch
$
      sqrt(t) sum_i a_i/r_i -> sum_(i in I) a_i/R_i = B E !=0 .
$
There is a similar pole in the other sum used in
#link(surv)[the sign-group argument]. Put
$h_0=e dot u_i$ for $i in I$, independent of $i$ and nonzero.
Pair the force with $e$. The part outside $I$ stays bounded,
and within $I$ its numerator in this direction is
$h_0+t e dot (xi-v_i)$.
Consequently
$
    sqrt(t) sum_i a_i/r_i^3 ->
          B/h_0 sum_(i in I) c_i e dot v_i !=0 .
$
Here we used $t^(3/2) a_i/r_i^3 -> B c_i$ on $I$.
The individual $1/r_i$ also diverge for all $i in I$.
Every index belongs to at least one such quadruple.

These failures already occur at $a=(1,...,1)$.
No continuous scalar damping factor of $a$ normalized to one
there can bound any of the displayed divergent quantities
uniformly as $t$ decreases. This includes polynomials of
arbitrarily high degree varying with $t$. A bound stated only
on generic simple fibers would still pass to these particular
simple solutions by continuity and the implicit function theorem.

This is a limitation of a pointwise comparison across the whole
complex fiber. It concerns auxiliary complex roots.
For instance the moduli of both sums at fixed $a$ remain
bounded on compact sets of affine $x$ missing the limiting
distance quadrics. The constructions do not force any additional
real critical points near those complex contacts.

#pagebreak()
= Damping a general quotient

There is also a version for all quotients (2) when degrees are
bounded. Use the perturbation (5). Fix any $q$ in the annulus.
Let $A_(t)(a)$ be polynomials in the strengths of bounded degree,
$A_(t)(q)=1$. Use quotients $H_t$ of the form (2), also of
bounded degrees, with arbitrary coefficients depending on $t$.
Suppose
$
                     abs(A_(t)(a) H_(t)(z,r))<=C
$
uniformly over generic simple solutions throughout the annulus.
Then the conclusion on page ten holds for $H_t$ itself.
In particular its contrast at $q$ disappears on compact sets
off the limiting distance quadrics.

To prove this, fix any sequence tending to zero and pass to
subsequences. Fix the degrees and exponents as on page ten.
Normalize the coefficient vectors of the damping factors to
norm one. This preserves the bound up to a fixed factor, since
evaluation at $q$ bounds the original norms below. Write $A$
for a nonzero coefficient limit.

The reduced coefficient vectors of $H_t$ are again bounded.
Otherwise normalize these too, to get a nonzero limiting
quotient whose product with $A$ vanishes at all limiting
incidences in the annulus by the approximation argument on
page ten. The limiting incidence projects onto an open set
of $x$ by page eight. In this incidence, points with
$A(a)!=0$ are dense by the simple-solution argument on page
seven. Thus the limiting quotient vanishes everywhere there,
contradicting character extraction as before.

Extract coefficient limits for $H_t$. It remains to show that
these limits give only a constant quotient. The exact contact
argument alone is insufficient since the limiting damping
polynomial could vanish on the resonant strength choices on
page eight. The transverse perturbation supplies the missing
directions.

#pagebreak()
= Recovering the full contact orders

Fix any quadruple and either contact. The change of coordinates
on page thirteen gives an open set of directions $xi$ where we
can choose strengths tending to $a^0$ inside the annulus and
realize the *exact* point $x=x_0+t xi$ on a lift, with
$
                    A(s a^0)!=0
$
for every tuple of signs $s$. Indeed start at a local solution
from page thirteen, vary $(xi,B)$ and the outside strengths,
and avoid the finitely many proper hypersurfaces. Shrinking to
an open product neighborhood gives an open set in $xi$.
For each such choice solve the force equation for three of the
four strengths as on page eight, keeping $x$ fixed. The strengths
tend to the desired limits.

Thus the bound for $H_t$ holds on these lifts and all their
sign translates, pointwise for each fixed direction with a
constant independent of small $t$. The extension from generic
simple solutions follows from page seven. Extract any one sign
character and square it as on page nine. The numerator is an
ordinary form $Q_t$ of degree $d$ with convergent coefficients.
Writing $z(x)=(1,x,x dot x)$ and $M=sum_(i in I) m_i$, we have
$
                   Q_(t)(z(x_0+t xi))=O(t^M)
$
for $xi$ in this open set since $g_i=O(t)$ for $i in I$.

The left side is a polynomial of degree at most $2d$ in $xi$.
Every coefficient is therefore $O(t^M)$ by interpolation on a
fixed finite grid in the open set. Its term of degree $j$
is $t^j$ times the degree $j$ Taylor term at $x_0$. Hence all
terms below $M$ of the limiting form vanish at this contact.
Applying pages five, six and nine proves constancy. Compactness
now gives the asserted decay as on page ten.

This last result uses scalar damping. Coefficients depending
jointly on the strengths and the lifted point in a general
numerator remain outside the obstruction.

#pagebreak()
= Can one omit the contact branch?

A separate example shows that an entire analytic component can
contain both a physical lift and a lift very close to a complex
contact. Here the path uses only *simple* lifts.

*Loop statement.* Fix $n>=6$. For all sufficiently small $h>0$
the following array has two simple solutions at all strengths
equal to one. The first is the positive lift of the origin.
The second is complex and tends to a common contact of four
sites as $h$ decreases. For every $R>1$ there is a loop of
strengths, based at the all-ones input, lying in
$1/R<abs(a_i)<R$ throughout, along which the first lift continues
to the second.

Take
$
  (plus.minus 1,0,h), quad (0,plus.minus 1,-h)
$
and the $M=n-4$ vertices
$
 (L cos(2 pi j/M),L sin(2 pi j/M),0), quad 0<=j<M.
$
For $M=2$ these are the two points on the first coordinate axis.
Use $L>=10(M+1)$. The first four sites span affinely for $h>0$.

Give each of the first pair strength $A$, each of the second
pair strength $B$, and leave the outer strengths at one.
On $x=(0,0,i t)$ take
$
 r_+^2=1+(i t-h)^2, quad r_-^2=1+(i t+h)^2, quad
 r_0^2=L^2-t^2
$
for the three groups, starting with positive roots at zero.
For $0<=t<=1$ they stay nonzero, with
$r_-=overline(r_+)$ and $r_0>0$. The horizontal force vanishes
by symmetry. With $f=(i t-h)/r_+^3$ the last component is
$
            2A f-2B overline(f)+i M t/r_0^3 . quad (6)
$
Conjugates in this formula are used on the real interval only.

#pagebreak()
= Two simple lifts at one input

Put $A=B=1$ and $G(t)=4 op("Im") f + M t/r_0^3$.
Equation (6) is $i G(t)=0$. We have $G(0)=0$.
For the second solution let $h=s^2$ and $t=1-s^2 u$. Then
$
 r_+^2=s^2 (2u-2i+s^2 (1+i u)^2).
$
Near $u_0=1/sqrt(3)$ the scaled function $s^3 f$ extends
real analytically to $s=0$ from $s>0$, with limit
$
            f_(0)(u)=i (2u-2i)^(-3/2).
$
Use the square root with positive real part. At $u_0$ the
argument of $2u-2i$ is $-pi/3$, so $f_0$ is negative real.
Its derivative $-3i(2u-2i)^(-5/2)$ has nonzero imaginary
part there. Thus $s^3 G(1-s^2 u)$ has a simple zero at
$(0,u_0)$ in the $u$ variable. For small $s>0$ there is a
simple root
$
             t_(star)=1-h(1/sqrt(3)+o(1)) in (0,1)
$
with $op("Re") f<0$. Simplicity gives $G'(t_(star))!=0$.

The distance moduli at the inner four sites are of order
$sqrt(h)$ there, whereas the outer distances stay away from zero.
In particular the sum $sum_i 1/r_i$ has modulus of order
$h^(-1/2)$, since $op("Re")(1/r_+)$ has that order.
The lift tends to the contact at $x=(0,0,i)$ of the four limiting
inner sites. Both the ratio of an outer distance to an inner
one and the size of the potential therefore diverge in this
example.

#pagebreak()
= Spatial derivatives and a unit-modulus path

The spatial derivative is diagonal along this axis. The
mixed vertical derivatives vanish by the vanishing horizontal
first moments in each group. For the mixed horizontal entry
the outer sum of products of the first two coordinates vanishes
by reflection, and each inner product of coordinates is zero.

At the origin with unit strengths the diagonal of the inner
derivative tends to $(-2,-2,4)$ as $h$ decreases. The outer
part has norm at most $2M/L^3$. At $t_(star)$ the vertical entry
is $G'(t_(star))$. The first horizontal entry is
$
          2/r_+^3+2/r_-^3-6/r_+^5+O(M/L^3)
$
and the second interchanges $+$ and $-$. These are nonzero
for small $h$ by the orders of the terms. Hence both full
spatial derivatives are invertible.

For $0<=t<=t_(star)$ put $d=M t/(4r_0^3)$ and choose
$
          A f=-sqrt(abs(f)^2-d^2)-i d, quad B=overline(A).
$
This is well defined. Indeed $abs(f)>=t/3^(3/2)$ for $h<=1$,
$d<t/10$ for $t>0$, and $f!=0$ even at zero.
Both strengths have modulus one. The force (6) vanishes.
At both ends $op("Im")f=-d$ and $op("Re")f<0$, hence
$A=B=1$.

At fixed $h>0$ all these functions extend holomorphically
to a connected complex neighborhood of the closed interval.
For instance replace conjugates of functions $b$ by
$overline(b(overline(t)))$ and continue the indicated square
roots from the interval. Compactness and nonvanishing there
allow one thin neighborhood for the full construction. The force
still vanishes by analytic continuation.

#pagebreak()
= Detours and continuation

On this neighborhood the determinant of the spatial derivative
is holomorphic and is nonzero at both ends. It has only finitely
many zeros *on the closed interval*. Indeed any accumulation point
there is interior to the domain of holomorphy and would force
identical vanishing. No finiteness on the entire open neighborhood
is needed.

Fix $R>1$. By compactness, in a sufficiently narrow neighborhood
the strength magnitudes stay strictly between $1/R$ and $R$.
Replace small subintervals around the finitely many zeros by
semicircles inside this neighborhood, using disjoint disks
containing just the indicated zero. The explicit solution
along the modified path is simple throughout. Because all
distance roots are nonzero, the spatial derivative test is
equivalent to simplicity of the entire lift. The implicit
function theorem therefore identifies this solution with
analytic continuation of the first lift. This proves the
loop statement.

One can also require that the entire fiber be generic, after
an arbitrarily small change of the real base strengths.
For fixed $h,R$, cover the lifted path by implicit function
charts and subdivide its time interval into finitely many
pieces, each in one chart over an open ball of strengths inside
the annulus. At each joint the consecutive local branches
agree on a smaller ball by uniqueness. Choose new joints there
outside the exceptional algebraic set and a common nearby
generic real base point in the first and last balls. Connect
the new endpoints of each piece within its ball off the
exceptional set. A complex line through the endpoints meets
that set in only finitely many points, so small detours suffice.
The first local lift stays real and positive at this new real
base by uniqueness. The last stays close to the contact lift.
This gives monodromy on the generic covering described in the
annulus note.

This obstruction concerns discarding whole components.
It does not exclude a comparison weighting different points
of a connected component differently.
