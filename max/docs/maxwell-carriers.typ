#set document(title: "How many planes and spheres carry residual Coulomb equilibria?")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/MarkedSite/Components/"
#let src = base+"Carrier/"
#let spanop = math.op("span")
#let proj = math.bb("P")
#let fam = math.cal("C")
#let dimop = math.op("dim")

= Spheres and planes carrying residual equilibria

Fix $n>=1$ distinct sites $p_i in RR^3$. For nonzero real strengths $q_i$
use the potential and field
$ V(x) = sum_i q_i / norm(x-p_i), quad F(x) = sum_i (q_i (x-p_i)) / norm(x-p_i)^3 . $
Equilibria are zeros of $F$ off the sites. For each choice of strengths,
remove every line or circle containing infinitely many equilibria.
Write $R(p,q)$ for the remaining equilibria. Define the family $fam(p)$
of *carriers* to consist of the affine planes and spheres of positive radius
$U$ such that
$ U inter R(p,q) " is infinite for some " q in (RR without {0})^n . $
The strengths can vary with $U$. Count actual point sets, with no
multiplicity from charges, equations or potential levels.

*Theorem.* Uniformly in the sites,
$ abs(fam(p)) <= n^6, quad abs(fam(p)) = O(n^5). $
If the sites lie on no plane or sphere, then
$ abs(fam(p)) <= 5n^4 . $
The explicit sextic and quartic inequalities are checked in Lean.
The quintic estimate and sharper numerical factors below are paper proofs.

*Extensions.* Starting on page eleven, the same contacts give a
polynomial list of residual curves of any fixed degree $D$ in the
projective lift, uniform in the strengths once $n>D^2(D+1)$. On
any irreducible degree-$D$ curve, even without a rational parametrization,
there are at most $10 n^3 D^2$ isolated physical equilibria.

*Why remove curves?* On a line or circle the off-site equations are
semialgebraic. Infinitely many hits give an interval of zeros and
analyticity gives the entire connected off-site piece. A nonzero
charge precludes a pole at either end by dominance. Thus the whole
line or circle consists of equilibria. Each belongs to infinitely
many planes or spheres. For example, the unit circle in $z=0$
is at equilibrium for charges $sqrt(2),-1,sqrt(2)$ at the axial
heights $-1,0,1$, respectively.

For fixed strengths, the removed family has size at most $n(n-1)/6$
by #link(base+"Bound.lean")[the whole-curve bound]. We will use only
the defining exclusion. No assumption of connectedness, smoothness or
irreducibility is imposed on the infinite residual sample.

#pagebreak()
= Lifts and a fixed level

Use the real space $E=RR times RR^3 times RR$ and the symmetric form
$ B((a,v,b),(a',v',b')) = a b' + a' b - 2 v dot v'. $
This has signature $(1,4)$. Write $D_x=(1,x,norm(x)^2)$ and
$D_infinity=(0,0,1)$. These are null vectors. The pairings between
different labels are strictly positive, with
$ B(D_x,D_y)=norm(x-y)^2, quad B(D_x,D_infinity)=1. $
Any three distinct lifts are independent. Their Gram determinant is
twice the product of the three off-diagonal pairings. Any real subspace
spanned by at least two distinct lifts is nondegenerate, since it contains
a positive vector and the orthogonal complement of that vector is negative
definite.

A sphere or plane has an equation $B(D_x,H)=0$ with $H != 0$, unique
up to scale. Here $H=(1,o,norm(o)^2-r^2)$ gives the sphere of center
$o$ and radius $r$ and $H=(0,v,2t)$ gives $v dot x=t$. A second
independent equation through infinitely many of the same points
would place them on a line or circle. Indeed eliminate the quadratic
term and intersect a plane with the first surface, or intersect two
planes. Thus for a carrier no further independent equation can hold
on infinitely many of its residual samples.

*Levels.* There are finitely many critical values. The following
algebraic argument also explains the projection used on the next page.
A finite polynomial system over $CC$ with a parameter $t$ solvable for
infinitely many $t$ is solvable over an algebraic closure of $CC(t)$.
Otherwise the Nullstellensatz gives a unit ideal there, hence over
$CC(t)$ by linear algebra, and clearing denominators excludes all but
finitely many $t$. Conversely, a generic algebraic solution specializes
at all but finitely many $t$. Put its coordinates in one finite simple
extension and reduce all identities modulo the monic minimal polynomial
of a primitive element. Away from the finitely many poles of the
coefficients, any complex root of the specialized polynomial works.

Apply this to $s_i^2=B(D_x,D_i)$, $s_i != 0$, $t=sum_i q_i/s_i$ and
$sum_i q_i (x-p_i)/s_i^3=0$, where $D_i=D_(p_i)$. Introduce inverse
variables to clear denominators. At a generic solution, differentiation
over $CC(t)$ extends to its finite separable extension. Differentiating
the equation for $t$ gives $1=-F dot x'=0$ with these algebraic
denominators, a contradiction.

#pagebreak()
= Extracting a contact on the given carrier

Fix an infinite sample on one critical level $L$ of one carrier $H$.
If $L != 0$, adjoin the label $infinity$ with strength $-L$.
Otherwise use only the original labels. Write $N$ for the number of
active labels and $g_i (z)=B(z,D_i)$. At $z=D_x$ put
$w_i=q_i/(g_i (z)^(3/2))$, so $w_infinity=-L$ if present. The field
equation and $V=L$ give, with $s$ the sum of the ordinary $w_i$,
$ B(z,z)=B(z,H)=0, quad w_i^2 g_i (z)^3 = q_i^2, quad
   sum_i w_i D_i = s z . $
Here and below all sums over active labels include the extra term
when present unless indicated otherwise. For the last coordinate, expand $sum_i w_i g_i (z)=0$ and use the
first two coordinates. We use the same polynomial equations over $CC$,
with $B$ extended bilinearly and $s$ allowed to be free.

*Contact lemma.* If $g_i/g_j$ has infinite image on the sample, some
three-dimensional real subspace $A$ contains $H$, $D_i$ and at least
four site lifts in total, and omits $D_j$.

Indeed the preceding projection argument gives complex solutions with
$g_i/g_j -> 0$. Normalize $z$ to unit Hermitian norm by positive scaling
$z mapsto a z$ and replace $(w,s)$ by $(a^(-3/2)w,a^(-5/2)s)$.
Pass to a limit $z_*$ and let $I$ be the zero gaps there. It includes
$i$. Since $sum w_k g_k=0$ and $abs(w_k g_k)=abs(q_k)/sqrt(abs(g_k))$,
there must be at least two vanishing gaps. Their lifts span a real
nondegenerate subspace $W$. The real and imaginary parts of $z_*$
belong to $W^perp$, which is negative definite. Nullity makes them
orthogonal of equal squared length, so $z_* != 0$ gives independence. Their common orthogonal space $A$ has
dimension three and contains $H$ and $W$.

Divide the vector equation by $M=max_k abs(w_k) -> infinity$ and pass
to a subsequence. The quotient $s/M$ stays bounded by the equation.
The limit on the left belongs to $W_CC$, on the right to $W_CC^perp$,
so both vanish. The nonzero limiting weights give a dependence
on at least four lifts. Three of those lifts span $A$. Their gaps are
$O(M^(-2/3))$, so every lift in $A$ has a gap of that order or smaller.
But $abs(g_i)>=abs(q_i)^(2/3) M^(-2/3)$, which proves $D_j in.not A$.

#pagebreak()
= The uniform six-label code

Call the subspaces from the lemma contacts. The lift of each carrier
is specified by three contacts. The sites may have arbitrary affine
dependencies.

*A varying ratio.* Fix a label $i$. At most one other label can have
finite ratio image with $i$. Otherwise an infinite fiber of the
two ratios would satisfy two equations
$ B(D_x,D_j-u D_i)=B(D_x,D_k-v D_i)=0 . $
These are independent since the three lifts are independent. Their
intersection, if infinite, is a line or circle, which was excluded.
The argument includes infinity. There are enough labels for this
test since at most three active labels cannot supply a residual sample.
Indeed $s=0$ would give a dependence. If $s!=0$, $D_x$ belongs to
the span of at most three lifts, hence it satisfies two independent
equations fixed throughout this case.

*Encoding.* Take any ordinary marker $i$, fixed for the entire count.
Choose a ratio with infinite image and numerator $i$ to get a contact $A$ through
$i$. Select two other labels $j,k$ there so $g_j/g_i$ has infinite image. Applying
the lemma to this ratio and its reciprocal gives
- a contact $B_1$ through $i$ missing $j$,
- a contact $C$ through $j$ missing $i$.

Thus $dimop (A inter B_1)<=2$, and intersecting with $C$ drops the
dimension again since $D_i$ is lost. The nonzero $H$ belongs to all
three spaces, so the final intersection is exactly its line.
The code uses $j,k$, two companions of $i$ in $B_1$ and two of
$j$ in $C$. Each triple determines its contact. The six recorded
labels avoid $i$, giving at most $n^6$ codes from the universe
of $n$ sites and infinity, even when the level and charges vary.

*Extra multiplicity.* For a carrier to exist, $N>=6$ since distinct
contacts have at most two labels in common. Each $i$ admits at least
two choices of $A$, as the construction gives $B_1$ too. For each
$A$ at least four ordered pairs $j,k$ work. Each later contact yields
at least six ordered pairs. The first two coordinates together with $i$ recover $A$,
so these give at least $2 dot 4 dot 6^2=288$ distinct codes. Neither
later pair uses $i$ or $j$. Consequently for $n>=5$,
$ 288 abs(fam(p)) <= n (n-1)^3 (n-2)^2 . $

#pagebreak()
= Full rank and the four-label code

Suppose the lifts of the ordinary sites span $E$. Equivalently no
plane or sphere contains all sites, since an annihilating equation
on more than one point gives one of those surfaces. Fix five ordinary
labels whose lifts form a basis and let $i$ be the first. The same
argument on a fixed active array allows infinity among the five.

Take two distinct contacts $A,B_1$ through $i$ as above. If their
intersection is a line then this pair determines $H$. Otherwise
$ dimop (A inter B_1)=2, quad dimop T=4, quad T=A+B_1 . $
Choose a basis label $j$ with $D_j in.not T$. Two distinct contacts
through $j$ exist. Their intersection has dimension at most two and
contains $D_j$, so its intersection with $T$ has dimension at most
one. Both cannot contain $D_i$, since $D_i$ and $H$ are independent
and already lie in $T$. Independence follows by evaluating at a physical
sample. Some contact $C$ through $j$ therefore omits $D_i$.

At least one of $A inter C$ and $B_1 inter C$ is a line. Indeed both
contain $H$ and lie in $T inter C$, of dimension at most two. If both
had dimension two they would coincide with $T inter C$, hence with
$A inter B_1$. This would put $D_i$ in $C$.

So the code needs only the second marker $j$, possibly $i$ itself,
and two companions per contact, each avoiding its own marker. This
proves the stated $5n^4$ bound. Counting the six orderings available
in each contact improves it to
$ 36 abs(fam(p)) <= 5 n^2 (n-1)^2 . $

*Effect of the active level.* The ordinary lifts have rank at most
four precisely in the plane or sphere case. The augmented lifts have
rank at most four precisely in the plane case, since the extra label
forces an annihilating form to have zero quadratic coefficient.
Consequently for a cospherical noncoplanar array the quartic estimate
still applies to the union of all carriers witnessed on a nonzero
level. At rank at most three distinct contacts cannot exist. This
leaves rank four as the only case for the next estimate.

#pagebreak()
= Rank four and its dual geometry

Fix one active label set of rank four and let $W$ be its real span.
The one-dimensional annihilator $W^perp$ gives the common supporting
plane or sphere. Since $H in W$, the carrier is orthogonal to the
support in the sense of inversive geometry. For two spheres this
means that the squared center distance equals the sum of squared
radii. For a plane and sphere the plane passes through the center,
and for two planes the normals are perpendicular.

*Proportional pairs.* If on an infinite residual sample two forms
$g_i,g_j$ are proportional, then $H in spanop(D_i,D_j)$ by the
independent-equations argument. The converse holds on the carrier
itself. These special carriers alone number $O(N^4)$. Fix the pair
and any third marker $k$. Two distinct contacts through $k$ intersect
in dimension at most two, so one must omit $D_i$, as $D_k,D_i,H$
are independent. That one contact, encoded by two companions,
intersects the prescribed two-space in the line of $H$.

*All contacts.* For a uniform bound, take as candidates every
three-space in $W$ spanned by site lifts and containing at least four
of them. Each defines one point $Q$ of the dual projective three-space
$proj(W^*)$ by taking its annihilator in $W^*$. Weight it by the
number $k(Q)$ of labels in that three-space. Uniqueness for triples
gives
$ sum_Q binom(k(Q),3) <= binom(N,3), quad
 M := sum_Q k(Q) = O(N^3). $
The carrier gives the plane $Pi_H$ in this dual space consisting of
the covectors vanishing at $H$, up to scale. On it each label $i$
gives a line $ell_i$ of covectors vanishing also at $D_i$. It is
a genuine line since $D_i,H$ are independent. It contains at least
two distinct candidate points by the two contacts through $i$.

A line of $Pi_H$ equals at most two $ell_i$, by independence of
any three lifts. Thus for any line $L subset Pi_H$,
$ sum_(Q in Pi_H without L) k(Q) >= N-2 . $
Every label except at most two contributes at least once. The point
set and weights are fixed independently of $H$ and the strengths.

#pagebreak()
= Two incidence estimates

Here are the real incidence inputs, including proofs. We use the
#link("https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/crossing-numbers-and-hard-erdos-problems-in-discrete-geometry/974E3476F873F697873149A883F852B6")[crossing argument of Székely]
for Szemerédi–Trotter and the three-dimensional case of the
#link("https://doi.org/10.1145/1064092.1064098")[Elekes–Tóth bound]
for planes. All constants here are absolute.

*Lines.* For $m$ points in the real projective plane or three-space,
the number $l$ of lines with at least $t>=2$ points is
$ l=O(m^2/t^3 + m/t) . $
Use an affine chart and a generic projection to the plane, keeping
distinct points and preserving noncollinearity of triples. These
conditions exclude only finitely many proper algebraic sets of
choices. Join consecutive points on the lines. The simple graph has
$e>=l t/2$ edges and at most $l^2/2$ pairs of crossing edges. Each
such pair has four distinct endpoints. Retain vertices independently
with probability $u$, then remove one edge per surviving crossing.
The planar edge bound gives
$ u^2 e <= 3u m + u^4 l^2/2 . $
If $e>=6m>0$, use $u=6m/e$ to get $e^3<=36m^2 l^2$. The other
case gives the second term directly.

*Planes.* For some absolute $gamma>0$ and all sufficiently large $r$,
the number of planes containing at least $r$ of $m$ projective points
but no line with $gamma r$ of them is
$ O(m^3/r^4 + m^2/r^2) . $
In such a plane with $s>=r$ points, at least a fixed fraction of
the pairs lie on lines containing fewer than a large fixed $K$ points.
Indeed, the lines with between $t$ and $2t$ points account for
$O(s^2/t+s t)$ pairs. Summing over $t=K,2K,4K,...$ up to $gamma s$
gives $O(s^2/K + gamma s^2)$. First take $K$ large, then $gamma$
small. It follows by counting endpoints that at least $c s$ points
are each joined to the others along at least $c s$ distinct lines,
for some absolute $c>0$.

Project from each such point to the plane of directions, keeping
each direction just once. The original plane becomes a line with
at least $c r$ projected points. Distinct planes through that point
give distinct lines. Apply the line bound, multiply by $m$ choices of
projection center, then divide by at least $c r$ centers per plane.

#pagebreak()
= A weighted count without a logarithmic loss

Return to the rank-four dual point set. Call the planes $Pi_H$
under consideration eligible. We need only the mass bound $M=O(N^3)$,
the triple count and the fact that every eligible plane has mass
at least $N-2$ outside every one of its lines. Recall that $N>=6$.

*Pencils.* An arbitrary line lies in at most $O(N^2)$ eligible
planes, since their masses off the line are disjoint. An arbitrary
point lies in at most $O(N^4)$ eligible planes. In each such plane
choose a first weighted point different from the prescribed point
and a second one off the line they determine. These ordered pairs
have total product weight at least $(N-2)^2$ per plane. None is
shared between planes through the prescribed point. Their total
product weight is at most $M^2$.

*Dyadic classes.* Put the dual points of weight between $k$ inclusive
and $2k$ exclusive into one class, for $k=4,8,16,...$.
The triple count bounds its size by $m=O(N^3/k^3)$. Every eligible
plane has a class containing at least
$ r=c N/k^(5/4) $
of its points for some sufficiently small absolute $c>0$. Otherwise
its mass would be at most $2c N sum_k k^(-1/4)<N-2$.

For $r$ above a sufficiently large fixed threshold, the line bound
with $t=gamma r$ counts at most
$ O(N^3 k^(-9/4) + N^2 k^(-7/4)) $
lines with $gamma r$ points of this class. Multiplying by $O(N^2)$
handles all planes containing one of these lines. On the remaining
planes the second incidence estimate gives at most
$ O(N^5 k^(-4) + N^4 k^(-7/2)) $
possibilities. Both bounds sum geometrically to $O(N^5)$.

The classes below the threshold for $r$ have $k$ at least a fixed
multiple of $N^(4/5)$. Together they contain $O(N^(3/5))$ points.
Use the point pencil bound for each. This costs $O(N^(23/5))$.
The map from carrier to dual plane is injective. Summing over the
two possible active arrays and including the full-rank case proves
the uniform quintic estimate.

#pagebreak()
= Three independent carriers at the same strengths

Orthogonality to a supporting sphere does not reduce all carriers
to a single pencil. Here is a rank-four example with the three
coordinate planes at once. Use two boxes of half-sides
$ A=(1,1,1), quad B_0=(1/2,1/2,sqrt(5/2)). $
For half-sides $d$, put the eight sites at $(epsilon_i d_i)_(i=1)^3$
for independent signs $epsilon_i$. Give them strengths
$ (epsilon_1 epsilon_2 epsilon_3) / (d_1 d_2 d_3) $
on the first box, using the same rule multiplied by $-lambda$
on the second. All sites have squared norm three and even the
first box gives full affine span. Take $lambda>1$ sufficiently
close to one, with finitely many exclusions described below.

On the plane where coordinate $i$ vanishes, write $y,z$ for the
other coordinates $j,k$ and $D=3+y^2+z^2$. The potential is odd
in each coordinate, so only the normal field remains. For one
unscaled box this field is
$ -2/(d_j d_k) sum_(sigma,tau=plus.minus 1)
  (sigma tau)/(D-2sigma d_j y-2tau d_k z)^(3/2)
  =-120 y z P_d (y,z), $
where $P_d$ is the average over $u,v in [-1,1]$ of
$ (D-2u d_j y-2v d_k z)^(-7/2) . $
This follows by integrating the mixed derivative over the square.
The denominator is positive everywhere since $d_i>0$. Thus the only
zeros for a single box are the two coordinate axes. Near the origin
$ P_d=D^(-7/2) (1+21/(2D^2) (d_j^2 y^2+d_k^2 z^2)
     + O((y^2+z^2)^2)) . $
At least one of $j,k$ has $A$-side longer than its $B_0$-side.
Along a suitable ray strictly inside the first quadrant,
$P_A/P_(B_0)=1+b t^2+O(t^4)$ with $b>0$ and radial parameter $t$.
The expansion is analytic, so its derivative is positive for small
positive $t$. For all sufficiently close $lambda>1$, the ratio equals
$lambda$ at a regular point of that ray. This gives an arc of zeros
in the open quadrant on each of the three planes.

#pagebreak()
= Why the arcs are residual

On any one mirror plane the normal profiles, up to constant factors,
are the powers $f^(-3/2)$ of eight distinct forms
$ f=3+y^2+z^2-2alpha y-2beta z $
from the projected corners. They are everywhere positive. They span
a space of dimension three since the four corners of just one box
are noncollinear.

On a line or circle contained in this plane, cancellation between
these profiles requires cancellation separately within every class
of proportional restricted forms. To see this, parametrize a line
affinely or a circle by the rational half-angle parameter. On a
circle multiply all forms by the common denominator $1+t^2$.
In either case each becomes a positive real quadratic with positive
leading coefficient. Two nonproportional quadratics have disjoint
complex roots, in conjugate pairs. Continuing the identity around
one simple root changes just that class's sign. Subtraction gives
the separate identity for that class.

If the whole curve is at equilibrium, every class has at least two
members. The equation $G$ of the curve within the plane, up to scale,
lies in the span of every proportional pair. Indeed the difference
after scaling vanishes on the curve and is a nonzero equation of the
form $a(y^2+z^2)+b y+c z+d$. Such equations vanishing there form a
one-dimensional space. There must be at least two different pair
spans or all eight forms would lie in one two-space. Thus $G$ lies
in the intersection of two distinct two-spaces from a finite list.
This leaves only finitely many candidate lines and circles, independently
of $lambda$.

On any candidate other than the two axes, at most one $lambda$
can give identical cancellation. Two such values would force
each box to vanish separately on that curve. Exclude this finite
list for all three planes. The first-quadrant arcs then avoid whole
equilibrium lines and circles within their own planes. A curve leaving a mirror plane cannot meet the arc near its
regular point either. There the derivative of the normal field in
some tangential direction is nonzero. The derivative matrix of $F$
is symmetric and its tangential block is zero, so a $2 times 2$
minor is invertible. Locally two field equations cut out a single
smooth graph, already filled by the arc. Any whole equilibrium line
or circle meeting this neighborhood would therefore have a segment
in the plane and lie in it entirely.

The three carrier equations are linearly independent. The construction also
illustrates why counting intersections with the supporting sphere
itself would miss residual equilibria. The arcs just obtained can be
taken arbitrarily close to the origin.

#pagebreak()
= Beyond linear equations

The rest of the note gives paper extensions. Write $Q subset proj^4(CC)$
for the smooth quadric $B(z,z)=0$. Degrees of curves below refer to
this projective embedding. Write $[z]$ for a projective point.
From here on, *drop* $B(z,H)=0$ from page three. We keep nullity,
the gap equations and the vector equation at level $L$. No carrier
is assumed. The contact and gap estimates use only these equations.
We lose the conclusion $H in A$.

*Contact points.* A three-space spanned by any three site lifts
has a negative definite, two-dimensional real orthogonal complement.
Its complexification contains exactly two projective null points,
conjugate to one another. Thus all possible limits in the contact
argument belong to a list of at most
$ J=2 binom(n+1,3) $
points fixed by the original sites. The complete set of vanishing
labels at a point recovers its three-space.

There is also a local estimate on $Q$. Take three incident labels
with lifts spanning $A$ at a contact $P$. Their gaps, in any local
affine chart at $P$, form analytic coordinates on $Q$. In fact a
tangent vector annihilated by all three lies in $A_CC^perp$ and
is orthogonal to $P$. Inside this nondegenerate complex two-space
the latter condition leaves only the line representing $P$, hence
zero in projective tangent space. Apply the inverse function theorem.

In particular if a homogeneous form $G$ vanishes at $P$, then near it
$ abs(G(z)) = O(max_(i in I(P)) abs(g_i (z))) , $
using local representatives, where $I(P)$ denotes the incident
labels. Along solutions approaching $P$, all these gaps are comparable.
Indeed after normalization the contact argument gives an upper bound
of order $M^(-2/3)$ for every incident gap and a lower bound of that
order from the weights. A subsequence contradiction gives comparability
for any approaching sequence.

*Equation spaces.* On an infinite sample $S$ of lifted equilibria at
a fixed level and any integer $d>=1$, let $I_d (S)$ be the vector space of complex degree-$d$
forms on $Q$ vanishing on all but finitely many points of $S$. A
basis of this space therefore cuts out an algebraic set $X subset Q$
containing all but finitely many samples. Impose $[z] in X$ on
the system above. Take as contacts all projective limits of these
solutions with at least one zero gap in the limit, including those
approached only by complex solutions.

#pagebreak()
= A weighted interpolation criterion

Suppose nonnegative integers $alpha_i$ and a positive integer $m$
satisfy
$ sum_(i in I(P)) alpha_i <= m " at each such contact " P,
    quad sum_i alpha_i > d m. $
Then $I_d (S)$ consists *exactly* of the forms vanishing at all these
contact points. The same criterion with real weights suffices by
approximating the weights while retaining a strict gap between the
total and $d$ times the largest load, then clearing denominators.

One inclusion follows from the cut $X$. For the other, take a form
$G$ vanishing at the contacts and an arbitrary linear form $L_1$.
Writing $b=sum alpha_i-d m>0$, the homogeneous quotient
$ (G^m L_1^b) / (product_i g_i^(alpha_i)) $
is bounded on the complex solutions. Otherwise choose a sequence on
which its modulus tends to infinity and normalize representatives
to unit norm. On passing to a limit, some gap must vanish. This gives
a contact by the proof on page three, which only needs one vanishing
gap up to the last denominator-exclusion step. In local coordinates,
all incident gaps have a common order of magnitude $delta -> 0$.
The numerator is $O(delta^m)$ and the absolute denominator is bounded
below by a positive constant times $delta^m$, a contradiction.

By algebraic specialization on page two the quotient has finite image.
Use all five coordinate forms as $L_1$. Away from $G=0$ their quotient
values recover the projective tuple of $b$-th powers, which has just
finitely many preimages. This proves the assertion.

*Uniform consequences.* It suffices that every possible contact have
at most $m<N/d$ labels, by taking unit weights. It also suffices that
some subset of labels have size $>3d$ and no four lifts in a common
three-space. In the latter case put weight one on this subset and zero
elsewhere. Under the criterion the space $I_d (S)$ is determined by a
subset of at most
$ h_d=binom(d+4,4)-binom(d+2,4) $
of the $J$ points. This is the dimension of degree-$d$ forms modulo
the quadric equation. Take a basis among the point evaluations.
Consequently there are $O_d (n^(3 h_d))$ possibilities, even across
all strengths, levels and samples satisfying the criterion.

#pagebreak()
= A polynomial list of bounded-degree curves

Call a complex irreducible projective curve $Y subset Q$ residual
if it contains infinitely many $[D_x]$ with $x in R(p,q)$ for some
one choice of strengths. If $D=deg Y$, then $D>=2$ since a real line
on $Q$ cannot contain two distinct physical points. At a level with
infinitely many such samples, impose $[z] in Y$ in place of
$B(z,H)=0$. Solutions exist over all but finitely many points of
$Y$. Indeed apply the same
specialization argument to its function field on an affine chart.
A nonzero rational function on a curve has only finitely many zeros
and poles. No gap vanishes identically there.

Pull the gaps back to the smooth normalization of $Y$. At a branch
where any gap vanishes, the point is a contact by approximation
along the curve. Every incident gap has the same positive vanishing
order $e$ by comparability, and a form vanishing at this point has
order at least $e$ by the local estimate. Group the branches by the
real contact three-space $A$ and write $e_A$ for the sum of their
orders, counting both conjugate points when present.

Each label lies in at least two contacts. Use the varying ratios
on page four with $[z] in Y$ to obtain $A$ and $B_1$ through that
label. The argument stops before intersecting the contacts.
Every gap has divisor of degree $D$. Thus
$ sum_(A : D_i in A) e_A=D . $
For positive integer parts summing to $D$ with at least two parts,
the sum of pairwise products is at least $D-1$, by merging down to
two parts. Since different contacts share at most two labels,
$ N(D-1) <= 2 sum_(A<A') e_A e_(A') <= T(T-1),
    quad T=sum_A e_A . $
Here any ordering of the contacts works. In particular
$ n>D^2(D+1) quad ==> quad T>D^2 . $

When this holds, select at most $D^2+1$ contact points carrying
more than $D^2$ order units among them. Any degree-$D$ form through
these points must vanish on $Y$, since otherwise it cuts a divisor
of degree $D^2$. Hence $Y$ is determined by this subset. Indeed a
curve of degree $D$ is cut out set-theoretically by forms of that
degree, as detailed next. For each fixed $D$ the list therefore has
size $O_D (n^(3(D^2+1)))$ for $n>D^2(D+1)$, with the union over all
strengths inside the bound.

#pagebreak()
= Separation and the small arrays

*Separation by forms.* For a point outside $Y$, a general projective
two-plane through it misses $Y$. Project to the projective plane
from a line in that two-plane missing the point. Its fiber at the
chosen image misses $Y$. The image of $Y$ has degree at most $D$
by counting intersections with a general line. Pull back its equation
(or a separating line for a constant image) and multiply by linear
forms nonzero at the point to reach degree $D$.

*Fixed strengths, all sizes.* For one strength assignment the count
of residual curves of degree $D$ is bounded by a polynomial in $n$
for every fixed $D$, without a size restriction. Here is a separate
bound for the small sizes. In fact the number of irreducible curves
of any degree containing infinitely many physical equilibria for
fixed $p,q$ is at most
$ 4^n sum_(k=1)^(n-1) (3k+1)^2 . $

The order $k$ of the field at an equilibrium is between one and
$n-1$. For the upper bound take a complex null direction $v$ such
that the numbers $v dot (x-p_i)/norm(x-p_i)^2$ are nonzero and
distinct. The inverted displacements are nonzero and distinct, and
the null cone is irreducible and spans the space, so finitely many
hyperplanes can be avoided. In the Taylor expansion of $V(x+t v)$
the terms of orders one through $n$ cannot all vanish, by the
Vandermonde determinant on these numbers with nonzero weights
$q_i/norm(x-p_i)$ and nonzero binomial coefficients.

At order $k$ the scalar partial derivatives of $F$ of order $k-1$
vanish, with gradients spanning at least two dimensions. Otherwise
the nonzero symmetric tensor of order $k+1$ of $V$ would be supported
on one real direction by symmetry. That contradicts its zero trace
from harmonicity.

Adjoin $n$ variables $r_i$ with $r_i^2 norm(x-p_i)^2=1$, using
the complex bilinear square and the positive branch at physical
samples. The derivative constraints have degree at most $3k+1$.
The field starts in degree four, and differentiation replaces the
ordinary derivative by
$ partial_(x_j)-sum_i (x_j-p_(i j)) r_i^3 partial_(r_i) . $
Each step adds at most three to the degree.

#pagebreak()
= Counting components and counting points

Take an arbitrary finite collection of distinct curves under consideration.
Choose infinitely many distinct samples of a single order $k$ on each
curve, selecting countable subsets. For each $k$ choose two real
linear combinations of the order-$(k-1)$ derivative constraints with independent
gradients at all the selected order-$k$ samples. Each requirement
excludes a proper algebraic subset of coefficient space, so their
countable union is null. Independence here is on the reciprocal-distance
graph. In the ambient space include the $n$ quartics, whose derivatives
in the $r_i$ variables are invertible.

Each selected point is therefore smooth of complex dimension one
for the intersection of the $n+2$ equations. By the projective Bézout
inequality the number of its one-dimensional components is at most
$4^n (3k+1)^2$, even in the presence of other components. For this
inequality, intersect successively, retaining components contained
in the next hypersurface and applying ordinary hypersurface Bézout
to the others. One component contains infinitely many of the samples
from a given curve. The closure of its image by $x mapsto [D_x]$
must equal that curve, since distinct irreducible curves have only
finite intersection. Summing gives the claimed bound. For
$n<=D^2(D+1)$ it is simply a constant depending on $D$.

== Isolated zeros on an arbitrary curve

*Theorem.* On any complex irreducible projective curve $Y subset Q$
of degree $D$, there are at most $10 n^3 D^2$ physical equilibria
isolated among the equilibria on the curve. In particular this counts
all spatially isolated equilibria there. There is no rational
parametrization assumption. The argument is a meromorphic version of
the #link("../proofs/Max/Hypotheses/PolyMax/Curve/Bound.lean")[Wronskian and Rolle method]
for real parameters.

We may suppose $Y$ is real, since otherwise all real points lie in
its intersection with its conjugate and their number is at most $D^2$.
Discard a curve with no physical points. Let $X$ be its smooth
normalization, of genus $g$. We use the standard
#link("https://stacks.math.columbia.edu/download/curves.pdf")[algebraic curve facts]
that the canonical degree is $2g-2$ and
$g<=(D-1)(D-2)/2$, by birational plane projection and the plane
genus formula. The following details also handle singular real points.

#pagebreak()
= A global Wronskian divisor

A generic plane projection of a projective curve preserves its degree
and is birational. Indeed the projection center misses the curve and
meets at most finitely many secants joining distinct points, counting
pairs. For each fixed pair, meeting its line imposes two conditions
on the center and the pairs have dimension two. This gives finite
generic fibers of the incidence projection, or none. The image plane
curve has arithmetic genus $(D-1)(D-2)/2$. Normalizing subtracts
the sum of the local defects, each at least one at a singular point.
The singular points of the original curve map into singular points
of this plane model, since a finite birational map is an isomorphism
over the normal locus. The projection can separate the finitely many
original singular points. Thus at most $D^2$ real points can fail to
have real preimages on $X$.

Write $z=(a,v,b)$ in homogeneous coordinates. In a scalar projection
along $u in RR^3$, the field on the physical chart is a sum of
$ f_i=A_i B_i^(-3/2), quad
   A_i=(q_i u dot (v-a p_i))/a, quad B_i=(g_i (z))/a . $
Both quotients are meromorphic on $X$. Each $A_i$ has polar degree
at most $D$, and zeros and poles of each $B_i$ together have degree
at most $2D$. On the real chart off the sites use the positive roots.

For any ordered $k$ columns, let $W_k$ denote their Wronskian of
orders zero through $k-1$ in a local parameter $t$. Then
$ W_k (product_(i " chosen") B_i^(3/2)) (d t)^(k(k-1)/2) $
is a global meromorphic differential of the indicated order.
Parameter changes give triangular row operations with the indicated
diagonal product. The half powers cancel column by column. The
entries after this multiplication are generated from $A_i$ by
$ h mapsto h' - 3/2 (B_i'/B_i) h . $
At derivative order $r$ the polar divisor is bounded by the original
polar divisor of $A_i$ plus $r$ times the reduced union of the poles
of $A_i$ and the zeros and poles of $B_i$. This union is contained
in $a=0$ or $g_i=0$, of total degree at most $2D$. Hence the
determinant has polar degree at most $k D+2D k(k-1)$. Unless
identically zero the differential has at most
$ k D + (2D+g-1) k(k-1) <= 2 D^2 k^2 $
zeros, counted with multiplicity.

#pagebreak()
= One Rolle budget across all real branches

The real normalization consists of at most $g+1$ circles by
#link("https://huisman.perso.math.cnrs.fr/rech/publications/rts.pdf#page=11")[Harnack’s inequality].
Remove zeros of $a$ and the $g_i$, cutting any remaining circle once
away from a chosen finite sample. There are at most
$ J_0=g+1+(n+1)D<=3n D^2 $
open intervals. Choose $u$ so the scalar field $f=sum f_i$ is not
identically zero on any interval containing a selected isolated
equilibrium. This excludes at most one proper linear subspace per
interval since the normalization map is nonconstant. Ignore intervals
without selected points.

Choose a maximal independent sublist of the $f_i$ on one remaining
interval. It has the same property on all of them by the global
Wronskian formula, including for any enlarged list. Here independence
is over constants. Independent analytic functions have a Wronskian
not identically zero, as seen by reducing their Taylor series to
distinct leading orders and taking the resulting Vandermonde
determinant. Renumber the sublist first and take $W_0=1$.

On each interval let $m<=n$ be minimal with $f$ in the span of the
first $m$ columns. Put $U_k$ equal to $W_k$ with the last column
replaced by $f$. Then $U_m$ is a nonzero constant multiple of $W_m$.
For $k<m$ the two-minor determinant identity gives
$ (U_k/W_k)'= W_(k-1) U_(k+1) / W_k^2 . $
Indeed differentiating either determinant changes only its last row.
Apply the complementary two-row, two-column minor identity to
$U_(k+1)$ with the last two rows and columns distinguished.
The quotient is independent of local parameter.

Writing $Z$ for distinct zeros on the interval, Rolle between the
zeros of $W_k$ gives
$ Z(U_k)<=Z(U_(k+1))+Z(W_(k-1))+2 Z(W_k)+1 . $
One copy of $Z(W_k)$ allows interval cuts and the other counts
coincident zeros. These bounds apply first to finite samples of the
zeros, so no endpoint finiteness is required. Iterate from $U_1=f$
and sum. Each $W_k$ costs at most three times its global budget, even
when $m$ varies. Including real points missed by normalization gives
$ D^2+n J_0+3sum_(k=1)^n 2 D^2 k^2 <= 10 n^3 D^2 . $

#pagebreak()
= Quantitative uses and an obstruction

*Branches.* The interval argument also counts all isolated parameter
zeros on the real normalization, whether or not a different branch
at the same point consists of equilibria. On any interval, either the zeros are isolated or the entire interval
consists of equilibria, by analyticity.
For a residual curve the removed whole lines and circles each take
at most $D$ further points out of its normalization. They are cut
out on the physical chart by two independent linear equations in
the lifts and at least one does not vanish identically on this curve. Thus the residual samples on one curve are covered by at most
$ 10 n^3 D^2 + 3n D^2 + D n(n-1)/6 $
connected pieces, each a point or the image of an interval. A cut
of a closed circle to use Rolle need not create a missing equilibrium.
For instance choose a nonzero point on a nonidentically zero branch
and retain the entire circle on a zero branch.

Combined with the bounded-degree list this bounds the number of
such pieces needed for the residual curves of any fixed bounded
degree by a polynomial in $n$ for fixed strengths.

*Two independent equations.* In the lifted quadric, two equations
of degrees at most $s>=1$ with proper one-dimensional intersection
give curves of total degree at most $2s^2$ by Bézout. Therefore at
most $40 n^3 s^4$ isolated spatial equilibria can satisfy both.
For example this applies to all regular equilibria on the intersections
of any polynomial list of pairs of such cuts of polynomial degree.
The cuts may depend on the strengths.

*Why that dependence can matter.* Even for fixed affinely spanning
sites, varying just positive strengths lets regular equilibria sweep
out an open set. Take a tetrahedron of sites and an interior point
$x$ close to an interior edge point away from all sites. Assign
its positive barycentric coordinates $lambda_i$ and set
$q_i=lambda_i norm(x-p_i)^3$. This gives equilibrium. Its Jacobian
$ sum_i lambda_i (I-3 u_i u_i^T), quad u_i=(x-p_i)/norm(x-p_i), $
approaches $I-3 u u^T$ for the edge direction $u$, an invertible
matrix. Assign tiny positive barycentric weights to any extra
sites and adjust the four coefficients by affine independence.
Equilibrium persists exactly with the adjusted strengths, and all
inequalities persist on an open set. No finite list of proper
algebraic cuts fixed by these sites can contain all such points.

#pagebreak()
= Scope and verification

*Isolated roots.* The proof starts with infinitely many samples on a
single carrier for one strength assignment. Passing to a critical
level, and then projecting to a varying ratio, both use this hypothesis.
The algebraic specialization argument does not supply a polynomial threshold
for replacing an infinite sample by a finite one. Cutting at many
different nearby levels would need a new argument producing a common
identity or controlling the degrees in that projection.

For instance, positive charges on a line give at least $n-1$ distinct
simple roots, one in every gap. The axial component decreases strictly
from positive to negative infinity in each gap and the two transverse
derivatives are positive. Yet no rank-three active array can give a
carrier. Here the site lifts and infinity are all in a space of
dimension at most three. The carrier count alone measures neither
the number of isolated zeros nor the number of residual components
within one surface. There is also no assertion that every residual
component lies on a plane or sphere.

*Lean coverage.* The files are in
`MarkedSite/Components`, under the namespace `Components.Carrier`.

- #link(src+"Count.lean")[`bound`] proves the sextic inequality for
  arbitrary injective nonempty finite site arrays and the union over
  all nonzero strengths, including both choices of active level.
- #link(base+"Carrier.lean")[`quartic`] gives $5n^4$ for full rank.
  #link(src+"Anchors.lean")[`full_of_variation`] supplies this
  hypothesis from distance and linear projection variation.
- #link(src+"Cut.lean")[`contact_of_ratio`] works on an arbitrary
  additional closed scale-invariant cut defined by one polynomial.
  The simultaneous equations on pages eleven to thirteen are on paper.
  #link(src+"Pair.lean")[`select_pair`] is the two-contact
  dimension argument.

The checked route first discards the finite set of
#link("../proofs/Max/Hypotheses/Electrostatics/Ordinary.lean")[nonexceptional equilibria],
where $sum_i q_i/norm(x-p_i)^3 != 0$. It uses
#link(src+"Sample.lean")[one free inversion center] to turn the extra
label at infinity into an ordinary site, and works with the resulting
zero level. The direct contact proof above, the incidence estimate,
improved counting factors, the two-box example and all the extensions
from page eleven on are paper arguments.
