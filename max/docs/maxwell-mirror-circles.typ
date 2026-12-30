#set document(title: "Arbitrary perturbations of Coulomb circles and mirror arcs")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let mm = link("maxwell-mirror-motion.typ")[the mirror motion note]
#let cc = link("maxwell-contact-curves.typ")[the contact curve argument]
#let cast = link("https://arxiv.org/pdf/2510.11865#page=6")[Castelnuovo's bound]
#let PP = math.bb("P")
#let grad = math.nabla
#let ord = math.op("ord")
#let deg = math.op("deg")
#let re = math.op("Re")
#let av = math.bb("E")

= Arbitrary motions near equilibrium circles

Take $n>=1$ distinct real sites in three dimensions and
nonzero signed real strengths. Use the potential
$
                      V(x)=sum_i q_i/norm(x-p_i) .
$
An equilibrium is an off-site point with $grad V=0$.
Consider an arc of a real circle or straight line consisting
of equilibria. The following estimates concern births of
isolated equilibria near such arcs under *arbitrary*
sufficiently small real changes of all the data.

*Circle theorem.* Assume no three sites are collinear and
no five concyclic. Let $K$ be any compact subset of the
union of all these arcs at points where the Hessian of $V$
has rank two. There are neighborhoods of $K$ and of the
given array such that every array in the latter has at
most
$
                             C n^C                            quad (1)
$
isolated equilibria in the former, with absolute $C$.

*Mirror theorem.* Instead take the cancelling array of
#mm, with $n=2N$, no two whole pairs on a line and no three
whole pairs on a circle. Take any compact subset of its
rank-two equilibria on the mirror. Under the same meaning
of sufficiently small perturbation the count is at most
$
                         C n^2 2^(n/2) .                      quad (2)
$
Here the projected degree restriction of that note is
removed. The circle part still costs only a polynomial.

Both results also bound the total multiplicity of isolated
complex zeros locally on the physical branches. No condition
on the relative rates of motion is imposed. All the estimates
are on paper. They are local in both parameter and physical
space, with no prescribed size of the neighborhoods.

#pagebreak()
= How the two results fit together

Use $B$ and $Q$ of #mm. Thus $B$ has signature $(1,4)$,
$
 B((h,y,w),(h',y',w'))=h w'+h'w-2y dot y', quad
 X(x)=(1,x,x dot x),
$
and $Q$ is the null quadric in $PP^4$. For a site $p$,
$B(X(p),X(x))$ is the squared distance. The degree of a
projected arc is that of its irreducible complex projective
closure in $Q$.

On a cancelling mirror $S$, either a plane with reflection
or a sphere with inversion, each of the $N$ pairs contributes
zero potential on $S$. The spatial gradient vanishes just at
the zeros of the normal derivative. Rank two means the latter
has a simple zero on $S$. Under perturbation, #mm proves (2)
for the arcs of degree greater than $10 000 N$. The first
part below gives a gap in the degrees of these arcs. For
large $N$ the only ones still to treat have degree two.

Whether or not the array has a mirror, an equilibrium circle
under the hypotheses of (1) forces a decomposition into
quartets. Each quartet separately has the whole circle of
equilibria. A line is included by using its projective conic.
The same decomposition holds in the conic case of (2).

We give a normal form for perturbing these quartets.
Each first moves its own circle, with three further
coordinates measuring departures from having such a circle.
There can be first-order cancellations even outside the
family with a common mirror. A quadratic comparison detects
all but one pattern of relative motion. A cubic comparison
then suffices, even with arbitrarily many scales in the
data. Its crucial input is the four-node recurrence for
moments of a single angular coordinate.

#pagebreak()
= A degree gap on a mirror

Use the notation of #mm, pages three to five. The mirror
$S$ is a smooth quadric surface in a projective three-space.
Its normal equation on the physical branches is
$
           sum_(i=1)^N c_i/r_i^3=0, quad r_i^2=g_i ,         quad (3)
$
where $c_i!=0$ and $g_i$ are linear forms restricted to $S$,
using the affine frame $h=1$. Every three forms are
independent. Each pair has two transverse common zeros, a
nonreal conjugate pair away from $h=0$, with no third form
vanishing. These facts use only the two exclusions on whole
pairs in (2).

Let $C$ be the projected closure of one of the simple arcs
and let $d=deg C$. A line cannot contain this real arc since
the real quadric surface has signature $(1,3)$. Assume
$d>=3$ and write $Y$ for the normalization, of genus $g$.
The conditions on the following pages are derived directly
from (3). We will not assume that the sufficient interpolation
conditions of (6) in #mm are necessary.

Group the labels by the square classes of $g_i/h$ in
$CC(C)$. Terms of (3) in each class must sum to zero
separately. Indeed in the field generated by the continued
roots they belong to distinct characters of the sign
automorphisms for distinct classes. A quotient of two radicals is
fixed by all automorphisms exactly when its square is
a square in the base field.

A class cannot be a singleton. Two terms cancelling would
give $g_i/g_j$ constant, putting $C$ in a plane section,
also impossible. Thus every class has at least three
labels. All zeros of every $g_i$ on $Y$ have even order.
Otherwise the parity rule for quotients forces all the
forms in that class to vanish at the same point.

#pagebreak()
= Counting contact orders

Call a zero of a $g_i$ a contact. Exactly two labels
$i,j$ occur and they belong to the same square class,
by the separate cancellations on page three. They have
the same order $a$ because the other terms stay bounded
in a nonvanishing frame, after multiplying (3) by the
common factor for a change of frame. We have
$
                         sum a=N d/2, quad a>=2,              quad (4)
$
summing over points of $Y$.

Since $g_i,g_j$ are coordinates on $S$ at the projected
contact, the local map into $S$ varies only at order $a$.
Of the two rulings $S -> PP^1$, choose the one of smaller
degree on $C$. Both are nonconstant and the sum of the
degrees is $d$. The ramification on $Y$ includes at least
$a-1$ per contact, so Riemann–Hurwitz gives
$
                   g >= 1-d/2 + N d/8.                        quad (5)
$

Join labels that occur together at a contact and let $b$
be the largest size of a connected component of this graph.
There are at most $N(b-1)$ projected contacts since each
edge supplies at most two. At such a point $P$, put
$m_P=sum_(Y " over " P) a$, the multiplicity of $C$ there.
The arithmetic genus of $C$ on the quadric is at most
$(d/2-1)^2$ by bidegree. Blowing up these distinct points
lowers arithmetic genus by $sum_P binom(m_P,2)$ by
adjunction. Since the strict transform is integral,
$
 frac(d^2,4) >= sum_P binom(m_P,2)
     >= frac(1,4) sum_P m_P^2
     >= frac((N d/2)^2,4 N(b-1)).
$
Here $m_P>=2$ and the last step is Cauchy–Schwarz.
Consequently $b>=1+N/4$.

#pagebreak()
= A linear series from the radicals

Work in a connected component of size $b$, all in one
square class. For each of its labels let $Z_i$ be half
the zero divisor of $g_i$. These divisors of degree $d/2$
are linearly equivalent via the square roots of the
ratios $g_i/g_j$. Thus we have sections $s_i$ of one
line bundle on $Y$ with $s_i^2=g_i$, identifying the
square bundle with the hyperplane bundle. For example
take the canonical section for the first divisor and
multiply it by the square roots of the ratios to the
first form.

There is at most one independent linear relation among
the $s_i$. At a contact of $i,j$, trivialize the bundle
by taking the local square root of a frame pulled back
from $S$. The two sections start at order $a/2$, while
all others are constant up to errors of order $a$.
Comparing coefficients of order $a/2$ determines the
coefficient of $s_j$ in the relation from that of $s_i$.
Use connectivity.

For $N>=40 025$, there is no base point and the map by
these sections has nondegenerate image in its span of
dimension $r>=b-2$. Its degree $e$ onto this image is
at most two. Indeed squaring and retaining any three
coordinates recovers projection by three $g_i$. This is
projection of the quadric from an exterior point, since
the forms have no common zero on $S$. It has degree two
and a smooth branch conic.

Write $g'$ for the genus of the normalized image.
Its projective degree is $d/(2e)$. By #cast applied in
its span,
$
                    g' <= frac((d/(2e))^2,2(b-3)).
$
Here we used the consequence $g'<=D^2/(2(r-1))$ for
an integral nondegenerate curve of degree $D$ in $PP^r$,
obtained by maximizing the usual quadratic bound.

#pagebreak()
= Closing the degree estimate

If $e=1$, then $g=g'$. If $e=2$, the normalized image is
also the normalization of the projected plane curve under
the three $g_i$, by degrees of maps. That plane curve
has degree $d/2$ and is distinct from the branch conic,
since the map on $C$ has degree two. Ramification of the
double cover on normalizations can occur only at zeros
of the branch quadratic pulled back from the plane. The
total ramification is at most $d$, so $g<=2g'+d/2$.
In both cases we may use
$
                    g <= frac(d^2,8(b-3)) + d .
$
Together with (5) and $b>=1+N/4$ this gives
$
       d >= (b-3)(N-12) >= (N/4-2)(N-12) >10 000 N            quad (6)
$
for $N>=40 025$.

For such $N$, (2) now follows from #mm for nonconics and
from the conic bound below. The conic subcollection is
finite. Where the normal derivative has a simple zero,
the local arc is unique, so the conic and nonconic parts
are relatively open and closed in the given compact set.

For the bounded remaining $N$ a uniform count depending
only on $N$ suffices. At physical points of $K$ on the
base array the Hessian has rank two. It therefore has
rank at least two in sufficiently small neighborhoods
for all nearby arrays. The same implicit graph argument
as on page eleven of #mm shows an isolated real zero is
isolated on the complex physical sheet there. Adjoining
one nonzero square root per site gives a polynomial system
after clearing denominators, with degrees bounded in terms
of $N$. Affine Bézout on the isolated zeros suffices for
these finitely many values of $N$.

#pagebreak()
= Which configurations support a conic?

Let the real equilibrium arc lie in a smooth conic
$
                Q ∩ PP(L), quad L=E^perp ,
$
where $E$ is a negative two-plane. Every ordinary circle
or line has this form by the coordinates on page two.
Conversely, an irreducible degree-two arc in $Q$ spans
a plane with underlying real three-space $L$ of signature
$(1,2)$, and gives a circle or line. Choose the time
orientation containing the vectors $X(p_i)$ as future null
vectors. Take $-B$ as the Euclidean form on $E$.

No site lies on the conic. Indeed the potential is
constant on the arc. If a site were on the same circle
or line, analyticity would propagate this constant along
an interval up to a pole, which is impossible. Hence
uniquely
$
 X(p_i)=lambda_i (P_s+e_i), quad lambda_i>0, quad
 B(P_s,P_s)=1, quad norm(e_i)=1 ,
$
where $P_s in L$ is future and $e_i in E$. Group sites
by the common value $P_s$, and put
$
     a_i=q_i/sqrt(lambda_i), quad g_s (Y)=B(P_s,Y)
                   quad (Y in L).
$
In this part $g_s$ refers to a group on the conic. It has
two simple conjugate zeros there, disjoint from those of
the other groups. Indeed its orthogonal plane in $L$ is
negative definite and two distinct future unit vectors
have a negative line as common orthogonal. The sites of
a group are all on the circle or line defined by the
three-space spanned by $P_s$ and $E$.

We shall use the following pattern, calling each group
a *resonant quartet*. It has four labels, and
$
            sum_(i in s) a_i=0, quad
            sum_(i in s) a_i e_i=0.                         quad (7)
$
We also require that the zeros of each $g_s$ on the conic
avoid $h=0$.

#pagebreak()
= Verifying the quartet pattern

First assume no three sites collinear and no five
concyclic. On the real conic the potential is constant
and equals
$
            sqrt(h(Y)) sum_s frac(sum_(i in s) a_i,sqrt(g_s (Y))).
$
Except when $g_s$ is proportional to $h$ on $L$, its two
zeros avoid $h=0$ by conjugation. Continuation up to such
a zero forces $sum_(i in s) a_i=0$, as only that group
could diverge. The normal derivative then forces its
vector sum to vanish as well. In detail, divide the
spatial potential by $sqrt(h)$ in a local frame. Its
transverse differential along $E$ on the conic has
coefficient
$
                       frac(1,2) sum_s
                frac(sum_(i in s) a_i e_i,g_s (Y)^(3/2)).
$
The correction from differentiating $sqrt(h)$ is regular
at the indicated zeros since the physical potential is
constant there by continuation. Again only one group
can diverge.

There is at most one exceptional group with $g_s$
proportional to $h$. Its site three-space contains the
null vector representing infinity, since $h=B((0,0,1),-)$.
Its sites are therefore on a line and there are at most
two. All other groups already have zero potential and
gradient along the conic by the two equations in (7). One site
cannot give an equilibrium and two can give equilibria
only on their joining line. The present conic is not a
line since $h|_L$ is proportional to a timelike form.
This rules out the exception.

Within a group the $e_i$ are distinct unit vectors. Any
three are affinely independent, so the two relations
require at least four sites. The hypotheses allow at
most four. This gives exactly the stated pattern.

#pagebreak()
= Conics on a cancelling mirror

For the mirror hypotheses we can argue directly with
(3). Each mirror pair belongs to one common group on the
conic since the reflection fixes $L$ pointwise. In (3)
the distance forms within a group are positive multiples
of $g_s$ on $L$. Distinct $g_s$ have disjoint zeros, hence
each group must cancel in (3), by continuation as on
page eight. This uses the homogeneous equation after
a change of frame, even at $h=0$.

There must be at least two mirror pairs per group. Their
sites cannot be on a line, and a circle cannot hold three
whole pairs. Thus there are four sites in the group and
$g_s$ cannot be proportional to $h$. The group has zero
potential on the mirror by pairing, and zero spatial
gradient on the conic by (3). This gives both relations
in (7) by evaluation and transverse differentiation.

== Finiteness

In either setting one quartet determines the candidate
conic uniquely. To see this, the four vectors $X(p_i)$
of a quartet have rank three with a unique relation up
to scale. Its coefficients are
$
                            q_i/lambda_i^(3/2)
$
by (7). Thus the positive $lambda_i$ are fixed up to
common scaling by the sites and strengths. The differences
of $X(p_i)/lambda_i$ span $E$, recovering $L$. In
particular, by using the quartet containing the first
site, there are at most $binom(n-1,3)$ candidate conics.

We now fix one conic with the quartet pattern. Distinct
such conics cannot meet at a point with rank-two Hessian.
The implicit graph of two independent gradient equations
is locally unique, and two regular conic arcs in it would
coincide. Consequently a compact rank-two set as in (1)
or the conic part of (2) can be handled one conic at a
time on compact sets.

#pagebreak()
= Potential of one resonant quartet

For future null $X$ in our local frame the contribution
to the physical potential is
$
       sqrt(h(X)) sum_(i in s)
            frac(a_i,sqrt(B(P_s+e_i,X))).
$
Here $h(X)>0$. In a negative orthonormal basis of $E$,
let $u$ denote the component of $X$ in $E$, so
$B(e_i,X)= -e_i dot u$. With $D=B(P_s,X)$, expansion
at $u=0$ gives, after removing $sqrt(h(X))$,
$
 D^(-5/2) Q_s (u)+ D^(-7/2) J_s (u) + O(norm(u)^4),          quad (8)
$
where the two polynomials are
$
 Q_s (u)=frac(3,8) sum_(i in s) a_i (e_i dot u)^2, quad
 J_s (u)=frac(5,16) sum_(i in s) a_i (e_i dot u)^3 .
$
The constant and linear terms vanish by (7). The quadratic
form $Q_s$ is traceless by that same identity. It is nonzero.
Otherwise the four weights annihilate every polynomial of
degree at most two at four distinct points of the unit circle.
For each point a product of two lines through the others
contradicts this. Hence $Q_s$ is nonsingular with two
orthogonal real null lines.

In particular the gradient of the single quartet vanishes
on the conic, with Hessian of rank two at each finite real
point of the conic. Indeed directions in $E$ give two
independent transverse coordinates and (8) gives their
Hessian block, while the tangent is in the kernel. For
the sum of the quartets the same rank condition at a
point $Y$ of the conic is exactly nonsingularity of
$
                     sum_s g_s (Y)^(-5/2) Q_s .              quad (9)
$
The real traceless form in (9) need only be nonzero.
We work on compact subsets where this holds.

#pagebreak()
= Analytic coordinates for nearby data

The resonant quartets near a given one are parametrized by

+ A nearby splitting into an orthogonal negative two-plane
  and its three-dimensional complement, six parameters.
+ A future unit vector in the complement, two parameters.
+ Four angles in the negative plane.
+ The overall scale of the four $a_i$ obeying (7), one
  parameter. The relation is unique up to scale.

The parametrization is real analytic in local frames.
A future null vector $Z=P+e$ gives the actual site by
normalizing $X(p)=Z/h(Z)$, and the actual charge is
$a/sqrt(h(Z))$. We only use a neighborhood of finite sites.

These thirteen parameters give independent velocities.
Suppose the array velocity is zero. The critical conic of
the single quartet persists along this family. Its motion
at every finite point must be tangent to the old conic, by
differentiating the zero gradient and using the rank-two
statement on page ten. Writing the moving three-space as
a graph from $L$ to $E$, its graph velocity must therefore
vanish on the conic and hence on $L$. With zero velocity
of the splitting, the remaining data are recovered smoothly
from the sites and strengths by the decomposition on page
seven, so all velocities are zero.

Allow three further parameters, moving just one member's
$P$ in the future unit surface of the complement and its
coefficient $a$. At a conic point $Y$ the resulting first
potential variation divided by $sqrt(h(Y))$ is
$
     frac(A_s (Y), g_s (Y)^(3/2)), quad
     A_s (Y)=dot(a) g_s (Y)-frac(a,2) B(dot(P),Y).
$
Here $A_s$ runs freely through the three linear forms on
$L$, since $dot(P)$ runs in the tangent two-plane. The
thirteen preceding velocities all give zero variation on
the conic by its persistent zero potential and gradient.
The inverse function theorem now gives local coordinates
for arbitrary perturbations of the quartet.

#pagebreak()
= Moving frames

Take any sequence of arrays tending to the given one.
For each perturbed quartet use the preceding coordinates.
Refer to the thirteen-parameter part alone as the
comparison quartet. Denote by $eta$ the maximum norm of
the three extra coordinates over all quartets. When $eta$
is divided by a scale $T$ with $eta=O(T)$, pass to limits
of these coordinates divided by $T$. To first order after
division by $T$, the potential difference from the sum
of the comparisons, along the original conic and after
removing $sqrt(h)$, is
$
                 sum_s A_s (Y) g_s (Y)^(-3/2) .              quad (10)
$
The forms are those on page eleven for the limiting extra
coordinates. In particular if all vanish, $eta=o(T)$.

Choose a moving Lorentz frame tending to the original
one which makes the first comparison splitting exactly
$L ⊕ E$. Such frames are obtained by choosing local
orthonormal bases. In these coordinates the spatial
chart still uses the physical factor $sqrt(h(X))$ with
$h$ pulled back by the frame change, tending to its
original value. Formula (10) is unchanged in the limit.

For a comparison quartet write the three-space as a graph
of a real linear map
$
                B_s : L -> E, quad B_1=0, quad
                delta=max_s norm(B_s).
$
Use fixed Euclidean norms for coordinates. The $B_s$ here
are maps, distinct from the bilinear form $B$. If both
$delta$ and $eta$ vanish, the whole conic of equilibria
persists in this frame. By (9) and an implicit graph there
are no isolated zeros nearby. We can omit such arrays.

Below all little-oh estimates are along subsequences. On
any sufficiently small complex chart around a point of
the chosen compact set the estimates are locally uniform
in the conic parameter. The convergences are holomorphic,
so may be differentiated on smaller disks.

#pagebreak()
= Spatial chart and transverse variables

Let $Y=Y(t)$ parametrize the conic locally by a nonvanishing
null frame in $L$, real future on the real axis. For a
fixed future timelike $T_0 in L$ write
$
         X=Y+phi(t,w) T_0 + w, quad w in E,
              quad phi(t,w)=O(norm(w)^2).
$
Solve $B(X,X)=0$ near zero by $B(Y,T_0)>0$. This is a
local projective chart, also in the moving frame. The
actual physical coordinates are analytic since $h(X)$
stays nonzero.

For the comparison quartet the components in its own
negative plane are
$
 u_s = Lambda_s (w-B_s (Y+phi T_0)), quad
 Lambda_s=(I-B_s B_s^*)^(-1/2),                             quad (11)
$
where $B_s^*:E->L$ is the adjoint for the Euclidean
metric on $E$ and $B$ on $L$. Indeed the negative plane
is the graph $v mapsto B_s^* v+v$. Its negative metric
has matrix $I-B_s B_s^*$, giving (11) by orthonormalizing.
Use (8) in these frames with $D_s=B(P_s,X)$ for the
moving comparison center. The forms there vary smoothly
and $D_s$ tends to $g_(s)(Y)$ as the arrays converge and
$w$ tends to zero.

Write $V(t,w)$ for the perturbed physical potential. Solve
$partial_w V=0$ locally for $w=w_*(t)$ by (9). This graph
tends to zero and satisfies
$
                      w_*=O(delta+eta).
$
Indeed at $w=0$ the two equations have this bound by
(8) and (11), and the transverse derivative is uniformly
invertible nearby. The remaining equation is the derivative
in $t$ of $V_*(t)=V(t,w_*(t))$. As in #mm, orders in this
one variable count complex multiplicities. Estimates
for the comparison error of size $O(eta)$ also apply to
its derivatives by analyticity in all variables.

#pagebreak()
= The first comparison

Set $T=max(eta,delta^2)>0$. Pass to limits
$B_s/sqrt(T) -> L_s$ and use (10) at this scale. In the
following expressions use the original $Q_s$, also as
symmetric matrices. Put
$
     d_s=L_s Y, quad f_s=g_s (Y)^(-5/2), quad
     z=(sum_s f_s Q_s)^(-1) sum_s f_s Q_s d_s .
$
Then
$
    frac(V_*,T) -> sqrt(h(Y)) sum_s f_s
                     (g_s (Y) A_s (Y)+Q_s (z-d_s)).         quad (12)
$
Indeed for $w=sqrt(T) z'$ with bounded $z'$ the scaled
potential tends to the expression on the right with $z'$
in place of $z$, by (8), (10) and (11). The term of
degree three costs $O(sqrt(T))$ and all the derivative
limits in $z'$ hold too. The critical graph in these
rescaled coordinates stays bounded and tends to the
unique stationary point $z$ by (9).

== Continuation used for the comparisons

Use a homogeneous parametrization $Y(t)$ of the conic by
binary quadratics with real coefficients, future on the
real locus. For example in a Lorentz orthonormal basis
use $(u^2+v^2,u^2-v^2,2u v)$ in homogeneous coordinates
$[u:v]$. Work locally in an affine chart. The $g_(s)(Y)$
are positive quadratics on the real locus, with distinct
pairs of simple nonreal roots, none shared with $h(Y)$.

Thus signs of all the $f_s$ can be flipped independently
by continuation, keeping $sqrt(h(Y))$ unchanged. Use
loops about individual roots, avoiding the other zeros
and any poles of the algebraic expressions. The inverses
appearing in (12) are meromorphic on the continued
surface. Near a root of $g_i$ one summand dominates
with invertible matrix $Q_i$ for every signing.

#pagebreak()
= When can the first limit be constant?

Here and in the rest of the proof group indices can also
be denoted by $i,j$. Suppose (12) is constant on some
real interval under consideration. The identity continues
complex analytically. Near either root of $g_i$ we have
$z=d_i+O(1/f_i)$. The quadratic terms in (12) are bounded
there. Hence $A_i/g_i^(3/2)$ is bounded. Since $A_(i)(Y)$ is
a binary quadratic, vanishing to order at least two at
both roots forces $A_i=0$ as a form. This holds for all
$i$, so $eta=o(T)$ and $T=delta^2$ eventually.

Average the expression after removing $sqrt(h)$ over the
two signs of $f_i$. For each fixed choice of other signs
the quadratic contribution is analytic in $1/f_i$ at zero
and the average is
$
                 sum_(j!=i) f_j Q_j (d_i-d_j)+O(g_i^5).
$
Indeed the term $f_i Q_i (z-d_i)$ has a removable zero
there and the odd powers of $1/f_i$ cancel. The error is
uniform near the chosen root as the other factors stay
bounded. Subtract the corresponding average with the sign
of $f_j$ reversed. Since the continued value is unchanged,
$
                        Q_j (d_i-d_j)=O(g_i^5).
$
This binary form has degree at most four, so it vanishes
identically.

At least one $L_s$ is nonzero by the scale choice and
$L_1=0$. Each nonzero difference $L_i-L_j$ has image in
one null line of both $Q_i$ and $Q_j$. Indeed one of
the two linear factors must vanish identically on the
conic, which spans $L$. Comparing to the first group, all
the nonzero $L_s$ have image in a *single* null line of
$Q_1$. Otherwise their difference would have components
in both null lines of one of their forms, since a shared
null line fixes the perpendicular one. Comparing a zero
$L_s$ with any nonzero one now shows that all the $Q_s$
have the same two null lines.

#pagebreak()
= Coordinates for the remaining scales

Only in this last case do we need a second comparison.
Choose orthonormal coordinates in $E$ so all limiting
$L_s$ point along the second axis. Rotate this frame by
a further angle tending to zero so the *moving*
comparison $Q_1$ has exactly the coordinate null lines.
This is possible by its two simple null directions, and
preserves the preceding limits. Use (11) in the new frames.
Write
$
 B_s Y=(a_(s)(Y),b_(s)(Y)), quad
 alpha=max_s norm(a_s)=o(delta), quad b_s/delta -> l_s .
$
Here $a_s,b_s$ denote linear forms for the graph rows,
separate from the site coefficients $a_i$ of (7).
We have $a_1=b_1=0$. Not all the limiting forms $l_s$ agree.

Factor out the mixed coefficient $c_s$ of each moving
quadratic, tending to $c_s^0!=0$, and write
$
 Q_s (u) = c_s (u_1 u_2+beta_s (u_2^2-u_1^2)),
   quad J_s (0,u_2)= c_s gamma_s u_2^3 .
$
Thus $beta_1=0$ and $beta=max_s abs(beta_s)=o(1)$.
Put $gamma=max_s abs(gamma_s)=O(1)$ and
$
 R=max(eta,alpha delta,beta delta^2,gamma delta^3)
                                      =o(delta^2).           quad (13)
$
Use $delta>0$ throughout this case. Along a subsequence
with $R>0$ take limits
$
 frac(delta a_s,R)->A'_s, quad
 frac(delta^2 beta_s,R)->B'_s, quad
 frac(delta^3 gamma_s,R)->C'_s.
$
Use $A_s$ from (10) now at scale $R$. These new data
$A_s,A'_s,B'_s,C'_s$ cannot all vanish. Also
$A'_1=0$ and $B'_1=0$. We next explain why higher pure
powers in (8) cannot introduce an additional scale,
including when $R=0$.

#pagebreak()
= The four-node recurrence

In the comparison frame for a quartet form the moments
$
              m_k=sum_(i in s) a_i (e_i dot u^0)^k,
$
where $u^0$ here denotes the second coordinate unit
vector. By (7), $m_0=m_1=0$. By (8) and the definitions
on page sixteen, $abs(m_2)<=C beta$, $abs(m_3)<=C gamma$.
All higher moments satisfy
$
                   abs(m_k)<=C^k (beta+gamma), quad k>=4.    quad (14)
$
Indeed they obey the order-four linear recurrence from
the monic polynomial whose roots are the four second
coordinates, counting repetitions. Its coefficients are
bounded by the corresponding binomial coefficients.
No lower bound on separations of the projections is used.

If $R=0$, there is no comparison error and every first
row $a_s$ of the graph maps vanishes. In (11) the matrix
$Lambda_s$ is then diagonal, so $w_1=0$ gives $u_(s,1)=0$.
Now all the moments in (14) and the first four vanish.
The entire potential vanishes on $w_1=0$ by its convergent
series. On that surface the single equation
$partial_(w_1) V=0$ has nonzero derivative in $w_2$
near the given base point by (9). Hence a smooth critical
arc persists. It exhausts the zeros locally by uniqueness
of the transverse implicit graph. There is no isolated
birth.

For $R>0$, (14) gives a bound
$O((beta+gamma) abs(u_2)^4)$ for the sum of all pure
terms of degree at least four in $u_2$. Its derivative in
$u_2$ costs one power of $abs(u_2)$, with the same
small factor. These bounds hold with $D_s$ varying in
a compact neighborhood away from zero by the convergent
binomial series. Differentiating in $D_s$ does not cost
a power of $abs(u_2)$.

#pagebreak()
= Evaluating on the second axis

For $R>0$ evaluate the potential first with $w=(0,d)$
and $d=O(delta)$. By (11),
$
 u_(s,1)= -a_(s)(Y)+O(alpha delta^2), quad
 u_(s,2)=d-b_(s)(Y)+O(delta^3).
$
Indeed the off-diagonal entries of $Lambda_s$ are
$O(alpha delta)$ by the convergent matrix series, the
first diagonal correction is $O(alpha^2)$, and
$phi=O(delta^2)$. In particular $u_(s,1)=O(alpha)$.

At $d=delta z'$ for bounded $z'$, dividing the potential
by $R$ gives locally uniform convergence to
$
 sqrt(h(Y)) (sum_s A_s g_s^(-3/2) + sum_s h_s
        P_s (z'-l_s)),                                      quad (15)
$
where here and below argument $Y$ of linear forms is
understood and the new symbols denote
$
 h_s=c_s^0 g_s^(-5/2), quad
 P_s (v)= -A'_s v+B'_s v^2 + frac(C'_s,g_s) v^3 .
$
We use $P_(s)(v)$ only for this polynomial from now on.

To check the limit, (10) handles the comparison error.
In (8) the mixed quadratic term costs $O(alpha delta)$,
so replacing the two components by their leading values
costs $O(alpha delta^3)$. The first-coordinate square
costs $O(beta alpha^2)$. Both errors are $o(R)$.
All mixed or pure first-coordinate terms of degree three
and higher cost $O(alpha delta^2)=o(R)$. The higher pure
second-coordinate terms cost $O((beta+gamma) delta^4)$
by (14), again $o(R)$. In the remaining terms replacement
of $D_s$ by $g_s$ and of the moving $h(X)$ by $h(Y)$
makes an $o(R)$ error, since the terms themselves are
$O(R)$ before division.

#pagebreak()
= Transferring the cubic comparison

Let
$
          H=sum_s h_s, quad z=frac(sum_s h_s l_s,H).
$
By (9), $H$ is nonzero near each point under consideration.
On $w_1=0$ solve $partial_(w_1) V=0$ locally for $w_2=d$.
The limiting mixed Hessian is $sqrt(h(Y)) H$, so this is
an implicit graph and $d=O(delta)$. In fact
$
                               d/delta -> z .
$
This follows from the scaled gradient convergence on
page fourteen with $T=delta^2$. The limiting stationarity
equation in the first coordinate is
$sum_s h_s (d/delta-l_s)=0$.

At $(0,d)$ we have $partial_(w_2) V=O(R/delta)$ by (15)
and holomorphic differentiation in $z'$. Both gradient
components are thus $O(R/delta)$. Uniform local inverse
bounds for the transverse gradient give
$
                    norm(w_* -(0,d))=O(R/delta).
$
By Taylor expansion at $w_*$ the potential error is
$O((R/delta)^2)=o(R)$ by (13). Consequently $frac(V_*,R)$
has the limit
$
             sqrt(h(Y)) (sum_s A_s g_s^(-3/2)
                       +sum_s h_s P_s (z-l_s)).               quad (16)
$
As in (12), the expression comes from one subsequence
of the data for the whole compact set on the conic.
There is no bound from below on the small positive
quantity $R$. In particular an absolute fourth-order
Taylor remainder in the size of the original perturbation
would be insufficient for (16).

It remains to prove that (16) cannot be constant. This
step uses all the sign choices obtained by *continuing an
identity* on the conic. There is no summation of perturbed
root counts over sign choices.

#pagebreak()
= Comparing near one pole

Suppose (16) is constant on a real interval. At either
root of $g_i$, on each continuation,
$
                    z-l_i=O(1/h_i).
$
Thus $h_i P_i (z-l_i)$ stays bounded, even with the
extra factor $1/g_i$ in its cubic coefficient. As on
page fifteen this forces $A_i=0$ for every $i$.

Write $Delta_j=l_i-l_j$ and
$D=sum_(j!=i) h_j Delta_j$. Then
$
            z-l_i= -frac(D,h_i+sum_(j!=i) h_j).
$
Average the second sum in (16) over the two signs of $h_i$.
Its leading term is
$
       A'_i D+sum_(j!=i) h_j P_j (Delta_j).
$
The error is $O(g_i^4)$. Indeed the other groups and the
first two powers in $h_i P_i$ give holomorphic series in
$1/h_i$ with bounded coefficients near the contact.
Their error after averaging is $O(1/h_i^2)=O(g_i^5)$.
The cubic term of group $i$ costs $O(1/(g_i h_i^2))=O(g_i^4)$.

Now reverse the sign of $h_j$ for a single $j!=i$ and
subtract, as justified on page fourteen. We get
$
 Delta_j ((A'_i-A'_j)g_j + B'_j Delta_j g_j +
                       C'_j Delta_j^2)=O(g_i^4).
$
The left side has binary degree at most six and vanishes
to order four at each of two distinct points. Therefore
it is identically zero.

For $l_i!=l_j$ put $Delta=l_i-l_j$. Dividing through
and interchanging $i,j$ gives the two identities
$
 A'_i-A'_j+B'_j Delta + C'_j Delta^2/g_j=0, \
 B'_j-B'_i+(C'_i/g_i+C'_j/g_j) Delta=0.                      quad (17)
$

#pagebreak()
= The last possible cubic term

If every $C'_i=0$, (17) forces first the $B'_i$ and then
the $A'_i$ to agree across any two distinct levels of
$l_i$. There are at least two levels, so these coefficients
are all zero by the first group normalization. With $A_i=0$
this contradicts (13).

Suppose $C'_i!=0$. For every $j$ on a different level,
(17) forces $l_i-l_j$ proportional to $g_i$, by taking
the two poles. In particular $C'_j=0$, since $g_i,g_j$
are not proportional. No other index at level $l_i$
can have nonzero cubic coefficient either, by comparison
to one $j$ outside it. Thus $i$ is the unique such index.

There is only one level among indices with $l_j!=l_i$.
If they had two or more levels, their $B'_j$ would all be
equal by (17). Its second identity with $i$ would then
force their $l_j$ to agree. Level $l_i$ itself could still
contain other indices. We handle both sizes together.

Fix a $j$ outside that level, and write $l=l_j$,
$Delta=l_i-l$ and $b=B'_j$. Every index except $i$
has the same $B'$ value $b$, by the second identity in (17). Compare indices at
level $l$ to $i$ and any others at level $l_i$ to $j$. The first
identity in (17) then gives
$
                      A'_s+b l_s = A'_i+b l_i
$
for every index $s$. Also $B'_i=b+C'_i Delta/g_i$.
These equalities suffice for the contradiction on the
next page.

#pagebreak()
= Nonconstancy and the counting step

Write $a=A'_i+b l_i$. The contribution from the common
rule $A'_s=a-b l_s$, $B'_s=b$, $C'_s=0$ vanishes because
$
                (b z-a) sum_s h_s (z-l_s)=0 .
$
The only correction, from group $i$, gives
$
            sum_s h_s P_s (z-l_s)
             = frac(C'_i h_i,g_i) (z-l_i)^2 (z-l).
$
This is nonzero as a meromorphic expression. Indeed $z$
cannot agree identically with either level, since any
nonempty partial sum of $h_s$ is nonzero by independence
of the signs. But reversing all the signs together keeps
$z$ and $sqrt(h)$ fixed and negates the expression. If
(16) were constant it would therefore be zero. This is
the desired contradiction.

== Complexity on the real parameter line

We have obtained a nonconstant limit of the scaled reduced
potential, either (12) or (16). In either case it suffices
to bound the orders of zeros of its derivative on the
real locus where (9) is nonsingular and $h>0$. Two
standard affine parameter charts of the real projective
line suffice. In either one the formula is
$
                      sqrt(h) A(t)/B(t)
$
with $B$ nonvanishing on the chosen set. For (12) use
the square of the determinant of the matrix in the
definition of $z$. For (16) use $H^3$.
The derivative has the same orders there as
$
               h' A B + 2 h (A' B-A B').                    quad (18)
$
Here $h=h(Y(t))$ and primes in (18) denote derivatives.
This removes the inverses of the sums and the square
root at infinity. We count on the real parameter line,
without paying a factor per choice of radical signs.

#pagebreak()
= A real Wronskian bound

After expanding (18), collect by square-root parity. It is
a sum of at most $C n^C$ terms
$
              R(t) product_(s in I) sqrt(g_s (Y(t))),
$
where $R$ is rational of degree at most $C n^C$, without
real poles. Indeed (12) and (16) use a bounded number of
products of group sums after the indicated denominators
are cleared. Differentiation costs at most the additional
rational factors $g'_s/g_s$ for the radicals. The number
of group indices per expanded term stays bounded.

Choose a real basis from the nonzero summands, of size
$m<=C n^C$, ordered arbitrarily. Every Wronskian of an
initial segment of this basis is nonzero as an analytic
function by linear independence. Its total real zero order
is at most $C n^C$. To see this, factor the radical product
out of each column, leaving rational entries with a common
denominator and degrees bounded by a polynomial in $n$.
For one column, differentiating the rational part and
adding the logarithmic derivative of the radical product
at each step only requires a power $O(m+1)$ of the
original denominators times the $g_s$. The determinant
therefore has polynomial degree after clearing. The factored
radicals have no real zeros.

Delete the real zeros of these $m$ Wronskians. On each
remaining interval a nonzero linear combination has at
most $m-1$ zeros with multiplicity. Divide by the first
basis function and differentiate. The new successive
Wronskians are the old ones starting at size two divided
by the corresponding powers of that first function, by
the product rule. Use induction and Rolle's theorem.
At any deleted point the order of (18) is at most $m-1$
plus the order of the full Wronskian, by replacing a
basis column by (18) with nonzero coefficient.
Thus the sum over all intervals and deleted points is
polynomial in $n$.

#pagebreak()
= Return to the moving equilibria

For one conic, suppose the asserted local bound fails.
Choose arrays tending to the original one and count in
neighborhoods shrinking to the chosen compact subset.
We may take complex neighborhoods on the local sheet of
the positive distances. In any of the nonsingular charts
the graph obtained by the implicit function theorem is
unique, so any persisting interval of zeros also rules
out isolated real zeros in that chart.

Pass to the subsequences on pages twelve to nineteen.
The exact persistence cases contribute no isolated zeros
locally. Otherwise the same nonconstant expression (12)
or (16) is the limiting scaled reduced potential in all the
charts. These formulas agree on overlaps. Rescaling the
null representative $Y$ by a positive factor multiplies
$g_s$, the linear forms and the critical coordinate $z$
by the same factor. The right sides are invariant including
the $sqrt(h)$ factor. Thus changing the conic parameter
merely changes coordinates for the derivative orders.

At each derivative zero in the compact set, one Rouché
disk bounds the nearby complex multiplicity by that order
for all sufficiently late arrays. These finitely many
neighborhoods together with finitely many more free of
zeros cover the compact set, hence also the shrinking sets
eventually. The moving spatial charts converge and may
all be restricted to fixed smaller neighborhoods for this
argument. Page twenty-three gives a polynomial total,
contradicting failure of the bound. Summing over the at
most $binom(n-1,3)$ choices on page nine proves (1)
and the conic part of (2). Page six finishes (2).

These estimates do not control neighborhoods of points
where the Hessian is zero, including possible intersections
of critical arcs. They give no bound for unrelated roots
outside the chosen neighborhoods. To obtain a global
bound from such normal forms would also require control
of the limiting strata reached by arbitrary clusters,
including degenerations of the sites and strengths.
There is no uniform lower bound on the neighborhood
sizes in the argument.
