#set document(title: "Positive quadrature for the spherical Coulomb trace")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let old = link("maxwell-residual-curve.typ")[the residual curve]
#let ang = link("maxwell-angular-packets.typ")[the spherical detector]
#let law = link("maxwell-trace-moments.typ")[the Laurent moment law]
#let dg = link("maxwell-trace-obstruction.typ")[the complex degree theorem]
#let sg = link("maxwell-endpoint-signs.typ")[the endpoint example]
#let re = math.op("Re")
#let tr = math.op("Tr")

= Positive quadrature for the spherical trace

The #ang has a polynomial sum over the entire complex
Coulomb fiber. It is nonnegative on the real lifts and
detects a positive lift with only polynomial loss.
Could these identities, combined with two of the three
equations, control the total loss at nonreal positions?

We give a measure with exactly the same spherical sums
for every center and label set, the same total mass,
and the same two transverse equations. It assigns unit
mass to exponentially many *distinct* positive lifts.
The rest of the mass is at nonreal positions. One may
even use finite weighted sums. A second version puts
exponentially large mass at a single genuine physical
root and preserves infinitely many additional moments.

In these comparisons just one strength is allowed to
vary in an arbitrarily small complex disk. The disk
can be small because the array is chosen after its
radius is prescribed. We use the connected surface of
#old with that order of choices.

This is a paper obstruction for a relaxation. The
many positive lifts obey the third field equation at
*different* real strengths. There is no such construction
here on a single exact fiber. A bound that uses that
last equality or the uniform counting measure on the
complex lifts remains possible.

#pagebreak()
= Equations and traces

Take $n=m+1$, $m>=6$, real sites in three dimensions
with no three collinear, no four coplanar and no right
triangle, and fixed nonzero real strengths $q_i$.
For $x in CC^3$ and $r in (CC without {0})^n$ use
$
 r_i^2=(x-p_i) dot (x-p_i), quad
 F_a=sum_i a_i frac(x-p_i,r_i^3)
$
with the complex bilinear dot product. Write $z=(x,r)$.
At a *full* input $a$, the equations $F_a=0$ with these
distance equations give exactly
$
       D_n=2^(n-3)(n-1)(9(n-1)(n-2)+16)
$
simple lifts, as in #dg. We denote their counting
measure by $mu_a$ and the integral of $H(z)$ against
it by $tr_a H$. A positive lift has real position
and all $r_i>0$.

In the relaxation, retain the distance equations and
the two independent equations
$
         (x-p_1) times F_q=0,                         quad (1)
$
where $times$ denotes the cross product. Require
$F_a=0$ at some full input of the form
$
      a=q+s e_1, quad abs(s)<tau abs(q_1),             quad (2)
$
where $e_1$ changes only label one and $0<tau<1$.
The correction is unique since $x!=p_1$.
For instance at every such point we have
$
       norm(F_q)<=tau sum_i abs(q_i) frac(norm(x-p_i),abs(r_i)^3)
$
in the Hermitian norm. We impose no positive lower
threshold on the size of the nonzero residual.

#pagebreak()
= The two versions

For every $n$ as above and every $tau,eta in (0,1)$
there are sites as on page two and a full $q$ with a
simple physical lift $P$ for which the following hold.
Both measures are positive, invariant under conjugation,
of mass $D_n$, and supported on (1)–(2).
In each description the specified positive part is the
*entire* mass on real positions.

+ One can put
  $
                      (1-eta) D_m
  $
  units of mass at $P$, preserving $tr_q H$ for every
  monomial
  $
        H(z)=A(1,x,x dot x) product_i r_i^(alpha_i),
        quad 2 deg A+sum_i alpha_i=0,                quad (3)
  $
  with $A$ homogeneous and integer exponents of either
  sign. The functions can also be multiplied by Laurent
  monomials in the *varying* strengths, evaluated at $q$
  on the right side of the trace identity.
+ One can instead put unit mass at each of
  $floor((1-eta)D_m)$ distinct positive lifts, one of
  which can be $P$ if the number is positive. All can
  lie arbitrarily close to $P$. This again preserves (3).
  For any fixed $L>=2$, tests (3) with $alpha_i>=-L$
  and no strength factors even allow finite support.
  Taking $L=n$ includes all spherical and angular
  tests on forests simultaneously, since a vertex
  occurs at most $n-1$ times in an edge product.

All preservation statements are simultaneous. The
quantitative claim is substantial even as a fraction
of the whole fiber, since $D_m/D_n -> 1/2$.

#pagebreak()
= What the moments detect

For fixed $eta$ and large $n$ both versions give a large
negative contribution to the spherical trace over *all*
nonreal positions together. Use all $n$ labels with center $y$ at the
physical root $P$. By #ang this function $B_y$ equals
$1/(n+1)$ there, is nonnegative on real lifts, and
satisfies
$
                tr_q B_y=D_n/2^n.
$
Each matching term has the form (3) with at most one
inverse factor per label. For path tests the power is
at most two.

In the version with distinct positions, take the
points close enough that each has weight at least
$1/(2n+2)$ by continuity. Write $lambda$ for either
of the two measures. Then
$
 integral_(x in.not RR^3) re B_y dif lambda
     <= D_n/2^n-frac(floor((1-eta)D_m),2n+2).          quad (4)
$
For fixed $eta$ the loss on the right grows
exponentially. This example does not require splitting
the nonreal sum into packets before taking a negative
part. It preserves the other center identities as well.

The proof has two ingredients. First, a large connected
cover gives a comparison of harmonic measures *as
measures*, so one positive replacement works for all
tests at once. Second, a small change in a nearly
cancelling pair makes the whole chosen part of this
cover accessible within (2). Unlike #sg we do not
estimate how many branch points are needed to obtain
the comparison.

#pagebreak()
= A comparison on a finite cover

Let $C -> Omega$ be a connected finite unramified
holomorphic cover of degree $D$, with $Omega$ the plane
minus a finite set and $0 in Omega$. Suppose $C$ is a
compact Riemann surface minus finitely many points.
Let $P_1,...,P_D$ lie above zero.

Exhaust $Omega$ by round disks about zero with small
closed round holes around the missing values. Take
closures inside $Omega$, increasing the outer radius
and decreasing the hole radii to their limits. The
preimages of the domains are eventually connected.
Indeed take paths in $C$ joining all $P_j$ inside one
exhaustion member. Each component of a later preimage
meets this fiber by path lifting.

Given $0<beta<1$, on every sufficiently large member
$U$, every nonnegative harmonic function $h$ on the
preimage satisfies
$
     h(P_i)<= (1+beta) frac(1,D) sum_j h(P_j).
$
The same bound holds for $h(P')$ at all points $P'$ in
some fixed small open neighborhood of the $P_i$.
To see this normalize the average to one, ignoring
the identically zero function. Any sequence on an
exhaustion has a subsequence converging on compacta by
Harnack's inequality and interior estimates.
The limit is constant. Indeed the exponential of its
negative is bounded subharmonic, extends over the
punctures, and is constant by compactness. Thus the
limit is one, giving the assertion even on fixed
compact neighborhoods of the $P_i$.

This also works for any slightly larger circular domain
with closure still in $Omega$, by restriction to $U$.

#pagebreak()
= Domination at the boundary

Write $pi_C$ for the projection, $W=pi_C^(-1)(U)$,
and let $nu$ be the harmonic probability on $partial U$
from zero. Let $omega_(P')$ be the corresponding
harmonic measure on $partial W$ from $P'$. For points
$P'$ in the neighborhoods on page five,
$
       D omega_(P') <= (1+beta) integral_(partial U)
                             op("count")_b dif nu(b),       quad (5)
$
where the counting measure uses the $D$ preimages
of $b$ in $partial W$.

Indeed extend any nonnegative continuous boundary
function harmonically on $W$. Its average over the
fibers is harmonic on $U$, with boundary data the
fiber averages. Apply page five and then the mean
value formula. This proves (5) for all such functions,
hence for the measures. All boundaries used here are
smooth finite unions of circles or their unramified
lifts, so the Dirichlet problem and harmonic measures
are the ordinary ones on smooth bordered surfaces.

For any function holomorphic through the closure of
$W$, integration against $omega_(P')$ gives its value
at $P'$. Consequently one may remove $D/(1+beta)$
times that harmonic measure from the right-hand
counting integral in (5) and put the removed mass at
$P'$ without changing *any* such integral. The same
works if we first average $omega_(P')$ over a probability
on the allowed starting points, moving the mass to
the same distribution of starting points.

The comparison survives any holomorphic map on the
cover that sends the $D$ boundary points into distinct
members of a larger finite fiber. We next construct
that map.

#pagebreak()
= The source of the cover

We use the curve lemma on pages four through seven of
#old. Start with $m$ real sites $B_i$ and strengths
$c_i$, all entries jointly algebraically independent
over $QQ$, with a simple positive lift. For example put
equal charges at two sites, add the others at distinct
sites away from the midpoint with sufficiently small
positive strengths, then perturb all entries. The
simple zero at the midpoint persists nearby.

Write $R_i^2=(x-B_i) dot (x-B_i)$. The old curve is
$
       sum_i c_i frac(x-B_i,R_i^3)
                      +b frac(x-B_1,R_1^3)=0               quad (6)
$
with nonzero radicals, over the cofinite set $Omega$
of $b$ giving full old inputs with nonzero strengths.
It contains $b=0$. The cited lemma gives exactly
the hypotheses on page five with $D=D_m$.
The irreducibility argument there uses $m>=6$.

Choose $beta$ with $(1-eta)(1+beta)<1$. Fix the
bounded domain $U$ on pages five and six and allow
also a small enlargement with closure in $Omega$.
Now use $n=m+1$ sites, keeping all $B_i$ and adding
$p_* = B_1+h e$ for a fixed coordinate unit vector $e$.
Set
$
 q_1=-1+epsilon c_1, quad q_*=1, quad
 q_i=epsilon c_i quad (2<=i<=m).
$
Use variation $s=epsilon b$ in (2).

Choose $epsilon>0$ so small that throughout the
enlargement $abs(s)<tau abs(q_1)$, then take $h>0$
sufficiently small compared to $epsilon$.
The exhausting domains can require arbitrarily large
$abs(b)$ before these choices. It is the factor
$epsilon$ in the new charge variation that makes
the physical disk small.

#pagebreak()
= Moving the sheets

On a compact part of (6) above the enlarged closure
choose the new radical
$
 R_*=R_1 sqrt(1+frac(-2h(x-B_1) dot e + h^2,R_1^2))
$
with the square root near one. The same formula holds
on a neighborhood. Dividing the new field by $epsilon$
gives the left side of (6) plus
$
       frac(1,epsilon)
       (frac(x-p_*,R_*^3)-frac(x-B_1,R_1^3)).
$
This perturbation is holomorphic in the local variables,
$h$ and $h/epsilon$ treated as parameters, and tends
uniformly to zero there with $h,h/epsilon$. By the
implicit function theorem the old sheets continue with
the *same* parameter $b$. On the chosen compact set
the continuations fit together by local uniqueness and
remain distinct in each fiber. This gives a holomorphic
map $Phi$ through the closure of $W$ into the new
incidence, with all the continued lifts simple.

We can require the new sites in general position and
$q$ full. Indeed take $epsilon,h$ algebraically independent
over the old parameters. The sites avoid the finite
exclusion conditions since already at $h=1$ the other
sites are generic relative to the linked pair. After
fixing sites, the $m$ varying strengths besides $q_*=1$
are algebraically independent over their field.
The good-strength condition contains a Zariski open set
by #dg and common scaling, and is constructible over
the field of the sites. This is also detailed on page
three of #old.

On the new strength line the exceptional values are
therefore finite. Enlarge $U$ slightly as allowed above
to avoid them on the boundary. No fullness of all
interior fibers is needed for the continued $D_m$ sheets.

#pagebreak()
= Replacement and exact moments

Form the positive measure
$
           Lambda=integral_(partial U) mu_(q+epsilon b e_1)
                                                dif nu(b) .
$
It has mass $D_n$. For every test in the first version
on page three its integral is $tr_q H$. Indeed #law
makes the trace on the full boundary fibers a Laurent
polynomial in the strengths. This polynomial, also after
multiplication by the stated Laurent factors, is
holomorphic throughout the closed domain in $b$ since
no strength vanishes. Apply harmonic averaging at zero.
For a test depending on the varying input we include
$b$ in the coordinates of the incidence when integrating.
Equivalently use the unique correction from (2).

The measure $Lambda$ gives mass zero to real positions.
Only real $b$ can give such positions by the imaginary
part of the field equation. The circular boundary meets
the real line finitely and harmonic measure has no atoms.
By (5), for every permitted $P'$,
$
            (1-eta) D_m Phi_* omega_(P') <= Lambda .
$
Choose the old positive point over zero for $P'$.
Its image $P$ is a positive lift for $q$ by reality,
continuity and the choice of the new radical.
Replace the measure on the left by the same mass at
$P$. Every test above pulls back to a holomorphic
function through the closure, so this gives the
first version on page three. We may average with
the conjugate measure since the class of tests is
closed under conjugation of coefficients, and the
input is real.

This proof works with every Laurent exponent in (3)
at once. There is no restriction from large inverse
powers near the excluded points of the old cover,
since the harmonic integrals are taken on one fixed
compact part away from them.

#pagebreak()
= Distinct points and finite quadrature

On the old positive sheet near zero, choose the desired
number of nearby real $b$ values, including zero for a
nonempty selection. Avoid the finite exceptional set
for the new system. They give permitted starting points
and positive lifts after continuation. The positions
are distinct because the correction is unique at a
positive lift. Remove and replace unit mass for each
of these points, using (5) to sum the dominations.
This gives the second version, again allowing conjugate
averaging. In fact this step preserves the larger moment
class too. Each replacement is an exact evaluation by
its own harmonic measure. The tests with constant
trace in particular include (3) for $alpha_i>=-2$
by #law.

For finite support restrict now to (3) with
$alpha_i>=-L$ and no strength factors. It spans a finite-dimensional space,
since the sum of the positive exponents and twice
the degree of $A$ is at most $L n$. Keep the selected
real atoms as given. Integrate the real and imaginary
parts of a basis together with the constant against
the remaining measure, which is carried on nonreal
positions. These finitely many integrals are achieved
by a finite positive combination of evaluations at
such positions. To recall the elementary argument,
normalize the remaining measure to a probability.
Its vector of means lies in the closed convex hull
of the evaluation vectors. If on the relative boundary,
a supporting hyperplane through it contains almost every
evaluation. Reduce the affine dimension and repeat.
In the relative interior it is in the convex hull,
by approximating the vertices of a small surrounding
simplex. This proves the assertion, and conjugate
averaging retains finite support.

The construction uses a family of degenerating arrays.
For a *fixed* full input all its simple lifts are
separated analytic graphs in a sufficiently small
strength disk. The large-cover comparison in (5) across
different graphs cannot then hold. In particular (4)
does not estimate the nonreal sum on the original fiber.
