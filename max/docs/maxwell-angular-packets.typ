#set document(title: "Signed angular traces through packets of weak charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ang = link("maxwell-angular.typ")[path kernel]
#let endpt = link("maxwell-endpoint-signs.typ")[endpoint sign obstruction]
#let gp = "../proofs/Max/Hypotheses/PolyMax/"
#let gr = link(gp+"ComplexDegree/Moments/Graph.lean")[graph moment law]
#let ii = math.upright("i")
#let re = math.op("Re")
#let av = math.op("Avg")
#let res = math.op("Res")
#let tr = math.op("Tr")

= A change of angular test

For weak charges at $d>=1$ of $n$ real sites in three
dimensions, consider a packet of complex Coulomb solutions
near *one* solution of the problem at zero weak strengths.
We include contacts, where one or several weak distance
squares vanish. We take all local choices of weak radicals,
keeping the strong branches fixed.

*Result.* Under the isolated packet conditions on page
eleven, a signed angular trace on this packet tends to
$
                      mu 2^(-j)
$
as the weak strengths go to zero. Here $j$ is the number
of contacts and $mu$ is a local multiplicity. At a transverse
contact $mu=3^j$. The limit is positive real on complex
packets as well as on real ones. The estimate of the error
will be uniform over the relative rates of weakening.

A spherical average gives the same geometric comparison
as the #ang, up to polynomial losses. Its advantage in
a packet is that every term uses *disjoint* pairs of sites.
Under quantitative assumptions with polynomial margins
we obtain a small relative error already at inverse
polynomial strengths. This works for all real observation
centers at once, without a choice of ordering.

We give two calculations. The first weights a scalar
argument principle on a fixed curve. The second uses the
full three equations and handles singular packets as well.
Both are paper proofs. Pages two through six develop their
common algebra and the connection to counting.

#pagebreak()
= The two kernels

Write $Q_i (x)=(x-p_i) dot (x-p_i)$, with bilinear dot product,
and use signed or complex radicals $r_i^2=Q_i (x)!=0$.
Let $y$ be a real center different from all sites. Put
$l_i=norm(y-p_i)$, $Q_y (x)=(x-y) dot (x-y)$. Define
$
 c_(i j)=frac(Q_i (x) l_j^2 + Q_j (x) l_i^2
                           - Q_y (x) norm(p_i-p_j)^2,
                   2 l_i l_j r_i r_j).
$
Use any list of $d$ distinct labels for the tests on these
pages. Normalize both tests to sum to one under the $2^d$
formal sign choices at each $x$. For a spanning path
$cal(P)$ put
$
                K_y=2^(-d) product_(i j in cal(P)) (1+c_(i j)).
$
This is one half of the #ang. For the new test, take all
even subsets $A$ of the labels. Average over uniform
perfect matchings $M$ on $A$ and put
$
  B_y=2^(-d) sum_(A " even")
   frac(1,abs(A)+1) av_M product_(i j in M)c_(i j).          quad (1)
$
Include the empty matching with product one.
Each nonempty product changes sign on reversing any
one of its odd-degree vertices, proving the normalization.
Every nonempty edge set of a path has such a vertex.

Both formulas make sense on complex lifts. Their numerators
use linear forms on $(1,x,x dot x)$. A path product uses
at most two inverse radicals per label, whereas each
matching product uses at most one.

#pagebreak()
= A positive representation

At a real position $x!=y$ put
$
 X=x-y, quad b_i=p_i-y, quad
 u_i=frac(l_i^2 X-norm(X)^2 b_i,l_i norm(X)r_i) .
$
These vectors have norm one. Their pairwise dot products
are $c_(i j)$ by expansion, with the signs included.
Geometrically these are signed directions after inversion
about $y$. At $x=y$ take a common unit vector multiplied
by the individual signs.

Write $omega$ for uniform probability on the unit sphere
of $RR^3$. We have
$
         B_y=integral product_i frac(1+u_i dot v,2)
                                          dif omega(v).    quad (2)
$
Indeed the odd moments vanish. For $2k$ factors the
integral of their product of linear forms equals the
average over matchings of the products of dot products,
divided by $2k+1$. Both sides are symmetric multilinear
functions. On the diagonal with vector $u$ they both
give $norm(u)^(2k)/(2k+1)$ since a coordinate of a
uniform unit vector is uniform on $[-1,1]$.

In particular $B_y$ is in $[0,1]$ on real lifts.
At $x=y$ with all signs positive it is $1/(d+1)$.
The cost at the center compared with a path is only
polynomial. Formula (1) is the definition at complex
positions and does not need a nonzero $Q_y (x)$.

For later use, (2) still holds for complex vectors
realizing the pairwise dot products by bilinear extension
of the moment identity. There is no general positivity
conclusion in this case.

#pagebreak()
= A uniform bound on the numerator

Suppose $norm(x),norm(p_i)<=exp(H)$, $H>=1$, without
requiring $x$ real. For *every* admissible real $y$,
$
                    abs(r_i r_j c_(i j))<=exp(C H).        quad (3)
$
Here and below $C$ denotes a varying absolute constant.
When $norm(y)<=3 exp(H)$ use the expanded expression
$
  Q_y (x) frac(b_i,l_i) dot frac(b_j,l_j)
   - X dot (l_j frac(b_i,l_i)+l_i frac(b_j,l_j))+ l_i l_j
$
from page two. All terms are bounded
as claimed even as the center approaches a site.
For larger $norm(y)$ use the original formula since
$l_i,l_j$ are then comparable to $norm(y)$, and the
other quantities in the numerator have the indicated
bounds after cancelling this scale.

This also bounds spatial derivatives through order two
of the numerator with the same convention on $C$, either
by the formulas or by Cauchy on a slightly larger ball.

There is a difference between (1) and a path when applying
(3). For an even set of $s$ labels, the matching term is
bounded by $exp(C s H)$ if the reciprocal radii are bounded
by $exp(H)$. On a path the term changing sign at exactly
these labels is the product along the runs joining
successive endpoints. A single run with two endpoints
can use all $d-1$ edges.

#pagebreak()
= Capture in polynomially many classes

On positive real lifts we have the star inequality
$
       (d+1)B_y >= product_(i=2)^d frac(1+c_(1 i),2).
$
To see this, rotate $u_1$ north and put
$z=(v_1+ii v_2)/(1+v_3)$. Each factor in (2) is then
$abs(alpha_i+beta_i z)^2/(1+abs(z)^2)$, since the
Hermitian form in the numerator has trace one and
determinant zero. At $z=0$ the product is the right
side. On each latitude the mean of the product of
the numerators is at least its value at zero, by
orthogonality of the powers of $z$. Integrate the
remaining factor $((1+v_3)/2)^d$, of mean $1/(d+1)$.

Consequently for any finite list of $P>0$ off-site
positions, some $y$ on the list satisfies
$
             sum_x B_y (x,+) >= P/(C d^4).                quad (4)
$
Indeed use the #ang argument on the $d-1$ star edges.
For each edge $i,j$ of distinct sites the unit vector
$
 v_(i j)(x)=frac(
 norm(p_i-p_j)^2(x-p_i)-Q_i (x)(p_j-p_i),
 norm(p_i-p_j)sqrt(Q_i (x)Q_j (x)))
$
has dot product $c_(i j)$ with its value at $y$. Label
it by the coordinate signs and whether one uniformly
chosen coordinate square exceeds a uniform threshold
in $[0,1]$. Use common choices for the whole list,
independent between edges. The collision probability
for two vectors $v,w$ is zero for different signs and
otherwise $1-sum_j abs(v_j^2-w_j^2)/3<= (1+v dot w)/2$.
The $O(d)$ tests clear to quartics or lower. Thus at
most $O(d^3)$ joint classes occur by the
#link(gp+"Annulus/Cuts.lean")[three-variable sign bound],
shifting cuts to break ties on this finite list. By
Cauchy–Schwarz at least $P^2/(C d^3)$ ordered pairs
collide. Take expectations and average over $y$.

#pagebreak()
= The global identity

Now take $d=n>=4$, all labels, and a full simple complex
fiber of degree $D$ under the general position hypotheses
of the #ang note. Each term with nonempty $A$ in (1)
has trace zero by the #gr. Indeed a matching extends
to a spanning cycle, with the matching edges a nonempty
proper subset. Thus
$
                    sum_("lifts") B_y = D/2^n .
$
For these fibers $D/2^n=(n-1)(9(n-1)(n-2)+16)/8$.
Consequently a uniform polynomial lower bound on the
sum of real parts of $B_y$ at nonreal positions would
imply a polynomial physical count by (4) and positivity.
It would suffice at the physical centers.

Conversely the real mass at any fixed $y$ is bounded by
a polynomial times the maximum physical count over
signings of the strengths. To see this, sample $v$ in
(2) and independently sample one uniform threshold in
$[-1,1]$ per site. With the *positive* $u_i$, request
a positive sign if $u_i dot v$ exceeds its threshold
and the negative sign otherwise. This gives each real
sign vector with the probability in (2) after averaging.
The thresholds are common to the whole fiber. For fixed
$v$ and thresholds, each comparison clears to tests of
bounded degree in $x$ by the formula for $u_i$ and
squaring with sign checks. The exceptional $x=y$ needs
only one more requested vector.

Hence at most $O(n^3)$ different requests occur by the
same sign bound. Each gives at most the physical
count for that signing. Take expectations. Thus the
grouped global question is still as strong as the
polynomial bound on this class, up to polynomial factors.
The local calculations below use the kernels on weak
labels only unless specified.

#pagebreak()
= The remaining equation on a fixed curve

Consider a compact bordered Riemann surface with a
holomorphic position $x$ through the boundary. Assume
the $d$ weak quadratics $Q_i (x)$ have simple disjoint
zeros, none on the boundary. Adjoin all their square
roots. Continuous choices of strong radicals, if used,
are holomorphic and nonzero on the original surface.
Take
$
          J=J_0+sum_i a_i frac(L_i,r_i^3)
$
with $J_0,L_i$ holomorphic through the boundary on the
original surface. Require $J_0!=0$ on the boundary,
$L_i!=0$ at the zeros of $Q_i$, and $a_i!=0$.
Assume $J$ does not vanish on the boundary of the cover.
We use $K=K_y$ or $B_y$, in the normalization of page two.
Use all components if the cover is disconnected, assuming
each base component has boundary.

Let $b$ count the weak branch values on the base, and let
$Z_0$ count the zeros of $J_0$ there with multiplicity.
Then the weighted sum over all interior zeros of $J$
on the cover is
$
 sum_(J=0) op("ord")(J) K
      = Z_0 + frac(3b,2)
         + frac(1,2 pi ii)
                integral_("boundary") K dif log(J/J_0).   quad (5)
$
Here $dif log f=dif f/f$ and the boundary integral
uses all sheets. Equation (5) tests the third equation
on this *fixed* curve, for instance after solving the
first two equations of a strong subsystem. It does not
yet perturb the transverse equations.

#pagebreak()
= Cancellation at a branch value

Near a branch value of label $i$ use $w=r_i$ as parameter.
Then
$
             dif log J = -3 frac(dif w,w)+dif log L_i
                                              +O(w^2) dif w .
$
The first two terms depend only on the base and $w$.
All terms of $K$ have pole order at most two.
Thus the terms depending on the other signs in the
error of this differential never enter its residue
against $K$.

Sum over the $2^(d-1)$ points of the cover above that
branch value, using the same parameter $w$. Every
nonempty graph term of $K$ has an odd-degree vertex
different from $i$. It disappears in this sum.
The constant $2^(-d)$ therefore gives the whole residue
$
                     -3 dot 2^(d-1) 2^(-d)=-3/2 .
$
The residue theorem for $K dif log J$, followed by the
ordinary argument principle for $J_0$ and the sign
normalization of $K$ on the boundary, proves (5).
No assumption on $J_0$ at the branch values was needed.

For fixed data with $max_i abs(a_i)$ tending to zero
the integral in (5) is $O(max_i abs(a_i)^2)$.
Indeed the integrand on the boundary is holomorphic in
the coefficients near zero, and the zero-degree term
vanishes. The terms linear in the coefficients vanish
after summation by simultaneous reversal of all radicals,
which leaves $K$ unchanged. The same proof applies on
any smaller bordered subsurface with the indicated
boundary conditions.

#pagebreak()
= A uniform estimate for the winding error

Suppose $H>=max(1,log n)$, $norm(x),norm(p_i)<=exp(H)$
on the boundary, and there
$
  abs(1/r_i), quad abs(f_i), quad abs(f'_i)<= exp(H),
                 quad f_i=L_i/(r_i^3 J_0)
$
with the derivative taken in arclength on the base.
Use smooth boundary with total base length at most $exp(H)$.
For $B_y$ the integral term of (5) has modulus at most
$
             exp(C H) epsilon^2, quad
     epsilon=max_i abs(a_i)<=exp(-C' H) ,                 quad (6)
$
with absolute constants and *all* admissible centers.

To verify this, at a boundary point use reference signs
and set $U_sigma=sum_i sigma_i a_i f_i$.
Expand $dif log(1+U_sigma)$ by the geometric series.
For a monomial of degree $l$ including the differentiated
factor, the sign product selects just one Fourier
coefficient in the sum against $B_y$. With the constant
$2^(-d)$ removed, it vanishes at odd $l$ and is bounded
by $exp(C l H)$ at even $l$, by (1) and (3) since at
most $l$ labels have odd powers. With the coefficient
factors and the number of terms, the cost per unit
length is bounded by the sum over $l>=2$ of
$(d epsilon exp(C H))^l$. This proves (6).

For the path the same estimate holds if every run product
of cosines on the boundary has modulus at most $exp(C H)$.
Indeed each nonempty edge set on the path is uniquely
determined by its odd-degree vertices, and has half as
many runs as such vertices. In (6) the constant may then
depend on this run bound.

#pagebreak()
= Winding in the ring example

Use the curve and the $d=n-2$ weak labels of the #endpt.
Here $J_0=-4t/(1-t^2)^2$ with $x=t e_3$,
$L_i=t-u_i$ and $y=0$. Thus $b=2d$, $Z_0=1$.
The assumptions on the boundary hold with
$H=C log n$ since $abs(t)=1/8$ and $norm(p_i)<=1/(8 n^2)$.
Even on the path all run products are bounded by a
constant, as each cosine has modulus at most $1+O(n^(-2))$
on that circle by page eleven there. Both kernels give
$
       sum_(J=0) op("ord")(J) K=3d+1+O(n^C epsilon^2)
$
for sufficiently small inverse polynomial strengths.
This contrasts with the small grouped harmonic endpoint
mass on the same disk.

For each fixed example and sufficiently small weak
strengths we can separate this sum. Choose disjoint
closed disks about zero and the $2d$ branch values.
By (5) the grouped weights over these disks tend to
one and $3/2$ per branch value, respectively.
There are no other zeros, by uniform convergence away
from these disks. In the central disk each sign sheet
has one simple zero for small strengths, by Rouché.
For real coefficients these zeros are real by conjugation,
taking the central disk symmetric with the radicals
real on the real diameter. In each branch disk every
ramified pair has three simple zeros for sufficiently
small nonzero $a_i$ and small remaining coefficients.
Indeed multiplying by $w^3$ gives
$a_i L_i+w^3(J_0+o(1))$ there with the second coefficient
holomorphic and nonzero. A holomorphic change of local
parameter by a unit reduces this to a cube.
No uniform separation in $n$ is asserted for this last
description.

#pagebreak()
= Packets for the full field

Fix a neighborhood of $X in CC^3$ and a holomorphic field
$S(x)$ there. In the intended application it is the
strong field on specified local nonzero distance branches.
Use all three equations
$
              S(x)+sum_i a_i (x-p_i)/r_i^3=0
$
with $d$ weak labels. Suppose exactly the labels in
$I$ satisfy $Q_i (X)=0$ and put $j=abs(I)$. At the
other weak labels take all choices of holomorphic
radicals $r_l (x)$ on a small ball.

For $i in I$ introduce $w_i=r_i$ and a coefficient $b_i$.
The lifted equations in $x,b,w$ are
$
 S(x)+sum_(i in I)b_i (x-p_i)
           +sum_(l in.not I) a_l (x-p_l)/r_l (x)^3 &=0, \
              Q_i (x)-w_i^2 &=0 quad (i in I), \
                   b_i w_i^3 &= a_i quad (i in I).
                                                            quad (7)
$
Assume $(X,b^0,0)$ is an isolated solution at $a=0$.
Let $mu$ be its local holomorphic multiplicity. This
condition is independent of the other weak signs.
We require no lower bound on the individual $abs(b_i^0)$.

The packet means *all* solutions in a small isolating
neighborhood for each of the $2^(d-j)$ other weak sign
choices, counted with multiplicity, for small nonzero
$a_i$. Then (7) agrees with the full field equations,
including multiplicity, by eliminating the $b_i$.
The isolated condition implies independence of the
columns $X-p_i$ for $i in I$. Otherwise at $x=X,w=0$
we could vary $b^0$ along a line. In particular $j<=3$.
This does not address four-site resonant packets.

#pagebreak()
= A removable trace

For $K=K_y$ or $B_y$ the packet satisfies
$
        sum_("packet") K = mu 2^(-j)+O(epsilon^2)
                            quad (epsilon=max_i abs(a_i)).   quad (8)
$
Here constants can depend on all fixed data. In particular
the real part of the grouped weight is positive for
sufficiently small weak coefficients, independently of
their relative sizes and phases.

Take an isolating ball with no zero on its boundary.
For small parameters (7) has total multiplicity $mu$
inside for each sign choice by conservation of local
holomorphic multiplicity. No positive-dimensional
component can be compact in the ball. We use the
standard finite-map trace property. The sum of values
of a holomorphic function on the roots, with local
multiplicities, is holomorphic in the parameters.
For clarity, away from the proper analytic branch
and exceptional sets of the reduced finite map, use
local holomorphic sections. The local multiplicity
on each is constant by conservation in a smaller ball.
The trace extends by local boundedness and agrees
with the counted sum everywhere by the same argument.
This proof also allows sections that are multiply
counted throughout.

Apply this to an individual graph product on the
parameter polydisk with coordinate hyperplanes removed.
Its trace grows at worst as
$
                      C product_(i in I) abs(a_i)^(-2/3).
$
Indeed $b_i$ stays bounded, hence $1/abs(w_i)$ costs
at most $C abs(a_i)^(-1/3)$. The product has at most
two inverse powers per label. The Laurent series
therefore has no negative powers in *any* parameter.
This gives holomorphic extension to the full polydisk.

#pagebreak()
= Parity and the transverse case

Let $A$ be the set of odd-degree vertices of the graph
product. The extended trace is odd in $a_i$ for $i in A$
and even in every other variable. Indeed simultaneous
reversal of the charge and the radical gives a bijection
preserving local multiplicity. For a contact it reverses
$w_i$ and fixes $b_i$. We take the isolating ball centered
at $(X,b^0,0)$, so this preserves it. For the other labels
use the sum over all sign choices. The parity extends to
the coordinate hyperplanes.

Every nonempty product in either kernel has at least two
odd-degree vertices. Thus it vanishes in the trace to
order at least two in the weak strengths. The constant
term gives $2^(-d) 2^(d-j) mu$, proving (8).
This uses the grouped trace before taking absolute values.

A useful special case has $b_i^0!=0$ at all contacts,
and invertible derivative in $x,b$ for the square map
$
 cal(A)(x,b)=
   (S(x)+sum_(i in I)b_i (x-p_i), (Q_i (x))_(i in I)) .       quad (9)
$
At $a=0$ solve the first two lines of (7) in terms of
$w$. The remaining equations are $w_i^3=0$ up to
holomorphic units. Thus $mu=3^j$. More explicitly for
small $a$, after solving those two lines, change
$w_i$ to $w_i b_i^(1/3)$ using local branches of the
units. The coordinate change is invertible near the
center and each new coordinate has cube $a_i$.
There are exactly $3^j$ distinct simple roots per
remaining sign choice for nonzero small strengths.

For $j=0$, (9) just asks for a simple zero of $S$.
The singular version of (8) can also be used at an
isolated multiple zero of $S$ away from all the weak
distance divisors.

#pagebreak()
= Quantitative isolation

Here are sufficient bounds for a uniform version of (8).
Use $H>=max(1,log n)$ and suppose
$
   norm(X), max_i norm(p_i)<=exp(H), quad
           abs(Q_l (X))>=exp(-H) quad (l in.not I).
$
Work on an isolating neighborhood invariant under the
contact sign flips. Assume that for every sign choice
and $max abs(a_i)<=r=exp(-H)$ it gives a proper finite
family of (7) with the same total multiplicity $mu$,
including the center, and on it
$
 norm(x), max_(i in I) abs(b_i), max_(l in.not I) 1/abs(r_l)
                                      <=exp(H).             quad (10)
$
Empty sets of conditions are ignored. For example these
assumptions hold if the displayed bounds are imposed
on a compact isolating ball with noncontact branches
and no boundary zeros throughout this closed polydisk.
One can enlarge $H$ in all conditions. For a fixed
isolated packet they hold for some $H$.

Under these hypotheses, uniformly in the center $y$,
$
 abs(frac(2^j,mu) sum_("packet") B_y - 1)
                     <=exp(C H) epsilon^2
      quad (epsilon<=exp(-C' H)).                         quad (11)
$
The constants are absolute. For a path with an arbitrary
ordering and center the same proof gives a bound with
$C d H$ in place of $C H$. A better bound for a path
will follow with additional choices or hypotheses.

The radius and isolation in (10) matter. In particular
a lower bound on site separations alone is not being
used to give a uniform perturbation radius near a
multiple zero.

#pagebreak()
= The cost per endpoint

Divide the trace of a graph product by $2^(d-j) mu$,
so the normalized trace of the empty graph is one.
On the distinguished boundary $abs(a_i)=r$ for all weak
labels we have
$
               1/abs(w_i)<=exp(2H/3) quad (i in I)
$
by (7) and (10). Thus all cosines have modulus at most
$exp(C H)$ by (3). The normalized trace for any
matching on $s$ labels is bounded by $exp(C s H)$
there. Since it is divisible by every $a_i$ for $i$
in that matching, the maximum principle on the
polydisk gives the bound
$
                         exp(C s H)(epsilon/r)^s
$
on the smaller polydisk. This argument applies also
with an outer radius slightly below $r$ followed
by a limit.

Average over matchings and sum over subsets as in (1).
The total relative error is at most
$
      sum_(s=2)^d binom(d,s) exp(C s H)(epsilon/r)^s
                    <= exp(C'' H) epsilon^2
$
when $C'$ is sufficiently large, since $d<=exp(H)$.
This proves (11). The weaker path estimate follows
by bounding every nonempty product by $exp(C d H)$,
using at least two endpoints and summing over
at most $2^d$ edge sets.

For a path, a sufficient replacement for the matching
estimate is a bound $exp(C H)$ on the product of the
moduli along *any run*, at every solution of (7) on
the distinguished boundary. The cost is then at most
$exp(C s H)$ for $s$ odd-degree endpoints, and each
set of endpoints occurs only once. This is the same
criterion that appeared in the winding calculation.

#pagebreak()
= Uniform isolation at transverse packets

In (9) suppose that
$
 norm(X), max_i norm(p_i), norm(b^0),
  norm((D cal(A)(X,b^0))^(-1)) &<=exp(H), \
  min_(i in I) abs(b_i^0), min_(l in.not I) abs(Q_l (X))
                            &>=exp(-H).
$
Assume $S$ holomorphic of norm at most $exp(H)$ on
the ball of radius $exp(-H)$ at $X$.
Then the assumptions of (10) hold with an absolute
multiple of $H$. We can also ensure
$
                        norm(x-X)<=exp(-C_0 H)             quad (12)
$
for any prescribed absolute $C_0$, changing that multiple.

Here are details on the size of the neighborhood.
On a ball of radius $exp(-C_1 H)$ the noncontact square
roots have analytic choices with inverse bounds
$exp(C H)$. On a smaller ball the equations in the first
two lines of (7) have derivative bounds through order
two of $exp(C H)$ for $norm(w),norm(a)<=1$, by Cauchy
and $n<=exp(H)$. Solve them in $x,b$ using the inverse
of (9) at the center. In a ball of radius $exp(-C_2 H)$
the derivative of the fixed-inverse iteration has norm
at most $1/2$, taking $C_2$ large. Its displacement at the
center is $O(exp(C H)(norm(w)^2+norm(a)))$, less than a
quarter of this radius on $norm(w),norm(a)<=exp(-C_3 H)$
with $C_3$ large. Take $C_2>=C_0$.

The resulting $b_i$ stay within half their initial modulus.
The second change of variables on page thirteen has
inverse derivative at the center and second derivatives
nearby bounded by $exp(C H)$. The same contraction
argument therefore works on another smaller ball.
Equivalently use a small ball in $w$ inside the uniqueness
region. No solution can reach its boundary for sufficiently
small $a$ of the stated scale by $abs(w_i)^3=abs(a_i/b_i)$.

#pagebreak()
= A center and an order for a single packet

Assume (10) and (12), with $C_0$ sufficiently large.
Here (12) uses the *original* size parameter controlling
$X,p_i$ and noncontact $Q_l (X)$ on page fourteen.
An absolute multiple of this parameter is allowed in
(10), as on page sixteen. There is a center and path
for which (11) holds also for $K_y$.

Choose $y$ real with $Q_y (X)=0$. For nonreal $X$ take
$y=re X+v$ with $v$ perpendicular to the imaginary part
and of the same length. This gives a circle on which
one can avoid the finitely many sites. If $X$ is real
take $y=X$, provided it is off-site. For the local test
it need only avoid the weak sites. A real contact
$X=p_i$ is impossible under the isolated condition
of page eleven. We can always take $norm(y)<=2exp(H)$.

For a noncontact label $l$ the distance $l_l$ from
$y$ is at least $exp(-C H)$ since
$
 abs(Q_l (X)-Q_y (X))<=exp(C H) norm(p_l-y).
$
Write $beta_l=sqrt(Q_l (X))/l_l$, using either sign.
Then $abs(log abs(beta_l))<=C H$ and between noncontacts
we have, up to the signs chosen,
$
         c_(l h)(X)=frac(1,2)
                  (beta_l/beta_h+beta_h/beta_l).
$
Order the noncontacts by $log abs(beta_l)$. Put the
contacts at the end. Along the noncontact part the
total variation of these logarithms is at most $C H$.
Therefore any subproduct of the cosines between
noncontacts has modulus at most $exp(C H)$ at $X$.

#pagebreak()
= Moving off the center

On the whole ball in (12), noncontact cosines differ
from their center values by at most $1/n$ on continued
radicals, taking $C_0$ sufficiently large. This follows
from (3), its derivative version and the lower bounds
on the noncontact quadratics. The estimate on each such
edge with endpoints $l,h$ becomes
$
 abs(c_(l h)(x))<=
       (1+1/n) exp(abs(log abs(beta_l)-log abs(beta_h))).
$
Thus the product bound holds with a constant adjustment.
At most three edges involve the contacts, and on the
distinguished boundary each of these costs $exp(C H)$.
Page fifteen gives the asserted error.

The choices on page seventeen can depend on $X$.
Even with just one packet, the spherical kernel has
the advantage that it works at arbitrary admissible
centers and needs no closeness condition (12).

There is a common-center case for the path as well.
At a *real* off-site $X$ every noncontact cosine has
modulus at most one for every real center and any signs.
With (12) the same derivative estimate applies and
bounds every run by a constant, with no ordering
condition. This works at once for all such packets.
It also works if one has a real reference point with
the same bounds and all solutions within the required
radius of that point, with any prescribed contacts
paid for separately. For packets far from the real
locus there is no such argument for the path.

#pagebreak()
= A weak site on the real locus

There is a different packet at the vertex $X=p_i$.
The coordinates of (7) with bounded $b_i$ are unsuitable
there. Suppose no other site coincides with $p_i$ and
$
                         S(X) dot S(X)!=0 .
$
For each choice of the other weak signs write
$T(x)=S(x)+sum_(l!=i) a_l (x-p_l)/r_l^3$ near $X$ and
take an analytic square root $s=sqrt(T dot T)$.
On the packet near $X$, put $w=r_i$. The equations
are exactly
$
 x-X=w delta T(x)/s(x), quad
             w^2=-delta a_i/s(x), quad delta=plus.minus 1 .
$
Indeed the displacement must be proportional to $T$
and have bilinear square $w^2$. Conversely substitution
gives the field equation and distance equation.

Solve the first relation for $x$ near $X$ holomorphically
in $w$ by the implicit function theorem. The second then
gives two roots per choice of $delta$, by changing
coordinate to $w sqrt(s(x(w)))$. For small nonzero $a_i$
these roots are simple. The two choices of $delta$ are
distinct at every such solution, and all solutions in
a sufficiently small neighborhood are accounted for by
this construction.

The grouped trace over the four roots and all other
weak signs is
$
                         2+O(epsilon^2) .                  quad (13)
$
This holds for either kernel. In fact each numerator
$r_i r_l c_(i l)$ vanishes at $x=X$ by its formula.
It acquires a factor $w$, so the cosines with label
$i$ extend analytically on each chart. The grouped
trace is holomorphic and the same parity argument
applies, reversing both $delta$ and $w$ on flipping $a_i$.
The constant is $4 dot 2^(d-1) 2^(-d)=2$.

#pagebreak()
= Uniformity at a vertex

Assume $norm(X),max_l norm(p_l)<=exp(H)$, all other
weak sites have distance at least $exp(-H)$ from $X$,
and $S$ has the holomorphic bound of page sixteen.
Require $abs(S(X) dot S(X))>=exp(-H)$.
Then the error in (13) is bounded in modulus by
$exp(C H) epsilon^2$ for $epsilon<=exp(-C' H)$
with absolute constants, simultaneously for every
center and path.

Indeed the same estimates by contraction as on page
sixteen apply to the two coordinate changes here,
since $s$ is a unit on a ball of radius $exp(-C H)$
with its inverse bounded by $exp(C H)$. One can
prescribe (12) as well. By (3) with the derivative
bound and $x-X=w delta T/s$, the extended cosines
at label $i$ cost at most $exp(C H)$, independently
of the center. Every other cosine has modulus at most
$1+1/n$ as on page eighteen. Thus the run and matching
estimates hold on the outer parameter torus, and page
fifteen applies.

If $S$ is real on the real locus and the charges are
real, there is exactly one physical solution near
this vertex for small nonzero weak strengths.
Take positive radicals at the other weak sites and
the positive choice of $s$ on the real locus.
The sign of $-a_i$ selects $delta$, and the positive
solution in $w$ is unique by the real inverse map.
This assertion counts positive-distance lifts of the
weak labels. Any strong branches must also be the
physical ones for a physical root of the entire array.

#pagebreak()
= The full field near the ring curve

We compare the true equations with (5) on the examples
of page ten. Keep one such array fixed, with the two
strong branches from the #endpt. For sufficiently small
weak strengths a sufficiently thin closed tube about
$x=t e_3$, $abs(t)<=1/8$, contains just the ordinary
packet near $X=0$ on these strong branches. Thus the
grouped weak weight there tends to one, in contrast
to the limit $3d+1$ on the fixed curve.

To prove this, the two strong quadratics stay away from
zero in some such tube with the prescribed branches.
Near zero all weak quadratics are nonvanishing, and
the invertible derivative gives just one simple root
for each weak sign choice for sufficiently small
coefficients. If unwanted solutions in arbitrarily
thin tubes existed at arbitrarily small strengths,
take a subsequence tending to a point of the closed
line disk outside this neighborhood. Away from weak
contacts the full field tends to the strong one, which
does not vanish there by its third component.

At a contact the limiting strong field is nonzero and
parallel to $e_3$. Just one weak site has vanishing
distance square. Its displacement is nonzero with
nonzero transverse component since $rho_i>0$.
All other weak terms tend to zero. Taking the cross
product with this displacement gives a contradiction.
This proves the assertion. At real strengths the roots
near zero are real by conjugation and have nonnegative
weights. In particular the full equilibrium at zero
in the example is consistent with a small local count.

The argument shows why keeping the same auxiliary
curve when introducing the weak terms in all equations
can give an incorrect numerical prediction, even at
a simple contact of that curve with one distance divisor.

#pagebreak()
= A consequence for a family of packets

To use the common-center estimate globally, suppose a
finite full fiber is partitioned into disjoint packets
as on pages fourteen and twenty, using one common list
of $d$ weak labels. Give each ordinary packet the number
$b=mu 2^(-j)$ and each vertex packet $b=2$. Assume
the quantitative estimates hold with a common $H$ and
$epsilon<=exp(-C' H)$. Then for every center
$
          abs(sum_("fiber") B_y - sum_("packets") b)
                    <=exp(C H) epsilon^2 sum_("packets") b
$
with $B_y$ testing just these $d$ labels. In particular
each packet has positive grouped real part after
increasing $C'$. This conclusion needs no agreement
between the positions of different packets. It also
holds on any subcollection with the same parameters.

There are two limitations. First, the total number of
lifts in each packet is exactly $2^d b$. In a full
fiber of degree $D$ the sum of these $b$ is therefore
$D/2^d$. When many labels are strong, this weak-only
normalization still leaves an exponential factor.
Second, positivity of the total real part of a packet
does not give positivity of its nonreal portion.

For example at an ordinary simple real center, on real
strong branches and for real coefficients, all the nearby
roots are real by conjugation on each weak sign choice.
At a nonreal center one can keep a fixed isolated packet
away from the real locus under sufficiently small
perturbations. Neither observation gives uniform branch
separation at a nearly multiple real root. The estimate
(11) controls the complete packet in both situations.

#pagebreak()
= Inserting the strong signs

For a related identity take $n$ labels, split into a
strong part of size $m$ and a weak part of size $d$.
Apply (1) on *all* labels, writing $B_y^("all")$
and $B_y^("strong")$ for the two tests. Fix the local
strong signs as on page eleven, and suppose their
radicals are holomorphic and nonzero near $X$. Then
$
   lim_(a->0) sum_("packet") B_y^("all")
                        = mu 2^(-j) B_y^("strong")(X).
$
Indeed every term involving a weak label has a weak
odd-degree vertex, since the edges form a matching.
The trace extends as on page twelve, and it vanishes
at zero by that parity. The other terms give exactly
the right side by concentration of the roots. The
same argument at a vertex gives the factor two from
(13). This is a limit at a fixed packet. Here a term
containing an odd number of weak vertices can be
first order in the perturbation.

Thus summing weak signs can preserve the strong angular
test, with the desired multiplicity factor. The strong
test at a complex center need not have positive real
part. Also the uniform error in (11) used that a small
number of weak endpoints involved only a small number
of factors. This is no longer automatic with additional
strong vertices.

These calculations leave open a bound on the grouped
nonreal angular loss in a full fiber. They isolate two
opportunities for a further argument, one involving
isolation of the contributing packets at a common scale,
the other involving cancellation among strong sheets
after eliminating the weak labels.
