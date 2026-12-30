#set document(title: "A uniform obstruction to sign amplification on Coulomb lifts")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let avg = math.op("Avg")
#let re = math.op("Re")
#let ann = "maxwell-annulus.typ"
#let pair = "../proofs/Max/Hypotheses/PolyMax/Annulus/Pair.lean"
#let surf = math.cal("C")

= A uniform obstruction to sign amplification

Some annulus arguments compare the weight at one positive
distance lift with an upper bound on the *average over signs*
at every complex lift. For arbitrarily many sites there are
arrays with many regular physical roots at which this gain is bounded by an
absolute constant. This applies to holomorphic multipliers of
arbitrary degree, even with joint dependence on strengths and
positions. It also applies to nonnegative plurisubharmonic tests. The
obstruction transfers an arbitrary regular array, up to six
extra sites, including arrays attaining the maximal count.

For distinct real sites $p_i in RR^3$ and fixed real nonzero
strengths $q_i$, take $R>1$ and allow complex strengths
$
        abs(q_i)/R < abs(a_i) < R abs(q_i).
$
Use the incidence of all triples $(a,x,r)$ satisfying
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
 sum_i a_i (x-p_i)/r_i^3=0 , quad x in CC^3 , quad (1)
$
with the bilinear dot product. A sign tuple $s in {plus.minus 1}^n$
acts by $(a,x,r) mapsto (s a,x,s r)$, using entrywise products.

For a nonnegative test $U$ on the incidence, use the normalization
$
       avg_s U(s a,x,s r)<=1 quad "at each lift." quad (2)
$
In particular $0<=U<=2^n$. Our analytic hypothesis is that
$U$ is plurisubharmonic. We use the definition by upper
semicontinuity and subharmonicity on holomorphic disks.
It includes sums of squared moduli of holomorphic functions.
The tests may vary freely from one array to the next.

#pagebreak()
= Transfer theorem

Fix an array of $m>=1$ distinct sites $b_j in RR^3$ and nonzero
real strengths $c_j$. Choose any nonempty finite list of distinct
regular off-site equilibria $x_1,...,x_M$. Regular means that the
spatial derivative of the field is invertible.

*Theorem.* There are arrays $(p,q)$ of $n=m+6$ sites depending
on $epsilon>0$ tending to zero. They have regular real
equilibria $x_(l,epsilon) -> x_l$ simultaneously for $1<=l<=M$.
Write $P_(l,epsilon)$ for their positive distance lifts at the
single input $a=q$. Then for every fixed $R>1$,
$
 limsup_(epsilon -> 0^+) sup_U max_(1<=l<=M) U(P_(l,epsilon))
        <=8 (1+4/(R+1))^(n-3). quad (3)
$
The supremum is over all the tests on page one with (2).
One may impose the hypotheses only on generic strengths,
excluding any proper algebraic subset. Use the upper limiting
value on the incidence at any missing point, as justified below.

The new sites can have no four coplanar and no three collinear.
All signings of the new strengths can simultaneously have
nonzero net charge and only regular equilibria.

*Three extra sites.* When $m>=4$ one can take $n=m+3$ after
an arbitrarily small preliminary perturbation preserving the
list. For this version the limiting roots are those of the
perturbed array. In particular the obstruction can start with
a full record of $m$-site equilibria.

The cost is independent of the scales in the initial array.
The limit is for each fixed $m$ and each fixed input. We give
no effective threshold for $epsilon$ as a function of these
data. The last pages give the precise consequences for counts
and a control with separated sites.

#pagebreak()
= Three nearly canceling pairs

Choose three new noncollinear centers $C_1,C_2,C_3$ outside the
old array, with their common plane missing all the $x_l$.
Use a pair of sites near each center, with initial strengths
$1,-1$. Keep the old sites, now with strengths $epsilon c_j$.
The positions and strengths can all be changed by $o(epsilon)$
in these instructions. In particular the two members of each
pair will be distinct.

For the version with three extra sites use the first three old
sites as centers instead. Require them to be noncollinear with
their common plane missing every selected root. Replace each by
a pair of strengths $1,-1+epsilon c_j$ in order to include
its old contribution. Keep just the remaining $m-3$ old sites
as singletons of strengths $epsilon c_j$. Again allow changes of
$o(epsilon)$ to all positions and strengths.

In either version the new field divided by $epsilon$ converges
in $C^1$ to the original field on compact neighborhoods of all
chosen roots. Indeed the single-site kernel is smooth jointly in
position and observation point there. The contributions of unit
opposite strengths in a pair cancel up to $o(epsilon)$, also
for their spatial derivatives.

Each chosen simple zero thus persists as a simple real zero in
its own disjoint neighborhood with the stated limit. For
instance, if $D$ is the old derivative there, subtracting
$D^(-1)$ times the rescaled field from the identity gives a
contraction of a small closed ball into itself for small
$epsilon$. The perturbed derivative stays invertible there.
The ball can be taken arbitrarily small.

This step permits one common set of positions and strengths
for all the targets. The axes and the holomorphic families
used later can be chosen separately in studying each one.

#pagebreak()
= Generic choices

To prepare the three-site version, suppose $m>=4$.
First perturb the old positions slightly to give full affine
span with the first three noncollinear. Retain all selected
regular roots by the implicit function theorem. Now vary the
old strengths slightly. Near each of these roots, variation
of the strengths moves the root with rank three. Indeed the
force columns are nonzero multiples of $x-b_j$ which span
$RR^3$, and the spatial derivative is invertible. Consequently
the condition that this root lies in the plane of the first
three sites has empty interior, by the implicit function theorem.
The finite list of these closed conditions can be avoided
simultaneously. This proves the needed preliminary perturbation.

In constructing the new arrays, one can choose all positions
within $epsilon^2$ of the indicated centers and singletons,
avoiding the finitely many nonzero polynomial equations of
coincidence and coplanarity of any four. With these positions
fixed, choose real strengths within $epsilon^2$ of their
prescribed values in the generic set from
#link(ann)[the complex incidence argument]. For clarity, the
sites have full affine span, so differentiation of the three
force equations in the strengths has full rank. Thus over
a nonempty Zariski open set of strengths all complex solutions
in (1) are simple. Intersect this set with every sign translate
and exclude the finitely many signed total-charge hyperplanes.
The resulting open set meets every real open box since a nonzero
complex polynomial cannot vanish on a real open box.

This gives the optional global properties without disturbing
the transfer. It also permits rational choices of positions
and strengths of the new arrays, with no height claim.

#pagebreak()
= The radical curve of an axis

There are $d=n-3$ limiting locations $B_j$, one for each pair
or singleton. All are distinct. Fix a selected root $x_(star)$ and
use an axis
$
               x(t)=x_(star)+t v, quad norm(v)=1,
$
with a real direction $v$. Choose it neither parallel to any
$x_(star)-B_j$ nor perpendicular to any difference $B_j-B_k$
with $j!=k$. The limiting squared distances are
$
 D_(j)(t)=t^2+2t v dot (x_(star)-B_j)+norm(x_(star)-B_j)^2 .
$
They have simple nonreal conjugate roots. No two quadratics
share a root, since their linear coefficients differ.

Use the curve $y_j^2=D_(j)(t)$ for $1<=j<=d$. Delete the
points over the roots of the quadratics, infinity and the
zeros of
$
         det (x(t)-C_1,x(t)-C_2,x(t)-C_3).
$
This determinant is nonzero at $t=0$ by the choice of centers.
Write $surf^(∘)$ for the result. It is a connected unbranched
cover of the remaining plane. A loop around a single root of
one quadratic changes exactly its own sign, so the sign group
$G={plus.minus 1}^d$ is realized by continuation.

Filling only finitely many points gives a compact connected
Riemann surface $surf$. At a finite branch value the vanishing
square root is a local coordinate and the others are analytic
and nonzero. At infinity use $1/t$ and the functions $y_j/t$
whose squares are analytic and equal to one there. These charts
complete the finite cover of the sphere and give compactness.

Let $P$ be the point with positive roots over zero. Let $nu$
be normalized area on a small disk about zero whose closure
misses the deletions, lifted equally to all $2^d$ sheets.
Its support is compact in $surf^(∘)$ and it is $G$-invariant.

#pagebreak()
= Holomorphic amplitude corrections

Use the translated axis
$
             x_(epsilon)(t)=x_(star,epsilon)+t v
$
through the *actual* transferred root. Let $j(i)$ denote the
location label of site $i$. On $surf^(∘)$ take
$
 r_i=y_(j(i)) sqrt(frac(
     (x_(epsilon)(t)-p_i) dot (x_(epsilon)(t)-p_i),
     D_(j(i))(t))).
$
Use the analytic square root near one equal to one at one.
The inner ratios tend uniformly to one on each compact subset.

Take independent parameters $z_j$ with $1/R<abs(z_j)<R$.
Prescribe
$
                 a_i=q_i z_(j(i))
$
except at the first member of each pair. Solve (1) for
the three remaining strengths. On compact subsets of the
curve their three force columns converge uniformly to
$
                  (x(t)-C_j)/y_j^3, quad j=1,2,3,
$
numbering the pairs first. These columns are independent.
In the limit the weak sites contribute nothing and each pair
cancels exactly when its two strengths are $z_j,-z_j$.

We obtain holomorphic maps $Psi_epsilon$ into (1) on
exhausting domains of the curve times the open parameter box.
Explicitly, take the open sets where all the inner ratios are
within $1/2$ of one, the matrix is invertible and the resulting
strengths are in their prescribed annuli.

Every compact product is contained for all sufficiently small
$epsilon$. Indeed the inverse matrices stay uniformly bounded,
and the three solved $a_i/q_i$ converge uniformly to the
corresponding $z_j$. The prescribed ratios are already exact.
Thus we can use any fixed closed box with radii $1/B,B$ for
$1<B<R$, without claiming uniformity as $B$ approaches $R$.

#pagebreak()
= Equivariance under most sign changes

For $s in G$, let $tilde(s)$ be its extension to the $n$ sites,
using $s_(j(i))$ at site $i$. For $p in surf^(∘)$ we have
$
 Psi_(epsilon)(s p,s z)=tilde(s) dot Psi_(epsilon)(p,z),
 quad Psi_(epsilon)(P,bold(1))=P_(l,epsilon) . quad (4)
$
Here $bold(1)$ is the all-ones parameter and $l$ the target
under study. Indeed the ratios inside the square roots do not
change, so the distances change by the indicated signs.
The prescribed strengths do too. The force is preserved by the
simultaneous changes, and the three solved strengths are unique.
The domains on page six respect the simultaneous sign action.

At $(P,bold(1))$ the distance roots are positive and the actual
strengths $q_i$ already solve the system by the choice of
translated axis. Thus every test is evaluated at precisely the
same original data for the new array, regardless of which
target was used to choose the axis.

Let
$
        f_(epsilon)(p,z)=U(Psi_(epsilon)(p,z)).
$
It is bounded between zero and $2^n$ and subharmonic in the
curve variable and in each parameter separately. By (2), (4)
and nonnegativity,
$
        avg_(s in G) f_(epsilon)(s p,s z) <=8 . quad (5)
$
Indeed the subgroup has index $2^(n-d)=8$.

The maps are defined only on exhausting domains. Near a deleted
point even weak strengths can have large effects. We next use
boundedness of the *test*, with no uniform control of the
corrections on the entire punctured curve.

#pagebreak()
= A mean comparison on an exhausting curve

We give the details because the tests can change with the array.
Let $u_j$ be subharmonic on open subsets of $surf^(∘)$ containing
each compact subset eventually, with $0<=u_j<=C$ for fixed $C$.
Then
$
           limsup_(j->infinity) (u_(j)(P)-integral u_j dif nu)<=0 .
           quad (6)
$
Take a subsequence attaining the upper limit. By a diagonal
subsequence arrange convergence of $sup_B u_j$ for every
member $B$ of a countable basis of relatively compact open
sets. For $p in surf^(∘)$ let
$
                   v(p)=inf_(p in B) lim_j sup_B u_j .
$
This is upper semicontinuous, and every sequence $p_j -> p$
satisfies $limsup_j u_(j)(p_j)<=v(p)$. Conversely, for every
$p$ we can choose $p_j -> p$ with $u_(j)(p_j)->v(p)$ along this
same subsequence. Use nested basis neighborhoods shrinking to
$p$ and pass to the next one once its supremum stays within
the prescribed decreasing tolerance of its limit.

The function $v$ is subharmonic. In a coordinate disk use these
recovering centers and the circle submean inequality at any
fixed sufficiently small radius. The circles are eventually
in a common compact chart. Reverse Fatou, using $C$ and the
upper-limit inequality at moving points of the circles,
gives the circle submean inequality for $v$.

A bounded subharmonic function extends across each isolated
puncture by its upper limit. This follows by comparison with
harmonic functions on a disk, adding a small positive multiple
of the log distance to the puncture before applying the maximum
principle, then letting the multiple decrease to zero.
Thus $v$ extends to the compact connected $surf$ and is a
constant $c$ by the maximum principle.

#pagebreak()
= Why the disk averages recover the same constant

Use each of the finitely many disks in the definition of $nu$.
At its center there is a sequence of recovering points on
which $u_j$ tends to $c$. Apply the area submean inequality
with the fixed disk radius about these moving centers, in the
$t$ coordinate. The disks can be taken in a slightly larger
chart, and the area of their symmetric difference with the
original disk tends to zero. Boundedness implies that the
lower limit of the mean on the original disk is at least $c$.
The upper limit is at most $c$ by reverse Fatou.

Consequently $integral u_j dif nu -> c$ on the chosen subsequence,
while $limsup_j u_(j)(P)<=c$. This proves (6). Use of a single
subsequence for all centers is essential, since the averages
on all the sheets will be compared at the same input.

For $1<B<R$, define
$
          A_(epsilon)(z)=integral f_(epsilon)(p,z) dif nu(p)
$
on a neighborhood of the box $1/B<=abs(z_j)<=B$ for all small
$epsilon$. It is nonnegative and separately subharmonic by
the submean inequality and Fubini, with upper semicontinuity
from reverse Fatou. Invariance of $nu$ and (5) give
$
                   avg_(s in G) A_(epsilon)(s z) <=8 .
$
At $z=bold(1)$, (6) gives
$
       f_(epsilon)(P,bold(1))<=A_(epsilon)(bold(1))+o(1)
$
uniformly over the tests for fixed $n$ as $epsilon ->0^+$.
If this failed one could choose a sequence of offending
arrays and tests and apply (6) with $C=2^n$.
Only the single slice $z=bold(1)$ requires this limiting step.

#pagebreak()
= The one-variable comparison

We record the right half-annulus argument used in
#link(pair)[the pair estimate] to include nonsmooth tests.
Suppose $u$ is nonnegative and subharmonic on a neighborhood
of $1/B<=abs(w)<=B$ with
$
                   (u(w)+u(-w))/2<=D
$
there. On the closed right half of the annulus compare
$(u(w)+u(overline(w)))/2$ with
$
      D re (1+frac(2w,B+w)+frac(2/w,B+1/w)).
$
The latter is harmonic there. Both fractions have nonnegative
real part in this half-annulus. On the imaginary axis the
two arguments of $u$ are opposite, giving the boundary
comparison. On the outer circle the first fraction has real
part one, and on the inner circle so does the second. Thus
on those arcs the harmonic function is at least $2D$, which
bounds each value of $u$ by nonnegativity and the pair estimate.
By the maximum principle and evaluation at one,
$
                  u(1)<=(1+4/(B+1))D.
$

Apply this to the successive partial sign averages of
$A_epsilon$. Begin with the full average bounded by eight
throughout the box. Undo one sign average at a time, fixing
its parameter at one. The function averaged in the remaining
signs is separately subharmonic and nonnegative. Each step
therefore costs a factor $1+4/(B+1)$ uniformly over the
remaining parameters.

By (4) and the previous page this gives
$
 U(P_(l,epsilon))<=8(1+4/(B+1))^(d)+o(1).
$
Take the upper limit for fixed $B<R$, then let $B$ increase
to $R$. The root list is finite, so the maximum over it obeys
the same upper limit. Since $d=n-3$, this proves (3).

#pagebreak()
= Tests initially defined on generic fibers

Here are details for the optional convention on page two.
We may enlarge the exceptional algebraic set by all its sign
translates. The incidence with all distance roots nonzero
is a complex manifold. Locally $x$ and the choice of square
roots determine $r$. The derivative of the force in $a$
has rank three since the sites affinely span $RR^3$.
The strength annuli are open conditions on this manifold.

The exceptional set pulls back to a proper analytic subset
locally, with empty interior. To see this, replace $a_i$ by
$l_i=a_i/r_i^3$. The equation is
$sum_i l_i (x-p_i)=0$. One can take $x$ and $n-3$ free
coordinates of $l$ as global parameters before choosing square
roots and imposing the annulus restrictions. Indeed on the
subspace $sum_i l_i=0$ the left side is $-sum_i l_i p_i$,
so there is a fixed three-dimensional subspace on which this
map is invertible.

In these parameters the spatial derivative with strengths fixed is
$
                sum_i l_i (I-3 (x-p_i)(x-p_i)^top/r_i^2).
$
Its determinant is rational and nonzero somewhere. Use a
point on an open real site segment missing all sites, and
positive coefficients at the two ends balancing the field,
with all other coefficients zero. This test for a nonzero
rational function is independent of the annulus restrictions.
The derivative then has eigenvalues proportional to $-2,1,1$.

Thus simple lifts are dense in every chart. At simple lifts the
strengths are local coordinates by the implicit function theorem.
The inverse image of any proper algebraic exception in the
strengths therefore has no interior, as asserted.

#pagebreak()
= Extension with the same sign bound

Off the exceptional inverse image, (2) implies $0<=U<=2^n$.
Set the value at every missing point equal to the upper limit
from the complement. This gives a bounded upper semicontinuous
function on the incidence.

It remains plurisubharmonic. Locally consider a holomorphic
disk with center in a chart and take smaller closed subdisks
about the center. Translate such a disk in chart coordinates
by vectors tending to zero so that the centers avoid the
exceptional set and their values converge to the extended
value there. Each translated disk meets the analytic exception
in only isolated points, since its center is outside.
On each translated disk apply the one-variable removable
singularity argument of page eight and the submean inequality.
The values assigned at its isolated intersections are bounded
above by the ambient upper limits. Reverse Fatou on the boundary
circle then gives the required submean inequality at the center
of the given disk. This also works at centers already in the
complement using zero translation.

For the sign inequality use a small holomorphic disk through
any missing point leaving the exceptional set. Such a disk
exists by taking a line in local coordinates on which a defining
function is not identically zero. On sufficiently small punctured
disks (2) holds, since the exceptional set is sign invariant.
The finite average of the extended functions after sign changes
is subharmonic along the disk. Its center value is at most one
by the circle submean inequality. This proves (2) everywhere.

This argument applies to a test assigned separately on local
branches over a generic open set, provided the assignments agree
on continuation there. For example one may use a nonnegative
test on a union of connected components of that incidence
and zero on the others. The proof gives no freedom to assign
larger values just at exceptional points.

#pagebreak()
= The obstruction at record scale

Let $M(n)$ be the maximal number of isolated equilibria for
$n$ distinct sites with nonzero signed strengths. For an array
and a simple positive distance lift $P$, let $G(P)$ be the
supremum of $U(P)$ under (2) in the box of radius $R=n$.
Thus a test chosen specifically for this point is allowed.
Use $n>=2$ and write
$
              C_0=8 exp(4)+1.
$
Let $B(n)$ be the maximal number of simple real equilibria with
$G(P)<=C_0$ in one array. We may restrict the arrays in this
definition to no four sites coplanar, no three collinear, and
all signings having nonzero mass and regular equilibria only.

*Corollary.* For $n>=7$,
$
                    M(n-3)<=B(n)<=M(n).
$
Indeed the checked
#link("../proofs/Max/Hypotheses/PolyMax/Challenge/Maximum.lean")[maximum theorem]
gives an array realizing $M(n-3)$ with all equilibria regular.
Use its entire list on page two, with three extra sites.
For sufficiently small $epsilon$ the conclusion follows from
$(1+4/(n+1))^(n-3)<=exp(4)$. The upper bound follows since
every regular root is isolated.

Thus for any fixed nonnegative exponent, a polynomial bound
of that exponent for $B$ is equivalent to the corresponding
bound for $M$. Their upper exponential growth rates agree as
well. For example the checked
#link("../proofs/Max/Hypotheses/PolyMax/Challenge/Envelope.lean")[counting envelope]
gives for $n>=7$
$
            (n-6)^3 <= 96 B(n) + 16(n-3).
$
This produces simultaneous cubic counts with bounded pointwise
gain. The analytic comparison and the transfer in this note
are paper results.

#pagebreak()
= A control with separated sites

One can also have many simultaneous targets while the limiting
sites remain distinct. Take integers $K>=2$ and $m>=1$, now
$n=2K+m$. At height one take a regular $2K$-gon of radius one
about the vertical axis, with angles $theta_j=j pi/K$ and
strengths $(-1)^j$, $0<=j<2K$. Choose $m$ distinct heights
$b_l in (2,3)$ and weak sites $(d,0,b_l)$ of strength $epsilon$
for a common sufficiently small $d>0$, fixed before taking
$epsilon ->0^+$.

*Claim.* There are at least $(K-1)(2m-1)$ simultaneous simple
real roots at which (3) holds with $8$ replaced by $2^(2K-1)$
and exponent $n-3$ replaced by $m+1$.
The positions and strengths may again be perturbed by
$o(epsilon)$. In particular the sites can be in general position.

First consider the limiting axial force of the weak sites
divided by $epsilon$,
$
     f_d (t) = sum_l frac(t-b_l,((t-b_l)^2+d^2)^(3/2)).
$
It has at least $2m-1$ simple zeros, all above one, for small
$d$. In each gap the limit at $d=0$ decreases strictly from
positive to negative infinity with negative derivative.
That root persists. Near $b_l$ take $t=b_l+d y$ and multiply
by $d^2$. The result converges in $C^1$ locally in $y$ to
$y/(1+y^2)^(3/2)$, so another simple zero occurs there.

At each such zero the weak horizontal vector divided by
$epsilon$ on the axis is
$
        (w(t),0), quad
        w(t)=-sum_l frac(d,((t-b_l)^2+d^2)^(3/2))<0 .
$
This prevents a multiple zero in the transverse rescaling.

#pagebreak()
= Rescaling the transverse equations

Identify a real horizontal vector with a complex number $z$.
Write $D=1+(t-1)^2$. The leading term in the potential of the
strong polygon at height $t$ is
$
      a(t)(z^K+overline(z)^K), quad
      a(t)=2K binom(2K,K) 4^(-K) D^(-K-1/2).
$
Indeed expand each reciprocal square root of
$
      D+z overline(z)-z exp(-i theta_j)-overline(z) exp(i theta_j)
$
in the binomial series and sum with alternating signs.
Only angular frequencies congruent to $K$ modulo $2K$ survive.
Thus degrees below $K$ cancel and degree $K$ gives the displayed
coefficient. The expansion is real analytic near the axis.

The strong horizontal field begins with
$-2K a(t) overline(z)^(K-1)$ by taking the negative gradient.
Its vertical component is $O(abs(z)^K)$. Put
$z=epsilon^(1/(K-1)) Z$ and divide all three equations by
$epsilon$. They converge locally in $C^1$ in $(Z,t)$ to
$
 (-2K a(t) overline(Z)^(K-1)+w(t), f_d (t)).
$
This follows termwise near the axis, uniformly on compact
sets of the rescaled variables. The allowed $o(epsilon)$
perturbations contribute $o(1)$ also in first derivatives,
since all sites stay away from these neighborhoods for fixed
$d$.

Each of the $2m-1$ chosen axial zeros now gives $K-1$ distinct
nonzero solutions in $Z$. They are simple by the block triangular
derivative and the invertible real derivative of a conjugate
power away from zero. All these solutions persist for small
$epsilon$ and are simple in the original variables.

#pagebreak()
= The sign group of the polygon

Use pages five to ten with the vertical axis through each
limiting root. There is now one common strong radical and
$m$ distinct weak ones. In terms of the physical height $t$,
their limiting squares are
$
        1+(t-1)^2, quad (t-b_l)^2+d^2 .
$
They have simple disjoint branch pairs.
Use the translated axis through each perturbed root and put
the disk for the measure $nu$ around its limiting height.
The independent signs of the limiting curve give
$G={plus.minus 1}^(m+1)$.

For the amplitude correction solve for three different
polygon strengths. Their limiting force columns are independent
at every height other than one, since three different vertices
are noncollinear in the horizontal plane. Delete height one
as before. Prescribe the other strong strengths using a
single common parameter multiplying their actual values.
At the limit the entire polygon cancels on the axis, by the
zero signed mass and first moment. Thus the three solved
ratios converge to this same parameter. All weak strengths
have independent parameters. Equation (4) still holds, now
with one sign for the entire polygon.

The index of the group is $2^(2K-1)$. Substitution for the
index and the group dimension in the sign bound and the
one-variable comparison proves the claim.

For example, with $K=2$ this gives $2n-9$ simple targets with
the same absolute ceiling as on page thirteen for $R=n$.
For $K$ of order $log n$ we get at least order $n log n$
with a polynomial ceiling. For $K$ of order $n/(log n)$ we
get at least order $n^2/(log n)$ with a subexponential ceiling.
One first fixes $n$, then chooses $d$, then chooses sufficiently
small strengths. With evenly spaced heights, the limiting
sites have separation at least a constant times $1/n$ for
$d$ sufficiently small. There is no polynomial lower bound
here on the size of the general-position perturbations.

#pagebreak()
= What this prevents

For a single lift $P$ and nonnegative weight $U$ consider
$
 frac(U(P), sup_((a,x,r)) avg_s U(s a,x,s r))
$
with finite positive denominator, where the supremum ranges
over (1) in the box. This is one way to pay for counting
all signs simultaneously. In #link(ann)[the annulus method]
an algebraic estimate bounds the number of complex solutions
in a generic fiber. A pointwise sign-mean estimate then bounds
the average of the trace by that count times the denominator
displayed here. A high weight at every desired lift can recover
part of the exponential sign factor.

For arbitrary signed arrays this strategy faces a limitation
even with arbitrarily high degrees and strength-dependent
test functions. The ratio can be forced below the same
constant simultaneously at all the transferred roots for
boxes of radius $n$ or larger. Larger boxes are covered by
restriction. A separate polynomial bound on the number of
points with this limitation would already imply polynomial
Maxwell by page thirteen.

The argument still requires control on the full complex
incidence, allowing proper algebraic exceptions. It does not
rule out a direct estimate of a full trace sharper than the
worst-case pointwise bound times the number of lifts.
It also does not treat tests on restricted sets lacking
the indicated families of disks, or weights without the
subharmonicity hypothesis. The examples with close pairs
are highly degenerate in their limiting geometry. The sites
in the separated example approach an exact circle incidence.

The small parameter in the transfer can be taken arbitrarily
small. No inference about a uniform exponent at a prescribed
precision or a prescribed geometric margin follows. The
obstruction does not itself give new lower bounds for the
unrestricted maximal physical count.

#pagebreak()
= Testing the distinguished boundary

Fix $1<B<R$. Suppose also that each test is bounded over
compact strength boxes, uniformly over the lifts there. This
bound may depend on the box, test and array. It is an extra
hypothesis since lifts can escape even for bounded strengths.
Then it suffices to check (2) at all lifts for almost every
strength on each of the $2^n$ tori
$
        abs(a_i/q_i) in {1/B,B} quad (1<=i<=n)
$
with independent choices of radii and normalized angular measure.
The conclusion (3) holds with $B$ in place of $R$.

Indeed, on a sign-invariant Zariski open set the lifts are
finite simple local sheets by #link(ann)[the generic trace argument].
Take the maximum of the sign average over those sheets, or zero
for an empty fiber. This is locally bounded and plurisubharmonic,
so it extends across the excluded set by the argument on page
twelve. A proper algebraic subset has measure zero on each torus
by successive one-variable polynomial tests and Fubini.

Apply the submean comparison to the positive part of this
extended maximum minus one. In each variable its value inside
the annulus is at most the sum of the two disk Poisson averages
from the boundary circles, using inversion for the inner one.
Indeed, approximate each upper semicontinuous boundary function
from above by decreasing continuous majorants. The sum of their
nonnegative Poisson extensions dominates on both circles, so
apply the maximum principle and pass to the limit. Iterating in
all variables gives zero in the open box. Pages eleven and
twelve then recover (2) throughout that box.

If the bound over this closed box is uniform in the tests and
$epsilon$ for fixed $n$, one can even omit a fraction $o(1)$ of
each torus as $epsilon -> 0$. The Poisson densities are bounded
on every strictly smaller box, giving (2) there with right side
$1+o(1)$. Rescale and let the smaller radii increase to $B$.
