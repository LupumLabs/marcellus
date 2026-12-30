#set document(title: "Subexponential Coulomb counts outside a contact interpolation locus")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let lg = link("maxwell-logarithmic-contacts.typ")[the logarithmic contact argument]
#let ann = link("maxwell-annulus.typ")[the annulus note]
#let masks = link("maxwell-contact-masks.typ")[the integer mask argument]
#let incidence = link("maxwell-resonant-incidence.typ")[the resonance incidence bound]
#let curves = link("maxwell-contact-curves.typ")[the equilibrium curve argument]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let av = math.op("Avg")
#let ii = math.upright("i")
#let out = math.upright("out")
#let inn = math.upright("in")
#let pp = math.bb("P")

= A small exceptional region

For $n$ distinct real sites $p_i in RR^3$ and nonzero signed
strengths $q_i$, consider the isolated off-site zeros of
$
                  F(x)=sum_i frac(q_i (x-p_i),norm(x-p_i)^3).
$
Assume polynomial separation of sites, triangle areas,
strength magnitudes and distance from five-site contacts,
as made precise below. No test at a four-site contact is
required.

*Result.* Except where an entire family of polynomials takes
exponentially small values, the number of these equilibria is
at most $exp(O_(A)(n^gamma))$ for an absolute $gamma<1$.
The polynomials come from interpolation through certain
four-site contacts of the given array. They have degree
$o(n)$ and occupy a fraction $1-o(1)$ of the available
dimension. The exceptional region has volume at most
$exp(-n^c)$ for some absolute $c>0$ in two bounded charts.

This is a paper result. It uses #incidence and #lg.
A small volume need not contain few equilibria. The conclusion
that matters for counting is the simultaneous smallness of all
admissible sections at every remaining root. We describe the
exact common zero set as well, but obtain no uniform estimate
on the number of roots near it.

The technical issue is that a section chosen to cancel certain
poles may be arbitrarily small at other contacts. A radial
comparison with separate corrections at every logarithmic
scale avoids any lower bound on those values.

#pagebreak()
= The contact list

Fix $A>=1$. Normalize by a similarity and a common strength
factor to have $norm(p_i)<=1$ and $n^(-A)<=abs(q_i)<=1$.
Assume site separations and triangle areas at least $n^(-A)$.
Put $Q_(i)(x)=(x-p_i) dot (x-p_i)$ with the bilinear dot product
over $CC$. For any three labels let
$
                        x_0=b plus.minus ii R u
$
be either contact, where $b,R$ are the circumcenter and radius
and $u$ is a real unit normal. Assume at most one *other* label
has $abs(Q_(i)(x_0))<n^(-A)$ at this point.

For each quartet in label order, locally called $1,2,3,4$,
let $x_0$ be a contact of the first three, set $Delta=Q_(4)(x_0)$
and solve $sum_(i=1)^4 C_i (x_0-p_i)=0$ with $C_4=1$.
Choose the absolute $alpha<1$ in #incidence and set
$xi=exp(-exp(n^alpha))$. Put a quartet on the exceptional
list $cal(B)$ if
$
 abs(Delta)<=xi, quad
 abs(1+sum_(i=1)^3 C_i w_i^2)<=xi
 quad "for some" quad w_i^3=frac(q_i,q_4 C_i).
$
The two conjugate centers give the same decision. The $C_i$
are nonzero at such small defects by the triangle and separation
conditions, for large $n$. By pages 26–30 of #incidence there
is an absolute $0<epsilon<1$ with
$
                   abs(cal(B))=O(n^(3-epsilon)).
$
Fix $lambda=1-epsilon/4$, $d=ceil(n^lambda)$ and
$max(alpha,lambda)<gamma<1$. Write $L=n^gamma$.
All conclusions below are for sufficiently large $n$.

#pagebreak()
= The sections and the count

Use $Z(x)=(1,x,x dot x)$ on the quadric
$
                   cal(Q)={h b=y dot y} subset pp^4.
$
Let $E_d$ be the space of real homogeneous forms in $(h,y,b)$
of degree $d$ on $cal(Q)$. Represent them uniquely by
polynomials with no monomial divisible by $h b$, using
the displayed relation. Give $E_d$ the maximum absolute
coefficient norm in this basis.

In $E_d$ let $V$ consist of sections $S$ such that
$S(Z(x))$ vanishes to order at least three at both original
contact centers of every quartet in $cal(B)$. The dimension
and codimension satisfy
$
 dim E_d=binom(d+4,4)-binom(d+2,4), quad
 op("codim") V<=40 abs(cal(B)).
$
Indeed there are ten Taylor coefficients of orders zero
through two in three variables. In particular $dim E_d$
is asymptotic to $d^3/3$ and the codimension fraction
is $O(n^(-epsilon/4))$.

For nonzero representatives $Z$ put
$
   M(Z)=max_(S in V, norm(S)<=1) abs(S(Z)), quad
                 m([Z])=frac(M(Z),norm(Z)^d) ,
$
using the Hermitian norm on vectors. We claim the count
$
  abs({x " isolated equilibrium" : m([Z(x)]) >= exp(-L)})
                 <=exp(O_(A)(L)). quad (1)
$
The space $V$ in (1) is fixed before any regularization.
It can have much larger dimension than the corresponding
space after a perturbation. We therefore track how the
centers move, keeping the sections unchanged.

#pagebreak()
= Facts used from the contact calculation

For the moment use sites with no four coplanar and no right
triangles, generic real input strengths $q$ and geometric
bounds relaxed by fixed factors. The transfer from the original
data will be given below. In this part contact centers and
$Delta$ refer to the *perturbed* sites. Keep $cal(B)$ and $V$
from the original data. Write $P$ in estimates for bounds
$n^(O_(A)(1))$ which can increase between uses.

Vary $a_i=q_i zeta_i$ with $1/n<=abs(zeta_i)<=n$ and take all
complex lifts
$
   r_i^2=Q_(i)(x)!=0, quad sum_i frac(a_i (x-p_i),r_i^3)=0 .
$
On a nonempty sign-invariant Zariski open set of good inputs
they are locally holomorphic, simple and number
$D=2^n n^(O(1))$, by the
#link(pm+"ComplexDegree/Generic/Discriminant.lean")[full-fiber theorem].
Take $q$ good. Write
$
                   g_i=frac(Q_(i)(x),norm(Z(x))), quad
                   b_0=min_i abs(g_i).
$
For $tau$ a sufficiently small inverse power of $n$, every lift
with $b_0<=2tau$ belongs to a unique contact neighborhood.
By pages four through seven of #lg its quartet $I$ and choice
of center $x_0$ satisfy
$
 norm(x-x_0)<=P b_0, quad abs(Delta)<=P b_0, quad
 b_0<=abs(Q_(i)(x))<=P b_0 quad (i in I).
$
All outside $abs(Q_(l)(x))$ are at least $1/P$. No real
position is in these neighborhoods. The classification also
covers lifts approaching projective infinity. List all contacts
with $abs(Delta)<=P_0 tau$, where $P_0$ is twice the bound
on $abs(Delta)/b_0$ above, fixed before choosing $tau$.

#pagebreak()
= Radial disks and two perturbation conditions

At each listed contact, use fixed analytic square roots
$R_(l)(x)$ for the outside labels and exterior signs
$r_l=sigma_l R_(l)(x)$. For each tuple of those signs there
are 27 disks with parameter $t=r_4$, one through each choice
$(w_i^0)^3=a_i/(a_4 C_i)$ for $i<=3$. They have a common
inverse polynomial radius $r_0$. On the disks
$
 r_i=t (w_i^0+O(P abs(t)^2)) quad (i<=3), quad
                   x=x_0+O(P abs(t)^2).
$
The remaining equation is
$
 cal(R)(t)=Delta-H_0 t^2+O(P abs(t)^4)=0, quad
 H_0=1+sum_(i=1)^3 C_i (w_i^0)^2 .
$
The ratios $r_i/t$ inside the quartet and the outside radicals
have polynomial upper and inverse bounds. Disk zeros give
lifts. All lifts with $b_0<=2tau$ occur uniquely, and the
zeros are simple on good inputs. In particular a zero with
$abs(t)<=exp(-n)$ gives an inner lift with $b_0<tau$, distinct
across all disks. Indeed it is close to its own center with
the other labels bounded away from zero, and the disk choices
are unique. We have $Delta!=0$ by noncoplanarity.

We require the following of the perturbation.
+ If $I in.not cal(B)$ is listed and $abs(Delta)<xi/2$, then
  $abs(H_0)>=xi/2$ on all disks at $a=q$.
+ If $I in cal(B)$ is listed, the movement from the original
  center $x_0^*$ satisfies
  $
                  norm(x_0-x_0^*)<=P abs(Delta). quad (2)
  $
  We match conjugates by continuity of the ordered triangle.

#pagebreak()
= Applying the sections to the sign test

Use the cyclic ordering in #lg for the current sites. Along
the cycle each range $abs(Q_(i)(x))<=v$ has $O(n^(2/3))$
crossings simultaneously for every complex $x$ and $v>=0$.
For $1-2/n<=beta<=1-1/n$ set
$
 H=product_(i arrow.r j) frac(1+beta r_i/r_j,2).
$
The test on a lift starts as
$
 U_0=(5L+log abs(H)+log M(Z(x))
                     -frac(d,n) sum_i log abs(Q_(i)(x)))_+ . quad (3)
$
Set it to zero if either logarithm has a zero argument.
On a local holomorphic branch $U_0$ is continuous and
subharmonic along each complex line. Indeed maximize over
the compact ball of sections, using subharmonicity of
each logarithm of a holomorphic modulus and harmonicity
of the denominator logarithms. At a point the maximum is
attained and submean follows from a maximizing test.

At physical lifts, with positive distances, the arithmetic
and geometric means give $abs(H)>=beta^(n/2)$. The two
terms involving the sections and the denominator combine to
$
             log m([Z(x)])-frac(d,n) sum_i log abs(g_i).
$
All $abs(g_i)$ are bounded above by an absolute constant,
so the test is at least one if $m([Z(x)])>=exp(-2L)$.
We allow this slack in transferring (1).

For $b_0>=tau/2$ this same combination has upper bound
$O_(A)(d log n)=o(L)$ since $m$ is at most the number of basis
monomials. Thus $U_0<=exp(12L) abs(H)^2$ there for large $n$.

#pagebreak()
= Keeping rare exterior choices

We recall the sign estimates to specify the losses in (3).
On any set $E$ of retained edges let $H_E$ denote the product
of their factors. When the incident radii have polynomial
upper and inverse bounds after common rescaling, then
$
  av_sigma abs(H_(E)(sigma r))^2
       <= 2^(1-abs(E)) exp(O_(A)(n^(2/3) log n)).
$
The edge signs have the law of independent signs conditioned
to have product one on the full cycle. Each independent factor
averages in squared modulus to at most
$max(1,abs(Q_i/Q_j))/2$. Integration of the crossing bound
over logarithmic thresholds proves the estimate for the full
cycle. For exterior edges at a center use the same crossing
bound, ignoring labels outside the retained edges when
summing log differences.

At each listed center take the exterior product $H_out$ over
edges with both ends outside the quartet, omitting at most
eight factors. Choose one $beta$ so that each retained factor
there has modulus at least $n^(-12)/2$ for either relative
sign. The $O(n^5)$ tests exclude intervals of total length
$O(n^(-7))$, since a forbidden $abs(1+beta z)<n^(-12)$
requires $abs(z)>=1/2$. Choose this bias on a preliminary
list before finally shrinking $tau$.

Enable precisely the exterior tuples satisfying
$
                abs(H_(out)(x_0,sigma))>=exp(-8L).
$
By the sign estimate and Markov's inequality the fraction
enabled per contact is at most $2^(-n) exp(O_(A)(L))$.
This decision is independent of the strengths $a$.
Since there are at most $2 binom(n,4)$ centers, $2^(n-4)$
tuples per center and 27 disks per tuple, the number of
enabled disks is at most $exp(O_(A)(L))$.

#pagebreak()
= Controlling the inner region

On the collar $tau/2<=b_0<=2tau$ the logarithm of the
exterior product modulus changes by at most one from its
center value, by the bias bound and the analytic estimates
on a sufficiently small collar. The other at most eight factors
have polynomial upper bounds. Thus (3) vanishes throughout
the collar for disabled tuples. Set the inner test $U$ to
zero on these tuples. Outside, meaning $b_0>=tau$, use $U_0$.

Let $b_I$ be the number of edges entering the listed quartet
from its exterior. We have $1<=b_I<=4$. Put
$
              s=log(1/abs(t)), quad a_I=b_I+8d/n .
$
For an inner lift with $b_0<tau$, each entering edge contributes
at most $s+O_(A)(log n)$ in the logarithm. Each other factor
contributes at most $O_(A)(log n)$. The denominator in (3)
contributes $(8d/n) s+O_(A)(d log n)$ since the four inside
$abs(Q_i)$ are comparable to $abs(t)^2$ up to polynomial
factors. Hence
$
        U_0<= (a_I s+log M(Z(x)))_+ + O_(A)(n log n). quad (4)
$

For $I in cal(B)$, use $U=U_0$ on the enabled inner lifts.
The disk equation gives $abs(Delta)<=P abs(t)^2$, so that
(2) gives $norm(x-x_0^*)<=P abs(t)^2$. Every section in the
unit ball vanishes to order three there. Its affine polynomial
has degree at most $2d$ and Taylor coefficients at polynomially
bounded centers at most $exp(O_(A)(d log n))$ by expansion.
Thus
$
              M(Z(x))<=exp(O_(A)(d log n)) abs(t)^6 .
$
As $a_I<=5$ for large $n$, (4) costs only $O_(A)(n log n)$
per enabled lift here.

#pagebreak()
= A radial upper bound on the other disks

Now take a listed $I in.not cal(B)$ and either center.
For $0<=j<=2$ let $A_j$ be the largest modulus of any Taylor
coefficient of degree $j$ of $S(Z(x))$ at this center $x_0$,
maximized over the unit ball of $V$. Use $log 0=-infinity$.
Define
$
 psi(s)=max(0, max_(0<=j<=2)
              ((a_I-2j)s+log A_j-n^2)).
$
This is fixed as the strengths vary. It vanishes for $s<=n$
and is convex and nondecreasing on $s>=0$. Indeed
$log A_j<=O_(A)(d log n)$ and any term of nonpositive slope
is inactive there.

On these enabled inner lifts take
$
                U=max(U_0,psi(s)).
$
Here $s$ is harmonic on the local branches because $t=r_4$
is nonzero. There is no change to $U_0$ on the collar, where $s=O_(A)(log n)$.
Together with the disabled-tuple rule, $U$ is continuous
and subharmonic along local holomorphic branches.

Taylor expansion and $norm(x-x_0)<=P abs(t)^2$ give
$
 M(Z(x))<=exp(O_(A)(d log n))
          (abs(t)^6+sum_(j=0)^2 A_j abs(t)^(2j)).
$
Combining with (4), since $a_I<=5$, yields
$
                  psi(s)<=U<=psi(s)+O_(A)(n^2). quad (5)
$
This is why the modification is useful. The upper bound
depends only on Taylor sizes at the center. The lower bound
uses no control of cancellation along the initial tangent
of a branch, even if every section vanishes there.

#pagebreak()
= Jensen's formula at all required scales

The function on the preceding page has a representation
$
        psi(s)=sum_l c_l (s-h_l)_+, quad
        c_l>=0, quad h_l>=n, quad sum_l c_l<=5
$
on $s>=0$, taking the jumps of slope. For any such threshold
$h$ put $rho=exp(-h)$ and
$
     J_h=(log (1/abs(Delta))-2h)_+, quad
     Y_h=sum_(cal(R)(t)=0, abs(t)<rho) log frac(rho,abs(t)).
$
All these zeros on the disk give distinct inner lifts.
Uniformly on our annuli Jensen's formula gives
$
 Y_h <= log(1+frac(P rho^2,abs(Delta)))<=J_h+O_(A)(log n),
$
by the disk equation. At $a=q$ we claim
$
                  Y_h>=J_h-O(exp(n^alpha)). quad (6)
$
This is immediate if $abs(Delta)>=xi/2$ or $J_h=0$.
Otherwise consider the scaled holomorphic function
$
                  G(z)=rho^(-2) cal(R)(rho z).
$
Its constant term has modulus at most one, so $abs(G)<=P$
on the unit disk. Its quadratic coefficient has modulus
at least $xi/2$. By Cauchy's inequality, somewhere on the
circle of radius $1/2$ we have $abs(G)>=xi/8$. The Poisson
density there relative to uniform boundary measure is
at least $1/3$. Applied to $log(abs(G)/P)<=0$, submean
gives a boundary mean at least three times the value there.
Jensen's formula at zero gives (6), also with boundary zeros
by limits.

The scaling of $G$ matters. The error in (6) is independent
of $h$, even when one of the $A_j$ is arbitrarily small.

#pagebreak()
= Comparison of the whole trace

Sum $U$ over the $D$ lifts, calling the result $T(a)$.
Use the constant correction
$
 J=sum_("enabled disks with" I in.not cal(B)) sum_l c_l J_(h_l).
$
All data in the inner sum are independent of $a$, and the
number of inside choices per enabled tuple is always 27.
The sum over the inner lifts of $psi(s)$ on each such disk
equals $sum_l c_l Y_(h_l)$, by the support property $h_l>=n$.

Let $T_out$ be the outside part of $T$ and $N_inn$ the number
of enabled inner lifts. Use (5), the Jensen upper estimate
and the polynomial bound on the exceptional disks to get
$
 W=(T-J)_+ <= T_out+P N_inn+exp(O_(A)(L)).
$
Under independent sign changes of the strengths, flipping
the corresponding radii gives a bijection of fibers preserving
positions. Outside use page six and the sign estimate on
the full cycle, rescaling to moduli $sqrt(abs(g_i))$.
Inside, the exterior sign tuple becomes uniform. Thus
$
              av_sigma W(sigma a)<=exp(O_(A)(L)).
$
This uses $D=2^n n^(O(1))$ and the enabled fraction on page
seven, without any estimate per disk for its number of zeros.

As in #lg, page thirteen, $W$ is continuous and separately
subharmonic on good inputs, and bounded by the sign estimate
even close to excluded inputs. Along each slice through a
good input the excluded set is finite, including after sign
changes. The right-half-annulus comparison removes each
sign average at cost $1+4/(n+1)$ and all of them at cost
at most $exp(4)$. Hence $W(q)<=exp(O_(A)(L))$.
By (6) the inner contribution at $q$ is at least
$J-exp(O_(A)(L))$ since $alpha<gamma$. Thus
$T_(out)(q)<=exp(O_(A)(L))$, as required on these fibers.

#pagebreak()
= Preserving the original interpolation conditions

Return to the original array. We justify the two conditions
on page five while retaining at least the count in (1) with
$m>=exp(-2L)$ after perturbation. This concerns the *same*
function $m([Z])$ throughout.

The first condition follows by ordinary continuity for every
sufficiently small perturbation. A quartet outside $cal(B)$
with originally $abs(Delta)>xi$ cannot enter the tighter test.
Otherwise all 27 coefficients originally have modulus greater
than $xi$. The coefficients vary continuously as a finite
collection. For (2), whenever the original $Delta$ is nonzero,
ordinary continuity also suffices since the original center
movement is zero. There is no uniform restriction on how
small we can take the perturbation.

For an exact circle, consider the real oriented volume
$
       V_I=det(p_2-p_1,p_3-p_1,p_4-p_1).
$
It is zero initially. Its partial gradient in any one site
is up to sign a cross product of differences of the other
three, of norm at least $2n^(-A)$. For perturbed sites
$
 abs(op("Im") Delta)=
   frac(2 R abs(V_I),norm((p_2-p_1) times (p_3-p_1))).
$
The radius is bounded below by $1/P$. The two original
centers move by at most $P$ times the largest displacement
among the four sites, by the Gram and normal formulas.
It is therefore enough to have absolute volume after
perturbation at least $1/P$ times that displacement.

We achieve this first for all circles touched by a single
moving site and then for the untouched ones. The argument
uses almost every direction in the local splitting result,
since a set of positive measure of directions must also
meet the volume conditions.

#pagebreak()
= Two choices of displacement

Around each root counted in (1) take disjoint neighborhoods
with $m>exp(-2L)$, by continuity. One may start with any
finite selection. Fix a site to move. Choose a displacement
vector $e$ in the unit ball such that for every exact
quartet containing that site the directional derivative of
$V_I$ has modulus at least $n^(-A-6)$. This holds on a set
of positive measure by the volume bound for a slab in the
ball and the union bound over at most $n^4$ quartets.

Also choose $e$ in the full measure sets of
#link(pm+"OneSite.lean")[the local paired-hit theorem] and
#link(pm+"Splitting/Generic.lean")[regularity] used in
#link(pm+"Splitting/Selection.lean")[one-site selection].
For regularity take the countable intersection for both signs
of the displacements $e/k$, $k>=1$. For large $k$ each
neighborhood contains two distinct roots allowing either sign,
so one sign has at least the required total, all regular.
The selected signed displacement gives the needed volume
bound on the touched circles by linearity in one site.

Now move all sites by a much smaller amount preserving those
volume bounds up to a factor two and preserving the selected
regular roots in their neighborhoods by the implicit function
theorem. For each untouched exact circle require directional
derivative of its volume of modulus at least $n^(-A-6)$.
Choose the directions independently in the unit balls. By
conditioning on three of its sites the same slab estimate and
union bound apply. Use a sufficiently small common positive
step, so that the derivative bound gives the volume bound.
The directions can also avoid all nongeneric site conditions
after the move, since these are nontrivial polynomial exclusions.
Finally choose good real strengths sufficiently nearby.
This proves (2) for the original centers, the first condition
and the transfer of (1).

#pagebreak()
= Size of the exceptional region

Use the charts of the real projective quadric given by
$
            Z(x)=(1,x,norm(x)^2), quad
            Z'(x)=(norm(x)^2,x,1), quad norm(x)<=1 .
$
They cover the real locus, including infinity, by inversion.
Fix any $S in V$ with coefficient norm one. On either chart
its polynomial $f$ of degree at most $2d$ satisfies
$
                 max_(norm(x)<=1) abs(f(x))
                     >=exp(-O(d log(d+1))).
$
Indeed on the first chart the pieces of degree at most $d$
use the basis monomials without $b$. The piece of degree
$d+j$, $j>0$, is $norm(x)^(2j)$ times the homogeneous
coefficient polynomial belonging to $b^j$. One of these
coefficient polynomials, allowing the pieces of degree at
most $d$, has a coefficient of modulus one. On the ball its
supremum is at least the stated scale by tensor interpolation
on equally spaced grids in $[-1/2,1/2]^3$. Each univariate
Lagrange basis polynomial has coefficient sum in absolute
values at most $(C d)^(C d)$, directly by the product formula.
By homogeneity one can take a point on the unit sphere. There
the corresponding piece has the same value. Apply univariate
interpolation in the radial variable to get the claim for $f$.
For the other chart exchange $h$ and $b$.

Choose a point attaining the displayed maximum. From it take
any ray with parameter in $[0,2]$. Wherever $m<exp(-L)$
in the chart we have $abs(f)<=exp(-L/2)$ for large $n$.
If these parameters have length $l>0$, one can choose
$2d+1$ of them mutually separated by $l/(8d+4)$ by successively
removing intervals centered on the chosen points with this radius. Lagrange interpolation
back at zero gives
$
              exp(-O(d log(d+1)))<= (C d/l)^(C d) exp(-L/2).
$

#pagebreak()
= The exact base locus

Since $d log(d+1)=o(L)$, the last estimate gives
$l<=exp(-c L/d)$ for an absolute $c>0$. Integrating in polar
coordinates from the maximum point proves the asserted
volume estimate, even using a single normalized section.

For every $[Z]$ with $m([Z])<exp(-L)$ one also obtains a
complex zero of *each* normalized section within distance
$exp(-c L/d)$ in the corresponding affine chart. Indeed
restrict $f$ to the line segment from this point to the
maximum, parametrized by $[0,1]$. If the nearest complex
root to parameter zero were at distance $a>0$, factoring
the polynomial gives
$
          abs(f("maximum"))<=abs(f("start")) (1+1/a)^(2d).
$
The preceding bounds give the claim. The complex zeros found
this way can be different for different sections.

For comparison consider the exact common zero set on
$cal(Q)$ over $CC$. Its surface components have total
degree at most
$
                  O(abs(cal(B))/d^2)=O(n^(1-epsilon/2)).
$
Indeed the coordinate ring of the affine cone is factorial,
as explained in #curves, page six. One inverts the prime
element $h$ to obtain a Laurent polynomial ring. Take the
homogeneous greatest common divisor of all sections in a
basis of $V$ over $CC$, complexifying the original real space.
If its degree is $e$, all sections belong to its multiples.
By the dimension formula on page three,
$
  c e d^2<=dim E_d-dim E_(d-e)<=40 abs(cal(B))
$
for an absolute $c>0$. The product cuts a divisor of degree
$2e$ on the quadric, which proves the estimate.

#pagebreak()
= The remaining distinction

After removing the common divisor, choose one nonzero
section in the remaining space and then a second avoiding
every irreducible divisor of the first. This is possible
by the absence of a common factor and finite union of
proper linear subspaces. For positive remaining degree the
two sections intersect on the quadric in a curve of total
degree at most $2d^2$ by Bézout. For degree zero the residual
base locus is empty.

The isolated physical equilibria lying *exactly* in this
residual locus number $O(d^4 n^3)$. Take the union of the curve and its conjugate and pass to
the first affine chart, projecting to the three position
coordinates. The degree is at most $4d^2$, since linear
projection does not increase degree.
Apply the algebraic curve bound in
#link("maxwell-pencil.typ")[the pencil note] to this real
curve, including any isolated real points of the curve.
An isolated equilibrium in space is isolated on its
restriction as well.

This leaves at least two separate problems. The common
surface divisor may have physical points. Also, simultaneous
small values only give nearby complex zeros separately,
with neither exact incidence nor transversality. A local
count inside the thin exceptional region requires an additional
argument, even if no common surface is present.
