#set document(title: "Following one projective direction on a Coulomb curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let ct = link("maxwell-contact-transfers.typ")[cyclic estimates]
#let pe = link("maxwell-polar-entropy.typ")[exit entropy examples]
#let gj = link("maxwell-green-jets.typ")[Green jet comparison]
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let ii = math.upright("i")
#let proj = $bb(P)^1$

= Following one projective direction

Suppose the squared distances of a group of
charges vary approximately as homogeneous forms
of two variables, apart from a common factor.
For example, these can be quadratic forms on
a parametrized null cone. We bound the number
of lists of signs needed to capture a portion
of harmonic measure from a given sign packet.

Our estimate permits many other degrees of
freedom in the motion. We use just one holomorphic
map to the projective line. To terminate the
argument we need a large ratio of *actual*
squared distances close to one chosen direction.
This works even when the projective map itself
visits that direction.

The method is to follow two short arcs, in
small steps. Only a few of the model zeros
need lie close to these arcs, allowing separate
exceptions at the endpoints. Each step can
simultaneously control the switches of a
second group of labels by the #ct.

At polynomial margins the resulting cost can
be subexponential even for polynomially large
logarithms of the strength ratios. The #pe
give a reason to allow a small success probability.
The bounds here are on paper and conditional on
a projective description throughout the motion.

#pagebreak()
= Directional data

Use a compact connected bordered Riemann surface
with smooth nonempty boundary. Take a holomorphic
map $t$ to #proj, and at most $n$ nonvanishing
holomorphic functions $G_i$ with continuous square
roots $v_i$. The holomorphic data are defined on
a neighborhood of the closed surface. Start at
an interior point $P$ and use harmonic measure
at first exit.

We use chordal distance
$
        d(z,w)=abs(det(z,w))
$
on projective points represented by unit columns
in $CC^2$. In this formula use the columns of
the two points as arguments. Equivalently this
is half the Euclidean distance on the unit
two-sphere. For a projective point $a$ take a
complex unit row $l_a$ vanishing there. Thus
$abs(l_a z)=d(a,[z])$ for a unit $z$.

Fix a positive integer $k$, the degree. Take
$0<h<h_0 (k)$ small and $0<tau<=1/2$.
For each modeled label take $c_i!=0$ and
$k$ projective points $a_(i u)$ with repetitions
allowed. At every point with $t=[z]$, $norm(z)=1$,
require that there is one $lambda!=0$ with
$
 abs(frac(G_i,lambda c_i)
                 -product_(u=1)^k (l_(a_(i u)) z))<=delta_i          quad (1)
$
for all modeled labels. Choice of phase of $z$
is immaterial. No regularity of the choices of
$lambda$ is required. One may take
$delta_i=(h tau)^(10k)$ throughout. We also
give weaker requirements. All upper constants
in the directional argument can depend on $k$
only.

#pagebreak()
= Start and target

Write $a=t(P)$ and choose one model zero $b$ of
a label $l$. For a second modeled label $j$,
require
$
  min_u d(b,a_(j u))>=tau, quad
               log abs(frac(G_j c_l,G_l c_j))<=D             quad (2)
$
throughout, with $D>=1$. Require errors at most
$(h tau)^(10k)$ on $j,l$. For any other label
we need (1) only if it is nonexceptional, with
$
 r(x)=max(tau,min(d(x,a),d(x,b))), \
                 delta_i<=h^(2k) product_(u=1)^k r(a_(i u)) .
$

Allow up to $m$ exceptional labels, counting

+ all labels without a model,
+ every label having some model zero at distance
  less than $tau$ from $a$ or from $b$.

In particular $l$ is exceptional. The conditions
on $l,j$ remain in force whether or not either
is exceptional. Define
$
 T=1+log(1/tau), quad J=ceil(C (h^(-1) T+log(2+D))), \
               B=min(n,m+ceil(C n h)) .                       quad (3)
$
Constants in (3) can be taken sufficiently large.

An input specifies one unit direction per label,
with tolerance $pi/5$ in the argument of $v_i (P)$.
An output packet gives an open half-plane through
zero at each label, tested on $v_i$ at exit.
Only labels on the given list are tested. A
separate list will be treated simultaneously
in the Coulomb application.

#pagebreak()
= A common list at exit

*Theorem 1.* Given the input directions, there
is a common list of at most
$
         C (h tau)^(-6) sum_(s=0)^B binom(n,s) 4^s          quad (4)
$
output packets whose union has harmonic measure
at least $exp(-J)$ from any matching start.

Here (4) holds for fixed model zero lists on
the modeled labels. The constants $c_i$ can vary.
One can freely vary the starting point, the
exceptional set, the target, the two labels in
(2), the surface, the map, the functions and
the choices of phases. The same conclusion holds when
each zero differs by at most $h tau$ from
a fixed reference zero. For several sets of
references take the union of the lists. Only
the references on nonexceptional labels have
to be supplied, with dummy choices allowed on
the others.

The proof gives a rule of at most $J$ consecutive
stops. At each step one can also require any
measurable test on that step with conditional
failure probability at most $p_0$, given its
starting history, under the original motion
up to the indicated next stop. Here $p_0>0$
is an absolute constant. This changes only
the constant in $J$. No independence of the
extra test is needed.

In $J$ and in the logarithm of (4), the
dependence on the inverse endpoint margin
$1/tau$ is only logarithmic at fixed $h,m,D$.
This allows highly concentrated model zeros.

#pagebreak()
= Choosing two arcs

Join $a$ and $b$ by shortest great circle
arcs from these two points to a common point
$y$. For now take $y$ uniformly on the sphere
outside the caps of chordal radius $1/4$ about
both endpoints and their antipodes. The allowed
set has probability at least $3/4$ under the
uniform law on the whole sphere.

For an endpoint $e$ and model zero $x$ with
$d(x,e)>=tau$, declare a loss if the arc from
$e$ comes within $M h d(x,e)$ of $x$, for
$M$ a sufficiently large constant depending
only on $k$. The probability is $O_k (h)$. Indeed the arc has
angular length bounded away from $pi$. A loss
is impossible if the angle $theta$ from $e$
to $x$ is too close to $pi$. Otherwise
$sin theta>=c d(x,e)$. Before conditioning, the
unit normal to the great circle is uniform
on a circle perpendicular to $e$ in three-space.
Its scalar product with $x$, in unit sphere
coordinates, has law $sin theta cos phi$ for
a uniform angle $phi$. A loss requires modulus
at most $2 M h d(x,e)$. Conditioning costs at
most a factor $4/3$.

Thus fix $y$ losing at most $C n h$ additional
labels in total. Call the remaining nonexceptional
labels good. On each arc, thicken at each point
$w$ by chordal radius $h max(tau,d(w,e))$.
Every point $t$ in this tube satisfies
$
                 d(t,x)>=M h d(x,e)/2>=M h r(x)/2                 quad (5)
$
for every zero of a good label. This follows
by the triangle inequality using
$d(w,e)<=d(w,x)+d(x,e)$.

#pagebreak()
= Travel in small steps

Use Brownian motion for a smooth conformal
metric, stopped on actual exit. On each arc
choose successive nodes with spacing at most
$h R/100$ where $R=max(tau,d(w,e))$ at the
next node $w$. This needs at most $C T/h$
nodes, by using spacings proportional to $h tau$
up to radius $tau$ and to $h$ times the inner
radius on each dyadic annulus. Indeed the angular
length used at radii at most $s$ is $O(s)$.
Use the first arc outward and the second inward.
Consecutive $R$'s have ratios at most four in
either direction, including the change at $y$.

Aim for distance at most $h R/100$ from $w$.
Skip a step if already there. Otherwise stop
on reaching this distance or $h R/2$, or at
actual exit if earlier. The initial distance is
at most $h R/20$. Count actual exit, including
a tie, and the inner stop as successes. Until
the stop we stay in the tube.

This succeeds with conditional probability
bounded below by an absolute positive constant.
Indeed rotate $w$ to the origin of a spherical
coordinate $xi$ with
$abs(xi)=d(t,w)/sqrt(1-d(t,w)^2)$. The logarithm
of its modulus is bounded harmonic on the
closed annulus pulled back by $t$. Its expected
value at stopping is its initial value. The
outer hit costs a fixed fraction of the log
width, giving the assertion. This proof allows
constant maps and ramification. All stops are
bounded by the almost surely finite actual
exit time.

#pagebreak()
= Forcing exit

At $b$ continue shrinking the inner radius by
halves until it is at most $(h tau)^(6k)$. Use
outer radius twice the preceding inner radius.
The same proof costs $O_k (log(1/(h tau)))$
more steps and remains in the tube at $b$.

If still inside, set $H_0=log(1/(h tau))$ and
$
             x=log abs(frac(G_j c_l,G_l c_j)).
$
Now $x>=4 k H_0$. Indeed after scaling, the
numerator has modulus at least $(tau/2)^k/2$,
the denominator at most $2 (h tau)^(6k)$.
At $x=x_0$ stop on reaching $x_0/2$ or $2x_0$
or on actual exit. Only a lower stop before
exit fails. By harmonicity of $x$ the success
probability is at least $1/3$. Repeating until
exit requires at most $C log(2+D)$ successes
by (2).

On this part of the path $x>=2 k H_0$, so
by (1)
$
               product_(u=1)^k d(t,a_(l u))<=3(h tau)^(2k).
$
Thus $t$ remains in the union of the $k$
closed disks of radius $3(h tau)^2$ about
these zeros. By continuity it stays in the
component containing $b$, of diameter at most
$6 k (h tau)^2<h tau$. This proves (5)
until actual exit, even with multiple zeros.

The lower probabilities in all steps are
absolute. Take $p_0$ smaller than half their
minimum. A union bound within each step and
the product rule give $exp(-J)$ as claimed
after increasing $C$ in (3).

#pagebreak()
= A record of just three points

Compare the successful path to a prefix of
the two arcs. During each step traverse the
short piece between its nodes. Include the
last step even on early exit. Insert pauses
in the actual path for skipped steps. After
reaching $b$ keep the comparison path there.
This gives a path consisting of at most two
arcs, with the initial point, the end of the
first arc used and the final point as vertices.
Repeat a vertex if necessary.

On a step to $w$ every point on the short piece
is within $h R/100$ of $w$, so the two paths
are within $h R$. The tubes and (5) apply
to both. For a good model zero $x$,
$d(w,e)<=d(w,x)+d(x,e)$ and $tau<=d(x,e)$.
Thus the distance between the paths divided
by the distance from the comparison point to
$x$ is at most $C/M$, taking $h$ small.
The assertion holds also in the final disk
at $b$.

Round each vertex to a fixed net of mesh
$h tau$ on the sphere. Replacing the arcs by
the corresponding shortest arcs changes
positions by $O(h tau)$, using proportional
angular length on each arc. Indeed all arcs
have length bounded away from $pi$, and
shortest arc interpolation is smooth with
bounded derivatives on this compact set,
also at coincident endpoints. This follows
directly by the spherical interpolation
coefficients $frac(sin(s theta),sin theta)$ with
$0<=s<=1$, extended smoothly at $theta=0$
as functions of $cos theta$.

#pagebreak()
= Transporting the square roots

On the rounded path take a fixed continuous
lift to unit columns $z_0$, one choice per
record of vertices. Along the actual path
use the lift $z$ phase aligned with $z_0$.
For a good zero $x$ and its reference $x_0$
align the unit rows in the same way, absorbing
constant phases in $c_i$. The norm difference
of aligned representatives is at most $sqrt(2)$
times chordal distance by the inner product
formula. Thus
$
           abs(frac(l_(x_0) z_0,l_x z)-1)<=C/M .
$
This uses page eight, (5) and the triangle
inequality. All phases can be aligned
continuously since the paired points avoid
antipodes.

Let $P_i$ be the product of the $k$ reference
evaluations on the rounded path. By (1), (5)
we have $abs(G_i/(lambda c_i P_i)-1)<10^(-4)$
on good labels for $M$ large and $h$ small.
Indeed the relative error from (1) before
rounding is at most $(2h/M)^k$. Use
$G_i/(c_i P_i)$ on one good label as a
continuous substitute for $lambda$, at most
tripling the error.

Take continuous square roots of this substitute
and of each used $P_i$ along the path. Divide
$v_i$ by the product of these two roots and
a fixed root of $c_i$. The quotient stays
near one of $plus.minus 1$. Its change of argument
modulo $2pi$ is less than $1/50$ in modulus.
The rotation of the root of $P_i$ depends
only on the record and references.

#pagebreak()
= Counting the records

For every record add to each input direction
the recorded rotation and one common rotation
rounded to a mesh of size $pi/40$. The error
is less than $pi/2$, giving the half-planes.
There are $O((h tau)^(-6))$ records by the
area of spherical caps.

Enumerate also all subsets of at most $B$
other labels and allow four half-planes on
each such label. Ignore any proposed record
on which some required reference product
vanishes. This costs (4), including the case
of no good labels. This proves Theorem 1.

== Two variants

The same argument works if instead of (2)
we have a forbidden disk $d(t,b)<(h tau)^(6k)$.
We need no labels $l,j$ or special error
bounds in this case. Count the same exceptions
for $a,b$, take $D=1$ and omit the logarithm
test on page seven. Reaching the inside of
the disk is impossible. Use strict inequality
in the last target radius by adding one more
halving.

One may ask for narrower packets if the input
directions have smaller tolerance. For example,
from tolerance $pi/100$ one may use output
angular radius $pi/12$, by taking a finer
fixed mesh for the common rotation and using
a sufficiently large fixed number of sectors
on exceptions. Replace $4^s$ by $C^s$ in (4).

#pagebreak()
= Coulomb data

Use the #gc on $n>=4$ distinct real sites
$p_i$ in the unit ball of three-space. Require
least singular value at least $e^(-L)$ for
every four distinct columns from
$(1,p_i,norm(p_i)^2),(0,0,1)$, with
$L>=ell=log(n+2)$. For nonzero real or complex
charges with $abs(q_1)=max_i abs(q_i)=1$, put
$
   D_i=-log abs(q_i), quad b_i=p_i-p_1, quad u=z dot z, \
   G_i=1-2b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
        H=sum_i frac(q_i,v_i^3)(z-u b_i,z times b_i).
$
Here $z in CC^3$ with bilinear products and
Hermitian norms. Work on the normalization
of the polar curve of the #pa using two rows
on $H$. Take $Omega={norm(H)<r}$ for regular
$1<r<2$. Each real off-site equilibrium gives a
physical start, one point over the inversion
at $p_1$ with positive roots. Write $g$ for
the sum of their positive Green functions
in $Omega$, using logarithmic poles of unit
weight.

Take $V=Omega$, ${g>F}$ in $Omega$ or
${norm(H)<r e^(-F)}$ with $F>=0$ and regular
boundary. We use two inputs from the #gc and
the #ct.

+ Summed exit measure from the physical starts
  costs at most $(1+F)e^(C L)$ per packet.
+ On the closure,
  $e^(-D_i-C L)<=abs(G_i)<=e^(C L)$ and all
  but at most three $abs(G_i)$ are at least
  $e^(-C L)$ at each point.

#pagebreak()
= Combining two groups

Fix a depth $A>=L$ and put
$
       S={i:D_i<=A}, quad W={1,...,n} without S, \
       K=n^(2/3)L+A, quad
       Z=min(n,m+ceil(C(n h+J K))), \
       M=e^(C (L+J)) sum_(s=0)^Z binom(n,s) C^s .            quad (6)
$
Use (3) in these definitions. Here and below
$C$ can be sufficiently large in terms of $k$.

*Theorem 2.* Count the physical starts for
which the data of Theorem 1, or its forbidden
disk variant, apply to $W$ throughout their
closed component of $V$, with that start as
launch point. Allow at most $R$ choices of
lists of reference zeros as on page four.
Then the count is at most
$
                         (1+F) R M .                           quad (7)
$
In particular, let
$
 L=O(ell), quad A=n^(2/3), quad h=n^(-1/6), \
    T=O(ell), quad log(2+D)=O(n^(1/6) ell).
$
Then $Z<=m+O(n^(5/6) ell^2)$ and we obtain
a subexponential estimate for $m=o(n)$ and
$log((1+F) R)=o(n)$. With $m=O(1)$ we have
$log M=O(n^(5/6) ell^3)$.

The fixed polynomial powers illustrate the
cost of simultaneous control. For example,
$A=n^beta$ with $2/3<beta<1$ also works on
taking $h=n^(-alpha)$, $0<alpha<1-beta$ and
$log(2+D)=O(n^alpha ell)$.

#pagebreak()
= An extra test on every step

Use the cyclic order of the #ct restricted
to $S$. At any point write
$
 v_i=sigma_i abs(v_i) e^(ii theta_i), quad
         sigma_i in {plus.minus 1}, quad 0<=theta_i<pi.
$
By (5) of that argument, the sums of the
absolute angle increments and the absolute
log modulus increments along the cycle are
at most $C K$. The former uses ordinary
differences across the angular cut.

At the start $P$ of a step, choose unit
$alpha_i$ making $alpha_i v_i (P)$ positive.
At a variable point $Q$ put
$
 U(Q)=sum_(i arrow.r j)
        log abs(frac(1,2) lr((1+frac(alpha_i v_i (Q),alpha_j v_j (Q))))).
$
This subharmonic function satisfies $U(P)>=0$
by the arithmetic-geometric mean and telescoping.
The sum of the positive parts at any point
is at most $C K$ by the log modulus estimate.
Thus at the next stop $Q$, $U(Q)>=-C' K$
except with conditional probability at most
$p_0$. Indeed apply optional stopping to the
bounded subharmonic truncation from below at
$-C' K$, taking $C'$ sufficiently large.

On success the relative word
$(sigma_i (P) sigma_i (Q))_(i in S)$ has at
most $C K$ cyclic switches. Discard edges
with an angle increment at $P$ or $Q$ or a
log modulus increment at $Q$ greater than
$1/100$ in modulus, at cost $O(K)$. At every
remaining switch the ratio in the half-sum
is within $1/10$ of $-1$, so the negative
part pays at least one per switch.

#pagebreak()
= A common exit list

Relative switch counts add as upper bounds
under concatenation of steps. The physical
starts have $sigma_i=1$. Thus after the tests
of Theorem 1 we need only specify one sign
and a subset of at most $C J K$ switching
edges on $S$.

To convert the final signs to packets,
record also sectors of the arguments of
$G_i$, with eight equal half-open sectors
cut at the positive real ray. There are
only $e^(C L)$ words since all tests are
real affine in $(z,u)$ and an arrangement
of $O(n)$ hyperplanes in fixed dimension
has polynomially many faces. With the signs,
these sectors determine the $v_i$ to angular
intervals of length $pi/8$.

The exceptional positions in (4) belong to
$W$, and the switches are indexed by $S$.
Thus the two choices together cost at most
the sum in (6), including the factors for
exceptional directions. By (3) the record
factor $(h tau)^(-6)$ and reciprocal of the
success probability together cost $e^(C J)$.
Using the summed exit measure on page eleven
proves (7).

The same exit list estimate before using that
measure holds on any compact bordered surface
as in Theorem 1 mapped holomorphically to the
distance graph with $norm(H)<=2$. It suffices
to prescribe the initial sign word on $S$ and
the input directions on $W$. The closed
component in (7) is needed for the boundary
flux comparison.

#pagebreak()
= A single complex launch

Take $V$ now to be one component of ${g>F}$
with regular boundary. Let $U$ be a component
of ${g>F'}$ in $V$ for $F'>F$. Take
$Q in overline(U)$, with arbitrary signs.
Suppose the hypotheses on $W$ in Theorem 2
hold on $overline(V)$ with one fixed model,
for *every* launch in $V$ with
$
                     norm(z-z(Q))<=rho,                       quad (8)
$
where $0<rho<=e^(-C_0 L)$ and $C_0$ is a
sufficiently large absolute constant. The
parameters including $m$ are uniform, but
the exceptions and the target may vary.
For example a starting separation $2tau$
suffices for the test at the starting end if
$t$ changes by at most $tau$ there. In this
example keep the stronger uniform error
option of page two.

*Theorem 3.* With an absolute $R_0=e^(C L)$
larger than twice the bound on $norm(z)$ and
$d=min(rho,"diam"_z U)>0$,
$
               F'-F<=(1+F) M log(12R_0/d) .                 quad (9)
$
In particular under the subexponential conditions
of page twelve there cannot be such a launch
for $F'-F>=e^(c n)$ with fixed $c>0$ if
$1+F$ and $log(12 R_0/d)$ are subexponential.

This form needs neither a count of the possible
models as $V$ varies nor any lower bound on
the derivative of $z$ on the polar curve.
We include the comparison for clarity.

#pagebreak()
= Launches using fixed branches

Keep the branches at $Q$ for all except the
at most three indices with $abs(G_i (Q))<e^(-C L)$
as on page eleven. On the complex ball (8)
each kept root extends with relative variation
at most $1/100$, since $G_i$ has derivative
bounded by $e^(C L)$ there. Take $C_0$ large
enough. Let $E$ be the part of $V$ over (8)
on those branches, with other signs free.
Its relative boundary in $V$ lies over the
sphere by local constancy.

On $W$ use the kept directions as input,
allowing a constant number of directions for
each free label. On $S$ there are only
$e^(C L)$ initial sign words. Indeed each kept
root lies near one fixed ray, so its sign with
the cut on page thirteen is determined by
sufficiently fine fixed sectors on its square,
using the positive real ray as a cut. Two
opposite signs in the same sector would
require angular separation nearly $pi$.
Use the arrangement argument on page fourteen.

Let $theta$ be the harmonic extension from
$partial V$ of the indicator of the union
of the resulting packets divided by $e^(-J)$.
Then
$
               theta>=1 " on " E, quad
                   sum_(P in V) theta(P)<=(1+F) M,            quad (10)
$
summing over the physical starts. Indeed the
same calculation as on page fourteen applies,
with a change of $C$ in (6). We need only
nonnegativity on approach to the outer
boundary, so boundary continuity of the
indicator is immaterial.

#pagebreak()
= Comparison on radii

For $Q' in E$ with $norm(z(Q')-z(Q))<=rho/2$,
the positive Green function in $V$ satisfies
$
   G_V (P,Q')<=log frac(R_0,norm(z(P)-z(Q'))) .
$
Indeed for nonzero displacement take a unit
complex linear form attaining its norm and
compare with the nonnegative logarithm using
this form in the denominator. It has at least
the required singularity at $Q'$. Use infinity
on the right for zero displacement. On
$V without E$, by comparison on its boundary,
$
         G_V (P,Q')<=theta(P) log(2R_0/rho) .
$

Every radius $0<s<d/2$ is attained in $U inter E$
from $z(Q)$ by moving from near $Q$ inside $U$
until first hitting this radius. The branches
are kept until then, and some farther point
exists by the diameter. Use such a $Q'$.
By the Green sum identity for $g-F$, writing
$s_P=norm(z(P)-z(Q))$, we have
$
 F'-F < sum_(P in E) theta(P) log frac(R_0,abs(s-s_P))
             +sum_(P in V without E) theta(P) log frac(2 R_0,rho).
$
The bound is independent of the choice of
$Q'$ at that radius. Average in $s$. Each
first logarithm has average at most
$log(4R_0/d)+1$ by centering the singularity.
Now (10) proves (9), as in the #gj.

#pagebreak()
= A test without zero spacing

Here is a sufficient condition using only the
approximation error, an upper scale and one
target label. On the Coulomb domain as on
page eleven let $I$ be a set of at least four
labels. Take any holomorphic direction $t$
and any unit-row products $P_i$ of fixed degree
$k$ as in (1), with fixed nonzero $c_i$. Put
$L'>=L+log(1/h)$. For a sufficiently large
constant $C_1$ depending only on $k$, suppose
that using unit columns $z'$ over $t$, at every
point one has
$
 max_(i in I) abs(lambda c_i)<=e^(L'), quad
 max_(i in I) abs(G_i-lambda c_i P_i (z'))<=e^(-C_1 L')
                                                              quad (11)
$
for some $lambda!=0$.

*Corollary.* Suppose at least four labels in
$I$ have $D_i<=D_*$, or that the image of $t$
omits an open disk of chordal radius $e^(-L')$.
Then use Theorem 1 for $I$ with
$
       m=6, quad T=O_k (L'), quad D=D_*+C L'+1 ,
$
taking $D_*=0$ in the omitted disk case. We
allow the adjustment on page twenty for an
unattainable target. This works simultaneously
with all extra tests and for every launch.

In Theorems 2 and 3 one may thus use (11) for
$I=W$. One can also move any labels from $S$
to $I$ for the directional estimate, using the
remaining cyclic order on $S without I$. In
particular $I$ can comprise all labels.

#pagebreak()
= Choosing a target

At the particular launch omit from modeling
the at most three labels with
$abs(G_i)<e^(-C_2 L)$, using page eleven.
For every retained label $abs(lambda c_i)$ at
launch is at least $e^(-C_2 L)/2$. At any
other point the same lower bound holds on
at least one label of $I$, with its own index.
Thus $abs(lambda)$ there is at least its
launch value times $e^(-C_2 L-L')/2$, by
the upper scale in (11) at launch. Hence
for all retained labels
$
              abs(lambda c_i)>=e^(-C_3 L') .
$
Set $tau=e^(-C_4 L')$ with $C_4$ sufficiently
large after $C_2,C_3$, and take $C_1$ large
after $C_4,k$. Thus (11) gives (1) with the
stronger error $(h tau)^(10k)$. No retained
label has a zero within $tau$ of the launch,
by (11).

If using depths, take a retained label $l$
with $D_l<=D_*$ and one of its zeros $b$.
Suppose the image meets the disk of radius
$4 tau$ at $b$. At such a point each label of
$I$ with a zero within $tau$ of $b$ satisfies
$
       abs(G_i)<=5 tau e^(L')+e^(-C_1 L')<e^(-C_2 L).
$
There are at most three of them. We will
use a numerator with all zeros farther away.

#pagebreak()
= Numerator and inaccessible targets

If there is a retained label $j$ with all
zeros at distance at least $tau$ from $b$,
then (2) follows from page eleven and
$abs(c_l/c_j)<=e^(C L')$. If none exists,
use instead any label $j$ with
$abs(G_j)>=e^(-C_2 L)$ at the point near $b$
on page nineteen. It has the required angular
separation, and (1) still holds for it since
the lower scale argument on that page can
start at this point. Leave the label among
the exceptions at launch. Thus there are at
most six exceptions in total.

In all remaining cases we have a disk of
radius $4 tau$ missed by the image. Use its
center for $b$ and the forbidden disk rule.
There is no need to discard labels with
zeros $x$ within $tau$ of $b$. Indeed the
motion stays at distance at least $3 tau$
from each such zero. On the second arc omit
the random loss test for these zeros. On a
step to $w$ there, $R<=d(w,x)+tau$ and the
distance from the motion to the comparison
arc is at most $h R$. Thus relative to the
distance to $x$ the error is $O(h)$, also
after rounding the vertices. On the first
arc use the original test. These are all the
estimates needed on pages eight and nine.
This proves the corollary.

In particular the target need not be selected
by any uniform distribution of the model
zeros. Multiplicities and coincidences are
allowed.

#pagebreak()
= A count at sublinear margins

Suppose (11) holds for *all* labels. No
strength condition is needed. Indeed $G_1=1$
prevents $t$ coming within $e^(-2L')$ of
any zero of $P_1$. Use just this disk for
page twenty, with $tau$ as on page nineteen.
On each closed component with (11), use
Theorem 1 alone from positive roots. Thus
the count on the component costs at most
$
   (1+F) exp(C_k (L'/h+n h log(2/h))) .                     quad (12)
$
Here $h$ can be chosen whenever the condition
on $L'$ holds. In fact (3) costs $O_k (L'/h)$,
and in (4) the binomial sum costs at most
$exp(C_k (n h log(2/h)+ell))$ by the usual
factorial bound. We can use different models
on every component. Indeed by Theorem 1 of
the #gc, all but $(1+F)e^(C L)$ starts lie in
at most $e^(C L)$ components of $V$. Thus
(12) with enlarged constant bounds the total
on all qualifying components.

In particular for $L'=O(L)$, $L'>=2 L$ and
$L=o(n)$ take
$
       h=sqrt(frac(L,n log(2+n/L))) .
$
This gives
$
          (1+F) exp(O_k (sqrt(n L log(2+n/L)))) .            quad (13)
$
The implicit constant can also depend on that
in $L'=O(L)$. For $L=O(ell)$ this is
$(1+F) exp(O_k (sqrt(n) ell))$.

#pagebreak()
= Example with rational coordinates

For some fixed $d>=1$ let
$w$ be a holomorphic scalar on a closed
component of $V$, with $abs(w)<=e^L$. Take
complex polynomials $q,f_1,f_2,f_3$ of
degree at most $d$, all coefficients bounded
by $e^L$, with $abs(q(w))>=e^(-L)$. Write
$f=(f_1,f_2,f_3)$. For sufficiently large
$C_d$ suppose throughout
$
                 norm(z-frac(f(w),q(w)))<=e^(-C_d L).             quad (14)
$
Then (13) applies. To check (11) use the
degree $2d$ homogenizations of
$
      q^2-2 q b_i dot f+norm(b_i)^2 f dot f.
$
On the unit column $(1,w)/sqrt(1+abs(w)^2)$
the common multiplier is
$(1+abs(w)^2)^d/q(w)^2$. The product with
each form approximates $G_i$ within
$exp((C-C_d)L)$ by the bound on $z$. Factoring
a nonzero form into unit rows leaves a
constant of modulus at most $exp(C_5 L)$
with $C_5$ depending on $d$ but independent of the precision.
Indeed the coefficient norm of a product
of $2d$ unit rows is bounded below by
compactness and nonvanishing of products.
Replace an identically zero form by any such
product times $exp(-2 C_d L)$. Taking
$L'=C_6 L$ with $C_6$ sufficiently large before
$C_d$ proves (11).

Fixed changes of the powers in the coefficient,
denominator and parameter bounds only change
constants. In particular (14) covers a tube
about any complex affine line by orthogonal
projection, using a unit direction and the
point nearest the origin.

#pagebreak()
= Range of the test

The estimates use two different kinds of
control. In (11) the multiplier is free and
may depend on all coordinates of the motion.
For (14) an actual parametrization to the
indicated accuracy is enough, with its own
holomorphic parameter. Neither condition
follows just from small field.

A consequence of (13) is that if $L=o(n)$
and there are at least $e^(c n)$ physical
starts for fixed $c>0$, then at any regular
level as on page eleven with $log(1+F)=o(n)$,
all but a subexponential number of them
must be in components failing (14) for every
model of any one fixed degree, at its
specified precision.

For unrestricted motion one still needs a
way to allow other components, or to pass
between regions of good approximation while
controlling the total cost. The theorem on
the projective line controls the signs up
to a first exit. Repeated reentry into the
same region does not appear in that cost.
