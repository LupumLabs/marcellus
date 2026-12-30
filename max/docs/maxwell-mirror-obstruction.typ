#set document(title: "An obstruction to pointwise corrections on a Coulomb mirror")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.0pt, lang: "en")
#set par(leading: 0.65em, spacing: 0.86em)
#show heading: set text(fill: rgb("#18494a"))
#let am = link("maxwell-angular-descent.typ")[angular descent]
#let mm = link("maxwell-mirror-motion.typ")[mirror motion]
#let qc = link("maxwell-quartic-crossings.typ")[quartic crossings]
#let ii = math.upright("i")
#let im = math.op("Im")

= A limit on pointwise corrections

On a plane of reflection the potential of opposite paired
charges vanishes identically. Its normal derivative $H$
cuts out the equilibrium curves in the plane. At a simple
point of such a curve the first variation $K$ of the
potential under motion of the charges gives a first test
for splitting. One counts stationary points of $K$ along
$H=0$, as in #mm.

We give fixed configurations where one of these stationary
points is real and simple, yet can receive arbitrarily
little weight in a class of subharmonic comparisons.
The configurations can be arbitrarily large. Only a
direction of motion varies to produce the simple points.
No charge of the original array changes from point to
point.

Here is the comparison we test. Use one radical per
reflected pair and a cycle of ratios of radicals as in
#qc. The cycle detects signs, but has poles as two
squared distances go to zero. Multiply by a nonnegative
correction to keep the test bounded there. Ask that
the correction itself be subharmonic on moving lifts and
uniformly bounded away from the distance divisors.
Here uniform means in the direction of motion, even at
one fixed site count. We allow the bounds to depend on
the entire base array. The precise hypotheses follow.

*Result.* Even allowing the correction to vary with the
motion, to use the moving complex strengths and to be
given by different formulas in different regions, the
corrected test must tend to zero along our examples.
This also holds for the values on generic lifts used
to recover a simple root by perturbation.

The argument is on paper. It starts with stationary
points on an auxiliary curve, then gives the obstruction
at actual isolated spatial equilibria of nearby arrays.
No growing lower bound on their number is implied.

#pagebreak()
= The moving equations

Use spatial coordinates $(s,v,u)$ with mirror $u=0$.
Take $m$ groups, each with two pairs $i=(j,k)$, where
$1<=j<=m$, $k=1,2$. Use $N=2m$ pairs and $n=4m$ sites.
For real $z_j,R_j,a_i$ with $abs(a_i)<R_j$ put
$
 b_i=sqrt(R_j^2-a_i^2), quad
 p_i^plus.minus=(z_j,a_i,plus.minus b_i), quad
 q_i^plus.minus=plus.minus frac(c_i,2b_i).
$
Here $c_(j 1)=C_j$, $c_(j 2)=-C_j$ with $C_j!=0$.
Write
$
 D_(j)(s)=(s-z_j)^2+R_j^2, quad
 g_(i)(s,v)=D_(j)(s)-2 a_i v+v^2, quad r_i^2=g_i!=0 .
$
At real points use positive radicals. Allow complex
$s,v$ and all local choices for continuation.
With $A_i$ varying in a fixed complex neighborhood of
$c_i$, replace $c_i$ by $A_i$ in the charges. Use
$
 H=sum_i frac(A_i,r_i^3), quad
 T=sum_(j=1)^m frac(d_j A_(j 1),r_(j 1)^3), quad
 K=(v-epsilon s) T, \
 J=partial_v H partial_s K-partial_s H partial_v K .          quad (1)
$
The $d_j$ are fixed real coefficients. Derivatives hold
$A$ fixed and include differentiation of the radicals.
For example $partial_v (r_i^(-3))=-3(v-a_i)/r_i^5$.

In fact $H$ is the normal derivative of the potential.
To realize $K$, move only the upper member of pair
$i=(j,1)$ with velocity
$
           2 b_i d_(j) (-epsilon,1,frac(epsilon z_j-a_i,b_i)).
$
Differentiating its Coulomb term gives exactly that
summand of $K$. The other pairs are unchanged.

#pagebreak()
= The allowed tests

Use the two equations $H=J=0$ on the open radical cover.
A lift is simple if the derivative in $(s,v)$ is invertible.
We may also require $partial_v H!=0$. For a directed cycle
visiting each pair once, put
$
 Y=product_(i arrow.r l) frac(1+beta r_i/r_l,2), quad
 1-2/N<=beta<=1, \
 S=norm((1,s,v,s^2+v^2)), quad d=min_i frac(abs(g_i),S).
$
The norm in complex coordinates is Hermitian.

At each motion choose a cycle, bias and exponent
$0<p_0<=p<=p_1<infinity$. Use the test
$
                           abs(Y)^p U                         quad (2)
$
where $U>=0$ may depend on the motion, strengths, position
and radical signs. On the simple lifts over a common open
neighborhood of $A=c$, we allow deletion of a proper
complex algebraic subset of strength space, different at
each motion. We require the following on the remaining
lifts with $partial_v H!=0$.

+ On local holomorphic branches over strength space $U$
  is plurisubharmonic. It suffices that its restriction
  along holomorphic disks be subharmonic.
+ For every $a>0$, $U$ is bounded on $d>=a$.
+ For some $a_0>0$ the product (2) is bounded on $d<a_0$.

All bounds, $a_0,p_0,p_1$ and the common neighborhood
are fixed through the sequence of motions. There is no
other regularity assumption in the motion parameter.
One can use maxima or gluing whenever these conditions
hold. Annuli about the given nonzero strengths contain
such a neighborhood. A uniform bound on a nonnegative
sign average controls the individual summands up to a
factor allowed to depend on $N$.

#pagebreak()
= The theorem and the choice of groups

*Theorem.* For every $h>=3$ integral and integral $m>=h+1$ one can
choose the data on page two with no three collinear sites
and no five concyclic. For small real $t>0$ there are
$epsilon(t) -> 0$ and simple physical lifts of $H=J=0$
at $A=c$ with $s=t$, $v -> 0$, $partial_v H!=0$. At these points
(2) tends to zero for every family of allowed tests,
whenever the points are in the domain. More generally,
for any sequence $t -> 0$ evaluate at *any* admissible
lifts for the respective motions tending to
$
         (A,s,v,r)=(c,0,0,(sqrt(D_(j)(0)))_(i=(j,k))).
$
Then (2) tends to zero. Admissible lifts can be taken
arbitrarily close to the simple physical ones at each
motion by the implicit function theorem.

Here are the details of the construction. Use the mirror
quartets of #am, pages 22 to 24, with one straight and one
nonlinear branch. Choose the heights and radii generically.
Write $alpha_j=z_j+ii R_j$ and require that the $2m$
marks $alpha_j,overline(alpha_j)$ be distinct. At either
mark of $j$ require
$
       im (D_k/D_l)!=0 quad (k,l!=j, k!=l).                   quad (3)
$
This is a finite set of proper exclusions, since varying
$z_k,R_k$ makes the numerator range over an open complex
set there. Require also distinct $frac((partial_s D_j)(0),D_(j)(0))$.

The coefficient matrix of the first $h+1$ Taylor terms
of $D_j^(-5/2)$ has every maximal minor nonzero, and
likewise for the first $h$ terms, at generic parameters.
Indeed each row as a function of height and radius is
nonzero by taking $z=1$ and radius tending to zero. The
rows are homogeneous of distinct degrees, hence independent.

#pagebreak()
= A simple point approaching an intersection

At $A=c$ on the physical sheet we have
$
 H=v P(s)+v^2 Q(s)+O(v^3), \
 P=3 sum_j frac(C_(j) (a_(j 1)-a_(j 2)),D_j^(5/2)), quad
 Q=frac(15,2) sum_j frac(C_(j) (a_(j 1)^2-a_(j 2)^2),D_j^(7/2)).
$
By page four choose all $C_(j) (a_(j 1)-a_(j 2))$ nonzero
so $P$ has order exactly $h$ at zero. Varying the sums
$a_(j 1)+a_(j 2)$ gives $Q(0)!=0$. The positions can
be generic in their open parameters, solving for the
$C_j$ afterward. For a mixed triple a singleton group
has a freely varying vertex. For five vertices either
there is a singleton or three lie in one horizontal
plane and the others in another. These observations and
generic distinct heights give the stated exclusions.

Besides the axis $v=0$, the equation $H=0$ has a branch
$v=w(s)=a s^h+O(s^(h+1))$, $a!=0$, by solving after
division by $v$. Its $partial_v H$ is nonzero at small
nonzero $s$. Choose $d_j C_j>0$ with the first term in
$T(0,0)$ larger than the sum of the others, so $T$ is
nonzero there for every radical choice. Along the branch
write $T_(*)(s)=T(s,w(s))$ and set
$
            epsilon(t)=frac((w T_*)'(t),(s T_*)'(t)).
$
This is $h a t^(h-1)+O(t^h)$. The restricted $K$ has
derivative zero at $t$, with second derivative
$h(h-1) a T_(*)(0)t^(h-2)+O(t^(h-1))$, taking $epsilon$
fixed when differentiating. Along the branch $J$ equals
this first derivative times $partial_v H$. Hence the
stationary point gives the required simple lift.

#pagebreak()
= A copy of most of the axis

Take the simultaneous cover $xi_j^2=D_(j)(s)$ of the complex
axis, initially away from the marks and infinity. Above
this cover there is a solution at $epsilon=0$, $A=c$,
$v=0$, $r_(j 1)=r_(j 2)=xi_j$. Indeed $H$ and $K$ then
vanish along the whole axis.

Use $A_(1 2)$ and $A_(2 2)$ as the two unknowns in
$H=J=0$. These equations are linear in those entries
because $K$ omits them. At the axis solution the two
columns are
$
              (xi_j^(-3),-T partial_s (xi_j^(-3)))^top
                                  quad (j=1,2).
$
Their determinant is nonzero over zero by our choices.
It vanishes over only finitely many other parameters
away from the marks. For example take its product over
the signs of the $xi_j$, a rational function nonzero
at zero. Call the projections of these exceptional
points together with infinity the set $E$. It is disjoint
from both zero and the marks.

Now fix a small radius $rho>0$ around each mark and,
separately, a small radius $delta$ around each finite
member of $E$. Also delete $abs(s)>1/delta$. Take all
deleted disks disjoint with closures missing zero and
work on the simultaneous cover over the remaining closed
domain.

At any sequence of admissible lifts in the theorem,
freeze $v$ and all strengths except the two unknowns
at the respective lift values. Define
$
      r_i=xi_j sqrt(1+frac(v^2-2 a_i v,D_(j)(s))) .
$
The second square root is taken near one. Solve the two
linear equations. The coefficients converge uniformly to
the axis ones on the fixed domain. Thus we obtain
holomorphic maps on a neighborhood of the domain, with
the solved strengths converging uniformly to the original
two. In particular the maps stay in the required open
neighborhood of strengths.

#pagebreak()
= What happens at a deleted circle

These are maps into the actual moving incidence. They
pass through the selected lifts since the radical signs
near zero match and the linear solution is unique. Work
on the component through that point. The pullback of $U$
is subharmonic except possibly at isolated points. Indeed
the failure of simplicity, $partial_v H=0$ and the
algebraic exclusions are analytic conditions, each
avoided at the selected lift. The implicit function
theorem gives the assertion elsewhere. On the fixed domain
$d$ is bounded below uniformly for late maps. Thus the
isolated exceptional points are removable for subharmonic
functions by the upper limit extension. The same reasoning
applies in a small enlargement at the boundary.

This use of $J$ is unchanged by clearing denominators,
or by testing the actual derivative $J/(partial_v H)$
on its chart. Nonzero factors preserve simplicity at
a zero. A test divided by a transverse derivative must
still satisfy the bounds on page three, even near chart
failures. The isolated exceptions alone do not give such
bounds.

On the cover at a circle of radius $rho$ about a mark
of $j$, the limiting pair of radicals there have common
modulus comparable to $sqrt(rho)$. The other radicals
stay bounded above and below. There is at least one
entering edge from outside this pair, giving a factor
of modulus at least $c_* rho^(-1/2)$ with $c_*>0$.
Leaving factors tend to one half. Factors between
members of one group use ratio one. All remaining
factors are bounded below by (3), since no ratio of
these exterior roots at the mark can be real. This is
uniform over signs on the cover, biases and cycles,
with constants allowed to depend on the original data.

Thus, on all these circles for sufficiently late maps,
$
              abs(Y)>=c_* rho^(-1/2), quad d<=C rho .
$
Decrease $c_*$ if needed. The bound on (2) for
$d<a_0$ gives
$U<=C' rho^(p_0/2)$ there. The bounds remain valid
at removable points by continuity of the distances
and cycle product.

#pagebreak()
= A barrier at the other punctures

At all boundary circles about $E$ the pullback is
bounded above by a fixed $M$ for late maps, independently
of how small $delta$ is, with $rho$ fixed. Indeed on the
limiting axis $d$ stays bounded below near $E$, including
infinity since $D_j$ is monic quadratic. Use convergence
on each fixed domain and the off-contact bound.

Fix one mark $alpha$. On the domain take the harmonic
function
$
 B(s)=C_rho+log abs(s-alpha)
       +sum_(e in E, e!=infinity) log abs(frac(s-alpha,s-e)).
$
Take $C_rho$ large enough that $B>=0$ there, independently
of $delta$. Each term is bounded below away from the
disk about $alpha$. At every boundary circle about $E$,
including the large circle, $B>=frac(1,2)log(1/delta)$
for sufficiently small $delta$. Pull back the harmonic
majorant
$
                 C' rho^(p_0/2)+frac(2 M B,log(1/delta))
$
to the cover. By the maximum principle it bounds $U$ at
the selected lift. First take a limit superior along
the sequence with both radii fixed. Then send $delta$
to zero, using that $B$ is bounded near zero, and finally
$rho$ to zero. This gives $U -> 0$. The cycle is bounded
at the selected lifts, proving the theorem.

== What this rules out

Even at each fixed size this rules out a positive
lower bound at all the designated simple points by a
test of this class with uniform upper bounds. It does
not rule out charging the entire cluster by one winding
as in #am, a logarithmic subtraction before comparison,
or a weight whose correction alone fails the hypotheses.
The argument uses a moving-strength neighborhood. It
does not show that a fixed-input inequality controlling
the sum of orders along the real branches is impossible.

#pagebreak()
= Moving levels in a fixed direction

There is also a version with *no* change in the direction
of motion. Fix $epsilon=0$ and replace $H=J=0$ throughout
the test hypotheses by
$
                        H=0, quad K=lambda .
$
Now allow all choices of tests and algebraic exclusions
to depend on $lambda$, with the same uniformity as on
page three. Take
$
                    lambda(t)=w(t) T_(*) (t) .
$
For all small $t>0$ the physical lift at $s=t$, $v=w(t)$
is simple. Indeed $partial_v H!=0$ there and the
derivative of $w T_*$ has leading term
$h a T_(*) (0)t^(h-1)$. The conclusion on page four,
including the version for sequences of admissible lifts,
holds for these levels.

To see this, freeze every strength except $A_(1 2)$
at the selected lifts, leaving $v$ free. At $lambda=0$
on the axis the derivative of $(H,K)$ in $(A_(1 2),v)$
has determinant
$
                            xi_1^(-3) T .
$
This is invertible over the same cut domain on page six.
The holomorphic implicit function theorem gives solutions
there converging uniformly to the axis solution.
Indeed on a compact domain one takes finitely many
implicit neighborhoods, shrinking first to smaller ones
still covering it. The solutions agree on overlaps
for small parameters by local uniqueness near the
limiting section. Otherwise a sequence of disagreements
would accumulate at a point of that section. For the
same reason the maps go through the selected lifts.
Here the radicals are the functions on page six evaluated
at the solved $v$.

The proof on pages seven and eight now applies directly.
Thus choosing anew even the entire glued correction
at every nonzero level cannot produce a uniform positive
weight under these hypotheses.

#pagebreak()
= Actual spatial equilibria

Use the original $n$ charges and move the sites along
the velocities on page two with $epsilon=epsilon(t)$
for a time $b>0$. The positions may also have arbitrary
real errors $o(b)$ as $b -> 0$ at each fixed $t$.
In particular generic positions can be used. With $x=
(s,v,u)$ denote the new sites by $p_i^plus.minus (b)$.
Use one radical for *each site*,
$
 (R_i^plus.minus (x,b))^2=(x-p_i^plus.minus (b)) dot
                             (x-p_i^plus.minus (b)) .
$
The dot product here is bilinear. This new notation
with a sign is separate from the group radii $R_j$.
Use (2) with a cycle through the $n$ radicals, with
$1-2/n<=beta<=1$, replacing $S,d$ by
$
 S=norm((1,s,v,u,s^2+v^2+u^2)), quad
 d=min_(i,plus.minus) frac(abs(R_i^plus.minus)^2,S).
$
Allow independent complex charges $B_i^plus.minus$ in
a common open neighborhood of $q_i^plus.minus$. Use
the simple lifts of the three spatial gradient equations
for the potential $V=sum_(i,plus.minus) B_i^plus.minus /
R_i^plus.minus$. Simplicity means that the spatial
Hessian is invertible. Impose the three conditions on
page three on these lifts, with a proper algebraic
exclusion in charge space allowed as there. All choices
may depend on both $t,b$ with bounds uniform in both.

*Spatial assertion.* For each
small $t>0$ and all sufficiently small $b>0$ there is a
simple real equilibrium at the original charges, with
positive radicals, tending
to the lift of $(t,w(t),0)$ as $b -> 0$. There, if admitted, the test satisfies
$
             limsup_(t -> 0^+) limsup_(b -> 0^+)
                           abs(Y)^p U=0 .                      quad (4)
$
This includes generic approximations as specified next.

#pagebreak()
= The limit with direction held fixed

Write the charges and coordinate in the form
$
 B_i^-=-frac(A_i,2 b_i), quad
 B_i^+=frac(A_i,2 b_i)+b L_i, quad u=b tau .
$
For $b!=0$ these are invertible changes. Near points
of the mirror cover choose both radicals of a pair
to continue the same $r_i$. In a neighborhood away
from zero radicals consider
$
       partial_u V, quad b^(-1) partial_v V, quad
                           b^(-1) partial_s V .
$
As $b -> 0$ and $L -> 0$ these converge locally
holomorphically in $(s,v,tau,A)$ to
$
          H, quad tau partial_v H+partial_v K, quad
                  tau partial_s H+partial_s K .              quad (5)
$
Indeed the unperturbed potential is zero on the mirror
for all $A$. Its normal derivative is $H$. The first
site derivative gives $K$. The imbalance gives the extra
term $sum_i L_i/r_i$ before tangential differentiation.
Equivalently, putting the site errors divided by $b$
among the parameters, the normalized functions extend
holomorphically to $b=0$ by Taylor expansion.

Where $partial_v H!=0$, solve the middle equation of (5)
for $tau=-frac(partial_v K,partial_v H)$. The last then
reads $J/(partial_v H)=0$. At the chosen point on page
five the resulting derivative in $(s,v)$ is invertible.
This proves invertibility of (5) in $(s,v,tau)$ and gives
the stated real simple equilibrium by implicit solution
at each fixed $t$. All changes of rows and coordinates
are invertible for $b>0$.

For (4) we may take any charges $B=q+o(b)$ as $b -> 0$
at fixed $t$ and evaluate on this same implicit solution.
Then $A -> c$ and $L -> 0$. We always evaluate in the
domain of the tests. Proper algebraic exclusions allow
such choices arbitrarily close to $q$, even if $q$ is
excluded.

#pagebreak()
= Extra punctures at the spatial limit

Fix $rho,delta$ as on page six and then fix $t>0$
sufficiently small. Use that page's maps for the simple
point at $s=t$, with $v=w(t)$ and all frozen strengths
at their original values. Denote the resulting function
$partial_v H$ on the component through the point by
$W$. It is holomorphic in a neighborhood of the compact
domain and $W!=0$ at that point. Choose
$M_t>max abs(W)$ there and trim the domain further by
$
                         abs(W)>=chi
$
with $chi>0$ small enough that the point remains interior.
On this trimmed domain add $tau=-(partial_v K)/W$ to
the map. In (5) the derivative in
$
                          (A_(1 2),A_(2 2),tau)
$
is everywhere invertible there. Eliminating $tau$
leaves $H,J/W$. At a solution its two by two determinant
is the one used on page six divided by $W$.

Now take $b$ small, freezing $v,L$ and all other $A$
at their values at the selected physical equilibrium
or its approximation on page eleven. As $b -> 0$ these
converge to the data used in (5). Solve the three
normalized equations in the displayed three unknowns
on the trimmed domain, using compactness and uniqueness
as on page nine. The resulting maps converge uniformly
there to the augmented map just constructed. For the
spatial radicals use the square roots continued from
$r_i$ by a factor near one. The maps pass through the
selected lifts by local uniqueness, since their $s$
coordinates tend to $t$. The charges stay in the common
neighborhood, first by taking $t$ small for the fixed
domain and then $b$ small for the trimmed domain.

On the interior component through the lift, the pullback
of $U$ is subharmonic after removable extension just
as on page seven. The test is on simple spatial lifts
where the only additional deletions allowed are the
stated algebraic ones.

#pagebreak()
= Order of the comparisons

The bounds on the original boundary circles used on
pages seven and eight persist in this construction.
At a mark the *four* limiting radicals of a group are
equal on the axis. An entering edge gives the same
lower bound. Equation (3) handles edges between exterior
groups. The normalized spatial distances on the axis
are the old ones. Thus for fixed $rho,delta$, then
sufficiently small $t$, then each small $chi$, and
finally sufficiently small $b$, the old bounds hold
with possibly larger constants. The constant $C'$ on
the mark circles can be chosen independent of both radii,
and $M$ on the other circles independent of $delta$.

Throughout the trimmed domain $d$ is bounded below
by a positive number depending on $rho,delta$ alone
for these successive choices. This follows by uniform
convergence to the plane maps for fixed $chi$ and
their uniform convergence to the axis on the original
domain. Hence on the extra boundary $abs(W)=chi$ we
have $U<=M_(rho,delta)$ with no dependence on $chi$.
Add to the majorant on page eight the harmonic term
$
 M_(rho,delta) frac(log (M_t/abs(W)),log(M_t/chi)).
$
It is nonnegative and takes the required value on the
extra boundary. This comparison works also where a
trimmed boundary meets an old circle, by the same
upper limit bounds. Take the inner limit superior in
(4) first for $U$. At the limiting selected point
$W!=0$ for this fixed $t$, so the added term there
vanishes as $chi -> 0$. Next take $t -> 0$ in the
remaining majorant. Send $delta -> 0$ and finally
$rho -> 0$ as on page eight. The cycle stays bounded
at the selected lifts throughout the successive limits.
This proves (4).

The order matters. No uniform rate of approach in the
inner displacement is claimed. Even a single sequence
with vanishing weight prevents the stated pointwise
lower bound for this class of tests.
