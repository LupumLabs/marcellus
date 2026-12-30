#set document(title: "Counting through flat Coulomb contacts by continuing a transverse graph")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.67em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let tilted = link("maxwell-tilted-cuts.typ")[tilted cuts]
#let logs = link("maxwell-logarithmic-contacts.typ")[logarithmic contacts]
#let mc = link("maxwell-mirror-circles.typ")[circle normal form]
#let rt = link("maxwell-rational-tubes.typ")[rational tubes]
#let ii = math.upright("i")
#let calB = math.cal("B")
#let grad = math.nabla
#let dist = math.op("dist")

= Counting through flat Coulomb contacts

For distinct sites $p_i in RR^3$ and nonzero signed real
charges $q_i$, count the isolated off-site critical points of
$
                  V(x)=sum_i frac(q_i,norm(x-p_i)).
$
We give a global polynomial count on an inverse polynomial
neighborhood of a family with a whole critical circle. At each of
linearly many four-site contacts an entire radial equation of #logs
vanishes identically. There is an exterior choice in
#tilted giving zero at every one of these contacts. We allow arbitrarily small nonzero errors
in the incidences, strengths and critical levels, independently.

Start in auxiliary coordinates with an alternating unit square.
Add weaker balanced quartets on horizontal circles about the same
vertical axis. Invert about one fixed point off the axis, with the
usual change of strengths. Then perturb *every* site and strength.

+ For concentric coplanar quartets with inverse polynomial
  separations and polynomial strength ratios in the range below,
  the count stays polynomial.
+ Allowing different heights gives a bound
  $exp(O(sqrt(n) log n))$ at the same margins.

The neighborhoods include arbitrary directions of perturbation.
In a concrete family at least $n/4-1$ regular roots can approach
the exceptional levels simultaneously. We count even the singular
isolated roots. A second version on page 23 allows arbitrarily
small strengths outside two groups, including new charges
as on page 30. Both results require one
dominant group. The bound for unrestricted arrays remains open.

#pagebreak()
= The arrays and the theorem

Let $n=4m$, $m>=2$, $H>=log(n+2)$ and fix $D>=100$.
For $1<=s<=m$ choose
$
  abs(z_s)<=1, quad 1<=rho_s<=2, quad
   norm((z_s,rho_s)-(z_j,rho_j))>=exp(-H) quad (s!=j).
$
Use four distinct unit vectors $e_i in RR^2$ in group $s$,
with mutual distances at least $exp(-H)$. In this description
write $p_i^0=(rho_s e_i,z_s)$, with real weights $a_i$ satisfying
$
      sum_(i in s) a_i =0, quad sum_(i in s) a_i e_i=0.       quad (1)
$
Group one has $(z_1,rho_1)=(0,1)$, weight one at the two
horizontal first-axis directions and minus one at the two
second-axis directions. In each other group require
$
 exp(-D H)<=max_(i in s) abs(a_i)<=exp(-100 H).
$
No individual weight can vanish, by independence of any three
columns $(1,e_i)$.

Fix $b in RR^3$ as below, once for all sizes, and form
$
     p_i=frac(p_i^0-b,norm(p_i^0-b)^2), quad
     q_i=frac(a_i,norm(p_i^0-b)).
$
*Theorem.* There is $C$ depending only on $D,b$ such that
under arbitrary real changes of at most $exp(-C H)$ in each
position and strength the count is at most
$
         exp(C J), quad
   J=cases(H & "if all" z_s=0, sqrt(n) H & "in general").     quad (2)
$
One may take almost every fixed $b$ with sufficiently large
horizontal norm and vertical coordinate in $(0,1)$. All sites
remain distinct and weights nonzero for this choice of $C$.
Indeed the triangle determinants on the unit circle equal half
the products of the three chord lengths in absolute value.
Apply cofactors in (1) and the inversion distance formula.

#pagebreak()
= What replaces the missing logarithm

In #tilted the scalar model $V_*+Delta/t^3+epsilon t$ loses
a logarithm of the small slope when passing from ordinary cuts
to critical points. Here the actual function on a graph may
have arbitrarily small oscillation too. We first divide by
a scale determined by relative motions of the quartets. We
then continue the *actual divided function* to circles about
the complex poles. If there were too many critical points,
even after continuation this function would still be close
to a constant. At the poles, varying the signs of whole
quartets recovers the motion coefficients and contradicts
the choice of scale.

We use the quadratic and cubic comparisons of the #mc and
#rt. The first gives local polynomial counts near rank-two
circles without a uniform radius. The second counts roots
within $exp(-"poly"(n))$ of a suitable rational arc of tiny
field at polynomial margins. An inverse polynomial perturbation
can move the graph much farther. Also, errors of inverse
polynomial size in a normal form need not survive a long
analytic continuation.

The strong square keeps the transverse derivative invertible
along a short system of paths, with individual weak groups
taking over at their own poles. We apply the approximations
on the resulting sheets *after* propagation. A bounded number
of sign changes per path suffices. This is how we get an
inverse polynomial neighborhood in (2), including when the
first quadratic comparison is constant.

This is a paper argument. We give the scale comparisons in
detail because the precision available here differs from that
in #rt.

#pagebreak()
= One fixed inversion

Write $W$ for the auxiliary potential of the strong square.
Its only critical points are on the vertical axis. Indeed,
off its sites write $S=sum a_i/r_i^3$ on this square, with $r_i$
the auxiliary distances from $(x,y,z)$. Direct differentiation
gives
$
          grad W=((A-S)x,(-B-S)y,-S z), quad A,B>0.
$
Here $A$ is the difference of reciprocal cubes of the distances
to the positive and negative first-axis locations, divided by
$x$, extended by its positive limit. The analogous difference
for the second axis gives $B$. Thus an off-axis zero would
have $z=0$ and just one of $x,y$ nonzero. On the positive
first axis the potential is
$
     frac(1,abs(x-1))+frac(1,x+1)-frac(2,sqrt(1+x^2)).
$
Its derivative is positive below one and negative above one,
the latter by convexity of $u^(-2)$ on $u>0$. Symmetry finishes
the check.

In the old coordinates the inverted square's potential is
$norm(X-b) W(X)$ by the distance formula. On the compact cylinder
$1<=norm((x,y))<=2$, $abs(z)<=1$, the ratio
$abs(W)/norm(grad W)$ is bounded, tending to zero at sites.
Choose the horizontal norm of $b$ large enough that the
product has no critical points there. Require also $W(b)!=0$,
excluding a null set by analyticity. Wherever $W!=0$, away
from $b$, the equation for a critical point is
$
            frac(grad W,W) + frac(X-b,norm(X-b)^2)=0 .
$
The derivative in $b$ is invertible. Sard's theorem on the
projection of this smooth incidence to $b$ shows that for
almost every such $b$ all these critical points are regular.
At $W=0$ any critical point must lie on the axis.

#pagebreak()
= The compact critical circle

Use coordinates $X=(h,y,l)$ with
$
 calB(X,X')=h l'+h'l-2y dot y', quad X(p)=(1,p,p dot p).
$
The real projective quadric $calB(X,X)=0$ adds one point to
the affine chart. Write $Y(t)$ for either
$(1,(0,0,t),t^2)$ or $(t^2,(0,0,t),1)$. These parametrize
the compactified axis. Inversion sends a projective point to
$
        frac(y-b h,calB(X(b),X)),
$
a regular spatial chart away from the preimage of infinity.
Indeed it is ordinary inversion in the affine chart and has
invertible derivative in $y$ at $l=1,y=0$. It maps the axis
onto a compact circle $K$. Put $k(X)=calB(X(b),X)$.
The physical potential in this chart is
$
       sqrt(k(X)) sum_i frac(a_i,sqrt(calB(X(p_i^0),X))).     quad (3)
$
For $X$ near the axis use the two charts
$
 X(t,w)=(1,(w,t),t^2+w dot w), quad
 X(t,w)=(t^2+w dot w,(w,t),1), quad w in RR^2 .
$
The squared radical arguments in (3) for group $s$ at $w=0$ are
$
 g_(s)(t)=(t-z_s)^2+rho_s^2 quad "or" quad
              (1-z_s t)^2+rho_s^2 t^2 .
$
By (1) the constant and linear terms vanish. After removing
$sqrt(k)$ the quadratic contribution is $f_s Q_(s)(w)$ where
$
   f_s=g_s^(-5/2), quad
   Q_(s)(w)=frac(3 rho_s^2,2) sum_(i in s) a_i (e_i dot w)^2 .   quad (4)
$
Thus the inverted square has rank two all along $K$, including
the added point. Its quadratic is $3(w_1^2-w_2^2)$.

#pagebreak()
= Away from the circle

The inverted square has nonzero total charge $W(b)$. Its field
has no zeros sufficiently far out by the monopole estimate,
uniformly under small perturbations of the square and addition
of all the weak groups of total absolute weight $o(1)$ as
$H -> infinity$. Indeed the sites are bounded and the error
after the leading field term is $O(norm(x)^(-3))$. Small
fixed balls about the square sites are also free of zeros
of the square field. Its other zeros off $K$ are finite by
regularity, compactness and transverse uniqueness near $K$.
They stay away from the entire inverted cylinder. Each has
a fixed small ball where the field is injective, still so
under sufficiently small $C^1$ errors by comparison with its
central derivative.

For the proof of (2) it suffices to consider a sequence
contradicting every $C$. Take changes at most $exp(-j H)$
and counts greater than $exp(j J)$ for $j -> infinity$.
Here $n -> infinity$ after extraction by uniform semialgebraic
finiteness at bounded size, and $H -> infinity$. The positions
are uniformly bounded, with separation at least $c exp(-H)$.

Outside balls of radius $r=exp(-4H)$ about the moved weak sites
their entire field tends uniformly to zero in $C^1$, by
$O(n exp(-100 H)r^(-3))$. The strong square moves smoothly
away from its sites. In a fixed small ball about each square
site the other three strong terms are bounded, so the moved
pole dominates outside the weak balls. Off any fixed open tube
about $K$, compactness now leaves just the fixed injectivity
balls above.

Inside each weak ball the background field $G$, omitting its
own term, has norm at least a fixed positive constant and
derivative $O(exp(4H))$. Indeed the strong field has this lower
bound near the inverted cylinder, including on approach to a
strong pole, and all other weak terms are small.

#pagebreak()
= The graph to be counted

For local displacement $v$ from a weak site of charge $q$
the equation becomes
$
       v=-op("sgn")(q) sqrt(abs(q)) frac(G,norm(G)^(3/2)).
$
The derivative on the right has norm $O(exp(-46H))$.
At most one root is possible. Thus only $O(n)$ roots have
to be paid outside a fixed small tube.

On $K$ the real parameter intervals $abs(t)<3/2$ in the
two charts cover the circle. The transverse Hessian of
the strong square is uniformly invertible there. On small
complex disks of fixed radius about these intervals, the
weak terms together with any fixed number of derivatives
tend uniformly to zero, since the $g_s$ have uniform lower
bounds there. This remains true after the data motions.
The implicit function theorem, or contraction with the
central inverse, gives the unique small graph
$
      partial_w V(t,w_*(t))=0, quad V_*(t)=V(t,w_*(t)).
$
Here the subscript star denotes reduction on the graph.
Real critical points satisfy $V_*'(t)=0$. An identically
constant branch gives no isolated real roots. Shrink the
fixed tube so all its critical points are covered. These
assertions still hold in charts changed by transformations
tending to the identity as below.

== Two precisions

Fix a nonprincipal ultrafilter on the contradiction sequence.
Call quantities of size at most $exp(O(H))$ bounded at the
working scale, abbreviated to $O_(M)(1)$. Write $O_(M)(u)$ for
this bound times $abs(u)$. A number is visible if its modulus
is at least $exp(-O(H))$, and negligible if its modulus is
smaller than $exp(-a H)$ for every fixed $a>0$. Write $≃$
for negligible difference. Uniform estimates on moving finite
families follow by selecting worst labels. Sums of at most
$exp(O(H))$ negligible errors are negligible.

#pagebreak()
= Coordinates for independent motions

The $O_(M)(1)$ real sequences modulo negligible ones form an
ordered field. A nonzero class has a visible representative
and hence an inverse. All statements with fixed exponents are
in the ultrafilter. We need no simultaneous intersection of
infinitely many large sets. Use the same quotient for complex
numbers by adjoining $ii$. Polynomial identities in fixed
degree may be taken over these fields. All growing sums are
estimated before reduction.

Undo the fixed inversion on the data, including the weight
change. The motions are still negligible. Write the ambient
space of (3) as $U plus.o E$, where $E$ is the horizontal
two-space with coordinates $w$ and $U$ is the three-space
with coordinates $(h,y_3,l)$. Use the metric $2 u dot v$ on
$E$ for adjoints to the form $calB$ on $U$. A linear map
$L:U -> E$ gives an isometry of $calB$ by
$
       G_L=exp mat(0,L^*; L,0).
$
Here the exponential is a matrix exponential. Applying $G_L$
to the four $X(p_i^0)$ in (3) gives legitimate moved auxiliary
sites. Normalize each resulting vector by dividing by its first
entry $h_i$ and replace the charge by $a_i/sqrt(h_i)$.

For each quartet use the following sixteen real parameters.

+ Vary the common height and radius, four angles on the
  unit circle, and overall signed scale of the relation (1).
+ Move the last member's radius, height and charge separately
  by three extra increments.
+ Apply the six-parameter transformation $G_L$.

The first seven parameters alone give a balanced horizontal
quartet, called the reference group. We continue to use
$z_s,rho_s,e_i,a_i,g_s,Q_s$ for these nearby data.
Their changes will be negligible.

#pagebreak()
= Invertibility of these coordinates

Each $Q_s$ is traceless and has visibly nonzero norm, hence
visible least singular value. Otherwise on reduction the four
weights would annihilate every quadratic polynomial on the
four unit vectors. A product of two lines separates any one
vector from the other three. Distinctness, noncollinearity
and nonzero weights persist by the margins. Here and below
we can choose one of the four weights as scale and recover
the others by (1).

At zero extras and $L=0$, the extra increments give arbitrary
first variations of the axial potential after removing $sqrt(k)$,
of the form
$
                        A_(s)(t) g_(s)(t)^(-3/2).
$
Indeed the three numerator directions are $g_s$ and its radius
and height derivatives times minus half the last weight. These
span the binary quadratics in either chart. Their inverse
has size $O_(M)(1)$. The other thirteen velocities give zero
axial variation since the potential and gradient vanish on
their moving conic.

A zero data velocity therefore has zero extra part. Its
conic velocity must be tangent by differentiation of the
vanishing gradient and transverse invertibility from (4).
But the transverse velocity is $L Y(t)$ to first order in
the transformation, so $L=0$ at the velocity level. The
other seven velocities are then zero by direct recovery from
the sites and charges. The same calculation holds in the
quotient field since it only uses first derivatives at the
reference data. Thus the inverse derivative is $O_(M)(1)$.
All fixed-order derivatives are $O_(M)(1)$ on balls of visible
radius by the formulas, including the solves in (1).
Contraction with the inverse derivative gives local inverse
charts of visible radii. Every parameter motion needed is
therefore negligible, uniformly over all groups.

Use this parametrization first on the actual strong group.
Apply its isometry also to the position charts, so that in
(3) the factor is now $sqrt(k(G_(L_1) X))$.

#pagebreak()
= Relative motions

In these moving charts the first group's isometry drops out
of every pairing in its own terms of (3). For each other group
the new site vectors are obtained from the actual auxiliary
ones by $G_(L_1)^(-1)$, by invariance of $calB$. Normalize
their first entries and adjust their weights as on page eight.
All of these changes are negligible. Apply the sixteen-parameter
inverse to these groups in the new coordinates.

Write $B_s$ for the maps of the resulting isometries, $B_1=0$,
$delta=max_s norm(B_s)$ and $eta$ for the largest absolute
extra increment in any group including the first. Thus
$delta,eta$ are negligible. By invariance the transform
applied to the position in the terms of group $s$ is
exactly $G_(-B_s)$. This way of taking the relative motion
keeps a zero first group map even at the finest scales.

Let $u_s$ be its horizontal component at $X(t,w)$, and
$d_s^0$ the pairing of the remaining component with
$(1,(0,0,z_s),z_s^2+rho_s^2)$. Thus the squared distances
for the reference group in the sum are
$
                     d_s^0-2 rho_s e_i dot u_s .
$
Uniformly for bounded complex $t$ and small $w$,
$
 u_s &= w-B_s Y + O((delta+norm(w))^3), \
 d_s^0 &= g_s+O((delta+norm(w))^2).
$
These formulas follow from the matrix exponential and the
two charts. Write $k_0=k(G_(L_1)Y)$.

#pagebreak()
= Quadratic reduction

Use complex neighborhoods where $k_0$ and all $g_s$ have
visible modulus, all radicals in one group have the same
initial branch, and
$
                   M=sum_s f_s Q_s
$
has $O_(M)(1)$ inverse. Identify each quadratic with its
symmetric matrix. The sign of $f_s$ records the continued
choice of $sqrt(g_s)$. Later we construct such neighborhoods.
All derivatives through fixed orders near $w=0$ have
$O_(M)(1)$ bounds on smaller neighborhoods of visible radii.
The actual radicals are defined by the binomial series
relative to those choices, since the changes at $w=0$ are
negligible.

The transverse equation has a unique small solution with
$w_*=O_(M)(delta+eta)$ by contraction. Its derivative matrix at
zero differs negligibly from $2sqrt(k_0) M$. The contractions
can be taken on a common ball of visible radius on any
collection with uniform bounds, so the solutions agree along
continuation. If $delta=eta=0$ the common circle persists and
there are no isolated points here. Otherwise put
$
 T=max(eta,delta^2), quad d_s=frac(B_s Y,sqrt(T)), quad
            v=M^(-1) sum_s f_s Q_s d_s .
$
Use $A_s$ for the extra first variation numerator divided
by $T$. Then
$
 frac(V_*,T) ≃ sqrt(k_0) sum_s f_s
                    (g_s A_s+Q_(s)(v-d_s)).                    quad (5)
$
Indeed set $w=sqrt(T) v'$ for $O_(M)(1)$ vectors $v'$.
The constant and linear cancellations in (1) give (4)
with $d_s^0,u_s$ in place of $g_s,w$. The cubic remainder
divided by $T$ is negligible. The extra first variation
can be taken on the axis to this accuracy. Cauchy's estimate
gives the same comparison after differentiation in $v'$.
Stationarity gives $frac(w_*,sqrt(T)) ≃ v$, proving (5).
All errors here are uniform on the indicated neighborhoods.

#pagebreak()
= Paths from the real charts

In either chart mark both roots of each $g_s$ and both roots
of $k_0$. They are bounded, simple, at fixed positive distance
from the real axis, and mutually separated by at least
$c exp(-H)$. Indeed the group roots are $z_s plus.minus ii rho_s$
or their reciprocals. The inversion roots come from $b$ in
the same formulas, up to negligible errors. All leading
coefficients have fixed positive upper and lower bounds.
Write
$
     d(t)=min(1,dist(t,"marks")), quad r=exp(-3H).
$
We show how to travel from any real $t_0$ with $abs(t_0)<=3/2$
to the circle of radius $r$ about any group root. Outside
these circles and the corresponding ones at the inversion
roots, $M$ has uniformly bounded inverse for every signing.
Indeed on bounded sets the first term has least singular
value bounded below, and the others together have norm
$O(n exp(-100 H)r^(-5/2))$ since each $g_s$ has its two roots
separated by a constant.

One can use a path in a fixed disk avoiding the open radius
$r$ disks, with
$
                  integral frac(abs(dif t),d(t))=O(J).         quad (6)
$
In the coplanar concentric case the group roots are within
negligible errors of the imaginary axis. Go along the real axis
to a fixed positive abscissa beyond all marks. Travel vertically
to the target height and then horizontally to the target circle.
The inversion roots have heights separated by a fixed constant
from all group heights in this chart. On the last segment with
horizontal distance $u>=r$ from the target, every group root
has distance at least $u/2$. This gives $O(H)$.

For general heights join $t_0$ and the target center to a common
random midpoint, uniformly distributed on the unit disk.
Stop the target segment at its radius $r$ circle.

#pagebreak()
= A path for arbitrary heights

For either fixed endpoint $p$, the direction toward the random
midpoint has bounded angular density, by integrating in polar
coordinates. Thus the probability of hitting any unintended
radius $r$ disk is $O(n r exp(H))$. We can demand that the
midpoint have distance at least a small fixed constant from
both endpoints, at fixed positive probability.

At fractional distance $u$ on a segment from $p$ the
distribution has density at most $1/(pi u^2)$. The probability
of distance at most $a$ to any mark is at most
$min(1,(2m+2)a^2/u^2)$. Integrating the tail of $1/d$ gives
expectation $O(sqrt(n)/u)$. The segment lengths are bounded.
It suffices to integrate from $c r$ to one, since the target
segment is truncated and near the real endpoint the omitted
part costs a bounded amount. Markov's inequality gives (6)
together with the clearance. All path constants may depend
on the fixed inversion.

== Entering a pole neighborhood

Within the radius $r$ disk about a group root $alpha_i$, the
other groups' poles stay at distance at least $c exp(-H)$.
For group one we may proceed radially in any direction,
with the same argument for its dominance.

For $i!=1$ divide $M$ by $f_1 norm(Q_1)$ and use operator norms.
The result is
$
       P_1+lambda P_i+E, quad
       P_j=Q_j/norm(Q_j), quad
       lambda=frac(f_i norm(Q_i), f_1 norm(Q_1)),
$
with $norm(E)=o(1)$ by the preceding bounds. The $P_j$ are
real symmetric traceless involutions. Hence the determinant
of $P_1+lambda P_i$ is the negative of a monic quadratic
with constant term one and both roots on the unit circle.
Indeed its middle coefficient after negation is
$op("tr")(P_1 P_i) in [-2,2]$.

#pagebreak()
= A ray and two loops

On the ray $t=alpha_i+u exp(ii theta)$, $0<u<=r$,
the phase of $lambda$ modulo $pi$ differs from a fixed phase
minus $frac(5 theta,2)$ by $O(r exp(H))$. Factor the simple zero
of $g_i$ and use the other root distances. Choose a ray
keeping both possible phases a fixed angle away from the two
determinant roots. Thus the determinant before adding $E$ has
modulus at least $c(1+abs(lambda))^2$ and the least singular
value at least $c'(1+abs(lambda))$. This persists with $E$.
Travel on the outer circle to the chosen ray, and then down it
to
$
                  u=epsilon=exp(-a H)
$
for any sufficiently large fixed $a$. On that entire inner
circle group $i$ dominates for every signing, since
$norm(Q_i)$ is visible and all other terms are $O_(M)(1)$
independently of $a$.

These estimates hold on disks of radius $c_0 d(t)$ about
points of the paths for some sufficiently small fixed $c_0$.
Indeed the nonvanishing factors vary by small relative errors
by factoring the quadratics. On the outer stretches use the
same estimates with $r/2$. On the ray the available lower bound
is comparable to the sum of the two main norms. The last
stretches cost $O_(a)(H)$ in (6).

One turn on the inner circle followed by return on the same
path changes just the sign of group $i$, keeping $sqrt(k_0)$.
Repeating a bounded number of these excursions costs $O_(a)(J)$.
In particular on a test circle at $i$ we can compare both
signs there and also reverse any one other group $j$ before
traveling to $i$. All the graphs of (5) are actual analytic
continuations on these paths. Their defined radii in the
longitudinal variable are the indicated fractions of $d(t)$,
since the transverse contractions work uniformly throughout
each disk.

#pagebreak()
= Propagating before approximating

We record the consequence of the contradiction sequence at
any positive scale $S$ for which the actual function
$frac(V_*,S)$ is $O_(M)(1)$ on these disks for all the paths in
question. In particular $S=T$ works by (5).
On a real chart the counted points give distinct critical
parameters within that chart by uniqueness. Use finitely many
fixed small real intervals so the concentric complex disks
of eight times their radii have the real-branch estimates.
One interval has at least $exp(j J/2)$ such points
for the $j$th example, for large $j$.

The derivative of the divided function is $O_(M)(1)$ on the
disk of six times the radius by Cauchy. On the original
complex disk its modulus is at most
$
                    exp(O(H)-c exp(j J/2)).
$
Indeed at any test point of this disk apply Jensen with
radius four times the original radius. All counted zeros of
the derivative are within half this distance. The derivative
cannot vanish identically at isolated roots. Integration
gives the same bound, up to a constant factor, on the
difference from the divided value at the interval center.

Apply the three-circle inequality to this difference on
successive disks of the paths from that center. We may use
centers spaced by a sufficiently small constant times
$d(t)$ in arc length. By the Lipschitz bound on $d$,
$O_(a)(1+J)$ steps suffice. In each disk of available radius
$R$ propagate from $R/8$ to $R/2$ using the bound at $R$,
shrinking the available radii by a common factor first.
The next inner disk fits inside, and a fixed fraction of
the logarithmic saving remains per step. Thus even after
the factor $exp(-O_(a)(1+J))$ on the saving, the difference
is negligible. This holds on the test circles with either
specified flip and on returning to a fixed small real interval
after up to four flips. The same constant is used throughout
for a given scale.

#pagebreak()
= What the quadratic comparison detects

In (5) we may now assume constancy up to negligible errors on
all these test circles. Write $O_0$ for $O_M$ bounds independent
of $a$. At a root of $g_i$ use $abs(t-alpha_i)=epsilon$.
Here $abs(g_i)$ is comparable to $epsilon$, and
$v-d_i=O_(0)(1/abs(f_i))$ by dominance. All quadratic terms
in (5) are therefore bounded by $O_(0)(1)$. The same bound holds
for the constant, using the real interval. Hence
$
                       A_i=O_(0)(epsilon^(3/2))
$
on both test circles of group $i$, up to negligible errors.
Cauchy gives negligible constant and first Taylor coefficients
at both roots, since $a$ is arbitrarily large. The quadratic
$A_i$ is therefore zero in the quotient field. This applies
uniformly, so $eta/T ≃ 0$ and $T=delta^2>0$.

Remove $sqrt(k_0)$ in (5) and average over the sign of $f_i$.
Up to negligible errors the answer is
$
             sum_(j!=i) f_j Q_(j)(d_i-d_j)+O_(0)(epsilon^5).
$
Indeed the quadratic part is analytic in $1/f_i$ near zero
with $O_(0)(1)$ bounds on a disk of radius at least $exp(-C H)$
independent of $a$, since the pole term has a removable zero.
The odd first correction cancels. Compare with the same
average after reversing $f_j$. We obtain
$
                     Q_(j)(d_i-d_j)=O_(0)(epsilon^5)
$
up to negligible errors, using the visible lower bound for
$abs(f_j)$. This polynomial of degree at most four vanishes
over the quotient field by the Taylor argument. In particular
every difference of the maps $B_i/delta,B_j/delta$ has
image in a common null line of both quadratics if nonzero.
Indeed the product of the two linear factors vanishes on
$Y(t)$, which spans $U$, and we can interchange the labels.

#pagebreak()
= The cancellation along a null line

Since $B_1=0$, every nonzero reduced map goes to a null line
of $Q_1$. At least one is nonzero by the maximum defining
$delta$. A real traceless form sharing a null line with $Q_1$
has the same pair of perpendicular null lines. Maps to both
different lines cannot occur since their difference could
land in neither of them. Compare any zero map with a nonzero
one. Thus *all* forms share these lines over the quotient field.

In the actual arrays take these axes for $Q_1$, using the
second for the common image direction on reduction. Write
$
 B_s Y &= (a_(s)(Y), b_(s)(Y)), quad alpha=max_s norm(a_s),
                quad l_s=b_s/delta, \
 Q_(s)(u)&=c_(s)(u_1 u_2+beta_s (u_2^2-u_1^2)), \
 P_(3,s)(u)&=frac(5 rho_s^3,2) sum_(i in s) a_i (e_i dot u)^3,
       quad P_(3,s)(0,u_2)=c_s gamma_s u_2^3 .
$
Here $a_(s)(Y)$ is a linear form on $U$, distinct from the
individual reference weights $a_i$. The cubic $P_(3,s)$
comes from the binomial series in $2rho_s e_i dot u/d_s^0$.
The $c_s$ are visible, $beta_1=0$, $l_1=0$, and at least
two $l_s$ differ over the field. Put
$
   beta=max_s abs(beta_s), quad gamma=max_s abs(gamma_s), \
   R=max(eta,alpha delta,beta delta^2,gamma delta^3).
$
Then $alpha/delta ≃ beta ≃ 0$, hence $R/delta^2 ≃ 0$.

To control scales even below $delta^4$, use the recurrence
from #mc. The moments $m_j=sum_(i in s) a_i e_(i,2)^j$
satisfy $m_0=m_1=0$, $m_2=O_(M)(beta)$ and $m_3=O_(M)(gamma)$.
Their monic quartic recurrence has roots $e_(i,2)$, with
repetitions allowed, so $m_j=O_(M)(16^j (beta+gamma))$ for $j>=4$.

#pagebreak()
= A second division

If $R=0$, the recurrence shows that on $w_1=0$ the entire
potential vanishes. Indeed every $u_(s,1)=0$ there by the
matrix series. The mixed Hessian is visible near the axis,
so the remaining equation $partial_(w_1)V=0$ solves for $w_2$.
By transverse uniqueness there would be no isolated roots
on the selected graph. Take $R>0$.

Use $A_s$ now for the numerator of the extra variation divided
by $R$. Put
$
 A'_s=delta a_s/R, quad B'_s=delta^2 beta_s/R,
               quad C'_s=delta^3 gamma_s/R, \
 h_s=c_s f_s, quad H_0=sum_s h_s, quad
 z=frac(sum_s h_s l_s,H_0), \
 P_(s)(u)= -A'_s u+B'_s u^2+frac(C'_s,g_s)u^3 .
$
Linear forms here are evaluated at $Y$. The inverse bound
for $M$ makes $H_0$ visible throughout our disks, since the
$beta_s$ are negligible. We claim
$
 frac(V_*,R) ≃ sqrt(k_0) (sum_s A_s g_s^(-3/2)
                       + sum_s h_s P_(s)(z-l_s)).              quad (7)
$
First evaluate at $w=(0,delta z')$ with $z'=O_(M)(1)$.
The matrix series gives
$
 u_(s,1)=-a_(s)(Y)+O_(M)(alpha delta^2), quad
 u_(s,2)=delta(z'-l_s)+O_(M)(delta^3).
$
In the first error every correction carries the first row
of $B_s$ as well as two further small factors. After division
by $R$ this evaluation gives (7) with $z'$ replacing $z$.
In fact the mixed quadratic error costs $O_(M)(alpha delta^3/R)$,
and the discarded first-coordinate square costs
$O_(M)(beta alpha^2/R)$, both negligible.

#pagebreak()
= Returning to the transverse graph

Terms of order at least three with a first coordinate cost
$O_(M)(alpha delta^2/R)$. The recurrence bounds the pure terms
of order at least four by $O_(M)((beta+gamma)delta^4/R)$,
using convergence since $delta$ is negligible and the
denominators visible. These errors are negligible too.
The cubic substitution error, replacing the denominators
and frame factors by their axial values and linearizing
the extra increments all cost negligible errors after
division. Indeed each retained term separately is $O_(M)(R)$
before division and the extra increments are at most $R$.

On $w_1=0$ solve $partial_(w_1)V=0$ for $w_2=d$. The mixed
Hessian is visible with $O_(M)(1)$ derivative bounds, so
$d=O_(M)(delta)$. The quadratic expansion at scale $delta^2$,
differentiated in the rescaled first coordinate, gives
$
               sum_s h_s (d/delta-l_s) ≃ 0,
                        quad d/delta ≃ z.
$
At $(0,d)$ the other derivative is $O_(M)(R/delta)$ by the
preceding evaluation and Cauchy's estimate in $z'$.
The inverse transverse bound gives distance $O_(M)(R/delta)$
to the true graph, by the same contraction. The potential
difference costs $O_(M)(R^2/delta^2)$ by stationarity, negligible
after division by $R$. This proves (7) and the $O_(M)(1)$
bound for the actual divided function on our disks.

Consequently the propagation argument also applies at scale
$R$. The right side of (7) now differs negligibly from a
single constant on the required continuations. We show this
is impossible. By definition of $R$ and the inverse for
extra variations, the coefficients $A_s,A'_s,B'_s,C'_s$
cannot all be negligible. Also $A'_1=B'_1=0$.

#pagebreak()
= The two-pole identities

At either test circle of $i$, $z-l_i=O_(0)(1/abs(h_i))$.
All terms of the second sum in (7) are $O_(0)(1)$ including
the one with denominator $g_i$. Thus the same pole argument
as for (5) makes every $A_s$ negligible. Write
$
       Delta_j=l_i-l_j, quad N=sum_(j!=i) h_j Delta_j,
                    quad z-l_i=-N/H_0 .
$
The average over the sign of $h_i$ of that second sum is
$
            A'_i N + sum_(j!=i) h_j P_(j)(Delta_j)
                         +O_(0)(epsilon^4).
$
As before, in $1/h_i$ the even Taylor remainder costs
$O_(0)(epsilon^5)$ except for the extra denominator $g_i$.
Subtract the corresponding average with $h_j$ reversed.
It follows that
$
 Delta_j ((A'_i-A'_j)g_j+B'_j Delta_j g_j+C'_j Delta_j^2)
                            =O_(0)(epsilon^4)
$
up to negligible errors. This polynomial of degree at most
six has order at least four at each root of $g_i$ over
the quotient field, hence vanishes. For two distinct levels
$l_i,l_j$ in that field put $Delta=l_i-l_j$. Divide and
interchange the labels to get
$
  A'_i-A'_j+B'_j Delta+frac(C'_j,g_j) Delta^2=0, \
  B'_j-B'_i+(frac(C'_i,g_i)+frac(C'_j,g_j)) Delta=0.         quad (8)
$
These identities hold for any choices of varying labels
with distinct reduced levels. If every $C'_i$ vanishes,
the second gives equality of all $B'_i$ by comparisons
across two levels. Thus they all vanish by group one, and
the first then gives the same for the $A'_i$. This is
impossible.

#pagebreak()
= The two-level possibility

Choose $i$ with $C'_i!=0$ after reduction. For every $j$
on another level, the second identity in (8) forces
$Delta$ proportional to $g_i$ by the two simple roots.
It forces $C'_j=0$ since $g_i,g_j$ have disjoint roots.
No second label on level $l_i$ can have nonzero cubic
coefficient, by comparison to a fixed $j$ outside.

All the other levels coincide at one value $l$. Indeed if
two occurred then their $B'_j$ would agree by (8), and
the second identity with $i$ would force their levels equal.
Write $b_0=B'_j$ for one label on level $l$. By (8), for all
labels except $i$ the coefficient $B'_s$ equals $b_0$, and
$
 A'_s+b_0 l_s=a_0=A'_i+b_0 l_i, quad
        B'_i=b_0+frac(C'_i (l_i-l),g_i).
$
These assertions also hold when a level is a singleton.
For the first relation use $i$ against each label on level
$l$, then one such label against any other on level $l_i$.

On the actual real interval take representatives of the two
levels. Every $l_s$ differs negligibly from its nearer level
in coefficient norm, uniformly by choosing a worst label.
Use those two exact levels in the following computation,
changing only negligible errors. The common rule
$
       A'_s=a_0-b_0 l_s, quad B'_s=b_0, quad C'_s=0
$
contributes zero to the second sum of (7), since it gives
$(b_0 z-a_0) sum_s h_(s)(z-l_s)$. With the one correction at
$i$ this leaves
$
        sum_s h_s P_(s)(z-l_s) ≃
             frac(C'_i h_i,g_i) (z-l_i)^2 (z-l).                quad (9)
$
The calculation holds whenever $H_0$ is visible.

#pagebreak()
= Four flips suffice

On a fixed small real interval about the starting point,
(7) agrees with the same constant up to negligible errors
for signings obtained by at most four group flips. Multiply
the difference by $H_0^3$. This is a polynomial of degree
at most four in the signs. Indeed the numerator of each
$z-l_s$ is linear, the outside $h_s$ contributes one
factor, and the extra variation sum is linear. The branch
of $sqrt(k_0)$ has not changed.

Write each sign as one minus twice its flip indicator, and
reduce powers of indicators to first powers. Each coefficient
is an alternating sum of at most sixteen of the tested
values, by inclusion-exclusion on its support. All coefficients
are uniformly negligible. Summing $O(n^4)$ terms gives the
same conclusion for *every* signing. This step avoids a
continuation path with a number of loops growing with $n$.

Take a real parameter in the interval with $abs(l_i-l)$
visible, possible by quadratic interpolation. Choose signs
making all $h_s$ positive. Each level has visible total
weight and the sum is $O_(M)(1)$, so the weighted average $z$
has visible distance from both levels. Thus (9) has visible
size. Reversing all signs leaves $z$ fixed and negates (9).
Both choices permit division back by $H_0^3$, contradicting
agreement with the same constant.

This finishes (2). The growth in $J$ enters in propagating
the small oscillation of a holomorphic function, only after
we have divided out the actual motion scale. The available
inverse bounds, the sizes of admissible perturbations and
the pole comparisons use $H$, even when $J=sqrt(n) H$.
In particular the general-height estimate is subexponential
for $H=o(sqrt(n))$, and the concentric estimate for $H=o(n)$.

#pagebreak()
= Arbitrarily small weak groups

Here is a second version of (2). Retain the same geometries
and the balance (1), with *all* the separation conditions
on page two. Keep the strong square and the upper bound
$exp(-100 H)$ on each other group's maximum absolute
strength. Form the auxiliary quadratics $Q_s$ of (4)
before inversion and perturbation.

*Extension.* Replace every weak lower strength bound by
the following single requirement. For some $j!=1$ require
$
          abs(det mat(Q_(1,11),Q_(1,12);Q_(j,11),Q_(j,12)))
                           >=exp(-D H),                        quad (10)
$
using matrix entries. Thus two real traceless quadratics
must be quantitatively independent. Then (2) holds, again
with $C$ depending only on $b,D$. Every other group may
have arbitrarily small nonzero strengths. Even after inversion
the permitted changes of position and strength are *absolute*
errors at most $exp(-C H)$, regardless of the smallest
strength. Keep the final strengths nonzero. Sign reversals
of sufficiently small charges are allowed.

For instance in the example below keep one weak square
at full allowed size, with orientation bounded away from
parallelism of the two forms, and take $D=101$. Every
other square can be scaled down independently. No assumption
on mixed circles or on the positions or levels of the roots
enters either theorem.

The proof uses one more fact about a fixed number of Coulomb
terms. Near-cancellation of such a group on an interval
remains effective on remote branches reached by a short
path, even when it is much stronger than one can deduce by
estimating its summands separately.

#pagebreak()
= A fixed-degree growth bound

Consider a germ $U$ given by a sum of at most four terms
$c_i g_i^(-p)$, $p=1/2$ or $3/2$, for nonzero quadratics
$g_i$. Constant functions, including zero, obey the bounds
below directly. On every disk of continuation, a nonconstant
branch takes any value at most an absolute number $N$ of
times with multiplicities. Indeed adjoining the four radicals
and clearing denominators gives an algebraic graph of bounded
degree by Bézout. Intersect its plane image component with
a horizontal line. Equivalently take the polynomial from
the product over all signs, clear denominators and select
an irreducible factor containing the graph. Its restriction
at any constant value is a nonzero polynomial unless the
component itself is constant. Each order of contact on the
graph is bounded by the corresponding polynomial order.

Suppose $U$ is holomorphic on $abs(t)<4$ and has supremum
one on the unit disk. Then its supremum on the disk of
radius two is at most an absolute constant. Indeed for
$abs(c)=2$, Jensen on radius three gives the circular mean
$
               "mean" log abs(U-c)<=log 3+N log 3
$
since $U-c$ has no zeros in the unit disk. Averaging in
$c$ gives the same bound for the mean of
$log max(2,abs(U))$, by the circular logarithm formula.
One can also truncate the logarithm below before passage
to the limit. The Poisson bound for this nonnegative
subharmonic function proves the assertion.

The supremum on the unit disk is also bounded by a constant
times the supremum on its middle real segment $[-1/2,1/2]$.
Otherwise normalize the disk supremum to one and use the
preceding doubling bound and Montel. A limit on the disk of
radius two would vanish on that segment while retaining
unit maximum on the closed unit disk.

#pagebreak()
= Measuring the individual terms

Take a contradiction sequence as on page six. The arguments
through page seven use no lower strength bound off the square.
Undo inversion and change frame by the strong square alone
as on pages eight to ten, keeping $B_1=0$. For the other
groups simply normalize their site vectors in the new frame.
All actual data differ negligibly from the original ones.
Use the original $g_s,Q_s$ in $M$. In this proof call a group
visible if its *original* maximum strength is visible. This
definition applies to a choice of one index along the sequence.

Choose the real chart and interval with many roots as on page 15.
Use a fixed shorter concentric interval $I$ inside
the disk on which that argument returns, fixing it before
choosing the scale. After removing the common factor $sqrt(k(G_(L_1) X))$
in (3), write $U_(s)(t)$ and $G_(s)(t)$ for the actual group term
and its transverse gradient at $w=0$. They are sums as on
the preceding page, componentwise, because the first transverse
derivatives of the radical arguments at zero are constants.
Let
$
   S=max_s sup_(t in I) max(abs(U_(s)(t)),norm(G_(s)(t))^2)
$
on that interval. This is negligible by (1)
and the motions. If it is zero the whole real segment is
critical, with no isolated roots on the unique small graph.
Hence use $S>0$ and put
$
              u_s=U_s/S, quad v_s=G_s/sqrt(S).
$
The growth bound gives $O_(M)(1)$ bounds for $u_s,v_s$
on the path disks of pages 12 to 14. For visible groups
we can enter their own test circles as there, with the
exponent $a$ sufficiently large for the specified group.
To change any other sign simply circle its mark at radius
$r=exp(-3H)$ and return. There the strong term dominates
for *every* group. All changes on such paths give
coherent flips of all radicals within each group, as
their individual arguments differ negligibly from $g_s$.

#pagebreak()
= Two path costs

For the individual growth claim, avoid only the two roots
of the single $g_s$ in question. Each may stand for a cluster
of four actual roots at negligible distances. A target at
distance at least $exp(-C H)$ from these two marks can be
reached with $O_(C)(H)$ doublings, regardless of all other
groups. Indeed use the two-segment proof of (6) for these
two marks only, taking a smaller excluded radius than both
endpoint clearances. At either endpoint start integration at
a small constant times its clearance, with bounded cost for
the omitted part. The angular estimate permits avoiding both
smaller disks. On disks with radius a sufficiently small fixed
fraction of the clipped distance, fourfold enlargements stay
clear. The doubling bound propagates from the real interval
with a fixed factor per step. The resulting choices agree up
to overall sign with any path staying visibly clear, by the
binomial expansion relative to the common $sqrt(g_s)$.
Near a different group's test circle this cost is independent
of its exponent $a$, as their marks are separated by at least
$c exp(-H)$. This proves the claim, including $O_(0)(1)$ bounds
for those other groups there.

For the *whole* function use the original paths costing $O_(a)(J)$.
In the scaled transverse variable $w=sqrt(S) v$ with
$v=O_(M)(1)$ we have
$
   frac(V,S) ≃ sqrt(k_0) sum_s (u_s+v_s dot v+ f_s Q_(s)(v)).             quad (11)
$
Indeed the second derivatives before scaling agree negligibly
with the original ones and the cubic remainder after division
is negligible. The transverse gradient at the origin before
scaling is $O_(M)(sqrt(S))$, so the same contraction as on page
eleven and differentiation of (11) give on the graph
$
                 v ≃ -frac(1,2) M^(-1) sum_s v_s .
$
Thus the actual divided function is $O_(M)(1)$, and page 15
gives constancy up to negligible errors for the stationary
value of (11) on the test circles and the returned intervals.

#pagebreak()
= Recovering the visible groups

For any visible group use the sixteen-parameter coordinates
on its actual data in the strong group's frame, just for
that group. Its parameters differ negligibly from the original,
with relative motion $B_s$ and largest extra increment $eta_s$.
On $I$ we have
$
 eta_s &<= O_(M)(S+norm(B_s)^2+eta_s^2), \
 norm(B_s)&<= O_(M)(sqrt(S)+eta_s+norm(B_s)^2).
$
Indeed the first variation of $U_s$ is the invertible map
of the extras on page nine and zero in the motion $B_s$.
The first variation of $G_s$ in $B_s$ is
$-2 f_s Q_s B_s Y$ with visible least singular value in
the sense of the interval supremum, since $Q_s$ has visible
inverse bounds and $Y$ spans $U$. These first variations
can use the moving reference group. All other first-order
terms in the second bound cost $O_(M)(eta_s)$ and the remaining
Taylor errors have the indicated quadratic bounds. Absorb
the negligible factors, obtaining
$
            eta_s=O_(M)(S), quad norm(B_s)=O_(M)(sqrt(S)).
$
Thus in (11) this group's summand, before the common factor,
equals up to negligible errors
$
                  f_(s)(g_s A_s+Q_(s)(v-d_s)),
               quad d_s=frac(B_s Y,sqrt(S)),
$
as in (5), with the extra variation divided by $S$. Changing
the reference coefficients back to the original ones in
this formula costs negligible errors even on the test circles.
In particular $d_1=0$.

At a visible pole $i$ all other groups in (11) have $O_(0)(1)$
coefficients. Thus $v-d_i=O_(0)(1/abs(f_i))$ up to negligible
errors. The pole argument of page 16 first gives
$A_i ≃ 0$, then for every other visible $j$ gives
$Q_(j)(d_i-d_j) ≃ 0$ in coefficients.

#pagebreak()
= Two independent forms

For the second step, the stationary value of (11) after
removing $sqrt(k_0)$ and the $i$th extra term is analytic
in $1/f_i$ at zero up to negligible errors. Indeed use
the displayed visible-group replacement for $i$ and keep
the other terms fixed as polynomials in $v$. At zero the
value is their sum at $v=d_i$. Averaging over the sign
of $f_i$ costs $O_(0)(epsilon^5)$ as before. Reversing a
second visible group changes only its own summand in
this leading sum. This justifies the same Taylor test
even if the other groups are arbitrarily weak.

If any visible $d_i$ were nonzero on reduction, all visible
forms would have to share null lines by the argument on
page 17. This contradicts (10). Thus every visible group
has $d_i ≃ 0$ and $A_i ≃ 0$, so its $u_i,v_i$ are negligible
on $I$. These statements are for arbitrary moving indices
with visible scale.

We make one uniform partition. Let $b_s$ now denote the
original maximum absolute group strength and put
$
    l_s=sup_I (abs(u_s)+norm(v_s)), quad
    theta=max_s b_s l_s .
$
Then $theta$ is negligible. Indeed choose a maximizing
index. Either $b_s$ is negligible and $l_s<=2$, or $b_s$
is visible and $l_s$ negligible. Put groups with
$b_s<=sqrt(theta)+exp(-H^2)$ in a set $E$, the others in
$F$. All terms $f_s Q_s$ on $I$ from $E$ are uniformly
negligible. All $u_s,v_s$ from $F$ are uniformly negligible.
The two independent forms belong to $F$. These assertions
permit summation over either part with negligible total
error and require no smallest weight on $E$.

#pagebreak()
= Recovering the remaining gradients

At real $t in I$ let $sigma$ denote
group signs relative to the original branches. Put
$
  M_sigma=sum_(s in F) sigma_s f_s Q_s, quad
  v_sigma=sum_(s in E) sigma_s v_s .
$
All $M_sigma$ are uniformly invertible by strong dominance.
The stationary expression of (11) after division by
$sqrt(k_0)$ gives
$
  sum_(s in E) sigma_s u_s
       -frac(1,4) v_sigma^top M_sigma^(-1) v_sigma ≃ c(t),
$
where $c(t)$ does not depend on the signs. This is obtained
first for at most three flips. Clearing $det M_sigma$ gives a
polynomial of degree at most three on the sign cube by
linearity of the two by two adjugate. The argument of page
22 gives the estimate for all signs.

Reverse all signs from $E$ and subtract. Thus every signed
sum of its $u_s$ is negligible, and so is each $u_s$. Now
reversing all signs in $F$ shows $c(t) ≃ 0$. Multiply back
by $det M_sigma$. Reversing any one label in $F$ shows
$
                   v_sigma^top Q_j v_sigma ≃ 0
                         quad (j in F),
$
since the adjugate of a traceless matrix is its negative
and $f_j$ is visible. By (10) both
$v_(sigma,1)^2-v_(sigma,2)^2$ and $2v_(sigma,1)v_(sigma,2)$
are negligible. Thus $v_sigma$ is negligible for every
signing. Single flips now recover each $v_s$ on $E$.

On $I$ we have contradicted
the normalization of $S$. This proves the extension.

#pagebreak()
= Adding new charges

Fix any positive integer $L$. In the extension with (10),
one may include any number of additional groups of one
to $L$ sites each with *zero* initial weights. Each group
still lies on an auxiliary horizontal circle as on page two,
with the same bounds on $z_s,rho_s$ and the same separations
within groups and between circle parameters, including
from the original groups. Use the total number of sites
for $n$ in the condition on $H$ and in (2). The first case
of (2) requires $z_s=0$ also for these new circles.

Invert as before. Allow the same absolute changes to all
positions and strengths with $C$ now depending also on $L$.
In particular the new physical charges are arbitrary nonzero
real numbers of modulus at most $exp(-C H)$. There is no
balance condition on them or on any final group. One can
also omit sites whose final weight is zero.

Indeed the distant field estimate and the bounds outside
the weak balls on page six use only the upper bounds.
At a new site the background field in its ball still has
norm bounded below and derivative $O(exp(4H))$. Each nonzero
new charge therefore costs at most one root by the contraction
on page seven. If its weight remains zero, even the center
is free of roots since only the background remains.

In the tube include all the additional marks. There are
at most $2n$ group marks and the path bounds are unchanged.
Use $Q_s=0$ for the new groups. The growth proof on page 24
now has degree bounded in terms of $L$ and all normalized
estimates still apply. No new group is visible, so none
requires the sixteen-parameter coordinates. They all belong
to $E$ and the same sign recovery applies. This proves (2)
also for these arrays.

#pagebreak()
= Why these contacts really are flat

Before the last motions, continue (3) along the axis using
the common square root within each group. At either root
of $g_s$ the image in the inverted coordinates is finite
since $k$ is nonzero there. The four physical squared
distances are
$
             frac(g_(s)(t), k(Y(t)) norm(p_i^0-b)^2)
                         quad (i in s).
$
They vanish simply and simultaneously, and no other group
vanishes there. At that center every exterior group still
contributes zero potential by (1), so the exterior value
is *exactly zero*. Also the force vanishes identically on
the punctured branch. Use the fourth radical as local
parameter on the double cover. The ratios of the first three
to it are constant and nonzero. The resulting branch solves
the three force equations and the last distance equation
identically, so by implicit uniqueness in #logs its remaining
radial function is identically zero. In particular the
leading defect vanishes. This holds in the inverted data,
where the original axis is now compact.

== A bounded-crossing example

Take all heights zero and use alternating square groups with
positive first weight $exp(-100 H)$ in the weak groups.
Take distinct weak radii $r$ in $[1.3,1.7]$ with gaps of order
$1/n$. For their first unit vectors use
$
             frac((1-r^2,2r),1+r^2)
$
and obtain the others by successive quarter turns. On each
of these four rational curves order the labels by increasing
radius. Insert the fixed strong labels together at the start.
After inversion the curves are still rational of bounded
degree, so the crossing number in #tilted is bounded by
testing a polynomial inequality on each parameter interval.

#pagebreak()
= Margins and the exterior choices

One may use a rational inversion center in the allowed set.
Indeed the good-center requirements above are semialgebraic
by elimination over real closed fields. Since the good set
has full measure in an open box it contains an open box.
Fix such a center. All weak radii can be chosen on a mesh
of polynomial denominator with no unintended four sites on
a circle or line before inversion.

To see this, give each radius its own interval of length
$c/n$ with the stated gaps and insert the squares one by
one. Three old points determine one circle or line. None
contains any of the four curves, since two coordinates of
a curve are, up to rotation, $r(1-r^2)/(1+r^2)$ and
$2r^2/(1+r^2)$, and the squared norm is $r^2$. These three
functions and one are linearly independent. Three new
points determine their own circle. Two new and two old
points on one circle require its center on the perpendicular
bisector of the new chord. For a fixed old pair $p,q$ this
also gives a nontrivial equation in $r$. Indeed a center $c$
would satisfy
$
  2 c dot (q-p)=norm(q)^2-norm(p)^2, quad
  2 c dot (v-u)=0, quad
  2 c dot (u-p)=r^2-norm(p)^2
$
for new points $u,v$. If the old pair is on one square
the two perpendicular bisectors through the origin would
have to coincide. In general, as $r$ tends to infinity,
if the limiting chord direction is transverse to $q-p$
the first two equations keep $c$ bounded, contrary to the
last. We specify a small fixed rotation to guarantee this
transversality below.

#pagebreak()
= Making the avoidance uniform

Rotate all the weak curves by the same rational orthogonal
matrix if necessary. Choose its angle so that none of the
finitely many limiting weak chord directions is parallel
to a chord of the strong square. When inserting any weak
vertex also exclude chords from it to old vertices parallel
to these limiting directions. This excludes boundedly many
radii per test by the same linear independence. For the
chords within the new square the rotation of the directions
with $r$ gives the same finite exclusions. Thus all old pairs
in the preceding calculation are transverse. A line through
two old vertices and any new one is excluded in exactly
the same way by testing against that fixed line. After
clearing denominators all these tests have bounded degree.
More than $C n^3$ available mesh points per interval suffice.

After inversion all sites lie on a sphere since the original
plane avoids $b$. No three are collinear. Inversion preserves
circles and lines as a combined class, so there are no five
concyclic. Rational coordinates of polynomial height give the
geometric margins of #tilted for $H=O(log n)$ up to a fixed
factor, and similarly for strength magnitudes. Use for example
$H=10 log(n+2)$ in (2).

At the contact of radius $r$, use the exterior radicals
proportional to
$
                frac(sqrt(r_j^2-r^2),norm(p_j^0-b))
$
with the common positive real or positive imaginary choice
according to the sign under the square root. Here $r_j$ is
the radius of the group of label $j$. The corresponding
exterior product in #tilted is at least $n^(-C)$ in modulus.
Indeed the exterior-edge ratios are positive real or purely
imaginary. Only boundedly many changes between the two
phases occur by the ordering. Along positive-ratio runs use
the arithmetic-geometric mean bound, telescoping the distance
ratios. Their nonzero endpoint moduli and reciprocals are
polynomially bounded after the common scaling. Other factors
cost at most two in the lower bound. Thus the tuples qualify
for the list with a sufficiently large fixed selection constant.

#pagebreak()
= Many critical values approaching zero

For these examples vary one charge in each group, keeping
all locations fixed. Along the unperturbed circle the first
variation functions are, up to nonzero constant factors,
$
                   F_(s)(t)=sqrt(frac(k(Y(t)),g_(s)(t))).
$
These are also the first variations of the reduced potential
since the original gradient vanishes on the circle.
Their derivatives are linearly independent on any fixed
open real interval of the first chart. Indeed a constant
combination of the $F_s$ continues to a punctured neighborhood
of each separate root of $g_s$. Only its own term can be
unbounded there. Hence every coefficient is zero.

Choose $m$ increasing test parameters in a fixed small
interval so the matrix of derivative evaluations is invertible,
possible since the evaluation vectors span by independence.
Choose the variations to prescribe alternating values
$1,-1,1,...$ there. The divided derivative of the perturbed
reduced potential converges to this first variation as the
common perturbation parameter tends to zero. For sufficiently
small positive parameters the alternating signs persist.
Each intervening interval therefore contains an isolated
critical point of the reduced function, hence of the physical
potential by transverse uniqueness.

The signs persist in an open set of perturbations, so we
can further arrange all physical equilibria regular. Indeed
moving one site has invertible derivative on the field at
every off-site point, by the eigenvalues of the derivative
of $v/norm(v)^3$. Apply Sard's theorem to the projection of
the smooth zero incidence, with all data varied in this open
set. We may take the final motions arbitrarily small.

The resulting $m-1$ or more roots are near the circle and
their potentials tend to zero. The geometric and leading
defects and the selected exterior values at the original
quartets also tend to zero by continuity, continuing the
radicals. Thus for each such size one can require all three
errors in the simultaneous exception of #tilted to lie below
any prescribed positive tolerance. The count (2) does not
depend on that tolerance.
