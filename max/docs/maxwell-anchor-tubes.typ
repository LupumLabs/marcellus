#set document(title: "Counting near a critical circle with an arbitrary weak tail")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.2pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.87em)
#show heading: set text(fill: rgb("#18494a"))
#let reson = link("maxwell-resonant-cuts.typ")[flat contacts]
#let jets = link("maxwell-multiscale.typ")[multiscale jet tests]
#let anchors = link("maxwell-branching.typ")[integer attainment and splitting]
#let ii = math.upright("i")
#let calB = math.cal("B")
#let dist = math.op("dist")
#let adj = math.op("adj")
#let grad = math.nabla

= An arbitrary weak tail near a critical circle

Take distinct sites $p_i$ in three dimensions and nonzero
signed real charges $q_i$. We count isolated critical points
of the potential
$
             V(x)=sum_i frac(q_i,norm(x-p_i))
$
away from its sites. Start with a fixed array with a whole
circle of critical points. Perturb every site and charge,
and add an arbitrary number of weak charges of either sign.
There is a fixed tube about the circle in which we get
the following bounds, using $n$ for the final total number
of sites.

+ At inverse polynomial size of the perturbation and total
  weak strength the count is at most $exp(C sqrt(n))$.
+ If the new distance profiles lie along boundedly many
  curves of bounded length, the bound is polynomial.
+ At size $exp(-n^C)$ the count is polynomial for arbitrary
  profiles.

Here we require the new sites to stay a fixed positive
distance from the circle. There is *no* separation condition
among them, from the original sites, or among any of their
distance profiles. Even the individual terms on the circle
can be arbitrarily large compared with their sum. The
bounds include isolated singular points, with no assumptions
on critical values or root separation.

We need seven groups in the original array satisfying a
span hypothesis below. We give examples and a
global version, with a separate condition for the regions
near the new sites. The unrestricted problem remains open.
These are paper proofs.

#pagebreak()
= The fixed array

Up to a similarity take the circle $K$ to be the image of
the vertical axis, including the point at infinity, by
$
  iota(X)=frac(X-b,norm(X-b)^2)
$
with fixed $b$ off that axis. Assume the fixed array has
no sites on $K$ and every point of $K$ is critical.
Denote its potential by $V^0$ and its constant value on
the circle by $c^0$. Assume the Hessian has rank two there.

Use auxiliary sites $P_i=iota^(-1)(p_i)$ with weights
$a_i=frac(q_i,norm(p_i))$. Add $b$ with weight $-c^0$, omitting
it if this is zero. Group the auxiliary sites by their
profiles $(z_s,rho_s)$, where
$
        P_i=(rho_s e_i,z_s), quad e_i in RR^2,
        quad norm(e_i)=1, quad rho_s>0 .
$
Each group is balanced, as verified below. This means
$
           sum_(i in s) a_i=0, quad sum_(i in s) a_i e_i=0 .
$
Form the traceless symmetric two by two matrices
$
             Q_s=frac(3 rho_s^2,2) sum_(i in s) a_i e_i e_i^top .
$
We require seven distinct groups with $Q_s!=0$ spanning
the plane of such matrices. Even six parallel and one
transverse suffice. These are the _anchors_. Label them
$1,...,7$, with the first of profile different from that
of $b$. Other fixed groups are allowed, even with $Q_s=0$.

For instance one can use seven horizontal squares of different
radii with charges of alternating signs and equal magnitudes
on each square. Rotate one so its matrix is independent of
the others. Make the first square dominant for
the rank hypothesis. All choices are made before any new
sites are added.

#pagebreak()
= Size and conclusions

Fix $a>0$. For a new array let $epsilon$ bound both the
changes in each original physical site and strength and
the sum
$
               sum_("new " i) frac(abs(q_i),1+norm(p_i)) .
$
Require $dist(p_i,K)>=a$ at every new site. Use the new
profiles of $iota^(-1)(p_i)$ without any further change
of frame. In particular the new physical sites can be
unbounded and their strengths need not be small in
absolute value if sufficiently far away.

*Theorem.* There are a fixed open tube about $K$ and a
constant $C$ such that the isolated count in the tube is
bounded as follows.
$
   epsilon <= n^(-C) &quad arrow.r quad "count" <= exp(C sqrt(n)), \
   epsilon <= exp(-n^C) &quad arrow.r quad "count" <= n^C .
$
The first row also gives $n^C$ if the profiles of all
new sites lie on at most $A$ rectifiable plane curves of
total length at most $A$, for a fixed $A>=1$. The curves
can vary with the input. This includes equal heights
or arbitrary heights at fixed radius.
The constants and tube may depend on the fixed array,
$b,a$ and, for the curve assertion, $A$.

We can include a zero final weight by removing its site,
keeping $n$ as a budget for these estimates, or leaving
that position excluded from the count. All estimates
remain valid. We count points once each.

The global application at the end uses bounded new
positions and an upper strength bound involving ordinary
physical site distances. That dependence is confined to
the argument outside the tube.

#pagebreak()
= Which signs to change

In #reson each balanced quartet has its own two complex
poles in the circle parameter. A graph of transverse
stationary points continues around one of them and returns
with every radical in the quartet reversed. But here a
new pole can even fall exactly on an old one. Charges can
also be almost invisible in groups with very many sites.

We isolate a fixed number of _disks_ instead. Every new
term with pole inside an anchor disk will be flipped with
the anchor. The other new terms can be taken as a single
remainder. We divide the reduced potential by a scale
measuring the *actual sums* and transverse gradients of
these groups, together on a family of paths and contours.
A Wronskian estimate as in #jets pays for the upper bound
on larger disks without separating any summands.

If many critical points occur, the divided function must
be nearly constant even on these contours. After removing
the constant we get a cubic equation for every signing,
at every point of the paths. Polarization shows that the
only remaining freedom is a common transverse displacement
depending on the parameter.

Here the contours do a second job. The displacement found
from each anchor extends to the outside of its own disks,
with growth at most quadratic at infinity. Cauchy's formula
forces the common displacement to be close to one quadratic
polynomial. We choose a frame in which three values of one
anchor displacement vanish. This gives a contradiction to
the normalization.

The sign argument and the comparison of displacements both
use the complex points of the paths. The stationary value
approximation is applied *after* continuation at inverse
polynomial precision. At higher precision we can propagate
the approximation itself, giving the other polynomial bound.


#pagebreak()
= Removing a constant

Use the five-vector and bilinear form
$
 X(P)=(1,P,P dot P), quad
 calB((h,y,l),(h',y',l'))=h l'+h' l-2y dot y' .
$
In a frame on $h l=y dot y$ the physical position is
$(y-b h)/k(X)$, with $k(X)=calB(X(b),X)$. Take either chart
$
 X(t,w)=(1,(w,t),t^2+w dot w), quad
 X(t,w)=(t^2+w dot w,(w,t),1)
$
where $w$ has two entries. Write $Y(t)=X(t,0)$. These are
ordinary spatial coordinates near the real circle for
$abs(t)<=2$. At $t=0$ in the second chart the position map
has invertible derivative in $y$ directly. Elsewhere one
can dehomogenize and use inversion. The shorter real
intervals $abs(t)<3/2$ cover the circle.

For *any* constant $c$ subtract it by using a site at
$b$ of weight $-c$ in the sum
$
       V-c=sqrt(k(X)) sum_i frac(a_i,sqrt(calB(X(P_i),X))).       quad (1)
$
This follows from the inversion distance formula. Use
positive roots on the real charts. At $w=0$ the argument
in the denominator of group $s$ equals
$
   g_(s)(t)=(t-z_s)^2+rho_s^2 quad "or" quad
            (1-z_s t)^2+rho_s^2 t^2 .
$
In particular the poles, meaning the two roots of each
quadratic, are conjugate and distinct, and different
profiles have disjoint pole pairs.

New auxiliary sites stay bounded and a fixed distance
from the axis. Indeed the closure in compactified space
of the permitted physical positions misses $K$. Inversion
takes physical infinity to $b$. Also $norm(p_i)>=a$ since
$0 in K$. Thus $sum_"new" abs(a_i)<=C epsilon$.

#pagebreak()
= The local graph

For the fixed array with $c=c^0$ the sum in (1) and
its transverse gradient vanish identically on the axis.
At $w=0$ the transverse derivative of every denominator
argument is $-2 rho_s e_i$. Looping about one root of
$g_s$ reverses exactly that group's summands in both
identities. Subtracting proves the two balances. Taylor
expansion then gives as the quadratic part of the sum
$
              w^top M(t) w, quad
              M(t)=sum_s g_s^(-5/2) Q_s .                      quad (2)
$
The direct term from the second derivative of the
argument cancels by the first balance. The Hessian
rank hypothesis is exactly invertibility of $M$ on the
real axis in these charts, since the other first and
second derivatives involving the axis direction vanish.

On fixed small complex neighborhoods of $[-2,2]$ and
$w=0$ all denominators are clear of zero uniformly, also
for all new sites. The physical potentials with the given
motions converge with all fixed derivatives to $V^0$ as
$epsilon -> 0$. The transverse equation
$
         partial_w V=0
$
therefore has a unique small solution $w=w_*(t)$, analytic
on slightly smaller neighborhoods, by contraction with
the central inverse. At real $t$ it is real. The same
statements hold after a small real change of frame
specified below.

Use a sufficiently small fixed tube. Every point of it
is in at least one of the original charts with $abs(t)<3/2$
and $w$ sufficiently small. In that chart even after our
frame change it still has $abs(t)<=2$ and is in the region
of uniqueness. On the graph the isolated critical points
give distinct zeros of the derivative of the reduced
potential. An identically constant reduced potential on
an interval gives no isolated points there.

#pagebreak()
= The paths needed for the signs

Work separately in either chart. Denote the roots of
all fixed $g_s$ and of $k(Y)$ by fixed marks. All marks
including those from the new profiles stay in a bounded
disk and a fixed positive distance from the real axis.
For any signing of the fixed $g_s^(-5/2)$, zeros of
$det M$ away from the marks are confined to a finite
fixed set. Indeed near the first anchor mark its term
dominates with invertible coefficient on every branch.
The product of all signed determinants is then a nonzero
rational function.

Also exclude where two signed anchor matrices in (2)
agree, or any signed $M$ is proportional to any anchor
matrix. These too give just finitely many extra points.
For equality use the pole of one anchor in a nonzero
entry of the difference. For proportionality use a
linear functional killing that anchor and the pole of
an independent one. Again take products over all signs.
Call all these extra forbidden points fixed obstacles.

Choose a small closed disk $D$ centered at a real point
in $(-1,1)$ and avoiding even the possible new marks
as well as all fixed obstacles. Use a smaller concentric
real interval containing three distinct fixed points.
About each of the fourteen anchor marks we need a circle
with radius between $r$ and $2r$, $r>0$ fixed and small.
Use conjugate circles and take $r$ so the larger disks
are disjoint, miss $D$, and contain no other fixed
marks or fixed obstacles. A coincident mark of $k$ is
allowed. All circles must be joined to $D$ by paths
exterior to their interiors.

On the union $Gamma$ of $D$, the circles and joining
paths we require fixed positive clearance of the fixed
marks and obstacles, and clearance at least $c_1 n^(-4)$
of the new marks. Write
$
       d(t)=min(1,dist(t,"all marks")) .
$
The paths and circles have bounded total length and
must satisfy
$
    integral frac(abs(dif t),d(t)) <= C J, quad
      J=cases(log n & "in the curve case", sqrt(n) & "otherwise").   quad (3)
$
Here the integral sums over the curves, without the disk.
In particular, disks of radius a sufficiently small fixed
fraction of $d(t)$ suffice for covering the paths in
$O(J)$ steps. We give the construction next.

#pagebreak()
= Random circles and paths

On a fixed bounded region the integral of $1/d$ against
area is $O(sqrt(n))$. Indeed the area within distance
$s<=1$ of the marks is $O(min(1,n s^2))$. Integrate
the distribution of $1/d$. In the curve case this area
is also $O(s)$. A bounded length curve is covered by
$O(1/s)$ disks of radius $2s$ by successive arc lengths.
The maps from the permitted profiles to the marks are
uniformly Lipschitz, by the formulas for $g_s$. One can
use a point of the profile set in each covering disk.
The fixed marks add only $O(s^2)$. Integration now gives
$O(log n)$.

Choose the circle radii uniformly in the indicated range,
coupling each conjugate pair. Their expected integrals
in (3) satisfy the same bounds by polar coordinates.
The probability of coming within $delta$ of any new mark
is $O(n delta)$.

Here are details for the connections. Fix a point in
$D$ and for each circle choose a reference route from
this point by finitely many straight segments avoiding
the fixed obstacles and the other closed disks. End
with a straight inward approach from outside radius
$3r$ along a radius of that circle. The routes can
be chosen with reserves by first avoiding the disjoint
larger disks and finitely many other points, shrinking
$r$ initially. Choose the penultimate vertex near radius
$3r$, and let the terminal point be at the chosen circle
radius with angle in a fixed small arc around the selected
direction. Perturb the intermediate vertices independently
in small fixed disks and choose the terminal angle uniformly
in its arc. By smallness of these neighborhoods all routes
still have the required fixed clearances and stay outside
all circle interiors. For the last segment this follows
from positive outward component when leaving the circle
toward the penultimate vertex.

#pagebreak()
= Cost of the connections

On each segment between random endpoints, the two
endpoints are independent with bounded area densities.
At every fractional position the density is still bounded,
by conditioning on the endpoint having the smaller
coefficient. On the segment from the fixed initial point
use a short fixed initial fraction with uniform distance
from all marks. On the rest the same density bound holds.
All lengths are bounded. Thus the expected cost is as
asserted. A segment coming within $delta$ of a mark spends
at least $c delta$ in fractional parameter within $2 delta$
of that mark. Hence the probability of such an approach
on the routes is $O(n delta)$. With $delta=c_1 n^(-4)$
and $c_1$ sufficiently small, Markov's inequality gives
simultaneously the desired clearances and (3).

Group each new term whose upper mark is inside an anchor
circle with that anchor. The lower mark is inside its
conjugate circle. Assign every other term, including the
other fixed groups, to slot zero. The subtracted constant
in (1) always uses the group of its profile, even if
$c^0=0$. We now have eight slots $0,...,7$.

Every term in an anchor slot changes sign on going once
around its upper circle and returning by the same path,
and no term of any other slot changes sign. This holds
under motions of the marks much smaller than $c_1 n^(-4)$.
At any point of $Gamma$ we can therefore test all seven
anchor signs independently by paths from $D$ still
costing $O(J)$. We use a fixed route to that point after
the sign changes. For the zero slot a choice of route
can matter. We keep track of this below.


#pagebreak()
= A frame determined by three values

Write the five-space as the sum of the three-space
of $(h,y_3,l)$ and the horizontal two-space. Use
$calB$ on the first and twice the ordinary dot product
on the second for adjoints. Given a real linear map $L$
from the first to the second, put
$
                G_L=exp mat(0,L^*;L,0).
$
This preserves $calB$, which uses the negative of the
indicated metric on the second summand. Replace $X$ in
(1) by $G_L X$. The individual denominator pairings can
be computed by moving the auxiliary site vectors by
$G_(-L)$. Normalize each to first entry one by dividing
by its new first entry $h_i$, and divide the weight by
$sqrt(h_i)$. For $L$ small these are smooth operations
with uniform bounds on all our auxiliary positions.
This convention includes the charge used to subtract $c$.

In the new frame let $U_(s)(t)$ and $2 b_(s)(t)$ be the value
and the transverse gradient at $w=0$ of slot $s$ in the
sum of (1), before multiplication by $sqrt(k(G_L X))$.
Here $b_s$ is a vector with two entries. Choose $L$ so
that $b_1$ vanishes at the three real points in $D$.
This choice is independent of $c$ since slot one excludes
the auxiliary site $b$.

Indeed at the original fixed data the derivative in $L$
of $b_(1)(t)$ at zero is
$
                 L mapsto g_1^(-5/2) Q_1 L Y(t) .
$
This follows from the transverse quadratic in (2) since
the infinitesimal horizontal displacement on the axis is
$L Y(t)$ and the first derivatives vanish there. The
three $Y(t)$ span the first summand. Thus the six real
equations have an invertible derivative. All perturbations
to these equations are $O(epsilon)$ in $C^1$ on a fixed
small neighborhood, also after the grouping, by the sum
bound on new auxiliary weights. Contraction gives a frame
with $norm(L)<=C epsilon$.

#pagebreak()
= The constant and the scale

Take a finite selection of isolated critical points in the
tube. Use one chart accounting for at least half of them,
making its frame choice as above. Among finitely many
small fixed real intervals covering $[-2,2]$, take one
accounting for at least a fixed fraction. The concentric
complex disk of eight times its radius must stay in the
real branch neighborhoods from the local graph argument.
Write $t_0$ for this interval's center. Now take
$
             c=V(t_0,w_*(t_0))
$
in the moved position chart. Then $abs(c-c^0)<=C epsilon$.
The reduced value $V_*(t)=V(t,w_*(t))-c$ vanishes at
$t_0$, with no change to the stationary equations.

Use the actual $U_s,b_s$ in this frame with this constant.
On $Gamma$ take their continuations from $D$ along
the joining paths and around each circle. If paths cross,
use separate copies with their indicated continuations.
For example we can traverse each joining path once and
then its circle once, retaining all points of these walks
as well as $D$. Additional anchor loops at the start just
change signs of whole slots. Define
$
           S=max_(s,t in Gamma) max(abs(U_(s)(t)),norm(b_(s)(t))^2) ,
$
with the maximum taken over all slots and the specified
copies. The motions of all marks, including from the
frame, are $O(epsilon)$ and preserve their assignments.
At the fixed data each slot value and gradient vanish
identically. By the clearances, for an absolute power
with constants allowed to depend on the fixed inputs,
$
                           S<=C n^C epsilon .
$
Here and below a bound $C n^C$ denotes a fixed polynomial
bound, which can grow between estimates. Its choice is
independent of how small $epsilon$ is. If $S=0$, the
whole segment at $w=0$ is critical and gives the unique
small stationary graph by analytic continuation along
the real intervals. No selected isolated roots are
possible. Take $S>0$ from now on.

#pagebreak()
= A continuation estimate for finite sums

We give the growth argument since $S$ can be arbitrarily
small. Consider sums of at most $C n^C$ terms, each a
constant times a product of a bounded number of powers of
quadratics, with half-integral exponents of bounded size.
We use paths of bounded length staying in a fixed disk,
at distance at least $c n^(-C)$ from every root of those
quadratics. Begin in a smaller concentric part of a fixed
disk free of these roots. Then the modulus of the continued
sum is bounded by
$
          exp(C n^C) times "its supremum on the initial disk".  quad (4)
$
The bound applies along each such path, with the indicated
continuations. It also applies on disks reached by adding
short segments with the same clearances.

Here is a proof in the style of #jets. Take a maximal
linearly independent sublist of the terms as germs over
$CC$, omitting zero terms, and write the list as
$f_1,...,f_l$. If it is empty the result is immediate.
Each initial Wronskian $W_j$ is nonzero as a germ, as
one sees by choosing a basis with distinct vanishing
orders and using the Vandermonde determinant. Dividing
its columns by $f_i$ shows that
$
                  W_j=(product_(i<=j) f_i) R_j
$
with $R_j$ rational of degree at most $C n^C$. Indeed
$frac(f_i',f_i)$ is rational with boundedly many simple poles
and tends to zero at infinity. Successive ratios
$frac(f_i^((k)),f_i)$ have poles only there of orders at most
$k$, by differentiation. Clearing these poles in each
column gives the degree bound.

Start with the given sum $H_0$. Use the same operations
on the list and on $H_0$, taking at step $j$ the current
version $v_j$ of $f_j$ and replacing each current function
by the derivative of its quotient by $v_j$. Write
$H_j=(H_(j-1)/v_j)'$. This kills the first $j$ terms,
so $H_l=0$.

#pagebreak()
= Proof of the estimate

With $W_0=1$, the pivots are $v_1=f_1$ and
$
            v_j=frac(W_j W_(j-2),W_(j-1)^2) quad (j>=2).
$
Indeed the operator after $j-1$ steps has leading
coefficient $1/(v_1 dots v_(j-1))$ and kills the first
$j-1$ functions. The corresponding monic operator applied
to $f_j$ gives $W_j/W_(j-1)$ by determinant expansion,
proving the formula by induction. We can divide each
pivot by its value at one ordinary initial point without
affecting termination.

There are at most $C n^C$ roots and poles in the factorizations
of all these pivots, with absolute exponents bounded by
$C n^C$. We may assume polynomial clearance from this
larger list too, for the following purpose. Subdivide a
given path into at most $C n^C$ pieces of length less
than one hundredth its original clearance, using also
a small fixed upper bound on this length. Move each
endpoint inside a disk of this radius and use chords.
To estimate the value at the final point use the maximum
principle on a small circle about it of radius between
one and two times that radius. Choose this circle to
miss the larger list by $delta=c n^(-C')$, with $C'$ large.
Use its points as possible final endpoints.

For each such endpoint we can choose all other vertices
with the chords also clear by $delta$ after decreasing
$delta$ by a polynomial factor. Indeed the randomly moved
vertices have polynomially bounded densities. One can
first require all vertices to miss disks of radius
$delta$ by the union bound. For each segment condition on
one endpoint outside these disks. Hitting a smaller disk
of radius $delta'$ then costs at most a polynomial times
$delta'/delta$ by the angular aperture and bounded lengths.
Use the fixed final endpoint for the conditioning there.
These changes preserve continuation relative to the
original roots, by the overlapping disks of clearance.

#pagebreak()
= Two uses of the estimate

Normalize the pivots at the moved starting point. They
and their inverses have modulus at most $exp(C n^C)$
along the new chords and on a disk there of inverse
polynomial radius at the start. Indeed distance ratios
to the roots and poles are polynomially bounded in
both directions, also for remote roots. Take that disk
inside the initial disk. Cauchy's inequalities on $l$
successive smaller disks, losing a fixed fraction of the
radius in total, bound every initial $H_j$ by the right
side of (4). Integrate backwards using $H_l=0$ and
$
          H_(j-1)=v_j (H_(j-1)("start")+integral H_j dif t).
$
The new paths have at most polynomial length and there
are polynomially many steps. This proves (4), including
the estimates used on the final circle.

Apply (4) first from $D$ to the normalized slot functions
$
                 u_s=frac(U_s,S), quad B_s=frac(b_s,sqrt(S)).
$
They are of the asserted type, with exponent $-1/2$
for the values and $-3/2$ for the gradients. Indeed the
first derivatives in $w$ of the quadratic arguments
after frame normalization are constants. All these
functions have modulus or norm at most one on $Gamma$.
They have bounds $exp(C n^C)$ on the complex disks along
the paths and circles with radii a small fixed fraction
of $d(t)$, and on our fixed real branch neighborhoods.
We can join the latter to $D$ on the real axis. For the
paths within $D$ one can start at its center.

We will also use (4) in the opposite direction. Starting
on the chosen short disk at $t_0$, we can reach every copy
of $Gamma$ and every requested set of anchor sign changes.
A polynomial expression of bounded degree in the normalized
functions and in $g_s^(-5/2)$ for the fixed groups is
still an allowed sum in (4), by expansion. No separation
among actual poles is required for either use.


#pagebreak()
= The stationary numerator

For slots $1<=s<=7$ put $A_s=g_s^(-5/2) Q_s$ with
the fixed data, and for slot zero let $A_0$ be the sum
of the other fixed terms in (2). Use the fixed radicals
with the same continuation paths as the nearby ones.
If a fixed term is missing its contribution is zero.
Write
$
   M=sum_s A_s, quad B=sum_s B_s, quad u=sum_s u_s, \
             P=u det M - B^top adj(M) B .                    quad (5)
$
These quantities depend on the continued signs. Here
and below transposes and quadratic evaluations over
$CC$ are bilinear.

Along the chosen paths, $M$ and its inverse have fixed
bounds on disks of radius a sufficiently small constant
times $d(t)$. This uses clearance from the fixed obstacles
for all signings. Along the real axis on the way to $D$
we have the same bounds for the original branches by
hypothesis. The statements also hold for $sqrt(k(G_L Y))$
and its reciprocal by clearance from the fixed marks.

The actual transverse solutions continue to all these
disks. Indeed use a ball of inverse polynomial radius
in $w$ on which the radical arguments stay at distance
at least $c n^(-C)$ from zero. The initial perturbations
are smaller than the clearance by a large factor. For
a fixed group, the roots in its terms therefore continue
by the binomial series relative to its reference radical.
The new terms use their individual branches. All fixed
orders of derivatives needed here have polynomial bounds
by (1). On the axis the transverse derivative of $V$
is $O(n^C epsilon)$ and the second derivative differs
from $2 sqrt(k(G_L Y)) M$ by $O(n^C epsilon)$. This uses
the fixed balances and the sum bound on the motions.
Thus contraction works throughout on a common smaller
ball of inverse polynomial radius, taking the exponent
in the size hypothesis large. Uniqueness gives agreement
on continuation from the initial graph.

#pagebreak()
= Keeping the errors relative to the scale

At zero the transverse derivative of $V-c$ on the same
disks has norm bounded by
$
        C (sqrt(S) norm(B)+S abs(u)).
$
Consequently the contraction gives
$norm(w_*)<=sqrt(S) exp(C n^C)$ by (4). The same bound
with a fixed constant in place of the exponential holds
on $Gamma$ for all requested signs. Taylor's formula
and (4) now give throughout these disks
$
                         abs(frac(V_*,S))<= exp(C n^C).       quad (6)
$
In particular a vanishingly small $S$ costs nothing in
the logarithm on the right. The constant term is exact
and the linear term has the preceding derivative bound.

At a point of $Gamma$ we have the more precise estimate
$
        frac(V_*,S)=sqrt(k(G_L Y)) frac(P,det M)
                       +O(n^C sqrt(epsilon)).                quad (7)
$
Indeed at $w=sqrt(S) v$ for bounded $v$, the stationary
problem after division has quadratic approximation
$
            sqrt(k(G_L Y)) (u+2 B^top v+v^top M v).
$
The errors and their first derivatives in $v$ are
$O(n^C (sqrt(S)+epsilon))$. These follow from the
second derivative comparison, the bounded normalized
constant and linear terms, and a polynomial bound on
third derivatives. The scale upper bound absorbs this
cost. Thus the stationary displacement in these variables
is $-M^(-1)B$ up to the same error. Substitution proves
(7). Changes of sign of the factor from $k$ are harmless
since its modulus stays bounded below.

On the chosen complex disk around $t_0$, where only (4)
bounds $u,B$, the same argument yields (7) with error at
most
$
                     exp(C n^C) sqrt(epsilon).               quad (8)
$
Indeed $frac(w_*,sqrt(S))$ is at most $exp(C n^C)$ there and
the entire Taylor segment lies in the contraction ball.
We use this weaker estimate only for the smaller motions.

#pagebreak()
= An identity on the sign cube

We claim there is a fixed $c_2>0$ such that
$
          max_(Gamma, "anchor signs") abs(P)>=c_2 .           quad (9)
$
The proof starts with an exact pointwise statement.
Write a traceless symmetric matrix as
$
       A=mat(x,y;y,-x), quad R(A)=x^2+y^2 .
$
Represent a slot by $p=(A,B,u)$ in a five-dimensional
complex space. Set
$
           T(p)=u R(A)-B^top A B .
$
Then $T$ applied to the sum of the slots is the negative
of (5). Assume each of the seven anchor matrices is
invertible, no two agree up to sign and every signed
matrix sum over all slots is independent of each anchor
matrix. If $T$ vanishes on every signed sum of slots,
then for a common two-vector $z$ we have
$
                  B_s=A_s z, quad u_s=z^top A_s z             quad (10)
$
in every slot, including zero. It suffices to test the
seven anchor signs with slot zero unchanged, by oddness.

Let $T[p,q,r]$ denote the symmetric polarization of $T$.
The coefficient of three distinct signs, obtained by
averaging against their product, gives
$
             T[p_i,p_j,p_k]=0 quad (i,j,k " distinct") .
$
We will find one anchor $i$ satisfying
$
                   T[p_i,p_i,p_s]=0 quad "for all slots " s .
$
This includes $s=i$. If two anchor slots are proportional
as five-vectors, write $p_j=lambda p_i$. Holding the other
signs fixed, with remaining sum $q$, gives four roots
$plus.minus 1 plus.minus lambda$ of $T(q+t p_i)$ as a
polynomial in $t$. They are distinct since $lambda!=0,
plus.minus 1$. Hence the cubic and quadratic coefficients
vanish. Varying the other signs gives the claim.

#pagebreak()
= A repeated argument in the polarization

Assume then that every two anchor slots are independent
as five-vectors. If four lie in a two-plane $U$, pick
$i$ among them. For each $s$ distinct from $i$, the
functional $T[p_i,p_s,dot]$ vanishes on two other such
anchors, hence on $U$. Thus $T[p_i,p_i,p_s]=0$ for
$s!=i$. Those $p_s$ span at least $U$, giving the
assertion also at $s=i$.

Otherwise let $W$ be the span of all seven, of dimension
$r$ between three and five. Pick $i$ whose removal
preserves this span. The form
$
                     H=T[p_i,dot,dot]
$
has rank at least four on the ambient five-space. To
see this, interpret each slot as the quadratic
$v^top A v+2 B^top v+u$. Translation of $v$ acts linearly
on slots and preserves $T$, by $A^2=R(A) I$. Translating
by $-A_i^(-1) B_i$ kills the linear term of slot $i$.
Then in the quadratic coefficient of $T(p_i+t p)$ we have
$
      u_i R(A)+2 u (x_i x+y_i y)-B^top A_i B .
$
The last term has rank two, and the first two together
have rank at least two by the nonzero mixed term.

Let $k$ be the rank on $W$. Thus $k>=4-2(5-r)$, since
restrictions lose at most two ranks per dimension. The
six other anchors span $W$ and are pairwise orthogonal
for this form. Their diagonal Gram matrix has rank $k$.
The $6-k$ with diagonal entry zero therefore lie in its
radical on $W$, of dimension $r-k$.

#pagebreak()
= A common translation

If $k>0$ this is impossible. For $r=5$ the radical has
dimension at most one and must contain at least two of
the six if $k=4$, or one if $k=5$ when it is zero.
For $r=3,4$ the radical has dimension at most two and
would contain at least four anchors when of dimension
two. Lower dimensions are again impossible by pairwise
independence.

Thus $H$ vanishes on $W$, giving $T[p_i,p_i,p_s]=0$
for all anchors. It holds for slot zero too, since the
other six span $W$ and $T[p_i,p_j,p_0]=0$ for every
one of them.

In all cases translate to make $B_i=0$. The cubic
identity at $p_i$ forces $u_i=0$ too. The repeated
polarization now gives $u_s=0$ for all slots by taking
the linear coefficient of $T(p_i+t p_s)$.

Choose any signing of the slots except $i$ and write
$A',B'$ for the corresponding sums. Testing both signs
of $i$ gives
$
            (B')^top A_i B'=(B')^top A' B'=0 .
$
The two matrices are independent by the signed sum
hypothesis. A vector $(v_1,v_2)$ satisfying these equations
must obey $v_1^2-v_2^2=v_1 v_2=0$, so $B'=0$ even over
$CC$. Single flips show all linear vectors vanish.
Undoing the translation proves (10).

This last argument uses the full sign equations. For
example, knowing just that two different linear vectors
pair to zero for every traceless symmetric $A$ would
allow the nonzero pair $(1,ii),(1,-ii)$.

#pagebreak()
= Comparing the contours

Suppose (9) fails along a sequence, so the maximum tends
to zero. Work in a fixed chart after extraction. On every
copy of $Gamma$ put
$
                   d_i=A_i^(-1) B_i quad (1<=i<=7)
$
using anchor indices only. By compactness in the
pointwise argument,
$
  d_i-d_j &= o(1), \
  B_s-A_s d_1 &= o(1), quad u_s-d_1^top A_s d_1=o(1)          quad (11)
$
uniformly, the second line for all slots. Indeed all
slot entries on $Gamma$ are bounded, including by our
definition of $S$. The anchor matrices are bounded
nonzero scalar multiples of the fixed $Q_i$, with
scalars bounded away from zero. All the matrix hypotheses
survive a limit by the fixed clearance from the obstacles,
for every signing. Thus a limit at any points of
failure contradicts (10). No bounds on the
inverse of an auxiliary interpolation matrix are needed.

In the plane outside its own two closed disks each $d_i$
is single-valued and holomorphic, extending also across
both boundary circles. Indeed each term in $b_i$ has
a quadratic argument with one root in each disk. The
ratio of that quadratic to $g_i$ has a single-valued
square root outside, since its winding on every loop
there is zero. Equivalently, write it as a product of
ratios of linear factors with their two roots in the
same disk. The sign of the gradient term is canceled by
the sign of $g_i^(5/2)$ in $A_i^(-1)$. All branches start
with the physical choices at $D$. This proves agreement
on the contours even for paths that meet more than once.

At infinity $d_i$ has a pole of order at most two or
is regular. Indeed the gradient terms are constants
times negative three-halves powers of quadratics with
nonzero leading coefficients. Their growth there is
$O(abs(t)^(-3))$ up to a constant which may depend on
the sequence member. The matrix inverse costs order five.

#pagebreak()
= A polynomial of degree two

Let $P_i'$ denote the polynomial part of $d_i$ at
infinity, with the prime here just a label. Outside
its two closed disks Cauchy's formula gives
$
 d_(i)(t)-P_i'(t)=frac(1,2 pi ii)
        sum_C integral_C frac(d_(i)(z),t-z) dif z ,
$
with the two circles oriented counterclockwise.
On each circle subtract $d_(j)(z)$ for another anchor
$j$ from the numerator. Its integral is zero since
$d_j$ is holomorphic on the corresponding disk.
Consequently (11) gives
$
                     d_(i)(t)-P_i'(t)=o(1)
$
uniformly at a fixed positive distance from these
disks in the exterior. In particular this holds at
the three fixed real points of $D$. At those points
$d_1=0$ exactly by the frame condition, so all the
$P_i'$ tend to zero there. Quadratic interpolation
makes every $P_i'$ uniformly small throughout our
fixed bounded region.

At any point of $Gamma$, including a point on one
of the circles, there is at least one anchor whose two
disks stay a fixed distance away. Hence some $d_i=o(1)$
uniformly in this choice. By (11) all $d_i$, and then
all $B_s,u_s$, tend uniformly to zero. This contradicts
the maximum one in the definition of the normalized
slots. It proves (9).

We used neither separation of the new profiles nor any
assumption on the number of new poles in a disk. In
particular this step would not follow by assigning one
motion to each new site and requiring all those motions
to be comparable.

#pagebreak()
= Returning to the real zeros

Let $N$ distinct critical parameters have been selected
in our short interval. On the concentric disk of the
same radius (6) gives
$
                    abs(frac(V_*,S))<=exp(C n^C-c_3 N).       quad (12)
$
Indeed by Cauchy the derivative has an upper bound of
the same form as (6) on the disk of six times that
radius. At each point of the original disk apply Jensen
to the derivative on the disk of four times the initial
radius about that point. Every selected zero lies
within half this new radius. This gives the bound for
the derivative, also immediate at a zero. Integrate
from $t_0$, where $V_*=0$. The derivative cannot vanish
identically at the selected isolated points.

Join $t_0$ to $D$ along the real axis and continue to a
point and signing giving (9). Use successive disks with
available radii a small fixed multiple of $d(t)$, taking
this multiple small enough also for the initial disk
and for the fixed obstacles on $Gamma$. On real portions
before $D$ we only need our original branches. The total
number of disks is $O(1+J)$ by (3). Indeed $d$ is
Lipschitz, so one can step by a small constant fraction
of the current available radius in arc length. Inside
$D$ straight paths have bounded cost. We use at most seven
sign excursions.

Apply the three-circle inequality in each disk of radius
$r'$ from $r'/8$ to $r'/2$ using (6) at $r'$. Take steps
small enough that the next inner disk is contained in the
middle disk. A fixed fraction of the logarithmic saving
in (12) remains at each step. Thus the final upper bound
is
$
                exp(C n^C-c_3 N exp(-C J)).
$
But (7) and (9) give a fixed positive lower bound if the
exponent in the inverse polynomial motion size is large
enough. Hence $N<=C n^C exp(C J)$, giving both conclusions
at this size since the interval retained a fixed fraction
of the selection.

#pagebreak()
= Polynomial counts with smaller motions

Keep the same construction for arbitrary profiles.
From (8) and (12) we have on the initial short disk
$
          abs(P)<=exp(C n^C)(exp(-c_3 N)+sqrt(epsilon)).
$
Here we used the boundedness of $M$ and the lower
bound for the common factor. Now apply (4) to $P$
itself starting in this disk. The upper bound carries
to every copy of $Gamma$ and every signing with only
a change of the polynomial in the exponential. In
particular (9) yields
$
         c_2<=exp(C n^C)(exp(-c_3 N)+sqrt(epsilon)).
$
At $epsilon<=exp(-n^B)$ with $B$ a sufficiently large
fixed constant, the second term including its multiplier
is below $c_2/2$. This proves $N<=C n^C$. Increasing one
common constant in the theorem absorbs all preliminary
size requirements and fixed factors. This completes the
proof in the tube.

== The difference in precision

An upper bound for the argument of the last paragraph
costs an exponential of a polynomial even though only
products of a bounded number of radicals occur in each
term. With inverse polynomial perturbations the error
of the stationary approximation could absorb the whole
lower bound on returning to the real interval. The
earlier argument instead propagates the actual reduced
potential, paying in the number of disks. It therefore
uses all the poles encountered in the plane, with the
improvement when the profiles lie along curves.

The assumption on the fixed array is substantive as
well. A single traceless quadratic has nontrivial null
lines. The use of seven groups spanning two directions was
to control all signed sums at once while leaving the
linear terms of every slot entirely free.


#pagebreak()
= A global version

Suppose also that the fixed array has nonzero total
charge and every critical point off $K$ is regular.
Take the new physical sites in a fixed compact set
$E$ disjoint from $K$ and from those off-circle critical
points. Fixed sites themselves may belong to $E$.
For a new label put
$
             delta_i=min(1,min_(j!=i) norm(p_i-p_j))
$
using *all* final positions in the inner minimum. In
the definition of $epsilon$ replace the bound on the
new charges by
$
                     sum_("new " i) frac(abs(q_i),delta_i^2)
                                      <=epsilon .             quad (13)
$
Then the same three estimates apply to the isolated
count in all of space, with constants allowed to depend
on $E$. Each new nonzero charge gives precisely one
regular point in its own ball of radius $c_4 delta_i$,
for some fixed $c_4>0$.

Indeed take a smaller tube as needed to keep the new
sites outside it. For the fixed array there are only
finitely many critical points off $K$, by the transverse
uniqueness near $K$, pole dominance and the nonzero
monopole at infinity. The exclusion sufficiently far
away remains uniform since all sites are bounded, all
absolute strengths sum to a bounded amount and the
total stays away from zero. The field there differs from
the central monopole by $O(norm(x)^(-3))$ by differentiation.

Take small fixed disjoint balls about those off-circle
critical points missing $E$, the closed tube and the
fixed sites. In them the field varies little in $C^1$
under the motions, including the new terms by (13).
By shrinking the balls we have injectivity, by comparison
with the original central derivatives. On the remaining
compact region outside the tube and away from the moved
poles of the fixed groups, the moved original field has
a fixed positive lower norm bound. This also holds close
to those poles by uniform dominance there.

#pagebreak()
= The small balls

Fix a sufficiently small constant $c_4<=1/8$, if needed
so the new balls of radii $c_4 delta_i$ avoid the tube and
the fixed critical point balls. Outside them the entire
new field has norm at most $c_4^(-2) epsilon$, by (13).
This gives the required exclusion on the rest of the
region just considered.

Inside a new ball let $G$ be the field, in the convention
$F=-grad V$, with this site's own term omitted. The other
new terms have norm at most $C epsilon$ and derivative
at most $C epsilon/delta_i$. Indeed their distances
are at least a fixed fraction of both $delta_i$ and their
own separation parameters. Let $l$ be the smaller of one
and the nearest distance from the current point to an
original site in its moved position. By the lower bound
above and pole dominance,
$
       norm(G)>=c l^(-2), quad
       norm(D G)<=C (l^(-3)+epsilon/delta_i).
$
The equation for the displacement $v$ from the site is
$
    v= -op("sgn")(q_i) sqrt(abs(q_i))
                  frac(G,norm(G)^(3/2)).
$
The right side has norm at most $C sqrt(epsilon) delta_i$
and derivative norm at most
$C sqrt(epsilon) (delta_i+epsilon)$ by (13).
It gives a contraction into the ball, with a unique
nonzero fixed point. This root is regular, since solving
for $v$ used the diffeomorphism $v mapsto v/norm(v)^3$
off zero. The total additional cost outside the tube
is $O(n)$.

#pagebreak()
= Examples for the global hypotheses

Take the seven squares from page two with heights zero
and distinct radii in $[1,2]$. Use radius one and
alternating weights of modulus one for the first
square. The others have sufficiently small positive
multiples of their alternating weights, fixed once and
for all. Align the first six and rotate the seventh.
The formula for $Q_s$ in the square's
own axes is a nonzero multiple of $op("diag")(1,-1)$,
so any angle for this rotation other than a multiple
of a right angle suffices.

Choose $b$ as on pages four to six of #reson for the
first square. Its inverted array has nonzero total,
regular critical points off $K$ and nonzero field on
the inverted cylinder $1<=rho<=2$, $abs(z)<=1$, off
its sites. In particular every auxiliary site of the
other six squares maps to an ordinary point with
nonzero field. For sufficiently small fixed strengths
of those squares the transverse rank condition persists
everywhere on $K$, and the whole circle remains critical
by balance. In a fixed small tube the transverse argument
for the first square still excludes further critical
points. Elsewhere the argument on the preceding pages
applied just to that square and the other six shows
regularity near the added poles and the original isolated
critical points, with no further roots. That argument
outside the tube only used regularity off the circle,
a nonzero total and smallness of (13).

Now fix these seven squares as the original data. For
instance take $E$ to contain small closed neighborhoods
of all their sites while missing $K$ and all the finitely
many other critical points. Even arbitrarily close new
sites are permitted. With inverse polynomial physical
site separations a sufficiently high inverse power for
the total absolute strength of the additions is enough
for the first row of the theorem. Concentric coplanar
new auxiliary positions also give its polynomial version.

#pagebreak()
= Why the exterior needs a separate argument

With only the tube hypotheses, the complement of the
tube can carry any finite regular collection from an
arbitrary array of new charges. Fix an ordinary point
of nonzero field away from the tube and the original
sites. At this point place a translated copy of any
given finite array with positions scaled by $r$ and
all charges multiplied by $r$. In its own coordinates
the new field is the given one multiplied by $1/r$.
The original field times $r$ tends to zero in $C^1$
on compact sets there. Thus every point of the regular
collection persists separately as a regular zero.
The new sites can lie in a compact $E$ of the type used
above, even with all the additions together smaller than
any prescribed positive total strength. The parameter
$r$ can be taken after fixing the entire input and
the desired size bound.

In particular we may insert an array attaining the
unrestricted maximum for its number of sites by
#anchors. This uses the checked regular attainment
statement linked there. Consequently even a bound for
the whole exterior when $epsilon<=exp(-n^C)$, if it
used only that smallness and the fixed positive distance
from the circle, would have to handle the original
unrestricted count up to a fixed shift in the number
of sites.

Condition (13) prevents this insertion in general.
It has no role in the tube, where all motions and all
new strengths are allowed jointly at the stated sizes.
