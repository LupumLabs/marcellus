#set document(title: "Coulomb crossings on smooth interpolating curves")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Coulomb crossings on smooth curves

Write $X=(x,y,z)$ and normalize the field of $N$ sites by
$
  F(X)=1/N sum_i q_i (X-p_i)/norm(X-p_i)^3 .
$
All sites below are rational points of the unit sphere, separated by
at least $c/sqrt(N)$ for an absolute $c>0$. These are paper results.
Fix $d>=5$ and set $k=ceil(log_2 (d-1))$.

*Spatial theorem.* There exist $N=8k+2$ sites with all $q_i=1$ and
all physical equilibria regular. There is one equilibrium $E$ close
to the origin. Arbitrarily close to $E$, inside any prescribed
neighborhood, one can find a real graph arc on a smooth projective
complete intersection of two degree-$d$ surfaces with exactly
$
 H=binom(d+1,3)
$
zeros of $F_y$ and exactly the same zeros of $F_z$. Both restrictions
have simple zeros. The third component $F_x$ is nowhere zero on
the arc and can be made uniformly as small as desired. On a fixed
ball about $E$ both $D F$ and $D_(y,z)(F_y,F_z)$ have least singular
value bounded below by an absolute positive constant.

*Planar theorem.* With $N=4(k+1)$ sites of charges $plus.minus 1$ there is
a graph arc in $z=0$ on a smooth projective plane curve of degree $d$
with exactly
$
 H=binom(d,2)
$
zeros of the full field. The component $F_z$ has simple zeros there.
These are isolated relative to the test arc. Every one lies on a
smooth spatial arc of equilibria where $D F$ has rank two.

In each theorem the $H$ points permit arbitrary polynomial interpolation
of degree at most $d-2$ in the space of the test curve, respectively
three and two variables. No nonzero polynomial of that degree vanishes
at all the points. The curves have real equations and are smooth even
over $CC$. Both graph projections onto $x$ are unramified on the selected
arcs. The signed example has singular ambient equilibria.

#pagebreak()
= Interpolating near a graph

We first give the local construction used for both results. Write
$X=(x,u)$ in dimension $r+1$ with $r=1$ or $2$. Take a real analytic
map $G(x,u) in RR^r$ and a real analytic graph $gamma(x)=(x,g(x))$
on an open interval with
$
  G(gamma(x))=0, quad det D_u G(gamma(x)) != 0 .
$
Suppose the monomials of total degree at most $m=d-2$ restrict to
independent functions on the graph. Their number is
$H=binom(m+r+1,r+1)$.

By #link("https://arxiv.org/pdf/1301.6598#page=1")[Bostan and Dumas,
Theorem 1] their Wronskian is nonzero on a dense open subset of
the interval. Equivalently, at such a center the first $H$ Taylor
coefficients identify the polynomial. This also follows by taking
a basis of distinct initial orders and using their Vandermonde, as
on page two of #raw("maxwell-pencil.typ").

Translate $x$ to put the chosen center at zero. Take a vector $v$ such
that every entry of $D_u G(gamma(0)) v$ is nonzero. We construct
$r$ real polynomials, written as a vector
$
  P^(0)(x,u)=u-g(0)-x g'(0)-x^2 S(x,u),
$
of degrees at most $d$ with
$
  D_u P^(0)(gamma(0))=I, quad
  P^(0)(gamma(x))=v x^H + O(x^(H+1)).
$
Indeed choose the components of $S$ of degree at most $m$ matching
through order $H-1$ on the graph the removable quotient
$
  frac(g(x)-g(0)-x g'(0)-v x^H,x^2).
$
The implicit graph for $P^0=0$ consequently agrees with $g$ through
order $H-1$. This follows by integrating $D_u P^0$ along the segment
between the graphs, whose average matrix tends to the identity.

#pagebreak()
= Separating the crossings

For $0<=j<H$, choose degree at most $m$ polynomials $R_j$ with
$R_(j)(gamma(x))=x^j+O(x^H)$. Fix distinct $t_1,...,t_H in (-1,1)$.
For small $lambda>0$ prescribe
$
  X_i=gamma(lambda t_i).
$
The matrix with entries $lambda^(-j) R_(j)(X_i)$ tends to the
Vandermonde $(t_i^j)$. This proves the asserted interpolation property.
In particular we can choose vectors $b_j$ uniquely so that
$
  P^lambda=P^0-sum_(j=0)^(H-1) lambda^(H-j) b_j R_j
$
vanishes at every $X_i$. The right sides of the scaled interpolation
problem are $lambda^(-H) P^(0)(X_i)$ and tend to $v t_i^H$. Thus $b_j$
stay bounded and converge. The polynomials converge in coefficients
to $P^0$ and
$
  lambda^(-H) P^(lambda)(gamma(lambda t))
  -> v product_(i=1)^H (t-t_i)
$
in $C^1[-1,1]$, by the Taylor expansions and uniqueness of interpolation.

The implicit graphs $u=g^(lambda)(x)$ for $P^lambda=0$ exist on a
common neighborhood of zero for small $lambda$ and converge with
all fixed orders of derivatives by the implicit function theorem with
coefficients as parameters. They pass through all $X_i$ by uniqueness.
Average the matrices $D_u G,D_u P^lambda$ along segments between the
two graphs at $x=lambda t$, calling the averages $A,B$. Then
$
  G(lambda t,g^(lambda)(lambda t))
   = - A B^(-1) P^(lambda)(gamma(lambda t)).
$
The averages converge in $C^1$ in $t$ to $D_u G(gamma(0)),I$.
After division by $lambda^H$ every component therefore converges
to a nonzero constant times the displayed product. Uniform convergence
off the simple roots and derivative control near them give exactly the
prescribed simple crossings on $abs(x)<=lambda$. Their derivative signs
alternate in each component.

#pagebreak()
= Smoothness of the projective curves

We may perturb the equations slightly while retaining all the $X_i$.
The local conclusions persist. Indeed the graphs and the tested
functions vary in $C^1$ and each designated zero stays fixed. We now
show that smoothness everywhere over $CC$ can be imposed in this step.

Use the space of degree-$d$ homogeneous forms vanishing at the
designated projective points in $PP^(r+1)$. The degree-$m$ homogeneous
forms have a Lagrange basis $L_i$ at these points by the interpolation
property, using affine representatives. For a point $Y$ outside the
list choose $L_(i)(Y)!=0$, possible since the entire basis has no common
zero. Multiply by a linear form vanishing at $X_i$ and nonzero at $Y$.
The resulting degree-$(d-1)$ form vanishes on the list. Multiplying
again by arbitrary linear forms allows all values and first derivatives
at $Y$ in a local chart. At $Y=X_i$, products of $L_i$, a linear form
vanishing at $Y$ and one nonzero there allow every gradient.

For a tuple of $r$ forms to have a singular common zero outside the
list, at some $Y$ the $r$ values must vanish and some projective linear
combination of the gradients must vanish. Fixing $Y$ and the combination
imposes $r+(r+1)$ independent linear conditions. Varying them adds only
$(r+1)+(r-1)$ dimensions. At a listed point the gradient conditions
alone cost $r+1$, with just $r-1$ parameters for the combination.
Thus bad tuples lie in a proper algebraic subset. Equivalently, solve
the linear conditions on finitely many minor charts. Each rational
parametrization has fewer parameters than coefficients, hence an
algebraic relation. Real tuples are Zariski dense since the linear
system is defined over the reals. We can make the required perturbation.

The result is a smooth complete intersection. Its degree is $d^r$ and
its arithmetic genus is $1+(r d-r-2)d^r/2$. Indeed in high degrees $n$
the Hilbert function is the $r$-fold difference with step $d$ of
$binom(n+r+1,r+1)$. For two equations they have no common factor by
smoothness, so every relation is a multiple of their basic two-term
relation. Expanding gives the stated degree and genus.

#pagebreak()
= Independence by continuing around poles

In both examples we start with sites moving analytically with a
parameter $epsilon$ near zero. For a branch $u=g_(epsilon)(x)$ as on
page two we arrange $g_0=0$. Write
$
  partial_epsilon g_(epsilon)(x) bar.v_(epsilon=0)
    = frac((A_(1)(x),...,A_(r)(x)),Lambda(x)).
$
Here $Lambda(0)!=0$. The functions are analytic germs built from
rational functions and square roots of
$
 Q_(j)(x)=1-2a_j x+x^2, quad -1<a_j<1,
$
using the positive values at zero. Take all $a_j$ distinct. The
quadratics have simple nonreal roots, no two shared. A loop from
zero around one root and back reverses just the corresponding
square root. The loops avoid all roots and poles.

Suppose the continuations of $(Lambda,A_1,...,A_r)$ back to $x=0$
include an invertible linear image of
$
   (1,s_1,...,s_r), quad s_j in S_j,
   quad abs(S_j)>=m+1
$
for finite sets $S_j$, with all choices independent. Then the monomials
of degree at most $m$ on the derivative graph are independent. Indeed
a relation would yield, by clearing $Lambda^m$, a homogeneous polynomial
of degree $m$ in $(Lambda,A_1,...,A_r)$ with polynomial coefficients in
$x$. Divide out their common power of $x$ at zero. Continuing this
identity around the loops and evaluating at zero gives a nonzero
homogeneous polynomial vanishing on the transformed grid. Undo the
linear map and dehomogenize. Successive univariate interpolation rules
this out. The continued denominators may vanish on some sheets since
we use the cleared identity throughout.

Independence persists on the actual graph for all sufficiently small
nonzero $epsilon$. Indeed the monomials on $(x,frac(g_(epsilon)(x),epsilon))$
converge to the derivative-graph monomials. Independence is witnessed
by evaluations at $H$ points in any common interval, since otherwise
the evaluation vectors would fail to span. Rescaling the transverse
coordinates preserves independence. This argument also makes the
condition open under further small perturbations of the sites.

#pagebreak()
= Positive units on the sphere

Use the two poles $(plus.minus 1,0,0)$ and $2k$ quartets with heights
$a_j$ along the $x$-axis, in two groups of $k$. In the first group take
$a_j in (3/4,9/10)$ and in the second their negatives. Put
$r_j=sqrt(1-a_j^2)$. Each quartet has transverse positions
$
  r_j (cos theta,sin theta), quad
  theta=theta_j+l pi/2, quad 0<=l<4 .
$
All strengths are one. Put the $k$ positive parameters $(a_j,theta_j)$
in the rectangle with the indicated height range and
$pi/6<theta_j<pi/3$, on a grid of $ceil(sqrt(k))$ rows and columns,
using $k$ entries. Reflect for the other group. The chart and its inverse
are uniformly Lipschitz there, and the rotated rectangles and poles
are separated. This gives separation at least $c/sqrt(N)$.

Perturb the positive heights slightly, retaining the reflected choice,
so that they are distinct and the $2^k$ signed sums of
$w_j=4-6r_j^2=6a_j^2-2$ within either group are distinct. Only finitely
many nontrivial polynomial equalities are excluded. We preserve
separation with a smaller absolute constant.

== The derivative on the axis

For now omit the normalization $1/N$. Set $u=(y,z)$,
$G=(F_y,F_z)$ in this convention. The unperturbed graph is $u=0$.
Along it direct differentiation gives $D_u G=Lambda I$ with
$
  Lambda = (1-x)^(-3)+(1+x)^(-3)
      +sum_j (4-6r_j^2/Q_j) Q_j^(-3/2).
$
Indeed the derivative for a unit charge at distance $R$ in unit
direction $v$ is $(I-3v v^top)/R^3$. The transverse second moments
in one quartet sum to $2 r_j^2 I$. Mixed axial terms cancel and the
trace is zero. At zero the field vanishes by the matched heights and
the normalized derivative is
$frac(Lambda(0),N) op("diag")(-2,1,1)$, with $Lambda(0)/N>=1/4$.

#pagebreak()
= Moving the positive units

In each quartet move two members with angles differing by $pi/2$
at constant angular velocities on their latitude circle. Their
transverse velocities can sum to any prescribed vector since the
two tangents are independent. Prescribe $w_j e_s$ for a quartet
in group $s=1,2$, where $e_s$ denotes a transverse coordinate unit
vector. The squared distances on the axis are unchanged. The first
variation of the unnormalized $G$ there is $-(A_1,A_2)$ with
$
  A_s = sum_(j " in group " s) w_j Q_j^(-3/2).
$
Implicit differentiation now gives the derivative graph on page five.
At $x=0$ the continuations give
$
 (Lambda,A_1,A_2)=(2+s_1+s_2,s_1,s_2),
$
where the two signed sums vary independently. This is an invertible
linear image of the required grid since $2^k>=d-1=m+1$.

Return to the normalized field. On a fixed small ball about zero all
its derivatives of each fixed order are bounded by constants depending
only on the order. Indeed each summand is uniformly away from its
pole. Hence on a smaller absolute ball the least singular values
of $D F$ and $D_u G$ stay above an absolute positive constant, also
for sufficiently small motions. Choose a small nonzero motion as on
page five. A regular equilibrium $E$ persists near the origin, as does
the analytic graph on a common interval about its axial coordinate.
Both persist through sufficiently small further perturbations.

== Global regularity and rational sites

We recall the six-site argument from #raw("maxwell-equal.typ").
Perturb six sites slightly on the sphere so that no four of these six
are coplanar. Vary them freely in small spherical neighborhoods keeping
this property. At any off-site $X$, the image of the derivative with
respect to one active site $p$ is a plane normal to
$
  p - frac(3(1-p dot X),2 norm(p-X)^2) (p-X).
$
This follows by applying the inverse $I-(3/2)v v^top$ of $I-3v v^top$
to the site normal $p$.

#pagebreak()
= Choosing the positive test arc

These six image planes span space. Otherwise all normals are parallel
to a fixed $b!=0$. If $X,b$ are independent, every active site must
be in their span by the formula on page seven. At $X=0$ each normal
is parallel to its site. In the remaining case $X!=0$ and $b$ is
parallel to $X$. Except for at most two active sites parallel to $X$,
the coefficient of $p$ in the normal must vanish, giving
$p dot X=2 norm(X)^2-1$. Each possibility contradicts the choice
of the six sites.

Thus the zero incidence is a smooth manifold of dimension twelve.
Its projection onto the twelve site parameters has singular derivative
exactly at a spatially singular root, by taking the kernel of that
projection. #link("https://math.berkeley.edu/~jchaidez/materials/reu/lee_smooth_manifolds.pdf#page=147")[Sard's theorem]
gives arbitrarily small perturbations with all roots regular.
This is open here. Positive weights put the zeros in the convex hull
by the field equation, and a neighborhood of each pole is uniformly
excluded by separation and dominance of its own term. Compactness
and continuity therefore exclude new singular roots near a regular
configuration. Approximate on the sphere by rational sites using
stereographic coordinates. All chosen open conditions persist.

== Testing near a true equilibrium

Fix this final configuration. The branch $G=0$ near $E$ has the
independence from page five. Choose a center on it arbitrarily near
$E$ with nonzero Wronskian and different from $E$. There $F_x!=0$
by local uniqueness of the equilibrium. Work in a small neighborhood
where $F_x$ keeps its sign and is as small as desired, by continuity
at $E$. Pages two through four construct the stated arc.

The lower singular value bounds concern the ambient derivatives and
the transverse block for the original field. They give no positive
lower bound for the slopes at the polynomial test crossings. Indeed
on page three the tested derivatives in $x$ are of order
$lambda^(H-1)$ for fixed center and fixed nodes, before the final
arbitrarily small perturbation.

One can also keep the test graphs regular in a complex neighborhood.
For a fixed center, the coefficients on page three converge and the
limiting transverse matrix is invertible. The holomorphic implicit
function theorem gives a common disk about that center for sufficiently
small $lambda$, also allowing sufficiently small final perturbations.
Its radius can depend on the center and $d$. In particular it can
exceed any prescribed multiple of the length of the real test interval,
by shrinking that interval.

#pagebreak()
= Opposite mirror pairs

For the planar example take $k+1$ quartets, indexed from $0$ to $k$,
$
  p=(a_j,sigma b_j,tau c_j), quad q=sigma tau, quad
  sigma,tau in {1,-1},
$
where $0<a_j<1/2$, $(b_j,c_j)=r_j (cos theta_j,sin theta_j)$,
$r_j=sqrt(1-a_j^2)$ and $pi/6<theta_j<pi/3$. The grid choice on
page six in this new rectangle gives the same separation scale.
Perturb the parameters slightly to make all $a_j$ distinct and all
$2^k$ signed sums of $w_j=-12 b_j c_j$ for $1<=j<=k$ distinct,
since each of these weights can vary on an interval independently.

Omit the normalization temporarily. The potential is odd in $z$.
On $z=0$, both $F_x,F_y$ vanish identically and the test is
$
 G(x,y)=F_(z)(x,y,0)
  =-2 sum_j c_j ((Q_j+y^2-2b_j y)^(-3/2)
    -(Q_j+y^2+2b_j y)^(-3/2)).
$
Initially $G(x,0)=0$ and
$
 Lambda(x)=partial_y G(x,0)=sum_(j=0)^k w_j Q_(j)(x)^(-5/2).
$
For $1<=j<=k$ rotate the two members with $sigma=1$ by replacing
$theta_j$ by $theta_j-6 c_j epsilon$ in their coordinates. Keep their
reflection in $z=0$. The other sites stay fixed. The derivative of
$G(x,0)$ in this motion is $-A$ for
$
  A=sum_(j=1)^k w_j Q_j^(-3/2).
$
Indeed the change of the positive $z$ coordinate per unit parameter
is $-6 b_j c_j$ and the distance to the axis is fixed.

At zero, changing just the square-root signs for $1<=j<=k$ gives
$(Lambda,A)=(w_0+s,s)$ for every signed sum $s$. Since $w_0!=0$ this
is the grid required on page five. Take a sufficiently small nonzero
motion. We can again approximate by rational sphere points, choosing
one representative of each opposite pair and reflecting it to retain
the exact symmetry.

#pagebreak()
= Which zeros are isolated?

Return to normalized fields. The planar branch $G=0$ is a graph
$y=g(x)$ on an interval about zero, with $abs(partial_y G)$ bounded
below by an absolute constant. This holds initially by the bounds on
$b_j,c_j$, then on a small neighborhood by the uniform derivative
bounds and small perturbations. On the plane the derivative matrix is
$
 D F = mat(
    0,0,G_x;
    0,0,G_y;
    G_x,G_y,0
  ).
$
Indeed the field is a gradient up to sign, its first two components
vanish on the plane and the third is even in $z$. The two nonzero
singular values are $norm(nabla G)$. Locally $F_y=0$ forces $z=0$
since $partial_z F_y=G_y!=0$ there. Consequently every point of the
branch belongs to a smooth equilibrium arc and has rank two.
Applying the interpolation construction in the plane gives the claimed
$H$ simple zeros of $G$ on the test arc.

== Consequences for counting

For both examples put $D=d^r$, the degree of the test curve.
The count is of order $D^(1+1/r)$ with $N=O(log D)$, already on
a single arc with no critical point of the projection. It has the
order of the arithmetic genus. A bound linear in $D$ times a polynomial
in $N$ fails for either of the tests used here. For $r=2$ even a
fixed saving in the exponent $3/2$ would fail. This matters when
trying to pass two low-degree equations through a sample in space.
The interpolation dimension grows cubically in their degree, and
two field components alone can use that entire order of growth.
#raw("maxwell-pencil.typ") gives upper bounds in the opposite direction.

A remaining route is to count the third component on the *actual*
branch of the first two equations. The determinant of the field
derivative measures its directional derivative along their cross
product of gradients. The examples separate the two obstacles. For
the positive system that determinant stays away from zero locally.
For the signed system it vanishes on the whole equilibrium branch.
Controlling isolated crossings when this determinant is small and
changes sign remains open.

#pagebreak()
= Polynomial tests on the genuine branch

There is also an obstruction with no polynomial replacement of the
branch. In the positive example keep the actual graph $gamma$ through
the center selected on page eight. Use the local $x$ coordinate on
page two, centered at zero. A polynomial $P$ of degree at most $d-2$
can have order $H-1$ there on $gamma$. Take $P=R_(H-1)$ from page three.
One can instead obtain $H-1$ simple real zeros on an arbitrarily short
interval. For distinct $s_i in (-1,1)$ write
$
  product_(i=1)^(H-1) (t-s_i)=sum_(j=0)^(H-1) c_j t^j,
  quad P_lambda=sum_(j=0)^(H-1) c_j lambda^(H-1-j) R_j .
$
Then $lambda^(-(H-1)) P_(lambda)(gamma(lambda t))$ converges in
$C^1[-1,1]$ to the product. The field projection in the polynomial
direction $(P_lambda,1,0)$ has the same zeros since on this graph
it equals $P_lambda F_x$, with $F_x$ nonzero nearby. This direction
never vanishes. Scaling its first entry by a small nonzero constant
even makes it uniformly close to a constant on any fixed compact set.

These projected zeros do not solve the three original equations.
At each of them the three projection directions consisting of this
direction and the two retained coordinate directions are dependent.
For a direction with everywhere nonzero first component, the projection
on the graph would have exactly the zeros of $F_x$. Any intrinsic
oscillation estimate used for counting must respect this distinction.

The examples concern the chosen arcs. They give no bound on
ramification elsewhere on the algebraic test curves. They also leave
open estimates exploiting restrictions on the equations of a
particular interpolation procedure beyond their degrees.
