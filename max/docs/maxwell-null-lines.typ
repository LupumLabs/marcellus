#set document(title: "A quantitative alternative for a harmonic function and its gradient square")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.9pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let ng = link("maxwell-null-gradient.typ")[homogeneous estimate]
#let hl = link("maxwell-harmonic-levels.typ")[harmonic projection argument]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let grad = math.nabla
#let Lap = math.op("Δ")
#let ii = math.upright("i")
#let Re = math.op("Re")
#let card = math.op("card")

= Detecting a null line

Let $f$ be holomorphic on a complex ball in
three dimensions and harmonic in the sense
$
                       Lap f=sum_i partial_i^2 f=0 .
$
We study approximate common zeros of
$
                 f, quad J=grad f dot grad f ,
$
with the complex bilinear product in both
equations. A hypersurface of exact common
zeros suggests the presence of straight lines
with null directions in the zero set of $f$.

We give a quantitative version. Unless $f$
is small on a short null line segment, near
the center we can project the two equations
to a finite system over a disk. The bounds
on its degree and negative log clearance
are polynomial in the cost of the line test.
This works also near multiple roots, for
complex coefficients and with no prescribed
leading mode. In fact a cubic bound suffices
for the local degree.

The new step uses harmonicity on a cluster of
roots over two transverse variables. Each close
pair forces a small bilinear square of a normal
to one of the sheets. First control these
normal squares in mean, using short almost
straight paths. Then sum the resulting bound
over pairs. This gives a lower estimate on a
product of gradient squares somewhere in the
base. The estimates and sign consequence here
are paper results.

#pagebreak()
= The line test

Use the Hermitian norm unless indicated.
There exist absolute constants $b,C,K_0>=1$.
Let $K>=K_0$ and assume $abs(f)<=1$ on the
open ball of radius four about zero.
Assume for every $norm(Y)<=1$ and every
$v in CC^3$ with $v dot v=0$, $norm(v)=1$,
$
                 max_(abs(t)<=K^(-b)) abs(f(Y+t v))
                                      >=exp(-K) .             quad (1)
$
Put $W=C K^3$. Use a harmonic polynomial $P$
of degree at most $K^6$ approximating $f$
and its first derivatives to $exp(-K^5)$
on the ball of radius two. Such a polynomial
exists by homogeneous Taylor truncation,
using Cauchy's estimates on the ball of
radius three. Each homogeneous part is
harmonic. A sufficiently small perturbation
of its constant term is allowed.

*Theorem.* For some such $P$ there
are invertible linear coordinates $(x,y,t)$
and positive radii $r,s$ so that
$
       K^(-C)<=r,s<=1, quad
       cal(F)=(P,grad P dot grad P)
$
satisfies
$
   norm(cal(F))_infinity>=exp(-W log K)                      quad (2)
$
on the transverse boundary of
$
            abs(x)<r, quad abs(y)<s, quad abs(t)<=4 ,
$
that is, on the closure with equality at
one or both transverse radii. The gradient
is taken in the original coordinates.
The choice of $P$ includes the perturbation,
which will only ensure a generic fiber.

#pagebreak()
= The degree

For each $abs(t)<=4$ in these coordinates
the map $cal(F)$ from the transverse bidisk
is finite proper over the open target bidisk
of radius
$
                       exp(-2 W log K) .                    quad (3)
$
Its degree there is independent of $t$ and
at most $W$, allowing zero. Both linear maps
between $Y$ and $(x/r,y/s,t)$ have operator
norm at most $K^C$, and the closed polydisk
of radius three in the latter coordinates
lies inside $norm(Y)<=1$.

The theorem applies also to the analytic pair
$(f,J)$ with the same degree over the
bidisk in (3), by (2) and homotopy. We give
the algebraic model itself for use in the #dp.

We first record the projection step we will
use twice. Suppose a function of modulus at most one
on a unit ball in $CC^l$, $l=2$ or $3$, has
a point $p$ of norm at most $1/128$ where
its modulus is at least $e^(-T)$, $T>=2$.
Here and on the next two pages assume the
function is holomorphic and denote it by $A$.

Choose unitary coordinates with
$p=(p_1,0)$ and write the variables as
$(x,w)$ with scalar $x$. There are choices of
$
    1/64<=r<=1/32, quad norm(a)<=1/16, quad h=c/T
$
for an absolute $c>0$, with the properties
on the next page. If $p=0$ there is no
restriction on the initial unitary change.

#pagebreak()
= Choosing a transverse circle

The properties are
$
 abs(A(p_1,a p_1))>=exp(-C T),                               quad (4) \
 abs(A(x,w))>=exp(-C T log T) quad "for" \
                  abs(x)=r, quad norm(w-a x)<=2 h .          quad (5)
$
We can take every point in (5) at distance
at least $h$ from all zeros of $A$. The
number of zeros of $x mapsto A(x,a x)$
inside the circle, with multiplicities,
is at most $C T$ by Jensen using (4) and a
disk of radius $1/2$ centered at $p_1$.

This is the argument on pages six through
eight of the #hl. We detail the dimension
dependence. The mass of the real Laplacian
of $log abs(A)$ inside the ball of radius
$1/4$ is at most $C T$ by testing on a
cutoff and using the submean inequality
at $p$. In each radius $h/2$ ball at a zero
inside the ball of radius $1/8$ this mass
is at least $c' h^(2l-2)$. Indeed the
spherical mean of the logarithm increases
at least as fast as log radius, by Jensen
on almost all complex lines through that
zero. Use the radial derivative formula as
on page seven of the #hl in real dimension
$2l$.

Thus $C T h^(-2l+2)$ balls of radius $h$
cover these zeros, by packing. On the
circles $(x,a x)$ the parameters are the
Lipschitz image
$
                    (x,w) mapsto (abs(x),w/x) .
$
Each covering ball enlarged by a factor of
six therefore excludes a volume at most
$C h^(2l-1)$ of parameters.

#pagebreak()
= Two ways to choose a point

Take $c$ sufficiently small so that at most
a quarter of the choices are excluded. By
the submean inequality in $a$ centered at
zero, (4) excludes at most a further quarter
with $C=4$. The claimed distance follows.
On the complex line from $p$ to any point
in (5), factor out at most $C T$ Blaschke
factors on a disk of radius between $1/4$
and $1/3$ about $p$, using Jensen. Each
factor there has modulus at least $c' h$
at the point in (5). The zero-free part
has modulus at least $e^(-C T)$ there by
Harnack. This proves (5), also directly
if the point is $p$.

For the first use take a Taylor truncation
$P_0$ with error at most $exp(-2 K^5)$
as on page two. We can take degree at most
$floor(K^6)$ by the geometric convergence.
All fixed derivatives through order three
of $P_0$ on the unit ball have an absolute
upper bound. Use $A=P_0/2$.
Condition (1) at the origin provides $p$
with $T=2K$, once $b>=1$.

Make the unitary change and the shear of
(4), (5) to use coordinates $(x,w)$ with
$w=0$ on that selected line. The matrix
$L$ taking these coordinates to $Y$ and
its inverse have norms at most two.
Write
$
                         P=P_0-tau
$
for a constant $abs(tau)<=exp(-3 K^5)$.
By (4), (5) the perturbed polynomial still
has their bounds with enlarged constants.
The second point selection later will be in
the two-dimensional $w$ base.

#pagebreak()
= The first projection

On the cylinder $abs(x)<r$, $norm(w)<h$,
write the roots of $P$ in $x$ with
multiplicity as
$
                lambda_1,...,lambda_m, quad m<=C K .         quad (6)
$
The number is independent of $w$ by (5)
and is bounded at $w=0$ by Jensen. If it
is zero then $abs(P)>=exp(-C K log K)$
throughout by the minimum principle on
the disks. In this case take any transverse
second coordinate in $w$ of radius $h/10$
and the remaining coordinate $h t/10$.
This proves the theorem. Assume $m>=1$.

The polynomial has positive degree in $x$
and we can choose $tau$ so that its leading
coefficient and discriminant in $x$ are
nonzero as polynomials in $w$. Indeed fix
any $w$ of full degree and avoid the finitely
many critical values there. This choice
does not affect (6). The product $D$ of
these two polynomials has degree at most
$C K^12$ by the determinant formula.

Set
$
                 B(w)=product_(i=1)^m J_P (lambda_i,w),
            quad J_P=grad P dot grad P .                    quad (7)
$
For brevity functions on the cylinder use
the new arguments while all gradients use
the original ones. By the contour integral
and Newton identities on page four of the
#hl, $B$ is holomorphic. It is bounded by
$exp(C K)$. The main work will be to prove
$
     max_(norm(w)<=h/512) abs(B(w))>=exp(-C K^3).            quad (8)
$

#pagebreak()
= A regular base ball

There is an open Euclidean ball $B_0$ in
$norm(w)<h/512$ of radius $R>=K^(-C_1)$
where $D$ never vanishes. Here and below
$C_1,C_2,...$ denote absolute constants.
For example take a centered closed cube
of side $h/4096$ in the four real coordinates.
At a maximum of $abs(D)$ there, rotate by a
unit scalar to make that value real positive.
The real part of the rotated polynomial has
first derivatives bounded by this maximum
times $C K^24/h$ on the cube, by Markov's
inequality on coordinate intervals. It is
therefore positive on a ball of the indicated
size inside the cube, also if the maximum is
on the boundary. No lower bound on the
coefficients is needed.

On $B_0$ the roots in (6) are single-valued
holomorphic functions, by simplicity, the
boundary condition and simple connectivity.
We write $a B_0$ for the concentric ball
of radius $a R$ when $a$ is a positive real
number. Throughout $3 B_0/4$ the roots and
their first three derivatives are bounded
by $K^C$ by Cauchy's estimates.

For $g=lambda_i-lambda_j$ with $i!=j$ we
shall also use on $B_0/2$
$
             norm(grad_w g)<=K^C abs(g)^(1/2) .             quad (9)
$
Indeed $0<abs(g)<1$ on $B_0$. Apply the
interior derivative bound to the positive
harmonic function $log(1/abs(g))$ on complex
coordinate disks. This bounds the logarithmic
derivatives of $g$ by $K^C log(1/abs(g))$.
Now use $t log(1/t)<=C sqrt(t)$ on $(0,1)$.

#pagebreak()
= The unit in the factorization

Put
$
         S_i=x-lambda_i (w), quad P=U product_i S_i
$
in the cylinder with base $B_0$. The
quotient is a holomorphic unit there by
division on the simple graphs. On
$abs(x)=r$ each factor has modulus between
$c/K$ and one. For the lower bound recall
the distance assertion of (5) for $P_0$.
Inside the circle all its roots have distance
at least $c/K$ from that circle, uniformly
on the base. On a collar of a smaller such
width the proof of (5) by Blaschke factors
still applies, since the distance to the
zeros is at least half the stated one and
the arguments stay in the same inner ball.
Thus $P$ is nonvanishing on this collar too.

Consequently $abs(log abs(U))<=C K log K$
on the circle by (5) and (6), hence also
inside. At each root over $B_0/2$,
$
              norm(frac(grad U,U))<=K^C                            quad (10)
$
by the interior derivative estimate for the
real harmonic log modulus and holomorphy.
Here we used a ball of inverse polynomial
radius available by the collar and page
seven.

Define the normals and their squares
$
       m_i=grad S_i=(L^(-1))^top (1,-grad_w lambda_i),
          quad a_i=m_i dot m_i .                            quad (11)
$
They are independent of $x$, and
$1/2<=norm(m_i)<=K^C$ on the smaller base.
The lower bound follows from the first entry
in the transformed coordinates. By (9),
$
           norm(m_i-m_j)<=K^C abs(lambda_i-lambda_j)^(1/2).   quad (12)
$

#pagebreak()
= Using the Laplacian

At $x=lambda_i (w)$ apply the Laplacian to
the factorization on page eight and divide
by the product of the nonvanishing factors.
Since $Lap P=0$, we get
$
 2 sum_(j!=i) frac(m_i dot m_j,lambda_i-lambda_j)
               =-Lap S_i-2 m_i dot frac(grad U,U) .          quad (13)
$
Here all differentiations are in the $Y$
coordinates. The right side has modulus at
most $K^C$ on $B_0/2$ by (10) and the
root derivative bounds.

We claim for *every* ordered pair $i!=j$
at every point of $B_0/2$ that
$
             abs(a_i)<=K^C abs(lambda_i-lambda_j)^(1/4).     quad (14)
$
For a closest pair one can compare with
the cut in the #ng. We need control at
each root individually for the sum of
logarithms. We will use cancellation before
dividing by any normal square.

Fix $i,j$ and put $delta=abs(lambda_i-lambda_j)$.
Write
$
 u=(lambda_i-lambda_j)/delta , quad
                  t_k=Re(overline(u) lambda_k) .
$
Then $t_i-t_j=delta$. On all the roots form
a graph with an edge at distance at most
$sqrt(delta)$. Let $I$ be the connected
component containing $i$, thus also $j$.
Its diameter is at most $m sqrt(delta)$.
All distances from it to the other components
are greater than $sqrt(delta)$.

#pagebreak()
= A cut in one cluster

Between $t_j$ and $t_i$ take a cut with
distance at least $delta/(4m)$ from every
$t_k$. This is possible by deleting intervals
of total length at most $delta/2$. Let $I_+$
and $I_-$ be the parts of $I$ above and
below the cut. Sum (13) over $k in I_+$.
The interactions internal to $I_+$ cancel
in pairs. The terms from outside $I$ cost
at most $K^C / sqrt(delta)$ in total.

For $k in I_+$ and $l in I_-$,
$
 abs(m_k dot m_l-a_i)<=K^C delta^(1/4)
$
by the cluster diameter and (12). Replacing
all such numerators by $a_i$ therefore costs
at most $K^C delta^(-3/4)$ in the sum, since
the denominators have modulus at least
$delta/(2m)$. This proves
$
 abs(a_i) abs(sum_(k in I_+, l in I_-)
                   frac(1,lambda_k-lambda_l))
                       <= K^C delta^(-3/4) .
$
But
$
 Re sum_(k in I_+, l in I_-) frac(u,lambda_k-lambda_l)
                                                >=1/delta .
$
Each term has positive real part and the
pair $i,j$ alone gives the right side.
This proves (14).

The cluster matters when an even closer pair
lies elsewhere. With this cut we never need
a reciprocal bound involving the least gap
among *all* roots. Also we did not need to
know whether any $a_i$ can vanish exactly
at the selected base point.

#pagebreak()
= A nearly null graph

For each root we claim
$
              max_(overline(B_0/16)) abs(a_i)>e^(-4 K) .    quad (15)
$
Assume the contrary. In this step drop the
index $i$ and put $e=L(1,0,0)$. Thus
$
 m dot e=1, quad D_e m=0, quad D_e a=0 .
$
On the cylinder above $B_0/32$ we have
$
      abs(a)<=e^(-4K), quad norm(grad a)<=K^C e^(-4K)
$
by Cauchy and independence of $x$. The
holomorphic vector field
$
                         T=m-a e
$
is tangent to the graph $S=0$, since
$m dot T=0$. Also
$
                  D_T T=frac(grad a,2)-(D_T a) e .          quad (16)
$
Indeed $D_m m$ is the Hessian of $S$
applied to $m$ and equals half the gradient
of $m dot m$. Consequently
$norm(D_T T)<=K^C e^(-4K)$.

At the point $Y_0$ over the center of $B_0$
on the graph, $m_0=m(Y_0)$ has norm at least
$1/2$. There is a null vector
$
            v_0=m_0-l e, quad abs(l)<=2 e^(-4K) .
$
Indeed solve
$a(Y_0)-2l+l^2 e dot e=0$ for the small root
by Rouché on the indicated circle, using
$norm(e)<=2$. In particular
$norm(T(Y_0)-v_0)<=6 e^(-4K)$.

#pagebreak()
= A short path

Take a holomorphic integral curve of $T$
from $Y_0$, in complex time $t$ with
$abs(t)<=K^(-C_2)$ for a sufficiently large
absolute $C_2$. To see the uniform size,
a closed ball about $Y_0$ of radius $K^(-C_3)$
lies over $B_0/32$ in the cylinder by the
collar on page eight. On this ball $T$ and
its first derivatives have polynomial bounds.
For $C_2$ large the integral operator
$
               Z mapsto Y_0+integral_0^t T(Z(t')) dif t'
$
on continuous maps into the ball, holomorphic
in the open disk, maps this space into itself
and contracts in supremum norm. Use straight
integration segments. Denote the solution
by $Z$.

Along the curve $S=0$, hence $P=0$.
Its second derivative is bounded in norm by
$K^C e^(-4K)$ by (16). Integrating twice and
using the initial velocity gives
$
                   norm(Z(t)-Y_0-t v_0)<=e^(-3K)
$
for large $K$. As $norm(v_0)>=1/3$, take
$b=C_2+2$ in (1). The entire segment there
with $Y=Y_0$ and $v=v_0/norm(v_0)$ is within
$e^(-3K)$ of points on this curve. All these
arguments are in the unit ball. By the
polynomial approximation and the derivative
bound, $abs(f)$ on the segment is less than
$e^(-K)$, a contradiction.

This proves (15). The choice of $b$ involves
only the fixed degree exponent and the fixed
powers used for the base and cylinder widths.
All earlier uses of (1) permitted any $b>=1$.

#pagebreak()
= The product lower bound

For each $i$, use (15) and the submean
inequality for $log abs(a_i)$ at a point
where (15) holds. A ball of radius $R/3$
about this point contains $B_0/8$ and lies
in $B_0/2$. The positive part of the log is
bounded there by $C log K$. It follows that
$
       "mean"_(B_0/8) log^+ frac(1,abs(a_i))<=C K .          quad (17)
$
In particular all these functions are
integrable, even if some $a_i$ have zeros.

At a point of $B_0/8$ where none vanish put
$A_i=log^+(1/abs(a_i))$. By (14),
$
             log frac(1,abs(lambda_i-lambda_j))
                              <=C log K+4 A_i .
$
At $x=lambda_i$,
$
             J_P=U^2 a_i product_(j!=i) (lambda_i-lambda_j)^2 .
$
Use the bound for $U$ on page eight and
sum the negative logarithms over $i$ to get
$
       -log abs(B(w))<=C m K log K+C m sum_i A_i .
$
By (6) and (17) the mean is at most $C K^3$.
This proves (8).

We used the line test only once for each
graph, at possibly different points. Using
the worst normal bound at each point for
all of the roots together could instead
give a further factor of $m$ in (8).

#pagebreak()
= The second projection

Apply (4), (5) in dimension two to
$
                    A(w')=exp(-C_4 K) B(h w')
$
with $C_4$ large enough for the upper bound
on page six. We can take $T=C_5 K^3$ by (8).
Thus in suitable unitary coordinates on
the base use
$
          w=h (y,a' y+h' t/4), quad
                 abs(y)<=s, quad abs(t)<=4 ,
$
where $s$ is the new radius between $1/64$
and $1/32$, $abs(a')<=1/16$ and $h'=c/T$.
This lies in the first base $norm(w)<h$.
The coordinate bounds on page three follow
from the sizes in the two constructions,
using $norm(L)<=2$ also at three times
the transverse radii. On $abs(y)=s$,
$
                     abs(B(w))>=exp(-C K^3 log K) .         quad (18)
$
At $t=0$ the product as a function of $y$
has at most $C K^3$ zeros in that circle
counted with multiplicities.

To transfer (18) use a variable target
$(b_1,b_2)$ in the product
$
       product_(P=b_1, abs(x)<r) (J_P-b_2) .                quad (19)
$
For fixed $w$ this is holomorphic and bounded
by $exp(C K)$ for $abs(b_1),abs(b_2)$ at most
$exp(-C_6 K log K)$ with $C_6$ large. Indeed
the first projection keeps the same root count
by its boundary lower bound, and the gradient
is bounded. Thus by Cauchy, (19) stays nonzero
on $abs(y)=s$ for target norm at most
$exp(-C_7 K^3 log K)$ with $C_7$ large enough.

#pagebreak()
= Degree and clearance

A target that small is therefore missed on
the second boundary, and on $abs(x)=r$ the
first equation alone suffices by (5).
This proves (2). The remaining degree argument
is as on page ten of the #hl. We include the
details for the changed coordinates.

Each fiber over (3) is compact in the open
transverse bidisk and so finite by analyticity.
Preimages there of compact subsets of (3)
are compact by the same boundary bound. By
conservation of number the degree is constant
on this target bidisk and independent of
$abs(t)<=4$. At $t=0$ take a generic target
in (3). We can assume it is regular for
the pair, and avoid values with any preimage
at $P_x=0$. Indeed the latter analytic set
in the plane has complex dimension at most
one by the positive root count and (5), so
its image has real volume zero.

Thus every preimage accounts for one simple
zero on a graph in (19), using the implicit
function theorem first for $P=b_1$, then
regularity of the pair. If several preimages
have the same $y$, the multiplicities add in
the product. The product zero count in $y$
is unchanged as the target varies to zero,
by page fourteen. The bound there gives
degree at most $C K^3$. If there are no
preimages the degree is zero. This proves
the theorem.

The two uses of the circle argument control
different losses. The first gives a base of
inverse polynomial size on which the normal
calculation works. The second uses the lower
bound from that calculation at just one point.

#pagebreak()
= A sign consequence

Let $n>=2$, $ell=log(n+2)$ and assume
$ell<=K<=n^A$, $A>=1$ fixed. Suppose the
hypotheses on $f$ and (1) hold. Let $G_i$
be at most $n$ polynomials of degree at most
$n^A$, bounded by $n^A$ on the unit ball.
Take $Y$ holomorphic in the interior of a
compact bordered Riemann surface with all
data continuous up to the boundary. Assume
$
 norm(Y)<=K^(-C_8), quad
     max(abs(f(Y)),abs(J(Y)))<=exp(-E), \
 v_i^2=G_i (Y)!=0, quad card {i:abs(v_i)^2<n^(-A)}<=3 , \
            E>0, quad K^3 ell=o(E).                        quad (20)
$
Take $C_8$ sufficiently large and absolute.
Use packets specifying one open half-plane
per root, with all boundary lines through zero
both at launch and at exit. For each input
packet a list of at most
$
                       exp(C_A sqrt(n) ell^(7/2))
$
packets at exit has combined harmonic
measure at least $exp(-C_A sqrt(n) ell^(5/2))$
from every interior launch meeting the input
packet, for large $n$. The list is common to
all surfaces with the indicated data functions
$f,G_i$ and bounds.

Indeed any actual point is in the rescaled unit
polydisk. Multiply the polynomial pair by
$exp(3 W log K)$ as on page twelve of the #hl.
The resulting system is finite proper over the
unit target bidisk with degree at most $W$.
At actual points its image has maximum norm
at most $e^(-2 B)$, where
$
                     B=frac(min(E,K^5),5) ,
$
by the approximation, (20) and $log K<=A ell$.

#pagebreak()
= Sign hypotheses and limitations

If there are any actual points the degree
is positive. Use the last page of the #dp
with both root bounds equal to the degree
and with this budget $B$. The comparison
holds since $W ell=o(B)$, also using
$ell<=K$. The algebraic models here have
degrees bounded by $n^(C_A)$ because the
truncation degree is at most $K^6$. Their
proper covers over the parameter disk have
the required weights by the argument on page
thirteen of the #hl. The coordinate change
is linear and the new test polynomials obey
the bounds on the polydisk of radius three.
The polynomial sector condition and open
half-plane argument apply as there, proving
the assertion.

There are two distinct restrictions to keep in
mind.

+ The upper bound for the tested positions
  shrinks with $K$. It must apply throughout
  the motion on which the sign assertion
  is used. Accuracy of the two equations
  does not itself give this confinement.
+ The line test in (1) is on a fixed complex
  ball. It includes all positions and all
  null directions in that test, even though
  the final projection only uses two
  specially selected circles. Smallness to
  high order at a point in some directions
  is compatible with the test, depending on
  $K$.

We can use a different holomorphic harmonic
function at each size. Adding a constant,
rescaling or discarding part of a potential
requires checking the bounds on that chosen
function. The proof uses no positivity or
reality hypothesis on the function itself.
