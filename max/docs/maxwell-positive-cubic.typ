#set document(title: "A linear Coulomb count on the positive twisted cubic")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let id = math.op("I")
#let diag = math.op("diag")

= A linear count on the positive twisted cubic

Let $p(t)=(t,t^2,t^3)$ and let $Lambda$ be any set of $n>=1$
real parameters satisfying
$
         t>=1, quad abs(t-s)>=1 quad (t!=s).
$
Choose *arbitrary* positive real strengths $q_t$. Write $e_3$
for the vertical unit vector.

*Theorem.* There is an absolute constant $C$ such that for every
$c>=0$ the field
$
        F(x)=sum_(t in Lambda) q_t frac(x-p(t),norm(x-p(t))^3)
                         -c e_3 quad (1)
$
has at most $C n$ distinct zeros in $RR^3$ off the sites.

This includes the ordinary Coulomb problem $c=0$, with no upper
bound on the parameters or on the ratio of strengths. It counts
degenerate zeros too. The proof gives no numerical value for $C$.
The constant vertical field is natural because it can appear
in a limit of charges receding up the cubic.

The #link("../proofs/Max/Hypotheses/PolyMax/Challenge/Annulus/Twisted.lean")[integer
grid theorem] by a different method allows both signs and
gives a polynomial count under polynomial size bounds.
The #link("maxwell-carrier-weights.typ")[denominator estimates]
allow arbitrarily weak signed charges in suitable positions.
Here positivity enters both the localization of zeros and a
divergence argument. No signed extension is claimed.

The argument is on paper. We give the details because in this
problem compactness of normalized fields alone need not imply
even a finite bound. A limiting field with a curve of equilibria
could defeat such an argument.

#pagebreak()
= Proof plan

Group the zeros by their height parameter $T=x_3^(1/3)$. A unit
step in $T$ near a large parameter has vertical size about
$3T^2$. The width available to a positive equilibrium in the
two other coordinates is at most $T$ and $T^2$, respectively.

We show that each unit interval of $T$ contains boundedly many
zeros. The local analysis uses three limits.

+ *Much closer to a site than its local scale.* After dilation,
  the limit is one radial pole with an affine background, or
  an invertible linear field plus a constant. Only a bounded
  number of comparable radial ranges per site need be tested.
+ *Large height away from this first case.* In units $T^2$,
  nearby parameters become axial with spacing at least three.
  The limiting field has a transverse bias and a linear term.
  The bias is controlled by the linear term. A curve of zeros
  would be trapped in a single interval of length less than three,
  where a planar flux argument excludes it.
+ *Bounded height away from the sites.* The limit may involve
  infinitely many positive charges. A fixed tilted direction
  projects every putative compact curve of zeros injectively
  into a plane. A Lipschitz graph spanning the projected curve
  gives a second flux contradiction. The first two limits
  exclude noncompact curves.

All limits at their relevant zeros have derivative of rank at
least two. Real analyticity, the implicit function theorem and
one-variable Rolle then give a uniform local count.

Finally, only $O(n)$ unit intervals are close to a site
parameter. Each remaining gap of any length contributes at
most one zero by monotonicity. This is important for arbitrary
real parameters with no upper size bound.

#pagebreak()
= The class used for limits

Allow $Lambda$ also to be countably infinite with the same
spacing, still nonempty, and require
$
                  sum_(t in Lambda) q_t / t^6 < infinity.
$
We use only positive strengths on the indicated support.
The field (1) is real analytic off that support. Indeed on each
compact ball the tail extends holomorphically to a fixed
complex neighborhood with summable bounds. Expand the bilinear
squared distances around $norm(p(t))^2$ using the root near the
positive one. Each summand is $O(q_t/t^6)$ there. The finitely
many remaining terms are analytic off their sites.

For a real point $x$ off the sites write
$
 r_t=norm(x-p(t)), quad S=sum_t q_t/r_t^3, quad
 w_t=frac(q_t,r_t^3 S).
$
At any zero,
$
           x=sum_t w_t p(t)+frac(c,S)e_3, quad sum_t w_t=1.
           quad (2)
$
All the displayed first moments are finite. In particular
$
  T=x_3^(1/3)>=1, quad 0<=x_1<=T, quad 0<=x_2<=T^2 quad (3)
$
by the power mean inequalities. The same inequalities hold on
segments between zeros, by mixing the representations (2).

Let $K(y)=y/norm(y)^3$ for $y!=0$. Its derivative is
$
             D K(y)=frac(id-3v v^top,norm(y)^3),
                       quad v=y/norm(y).
$
Thus $D F$ is symmetric and trace free. A single site is
immediate, including when $c>0$. There is then one zero directly
above the site, with invertible derivative. When $c=0$ there
is no zero.

#pagebreak()
= How the local limit gives a count

Here are two facts we shall use repeatedly.

*Local count.* Suppose real analytic maps from open sets of
$RR^3$ to $RR^3$ converge locally uniformly with all derivatives
near $y$ to a real analytic map $f$ which vanishes there. If $D f(y)$ has
rank at least two and $y$ is an isolated real zero of $f$, then
some neighborhood of $y$ has a uniform bound on the number
of distinct zeros of all sufficiently late maps.

Choose an invertible two by two minor. On a small box solve
the corresponding two equations for those two coordinates as
functions of the third. The same box, shrunk if necessary,
works for the converging maps. For example subtract the two
outputs multiplied by the inverse minor at the center, obtaining
a contraction in the two unknowns with constant at most $1/2$
on a fixed closed ball. Take the interval of the third coordinate
small enough for the ball to map into itself. The solutions
converge uniformly by contraction, and with every fixed number
of derivatives by implicit differentiation. The remaining
analytic equation on the limiting graph has some finite
order $k>=1$ at the zero. Its $k$th derivative stays nonzero
on a smaller interval, also for the approximants. Rolle gives
at most $k$ distinct zeros there.

*Curves.* If instead $y$ is a nonisolated zero with the same
rank bound, the last equation vanishes identically near the
point, so the real zero set is locally a smooth analytic arc
without endpoints. Its tangent is in the kernel of the
derivative. When the rank bound holds at every zero, the
nonisolated zero set is closed relative to the domain and is
a smooth embedded one-dimensional manifold if nonempty.
Every compact connected component is a simple closed curve,
by the classification of connected one-dimensional manifolds.

We will use sequential compactness for the local count. In
bounded coordinates, if finite samples have unbounded sizes,
a subsequence has arbitrarily many points converging to the
same center. For example subdivide into successively smaller
cubes and choose at each stage one cube retaining unbounded
sample sizes. The local count rules this out at a good limit.

#pagebreak()
= Near a pole

Write $j in Lambda$ for a parameter and $H_j=F-q_j K(dot-p(j))$
for the background. Assume there is another site. Put
$
       S_j=sum_(t!=j) frac(q_t,norm(p(j)-p(t))^3)>0,
                  quad b_j=norm(H_j (p(j))).
$
Other sites are at distance at least $j^2$, by their vertical
coordinate and the spacing. Each secant has direction
$
              (1,t+j,t^2+t j+j^2).
$
Its squared sine to the vertical is at most $10/59$. Indeed
if $u=t+j>=3$, then $t^2+t j+j^2>=(3 u^2+1)/4$
and $16(1+u^2)/(3 u^2+1)^2$ decreases from $10/49$.
Thus on the horizontal plane $frac(D H_j (p(j)),S_j)$ has quadratic
form at least $1-30/59=29/59$ on unit vectors. By the spectral
theorem and trace zero it has two positive eigenvalues at
least $29/59$ and one negative eigenvalue of modulus at least
$58/59$. The operator norm is at most two.

Take $delta=10^(-4)$. For $r=norm(y)<=delta j^2$,
$
 frac(1,3) S_j r <= norm(H_j (p(j)+y)-H_j (p(j)))<=3S_j r .
$
Indeed $norm(D^2 K(z))<=24/norm(z)^4$ by differentiating the
kernel. Keeping at least half the original distances gives
Taylor remainder at most $192 S_j r^2/j^2$.

Consequently at a zero in this region the largest two among
$
                 b_j, quad q_j/r^2, quad S_j r
$
are within a factor six of each other by the triangle inequality.
Thus $r$ lies between $R/6$ and $6R$ for at least one of
$
     R=(q_j/S_j)^(1/3), quad sqrt(q_j/b_j), quad b_j/S_j, quad (4)
$
omitting the last two entries if $b_j=0$.

#pagebreak()
= The one-pole limit

Continue to assume at least two sites. In any sequence of
zeros with $r=norm(x-p(j))$ and
$r/j^2 -> 0$, rescale positions as $p(j)+r Y$ and divide the
field by $r B$, where $B=S_j+q_j/r^3$. Pass to subsequences.
The rescaled fields converge locally with all derivatives
off $Y=0$ to
$
            f(Y)=b+M Y+alpha K(Y), quad 0<=alpha<=1. quad (5)
$
Here $alpha$ is the limit of $q_j/(r^3 B)$, and $M$ is
$1-alpha$ times a symmetric matrix with the spectral bounds on
page five. The constant vectors $frac(H_j (p(j)),r B)$ are bounded
since the field vanishes at a unit vector and the increments
are bounded. For the convergence, each background kernel
after subtraction of its constant and linear terms has
normalized remainder $O((r/j^2) S_j/B)$ after summation on
each bounded $Y$-set. The same holds on fixed complex balls
for the background terms by expansion in the ratio to the
site distance, giving convergence of derivatives.

If $alpha=0$ the derivative is invertible. For $alpha>0$ put
$lambda=alpha/norm(Y)^3$. At a zero we must have
$
      (M+lambda id) Y=-b, quad lambda^2 norm(Y)^6=alpha^2.
$
When the first matrix is invertible, substitution
gives a rational equation in $lambda$ that cannot hold
identically. Its left side in the second equality tends to
zero at infinity. At an exceptional positive $lambda$ the kernel
has dimension one, so a line meets the required sphere in at
most two points. This proves isolation.

The derivative at any zero has rank at least two. If $M=0$
this follows from the pole, and otherwise $M$ is positive
definite on the horizontal plane with lower bound
$(1-alpha)29/59$. On a horizontal unit vector perpendicular
to $Y$ the pole derivative adds $lambda$. Hence the derivative
is nonzero and symmetric trace free. The local count on page
four applies to every limit zero away from the origin.

#pagebreak()
= Large height on the spacing scale

Consider a sequence of zeros with $T -> infinity$ and
$
                 min_t r_t >= eta T^2 quad (eta>0 " fixed").
$
Write $x+T^2 Y$ for the new position, and divide the field by
$S T^2$ using $S$ at $x$. Set
$
       D_t=frac(p(t)-x,T^2), quad l_t=frac(t^3-T^3,T^2).
$
By the zero equation the rescaled field is exactly
$
       sum_t w_t Phi(Y,D_t), quad
       Phi(Y,D)=norm(D)^3 K(Y-D)+D. quad (6)
$
We have $norm(D)>=eta$. For large $norm(D)$ and bounded $Y$,
$
        Phi(Y,D)=(id-3 v v^top)Y+O(1/norm(D)),
                    quad v=D/norm(D).
$
The estimate also holds on fixed bounded complex neighborhoods
using the local branch of the kernel, by the binomial expansion.

Pass to a subsequence with $x_2/T^2 -> 1-a$, $0<=a<=1$.
Every label with bounded $l_t$ has $abs(t-T)<=abs(l_t)$ and
$
      D_t=(o(1),a+o(1),l_t), quad l_t=3(t-T)+o(1).
$
In the opposite regime $abs(l_t)->infinity$, the direction of
$D_t$ approaches the vertical line. Indeed its horizontal norm
is bounded by $2(1+t^2/T^2)$ using (3). For $t<=2T$ this is
bounded. For $t>2T$ the ratio to $abs(l_t)$ is $O(1/t)$.

Thus only bounded height offsets can contribute nonvertical
directions. Their limiting vertical coordinates have spacing at
least three.

#pagebreak()
= The limiting field and its bias

To make the passage precise, take the probability measures with
weights $w_t$ at $l_t$ on the compactified real line, adjoining
$plus.minus infinity$. Pass to a weak limit. Its support
points in any bounded interval have separation at least three
by page seven. Indeed two closer support points would require
two occupied small neighborhoods at every sufficiently late
stage. Thus the restriction to the real line is a discrete
measure. Write $l$ for its atoms and $w_l$ for their masses.
Set $m=1-sum_l w_l$, the mass at the two ends combined.

Put $D_l=(0,a,l)$, of norm at least $eta$. On a small fixed
ball about zero the fields in (6) converge with every derivative to
$
 f(Y)=m diag(1,1,-2) Y+
                       sum_l w_l Phi(Y,D_l). quad (7)
$
For example first restrict to $abs(l_t)<=L$ with $plus.minus L$
not atoms. There the approximations by the finite-offset
formula are uniform. On the tail the error from replacing
$Phi$ by the vertical linear term is $O(1/L+1/T)$ for large
$L,T$. These estimates also hold on a small complex ball,
using $norm(D_t)>=eta$. The same tail estimates show the series
in (7) extends real analytically away from its discrete poles.
No summability of the separate constant terms $w_l D_l$ is
required.

*Bias bound.* We have
$
                    0<=a<=m . quad (8)
$
Indeed the exact second coordinate in (2) gives
$
           x_2/T^2=sum_t w_t t^2/T^2 .
$
For bounded $l_t$, $t/T -> 1$ uniformly. Keeping these terms
and using positivity, then increasing $L$, gives
$1-a>=sum_l w_l=1-m$. This is the key control of a possible
transverse bias by the mass contributing the linear term.

#pagebreak()
= The meridian limit

If $a=0$, $D f(0)=diag(1,1,-2)$ by (7), so suppose $a>0$.
Use coordinates
$
            U=Y_1, quad X=a-Y_2, quad Z=Y_3
$
and reflect the second component of the output as well. Put
$
 A(U,X,Z)=m+sum_l frac(w_l norm(D_l)^3,
                         (U^2+X^2+(Z-l)^2)^(3/2)).
$
By (8), $A>=m>=a>0$. The first two components of (7) are
$
                    U A, quad X A -a .
$
Thus all real zeros have $U=0$ and $0<X<=1$. Write $B(X,Z)$
for the last component at $U=0$ and use $A=A(0,X,Z)$ there.
On the whole half-plane $X>0$ the meridian field
$
                    (X A-a, B)
$
has divergence $-A<0$. This follows from trace zero in space
and the transverse derivative $A$. Its derivative is symmetric,
as is clear from (6) and the simultaneous reflection of input
and output. At a zero the spatial derivative therefore has rank
at least two, with one positive transverse direction.

At any nonisolated zero the meridian matrix is singular. Its
trace is negative so it is negative semidefinite. In particular
$
 0>=partial_X (X A-a)=m+
 sum_l w_l norm(D_l)^3 frac((Z-l)^2-2X^2,
                                    (X^2+(Z-l)^2)^(5/2)).
$
This forces $abs(Z-l)<sqrt(2) X$ for some atom. Since
$2 sqrt(2)<3$, the nonisolated zeros lie in pairwise disjoint
open strips $abs(Z-l)<sqrt(2)$. Every connected component
stays in a single such strip. If there are no atoms there can
be no nonisolated zeros.

#pagebreak()
= No meridian curve can persist

A component in a fixed strip has bounded $Z$ and $0<X<=1$.
It cannot approach $X=0$. Indeed at a nonatom of the axis
$A$ is locally bounded, which contradicts $X A=a>0$.
At an atom the single pole of (7) diverges in norm while the
other terms are locally bounded, so zeros cannot approach it
either.

Thus a nonempty component of the nonisolated zero set would
be compact. By page four it would be a smooth simple closed
curve. The bounded region it encloses lies in $X>0$. Its
outward flux is zero, contradicting the strictly negative
divergence from page nine by Green's theorem. This proves
isolation at the origin in every limit (7).

== Consequences for the whole class

For *all* the arrays on page three, including infinite ones,
there is a uniform upper bound on the heights $T$ of nonisolated
zeros. Otherwise choose a sequence of such zeros with heights
going to infinity. If the ratio of nearest distance to $T^2$
is bounded below on a subsequence, the limit just studied and
the local count contradict nonisolation in a neighborhood of
the rescaled origin.

In the remaining case take the ratio tending to zero. For a
nearest parameter $j$ we have
$
            abs(j-T)<=abs(j^3-T^3)/T^2=o(1).
$
Thus the ratio to $j^2$ also tends to zero, so page six applies
since a single site cannot give a nonisolated zero.
Choose a convergent subsequence of the unit vectors from those
sites to the zeros. The local count at the limiting unit vector
gives the same contradiction.

For each fixed array it follows that the nonisolated zero set
is compact. Indeed (3) bounds its spatial position, there are
only finitely many poles in a bounded set, and a nonzero pole
cannot be approached by zeros. Next we exclude a compact
component without passing to another limit.

#pagebreak()
= A tilted direction for the original cubic

Let
$
      u=frac((4,-1,0),sqrt(17)), quad beta=sqrt(7/100).
$
For each parameter $j$ and every $y$ of the form (2), distinct
from $p(j)$, we claim
$
             abs(u dot (y-p(j)))<=beta norm(y-p(j)). quad (9)
$
Use the cone generated at $p(j)$ by the other secants and by
$e_3$. It suffices by limits to treat a finite cone with at
least one secant. The two exposing normals
$
                 (-2j,1,0), quad (j^2,-2j,1)
$
are nonnegative on the cone, since on a secant from $j$ to
$t$ they take values $(t-j)^2$ and $t(t-j)^2$. They exclude
$u$ and $-u$, respectively.

The largest absolute scalar product with $u$ on the unit
directions of the cone occurs in the span of at most two
generators. Indeed a maximum exists, since the second normal
is strictly positive on all the finitely many generators and
gives a compact normalized section. An interior maximizing
direction would have to be $plus.minus u$. A boundary point
is in a supporting plane, and its nonnegative representation
can use only generators there.

For two secants with parameters $j,s,t$ the plane of their span
has equation
$
    X=A Y-B Z, quad A=frac(j+s+t,j s+j t+s t),
                 quad B=frac(1,j s+j t+s t).
$
This follows by subtracting values of the monic cubic with
roots $j,s,t$. We have $A<=6/11$ and $B<=1/11$, since the
ordered parameters are at least $1,2,3$ and both expressions
are decreasing in each variable. For a vertical generator
and one secant use the same formula in the limit as one other
parameter tends to infinity.

#pagebreak()
= Strict dominance in one row

In the plane on page eleven the squared maximum projection on
$u$ is
$
   1-frac((4+A)^2,17(1+A^2+B^2))<=186/2686<7/100.
$
Indeed increase $B$ to $1/11$ and check the two endpoints
of $0<=A<=6/11$. The ratio being subtracted has no interior
minimum by differentiation. This proves (9), including limits
of finite combinations. At an actual zero it applies to every
site and it applies also along every segment of two zeros,
except at sites. Such segments miss all sites by the strict
exposing inequalities on page thirteen.

Use coordinates $(s,y)$ along $u$ and in its orthogonal
plane, and write $F=(F_u,F_y)$ in these coordinates. Wherever
(9) holds simultaneously for all labels,
$
 partial_s F_u >= (1-3beta^2) S=0.79 S,
$
$
 norm(nabla_y F_u)=norm(partial_s F_y)
                <=3beta sqrt(1-beta^2) S < 0.77 S . quad (10)
$
These follow term by term from the kernel derivative on
page three, as $b sqrt(1-b^2)$ increases for $0<=b<=beta$.
In particular the derivative has rank at least two at all
zeros by symmetry and trace zero.

If $(s,y)$ and $(s',y')$ are zeros, apply (10) on the segment
between them to the difference of their scalar field
components $F_u$. This gives
$
                abs(s-s')<=frac(77,79) norm(y-y'). quad (11)
$
Thus the zero set projects injectively to the plane, and the
height over its image is Lipschitz with constant less than one.
The same estimate ensures a regular projected tangent for every
regular parametrization of a zero arc.

#pagebreak()
= A spanning graph with controlled normals

Suppose there is a nonisolated zero, so there are at least
two sites. By compactness on page
ten and the rank bound it lies on a compact simple closed
curve of zeros. Its projection is a smooth simple closed curve
in the plane. Write $Omega$ for the bounded Jordan interior.

No projected site lies in $overline(Omega)$. Indeed the
projection can be described using $(x_1+4x_2,x_3)$, and
the projected cubic has coordinates $(t+4t^2,t^3)$. It is
strictly convex as a graph in the first coordinate, since
$3t^2/(1+8t)$ is strictly increasing. Each tangent strictly
separates that projected site from the other projected sites.
The projected vertical vector points strictly above the
tangent. By (2) every projected zero lies strictly above
each such tangent, so the enclosed compact region also does.
This also verifies the segment assertion on page twelve.

Extend the graph height of the zero curve over the plane with
Lipschitz constant one, for instance by the infimum of its
boundary values plus planar distance. Let $(s_j,y_j)$ be the
sites in the orthogonal coordinates, and set
$gamma=beta/sqrt(1-beta^2)<1$. Clamp the extension to
$
 max_j (s_j-gamma norm(y-y_j)) <= s <=
               min_j (s_j+gamma norm(y-y_j)). quad (12)
$
The interval is nonempty by the triangle inequality and
$abs(s_j-s_k)<=gamma norm(y_j-y_k)$, which follows from (9)
on chords. The endpoints are Lipschitz with constant $gamma$,
also for infinite support, since $abs(s_j)=O(j^2)$ whereas
$norm(y_j)>=j^3$. The clamp is the minimum and maximum
with these endpoints. It preserves the boundary values by
(9), and retains Lipschitz constant one.

The resulting graph $s=h(y)$ satisfies (9) simultaneously for
every label. This makes (10) available on the entire graph
over $overline(Omega)$, even at points outside the original
convex hull.

#pagebreak()
= No compact component

The planar field
$
                   y mapsto F_y (h(y),y)
$
vanishes on the boundary. For a smooth graph the planar
divergence is
$
   -partial_s F_u (h(y),y) +
                 partial_s F_y (h(y),y) dot nabla h(y),
$
by the trace identity. Thus a gradient bound of one would
give divergence at most $-0.02 S$ using (10).

To justify this for the Lipschitz extension, convolve $h$
with smooth nonnegative mollifiers of integral one supported
in shrinking disks. The resulting smooth heights converge
uniformly and their gradients have norm at most one. The
graph over $overline(Omega)$ is compact and avoids the sites,
and $S$ has a positive minimum there. Thus by uniform continuity
on a neighborhood, the divergence of the corresponding fields
is bounded above by a fixed strictly negative constant for all
sufficiently late smoothings. But by uniform convergence their
boundary fluxes tend to zero. This contradicts the divergence
theorem on $Omega$.

We have proved isolation of every zero for each array on page
three. In particular each such zero has the local count
property on page four. The tilted direction is needed because
a curve of zeros in space need not lie in a plane. Simply
using a planar trace formula on the boundary would give
no sign for the divergence on a spanning surface.

The remaining issue is uniformity for families of arrays,
possibly with many extremely small charges or arbitrarily
large gaps. We now pass to the bounded-height limit, then
count occupied intervals and gaps separately.

#pagebreak()
= Compactness at bounded heights

Consider zeros with $T$ bounded and distances from all sites at
least a fixed $eta>0$. Pass to a subsequence with $x -> x_*$ by
(3). Normalize the field by dividing the strengths and $c$ by
$
                         c+sum_t q_t/t^6 .
$
The new data give probability measures on the compact interval
$[1,infinity]$ with masses $q_t/t^6$ and mass $c$ at infinity.
Here we use the normalized values in the notation. Take a weak
limit. As on page eight its finite atoms have separation at
least one, and its restriction to finite parameters is supported
on these atoms.

On a small fixed ball about $x_*$, the fields converge with
all derivatives to the field given by the limiting measure,
using $q_t=t^6$ times the corresponding atom and $c$ the mass
at infinity. Indeed the kernel against this measure is
$
          t^6 K(x-p(t)) -> -e_3
$
uniformly on bounded complex sets as $t -> infinity$, by
the same expansion as on page three. Every parameter in the
supports stays separated from the ball after shrinking it.
More explicitly, at all sufficiently late stages its site
has distance at least $eta/2$ from $x_*$. Use weak convergence
on this closed parameter set including infinity, where the
kernels on a still smaller complex ball are uniformly continuous
in the position and parameter. Their integrals therefore
converge uniformly there, by a finite net in the position.

The limit vanishes at $x_*$, so the measure cannot be supported
just at infinity. The other alternative is exactly the class
of page three. Even if sites with vanishing strengths have
disappeared, the new array satisfies all its hypotheses.
Pages twelve and fourteen now give the local count at $x_*$.

#pagebreak()
= Uniform counts in the two scales

*Spacing scale.* For each fixed $eta>0$, there is a uniform
bound on the number of zeros in any one unit interval of
heights $T$ satisfying
$
                       min_t r_t>=eta T^2. quad (13)
$
Indeed a sequence of unbounded finite sample sizes at bounded
heights would contradict page fifteen and the shrinking-cube
argument on page four. Otherwise pass to intervals $[L,L+1]$
with $L -> infinity$. The points
$
        (x_1/L^2,x_2/L^2,(x_3-L^3)/L^2)
$
stay bounded by (3). Extract arbitrarily large samples with
these coordinates in shrinking cubes. Choose one zero $x$ in
each sample as center. In $(x'-x)/T^2$ coordinates every point
of the sample then tends to the origin. Pages seven to ten
and the local count there give a contradiction.

*Pole scale.* Within $r=norm(x-p(j))<=delta j^2$, the number
of zeros has an absolute bound per site. For two or more sites
by page five it
suffices to count those in any one annulus $R/6<=r<=6R$.
Suppose we can choose such annuli and finite samples with
unbounded sizes. If $R/j^2$ stays bounded below on a subsequence,
all those zeros obey (13) for some fixed $eta>0$, since $j$ is
the nearest label and
$
        abs(T-j)<=abs(T^3-j^3)/j^2<=delta.
$
This contradicts the spacing scale bound. Otherwise take
$R/j^2 ->0$. Choose a zero and use its distance $r$ for the
rescaling of page six. All the other rescaled points are in
$1/36<=norm(Y)<=36$. The limiting field (5) has the local count
property at every zero in this compact annulus. Thus unbounded
sample sizes are impossible in this case too.

#pagebreak()
= Empty intervals and completion

Return to $n$ finite sites. Count the pole neighborhoods on
page sixteen first. For any zero remaining we have
$r_t>=delta t^2$ for every label, so (13) holds with
$eta=delta/4$. Indeed for $t>=T/2$ this is immediate, and
for $t<T/2$ the vertical distance is at least $7 T^3/8$.
The heights within twelve of some parameter lie in the union
of at most $24n$ closed unit intervals. Thus they contribute
$O(n)$ zeros by the spacing scale estimate.

It remains to count in each connected interval of heights
with $abs(T-t)>12$ for every parameter $t$. There are at most
$n+1$ such intervals in $T>=1$, of possibly unbounded length.
Each has *at most one* zero. Suppose two zeros lie in one such
interval. On the segment between them the same height
restriction holds, and so does (3). At every point there the
displacement to any site has horizontal norm divided by
vertical distance at most
$
           frac(2(T^2+t^2),abs(t-T)(t^2+t T+T^2))<=1/6 .
$
Consequently $frac(D F,S)$ differs from $M_0=diag(1,1,-2)$ by
operator norm at most $1/2$. Indeed the difference of the
orthogonal projections onto two lines has norm equal to the
sine of their angle, by the two by two calculation in their
span. Apply the kernel formula on page three.

Reflect the output vertically, by $J=diag(1,1,-1)$. Then for
every vector $v$,
$
               v dot J D F v >= S norm(v)^2/2
$
along the segment, since $J M_0>=id$. Integration along the
segment contradicts two distinct zeros. This completes the
proof of the theorem.

#pagebreak()
= Scope of the argument

The theorem applies in particular to every subset of positive
integer parameters on the twisted cubic and arbitrary positive
strengths. Translating, rotating, and uniformly scaling this
configuration preserves the ordinary zero count. For the
constant field extension the direction must be transformed
accordingly.

The count concerns distinct real zeros, without a genericity
hypothesis. No uniform bound on the strength ratio, the maximum
parameter or the condition numbers of the zeros is used. The
argument is qualitative in its local count constants. It
does not determine the optimal leading factor.

Two geometric inequalities play different roles. At high
altitude the limit has vertical spacing at least three, whereas
a critical curve could explore at most $sqrt(2)$ on either
side of a single limiting pole height. At bounded altitude
the tilt gives strict dominance of one diagonal derivative
over the Euclidean norm of the two other entries in that row.
Trying to extend the proof to denser parameter sets would
require checking both steps afresh.

Positivity is also used at several separate points. It bounds
the horizontal coordinates, forces the bias estimate (8),
gives a spectral gap in the background at every site and
supplies a negative planar divergence. A signed array need
not have any of these properties. The weighted sign arguments
in #link("maxwell-carrier-weights.typ")[the companion note]
cover other configurations, but a bound independent of
strength scale in that generality remains open.
