#set document(title: "An exact meridian count for radial derivative pencils")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let re = math.op("Re")
#let im = math.op("Im")
#let ii = math.upright("i")
#let axis = "maxwell-line-growth.typ"
#let hess = math.op("Hess")
#let tr = math.op("tr")

= An exact meridian count for radial derivative pencils

Take $n>=1$ distinct real sites $a_i$ on an axis and arbitrary
nonzero real strengths $q_i$. Use axial coordinate $Z$, radial
coordinate $R$, and the meridian potential
$
     V(Z,R)=-sum_i frac(q_i,sqrt((Z-a_i)^2+R^2)).
$
The gradient is the meridian Coulomb field. For each parameter
$t$ on the real projective line choose the vector
$
 v_t=(Z-t,R) quad (t in RR), quad v_infinity=(1,0).
$
For $d>=1$ fix $d-1$ arbitrary parameters with repetitions
allowed. At each point evaluate the $d$th derivative on these
vectors, leaving the last slot free, and identify the resulting
covector with a vector. Write
$
        L=D^d V(v_(t_1),...,v_(t_(d-1)), dot).
$
The differentiation here acts on $V$ alone.

Let $k$ be the least $j>=0$ with $sum_i q_i a_i^j !=0$. Let
$K_d$ be the sum of the real orders of vanishing of
$partial_Z^d V(Z,0)$ off the sites.

*Theorem.* In $R>0$ the zeros of $L$ are isolated and their
total order is exactly
$
                 D_d=frac(d(n-1)-k-K_d,2). quad (1)
$
Order is the least degree of a nonzero Taylor term of the
vector. Thus the answer is independent of all the parameters,
including at poles and infinity.

At $d=1$ this is the #link(axis)[line winding formula].
The new counts below are on paper. In higher orders these
are zeros of derivative contractions, with no claim that
they are equilibria of the original field.

#pagebreak()
= Consequences for the singular set

At $d>=2$ fix just $d-2$ parameters. In the upper meridian
consider the symmetric matrix
$
    M=D^d V(v_(t_1),...,v_(t_(d-2)), dot,dot).
$
This is the ordinary meridian Hessian of an axisymmetric
harmonic potential $Psi$ constructed below. In particular
$M=hess V$ when $d=2$. Write $C$ for the set where $det M=0$.
This is the critical set of the meridian map $nabla Psi$.

*Pencil theorem.* The set $C$ is compact with at most $D_d$
connected components. Each component has a positive integer
weight, independent of $t$, equal to the sum of the orders of
$M v_t$ on that component. The weights sum to $D_d$. On the
rank-one locus the kernel determines a unique parameter $t$,
varying locally monotonically along each ordinary arc. A
rank-zero point is a component by itself.

*Shifted targets.* For fixed slots, if $n>=2d+3$, then for
almost every strength vector the set $C$ is a finite union
of smooth closed curves with just ordinary cusp tangencies.
Let $J$ be their total number of cusp tangencies. Every level
of the meridian map has at most
$
                    n(d-1)+D_d+J quad (2)
$
preimages in $R>0$. There is an exact formula on page nine
for the *signed* cusp count. We do not bound $J$ by it.

Each half-plane point counts once. For the original
axisymmetric field an off-axis equilibrium represents a
whole spatial circle. In contrast, for $d=2$ and a fixed
nonzero transverse external field a meridian solution at a
prescribed nonzero radial component fixes an azimuth.
Both signs of that component must be considered for signed
charges. For positive charges only the positive sign occurs.

#pagebreak()
= Turning the tensor into a gradient

Call a scalar $f$ axisymmetric harmonic when
$
       partial_Z^2 f+partial_R^2 f+(partial_R f)/R=0
$
and, at the regular axis, use its even analytic extension.
For $m>=1$ use the operators
$
 E_(t,m) f=(Z-t)partial_Z f+R partial_R f-m f, quad
 E_(infinity,m) f=partial_Z f .
$
They preserve this class. For finite $t$ the first two terms
form the three-dimensional Euler operator about an axial
point, whose commutator with the Laplacian is a multiple of
the Laplacian. The basic identity in ordinary meridian
coordinates is
$
       D^m (E_(t,m) f)=D^(m+1) f(v_t,dots).
$
The $m$ terms from differentiating the linear coefficients
cancel the last term in the operator.

Consequently for $d>=2$ form
$
    Psi=E_(t_1,2) E_(t_2,3) dots E_(t_(d-2),d-1) V
$
with the empty product for $d=2$. This gives $M=hess Psi$.
With one more parameter $t$, $M v_t$ is the gradient of
$E_(t,1) Psi$. Similarly $L$ on page one is a gradient with
all $d-1$ operators, starting at order one. Every potential
so obtained is real analytic off the original sites and
harmonic in three dimensions after rotation.

The quantities in (1) are finite before any meridian count.
The Vandermonde matrix gives $k<=n-1$. On each open axial gap,
including the unbounded ones, the derivative defining $K_d$
is rational and nonzero as a rational function, because each
site contributes its own genuine pole. Hence there are only
finitely many zeros to sum.

#pagebreak()
= Angular calculation

Use polar coordinates $Z=r cos theta$, $R=r sin theta$ about
an axial center, $0<=theta<=pi$. The axisymmetric harmonic
homogeneous terms of positive integral degree $l$ and of
degree $-l-1$ are multiples of
$
    r^l P_l (cos theta), quad r^(-l-1) P_l (cos theta)
$
respectively, with $l>=0$ in the second case and $P_l$ the
Legendre polynomial normalized by $P_l (1)=1$. This follows
by separation, or the harmonic polynomial recurrence and
inversion. To recall the elementary identities, expand
$(1-2s u+u^2)^(-1/2)=sum_(j>=0) P_j (s)u^j$. Differentiating
the generating function gives the following pairs of gradient
components, omitting the common radial power. Put $s=cos theta$.
$
    (l P_(l-1) (s),-sin theta P'_(l-1) (s)),
$
$
    (-(l+1)P_(l+1) (s),-sin theta P'_(l+1) (s)).
$
For clarity the first gradient is taken for $l>=1$.

Each $P_j$ has $j$ simple roots in $(-1,1)$. For example
Rodrigues' formula
$
  P_j (s)=frac(1,2^j j!) partial_s^j (s^2-1)^j
$
follows by the binomial expansion. Integration by parts gives
orthogonality to lower degrees, forcing all the sign changes
by testing against the product of the distinct sign-changing
linear factors.

Both gradient pairs are nowhere zero. Their angles turn by
$-(l-1)pi$ and $(l+1)pi$, respectively. Indeed for $j>=1$,
$
 frac(d,d theta) (frac(sin theta P'_j (cos theta),P_j (cos theta)))
     =sum_(P_j (b)=0) frac(1-b cos theta,(cos theta-b)^2)>0.
$
At poles of the ratio its reciprocal has nonzero derivative.
The ratio vanishes at both ends and has $j$ simple poles.

#pagebreak()
= Counting the boundary turns

Let $Phi$ be the potential with $nabla Phi=L$. Write $m_i$
for the number of slots equal to $a_i$, $m_infinity$ for those
at infinity and $b$ for the number of finite slots off the
sites. Thus $sum_i m_i+m_infinity+b=d-1$.

At a pole $a_i$ the leading irregular harmonic of $Phi$ has
degree $-l_i-1$ with
$
                         l_i=d-1-m_i .
$
Indeed an axial derivative raises the irregular order by one
with nonzero coefficient. The same happens for a finite slot
away from $a_i$ by writing its Euler operator as the centered
one plus a nonzero axial derivative multiple. At a slot equal
to that pole only the centered operator remains, with multiplier
$-l-1-m!=0$ on the current leading term.

At infinity the original potential has leading irregular
order $k$ by the generating function. There, finite slots
preserve the order and infinite ones raise it, so the final
order is $k+m_infinity$. All expansions can be differentiated
on closed angular intervals since the original terms have
convergent expansions near the poles and at infinity.

On the regular axis,
$
 partial_Z Phi(Z,0)=partial_Z^d V(Z,0)
                    product_(t " in finite slots") (Z-t).
$
The total axial order is therefore $K_d+b$, with coincidences
counted additively. At an axial zero of order $h$, the leading
nonconstant term of $Phi$ is the regular solid harmonic of
degree $h+1$. Indeed a homogeneous axisymmetric harmonic
polynomial is determined by its value on the axis, as follows
by substituting powers of $R^2$ into the harmonic equation.

Hence the gradient is nonzero on sufficiently small punctured
half-disks about poles and axial zeros, and outside a sufficiently
large disk, by the uniform angular calculation on page four.

#pagebreak()
= The winding identity

At an interior zero the first nonconstant term of $Phi$ is
an ordinary nonzero planar harmonic polynomial of some
degree $h+1>=2$, since the term with $1/R$ is of lower
differential order. Such a polynomial is the real part of
a complex multiple of $(Z+ii R)^(h+1)$ in centered coordinates.
Thus its gradient has winding $-h$, and the zero is isolated.
Constancy is excluded by the genuine singularities on page five.
All interior zeros are now confined to a compact subset, by
page five and continuity on the remaining axis. Hence they
are finite.

Use the positively oriented upper half-disk with small
semicircular indentations about the axial zeros and sites.
On the remaining real edges the gradient stays horizontal.
Each clockwise indentation about an axial zero contributes
$h pi$ in the limit. Each clockwise pole indentation contributes
$-(l_i+1)pi$. The large counterclockwise semicircle gives
$(k+m_infinity+1)pi$. These are the turns on page four with
their indicated orientations. The integer winding is stable
under the small uniform errors in the nonvanishing leading
gradients.

Let $N$ be the sum of the interior orders. Equating the
boundary winding to the sum of the local windings gives
$
        -2N=K_d+b-sum_i (l_i+1)+k+m_infinity+1,
$
which is (1). This handles repeated parameters, coincidences
with axial zeros and all mixtures of finite and infinite slots.

For instance, on positive data and $d=2$, both $k$ and $K_2$
are zero, so every member of the one-slot pencil has exactly
$n-1$ interior zeros counted with order. For signed data,
the same statement has the explicit deficit in (1).

#pagebreak()
= The critical pencil

With $d>=2$ use $M=hess Psi$ from page three. The determinant
is strictly negative near the boundary of the upper half-plane,
including near infinity. To see this first consider any leading
homogeneous term of degree $s$ at a pole or at infinity. Its
Hessian applied to the radial and angular unit vectors gives,
respectively, $(s-1)/r$ times its gradient and $1/r$ times the
angular derivative of the gradient. By the strict angular
turn on page four, its determinant is negative everywhere.
This argument also works near regular axial zeros of
$partial_Z^2 Psi$. Subtract the constant and axial linear
terms first. The leading degree is then at least three.
At the remaining axis points the Hessian entries on the
diagonal are $partial_Z^2 Psi$ and $-partial_Z^2 Psi/2$,
with zero mixed term. This proves compactness of $C$.

Set $z=Z+ii R$, $B=partial_Z Psi$, $A=partial_R Psi$ and
represent a gradient by its first component *minus* $ii$ times
its second. In this convention put
$
  G=partial_Z B-ii partial_R B, quad H=z G+ii A.
$
Then $G$ represents $M v_infinity$ and $H-t G$ represents
$M v_t$. This follows by direct multiplication using the
harmonic equation. Where $G!=0$ set
$
              T=H/G, quad im T=-frac(R det M,abs(G)^2).
$
On the rank-one part of $C$ this defines the kernel
parameter, using the chart $-G/H$ near $T=infinity$.

At a rank-zero point $G=H=0$, hence $A=0$. After subtracting
the constant and axial linear terms of $Psi$, the first
nonconstant term is a planar harmonic of degree $l>=3$.
Its Hessian determinant is strictly negative away from the
center. This is an isolated point of $C$, contributing order
$l-2$ for every kernel parameter since its leading Hessian
is invertible in every nonzero direction.

#pagebreak()
= Positive degrees on the critical locus

At a rank-one point $z_0$ with $T=t$ finite, $H-t G$ is the
complex gradient in the convention of page seven of an
axisymmetric harmonic function. Thus
$
        T-t=b (z-z_0)^j+O(abs(z-z_0)^(j+1)),
                    quad b!=0, quad j>=1,
$
by page six. The same expansion holds for $-G/H$ at an
infinite parameter. In particular the real locus of this map
is locally a star of $2j$ arcs. Indeed in polar coordinates
about the point divide its imaginary part by the radial
power $j$ and use the implicit function theorem at the
$2j$ simple angular zeros of the leading term. Along each
open arc near the center the parameter varies strictly
monotonically by the same expansion with derivatives.

This gives connected relative neighborhoods in $C$, also at
the isolated rank-zero points. Components are therefore open
in $C$ and there are only finitely many by compactness. For a
fixed component, the total order on it of $M v_t$ is constant
as $t$ varies on the parameter circle. Indeed isolate that
component in a bounded open neighborhood with closure in
$R>0$ avoiding all other components. One may use a finite union of small
rectangles for this neighborhood. Its boundary has no zeros
of any member of the pencil. The boundary winding counts
the orders by page six, and is locally constant in the
parameter, rescaling by $-1/t$ at infinity if necessary.

Each component contains a zero for at least one parameter,
so these constant orders are positive. The pencil theorem
now follows by (1).

== A sector bound at any one target

On the rank-one arcs the gradient image has a definite tangent
line, except where the arc is tangent to the kernel. In
particular the axial component $B$ varies strictly monotonically
on any smooth open subarc avoiding both these tangencies and
the fiber $t=infinity$. Indeed its derivative along the arc
can vanish only when the first row of $M$ is zero or the arc
tangent is a kernel vector. We use this for (2).

#pagebreak()
= A signed cusp count

Assume $M$ has rank one on $C$, the determinant has nonzero
differential there, and all tangencies of the critical curve
to the kernel line are transverse as equalities of line
directions. These assumptions are verified generically on
the next page. Put $Omega={det M>0}$, orient its boundary $C$
with $Omega$ on the left, and call the tangencies cusps.
All curves are smooth and both $overline(Omega)$ and $C$ are
compact in $R>0$.

Along $C$ the parameter decreases in the oriented real
projective line with charts $t,-1/t$. Indeed $T$ maps
$Omega$ locally to the lower half-plane and has a complex
linear invertible derivative on the boundary by the expansion
of page eight with $j=1$. Thus the total degree of the kernel
parameter on the oriented curves is $-D_d$.

Represent an unoriented line of angle $theta$ by
$exp(2 ii theta)$. For the kernel the representative is
$
            frac(z-t,overline(z)-t)
$
and is one at $t=infinity$. At fixed $z$ this map of $t$ has
degree one, since $arg(z-t)$ increases from zero to $pi$.
Contracting the $z$ coordinate of each loop to a point in the
upper half-plane therefore gives kernel line degree $-D_d$.
The tangent line degree summed across $C$ is $2 chi(Omega)$
by the turning theorem for simple closed plane curves.

At each cusp give the sign of the angular derivative of the
tangent representative divided by the kernel representative,
meaning the derivative of the argument of their quotient.
The signed total is exactly
$
                         2 chi(Omega)+D_d . quad (3)
$
This is a lower bound in absolute value for the unsigned
count. In general an upper bound would require additional
information on cancellation.

#pagebreak()
= Genericity with fixed parameters

Suppose $n>=2d+3$. Vary the real strengths, keeping the sites
and chosen slots fixed. At every point $R>0$ the harmonic jets
of $V$ through order $k'=d+1$ are freely variable. More
explicitly take its value and the two entries
$
              partial_Z^j V, quad partial_R partial_Z^(j-1) V
                           quad (1<=j<=k').
$
All other partials are determined by the harmonic equation
and its derivatives. For one site put $s=(Z-a_i)/R$. Multiply
its column by $(1+s^2)^(k'+1/2)$. The rows become polynomials
in $s$ of degree at most $2k'$. This follows by differentiating
the inverse radius, adding one power of the squared distance
to its denominator per derivative. In a relation take the
highest order $j$, cancel the common $(1+s^2)^(k'-j)$ and
evaluate at $s=plus.minus ii$. Only the top two rows survive,
with entries proportional to $s^j$ and $s^(j-1)$ with nonzero
fixed factors. Indeed only derivatives always hitting the
denominator survive. They are independent at these two values.
This leaves no relation. Evaluation on $n>=2k'+1$ distinct
real parameters preserves independence.

In particular the harmonic jets of $Psi$ through order three
can be freely varied. In each order $j=1,2,3$ the new top
jet of $V$ of order $j+d-2$ acts by contracting a planar
harmonic symmetric tensor with the $d-2$ nonzero slot vectors.
This is an isomorphism on the two free components, as seen on
real parts of complex powers. For the value use the same
description with a scalar output, which is surjective.
Lower order input jets can be fixed first since the equations
are triangular by order.

Here the free components are those left after the lower jets
are fixed. The difference of two allowed top jets at fixed
lower orders is trace free because the lower term in the
harmonic equation uses only one derivative.

#pagebreak()
= Exceptional jets and cusps

At fixed position, the meridian Hessian is freely variable
as a symmetric matrix. Its trace is controlled by $partial_R Psi$
and the two remaining entries are free at order two. Rank zero
has codimension three. At rank one choose a smooth unit kernel
vector $e$ locally on that matrix locus. We have
$
                d(det M)[w]=tr(M) D^3 Psi(e,e,w).
$
Thus a singular determinant level has codimension three as
well. Rank one costs one condition and the two components
in this display are independent through the free harmonic
third derivatives. Both bad sets are therefore absent at all
positions for almost every strength vector, by Sard applied
to projection of the incidence submanifolds onto the strengths.
Indeed their dimensions are $n-1$.

The cusp condition on the good rank-one locus is precisely
$D^3 Psi(e,e,e)=0$, one further independent condition there.
Use Sard again, on the resulting $n$-dimensional incidence.
Outside a null set the two defining equations cut transversally
in the position plane. Equivalently the kernel and tangent line
directions meet transversally on $C$, since their relative
normal component is $frac(d(det M)[e],norm(nabla(det M)))$.
Compactness gives finitely many cusps.

For clarity the terminology agrees with the usual local
picture. Near a rank-one point use the first output in suitable
linear coordinates as a first input coordinate, writing the
map as $(u,v) mapsto (u,h(u,v))$. Then the critical equation
is $h_v=0$. At a cusp, $h_(v v)=0$, $h_(u v)!=0$, and
$h_(v v v)!=0$ by transversality along the critical curve.
Thus on a fixed first-coordinate slice the second component
has an ordinary cubic leading term, whereas at a noncusp
critical point the leading term is quadratic.

#pagebreak()
= Counting shifted targets

Retain the smoothness and cusp assumptions of page nine.
First use a regular target $(b,a)$ of $nabla Psi$ with
$a!=0$, and take $b$ distinct from all values of $B$ at
cusps and at the fiber $t=infinity$. There are finitely many
preimages, since there is no escape to a pole, the real axis
or infinity.

Write $N_+,N_-$ for the numbers of preimages of positive and
negative determinant. The degree on $Omega$ gives $N_+$ as
the winding of the boundary image about the target.
On each closed curve the axial component $B$ has critical
points only at cusps or preimages of the infinite parameter,
by page eight. Thus by Rolle on each circle, the total number
of crossings of the vertical line through the target is at
most $J+D_d$. Each nonzero winding requires at least twice
its magnitude in crossings, using both rays of the line.
Consequently
$
                        2 N_+ <= J+D_d .
$

The total signed count $N_+ - N_-$ has absolute value at
most $n(d-1)$. Indeed compute the boundary winding as on
page six, now about the target and using $Psi$. Use the ray
from the target continuing away from the origin on the same
line. It misses the real edges because $a!=0$ and the large
semicircle because the field tends to zero. A pole of irregular
order $l$ has gradient turn of $(l+1)pi$ in magnitude, with
horizontal endpoint directions. The angular derivative has
strict sign even at the endpoints by page four, so the small
semicircle meets the ray at most $l+1$ times for sufficiently
small radius. Here $l<=d-2$. This proves the signed estimate.

Adding gives $N_+ + N_- <= n(d-1)+J+D_d$. At $d=2$ with
positive charges and $a>0$ the signed count is exactly $-n$,
since each small pole indentation traverses the upper
directions once clockwise.

#pagebreak()
= Nongeneric targets and remaining issues

The bound just obtained holds for every target at the same
strengths. Take any finite sample of preimages and disjoint
small neighborhoods. Perturb the target by a vector and
also by its negative. We can choose the direction transverse
to the image line of each critical preimage in the sample
and take arbitrarily small sizes with both targets generic
as on page twelve. Indeed restrict directions to a small open
arc avoiding the finitely many bad ones and use the full
measure of good targets in each of the two opposite sectors.

Each regular preimage persists for both targets. At an ordinary
fold the two targets give at least two preimages in total in
its neighborhood, since one lies on the two-solution side.
This follows by using the coordinates on page eleven and
solving $h_v=0$ for the critical point on each nearby slice.
At a cusp there is a solution for each target by the cubic
change of sign on the central slice and continuity at two
fixed endpoints of that slice. Summing over the sample and
using the two generic bounds proves (2).

*What remains.* The exact budget counts vanishing vectors.
At a cusp we need just one scalar third-derivative condition
in a direction that varies from point to point. The higher
order budget for a fixed list of slots therefore supplies
no immediate bound on the number of cusps. Formula (3)
measures their signs and the count in (2) uses the unsigned
number. No polynomial estimate for that number is claimed.

In particular this gives an obstruction to large shifted
counts for generic strengths. They would require many cusp
tangencies on relatively few connected components. At $d=2$
the number of components is at most $n-1$ for every choice
of strengths. This controls the geometry of the force map
itself, independently of a chosen target. The proof does
not give a bound for unrestricted spatial arrays.
