#set document(title: "Finite projections for a harmonic level and its gradient square")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let ng = link("maxwell-null-gradient.typ")[harmonic separation theorem]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let ac = link("maxwell-active-shells.typ")[active contact tests]
#let grad = math.nabla
#let Lap = math.op("Δ")

= A finite projection for harmonic levels

Consider a convergent series of real homogeneous
harmonic polynomials in three variables. Use
complex arguments $Y$, Hermitian norms and
bilinear products. Write
$
  U=sum_(j>=d) P_j, quad deg P_j=j, quad
                 J=grad U dot grad U
$
allowing zero terms after the first, with
$d>=2$. Use suprema on the real unit sphere
and assume
$
   norm(P_d)_RR=1, quad
     norm(P_j)_RR<=H^(j-d) quad (j>d), quad H>=1.            quad (1)
$
Put $D=10+d+H$. We study the pair
$
                         (U-kappa,J)                         quad (2)
$
at *any* sufficiently small complex level
$kappa$.

*Result.* In a neighborhood of radius at
least $D^(-C)$, projection to one coordinate
has a finite system of transverse roots of
degree at most $C d^4 log D$. A boundary
separating this system has a quantitative
lower bound for the pair. The constants are
independent of the number of higher terms.
We prove this on paper and give the sign
consequence for approximate solutions.

In particular, the error from replacing $U$
by its leading term need not be smaller than
the requested boundary lower bound. It is
important to keep the higher terms in the
map defining the projection.

#pagebreak()
= Quantitative statement

There are absolute constants $b,C>0$. Fix
$
     r=D^(-b), quad s=r^2, quad abs(kappa)<=r^d/4 .
$
Use real orthonormal coordinates $(x,y,z)$,
with first axis at any maximum of $abs(P_d)$
on the real unit sphere. The other axes will
be specified. Change the sign of $U,kappa$
together if needed. Use $norm(dot)_infinity$
for the maximum norm.

*Theorem.* There are
$
  1/64<=rho<=1/32, quad abs(alpha)<=1/16, \
  D^(-C)<=q<=1/100, quad W=C d^4 log D                       quad (3)
$
with the following property. In each plane
$
              z=alpha y+s q t, quad abs(t)<=4 ,
$
take the open bidisk
$
                  abs(x)<r, quad abs(y)<s rho .              quad (4)
$
On its entire boundary,
$
               norm((U-kappa,J))_infinity
                                  >=exp(-W log D) .          quad (5)
$
Over the open target bidisk of radius
$exp(-2 W log D)$ the map (2) in (4) is
finite proper, of one degree $0<=M<=W$,
independent of $t$. Degree zero means that
the preimage is empty.

Only the choices of $rho,alpha,q$ need to be
made anew for the level. The choice to use
a real first axis is important for estimates
near that axis. The final projection can have
complex coefficients.

#pagebreak()
= Estimates in the first coordinate

Take the first axis $e$ with $P_d (e)=1$.
Choose the second axis $f$ as on page eleven
of the #ng and complete the frame arbitrarily.
For
$
         abs(x)=r, quad abs(y),abs(z)<=s
$
we have
$
                      abs(U-x^d)<=r^d/4 .                    quad (6)
$
Indeed for $d<=j<=2d$ apply the Markov argument
on page two of the #ng to the unit-normalized
bound of each form at
$e+(y f+z g)/x$, with third axis $g$. The
Taylor sum beyond the constant term there
is bounded by
$
             exp(2)(exp(2 j^3 r)-1) H^(j-d).
$
Thus the degree $d$ error is small for large
$b$, and the terms through $2d$ of higher
degree cost at most
$C r^d sum_(k>=1) (H r)^k$.
For $j>2d$ use the coefficient bound
$exp(C j)H^(j-d)$ from real interpolation.
Since $j<=2(j-d)$, summing still gives (6)
for sufficiently large absolute $b$.

The interpolation bound also gives holomorphic
convergence and bounds by one for $U,J$ and
their derivatives through order one in
$
             abs(x)<=2r, quad abs(y),abs(z)<=2s
$
for sufficiently large $b$, except that we
allow a fixed absolute bound for the derivatives.
Indeed $d>=2$, and two derivatives of a
quadratic term already give bounded coefficients.
We keep $b$ fixed after the estimates on
this and the next page.

#pagebreak()
= Values over the axis

Along the first axis, for $0<abs(x)<=r$,
$
      abs(U(x,0,0)-x^d)<=abs(x)^d/4 , \
           abs(J(x,0,0))>=abs(x)^(2d-2) .                   quad (7)
$
For the first inequality use (1) directly.
The gradient of $P_d$ there is $d x^(d-1)e$
by maximality and homogeneity. The other
gradients together have norm at most
$
          C abs(x)^(d-1) sum_(k>=1) (d+k)^3 (r H)^k
                        <=abs(x)^(d-1)/4
$
by the first derivative estimate from
page three. Expanding the bilinear square
now gives (7).

By (6), for any $abs(k)<=r^d/2$ the equation
$
                       U(x,y,z)=k
$
has exactly $d$ roots in $abs(x)<r$ counted
with multiplicity, whenever $abs(y),abs(z)<=s$.
Define the holomorphic function
$
          B(y,z,k)=product_(U(x,y,z)=k, abs(x)<r) J(x,y,z)  quad (8)
$
using all those roots with their multiplicities.
For holomorphy, power sums of the $J$ values
are given by integrating powers of $J$ against
$U_x/(U-k)$ around $abs(x)=r$, with the usual
factor $1/(2 pi i)$. Use the Newton identities.

We have $abs(B)<=1$ and by (7)
$
              abs(B(0,0,k))>=(abs(k)/2)^(2d-2) .             quad (9)
$
In (9) each root has $abs(x)^d>=abs(k)/2$.
This lower bound degenerates at zero. We
next use harmonicity for that level.

#pagebreak()
= The initial coefficient

Write $l=d(2d-2)$. We claim
$
             abs([y^l] B(y,0,0))>=exp(-C d^3 log D) .      quad (10)
$
Indeed put $x=y a$ and let $y$ tend to zero.
On bounded $a$ sets the equation $y^(-d)U=0$
converges holomorphically to $P_d (a,1,0)=0$.
This has $d$ simple roots by the choice of
$f$. Each accounts for one root in (8) by
Rouché on disjoint small circles. These are
all $d$ roots, and
$
     y^(-2d+2) J(y a,y,0) -> J_d (a,1,0), \
                    J_d=grad P_d dot grad P_d .
$
Each limiting value at such a root has
modulus at least $exp(-C d^2 log d)$ by (1)
of the #ng after normalizing the vector.
The vector before normalization has norm at
least one. Taking the product proves (10).

On the unit bidisk now put
$
                 B_* (u,v)=B(s u,s v,kappa) .
$
This is bounded by one. There is some $u_0$
with $abs(u_0)<=1/128$ and
$
  abs(B_* (u_0,0))>=e^(-W_0), quad W_0=C_0 d^4 log D .       quad (11)
$
If $abs(kappa)<=exp(-C_1 d^3 log D)$ with
sufficiently large $C_1$, use (10) and Cauchy
at radius $s/128$ for the level zero, then
vary the level by $kappa$. The change costs
at most $C abs(kappa) r^(-d)$ by (8).
Otherwise use $u_0=0$ and (9).

#pagebreak()
= A choice of projection

Here we use only (11) and the bound by one.
There exist $rho,alpha$ as in (3) such that
$
    abs(B_* (u,v))>=exp(-C W_0 log W_0)
                               quad "when" \
        abs(u)=rho, quad abs(v-alpha u)<=c/W_0 .             quad (12)
$
Also we can require
$
              abs(B_* (u_0,alpha u_0))>=exp(-C W_0) .        quad (13)
$
We give the details because choosing a level
of $u$ first and estimating just the derivative
in $v$ could give exponentially small width.

Let $p=(u_0,0)$. On the Euclidean ball of
radius $1/4$ about zero the mass of the positive
measure
$
                         Lap log abs(B_*)
$
is at most $C W_0$, with the real Laplacian
in dimension four. Indeed the integral of the
absolute log on the ball of radius $1/2$ about
$p$ is at most $C W_0$ by the submean inequality
and (11). Test against a smooth cutoff supported
there and equal to one on the indicated ball.

At any zero in the ball of radius $1/6$ the
mass on a ball about that zero of radius
$0<a<1/20$ is at least $c a^2$. To see this
take spherical means of the logarithm about
the zero. Their derivative in log radius
is at least one by Jensen on complex lines
through the zero, as checked next.

#pagebreak()
= The excluded circles

More explicitly, average the circle means
on all such lines with unitary invariant
probability. Almost every restriction is
nonzero as a function by the first nonzero
Taylor form. On each such line the circle
mean increases by at least $log(b/a)$
between radii $a,b$ with $a<b$, by the
central zero. The spherical means are finite
at almost every radius by local integrability.
This proves the derivative assertion almost
everywhere, since the mean minus log radius
is nondecreasing up to null sets.

For a subharmonic function in four dimensions
the radial derivative of its spherical mean
equals the Laplacian mass inside divided by
the surface area at almost every radius.
This follows by testing the distributional
identity on radial functions, or by smoothing
and integrating the divergence formula over
a radius interval. It gives the lower bound
on page six, extending to every radius by
monotonicity of mass.

For $0<h<1/1000$ the zeros in the ball of
radius $1/8$ are thus covered by
$C W_0/h^2$ balls of radius $h$, by disjoint
balls of radius $h/2$ at a maximal separated
set. On the circles
$
            (u,alpha u), quad abs(u)=rho
$
in (3), the parameter $(rho,alpha)$ can be
recovered by the Lipschitz map
$(u,v) mapsto (abs(u),v/u)$ with absolute
constant. Each covering ball enlarged to
radius $4h$ can therefore affect a volume
at most $C h^3$ in these three real parameters.
Choose $h=c_2/W_0$ sufficiently small to
exclude at most a quarter of the choices.

#pagebreak()
= Lower bound near the selected circle

To obtain (13), apply the submean inequality
to $log abs(B_* (u_0,alpha u_0))$ on the disk
of possible $alpha$, using (11) at zero.
Thus the integral mean of the negative log
is at most $W_0$. Exclude at most another
quarter of the choices by requiring (13)
with $C=4$. Take any remaining parameters.
For $abs(u)=rho$, $abs(v-alpha u)<=h$,
the distance from $(u,v)$ to any zero is
at least $h$. For zeros outside the ball on
page seven this follows by the size of the
parameters.

On the complex line from $p$ to $(u,v)$
take the disk of radius $1/2$ centered at $p$.
By (11) and Jensen, $B_*$ has at most $C W_0$
zeros with multiplicities in the concentric
disk of radius $1/3$. Divide out Blaschke
factors on a radius between $1/4$ and $1/3$
with zero-free boundary. The remaining function
is zero-free, bounded by one, and of modulus
at least $exp(-W_0)$ at $p$. Harnack applied
to its negative log gives a lower bound
$exp(-C W_0)$ in modulus at $(u,v)$, within
$1/8$ of $p$. Each removed factor has modulus
at least $c h$ there by the distance just
proved. This gives (12), including directly
the case $(u,v)=p$.

Throughout the proof this argument is applied
to a scalar *product* of gradient squares.
Its zeros can move many times as the plane
changes. The volume estimate controlled all
these motions at once.

#pagebreak()
= The second boundary

Take $q=h/8$. Then $abs(y)=s rho$,
$z=alpha y+s q t$, $abs(t)<=4$ are in
the range of (12) after division by $s$.
Thus at every root $x_i$ used in (8),
$
                 abs(J(x_i,y,z))>=exp(-C W_0 log W_0) .     quad (14)
$
This follows because the other factors
are bounded by one.

We give the passage to arbitrary $x$ with
no factor of $d$ in the exponent of (14).
For fixed $y,z$ on this boundary put
$
    B_a=product_(U(x,y,z)=kappa+a, abs(x)<r) J(x,y,z)
$
as a function of $a$. It is holomorphic and
bounded by one
on $abs(a)<=r^d/4$ by page four. Its value at
zero satisfies (12). Thus for
$
              abs(a)<=exp(-C' W_0 log W_0)
$
it still satisfies half that lower bound
in modulus, by Cauchy, taking $C'$ sufficiently
large. At any $x$ with $abs(x)<r$ and
$U(x,y,z)-kappa$ this small, use this value
as $a$. Then (14) holds for $x$ with an
increased constant.

On $abs(x)=r$ use (6) directly. This proves
(5) by increasing the absolute constant in
$W$, since $log W_0<=C log D$. Also $q>=D^(-C)$.
The use of the product at a *varying* target
in this step avoids a loss from inverting a
multiple root.

#pagebreak()
= Counting the roots in a plane

The boundary estimate implies properness
over the indicated open target bidisk.
Every fiber there is finite since a compact
analytic subset of an affine open set is
finite. The total degree, counting local
multiplicity, is constant by conservation
of number, also as $t$ varies in its disk.
Indeed (4) does not vary in these coordinates
and the boundary misses every target
throughout. We bound the degree at $t=0$.

At this plane use
$
                 b(u)=B_* (u,alpha u) .
$
Its number of zeros in $abs(u)<rho$,
counted with multiplicity, is at most
$C W_0$ by (13) and Jensen about $u_0$ on
the disk of radius $1/2$. This is the
intersection count in (4).

To verify the last equality, perturb the
pair of targets slightly to generic values
$(a_1,a_2)$ for $(U-kappa,J)$. The product
over $U=kappa+a_1$ of $J-a_2$ varies
holomorphically in these targets by page
four. Its zero count is unchanged by (12).
Take the values regular for the pair and
avoid images of $U_x=0$ on this plane.
This last set in the domain is a proper
analytic subset by (6), so its image has
four-dimensional volume zero, by countable
smooth charts. At each preimage the first
equation solves for $x$ and the second
equation on that graph has a simple zero
in $y$ by regularity. Thus the product counts
one for each preimage, including those with
the same $y$. This proves the equality and
the theorem, increasing $C$ in (3) if needed.

#pagebreak()
= Motion near the pair

Here is the sign consequence. Fix $A>=1$.
For $n$ tending to infinity suppose
$
 ell=log(n+2), quad D<=n^A, quad 0<E<=n^A, quad
                    d^4 ell^2=o(E) .                       quad (15)
$
Take (1), with $abs(kappa)<=r^d/4$ as above.
Use at most $n$ polynomials $G_i$ of degree
at most $n^A$, bounded by $n^A$ on
$norm(Y)<=1$. Take continuous data
on a compact bordered Riemann surface,
with holomorphic $Y$ in the interior, satisfying
$
 norm(Y)<=D^(-C_2), quad norm((U-kappa,J))_infinity<=e^(-E), \
 v_i^2=G_i (Y)!=0, quad
               #sym.hash {i:abs(v_i)^2<n^(-A)}<=3 .          quad (16)
$
Here $C_2$ is a sufficiently large absolute
constant.

*Corollary.* Given any one open half-plane
through the origin per $v_i$, there is a list
of at most
$
                    exp(C sqrt(n) ell^(7/2))
$
such packets. At any interior point meeting
the given packet, harmonic measure of the list
at the boundary is at least
$
                    exp(-C sqrt(n) ell^(5/2)) .
$
Here $C$ can depend on $A$. The list can
depend on the equations and parameters but
is common to all such surfaces.

Thus the second equation may be accurate to a
power of the error in the first, using the
weaker precision for $E$. Neither the projection
nor this conclusion needs an inner mode test
as in the #ac.

#pagebreak()
= Constructing the algebraic model

Use the coordinates of (3), (4) and the map
$
                 (x/r,y/(s rho),t), quad
                    t=frac(z-alpha y,s q) .
$
Its maximum norm is at most one on (16) by the
lower bounds for $q,r,s,rho$. The whole closed
polydisk of radius three maps back into
$norm(Y)<=1$.

Truncate $U$ through degree $ceil(n^(A+2))$
and form the corresponding gradient square.
On the closures of (4) for $abs(t)<=4$,
the pair changes by at most $e^(-2E)$ for
large $n$, by the interpolation bound and
geometric tails on page three. By (15) this
is negligible in (5). Multiply both truncated
equations, with $kappa$ subtracted as in (2),
by $exp(3 W log D)$. The resulting polynomial
map is finite proper in the transverse bidisk
over the unit target bidisk with degree $M$
by the straight homotopy and (5). The image of
any actual point has maximum norm at most
$e^(-E/2)$. Thus if there is any such point,
$M>=1$.

Take the zeros of this scaled pair in the
transverse bidisk as the model. They form
finite covers with multiplicities over
$abs(t)<4$, of total degree $M$ over the
base. For clarity, local properness in all
three coordinates follows from the uniform
boundary bound. The joint zero set here is
purely one-dimensional by the dimension
bound for two equations and finiteness in
the planes. In particular each component
projects nontrivially.

#pagebreak()
= Multiplicities in the model

The total algebraic degree of the curves
meeting this open chart is polynomial by
Bézout. Indeed any common hypersurface factor
misses the chart by purity. Remove such
factors before taking the intersection bound.
On the normalization above $abs(t)<4$ the
chart selects whole components of the
preimage of that disk, by (5) with the
truncation error. A path leaving the chart
would have to cross its transverse boundary,
also if it went to infinity.

At a generic point of each curve give it
the local multiplicity of the intersection
in a transverse fiber. This is constant
along a smooth sheet away from other sheets
and ramification by conservation of number
on a small isolating bidisk. Such generic
multiplicities therefore give fixed weights
on the selected covers. At exceptional fibers
use their weighted local degrees. The same
conservation argument at every isolated
point of the fiber shows that this counts
exactly the roots of the finite map with
their multiplicities.

Apply the last page of the #dp with budget
$B=E/5$ and with both root bounds equal to
$M$. Indeed $W ell=o(B)$ by (15) and the
degree and sector exponents there can be
fixed depending only on $A$. The $G_i$ stay
polynomial after the linear change, and (16)
allows increasing the exponent in its last
condition. The open half-plane observation
on pages four and five there applies by the
polynomial sign bound. The up to three
unrestricted output labels can be covered
by a constant number of half-plane choices
since the roots in (16) do not vanish.
This proves the corollary.
