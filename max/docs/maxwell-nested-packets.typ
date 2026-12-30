#set document(title: "Two rows of radicals with a linear first equation")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pc = link("maxwell-packet-curves.typ")[packet curve estimate]
#let pa = link("maxwell-packet-area.typ")[angular area estimate]
#let arg = math.op("arg")
#let deg = math.op("deg")
#let ii = math.upright("i")
#let ord = math.op("ord")
#let Re = math.op("Re")
#let DD = math.bb("D")

= Two rows of radicals

In complex variables $x,y$ use $m$ square roots
depending only on $y$. Let $A,B$ be sums of
products of these roots with rational coefficients
in $y$. Use a first equation linear in $x$,
$
                            B(y)x=A(y).
$
In the second equation allow all these roots and
another $k$ roots depending on *both* $x$ and $y$.

*Result.* For bounded degrees in $x$ of the new radicands
we count
all $2^m$ choices for the first group and one
angular packet for the second group at total cost
$2^m$ times a polynomial. There is no rank
restriction on the second row. For $m=k$ with
polynomial input degrees and term counts this
gives base $sqrt(2)$ in the total number of labels.
No size, separation or arithmetic condition is
imposed on the coefficients.

The #pc already gives a bound with $4^m$ in
place of $2^m$ when counting in a fixed packet
for both groups. Its complex contour argument
pays a product of two meromorphic degrees. Here
the first cover is a union of multiquadratic curves
and we can replace that product by a linear cost.

The main point is a local estimate for an
*arbitrary* meromorphic function on such a cover.
The sum of the gradients of its log modulus in
one disk over all sheets costs its degree times
a polynomial in $m$. To prove this we reduce to
a convolution on the group of signs. We then use
annuli of arbitrary length to reach all scales.

#pagebreak()
= Precise count

Take integers $m,k,M,b>=1$. Use
$
       r_i^2=q_(i)(y), quad s_l^2=Q_(l)(x,y)
$
with rational radicands of numerator and denominator
degrees at most $b$. Assume also that the degrees
in $x$ of the numerators and denominators of the
$Q_l$ are at most $a>=1$. Here it is only $a$
that we keep fixed. The equations are
$
 B x-A=0, quad
      sum_j h_j (x,y) r^(gamma_j) s^(beta_j)=0,               quad (1)
$
where $A,B$ are each sums of terms
$c(y) r^gamma$. Use at most $M$ terms per sum,
binary exponents and rational coefficients of
degrees at most $b$. Degrees of polynomials in
two variables are total degrees. The products
use one exponent per label.

Work off all radicand zeros and all displayed
denominator zeros. For fixed units $alpha_l$ use
the open packet $Re(alpha_l s_l)>0$, leaving
the $r_i$ free. Count lifted solutions, so even
sign choices producing identical equations count
separately.

*Theorem.* The sum of local complex intersection
multiplicities of the isolated solutions of (1)
is at most
$
                 2^m (2+m+k+M+b)^(C(a)).                      quad (2)
$
This applies also if additional tests on the $r_i$
are imposed. By isolated solutions we always mean
isolated as complex zeros before any angular
tests. In particular we include multiple roots.
We use the usual local branches of all radicals
at such points. The result permits a vanishing
coefficient of $x$, even one vanishing identically
on a component. The last pages apply the estimates
below to these data and give an example.

#pagebreak()
= The first cover

Use a sphere with coordinate $y$. Off the zeros
and poles of the nonzero rational $q_i$ the choices
of $r_i$ form an unramified cover of degree
$
                   d=2^m, quad G=bb(F)_2^m .
$
Here $G$ acts by changing the signs, freely and
transitively on each ordinary fiber. Use all
choices even when the cover is disconnected.
Complete at the omitted points by the usual
local power maps and call the compact surface $Y$.
The action extends to it. We use degree on $Y$
to mean total pole order over all components.

For reusable estimates let $N>=2+m$ bound all
degrees of the $q_i$. Call a function $T$ on $Y$
of the following form a *sparse quotient*. On
a union of components write
$
       T=frac(sum_j c_(j)(y) r^(gamma_j),
               sum_j e_(j)(y) r^(delta_j))
$
with at most $N$ terms per sum, binary exponents
and rational functions of degrees at most $N$.
Use this formula where neither sum vanishes
identically, taking meromorphic continuation.
On the other components we can just set $T=1$.

Throughout the reusable estimates, *polynomial*
means bounded by $N^C$ for an absolute $C$, which
may increase on each use. In particular
$
                          deg T<=N^C d .                       quad (3)
$
Indeed each coefficient has degree at most $N d$
and the roots have degrees at most $N d$ by their
squares. Sum the possible poles of the numerator
and the zeros of the denominator. We emphasize
that polynomial bounds themselves do not include
a factor $d$.

#pagebreak()
= Two estimates on the first cover

For a meromorphic function $P$ nonzero on each
component, write $D=deg P$. We will prove
$
           integral_Y abs(dif arg T and dif arg P)
                         <= N^C D .                            quad (4)
$
Omit the finitely many poles and zeros, and use
absolute density. Equivalently one can replace
both arguments by log moduli since both real
differentials are then rotated by the same right
angle. The bound is independent of all the
coefficients, even those defining $P$. Compare
the #pa, which bounds angular area for two
rational functions on the zero curve of one row.

The second estimate is a count on $Y$. Use at
most $N$ sparse quotients $T_l$ and at most $N$
terms in
$
       s_l^2=T_l, quad F=sum_j H_j product_l s_l^(beta_(j l)),
                       quad beta_(j l) in {0,1}.
$
The $H_j$ are arbitrary meromorphic functions
of total degree at most $N d$ each. Use the open
set off the coefficient poles and the zeros and
poles of the $T_l$. For fixed phases $alpha_l$
of modulus one and $0<eta<=1/4$, count isolated
zeros subject to
$
                        abs(arg(alpha_l s_l))<=pi/2-eta
$
using principal arguments. We claim that with
multiplicity the count is bounded by
$
                          (N/eta)^C d .                        quad (5)
$
We may keep any union of components. In (1) we
will remove the need for $eta$ by using that
all the new radicands come from two variables.

#pagebreak()
= The discrete estimate

We start the proof of (4). On $G$ write $K$ for
convolution by a probability $k_g$, so
$
             K h=sum_g k_g tau_g h, quad
                    tau_g h (x)=h(x+g) .
$
Use the sum norm $norm(h)_1=sum_x abs(h(x))$.
For every $h$ we have
$
   sum_g k_g norm(h-tau_g h)_1
          <=C(1+m)^2 norm((I-K)h)_1 .                          quad (6)
$
No lower bound on a positive $k_g$ is required.

For each real character $chi$ of $G$ the eigenvalue
of $I-K$ is
$
              lambda_chi=2 sum_(chi(g)=-1) k_g .
$
Order the characters by nondecreasing eigenvalue
and take a basis greedily in this order in the
dual vector space over $bb(F)_2$. For $g!=0$
with $k_g>0$ put
$
                 r_g=min_(chi(g)=-1) lambda_chi>0 .
$
The first character detecting $g$, meaning
$chi(g)=-1$, must have entered the basis, since all
previous characters were one on $g$. Thus if
we assign each $g$ to that basis member the sum
of the assigned masses $k_g$ is at most half its
eigenvalue. This proves
$
                    sum_(g!=0,k_g>0) frac(k_g,r_g)<=m/2 .     quad (7)
$
The basis can contain characters with eigenvalue
zero, but these have no assigned mass.

#pagebreak()
= Integrating the walk

Write $p_t$ for the convolution kernel of
$exp(-t(I-K))$ at $t>=0$. This is a probability,
as is seen by expanding $e^(-t) exp(t K)$. For $g$
as in (7), Parseval and Cauchy–Schwarz give
$
        norm(p_t-tau_g p_t)_1
                 <=2 min(1,sqrt(d) e^(-r_g t)) .
$
Indeed the Fourier transform of the difference
at $chi$ is $(1-chi(g))e^(-lambda_chi t)$, using
the sum transform. The nonzero terms are bounded
by $2e^(-r_g t)$, and the other bound just uses
the total masses.

Consequently the time integral is at most
$C(1+m)/r_g$. Put $b_0=(I-K)h$. The identity
$
        h-tau_g h=integral_0^infinity
                      (p_t-tau_g p_t) ast b_0 dif t
$
follows by integrating the derivative of the
semigroup. Indeed the limit at infinity only
retains characters with zero eigenvalue and
these are invariant under this translation.
The convolution uses counting measure. Taking
the sum norm and applying (7) now proves (6).

This argument will allow the effective step
probabilities to be very small in some directions.
In the application the probabilities come from
harmonic extension on the surface outside a set
of disks, and are not prescribed in advance.

#pagebreak()
= Gradients over one disk

Take a disk downstairs avoiding the branch set,
with a neighborhood of its closure also unramified.
The coordinate can be any conformal disk coordinate,
common to all lifts. Use the unit disk and label
its lifts by $a in G$ compatibly with the action.
Put $u=log abs(P)$ and write $u_a$ for its value
on lift $a$. We claim
$
          sum_a integral_(abs(z)<1/2) abs(nabla u_a) dif A
                       <=C (1+m)^2 D ,                         quad (8)
$
with ordinary planar area in the disk coordinate.
The normalization to radius one matters. The
bound is for all lifts together.

Assume the boundary circles miss poles and zeros
of $P$. The general case follows by increasing
the radius slightly within the available chart,
choosing a regular circle and rescaling. Write
$f_a$ for the smooth boundary values. On the
union of circles use measure $dif theta/(2pi)$
on each, with summation across circles. Write
$Pi f$ for the vector of circle means, also viewed
as a function constant on each circle. Thus
$norm(Pi f)_1<=norm(f)_1$ in the sum convention.

Extend any smooth real boundary data harmonically
to both the disks and the complementary surface,
separately. Write $L$ for the sum of the two
outward normal derivatives. Use the disk coordinate
metric in collars of the circles, extended to any
smooth conformal metric elsewhere. Each component
of $Y$ has a disk. We use the ordinary smooth
Dirichlet problem on compact surfaces with smooth
boundary. Green's identity gives symmetry of $L$
and nonnegative quadratic form. The operator
commutes with changes of sheets by $G$.

#pagebreak()
= Sweeping charges to the boundary

For the given $f$ we have
$
                             norm(L f)_1<=2D .                  quad (9)
$
Indeed if $v$ is a smooth boundary test of absolute
value at most one, its harmonic extensions $V$ on
both sides have the same bound. By symmetry and
Green's formula,
$
 integral v L f=integral f L v
       =frac(1,2pi) integral_Y nabla u dot nabla V
       =-sum_p ord_p (P) V(p) .
$
Here the first two integrals use the boundary
measure and the surface integral uses the chosen
metric on the two sides. At the finitely many
singularities one can remove small disks and use
the local logarithmic expression for $u$. The
total absolute order is $2D$. This proves (9).

For $tau=1/2$, two facts about $L+tau Pi$ will
be useful. For all smooth real boundary functions
$v$,
$
           tau norm(v)_1<=norm((L+tau Pi)v)_1 .                quad (10)
$
Also, if $(L+tau Pi)v>=0$ then $v>=0$. To see the
second assertion take a minimum point. The exterior
harmonic extension has nonpositive outward
derivative there. The disk Poisson kernel at
radius $r$ is bounded below by $(1-r)/(1+r)$
with respect to normalized measure. Thus the
interior outward derivative at a minimum is at
most $tau(v-Pi v)$ there, by taking the limit of
the radial difference quotient. A negative minimum
is therefore impossible.

#pagebreak()
= The sum norm inequality

For (10), split $L$ into the two normal derivative
operators. The exterior one paired with
$"sign"(v)$ gives a nonnegative integral. Indeed
use a smooth increasing approximation to sign
composed with the harmonic extension as test in
Green's formula. The interior contribution to
that formula has the nonnegative sign because
the derivative of the approximation is nonnegative.
Pass to the limit by dominated convergence.

For the disk operator, denote the Poisson average
at radius $r$ by $P_r$. On each circle the integral
of $v-P_r v$ against $"sign"(v)$ is
$
   1/2 integral integral
   ("sign"(v(x))-"sign"(v(y)))(v(x)-v(y))
                               P_r (x,y) .
$
Here we use normalized product measure and the
Poisson kernel. The integrand is nonnegative.
Replace the kernel by its lower bound
$(1-r)/(1+r)$, divide by $1-r$ and pass to
the limit. The disk operator paired with sign
is at least $tau$ times the same pairing for
$I-Pi$. Adding the contribution of $tau Pi$
gives (10).

Thus (10) holds without controlling the behavior
of the surface outside the disks. To use the
discrete estimate we next solve the boundary
equation only for data constant on each circle.
We include the solvability argument to allow a
disconnected cover and arbitrary exterior geometry.

#pagebreak()
= Constant data on each circle

Consider the space of smooth boundary functions
$v$ for which $L v$ is constant on each circle.
This space has dimension $d$. In fact the possible
vectors $c=L v$ have sum zero on each connected
component of $Y$ by Green's identity. The kernel
of $L$ consists of the constants on components,
by the energy identity. It remains to realize
every such $c$.

For this use a continuous potential harmonic on
both sides, with sum of outward derivatives $c_a$
on each circle. Start with
$
                       c_a min(0,-log abs(z))
$
in its collar, cut off smoothly outside a smaller
collar. This has the indicated jump at the circle.
Its ordinary Laplacian on the two sides extends
to a smooth function on $Y$ since it vanishes
near the circle on both sides. The integral of
this smooth part on any connected component is
$2pi$ times the sum of $c_a$ there, by the
divergence theorem, hence zero. Subtract a
smooth solution of the Poisson equation for this
smooth part on each compact component. Here we
use the standard solvability of the Laplacian on
smooth functions of mean zero on a closed surface.
The subtraction leaves the jumps unchanged and
makes the functions harmonic on the two sides.
Their common trace gives the required $v$.

Now $L+tau Pi$ maps this $d$-dimensional space
injectively by (10) to the $d$-dimensional space
of constant data on the individual circles. Thus
for any vector $h$ on $G$ we can solve uniquely
$
                        (L+tau Pi) v=tau h .
$

#pagebreak()
= Reducing to a convolution

Write $J h$ for this solution $v$. The minimum
principle on page eight makes $J$ positive, and
$J 1=1$. By uniqueness it commutes with sheet
translations. In particular $K=Pi J$ is convolution
on $G$ by a probability $k_g$. More explicitly,
at each angle we have
$
    (J h)_a (theta)=sum_g k_g (theta) h_(a+g), quad
    k_g (theta)>=0, quad sum_g k_g (theta)=1 ,
$
with the mean of $k_g (theta)$ equal to $k_g$.

For our original $f$ take $h=Pi f$. Then
$
               (L+tau Pi)(f-J h)=L f .
$
By (9) and (10),
$
       norm(f-J h)_1<=4D, quad norm((I-K)h)_1<=4D ,
$
the second by taking means. Consequently
$
 norm(J h-h)_1<=sum_g k_g norm(h-tau_g h)_1
                             <= C (1+m)^2 D
$
by (6), and hence
$
                    norm(f-Pi f)_1<=C (1+m)^2 D .            quad (11)
$

On the inner half disk the harmonic extension of
$f_a$ has gradient bounded by a constant times the
mean absolute oscillation about its circle mean,
by the disk Poisson formula. For $u_a$ itself
one adds, per zero or pole $p$ in this disk chart,
its signed order times
$
                  log abs(frac(z-p,1-overline(p)z)).
$
Each such Green function has gradient of bounded
integral on the inner half disk, uniformly in $p$,
by integrability of inverse distance. Summing gives
(8), since the total absolute order is $2D$.

#pagebreak()
= Local bounds for the sparse function

For $T$ on page three put $v=log abs(T)$. We use
two kinds of charts, affine disks in $y$ and
annuli with $y=p+c z$ or $y=p+c z^2$, $c!=0$.
Take them away from all zeros and poles of the
$q_i$, with single-valued continuations of each
root in the chart. Take an arbitrary such lift.
On every disk or circular annulus in the chart,
the valence of $T$, if nonconstant there, is at
most polynomial for all levels, with multiplicity.

First multiply both sums by a common polynomial
denominator of their rational coefficients. This
gives holomorphic sums in the chart, of coefficient
degrees $O(N^2)$ even after substitution. Each
cleared level equation uses at most $2N$ terms.
The #pc on the sphere bounds its isolated zeros
in each packet by a polynomial. At a level of the
quotient the equation counts at least the needed
order, also at a common zero of the two sums.

Only polynomially many packets are needed here
for a *single continuation*. For a finite sample
rotate each cut so all sample roots avoid both
the cut line and its perpendicular. Thus their
squares avoid both rays of the enlarged cut.
The cut equations for their squares can be
enlarged to real polynomial zero sets of polynomial
degree after clearing denominators. Use the
imaginary part of a rotated square, ignoring
constant radicands. Their complement in the disk
or annulus has polynomially many components by
the fixed-dimensional real algebraic bound, as
on page fifteen of the #pa. On each component
the signs relative to the rotated half-planes
are constant. This proves the valence claim
with no restriction on the length of an annulus.

In particular the total absolute order of zeros
and poles in one such chart is polynomial, using
also the reciprocal.

#pagebreak()
= Local gradients for the sparse function

On one lifted disk of radius one we have
$
                      integral_DD abs(nabla v) dif A<=N^C .      quad (12)
$
Use an affine disk in the chart coordinate,
rescaling to unit size. The estimate holds also
on a bounded disk in a logarithmic coordinate
inside an annulus, provided the exponential is
injective on the disk. In that case the annular
valence bound applies by restriction.

For a proof let $K>=1$ bound the valence. By the
area formula, on each unit strip in the values
of $v$ the Dirichlet integral of $v$ is at most
$2pi K$. With $m_0$ a median, the argument on
page eight of the #pa gives
$
      abs({abs(v-m_0)>l})<= C exp(-c l/K), quad l>=0,
$
where the left side is area. The argument applies
to a meromorphic function since the truncations
of the logarithm are constant near its zeros and
poles. Explicitly, apply the disk Sobolev inequality
from that page to the truncation of $v-m_0-l$
between zero and one. Its squared $L^2$ norm
dominates the area above the next level and is
bounded by $C K$ times the area in the transition
strip. This gives geometric decay in integer
steps, also for $-v$. Cauchy–Schwarz on each of
the strips and summation give (12), since
$
              sum_(l>=0) sqrt(K) exp(-c l/(2K))<= C K^(3/2).
$
The case of constant $T$ is immediate.

We next record how to multiply the gradient
information in (8) and (12). A product of their
norms need not be integrable at a shared zero.
We use the exterior product itself there.

#pagebreak()
= A local exterior product

On a unit disk let $u,v$ be log moduli of
meromorphic functions, neither identically zero.
Let $M_u$ denote the sum of the absolute orders
of zeros and poles of the first, and put
$
               A_u=M_u+integral_DD abs(nabla u) dif A
$
and likewise for $v$. We use only finite such
quantities. On the concentric half disk
$
                    integral abs(dif u and dif v)<= C A_u A_v . quad (13)
$
Subtract from $u$ the log kernels $log abs(z-p)$
for all its singularities with their signed orders.
The remainder is harmonic and has gradient bounded
by $C A_u$ on the half disk. Indeed the gradient
of each subtracted kernel has bounded integral on
the disk, and the harmonic gradient satisfies the
mean value property. Use the same procedure for
$v$. This proves the estimate for all products
with at least one harmonic part.

For distinct $p,q$ the two kernels alone satisfy
$
     integral_CC abs(dif log abs(z-p) and dif log abs(z-q))
                         <=4pi^2 .
$
The density equals the absolute angular density.
Given the two arguments, the two rays meet at
most once unless they lie in a common line.
This exceptional set has zero angular area.
Use change of variables on the regular locus.
For $p=q$ the exterior product vanishes. Summing
with the absolute orders proves (13).

In particular above any unramified affine disk
avoiding the zeros and poles of the $q_i$, on
the concentric quarter disk the sum of (13) over
the lifts for $u=log abs(P)$ and $v=log abs(T)$
is at most $N^C D$. Apply (13) on the half disk
after rescaling, using (8), (12) and the order
bounds. All radius ratios here are absolute.

#pagebreak()
= A cylinder estimate

Use $z=e^(t+ii theta)$ with $theta$ modulo $2pi$
and $a<t<b$, where $b-a>6$. For $u,v$ log moduli
as before, use absolute order sums $M_u,M_v$ over
the cylinder. Put
$
  E_u=M_u+integral_(a<t<a+2 " or " b-2<t<b) abs(nabla u)
                                          dif t dif theta
$
and similarly $E_v$, using the flat coordinates.
Then on the shortened cylinder $a+3<t<b-3$
$
                  integral abs(dif u and dif v)<= C E_u E_v .  quad (14)
$
There is no factor $b-a$.

For a singularity at $p=e^(s+ii phi)$ subtract
its signed order times $L_p=log abs(z-p)$.
On any strip of length two this kernel has
bounded gradient integral. More precisely
$
   nabla L_p=(bold(1)_(t>s),0)+R_p, quad
            integral abs(R_p) dif t dif theta <= C
$
even over the full infinite cylinder. For
$abs(t-s)>=1$ expand using the smaller exponential
divided by the larger, so that the error decays
as $O(e^(-abs(t-s)))$. Within distance one of
$s$ use translation and rotation to put $p=1$,
leaving only an integrable inverse distance
singularity on a fixed bounded cylinder.

The remainder $h$ after the subtractions from
$u$ is harmonic with end gradient integrals at
most $C E_u$. On the shortened cylinder its
gradient has the form
$
                      nabla h=(c,0)+R, quad
      abs(c)+norm(R)_infinity+integral abs(R)<=C E_u .          quad (15)
$
We give the details of this assertion.

#pagebreak()
= The constant mode

The function $partial_t h-ii partial_theta h$
is holomorphic in $t+ii theta$ and periodic.
Choose left and right slices in the two end
strips with angular integrals of its absolute
value at most $C E_u$, by averaging. Its constant
Fourier coefficient is real since the angular
derivative of $h$ has zero mean. It is bounded
by $C E_u$. The coefficients of positive index
$j$ at any interior slice are those from the
right slice multiplied by $e^(-j l)$, for $l$
the distance to that slice. This follows by the
Laurent expansion in $z$. Negative indices use
the left slice and their absolute indices for
the same decay.

On the shortened cylinder the distances to
both chosen slices are at least one. Summing
the geometric series gives the two bounds on
the error in (15), including its integral over the
whole shortened cylinder. This is where the
length independence enters.

Two harmonic remainders now meet the bound
(14) since the two constant radial vectors have
zero exterior product. A harmonic remainder
against a single log kernel costs $C E_u$ for
the same reason. Use the bounded gradient of
the remainder against $R_p$ and its integrable
error against the radial step. Finally the
kernel pairs themselves cost at most $4pi^2$
each by page fourteen since the absolute exterior
product is unchanged by conformal coordinates.
This proves (14).

These estimates also apply by exhaustion at an
infinite end when the end-strip bounds are uniform
at the truncations. We will have this uniformity
from the disk estimates on the covering surface.

#pagebreak()
= A cover at all scales

Let $Z$ be the finite zeros and poles of the
$q_i$ in the $y$ plane, adding zero as an extra
point if necessary to make the list nonempty.
Its size is polynomial. We omit these points and
infinity in the integral. For every $p in Z$ use
the real coordinate
$
                       t=log abs(y-p).
$
Mark the closed intervals of radius twenty about
$log abs(p-q)$ for all $q in Z$ other than $p$.

Use the full circular annuli of the complementary
intervals, which contain no points of $Z$. In
the integral we need only their parts at distance
greater than eight in $t$ from each finite end.
We can cover the rest using polynomially many
disks of the kind on page fourteen, as follows.

For any $y$ still to be covered choose a nearest
$p$ in $Z$. Then $abs(y-p)$ must lie between
$e^(-28) abs(p-q)$ and $e^28 abs(p-q)$ for some
$q!=p$ in $Z$, or one of the retained annuli
would apply. On this part for each pair, use
centers with nearest point $p$ and disks of radius
$e^(-28) abs(p-q)/2$. Their closures avoid $Z$.
A bounded number of their concentric quarter
disks suffice, by taking separated centers within
the indicated outer radius. The large ratio here
is absolute. This gives the claimed disk cover.

The disks therefore cost at most $N^C D$ in all
by (13). There are also only polynomially many
of the complementary annuli. It remains to bound
each uniformly in its length.

#pagebreak()
= Summing over lifted cylinders

Above one unramified annulus the monodromy is a
translation of $G$. It has order $e=1$ or $2$.
Each lifted cylinder therefore has a coordinate
$z$ with $y=p+z^e$. The flat coordinates for the
estimate (14) map by dilation by $e$ to the log
radius and angle downstairs. The discarded margins
of eight downstairs allow margins of at least four
in the lifted coordinates.

For infinite ends truncate the base interval at
finite values and use the same margins. We can
ignore intervals with no retained part. For all
others the lifted length is greater than eight.
Use $u=log abs(P)$ and $v=log abs(T)$. In any of
these lifted cylinders $E_v<=N^C$. Indeed use
the valence estimate on page twelve for orders,
and (12) for the gradients on the end strips.
One can cover each such strip in the log coordinate
by an absolute number of disks of fixed small
radius in the available charts.

For precision at an endpoint, take the cylinder
in (14) after first trimming half a unit at each
end in lifted coordinates. It still contains the
required retained part after the further trimming
in (14). The length after this first trim exceeds seven.
The fixed small disks can be taken with radius
$1/8$ or smaller so they too stay inside the
untrimmed annulus.

For the other function, over all lifts of this
annulus we have $sum E_u<=N^C D$. The absolute
orders sum to at most $2D$. For the gradient
estimates cover the two end strips downstairs
in logarithmic coordinates by a bounded number
of small disks, using the inner halves and all
their lifts in (8). The dilation factor is at most
two. Thus (14) gives $N^C D$ over the annulus,
uniformly in the truncations. Exhaustion and
summation prove (4).

#pagebreak()
= Returning to zero counts

We now prove (5). The genus summed across the
components of $Y$ is at most $N^C d$. Indeed
the total degree is $d$, there are at most $d$
components, and branching is confined to at most
$2m N$ points on the sphere. Apply Riemann–Hurwitz
using ramification at most $d$ above any one point.

Take any finite sample of isolated zeros in (5).
Shift $F$ by a small generic constant, adding at
most one term. On small disks about the sample,
Rouché's theorem recovers all multiplicities.
We can use a margin $eta/2$ after this perturbation.
On the compact cover obtained by adjoining all
$s_l$ the shifted sum is meromorphic. Choose the
constant to avoid identically zero branches and
to avoid zeros at points over any $T_l$ zero or
pole or any coefficient pole. This excludes just
finitely many values since a genuine pole remains
a pole. We keep the notation $F$ for this sum.

Work separately on each connected component of
$Y$. For every nonconstant $T_l$ keep the sector
in its values specified by
$
                -pi+theta_l^- < arg(alpha_l^2 T_l)
                                  <pi-theta_l^+ ,              quad (16)
$
where each $theta_l^plus.minus$ is chosen in the
interval $(eta/4,eta/2)$. This retains the new
sample. On the sector use the root with
$Re(alpha_l s_l)>0$. Constant radicands with a
sample give just one holomorphic choice and need
no cut. On a component with only constant
radicands the ordinary pole bound for the sum
suffices. We choose all cut parameters for the
other components by averaging.

#pagebreak()
= Which functions vary along the cuts

On a component fix a maximal linearly independent
list of terms $f_1,...,f_p$ of the shifted sum,
over the constants as germs. It works everywhere
by continuation, since changes of radical choices
only multiply individual columns by signs. Write
$u_j$ for the radical monomial in $f_j$. For the
cut coordinate $a=T_l$ on a nonconstant component
put
$
 W_0=1, quad W_j=det[partial_a^t f_i]_(0<=t<j,1<=i<=j),                          B_(j,a)=frac(W_j,product_(i<=j)u_i).
$
By the Wronskian argument of the #pc these are
nonzero as germs, and each $B_(j,a)$ is meromorphic
on the component of $Y$. Their degrees summed
over all components, indices and coordinates
are at most $N^C d$. To see the linear dependence
on $d$, set $D_0=sum_l deg T_l$ on that component,
and write $Pi_0$ for the degree of the common
polar divisor of its coefficients. The estimate
(7) of that proof reads
$
          deg B_(j,a)<=4j^2 (1+D_0+Pi_0+g)
$
with $g$ its genus. Sum this using page nineteen
and (3). When applying (4) to any index or
coordinate take the functions from the indicated
components together, setting absent entries to
one on the other components.

On cuts avoid the zeros and poles of these
functions except at the finitely many punctures
where the cuts end. Along an arc on such a cut
the variation of $arg W_j$ is at most the variation
for $B_(j,a)$ plus $j/2$ times the sum for all
the $T_l$. This uses the half angular derivative
of each square root.

#pagebreak()
= Choosing the rays

Choose all the angles in (16) independently
uniform in their intervals. Almost surely the
rays give regular level curves away from zeros
and poles, with pairwise transverse intersections
and no triple crossings. This follows from Sard's
theorem on the open sets for each list of up to
three angles. Each ray avoids any fixed finite
set wherever its coordinate is finite and nonzero.
Include here all the projected zeros of $F$, the
punctures to be removed and the exceptional
Wronskian points on page twenty.

For a meromorphic $P$ as in (4), the expected
total variation of $arg P$ over the full cut
for a coordinate $T_l$ is at most
$
      frac(4,eta) integral_Y abs(dif arg T_l and dif arg P).
$
This is coarea in local coordinates with $arg T_l$
as one coordinate. For the two cuts from any two
distinct labels, the expected number of crossings
is bounded by
$
       frac(16,eta^2) integral_Y abs(dif arg T_l and dif arg T_j),
$
by the ordinary area formula. The two rays for a
single label have no common points away from
punctures. The bounds allow constant coordinates
by omitting them on the corresponding components.

Apply (4) and the degree bounds on page twenty to
the list of needed $B_(j,a)$ and $T_j$. Thus for a
generic choice the combined crossing count and
the sum of the indicated angular variations can
be made at most $(N/eta)^C d$. We fix one such
choice. The estimates were for all rays before
restricting to boundary pieces.

#pagebreak()
= The argument principle

Delete small coordinate disks about the punctures
of page nineteen. Each ray in a nonconstant
coordinate has at most its degree many lifts,
by the unramified covering over the open ray.
Near a puncture with order $h!=0$ in that
coordinate, the ray has $abs(h)$ incident arcs
by the local power form. Each meets a small
coordinate circle just once by its nonzero radial
tangent. Other rays stay away unless also incident.
Thus the number of boundary pieces of the retained
region is at most $(N/eta)^C d$ by the crossing
bound, (3) and the bounds on the coefficient poles.

On a retained ray arc we use the ratio estimate
on page ten of the #pc. Parametrize by the ray
coordinate at constant speed. The total angular
variation of $F$ on the arc is at most
$
                p pi+5 sum_(j=1)^p integral abs(dif arg W_j).
$
The derivative of the coordinate has constant
angle. The estimate allows the constant linear
combination expressing $F$ in the chosen basis
to vary from arc to arc. The last two pages thus
bound the total ray cost by $(N/eta)^C d$.

At each puncture write the local coordinate as
$z$. In powers of $z^(1/2)$ every choice has a
leading term with exponent in $z$ between
$-b_p$ and zero, where
$
           b_p=max_j (H_j)_infinity (p)
                         +1/2 sum_l (T_l)_infinity (p).
$
This uses the generic shift. Hence on a small
circle the variation per unit of angle is at
most $b_p+o(1)$ uniformly over the finitely many
choices. Only disjoint pieces of this circle are
used, and $sum_p b_p<=N^C d$. The argument principle
on the retained region now proves (5), since it
contains the sampled zeros and has no poles.

#pagebreak()
= From a graph to the cover

Return to (1) and for now use simple solutions
with $B!=0$. On each component of $Y$ with $B$
not identically zero put
$
                         t=A/B, quad x=t(y).
$
Allow $t$ identically zero. The degree of this
meromorphic function in total is at most
$2^m$ times a polynomial in the input parameters,
by the proof of (3). Set $R=2+m+k+M+b$ for these
parameters.

For $Q_l$ of numerator and denominator degrees in
$x$ at most $a$, substitution gives a sparse quotient
$T_l=Q_l (t(y),y)$ with size $N<=R^(C(a))$ in the
notation of page three. Indeed multiply both
numerator and denominator by $B^a$. We get
linear combinations of $A^j B^(a-j)$, $0<=j<=a$,
with polynomial coefficients in $y$. Expanding
costs at most $(a+1) M^a$ terms on each side.
Reducing even powers of the $r_i$ uses just
products of at most $a m$ of the $q_i$ per term.
Thus the degrees also meet the stated bound.

Discard components entirely excluded by the
nonvanishing conditions in the graph. On the
others, take
$
                      H_j=h_j (t(y),y) r^(gamma_j).
$
Each is meromorphic of degree at most $R^C d$
in total, with no need to expand the coefficient
as a sparse expression. Indeed numerator and
denominator upon substitution have poles bounded
by $b$ times the sum of the polar divisors of
$t$ and $y$. The quotient has degree at most
the degree of this divisor by taking a generic
linear combination. The root products add only
polynomial times $d$. Thus all size conditions
for (5) hold after increasing $N$ as needed.

#pagebreak()
= From a packet to sectors

We need a fixed positive $eta$ for (5) despite
the arbitrary proximity of the selected roots
to the half-plane boundaries. Use that all
$s_l^2$ in (1) are rational functions in the
same two coordinates $(x,y)$.

For a finite sample, partition the angular circle
of each $alpha_l s_l$ into eight sectors of equal
width, with a small rotation chosen to miss the
sample on the boundaries. Each selected root
is within $pi/8$ of its sector center. There are
only polynomially many joint lists of sectors
that occur at sample points. Indeed when a selected
root meets a sector boundary, or a half-plane
boundary, the square meets a specified ray. In
the four real base coordinates take the polynomial
tests for the corresponding lines as on page
twelve, including also the denominator and
radicand exclusions. Ignore constant radicands
whose packet choice is fixed. The complement of
the tests has polynomially many components since
there are only $O(k)$ cuts of degrees $O(b)$.
The lists are constant on these components.
Even if a point lies on a superfluous part of the
test set, the list is attained off the test set
nearby by strictness. This uses neighborhoods in
the full base, with no equations imposed.

For each list use the new phases centering these
sectors, and apply (5) with $eta=1/4$. On the
graph, a simple solution is isolated for the
restricted row since the first equation solves
for $x$ and the two differentials are independent.
Distinct such solutions map to distinct counted
points with choices of roots. Summing over the
lists proves (2) for this part of the count.

#pagebreak()
= Vertical fibers and multiplicity

Given a finite list of isolated solutions of (1),
take small disjoint neighborhoods on the radical
cover inside the open packet. Shift the two rows
by generic small constants. The resulting solutions
in the neighborhoods can be taken simple by
Sard's theorem, and they recover the local complex
intersection multiplicities by conservation of
local degree. Each regular complex preimage counts
positively. The shifts merely add a term to each
row. Use $A$ for the shifted first numerator.

On a component of $Y$ with $B$ not identically
zero, we may require $A$ to avoid zero at all
admissible zeros of $B$ by genericity of the
first shift. This leaves just the graph argument.
On a component with $B$ identically zero, take
the shift so $A$ is not identically zero. The first
equation then forces a zero of $A$ on $Y$, with
at most $R^C d$ choices across all such components
by the same pole bound as in (3).

For each of these points $y$ with its chosen
$r_i$, the second equation in $x$ uses a single
packet on a sphere. Its isolated roots there
cost only $R^C$ by the #pc. Omit all fibers on
which any of the original nonvanishing conditions
exclude the whole fiber. An identically zero
branch of the second row cannot contribute a
simple joint solution on a vertical fiber.

This completes the proof of (2). In particular
the first equation need not define a global
single-valued function on the base, and the
result places no genericity hypotheses on the
unshifted data.

#pagebreak()
= Size of the estimate

For $k=m$ take $q_i=1+i y$ with the ordinary
positive integer index $i$, and for example
$Q_l=2+x+l y$. Use
$
     x=sum_(i=1)^m 2^(-i) r_i, quad
             y+epsilon sum_(l=1)^m (r_l+1)s_l=0
$
with $Re s_l>0$. At $epsilon=0$ take $y=0$ and
all $2^m$ sign choices for $r_i$. The corresponding
$x$ are distinct, since the first differing binary
weight exceeds the sum of the remaining weights.
They are all in $(-1,1)$, so every $s_l$ has a
positive real choice. These solutions are simple
since the first row has derivative one in $x$
and the second is $y$. Thus for every $m$ all
these distinct solutions persist for sufficiently
small nonzero $epsilon$.

The second row now has differences of parities
of rank $2m$ over $bb(F)_2$. Its constant parity
and the terms $s_l,r_l s_l$ give every basis
vector in the span of the differences. The first
row already has rank $m$. The example needs
exponential cost when all $r_i$ choices are
counted as in (2). It gives no such lower bound
in *one* packet for the first roots as well.

The main restriction of the proof is in the
first row. Its graph over a multiquadratic cover
allows us to prove (4) for the new radicands on
that cover. For two arbitrary rows with all
radicals mixed, adjoining signs in one row need
not produce this geometry. The count in one
packet for such a system remains open.
