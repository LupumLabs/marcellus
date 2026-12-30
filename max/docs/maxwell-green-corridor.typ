#set document(title: "A Green corridor for weak Coulomb charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let pref = "../proofs/Max/Hypotheses/PolyMax/"
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let core = link("maxwell-weak-core.typ")[weak core estimate]
#let dist = link(pref+"Annulus/Distance.lean")[marked distance bound]
#let calc = link("maxwell-diffuse.typ")[distance calculation]
#let split = link(pref+"Splitting/Strength.lean")[regularization theorem]
#let cant = link("maxwell-cantor.typ")[planar cluster obstruction]
#let disk = math.bb("D")
#let re = math.op("Re")
#let ii = math.upright("i")
#let grad = math.nabla
#let osc = math.op("osc")
#let ord = math.op("ord")
#let tng = math.cal("X")
#let tr = math.op("Tr")

= Two transverse derivatives and a weak tail

Let $p_i$ be $n>=4$ distinct real sites in the unit ball in
$RR^3$. Use the field and the five-dimensional columns
$
 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3), quad
 P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1) .
$
The strengths are real, with arbitrary signs. Let
$log n<=L<=J<=n$. Require least singular value at least
$exp(-L)$ for every four distinct columns, including lists
with $P_infinity$.

*Theorem.* There is an absolute constant $C$ with the following
property. For $1<=m<=n$ suppose
$
 exp(-L)<=abs(q_i)<=1 quad (i<=m), quad
 0<abs(q_j)<=exp(-C n L) quad (j>m). quad (1)
$
Call the first $m$ sites strong, the rest weak. Count isolated
off-site zeros $x$ of $F$ satisfying
$
                   norm(D F(x))>=exp(-J) . quad (2)
$
We use operator norm. The derivative is real symmetric with
zero trace, so its second largest singular value is at least
half its norm. No bound on the smallest is needed. The count is bounded by
$
              exp(C (J+sqrt(n L(m+L)))) . quad (3)
$

In particular for $L=A log n$ with $A$ fixed, $m=o(n/(log n))$
and $J=o(n)$, the bound is subexponential. The weak charges
can be arbitrarily small relative to one another.
The #core has no root restrictions but requires a gap with
an exponent exponential in $m$ in its basic form.

#pagebreak()
= Why one complex dimension helps

The #cant shows that a nonnegative plurisubharmonic test on
a full complex strength box, paid for by its total over the
complex solutions, can cost exponentially much at a single
physical root. The example uses motion of four strong charges,
giving two independent complex coordinates in which to change
the weak signs.

We *freeze* all the strong strengths. Two transverse field
equations then put nearby solutions very close to an algebraic
curve, except where a denominator or a transverse Jacobian is
too small. We use a Green function on the curve with these
regions removed. Its gradient lines lead from the selected
root toward the boundary. One can find such a line with a
neighborhood reaching a part of the boundary where actual
solutions cannot go. We call this neighborhood a corridor.

The corridor is parametrized by a simply connected planar
domain. Thus all the weak square roots there admit consistent
choices. A harmonic function with data at the far end pays
for selecting these signs. Its value at the start is at least
$exp(-C(J+sqrt(n L(m+L))))$. The parametrization is allowed to
overlap. We bound the number of copies over any point and
sum their contributions.

Two scales enter the proof. Algebraic degree, which can be
exponential in $m$, bounds the area of the curve. We only pay
the logarithm of this bound. The cost of avoiding critical
points of the Green function is controlled by *weighted*
multiplicity, estimated by Jensen's formula.

All constants denoted by $C$ or $c$ below are positive and
absolute, and may change. We choose the constant in (1)
large enough after fixing the constants in the proof.

#pagebreak()
= The complex graph

First count regular roots with sites spanning affinely and
generic real strengths. Through page nineteen impose also
$norm(x)<=exp(L)$ and $min_i norm(x-p_i)>=exp(-L)$ at counted
roots. We remove both extra assumptions afterward.
On a complex lift take
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
                   sum_i a_i (x-p_i)/r_i^3=0.
$
Use the bilinear dot product and Hermitian norms. Freeze
$a_i=q_i$ for $i<=m$. For $j>m$ let
$1/(2n)<abs(a_j/q_j)<2n$. Use coordinates
$
 Y=(u,y,b)=frac((1,x,x dot x),r_1^2), quad v_i=r_i/r_1, \
 N(Y)=u b-y dot y, quad G_(i)(Y)=b-2y dot p_i+u norm(p_i)^2 .
$
Then $N=0$, $G_1=1$, $v_1=1$ and $v_i^2=G_i$.
The equation for the field is
$
                 sum_i a_i (y-u p_i)/v_i^3=0 . quad (4)
$
For later use put
$
       A(Y)=(Y,(1/(G_(i)(Y)))_(i<=m)).
$
At every lift in the box
$
                            norm(A(Y))<=exp(C L) . quad (5)
$

Indeed the #dist at each strong label gives
$abs(r_j/r_i)<=exp(C L)$ for $i<=m$ and every $j$.
It needs a lower strength bound only at the tested label.
At the normalized vector $Y$ the $abs(G_j)$ have maximum
at least $exp(-C L) norm(Y)$ by the four-column exclusion
for null vectors in the #ann. These are the same estimates
as on page four of the #calc, with $exp(L)$ in place of a
power of $n$. The fixed-dimensional change of norms and
the factors $2n$ are absorbed since $L>=log n$.

#pagebreak()
= Choosing the curve at a real root

Use only the strong ratios $v_2,...,v_m$ for the moment.
They are holomorphic locally in $Y$ where $G_i!=0$ for
$i<=m$. Write
$
             f(Y,v)=sum_(i<=m) q_i (y-u p_i)/v_i^3 .
$
At a selected physical root, with positive radii, $f$ has
size at most $exp(C L)$ times the largest weak strength,
by the extra distance bounds and (4). If the tail is empty interpret this largest
strength as zero.

Choose two components $f_a,f_b$ and one coordinate $Y_l$
so the Jacobian determinant $d$ with respect to $Y$ of
$
                     (N,G_1,f_a,f_b,Y_l) quad (6)
$
has $abs(d)>=exp(-C J)$ there. Derivatives use the local
strong roots. Here is the justification. On $N=0,G_1=1$
the physical chart and its inverse $x=y/u$ have derivatives
bounded by $exp(C L)$ at the point. The first two rows are
quantitatively independent. Indeed the derivative of $G_1$
on $Y$ is one, that of $N$ there is zero, and
$norm(grad N)>=c norm(Y)>=c'$.

In the spatial chart $f=r_1 F_"strong"$, omitting the weak
terms of the field. Its derivative differs from $r_1 D F$
by at most $exp(C L)$ times the largest weak strength.
By (2) two singular values remain at least $exp(-C J)$.
Taking minors on the three-dimensional tangent space and
then adjoining a coordinate gives the claimed choice.

Near this point the map (6) has second derivatives bounded
by $exp(C L)$ on a ball of radius $exp(-C L)$, after reducing
the radius if necessary. Also $abs(G_j)>=exp(-4L)/16$ there
for all weak labels by the extra distance bounds.

#pagebreak()
= A smooth auxiliary curve

Take arbitrarily small generic complex constants $theta_a,
theta_b$, of modulus at most $exp(-C n L)$ with the constant
from (1). On the strong graph
$v_i^2=G_(i)(Y)$, $2<=i<=m$, with all strong $G_i!=0$, cut out
$
             N=0, quad G_1=1, quad f_a=theta_a, quad f_b=theta_b .
$
This is a smooth affine curve, allowing several components.
Indeed $N=0,G_1=1$ is smooth by the first two rows on page
four. The strong graph is locally a copy of that base after
restriction. Use Sard's theorem for the two remaining equations.
The arbitrarily small shift avoids any need for regularity of
the zero level away from the starting point.

At the same $Y_l$ as our real root there is a point $P$ of
the curve within $exp(C J-C_* n L)$ of the physical graph
point, with $C_*$ the large constant in (1). At $P$ the
original lower bounds on $abs(d)$ and $abs(G_j)$ hold up to
a factor two. The coordinate
$
                         t=Y_l-Y_(l)(P)
$
gives an analytic disk there of radius at least $exp(-C J)$,
on which those bounds still hold up to constant factors.

These statements follow by inverting (6). The inverse of
its linear part is bounded by $exp(C J)$ by cofactors.
On a sufficiently small ball of radius $exp(-C J)$ the
nonlinear remainder composed with this inverse has derivative
of norm below $1/2$, by the second derivative bound.
The contraction map for each target displacement of size
at most $exp(-C' J)$ then gives the analytic inverse. This
also proves each use of quantitative inversion below.

#pagebreak()
= A bordered surface

Put $B=m+L$ and choose a large parameter
$
                    T=C_0 n L .
$
Choose $R=exp(C_1 L)$ so large that (5) gives $norm(A)<=R/100$
on all actual solutions in the box. On the auxiliary curve use
the holomorphic vector
$
       W=(A/R,exp(-T)/d,(exp(-T)/G_j)_(j>m)).
$
Take the component $Omega$ containing $P$ of $norm(W)<b_0$
for a regular value $1<b_0<2$. Its closure is compact, with
smooth real analytic boundary. Indeed the bounds on $A$
bound all coordinates including the strong ratios and keep
the strong $G_i$ nonzero. The remaining entries keep $d$ and
every weak $G_j$ nonzero. A whole compact component without
boundary is impossible by the maximum principle.
The initial disk can be shrunk by a factor $exp(-C J)$ so
it lies well inside, with $norm(W)<=1/8$.

Here and below derivatives of the strong equations in $Y$,
up to any fixed order, are at most $exp(C L)$ throughout
the surface, directly from $norm(A)<=2R$. In particular $d$
is holomorphic and bounded by this same estimate.

The Dirichlet integral of the vector $A/R$ on $Omega$ is
at most $exp(C B)$. Indeed each coordinate has valency at
most $exp(C B)$ unless constant. To see this, clear the
strong denominators in the two field equations by
$product_(i<=m) v_i^3$, giving degrees $O(m)$. The other
equations are linear or quadratic, and one more linear
equation fixes a generic value of any coordinate of $A/R$.
Ordinary Bézout bounds the isolated intersections by
$O(m^2 2^m)$. Now integrate the valencies over the bounded
coordinate disks by change of variables, counting both real
derivatives of each holomorphic function.

#pagebreak()
= The Green function

Let $g$ have pole at $P$, so $g$ is harmonic and positive
away from $P$, zero on the boundary, with
$
                 g=-log abs(t)+h(t)
$
near $P$, for $h$ harmonic. The Dirichlet integral uses the
ordinary conformally invariant convention. For a smooth
subharmonic function $U$, or one with logarithmic zeros,
the Green formula is
$
 frac(1,2 pi) integral_Omega g Delta U
                = integral_(partial Omega) U dif omega-U(P).
$
Here $omega$ is harmonic measure from $P$, given by the
outward normal derivative of $-g$ times arc length over
$2 pi$. In local coordinates $Delta U$ includes the area
element, with $Delta log abs(t)=2 pi delta_0$. The formula
follows by integration by parts, excising the pole and
the zeros. It also holds on $g>s$ for a regular $s>0$,
using $g-s$ and the new boundary measure.

For completeness, to construct $g$ take the supremum of
subharmonic minorants off $P$ with boundary upper limits at
most zero and with each minorant plus $log abs(t)$ bounded above at
the pole. A lower
barrier is $log^+(r/abs(t))$ in a coordinate disk of radius
$r$, extended by zero. An upper bound follows by comparison
with $log(C/abs(t))$, using the same coordinate difference
on all of $Omega$ and $C>sup abs(t)$. The possible additional
zeros of $t$ cause no issue, by applying the maximum principle
in small disks around them. Thus the family is locally bounded
above off the pole.

#pagebreak()
= Boundary control

Harmonic replacement on interior disks gives harmonicity
of the envelope. Indeed take successive maxima approaching
the envelope at a disk center, including the lower barrier,
and replace inside by Poisson integrals. One can use continuous
minorants off the pole. The increasing harmonic functions
converge to a harmonic limit by the Poisson formula on smaller
disks. Including any one additional minorant gives a larger
or equal limit agreeing at the center, hence the same limit.
The two barriers give the stated logarithmic singularity.

For any holomorphic map $f$ to the unit disk, comparison with
the disk Green function gives
$
           g(z)<=log abs(frac(1-overline(f(P)) f(z),f(z)-f(P))) .
$
Use a unit linear functional of $W/b_0$ attaining its norm
at $z$. Since $norm(W(P))<=1/8$, this shows
$
         1-norm(W(z))/b_0>=c min(1,g(z)). quad (7)
$
This comparison applies to the minorants as well, establishing
continuity with zero boundary data. Reflection over the real
analytic boundary gives smooth extension, and the normal
derivative is nonzero by the boundary point lemma.

Most harmonic measure goes where actual solutions cannot.
Indeed on $Omega$ put
$
      V=log frac(exp(C L),abs(d))+
                 sum_(j>m) log frac(exp(C L),abs(G_j)) .
$
Choose $C$ large enough that each term is nonnegative.
This is harmonic up to the boundary and
$V(P)<=C(n L+J)<=C' n L$. Where $norm(A)<R/2$ on the
boundary, some reciprocal term of $W$ has modulus at least
$c/sqrt(n+1)$, so $V>=T/2$. Since $C_0$ can be taken large,
this part has harmonic measure at most $1/10$.

#pagebreak()
= The weighted critical count

The zeros of the holomorphic differential $partial g$
are the critical points of $g$. They are finite since the
boundary has none and the pole is simple for the differential.
Fix
$
                   eta=exp(-C_2 B), quad B=m+L
$
with $C_2$ sufficiently large. We claim
$
     sum_(g(z)>=eta/4) g(z) ord_(z)(partial g)<=C T . quad (8)
$
The sum is over critical points only.

Take the holomorphic tangent field $tng$ on the auxiliary
curve given in $Y$ coordinates by signed maximal minors of
the first four derivative rows in (6). Choose the sign giving
$tng Y_l=d$. In the strong ratios its action follows by
differentiating $v_i^2=G_i$. Consider
$
                 U=log abs(2 partial g(tng))-g .
$
This is subharmonic, with logarithmic zeros away from the
pole including the stated critical points with at least
their multiplicities. At $P$ it extends with value
$log abs(d(P))-h(0)>=-C J$, using $g<=log(C R/abs(t))$
from page seven.

At any point with $eta/16<=g<=eta/8$ we have $U<=C T$.
Indeed by (7) the margin in $norm(W)$ is at least $c eta$.
Continue by the holomorphic flow of $tng$ for complex times
of modulus $exp(-C T)$ about that point. The flow stays inside
$Omega$ and avoids $P$, as justified on the next page.
The ordinary disk derivative bound for a positive harmonic
function applied to $g$ on this flow gives the assertion.
Now apply the Green formula on $g>s$ at a regular value
in this range to prove (8).

#pagebreak()
= Two checks on the coordinates

*The flow.* The entries of $tng$ and their first derivatives
in local strong charts are bounded by $exp(C L)$, using
$norm(A)<=2R$. These charts are available on $Y$ balls of
radius $exp(-C L)$ for the strong square roots. The defining
formula by minors gives a field on the chart preserving
the four equations. On a smaller ball of radius $exp(-C T)$
the nonzero denominators in $W$ retain at least half their
initial moduli, since $abs(d),abs(G_j)>=exp(-T)/2$ for weak
$j$ and all derivatives of these denominators are bounded
by $exp(C L)$. The variation of $W$ can be kept below
$c eta/2$ by increasing $C$. Ordinary Picard iteration gives
the stated time disk, increasing $C$ again.

If such a flow met $P$, its starting point would be on the
initial graph disk with $abs(t)<=exp(-C' T)$ for a large
constant $C'$, by the local inverse there and the small
length of the flow. The local lower barrier then gives
$g>1$, a contradiction.

*The pole coordinate.* In an initial $t$ disk of radius
$exp(-C J)$ we have $abs(h)<=C' J$ by the same two barriers.
For a harmonic conjugate $tilde(h)$ define
$
        zeta=t exp(-h-ii tilde(h)), quad g=-log abs(zeta).
$
This is a coordinate on a smaller disk with image containing
a disk of radius $exp(-C'' J)$. Indeed its derivative has
modulus at least $exp(-C' J)$ at zero and Cauchy estimates
bound the first two derivatives by $exp(C'' J)$ farther
inside. Fix $S=C_3 J$ large enough that $g>=S-10$ is just
the corresponding round cap. There is no other part, by
the maximum principle outside its boundary circle.

#pagebreak()
= Following the gradient

Off the pole and critical points use flat coordinates
$(s,theta)$ given by $s=g$ and a harmonic conjugate of
$-g$. At the pole these are $-log abs(zeta)$ and $arg zeta$.
Use the metric
$
                         dif s^2+dif theta^2 .
$
At a critical point of order $k$ there is a cone of angle
$2 pi(k+1)$, since the complex primitive of $2 partial g$
is locally a constant plus a power of order $k+1$.
The pole gives an infinite cylindrical end.

Start with a uniform angle at the pole and follow decreasing
$s$ at constant local $theta$. Except on finitely many rays
this gives a trajectory $X_s$ down to the boundary. Indeed
on compact regular strips there is ordinary flow, and only
finitely many vertical rays enter or leave any critical
point, by the power description. The same argument following
the lines upward shows that the coordinates from these
trajectories cover the surface once up to area zero.
In particular for regular $s$, $X_s$ has law $dif theta/(2 pi)$
on all level circles together. This is normalized flat length,
with total length $2 pi$. On the boundary it is $omega$,
by the normal derivative formula.

Fix a regular $s_0$ between $eta$ and $2 eta$. By the area
bound on page six and Cauchy–Schwarz along the trajectories,
$
  bb(E) norm((A(X_(s_0))-A(X_0))/R)^2<=C eta exp(C B).
$
Here $A$ is evaluated on the $Y$ coordinate. Indeed integrate
$s_0 integral_0^(s_0) norm(partial_(s)(A/R))^2 dif s$
over the initial angle. For $C_2$ large, page eight then gives
$norm(A(X_(s_0)))>=R/3$ with probability at least $3/4$.

#pagebreak()
= How wide a corridor fits?

Write $d_*(X)$ for flat distance to the critical points,
using infinity if there are none. Along a trajectory use
$
        w(s)=frac(1,100) min(1,s,d_*(X_s)), quad s_0<=s<=S+1 .
$
This width is positive, continuous and $1/100$-Lipschitz.
We claim
$
     bb(E) integral_(s_0)^(S+1) frac(dif s,w(s))
                                <= C (J+sqrt(T B)) . quad (9)
$
For a dyadic band $a<=s<=2a$ with $eta<=a$ let $N_a$ be the
sum of the cone orders $k+1$ at critical points with
$a/2<=g<=3a$. Use bands starting at $eta$ and doubling.
Inside the band, for $0<r<a/2$,
$
       "flat area"{d_*<r} <= min(2 pi a, pi N_a r^2).
$
The first bound uses the level lengths. For the second,
a shortest segment to a nearest critical point meets no
other critical point. It stays away from the boundary and
the pole since $abs(dif s)$ is at most the length element.
Existence follows by compactness on the resulting closed
band. The segments from an order-$k$ point sweep area at
most $pi(k+1) r^2$, by Euclidean polar coordinates in its
cone continued along straight segments until another
singularity or the boundary. Overlaps only decrease area.

Thus the integral of $1/d_*$ over the band is at most
$C(1+sqrt(a N_a))$ by integrating the distribution function.
There are $O(B)$ bands and $sum a N_a<=C T$ by (8).
Cauchy–Schwarz proves (9), including the contributions of
$1$ and $1/s$, since $S=O(J)$ and $B<=C T$.

#pagebreak()
= Wrapping around a level

One must allow the level circles to be short. We will use
a strip of width comparable to $w$ even if it wraps around
a circle. We only pay for the *largest* number of copies
over a point, rather than a cost accumulated along the strip.

There are at most $C T/eta<=exp(C B)$ critical points with
$g>=s_0$, counted with multiplicity, by (8). Hence between
$s_0$ and the pole there are at most $exp(C B)$ intervals
of regular values. In each interval there are at most
$exp(C B)$ level circles at each height. Indeed starting from
one at the pole, a critical point of order $k$ can change
the count by at most $2(k+1)$ by the local power description.
For simultaneous critical points take disjoint neighborhoods
and add these bounds. Between critical levels each circle
transports with constant length by the vertical flow.

For any one such family of circles with length $l$, the
probability our trajectory uses it is $l/(2 pi)$. Thus
with probability at least $9/10$ the trajectory meets no
such circle of length below $exp(-C_4 B)$, for $C_4$ large.
The same bound holds for regular circle components on a
critical level by continuation. A horizontal trajectory
meeting a singularity on that level need not be a circle,
but cannot repeat a point before reaching the singularity.

Consequently we can fix one trajectory for which this length
condition and the endpoint condition on page eleven both
hold, avoiding all critical points and with
$
      integral_(s_0)^(S+1) frac(dif s,w(s))
                      <=C(J+sqrt(T B)) . quad (10)
$
Use (9) and Markov's inequality.

#pagebreak()
= The analytic strip

About this line use coordinates $zeta=exp(-s+ii t')$ on
a planar strip, rotating the pole coordinate to put our
line at $t'=0$. Here $t'$ denotes angular displacement.
For
$
       s_0<=s<=S+1, quad abs(t')<=2 w(s)
$
map to $Omega$ by following the horizontal flat coordinate
for displacement $t'$ starting at $X_s$. No such segment
hits a critical point or the boundary by the definition
of $w$. This is a holomorphic immersion on a neighborhood
of the strip, since flat coordinates differ by translations.
Locally one may continue a segment by the same finite chain
of coordinate patches. The map is allowed to overlap.

On the terminal side $s=s_0$, with $abs(t')<=w(s_0)$, we
have $norm(A)>=R/5$. Indeed a flat disk of radius $50w(s_0)$
at the central point can be developed into the surface by
straight segments, without any singularities. Apply Harnack's
inequality on this disk to
$
                     1-re ell(A/(2R)),
$
where the unit linear functional $ell$ attains the norm at
the center. Its value there is at most $5/6$ and hence
at most $(51/49)(5/6)<9/10$ on the indicated side.

Choose a positive piecewise linear width $w'$ with
$w/2<=w'<=w$ and Lipschitz constant at most $1/20$. This
follows by sufficiently fine linear interpolation and
multiplication by $3/4$. Take the union of the open strip
$
       s_0<s<S+1, quad abs(t')<w'(s)
$
with the disk $abs(zeta)<exp(-S)$. The maps agree where
they overlap, by page ten. This gives a simply connected
domain $D$ and a holomorphic map $psi:D arrow.r Omega$,
continuous on its closure.

#pagebreak()
= A harmonic weight

Each point has at most $exp(C B)$ preimages under $psi$,
also counting the boundary. Indeed its height fixes the
radius, and page thirteen bounds repetitions of the
horizontal segment at that height. In the cap the map
is one-to-one.

Use a harmonic function $h$ on $D$ with continuous boundary
data in $[0,1]$, one on the middle half of the terminal side,
tapering to zero on the rest of that side, and zero on all
remaining boundary. The ordinary Dirichlet problem applies
on this piecewise smooth Jordan domain with nonzero angles.
For instance the envelope argument on page seven works
with local barriers from the exterior cone at every boundary
point, using a positive real part of a sufficiently small
power about the vertex.

We have
$
         h(zeta)>=exp(-C(J+sqrt(T B))) quad "for"
                      abs(zeta)<=exp(-S)/2 . quad (11)
$
Indeed a half-disk of radius $w(s_0)/8$ in the strip
coordinates at the terminal midpoint fits inside and has
flat side of value one. At the point on its axis halfway
to its circular boundary $h$ is at least a positive
absolute constant, by comparison on a fixed half-disk.

Continue inward on the central line. A bounded number of
Harnack disks reaches $s_0+w(s_0)/4$. From there take
steps of size $w(s)/100$, shortening the last one, until
$s=S+1/2$. Disks of radius $w(s)/10$ in strip coordinates
fit throughout. Each step loses at most a constant factor
by Harnack, and each full step contributes at least a fixed
positive amount to (10) by the Lipschitz bound. One last
disk comparison in the cap proves (11).

#pagebreak()
= Retraction to the curve

We now use $psi$ to give a weight to actual solutions over
the entire weak strength box. Write $Z=(Y,v_2,...,v_m)$
for the strong graph coordinates of such a solution.
For $zeta$ in the closure of $D$ write
$Z'=psi(zeta)$, decorating its coordinates by primes.
The first two requirements are
$
                 Y_l=Y_l', quad norm(Z-Z')<exp(-C_5 T). quad (12)
$
Here $C_5$ is sufficiently large, chosen before $C_*$ in
the weak bound (1).

There is at most one possible $Z'$ at a given $Z$. Indeed
at $Z'$ we have $abs(d)>=exp(-T)/2$, strong denominators
bounded below by $exp(-C L)$ and weak $abs(G_j)>=exp(-T)/2$.
The inverse chart for (6) therefore works up to radii
$exp(-C T)$, uniformly on $psi(overline(D))$, by page five.
In particular a second candidate close to the first is on
the same strong branches and must coincide by the common
$Y_l$. This also works with the weak inequality on distance
in (12).

In fact if the weak inequality holds, the distance is
less than half the indicated bound. All weak $G_j$ at $Z$
then have modulus at least $exp(-T)/4$. Thus by (4) and
the small generic shifts the displacement in (6) between
$Z$ and $Z'$ is at most
$
                      exp(C T-C_* n L).
$
The inverse Lipschitz bound $exp(C T)$ proves the assertion
by taking $C_*$ large. This margin is uniform even at the
boundary of the strip. No candidate lies on the terminal
side by (5), the choice of $R$ and the bound on page fourteen.

#pagebreak()
= Selecting the signs

For each weak $j$ choose a holomorphic square root $b_j$
of $G_(j)(Y')$ on $D$, continuous up to its boundary. This
is possible since $D$ is a Jordan disk and the functions
are nonzero on its closure. At $zeta=0$ take the choice
closest to the positive ratio at the selected physical
root. For a candidate in (12) require in addition
$
            v_j=b_(j)(zeta) sqrt(frac(G_(j)(Y),G_(j)(Y'))) quad (j>m),
                                                        quad (13)
$
with the last root near one. For fixed strong graph data
and candidate parameter, exactly one list of weak signs
satisfies these conditions.

Give a lift the weight $U$ obtained by summing $h(zeta)$
over all interior candidates meeting (12) and (13).
The sum is continuous and subharmonic along every local
holomorphic branch of solutions. To see this, use the
same coordinate $Y_l$ as local parameter at each candidate,
since $d!=0$ and $psi$ is immersive. A nearby input has
one continued parameter in each local chart, and both the
strict distance condition and the root choices persist.
No other candidates can enter except through the boundary,
by compactness and the margin in (12). At the boundary
$psi$ still extends as a local holomorphic immersion by
its construction. A contribution there is the harmonic
function continued by zero from the interior, since the
terminal side is excluded. The zero extension of a
nonnegative harmonic function with zero boundary values
there is subharmonic, by the local submean inequality.
This proves the claim also for overlapping charts.

At fixed spatial and strong data, summing $U$ over all
formal weak sign changes gives at most $exp(C B)$, by
the preimage bound and (13). The input strengths in (4)
are changed by the same signs when needed.

#pagebreak()
= Capturing many roots with one choice

The selected physical root satisfies (12) at $zeta=0$
by page five, and (13) by construction. More generally
the same weight satisfies
$
                       U>=exp(-C(J+sqrt(T B)))
$
at every physical root in a spatial ball of radius
$exp(-C_6 J)$ about the selected root, with $C_6$ absolute
and large.

Here is why the ball need not have the much smaller radius
in (12). On the initial inverse chart the derivatives are
bounded by $exp(C J)$. A sufficiently small disk of
$Y_l$ values of radius $exp(-C J)$ about the central
value stays in $abs(zeta)<=exp(-S)/2$, by the coordinate
estimates on page ten. Nearby physical points with positive
radii have $Z$ varying with derivative bounded by $exp(C L)$
and all $abs(G_j)>=exp(-C L)$, by the extra bounds at the center.
Thus both the new physical root and the corresponding
point of the cap are in the initial inverse chart.
Their displacements in (6) differ by at most
$exp(C L-C_* n L)$ by (4). Hence they satisfy (12) by
inversion. The positive ratios select the same choices in
(13), since throughout this neighborhood they and the
cap roots remain close compared with their initial moduli.
Now apply (11).

The bounded real region admits a covering by $exp(C J)$ boxes
of this diameter. From any finite list of selected roots
take one center in each occupied box. It suffices to bound
the total weight for each of the resulting tests.

#pagebreak()
= Averaging only the weak signs

By the generic fiber argument on page three of the #ann,
on a sign-invariant Zariski open dense set of strengths
all solutions are simple, locally vary as holomorphic
graphs, and number at most $C n^3 2^n$. We use affine
spanning here. Begin with real strengths in this open set.
With the strong entries frozen the same open conditions
then hold generically in the weak entries.

At such inputs let $tr U$ denote the sum over the fiber.
It is nonnegative and separately subharmonic, and its
average over independent weak signs satisfies
$
      bb(E)_(sigma) tr_(sigma a) U
          <=C n^3 2^n exp(C B) 2^(-(n-m))<=exp(C B).
$
Indeed changing both the weak strengths and their distance
signs preserves (4) and gives a bijection of the full fibers.
Apply page seventeen for each starting lift.

The right half-annulus comparison of the #ann in each weak
coordinate gives $tr_q U<=exp(C B)$. Its total factor is at
most $(1+4/(n+1))^n<=exp(4)$. Each slice through a generic
input omits at most finitely many points. Boundedness for
the comparison follows even before sign averaging from the
finite degree bound and the bounded multiplicity of $psi$.

By page eighteen this gives a count at most
$
          exp(C(B+J+sqrt(T B)))<=exp(C'(J+sqrt(n L(m+L)))) .
$
This proves (3) under the extra assumptions of page three.
We next remove them. We shall also use the weights at
complex points. The initial rank need only hold in one
chart to start a given corridor. The curve may meet other
charts where the original quantities are much smaller.
#pagebreak()
= The local rule in a larger range

Here are the precise modifications to the preceding weight
construction. We can start at a complex solution anywhere in
the weak box, with either sign chosen at each weak label.
Suppose
$
          abs(d)>=exp(-C J), quad
          abs(G_j)>=exp(-C L) quad (j>m)
$
except that *one* weak value may be as small as $exp(-C J)$.
Then the same weight bound works, for these signs on the local
branches. In particular it holds on all actual solutions
sufficiently close in position with these continued signs,
even with different weak strengths in the box. Here and below
sufficiently close in the normalized strong graph coordinates
means within $exp(-C' J)$, increasing $C'$ as necessary.

Indeed at the starting point (4) gives
$abs(f_a)+abs(f_b)<=exp(C J-C_* n L)$. The initial disk in
pages four and five costs only $exp(-C' J)$ in radius.
The Green estimates are unchanged. The sum $V(P)$ used on
page eight now has one further term of size $O(J)$, harmless
since $J<=n$. In the covering argument on page eighteen
the possible extra loss $exp(C J)$ is harmless as well.
For complex centers take the starting ratios themselves
instead of positive ratios to choose the nearby roots.
The radius of validity follows in the strong graph since (6)
and its local inverse have the bounds used on page eighteen.

We will use this rule with various fixed absolute constants
in its hypotheses. Choose these before $C_0$ of page six and
finally choose $C_*$ in (1), increasing the absolute constant
in (3) as well.

#pagebreak()
= Outside the weak pole balls

Take a large fixed $M$. For now count real roots satisfying
the derivative bound (2) and
$norm(x-p_j)>=exp(-M J)$ for all weak $j$. There is no
restriction at the strong sites other than avoiding them.

Indeed all site separations are at least $exp(-C L)$ by
the column bound. For a physical root the distances to
strong sites are also at least $exp(-C L)$ by the comparison
on page three, since at least one distance has that lower
bound. The decay $norm(D F)<=C n/norm(x)^3$ for $norm(x)>2$
and (2) give $norm(x)<=exp(C J)$. At most one weak normalized
distance can be small. More precisely, for $norm(x)>2$ all
$G_j$ are comparable to one. Otherwise all but at most one
are at least $exp(-C L)$, and the exception is at least
$exp(-C' J)$.

At such points the weak part of $F$ and its first derivative
are at most $exp(C' J-C_* n L)$. The determinant argument
on page four still gives $abs(d)>=exp(-C' J)$, since even
the inverse spatial chart costs only $exp(C' J)$ in the
larger region. All the inequalities needed on page twenty
hold. The physical positive lift in normalized coordinates
has derivatives bounded by $exp(C' J)$ nearby. Thus we
can still cover the real region by $exp(C'' J)$ boxes and
use the same sign on each of the local branches.
Page nineteen proves (3) for these roots.

We now choose $M$ to treat all remaining roots. All estimates
in the next argument are for a fixed weak site $p_i$, and
we can pay for $n$ such sites.

#pagebreak()
= Near a weak pole

Write $a=x-p_i$ on this page only. In a complex ball of
radius $exp(-C L)$ about $p_i$, fix analytic
branches of all other radii, positive at the center. The strong
spatial field $F_s$ has size and derivatives up to order
two bounded by $exp(C L)$ there. Write
$
           b=F_(s)(p_i), quad A_0=D F_(s)(p_i).
$
The contribution of all the other weak charges, excluding
$i$, with the same derivatives is at most $exp(C L-C_* n L)$
throughout the weak box.

First suppose $norm(A_0)<exp(-3 J)/100$. In the real ball
of radius $exp(-M J)$ the field omitting $i$ then has
derivative of norm at most $exp(-J)/10$. Hence at every root
being counted there,
$
                        abs(q_i)/norm(a)^3>=exp(-J)/4
$
by (2) and the point-charge derivative.
There is at most one such root. Indeed for
$g(a)=a/norm(a)^3$ and nonzero real vectors,
$
       norm(g(a)-g(a'))>=frac(norm(a-a'),max(norm(a),norm(a'))^3).
$
For each pair use the squared difference of radii plus twice
the product of radii times one minus the cosine. Inversion
replaces each radius $r$ here by $r^(-2)$ and preserves the angle. Two roots would contradict the derivative
bound for the remainder.

We can thus assume $norm(A_0)>=exp(-3 J)/100$.
We will put weight one on a whole neighborhood of the pole
for the indicated choices of all other signs. To extend
subharmonically we must pay for complex solutions on one
shell, including those with almost null displacement.

#pagebreak()
= A shell in complex space

Use $x=p_i+rho v$, $norm(v)=1$, $v in CC^3$, with a radius
$rho>=2 exp(-M J)$ still much smaller than the ball of page
twenty-two. For solutions on this shell, (4) in the original
coordinates gives
$
     (A_0+lambda I)v=-b/rho+E, quad lambda=a_i/r_i^3, \
     norm(E)<=exp(C L) rho+exp(C L-C_* n L)/rho .
$
Here $a_i$ is again the variable weak strength.

Choose $K$ large and then $M_1$ large compared with $K$,
so the error is at most $exp(-2K J)$ with $rho=exp(-M_1 J)$.
If $norm(b)/rho<=exp(-K J)$ use this radius.
Otherwise use $rho=exp(-M_2 J)$ with
$M_2>M_1+3K$. Choose $M>M_2+2$, then the weak bound strong
enough for the same error estimate at both radii.

In the second case there are no solutions on the shell
with the indicated branches. Indeed $norm(b)/rho>exp(2 K J)$,
so $lambda v$ is within relative error $exp(-K J)$ of the
real vector $-b/rho$, by the bound on $A_0$. This gives
$abs(v dot v)>=1/2$ and hence
$abs(lambda)<=exp(-C_* n L+C M_2 J)$, a contradiction.

In the first case take any shell solution. If
$abs(v dot v)>=1/4$, then $abs(G_i)>=exp(-C J)$ and only
this label may need that smaller bound. The strong derivative
is still close to $A_0$, with two singular values bounded
below by $exp(-C J)$, and $F_s$ is small by the field
equation. Thus page twenty applies exactly as on page four.

#pagebreak()
= Almost null displacements

Suppose now $abs(v dot v)<1/4$. In a real orthonormal eigenbasis
of $A_0$ let the eigenvalues be $mu_1,mu_2,mu_3$ and write
$v$ in these coordinates. At least two coordinates, say the
first two, have modulus at least $1/4$. Otherwise the largest
coordinate alone would give $abs(v dot v)>=3/4$ by the reverse
triangle inequality. Put $epsilon=exp(-K J)$.
We have $norm((A_0+lambda I)v)<=2epsilon$, so
$
   abs(mu_1+lambda),abs(mu_2+lambda)<=8epsilon .
$
Since $sum mu_j=0$ and $norm(A_0)>=exp(-3 J)/100$,
both $abs(lambda)$ and $abs(mu_3-mu_1)$ are at least
$c exp(-3 J)$. Also $abs(v_3)<=C epsilon exp(3J)$.
In particular
$
           abs(G_i)<=exp(C J-2 C_* n L/3).
$

Write $D=y-u p_i$ in the chart of page three.
For the two functions used in place of $f_a,f_b$ take
$
                 G_i, quad P=D_1 f_3-D_3 f_1 , quad (14)
$
using this eigenbasis for all spatial components. At our
center $abs(f_1)>=exp(-C J)$ by the first eigenvalue estimate
and Taylor expansion of $F_s$. The function $P$ is at most
$exp(C L-C_* n L)$ in modulus since in (4) the $i$ term
cancels and all other weak distances are bounded below
by $exp(-C L)$.

The two differentials in (14) are quantitatively independent.
We check this and the changes in the corridor construction
on the next page. In this part we need no choice of sign
at site $i$.

#pagebreak()
= A second choice of curve

In spatial coordinates put $a=x-p_i$ and
$P_0=a_(1)(F_s)_3-a_(3)(F_s)_1$, so $P=P_0/r_1$.
Before the harmless normalizations the determinant of the
two derivatives of $a dot a,P_0$ in coordinates one and
three is
$
    2rho^2 (mu_3-mu_1)(v_1^2-v_3^2)+O(rho^2 epsilon) .
$
Indeed $F_s=rho A_0 v+O(rho epsilon)$ and
$D F_s=A_0+O(epsilon)$ there. The displayed modulus is at
least $exp(-C J)$, by page twenty-four. The normalizations
to $G_i,P$ preserve such a lower bound, since terms involving
the values being normalized are negligible. Thus a choice
of $Y_l$ in (6) again gives $abs(d)>=exp(-C J)$.

Construct the curve as before with the rows (14).
In $W$ and $V$ replace the weak denominator $G_i$ by
$f_1$. These data satisfy all the bounds through page
fifteen, since $f_1$ is bounded with its derivatives in
the strong charts, and initially has the stated lower bound.
The two cleared curve equations still have degree $O(m)$.
The initial error now has $2 C_* /3$ in place of $C_*$.

For the retraction, a candidate (12) forces
$abs(f_1)>=exp(-T)/4$ at the actual lift. The other weak
terms have size at most $exp(C T-C_* n L)$. From the first
component of (4),
$
    exp(-T)/8<=abs(a_i D_1/v_i^3), quad
    abs(G_i)<=exp(C T-2 C_* n L/3).
$
Here $v_i$ denotes the normalized radius from page three.
Thus both residuals in (14) are small enough for page sixteen.
Impose (13) only for the other weak labels. This doubles
the sign bound and leaves the rest of the proof unchanged.

#pagebreak()
= Gluing across the shell

On the shell, cover *all* solutions with the indicated
branches at the other sites and with arbitrary weak inputs
in the box. They fall into the cases of pages twenty-three
and twenty-four. For each case the local construction gives
a weight at least $exp(-C(J+sqrt(T B)))$ on all sufficiently
nearby such solutions with matching signs, with a radius
$exp(-C' J)$ in spatial coordinates. In the second case
use page twenty with the changes just described. Neither
the local inverse nor the choice of roots on the cap there
requires a lower bound on $abs(G_i)$ in this case.

Thus $exp(C J)$ tests suffice. Indeed cover the complex
shell by boxes of sufficiently small diameter and choose
a representative per occupied box and case. All radii
other than the one at $i$ follow fixed analytic choices in
the entire ball. In the first case allow two representatives
for the two local choices at $i$, available on the box by
the lower bound on $abs(G_i)$. In the second case there is
no test on this sign. The bounds are uniform over the weak
inputs, even though the chosen centers may have different
inputs.

Multiply the sum of these weights by $exp(C(J+sqrt(T B)))$
so that it is at least two at every such shell point.
Inside the shell take the maximum of this sum and one on
the indicated branches, leaving the sum unchanged elsewhere.
This gives a continuous weight, still subharmonic along
local holomorphic solutions. Indeed the branch selection
for all radii other than $i$ is locally constant there, and
the rule on the two sides agrees near every shell solution.
If the shell has no such solution, one may simply start
with the zero sum.

The added one costs at most two over all formal weak sign
choices at fixed strong data, since only the sign at $i$
is free. Page nineteen now gives (3) in this ball as well.
Summing over $i$ costs only the factor $n$.

#pagebreak()
= Isolated roots and scope

Select any finite list of isolated roots satisfying (2).
The column assumption implies noncollinearity. Use the
#split, #raw("Strength.regularize_in"), to obtain at least
as many regular roots in a small open neighborhood of the
list, changing the strengths arbitrarily little. Use the
union of neighborhoods where the derivative lower bound
holds with a factor of two to spare after relaxing it.
The regular roots then persist under a further small
perturbation to affine span and generic strengths.
The geometric margin is open after relaxation. All changes
in the hypotheses by fixed factors are absorbed by absolute
constants. This completes the proof of (3).

*Scope.* For $L=A log n$, arbitrary signs, $m=o(n/(log n))$
and the stated gap, an exponential number of isolated
equilibria would have to come overwhelmingly from points
of exponentially small *entire* derivative. For example,
if the count is at least $exp(c n)$ for some fixed $c>0$
along a sequence, take $J=c' n$ with a sufficiently small
fixed $c'>0$. For all large indices at most $exp(c n/2)$
of these equilibria can have derivative norm at least
$exp(-c' n)$.

The method gives no count for a root with zero derivative.
It also retains a quantitative site margin and a substantial
gap separating the two families. It makes no assumption
about the presence of a nonisolated critical set elsewhere.
The restriction to two substantial derivatives is what
allows the use of one complex curve and its harmonic
measure.

The complex distance and regularization results cited above
are Lean inputs. The Green function argument, construction
of weights, extension to weak poles and the resulting count
in this note are paper proofs.
