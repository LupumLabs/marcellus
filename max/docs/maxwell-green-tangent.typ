#set document(title: "Green critical points and the tangent of a Coulomb curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let hv = link("maxwell-hyperbolic-visits.typ")[hyperbolic visit estimate]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let co = link("maxwell-green-corridor.typ")[Green corridor argument]
#let ee = link("maxwell-exit-exceptions.typ")[sweeping estimate]
#let de = link("maxwell-disk-exchange.typ")[disk estimate]
#let rx = link("maxwell-ramified-exchange.typ")[ramified example]
#let E = math.bb("E")
#let ord = math.op("ord")
#let diam = math.op("diam")
#let dd = $frac(Delta,2pi)$
#let grad = math.nabla
#let card = math.op("card")
#let lp = $log^+$

= Measuring the branching needed for sign exchange

The #hv shows that spreading the signs
of the distance roots requires a large
weighted count of Green critical points.
We bound this count on the actual polar
curve by three different quantities.

+ At a field level the ramification of
  random one-dimensional projections of
  a scaled graph suffices, including at
  singular physical starts. This bound
  has no penalty for tiny distances.
+ On the spatial curve alone we can use
  the variation of its tangent line and
  the size of field derivatives at exit.
+ On both field and Green levels we can
  use the two exact polar rows. This gives
  a bound with only logarithmic dependence
  on the negative log precision, even with
  a spatial tangent independent of the
  field scaling.

For the last assertion we follow the
holomorphic tangent flow and interpolate
on a continuum in its time disk. This
prevents the steep derivative of an
isolated small component from entering
the estimate on a large component.

The results give restrictions on a
putative exponential count. We do not
exclude the required average ramification
or obtain an unconditional subexponential
bound. The arguments are on paper.

#pagebreak()
= Data and domains

Use the #pa. For $n>=4$ real sites $p_i$
in the unit ball of three-space assume
least singular value at least $e^(-L)$
for any four distinct columns among
$
 (1,p_i,norm(p_i)^2), quad (0,0,1), quad L>=log(n+2).
$
The infinity column has zero middle block.
Take complex charges $0<abs(q_i)<=abs(q_1)=1$.
Put
$
 z in CC^3, quad u=z dot z, quad b_i=p_i-p_1, \
 G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2!=0, quad v_1=1, \
 H=sum_i frac(q_i,v_i^3)(z-u b_i,z times b_i) .
$
Products are bilinear with Hermitian norms.
On the normalization of the reduced curve
$
                           a H=b H=0
$
for the two unit rows there take
$Omega={norm(H)<r}$ for regular $1<r<2$.
Mark one point $P$ above each off-site
real equilibrium with
$
 sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0, quad
 z=frac(x-p_1,norm(x-p_1)^2), quad v_i>0.
$
Write
$
        lambda=log frac(r,norm(H)), quad
        g_*=sum_P G_Omega (P,dot) .
$
Use positive Green functions of log
coefficient one, zero between components.
By the #gc we have $g_*<=lambda$.
Take a component $D$ of either
$
     {lambda>F}, quad {g_*>F} quad "inside" quad Omega ,
$
with regular boundary, $F>=1$, avoiding
zeros of $H$ on the boundary. Also allow
any component of $Omega$ at $F=0$, using
the field case.

#pagebreak()
= Critical count and depths

Take $Q in D$ and use
$
 g=G_D (Q,dot), quad omega=omega_Q^D, \
  cal(C)=sum_(c!=Q) g(c) ord_c (partial g) .                  quad (1)
$
Use harmonic measure $omega$ at exit and
write $E$ for integration against it.
This count has *no truncation* of the
weights at the Green pole. The boundary
is analytic. The differential is holomorphic
except for a simple pole and has finitely
many zeros by reflection and the nonzero
normal derivative. Use its $(1,0)$ part
in a local complex parameter, so for real
$g$ in Euclidean coordinates the modulus
of $2 partial g$ is the gradient norm.

The spatial map is an immersion away from
possible singularities of the polar curve
in the zero set of $H$. Write $e_P=ord_P dif z$
at any point of the normalization, using
the minimum order among entries of the
vector differential. In particular $e_Q=0$
at an immersed launch. Put
$
   D_i=-log abs(q_i), quad s_i=-log abs(G_i), \
   s=max_i s_i>=0, quad k=max_i (5s_i/2-D_i)_+ .
$
Throughout $overline(Omega)$ the #pa gives
$
        norm(z)+max_i abs(G_i)<=e^(C L), \
        -C L<=s_i<=D_i+C L .
$
Here and below $C$ may increase. At most
three depths exceed $C_0 L$ for an absolute
$C_0$. Each $s_i$ is harmonic on the closed
domain. We will use
$
                      norm(D_z H)<=exp(C L+k),                quad (2)
$
by differentiating the displayed formula
on page two on the local branches.

#pagebreak()
= Averaged ramification

Use either $Z=z$ or, on a field domain,
$
   Z=Phi=(sigma z,w), quad w=e^F H/r, \
   0<=sigma<=e^(-C_1 L).
$
Here $C_1$ is large enough for $norm(Phi)<=2$.
Put $e_P (Z)=ord_P dif Z$, abbreviating
this by $e_P$ on pages four to eight.
For $sigma>0$ it is the order for $z$,
since $H$ is locally holomorphic in $z$.
At $sigma=0$ we use the order for $w$,
possibly higher. Define
$
  cal(R)_Z = E_mu sum_(P in D without {Q})
                  g(P) ord_P dif(mu Z) .                    quad (3)
$
Here $mu$ is a uniform complex unit row of
the appropriate dimension. The expectation
is over this row only. Equivalently
$
 cal(R)_Z=sum_(P!=Q) e_P g(P)+ integral_D g dif nu_Z, \
          nu_Z=dd log norm(Z') quad "off the zeros".          quad (4)
$
In (4) use a local parameter for the
derivative and a Laplacian as a measure.
Remove common local zeros in the derivative
vector before taking the Laplacian, so
$nu_Z$ is smooth, nonnegative and measures
the variation of the complex tangent line.
The sum is over $D$. We justify this
description on page seven.

On field domains take any $Q in D$ and put
$
               U_0=frac(1+norm(w(Q)),1-norm(w(Q))) .
$
Thus $U_0=1$ at every physical mark and
$U_0<=3$ for $lambda(Q)>=F+1$.

#pagebreak()
= Bounds at a field level

*Theorem 1.* With the preceding data,
$
 cal(C)<=cal(R)_Phi +log U_0+C ,                 quad (5) \
 cal(C)<=cal(R)_z +log U_0+
                C L+F+E k .                                 quad (6)
$
In (5) the only loss beyond an absolute
constant is for launches very close in
field norm to the boundary. One may
take $sigma=0$, measuring just projection
ramification of $H$. Estimate (6) uses
the spatial map. We will improve the
term $F$ there using the polar tangent.

Define that tangent in local $z$ coordinates by
$
                T=grad_z (a H) times grad_z (b H), \
                         J=norm(T).
$
Use holomorphic gradients. Suppose
$J(Q)>0$. Then (6) gives
$
 cal(C)<=C L+log U_0+F+
           E lr((k+log frac(J,J(Q)))) .                      quad (7)
$
It also gives the bound with the expectation
replaced by
$
                       3 E k-log J(Q)+C L,
$
since (2) gives $J<=exp(C L+2k)$. On
the boundary $k$ can be far smaller
than $s$ if the small denominators belong
to charges of sufficiently low magnitude.

We allow $J$ to vanish at isolated
boundary points. Whenever $J(Q)>0$ its
logarithm on the boundary is integrable
by analyticity. All estimates for $Z$
without a $J$ hypothesis will hold even
if $T$ vanishes identically.

#pagebreak()
= The differential identity

Let $Z$ be either map. We use
$
 cal(C)<=cal(R)_Z+log(e_Q+1)+log M_Z
             + E log frac(abs(2 partial g),norm(Z')) ,        quad (8)
$
where $M_Z>=sup_(overline(D)) norm(Z-Z(Q))$ is
positive. In the ratio take a common
local parameter. To prove this consider
$
     h=log frac(abs(2 partial g),norm(Z'))-(e_Q+1) g .
$
Off $Q$ its normalized Laplacian is the
critical point divisor in (1) minus the
measure in (4), including there the atoms
at $P!=Q$. This follows by factoring
holomorphic functions in a local parameter.

Near $Q$, use a parameter $t$ vanishing
there and write
$
   p=e_Q+1, quad Z-Z(Q)=A t^p+O(t^(p+1)), \
                  g=-log abs(t)+b_0+o(1)
$
with $A!=0$. Thus $h$ extends smoothly
with value $-log(p norm(A))-p b_0$.
The subharmonic function
$
                   log norm(Z-Z(Q))+p g
$
extends across $Q$ and has boundary
values at most $log M_Z$. Thus
$h(Q)>=-log(p M_Z)$.
Green's formula gives (8), since $g=0$
on the boundary. The boundary logarithm
is finite there by immersion and the
nonzero normal derivative of $g$. Even
for $sigma=0$ regularity of the field
level gives immersion on the boundary.

#pagebreak()
= The projection formula

To check (4), factor $Z'$ locally as
a scalar carrying the common zeros times
a holomorphic vector $V$ with no zero.
A change of parameter or a different
factorization multiplies $V$ by a
nonvanishing holomorphic function. Thus
$dd log norm(V)$ is well defined. On a
compact coordinate patch
$
         E_mu log abs(mu V)=log norm(V)+c_d
$
by rotation invariance, with a finite
constant depending only on the target
dimension. Indeed for dimension $d>=2$
the squared modulus of the first entry
of a random complex unit row has density
$(d-1)(1-x)^(d-2)$ on $(0,1)$ by normalizing
independent complex Gaussians.

Taking distributional Laplacians gives
the expectation of the zeros of $mu V$
with order. The interchange follows since
the logarithms are bounded above locally
and their negative parts have locally
bounded averages by the displayed identity.
The exceptional rows giving an identically
zero derivative have measure zero by testing
one point. Add back the common zeros.
Integrating against $g$ off $Q$ gives (4)
by monotone convergence for these nonnegative
measures. The resulting integrals are finite
since the smooth density is bounded near
the log singularity and all data extend
across the rest of the closure.

This derivation does not require generic
smoothness of a projection at an equilibrium.
The common order used is that of $dif Z$.
For the spatial projection it need not
reflect higher vanishing orders of the
two equations of the curve.
#pagebreak()
= Comparing at the boundary

On a field domain put $p=e_Q (Z)+1$.
Rotate the target of $w$ so that
$w(Q)=(a,0)$ with $0<=a<1$, using
$w=(w_1,w_*)$ for this splitting. Put
$
 W=frac((w_1-a,sqrt(1-a^2) w_*),1-a w_1) .
$
Direct expansion gives
$
        1-norm(W)^2=frac((1-a^2)(1-norm(w)^2),
                               abs(1-a w_1)^2).
$
Thus $W$ has norm one on the boundary.
It vanishes to order at least $p$ at $Q$,
even for $Z=z$ by holomorphic dependence
on $z$. The maximum principle gives
$
                        p g<=-log norm(W)
$
on $D$. Compare inward derivatives at the
boundary where both sides vanish. The
right derivative is the inward derivative
of $-log norm(w)$ times
$(1-a^2)/abs(1-a w_1)^2<=U_0$. Hence
$
       p abs(2 partial g)<= U_0 norm(H')e^F/r .               quad (9)
$
This cancels $log p$ in (8).
Use $Z=Phi$ and $M_Phi=4$ for (5) since
$norm(Phi')>=e^F norm(H')/r$.
Use $Z=z$ and (2) instead to get (6).

For a Green domain $D$ with boundary
$g_*=F$, all marked launches satisfy
$g<=g_*-F$ in $D$, since the right
side is the sum of the Green functions
on $D$ with those poles. The argument on
page sixteen will cover other launches.

#pagebreak()
= The polar tangent

Suppose $J(Q)>0$. Then $e_Q=0$.
The vector $T$ on page five is tangent
where nonzero, by the two defining
equations. It defines a holomorphic vector
field on the normalization. Indeed write
$
                         T=z' v
$
on each regular chart, using $v$ for the
local coefficient of this field. At a
point where $z'$ vanishes to common order
$e>=1$, the rank of the two rows must
drop. Otherwise their intersection is
smooth with a good spatial parameter.
Then $T=0$ there and every entry vanishes
to order at least $e+1$, since $T$ is
holomorphic in $z$ on the local sheet.
Taking the quotient using an entry of
order $e$ in $z'$ proves the extension.
At an immersed point take an entry with
order zero. Tangency on the dense open
set suffices in these quotient identities.

Consequently the normalized Laplacian
of $log J$ is the sum of the measure of
(4) for $z$ with its atoms and the zero
divisor of the tangent vector field.
By Jensen at $Q$,
$
     cal(R)_z<=E log J -log J(Q) .                            quad (10)
$
For a boundary zero one can apply Jensen
first with $log sqrt(J^2+epsilon^2)$, then
use distributional convergence in the
interior, nonnegative Laplacians and the
integrable log singularities at the
boundary. This proves (7).

The same bound works after multiplying
$T$ by a holomorphic scalar nonvanishing
on the closure. That changes the right
side of (10) by exactly zero. Common size
factors do cancel, but mere holomorphic
renormalization gives no further gain.

#pagebreak()
= A bound for very high levels

For either domain of page two put
$
 d=min(1,diam_z D), quad B=L+log(1/d) .
$
Here $d>0$ since we are on a curve in a
finite cover of the spatial range.
Use $J(Q)>0$ and $j=lp (1/J(Q))$, where
$lp$ denotes the positive part of the
logarithm. For the field case use the
same launch condition and $U_0$ as in
Theorem 1. For the Green case with $F>=1$
require $g_* (Q)>=F+1$ and put
$
 U_0=cases(
        1 & "at a mark",
        B+j+s(Q)+log(2+F) & "otherwise".
      )
$
*Theorem 2.* In both cases
$
  cal(C)<=C L+log U_0-log J(Q)+E Y ,                          quad (11)
$
where on the boundary we may take
$
              Y=C(B+s)+2 log(2+F).
$
For the field case we can take the
pointwise minimum of this $Y$ with
$
                       F+k+log J .                          quad (12)
$
In particular without the minimum
the right hand side of (11) is at most
$
  j+C lr((B+log(2+F)+log U_0+E s)) .
$
The powers implicit here are absolute.
Small squares are charged by their depths
at exit, with no need for a global
minimum distance on the component.
At a positive $F$ the cost of high field
precision apart from the measured terms
is at most logarithmic in $2+F$.

#pagebreak()
= Interpolation on a continuum

We first give the elementary analytic
estimate. Let $f$ be holomorphic on the
unit disk with $abs(f)<=1$. Suppose
$abs(f)<=e^(-F)$ on a connected compact
set containing zero and a point of
modulus $1/2$, with $F>=0$. Then
$
 abs(f(z)-f(0))<=C e^(-F) (2+F)^2 abs(z)
              quad "for" quad abs(z)<=c (2+F)^(-2) .         quad (13)
$
No upper bound on the length of a
connecting arc is needed.

Take $N=ceil(C_2 (2+F))$ with fixed
$C_2$ sufficiently large. The Taylor
polynomial $P$ of degree $N$ has error
at most $e^(-F)$ on the disk of radius
$1/2$ by the Cauchy coefficient bounds.
There are points $z_l$ of the set with
$
     abs(z_l)=a_l=frac(1,2) sin^2 (frac(pi l,2N)),
                         quad 0<=l<=N .
$
Indeed every intermediate radius occurs.
Thus $abs(P(z_l))<=2e^(-F)$.

Let $B_l$ be the Lagrange polynomials
at these nodes. At zero the derivatives
for $l>=1$ are bounded by
$
    abs(B_l'(0))<=frac(1,a_l)
      product_(k!=l,1<=k<=N) frac(a_k,abs(a_l-a_k)) .
$
These are exactly the absolute derivatives
for the *real* nodes $a_l$, by the reverse
triangle inequality applied to the complex
nodes.

#pagebreak()
= The neighborhood estimate

The sum of these real absolute derivatives,
even including the one at node zero, is
$4 N^2$. Indeed for the real nodes their
signs are $(-1)^(l+1)$ for $l>=1$, by the
product formula, and negative at zero.
Thus the sum is the absolute derivative
at zero of the interpolant with values
$(-1)^l$. This is $T_N (1-4x)$ with $T_N$
the Chebyshev polynomial, and
$T_N'(1)=N^2$ from the cosine formula.

In addition $sum_(l>=1) 1/a_l<=C N^2$
by $sin t>=2t/pi$ on $[0,pi/2]$. Hence
$
 abs(B_0 (z)-1)<=exp(C N^2 abs(z))-1 , \
 abs(B_l (z))<=abs(z) abs(B_l'(0)) exp(C N^2 abs(z))
                            quad (l>=1).
$
For the latter factor $z$ from $B_l$.
Interpolating $P$ and taking
$abs(z)<=c/N^2$ gives
$
         abs(P(z)-P(0))<=C e^(-F) N^2 abs(z) .
$
The omitted Taylor tail vanishes at zero
and is bounded by $2 abs(z)^(N+1)$ in
this range. This proves (13), and in
particular the derivative estimate
$
                       abs(f'(0))<=C e^(-F) (2+F)^2 .         quad (14)
$
The same proof works with $e^(-F)$
replaced in the hypothesis by a fixed
constant times $e^(-F)$, changing the
conclusion by a constant factor.

#pagebreak()
= Holomorphic time

Work at $P in overline(D)$ with $J(P)>0$.
There is a flow disk for $T$ through $P$
with complex time $tau$, $abs(tau)<r_P$,
$
                   r_P=exp(-C_3 (B+s(P))) ,                  quad (15)
$
for an absolute $C_3$ large enough.
We choose the disk to have spatial
displacement less than $d/10$ and
$
  norm(z(tau)-z(0)-tau T(P))
                          <=abs(tau) J(P)/4 .                quad (16)
$
It stays in $norm(H)<3$ and in the
Green case $F>=1$ it stays in $Omega$.

To see this, start on the local branches
of the radicals. On a spatial ball about
$z(P)$ of radius $exp(-C(L+s(P)))$ each
square changes by less than half its
initial modulus. Use the
polynomial derivative bounds from the
formulas of page two and $abs(G_i)>=e^(-s(P))$.
There we have bounds $exp(C'(L+s(P)))$
for $H$ with its first two derivatives
and for $T$ with its first derivative.
Increasing $C_3$ gives (15) by ordinary
holomorphic Picard iteration and keeps
the image in that ball with as small
a change of $H$ as needed, say less than
$1/10$. At a Green level this uses
$norm(H(P))<=r/e$.

For (16) use the Lipschitz bound and
integrate along straight segments from
zero. In fact throughout this disk
$norm(T(z(tau))-T(P))<=J(P)/4$ by
Gronwall and the choice of $C_3$.
This also proves injectivity by taking
the displacement along any segment.

#pagebreak()
= Lifting the path

The time disk is in the common zero set
of the two rows since the holomorphic
field $T$ preserves both functions. The
rank remains two by page thirteen.
Hence we have a disk in the normalization,
and the time map is locally biholomorphic
there.

Some point of $D$ has spatial distance
from $P$ greater than $d/3$ by the
diameter definition. Join $P$ to such
a point by a path in $overline(D)$,
using the smooth boundary and connected
interior. Until it leaves the image of
$abs(tau)<r_P/2$ we can take its inverse
in time. It must leave by the displacement
bound. The first exit has a preimage on
the circle of radius $r_P/2$, with
continuous lifting through that time.
Indeed the closed half disk is still
inside the larger embedded disk. This
gives the continuum for (13) in time
rescaled by $r_P$.

For the field case use the entries of
$H/3$ as holomorphic functions bounded
by one on this disk. On the continuum
each has modulus at most $e^(-F)$.
Consequently
$
                norm(partial_T H(P))
                    <= C e^(-F) (2+F)^2/r_P .                quad (17)
$
Here $partial_T$ is the derivative in
time. This argument works just as well
at a boundary point as in the interior,
and does not require the *whole* time
disk to lie in $overline(D)$.

#pagebreak()
= The Green exhaustion

In the Green case $F>=1$ the same disk
supports a holomorphic function $f$ with
$
                          abs(f)=exp(-g_*) .
$
Indeed away from marks take the exponential
of $-g_*$ and a harmonic conjugate. Around
each mark the period of the conjugate is
an integer multiple of $2pi$. The singularity
there gives a removable zero of the
exponential, and the disk has no other
periods. The construction uses the part
of the normalization in $Omega$ and only
a single time disk.

Here $abs(f)<=1$ everywhere on the disk
and $abs(f)<=e^(-F)$ on the continuum.
In particular at a boundary point
$P in partial D$ with $J(P)>0$,
$
                    abs(2 partial g_* (T(P)))
                         <=C (2+F)^2/r_P .                   quad (18)
$
Use (14) divided by $abs(f(P))=e^(-F)$.

At the launch $Q$ we have
$abs(f(Q))<=e^(-F-1)$. By (13) on its
own time disk a closed disk of radius
$
                      r'=c r_Q/(2+F)^2
$
in time has $abs(f)<=e^(-F-1/2)$ for a
sufficiently small absolute $c>0$.
This disk stays in the same component
$D$ since it contains $Q$ and is connected.
We will use its boundary to compare
Green functions.
#pagebreak()
= Complex launches and boundary estimates

In the Green case suppose first $Q$ is
not a mark. On the circle just obtained
we have $norm(z-z(Q))>=r' J(Q)/2$ by (16).
On $D$ we have by the maximum principle
$
                   g<=C L-log norm(z-z(Q)) .
$
Thus on this circle $g<=C U_0$ for the
choice on page ten. Compare with $g_*-F$,
at least $1/2$ on the circle, on the
domain outside the disk. We get
$
                      g<=C U_0 (g_*-F)
$
near the boundary of $D$. This holds for
a mark also, with $U_0=1$, by page eight.
Compare inward derivatives and use (18).

In the field case instead apply (9)
in the time parameter using (17).
Both give at boundary points with
$J(P)>0$
$
        abs(2 partial g(T(P)))<=C U_0 (2+F)^2/r_P .           quad (19)
$
The notation uses the tangent lift from
page nine. In the field case (9) also
gives, by (2),
$
          abs(2 partial g(T(P)))<=C U_0 exp(F+C L+k(P)) J(P).
$
These two estimates can be used point by
point, taking the better one.

#pagebreak()
= Completing the Jensen estimate

Use (8) with $Z=z$ and $M_z=e^(C L)$.
Since $J(Q)>0$, we have $e_Q=0$. At
almost every boundary point in harmonic
measure,
$
           frac(abs(2 partial g),norm(z'))=
                   frac(abs(2 partial g(T)),J) .
$
The exceptional points are at most the
finite set where $J=0$ on the boundary.
Taking logs there by limits for integration,
we obtain by (10)
$
 cal(C)<= C L-log J(Q)+E log abs(2 partial g(T)) .
$
This is the tangent Jensen argument of
the #co with the launch and boundary
terms kept separately. Using page sixteen
and (15) gives (11), including the
pointwise minimum in the field case.

For example (11) and (2) in a field
domain give
$
 cal(C)<= C L+log U_0-log J(Q) \
   + E min(C(B+s)+2log(2+F), F+3k) .                          quad (20)
$
In a region where all terms with large
$s_i$ have $D_i>=5s_i/2$, one therefore
pays only the first bound or the direct
field cost $F+O(L)$ if the other depths
are $O(L)$. Very small squares need not
be expensive at moderate levels.
For extremely high levels the first
bound in the minimum does not distinguish
between active and inactive derivatives.

The remainder gives applications and
explains the losses in using these
estimates for the count.

#pagebreak()
= The required critical weight

Fix $A>=1$, $epsilon>0$ and suppose
$
          L<=A ell, quad ell=log(n+2), quad
                         R=log log log n .
$
Use sufficiently large $n$ in terms of
$A,epsilon$. Call a packet a list of
open half-planes through zero for the
roots $v_i$. In each domain of page two
the functions $G_i$ satisfy the hypotheses
on page two of the #hv with rank at most
five and at most three small entries, by
page three here. The log of the sum of
their Dirichlet energies plus two is
$O(n)$. Indeed cover all choices by at
most $4^n$ packets and apply (1) of the
#pa on the outer domain.

By (4) of the #hv, if every packet has
probability at most $e^(-epsilon n)$ from
a given launch, then
$
                            cal(C)>=c n R .                    quad (21)
$
The lower bound there uses only truncated
weights and so applies here. Also for
physical marks failing (21), with $c$
sufficiently small, there is a *common*
list of at most $exp(epsilon n/4)$ packets
capturing at least half the exit probability
of each. Indeed use pages fourteen to
sixteen there. The roots start positive
and the list of linear forms on
$(1,z,u)$ is fixed. The cyclic orders can
be the same for any initial deletion and
the polynomial number of deletions is
absorbed by decreasing $c$.

#pagebreak()
= Simultaneous levels at physical starts

Take any list of at most $exp(epsilon n/8)$
regular levels as on page two, with
$0<=F<=exp(epsilon n/8)$. Field and Green
levels can both be included. Then at all
but $exp(epsilon n)$ physical marks, (21)
holds at *every* indicated level, for
the component containing that mark.

Indeed for fixed level, by (1) of the #ee
the sum of the harmonic measures of the
marks in their respective domains is at
most $n^C (1+F)$ per packet. Use the list
on page eighteen and then sum over the
levels. The total upper bound for the
number of failures is
$
       2 n^C (1+e^(epsilon n/8))
                e^(epsilon n/4) e^(epsilon n/8)
                          <=exp(epsilon n).
$
This uses one branch marked at each
physical equilibrium. No regularity at
the equilibrium is assumed.

In particular we need no estimate of
the multiplicity of the launch in the
field case. For the two choices
$Z=z$ and $Z=(0,w)$ these orders
$
                  1+ord_Q dif z, quad 1+ord_Q dif w
$
can be different. The boundary comparison
on page eight works with the larger of
the two. Estimate (8) charges only the
order for the projection being tested.

The level list bound uses the *outer*
level $F$ itself in the sweeping estimate.
This differs from the differential argument
which gives (5) with an absolute additive
constant at the marks for every $F$.

#pagebreak()
= Ramification consequences

Consequently outside the same exceptions
on page nineteen, for every listed field
level we have simultaneously
$
      cal(R)_Phi>=c' n R, quad
               cal(R)_z+F+E k>=c' n R .                     quad (22)
$
Here (5) and (6) apply with $U_0=1$ for
all allowed $sigma$ simultaneously.
This compares with a random *holomorphic
projection*. No
critical point of a Green function occurs
in the definition (3). The expected count
uses the original weights $g(P)$ and
excludes the starting point.

For example an $o(n R)$ bound on
$cal(R)_Phi$ on components at $F=0$,
uniformly at physical marks, would give
a subexponential count. It would suffice
to have such a bound at any one of
polynomially many predetermined polynomial
levels, with the successful choice allowed
to depend on the mark. The projection
here includes the field divided by the
boundary level, which depends on $F$.

A corresponding assertion for complex
launches follows from (21) and the #ee.
For example let $F'>F$ with
$
               (F'-F)/(1+F)>=exp(epsilon n) .
$
At every launch with $g_*>=F'$ except
in balls of total spatial radii at most
$exp(-exp(epsilon n/4))$ the estimate (22)
holds on the field domain for large $n$,
without an upper bound on $F$.
Indeed on page four of the #ee take
$p=exp(-epsilon n/2)$ and use (21)
with $epsilon/2$. We have $U_0<=3$ by
$lambda(Q)>=g_* (Q)>=F+1$.

#pagebreak()
= When distance derivatives matter

Retain (21) and use a field level
$F<=c_1 n R$ with $c_1>0$ sufficiently
small. By (22), or by (7), there exists
$c_2>0$ such that
$
                         E k>=c_2 n R                         quad (23)
$
whenever at least one of the following
holds.
+ $cal(R)_z<=c_1 n R$.
+ $J(Q)>=exp(-c_1 n R)$.

Here $Q$ is a physical mark, or any
launch with (21) and $lambda(Q)>=F+1$.
The same proof of (22) works for the latter.

This forces many labels to reach depth
comparable to their own charge depths
in the *exit law*, under a moderate
starting depth condition. Suppose
$s(Q)<=c_3 n R$ with $c_3>0$ sufficiently
small. Then at least $c_4 n R/ell$ labels
satisfy
$
    D_i>=c_4 n R, quad
 D_i omega {5s_i/2-D_i>=c_4 n R} >= c_4 R .                  quad (24)
$
For the proof put $a=c_2 n R/2$ and
$k_i=(5s_i/2-D_i)_+$. We have
$
 k<= a+sum_i k_i 1_(k_i>=a), quad
                    k_i<=3D_i/2+C L .
$
Every label with a term in this sum
has $D_i>=c n R$. Thus each such
term is bounded by $2D_i$ times the
indicated event. We give the averaging
step next.

#pagebreak()
= Counting the required labels

Indeed by harmonicity
$
            E (k_i 1_(k_i>=a))<=C(s_i (Q)+C' L)
$
with $C'$ large since $s_i>=-C L$.
Apart from at most three labels each
bound is $O(ell)$. The total bound from
the exceptional three is at most
$C c_3 n R+O(ell)$. Choose $c_3$ small
enough compared to $c_2$. The sum over
the remaining labels of the expectations
on the left must be at least $c n R$
by (23). Discarding terms with expectation
below $c' R$ for sufficiently small $c'$
leaves at least $c n R/2$. The individual
upper bound gives the number claimed in
(24) and the bound by $2D_i$ on page
twenty-one gives the probability assertion.

At much higher levels Theorem 2 gives
a different necessary condition. Suppose
$Q$ satisfies its hypotheses and (21),
with
$
  log(1/d)+log(2+F)+log U_0=o(n R), quad j=o(n R).
$
Then on either domain
$
                          E s>=c n R .                        quad (25)
$
In particular the field depth itself may
be exponential with any fixed rate.
On field domains we may strengthen (25)
to
$
                     E min(C s,F+3k)>=c' n R
$
by (20), since the omitted additive costs
are $o(n R)$. These conclusions use the
actual tangent, with no independent
jet nonvanishing assumption beyond the
specified lower bound on $J(Q)$.

#pagebreak()
= Comparison with sign estimates

One should distinguish (25) from (24).
For exponential spreading at a single
launch with ordinary initial depths, the
#de on pages twenty-six to twenty-nine
already gives a stronger estimate of order
$n log n$ for the expected largest depth.
It uses a cyclic product and does not
need the two polar rows. One can rotate
initial directions and use the crossing
order there. A bounded number of initially
tiny entries can also be omitted in that
comparison. Thus (25) alone does not
improve the pole cost of the cyclic test.

The size in (24) requires the sign of
$5s_i/2-D_i$ as well. If this expression
is very negative then even a tiny square
need not give a large field derivative.
Condition (23) captures this distinction
when the spatial ramification or the
launch wedge has the indicated control.
The estimate does not assert that the
corresponding field terms are large at
exit. The derivative introduces an extra
power of the squared distance in the
denominator.

Finally, polynomial area per packet alone
does not control (3). The #rx gives
polynomial area for the scaled field graph
and the other coordinates, and polynomial
boundary flux per packet, with exponential
spreading. Its critical weight is large.
The proof of (5) applies to that field
domain too, so its averaged ramification
must be large as well. The example uses
a different defining equation for the
curve, and does not meet the exact polar
equations used for Theorem 2. We have no
uniform upper bound excluding (22) or
(24) on the actual domains.
