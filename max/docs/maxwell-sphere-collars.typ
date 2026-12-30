#set document(title: "Angular concentration near multiple sphere contacts")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let surf = link("maxwell-angular-surfaces.typ")[sphere localization lemma]
#let cap = link("maxwell-cone-capacity.typ")[cone estimate]
#let ct = link("maxwell-contact-transfers.typ")[ordering argument]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dc = $dif dif^c$
#let card = math.op("card")

= Angular concentration on spheres

A fixed set of Coulomb charges and one additional
charge at zero give angular equations independent
of the additional strength. On a sphere of squared
radius $s$ these are the critical point equations
for the restriction of the fixed potential.

At special values of $s$ several complex poles
can meet. We allow $s$ very close to such a value.
The price in the estimate will be polynomial in
the *logarithm* of the inverse gap. A direct use
of derivative bounds near the poles would instead
give a power of the inverse gap.

The other price will depend on the number $b$ of
sites close to one contact. For example, the result
will apply when no five sites are close to a circle,
even with arbitrarily many exact four-site circles.
It also allows $b$ growing sublinearly.

== Method

We integrate a regularized logarithm over the
projective sphere, using all choices of radicals.
A cyclic product favors the desired signs. We
truncate its denominators where they are small.
This creates a term of the wrong sign in the
integral. On its support, all the small denominators
lie in isolated neighborhoods where we can keep
the other signs fixed. We transfer two derivatives
from the cutoff to the logarithm on each such
neighborhood. Only a logarithmic factor is left.

The #cap gives the local step passing from
the integral to a restriction on projections.
Here we also rescale the projective metric to
test very small disks. These results are on paper.

#pagebreak()
= Sites, order and contact size

Take $n>=1$ fixed sites $p_i$ of norm at most two
in real three-space, besides $p_0=0$. For
$L>=log(n+2)$ suppose all gaps and all triangle
double areas are at least $e^(-L)$, including
those involving the origin. Use real or complex
strengths with
$
                 e^(-L)<=abs(q_i)<=1 quad (1<=i<=n).
$
Use bilinear dot and cross products and Hermitian
norms. Put $Q_i (x)=(x-p_i) dot (x-p_i)$. At the
fixed sites take a cyclic order with at most
$kappa>=1$ edges crossing any threshold of
$
            abs(a+c dot p_i+d norm(p_i)^2)
$
with complex coefficients. A crossing has exactly
one endpoint at or below the threshold. One can
use $kappa=O(n^(2/3))$ by the #ct. On a bounded
number of fixed degree rational curves one can
use $kappa=O(1)$ by clearing the parameter
denominators and counting sign intervals.

For every triple of fixed sites take the two
contacts
$
                    z=c plus.minus ii R v ,
$
where $c,R$ are its circumcenter and radius and
$v$ is a real unit normal to the triangle.
The squared distances to the three sites vanish
there. Take
$
 b=max lr((1,max_z card{i>=1:abs(Q_i (z))<=e^(-L)}))          quad (1)
$
using only these contacts, with $b=1$ if there
are none. For real sites the exact incidences at
$z$ are the sites on the circle. Indeed the
imaginary part enforces its plane, and then the
real part enforces its radius.

Neither the order nor (1) uses the variable
charge at zero.

#pagebreak()
= The projection bound

Take $H>=L$ and $e^(-H)<=s<=e^H$ real, separated by
at least $e^(-H)$ from every $norm(p_i)^2$ and every
$z dot z$ on page two. Use any real center $x_0$
with
$
       norm(x_0)^2=s, quad min_(i>=1) Q_i (x_0)
                              >= e^(-L) max(1,s).
$
In a real orthonormal frame $e_1,e_2,e_3$ with
$x_0=sqrt(s)e_3$, write
$
 x(w)=w_1 e_1+w_2 e_2+sqrt(s-w_1^2-w_2^2) e_3, \
              h(x)=sum_(i=1)^n frac(q_i x times p_i,Q_i (x)^(3/2)).
$
The sign of $h$ is immaterial. Use the positive
axial root at the center and *any* choices of the
distance roots, continued holomorphically. Put
$
        D>= C_0(L+abs(log s)), quad r=e^(-D), \
                     E=exp(C_1(kappa L+b)).
$

*Theorem.* For sufficiently large absolute
$C_0,C_1$ and $P>=E H D$, consider
$
      norm(w)<=r/10, quad w in CC^2, quad
                      norm(h(x(w)))<=e^(-P).                 quad (2)
$
If the projection onto $Re w_1$ contains an
interval, its length is at most
$
                     r exp(-P/(E H D)) .                     quad (3)
$
In particular this bounds diameters of connected
subsets up to an absolute factor, by taking either
coordinate and either real or imaginary part.
The same result holds for $Im w_1$ by the proof.

The polynomial dependence on $D$ allows a
projection at any prescribed small scale. Even
$H,D$ polynomial in $n$ give $E H D=exp(o(n))$
when $kappa L+b=o(n)$.

#pagebreak()
= A compact surface

Write $a=1/max(1,s)$. Use homogeneous coordinates
$Y=(X,u) in CC^4$ on the smooth projective quadric
$
         X dot X=s a^2 u^2, quad x=X/(a u)
$
with the last formula for $u!=0$. Define
$
     G_i=a(s+norm(p_i)^2) u-2p_i dot X, quad C_i=X times p_i .
$
For $u!=0$, $G_i=a u Q_i (x)$. All form coefficients
are bounded absolutely. Delete the zeros of the $G_i$.
Use the finite unramified cover with
$
       v_i^2=G_i, quad K=sum_i q_i C_i/v_i^3 .
$
Precisely, use one local representative $Y$ and
all choices modulo simultaneous reversal. A change
$Y mapsto c Y$ scales the roots by a common square
root of $c$. The local sign ambiguity drops out of
all norms and ratios below. This defines a smooth
complex surface $M$ with a finite map to the open
part of the quadric.

*Clearance at fixed radius.* For $norm(Y)=1$,
$
       norm(K)<=3 quad ==> quad
                       min_i abs(G_i)>=e^(-C H).              quad (4)
$
Indeed use $(X,a u)$ in the #surf on pages ten
and eleven there, using $H$ for both its parameters
up to an absolute factor. Its norm $d$ lies between
$e^(-H)$ and one. At the corresponding unit
representative the sum is $sqrt(d) K$, and the
forms are $G_i/d$. The proof of (10) there allows
the bound three in place of one by changing an
absolute constant. Use the lower bounds on the
charges. Thus the region $norm(K) norm(Y)^(1/2)<=3$
is compact in $M$.

This is the only use of the separation of $s$ from
the exceptional numbers. We need much more uniform
information on the *places* where (4) can be weak.

#pagebreak()
= Locating the small denominators

For this step take $norm(Y)=1$ and $norm(K)<=3$.
Write $B$ for changing upper bounds $exp(C L)$,
independent of $H$. We claim that for any sufficiently
large fixed $m$ one can take $m'$ large depending on
$m$ such that
$
   min_i abs(G_i)<=exp(-m' L) quad ==> quad
     norm(x-p_i)<=exp(-m L) " for some " i
$
or $norm(x-z)<=exp(-m L)$ at some contact of page
two. In both cases $s<=B$, $abs(a u)>=1/B$.
The constants in the bounds on $s,a u$ can be
fixed before $m$.

Here are details. For two distinct small forms,
$abs(G_i),abs(G_j)<=exp(-C_2 L)$, the two angular
columns have least singular value at least $1/B$.
To check this, let $Y_*(s)$ be the real vector
in the span of $p_i,p_j$ with
$
          2 p_l dot Y_*(s)=s+norm(p_l)^2 quad(l=i,j).
$
Its norm times $a$ is at most $B$ by the triangle
area. If the determinant $det(X,p_i,p_j)$ were
also small, projection to this span would give
$
             X=a u Y_*(s)+O(B exp(-C_2 L)).
$
This uses the determinant threshold $exp(-C_2 L)$
and the same triangle bound. Hence $abs(u)>=1/B$.
But $a^2(norm(Y_*(s))^2-s)>=1/B$. For bounded $s$
use
$
   norm(Y_*(s))^2-s=norm(Y_*(s)-p_i)^2
                        >=norm(p_i-p_j)^2/4 .
$
For $s>=64$ use $norm(Y_*(s))>=s/4$.
This contradicts the quadric equation for large
$C_2$. Finally with any small form $norm(X)>=1/B$
because $a(s+norm(p_i)^2)>=e^(-2L)$. The wedge
of the columns has norm $norm(X) abs(det(X,p_i,p_j))$.

#pagebreak()
= One site or one triple

Take a label $i$ attaining the minimum, and put
$delta=exp(-m_0 L)$ with $m_0$ large. If there
are two but no three forms with modulus at most
$delta$, the pair bound and the field equation
give
$
        abs(q_i)/abs(G_i)^(3/2)<=B(3+n delta^(-3/2)).
$
This excludes the premise for $m'$ sufficiently
large after $m_0$. If only $i$ is below the threshold,
the same calculation without inversion makes
$norm(C_i)<=delta$ by increasing $m'$.

In this single case project $X$ onto $p_i$.
In the triple case subtract three form equations
in pairs as on page thirteen of the #surf. We get
respectively
$
 X &= a u frac(s+norm(p_i)^2,2norm(p_i)^2) p_i+O(B delta), \
 X &= a u c+t v+O(B delta), quad abs(t)<=B .
$
Here $c,R,v$ are the circle data of that triple,
all bounded by $B$ by solving the circumcenter
equations with the triangle margin. In the single
case $abs(u)>=1/B$ by normalization, and the
quadric gives
$
                 a^2 abs(s-norm(p_i)^2)^2<=B delta .
$
Thus $s<=B$, $abs(a u)>=1/B$ and
$norm(x-p_i)<=B sqrt(delta)$.

In the triple case the quadric and one small form
give $abs(t^2+(a u R)^2)<=B delta$. Hence
$
                   X=a u z+O(B sqrt(delta))
$
at one of the two contacts. Normalization again
gives $abs(a u)>=1/B$, so $s<=B$ and the same
error estimate holds for $x-z$. Take $m_0$
large after $m$ and then $m'$ large. This proves
the location claim.

#pagebreak()
= Disjoint neighborhoods

Fix $m$ large as above. Take in ordinary complex
$x$ coordinates the union of the open balls of
radius $3 exp(-m L)$ about all sites and contacts
from the claim. Use the connected components of
this union. Each has diameter at most
$C(n+2)^3 exp(-m L)$ by the number of balls. Its
part on the sphere may be disconnected. We use
the entire part. There is no need for regularity
of its boundary.

Only components containing a point in the premise
on page five will be used. In one such component
choose one of its centers $z$ and put
$
                I={i:abs(Q_i (z))<=e^(-L)} .
$
If there is a contact center, choose one. If
there is none, there is only one site by the
site gaps. In that case take $I$ to consist of
that site alone. Thus $card I<=b$ in either case.
On the whole component the other squared distances
are bounded below by $1/B$ by Lipschitz continuity.
Use the site gaps squared in the single case.
Also $s<=B$, and in the representative
$Y=(x,1/a)$ the forms are $Q_i (x)$.

The exterior labels $i in.not I$ admit fixed
reference square roots on the entire component.
Indeed even on the ball about $z$ of twice the
diameter each $Q_i$ differs from its central value
by at most $(n+2)^(-3)$ times that modulus, by
the choice of $m$. The reference arguments and
log moduli therefore change by at most
$2(n+2)^(-3)$. A sign choice for the exterior
roots is fixed throughout this neighborhood.
On the sign cover modulo simultaneous reversal
one may use an exterior label to fix that reversal
if available, or simply use all sign choices on
the chart when estimating nonnegative integrals.

#pagebreak()
= Forms on the cover

Use $dif^c=ii (overline(partial)-partial)/(2pi)$ and
write products of forms as exterior products.
For any invertible linear map $A$ of $CC^4$ with
$
           norm(A)<=1, quad norm(A^(-1))<=e^U, quad U>=1 ,
$
let $omega_A=dc log norm(A Y)$, and write $omega$
for $A$ the identity. These positive forms on
projective space are pulled back to $M$. We keep
the dependence on $U$ explicit.

For $P>=1$ set
$
    f=frac(1,2) log lr((
     norm(Y) lr((norm(K)^2+e^(-2P) sum_i abs(v_i)^(-2)))
                           )), quad T=dc f .
$
The expression is independent of scale. In a
local section the vector in the logarithmic norm
is holomorphic and nonvanishing. Thus $f$ is
smooth plurisubharmonic, $T>=omega/2$.
Take a smooth nonnegative probability density
$l$ supported in $(0,1)$ with mean $1/2$ and put
$
  g(t)=integral (u-t)_+ l(u) dif u, quad
                       lambda=g(f), quad S=T+omega_A .
$
Then $lambda$ has compact support by (4), since
$e<3$. Also
$
      dc lambda=g'(f) T+l(f) dif f dif^c f ,
$
with $g'<=0$ and $g'(t)=-1$ for $t<=0$.

We first establish a bound on the mass in a
small chart. Its logarithmic dependence on the
condition number of $A$ will permit a choice of
$A$ adapted to that chart. The forms $T$ and $S$
are smooth and closed, including at a zero of
the angular equations.

#pagebreak()
= Truncating the denominators

Choose a smooth convex nondecreasing $chi$ equal
to the positive part outside $[-1,1]$ and no
smaller than that part. Use convolution with
a symmetric probability density. With $m'$ as
on page five put $delta=exp(-(m'+3)L)$ and
$
     psi_i=chi lr((log frac(delta norm(Y),abs(G_i)))),
          quad rho_i=abs(v_i) exp(psi_i/2).
$
Then $dc psi_i>=0$, since $G_i$ is nonvanishing
on $M$. On $f<=1$, each $psi_i$ is bounded by
$C H$ by (4). Its support there is inside the
disjoint neighborhoods of page seven and stays
away from their boundaries. In fact $psi_i$
can be supported only at
$abs(G_i)<=e delta norm(Y)$, so the location
claim applies even on the closure.

For arbitrary fixed phases $alpha_i$ define
$
    W=product_(i arrow.r j)
              frac(abs(alpha_i v_i+alpha_j v_j)^2,4 rho_i rho_j),
    quad
    V=W lr((frac(norm(A Y),rho_1^2)))^(1/U) .
$
Use the cyclic edges on the fixed labels, with
a loop for one label. The weights are globally
defined and smooth. On the complement of their
zero set, $dc log W=-sum_i dc psi_i$, using
holomorphy of the numerators and nonvanishing
of the roots. Thus
$
          dc V >= V lr((omega_A/U-2 sum_i dc psi_i)).          quad (5)
$
The inequality extends by continuity, also
holding on any open part where $V=0$.

The last factor in $V$ lies between an absolute
positive constant and $exp(C L)$. Indeed the
forms $G_i$ on unit representatives are bounded
above by a constant, while $rho_i^2>=delta norm(Y)$.
No lower bound for an untruncated distance enters.

#pagebreak()
= The cost of fixing exterior signs

Write $E_0=exp(C(kappa L+b))$ for changing bounds.
At $norm(Y)=1$,
$
         sum_(i arrow.r j) abs(log(rho_i/rho_j))
                                       <=C kappa L .          quad (6)
$
The logs are a common nondecreasing function
of $abs(G_i)$ with range of length $O(L)$.
Integrate the crossing bound over all levels.
Common rescaling of $Y$ leaves (6) unchanged.

At fixed $Y$ the sum of $V$ over all signs is
at most $E_0$. Within a neighborhood of page
seven we have the stronger estimate
$
 sum_"exterior choices" sup_"position and other signs" V
                                     <=E_0 .                  quad (7)
$
To see this, bound each edge by
$exp(abs(log(rho_i/rho_j)))$, by the triangle
inequality and $abs(v_i)<=rho_i$. For an edge
with both endpoints exterior the factor in $W$
is exactly
$
    cosh(t) frac(1+epsilon_i epsilon_j cos(theta)/cosh(t),2),
    quad t=log(rho_i/rho_j),
$
where $theta$ is the argument difference of the
rotated reference roots and $epsilon_i$ are their
signs. Indeed the exterior labels have $psi_i=0$,
taking $m'$ sufficiently large. The fraction is
bounded by its value at the center plus
$C/(n+2)^3$ by the variation bounds on page seven.

Charge the exponentials and hyperbolic cosines
together to (6). The remaining fractions are
weights on paths of exterior vertices. Given
one endpoint sign, summing over the next costs
at most $1+C'/(n+2)^3$. There are at most $b+1$
paths. For a full cycle just omit one fraction,
which is at most one before approximation.
This proves (7), and proves the fixed point
bound by treating all untruncated signs likewise
or by the following direct calculation.

#pagebreak()
= The sum at a fixed point

For completeness take all choices at a single
point, even with truncated denominators. Replacing
a length $abs(v_i)$ by $rho_i$ in a sum of vectors
might reduce its norm. Instead expand the product
as an average over signs. Write
$
       z_i=alpha_i v_i, quad
       A_(i j)=frac(abs(z_i)^2+abs(z_j)^2,4 rho_i rho_j).
$
In each squared factor the sign-dependent term
has modulus at most $A_(i j)$. After summing over
all signs only the empty and the full sets of
sign-dependent edges can survive, by evenness
at each vertex. This includes cycles of length
one and two. Therefore
$
 sum_"signs" W <= 2 product_(i arrow.r j) 2 A_(i j)
       <=2 product_(i arrow.r j) cosh(log(rho_i/rho_j)).
$
Apply (6). This proves the claimed fixed point
bound independently of the neighborhoods.

== Two uses of integration by parts

Since $S$ is closed and $lambda$ has compact
support, (5) and Stokes give
$
 &integral lambda V omega_A S/U
     +integral V (-g'(f)) T S \
 &quad <=integral V l(f) dif f dif^c f S
                      +2 sum_i integral V lambda (dc psi_i) S .    quad (8)
$
All terms are nonnegative. For the last term
work on one neighborhood and fix the exterior
signs. On this part of the cover,
$
    integral lambda (dc psi_i) S
        =integral psi_i (dc lambda) S
        <=C H integral l(f) dif f dif^c f S .                 quad (9)
$
Indeed the joint supports are compact inside
the neighborhood, so one can insert a smooth
cutoff equal to one there in the integration by
parts. There are no derivatives of $V$ in (9).
We pay its supremum from (7) *before* using (9).

#pagebreak()
= Area in the transition region

We bound the right sides of (8) and (9). Write
$D_f=dif f dif^c f$. On $0<f<1$ we claim
$
  integral V D_f S <= E_0,                                    quad (10)
$
and over any one neighborhood with fixed exterior
signs
$
                        integral D_f S <= E_0.                quad (11)
$
All integrals on this page use this same transition
region. On a local projective chart let
$
            Z=(K,(e^(-P)/v_i)_(i=1)^n).
$
If $norm(Y)$ is bounded above and below by positive
constants, so is $norm(Z)$ there. Then both $D_f$
and $T$ are bounded above by a constant times
$
                  dc norm(Y)^2+dc norm(Z)^2
$
by differentiation. Bounds with factors up to $B$
work when $norm(Y)$ and its inverse are at most $B$.

First consider points outside the neighborhoods.
There $abs(G_i)>=exp(-m' L)$ at unit normalization
for every label. Use charts with a largest coordinate
of $Y$ set to one. All derivatives of $Z$ through
first order in the ambient affine coordinates are
bounded by $B$. Hence $D_f,T<=B omega$ by comparison
on the bounded projective charts. Sum over signs
by page eleven. Both $integral omega^2$ and
$integral omega omega_A$ on the quadric have an
absolute bound. Indeed the difference of the two
forms is $dc log(norm(A Y)/norm(Y))$, so the latter
integral equals the former by Stokes. The former
is constant by the projective degree formula or by
the projection estimate on page fourteen.

This proves the part of (10) outside the neighborhoods.
Inside them it suffices to prove (11) by (7) and
the polynomial number of components. There the
individual derivatives can be arbitrarily large
as the separation of $s$ deteriorates.

#pagebreak()
= Keeping the singular terms together

Use $Y=(x,1/a)$ on a neighborhood as on page seven.
On it $norm(Y)$ and its inverse are at most $B$
and all exterior roots and inverse roots have
the same bounds. The exterior contributions to
$Z$ and their derivatives cost at most $B$.
Keep jointly the coordinates
$
         Z_I=lr(( sum_(i in I) q_i C_i/v_i^3,
                                 (e^(-P)/v_i)_(i in I) )).
$
They have norm at most $B$ on $0<f<1$ by subtraction.
No separate estimate on each summand in the first
entry is required. We have
$
        D_f,T <= B dc (norm(x)^2+norm(Z_I)^2).
$

On each region where a specified coordinate of
$A Y$ has largest modulus take the three ratios
$z'$ of the others to it. Then $norm(z')<=2$ and
$omega_A<=C dc norm(z')^2$ by the local formula
for the projective metric. Consequently (11)
follows if the area with complex dimension two
in $(x,Z_I,z')$ is bounded by $E_0$ with multiplicity.
We count all signs on $I$.

For a direct degree bound introduce $y_i=1/v_i$ for
$i in I$, imposing
$
               x dot x=s, quad y_i^2 Q_i (x)=1 .
$
These equations describe a smooth complex surface.
The functions $Z_I$ are polynomial in $(x,y)$
of degree at most four, and the $z'$ are ratios of
affine functions with the same denominator. The
coefficients may depend arbitrarily on the data,
including $A$ and $P$.

#pagebreak()
= The projection estimate

Expand
$
        (dc (norm(x)^2+norm(Z_I)^2+norm(z')^2))^2 .
$
Apart from absolute constants this sums the
pullbacks of four-dimensional volume by all pairs
of the complex coordinates. On the full rank part
for each projection, use change of variables with
multiplicity in coordinate charts. On the rest
the pullback volume vanishes.

The relevant image lies in a ball of radius $B$.
At any specified values the full rank preimages
are isolated solutions of the equations on page
thirteen with two extra equations of degree at
most four after clearing nonzero denominators.
Bézout gives at most
$
                        2 dot 4^(card I+2)
$
such solutions, even in the presence of other
components. One can use the sum of degrees over
all components at each cut, retaining components
contained in the next hypersurface. The number
of projection pairs is polynomial in $n+2$.
This proves (11), and completes (10). The same
argument with two ordinary projective coordinates
in bounded charts gives the area bound for
$omega^2$ on page twelve.

Applying (9) on each neighborhood, multiplying by
the supremum of $V$ there at fixed exterior signs,
then using (7), (10), (11) in (8), gives
$
  integral_(f<=0) V
          ((1-f) omega_A+T)(omega_A+T)<=E_0 H U .             quad (12)
$
Indeed $lambda>= (1-f)/2$ there. The factors
from summing over the labels and neighborhoods
and products of a fixed number of bounds $E_0$
are absorbed by increasing the absolute constant
in $E_0$. The only cost involving $H$ comes from
$psi_i$ in (9), and no derivative of $A$ in
projective coordinates entered the degree bound.

#pagebreak()
= A metric at the test scale

Return to the chart of page three with $w=r y$,
$norm(y)<1$. Put $Y(y)=(x(r y),1/a)$ and
$M_0=norm(Y(0))$. Then $1<=M_0<=2 max(1,s)$.
Use the linear map $A$ multiplying the line
$CC Y(0)$ by $r/M_0$ and equal to the identity
on its Hermitian orthogonal complement. Thus
$U=C D$ suffices on page eight. On this chart
$
                      omega_A>=c dc norm(y)^2 .              quad (13)
$
In fact
$
  A Y(y)/r=Y(0)/M_0 + y_1(e_1,0)+y_2(e_2,0)
                                            +O(r/sqrt(s)).
$
This estimate holds in first derivatives too
by the square root formula. The three displayed
directions are orthonormal. For the leading affine
map the logarithm of its norm has positive complex
Hessian bounded below on the unit ball, as follows
from $frac(1,2)log(1+norm(y)^2)$. Taking $C_0$
large proves (13).

For every label $abs(G_i (Y(0)))/M_0>=c e^(-L)$
by the distance condition on page three and
$M_0<=sqrt(2) max(1,s)$. The relative variations
of the forms on the chart are at most $1/(100n)$
by the expansion for $x$ and the bound on $D$.
In particular all $psi_i$ vanish and the chosen
radicals give one chart in $M$. Take $alpha_i$
so the rotated roots are positive at the center.
Then $V>=c$ everywhere on the chart. Indeed
each rotated argument stays within $1/n$ of zero,
so the arithmetic-geometric mean inequality gives
$
     W>=cos(1/n)^(2n)>=c
$
by the edge formula on page nine. The other
factor is bounded below as shown there.

#pagebreak()
= The projected set

In the chart $K=h(x)$ since $G_i=Q_i$. If (2)
is empty we are done. Otherwise $f<=0$ throughout
the unit ball in $y$ and $f<=-P/2$ on (2).
Indeed with $J=L+abs(log s)$ the forms, roots,
their inverses and the norm of $Y$ have bounds
$e^(C J)$. The spatial derivatives of $K$ cost at
most $e^(C J)$ before rescaling by $r$. The regularizing term costs at most
$e^(-2P+C J)$ in the squared norm. Enlarge $C_0,C_1$
as necessary. We also have
$
                      norm(nabla_y f)<=exp(P+C J)
$
by the lower bound $norm(Z)>=exp(-P-C J)$ and
the derivative formula. Equations (12), (13) give
for $omega_0=dc norm(y)^2$
$
   integral ((1-f) omega_0+T)(omega_0+T)<=E_0 H D
$
on this ball.

Apply pages five to eight of the #cap with
$N=P/2$. The gradient hypothesis follows from
the preceding bound. In the projection argument
there, connectedness of the tested set is used
only to produce an interval of real parts. Here
take the given interval, of length $l$ after
rescaling. A closed subinterval suffices. Lift
equally spaced samples to points of (2) and take
a weak limit of the uniform measures projected to
$y_1$. The resulting measure is supported on that
compact projection and has uniform real projection
on the subinterval.

Thus the bounded potential and slice estimates
(3), (4) on pages six and seven there and the
one-point lower bound on page eight give
$
                 P<=C E_0 H D log(2/l).
$
Take limits over the subintervals. Choose $C_1$
large enough after the constants in $E_0$.
Since $P>=E H D$, this gives (3) upon restoring
the factor $r$. Rotation of the first complex
coordinate permits imaginary projection as well.
