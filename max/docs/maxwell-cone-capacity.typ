#set document(title: "Small stationary fields on a Coulomb contact cone")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let ct = link("maxwell-contact-transfers.typ")[contact transfer test]
#let cc = link("maxwell-connected-transfers.typ")[connected example]
#let ii = math.upright("i")
#let wedge = $∧$
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let tr = math.upright("T")
#let dc = $dif dif^c$
#let calP = math.cal("P")

= Small fields on a contact cone

In the #ct a weak site can have
a very small squared distance along a path.
Its field can then have appreciable size even
for a very small strength. We study the limiting
problem where this distance vanishes and the
coefficient of its column is free.

*Result.* On the exact cone of one such site,
the places where the other columns nearly cancel
modulo that column come in small clusters. We
bound their diameter in terms of the accuracy
of cancellation. We bound their number for any
one list of half-planes specifying the radicals.

For example suppose the site margins are inverse
polynomial and the retained strengths have
logarithmic depths at most $n^(4/5)$. At accuracy
$
                      exp(-exp(n^(9/10)))
$
the number of clusters meeting one such packet
is $exp(o(n))$, and even an unrestricted path in
the region of this accuracy has diameter at most
$exp(-exp(n^(9/10)/2))$ for large $n$.

The proof uses a cyclic product on a branched
cover, followed by integration by parts in two
complex dimensions. A local estimate passes
from the resulting integral to a diameter using
the logarithmic potential of a projected path.
There is no assumption on the degree, length
or curvature of the path.

The required accuracy limits the application.
An error from replacing a near contact by an
exact one can exceed this accuracy. We return
to that issue at the end.

#pagebreak()
= The field with one free column

Use the setting of the #pa. There are
$n>=4$ real sites $p_i$ in the unit ball of
three-space. Every four distinct columns among
$
             (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $e^(-L)$,
where $L>=log(n+2)$. Choose a label $j!=1$
and any subset $S$ containing $1$ and omitting
$j$. Use arbitrary nonzero complex strengths
on $S$ with
$
        abs(q_1)=1, quad e^(-h)<=abs(q_i)<=1 quad (i in S),
        quad h>=0.
$
Only these strengths will occur.

For $z in CC^3$ use the bilinear dot and cross
products, and Hermitian norms. Set
$
 b_i=p_i-p_1, quad u=z dot z, \
 G_i=1-2 b_i dot z+norm(b_i)^2 u, quad
             C_i=(z-u b_i,z times b_i).
$
Work on the surface $X$ of all choices
$
      G_j=0, quad v_i^2=G_i!=0 quad (i in S), quad v_1=1.
$
We measure cancellation by the exterior product
$
 H_S=sum_(i in S) frac(q_i C_i,v_i^3), quad F=H_S wedge C_j.
$
In particular
$
     norm(F)=norm(C_j) dist(H_S, CC C_j).
$
The definition includes the vertex where
$C_j=0$. A packet $calP$ prescribes an open
half-plane through zero for each $v_i$.
We take diameter in the Euclidean coordinates
$(z,(v_i)_(i in S))$.

#pagebreak()
= Statement

Write $K=n^(2/3)L$ and $X(t)={x in X:norm(F(x))<e^(-t)}$.
Constants denoted by $C,c$ are positive and
absolute and may change with the estimate.

*Theorem.* For a sufficiently large absolute
$C_0$ put
$
                  E=exp(C_0(K+h)).
$
Whenever $P>=E$, the following hold.

+ Every connected component of $X(P/2)$
  has diameter at most $exp(-P/E)$.
+ For any packet $calP$, at most $E$ of these
  components meet
  $
             calP inter {x in X:norm(F(x))<=e^(-P)} .
  $

These are components on the full surface. The
joining paths may leave the packet. In particular
$F=0$ has at most $E$ points per packet, by
taking $P$ large for any finite set of distinct
points. There are only finitely many packets
needed to cover all radical choices, for example
by four half-planes per label. Thus the full zero
set is finite. No multiplicity weights are
asserted.

On a region where one measures distance to the
line $CC C_j$ instead, a factor $e^(C L)$ in
the accuracy suffices on $norm(z)<=e^(C' L)$
for any fixed $C'$. This follows immediately
from the formula on page two.

At a smooth point of the ordinary physical
cone $(x-p_j) dot (x-p_j)=0$, away from the
other poles, this fit has an interpretation in
terms of the potential. We give it on the next
page before proving the estimate.

#pagebreak()
= Stationarity and plan of proof

In the chart
$
    R_i^2=(x-p_i) dot (x-p_i), quad R_1!=0, \
      z=(x-p_1)/R_1^2, quad v_i=R_i/R_1 quad (i in S)
$
take all the indicated $R_i$ nonzero. On the
cone, $G_j=0$. The linear embedding
$
      f mapsto (f,-(x-p_1) times f)
$
takes $(x-p_i)/R_1^2$ to $C_i$. Hence away
from $x=p_j$ the equation $F=0$ means
$
           sum_(i in S) q_i frac(x-p_i,R_i^3) in CC (x-p_j).
$
This is precisely stationarity of the potential
$sum_(i in S) q_i/R_i$ on the cone. Its gradient
is the negative of the displayed sum and the
tangent space is the bilinear orthogonal plane
to $x-p_j$. The theorem also applies where this
physical chart is unavailable.

We first give a local estimate for a smooth
plurisubharmonic function $f$ on a two-dimensional
complex ball. We will estimate the diameter of
a path on which $f$ is very negative. The inputs
will be integrals involving both $-f$ and the
positive form $dif dif^c f$.

For the application we parametrize the cone by
two complex variables and use a regularized
logarithm of $norm(F)$. A sign weight gives the
required local integrals uniformly over all
choices. One more application of the same
integral bound counts components by comparison
with a regularized logarithmic pole inside each.

#pagebreak()
= A local diameter estimate

Use $dif^c=ii (overline(partial)-partial)/(2pi)$
so $dc log abs(t)$ is a unit mass at zero in one
variable. Write products of forms as exterior
products. Let $f<=0$ be smooth plurisubharmonic
on the unit ball of $CC^2$ with coordinate $y$,
and put
$
     lambda=1-f, quad T=dc f, quad
     omega=dc norm(y)^2, quad S_0=omega+T .
$
Suppose for $M>=1$ that
$
       integral (lambda omega+T) S_0 <= M                       quad (1)
$
over the ball. All forms integrated here are
nonnegative.

*Lemma.* Let $N>=10$ and $norm(nabla f)<=e^(4N)$.
Every compact connected set in the ball of
radius $1/10$ on which $f<=-N$ has diameter
$delta$ satisfying
$
                        delta<= C exp(-c N/M) .                      quad (2)
$
We will need a way to replace $omega$ in
$integral lambda omega S_0$ on a smaller ball
by the complex Hessian of a bounded
plurisubharmonic function. This step retains
the linear dependence on $M$.

Let $chi$ be a smooth real cutoff supported in
the ball of radius $9/10$, equal to one on the
ball of radius $3/4$, with bounded first and
second derivatives. Take a smooth plurisubharmonic
$g$ with $abs(g)<=1$ and set
$
   A(a)=integral chi^2 lambda (dc a) S_0, quad
   Y=integral chi^2 lambda dif g dif^c g S_0 .
$
In particular $A(g),Y>=0$.

#pagebreak()
= The mixed terms

Twice integrating by parts gives
$
  A(a) &= integral a chi^2 (dc lambda) S_0
          -integral a lambda (dc chi^2) S_0 \
       &quad -2 integral lambda dif a dif^c (chi^2) S_0 .
$
Indeed first transfer $dc$ onto $chi^2 lambda$,
using closedness of $S_0$. In the mixed terms
use the symmetry of $dif a dif^c b S_0$ for
real functions and transfer the derivative
of $lambda$ onto $a dif^c (chi^2)$. This gives
the displayed signs.

Take $a=g$ or $a=g^2$. Since $dc lambda=-T$,
the first two terms in modulus cost at most
$C M$ by (1). The last term costs at most
$C sqrt(M Y)$ by Cauchy-Schwarz for the
nonnegative pairing with $lambda S_0$, using
$dif(chi^2)=2 chi dif chi$. Thus
$
          abs(A(g))+abs(A(g^2))<=C(M+sqrt(M Y)).
$
But
$
    2 Y=A(g^2)-2 integral chi^2 lambda g (dc g) S_0
                      <=abs(A(g^2))+2 A(g).
$
Absorbing the square root gives
$
                    Y+A(g)<= C M .                            quad (3)
$
For a continuous bounded plurisubharmonic $g$
we use only the estimate for $A(g)$, with the
bound multiplied by $sup abs(g)$ if needed.
It follows by convolution on a slightly smaller
ball containing the cutoff support, passing to
the limit against the fixed smooth forms. Thus
no product of nonsmooth Hessians is needed.

#pagebreak()
= Projecting the connected set

Suppose the diameter is $delta>0$. Use unitary
coordinates $(w,t)$ such that the real parts
of the first coordinates of two diameter points
differ by $delta$. The projection onto $w$ then
supports a probability $mu$ whose real part
projection is uniform on an interval of length
$delta$. Indeed take equally spaced real parts
on that interval, choose one projected point
for each, and take a weak limit as their number
increases. Existence of all the points uses
connectedness.

On the unit disk the logarithmic potential
$
           g(w)=integral log abs(w-a) dif mu(a)
$
is continuous and $abs(g)<=C log(2/delta)$.
In fact a disk of radius $s$ has mass at most
$min(1,2s/delta)$, which gives this bound by
integrating over logarithmic scales. The tail
of the logarithmic singularity tends uniformly
to zero by the same estimate. The function is
subharmonic with $dc g=mu$ on the disk, and
plurisubharmonic when pulled back by the first
coordinate.

Apply (3) to this pullback. By slicing the
current $dc g$ in the product coordinates we get
$
  integral lr(( integral_(abs(t)<1/2) lambda
                      (omega+T)|_(w) )) dif mu(w)
                       <= C M log(2/delta).                   quad (4)
$
The restriction inside the integral is to the
$t$-disk at the indicated $w$, where $chi=1$
on the support in question. This slicing follows
also by Fubini for smooth approximations to
$g$ with the original cutoff in place, then
dropping the cutoff outside the smaller disk.

#pagebreak()
= One point on a slice

Each $w$ in the support of $mu$ has a point
$t_0$ of modulus at most $1/10$ with
$f(w,t_0)<=-N$. Work in that slice centered at
$t_0$, and put $R=1/12$ and $r=e^(-5N)$.
Write $m(s)$ for the circle mean of $lambda$
at radius $s$, and $b(s)$ for the mass of $T$
in the disk of radius $s$. Then $m(r)>=N$ by
the gradient bound. By the planar mean formula
$
              m(r)-m(R)=integral_r^R b(s) frac(dif s,s).
$
If $m(R)>=N/2$, the decreasing means give
$integral lambda omega>=c N$ on the disk of
radius $R$. Otherwise Cauchy-Schwarz gives
$
                 integral_r^R b(s)^2 frac(dif s,s)>=c N .
$
This last integral is at most $integral lambda T$
on that disk. Indeed $lambda$ is positive
superharmonic with $-dc lambda=T$. It dominates
the potential of the restricted measure in
the disk of radius $3R$ with zero boundary
values. For coordinates $a,b$ of modulus at
most $R$ its Green kernel satisfies
$
    log abs(frac(9 R^2-a overline(b),3R(a-b)))
                  >=log frac(R,max(abs(a),abs(b))) .
$
Integrating twice against $T$ on the smaller
disk gives at least $integral_0^R b(s)^2 dif s/s$
by the layer formula. All disks used lie inside
$abs(t)<1/2$.

Thus every inner integral in (4) is at least
$c N$. Rearrangement proves (2). In particular
the use of a single point on each slice does
not require any control of the speed along
the original connected set.

#pagebreak()
= Resolving the vertex

Use $z_j=b_j/norm(b_j)^2$ and write
$
   z=z_j+D(y), quad D(s,t)=(s^2-t^2,ii(s^2+t^2),2s t)
$
in the variable $y=(s,t) in CC^2$. Then
$G_j=norm(b_j)^2 (z-z_j) dot (z-z_j)$ vanishes.
The parametrization covers the cone, with
$
                       norm(D(y))=sqrt(2) norm(y)^2.
$
Indeed the first two coordinates determine
$s^2,t^2$ by linear combinations and the last
one determines their product $s t$. The map
is two to one with local inverses off $y=0$.
Every continuous path on the cone has a
continuous lift. Off the vertex use the covering
on each interval independently, and at the
vertex use the norm formula.

Substitute this expression for $z$ in the
distance equations of page two to get a smooth
surface $Y$ with coordinates $y,(v_i)_(i in S)$.
It projects locally biholomorphically to $y$
because $v_i!=0$. We keep the notation $F$
also on this surface.

*Compactness.* On $Y$ with $norm(F)<=3$,
$
  norm(z)+norm(y)<=e^(C L), quad
        min_(i in S) abs(G_i)>=e^(-C(L+h)).                   quad (5)
$
In particular this closed region is compact.
We justify the estimates next. The reason for
the exterior product in the theorem is that
these bounds still hold with the free column,
even near the vertex. At the vertex itself
$F$ has a built-in zero on each choice of the
other roots.

#pagebreak()
= Keeping away from poles

Use the compactness estimates on pages four to
six of the #pa on the list $S union {j}$.
To detail their application put
$
     N=max(1,abs(u),norm(z)), quad gamma_i=G_i/N .
$
For $N>e^(C L)$ sufficiently large the list of
small $abs(gamma_i)<=e^(-c_0 L)$ contains the
anchor and $j$. Here $c_0$ is the fixed constant
of the estimate at infinity in that proof.
The list has at most three members and their
columns $C_i/N$ have least singular value
at least $e^(-c_0 L)$. The contributions of
the other labels to $H_S$ are bounded in sum
by $e^(C' L)/sqrt(N)$. Hence
$
 dist(H_S,CC C_j)>=N e^(-c_0 L)-e^(C' L)/sqrt(N)
$
using the coefficient of modulus one at the
anchor. Also $norm(C_j)>=N e^(-c_0 L)$. This
excludes large $N$ as claimed. The bound on
$y$ follows by the norm formula and the site
gap $norm(b_j)>=e^(-C L)$.

Now at bounded $N<=e^(C L)$, take the labels
with $abs(G_i)<=e^(-c_1 L)$ for a sufficiently
large fixed $c_1$. This list contains $j$.
If it has at least two members the finite
contact estimate of the same proof gives least
singular value at least $e^(-C' L)$ for their
columns. Thus $norm(C_j)>=e^(-C' L)$. The
other columns outside the list cost at most
$e^(C' L)$ in the sum, increasing $C'$. By
the exterior product bound, every coefficient
$q_i/v_i^3$ in the list except the free one
has modulus at most $e^(C'' L)$. This proves
(5), with the case of a singleton immediate.

#pagebreak()
= A weight on all choices of the roots

On $S$ use the cyclic order on page five of
the #ct, restricted by shortcutting. On the
region (5) it gives
$
    sum_(i arrow.r k) abs(log abs(v_i/v_k))<=C(K+h) .         quad (6)
$
Indeed integrate the $O(n^(2/3))$ crossings
of each threshold in the range
$[-C L,C L]$ of $log abs(G_i)$. At most two
members of $S$ can be below this range by
the finite contact estimate. Restore the
affected edges at cost $O(L+h)$ using (5).

Take arbitrary phases $alpha_i$ of modulus
one and the holomorphic function
$
  Phi=product_(i arrow.r k) frac(1,2)
                 lr((1+frac(alpha_i v_i,alpha_k v_k))).
$
Over a fixed $y$ in the projection of $norm(F)<=3$
we have
$
  sum_"all choices" abs(Phi)^2
   <= product_(i arrow.r k) frac(1+abs(v_i/v_k)^2,2)
   <= exp(C(K+h)) .                                         quad (7)
$
For the first inequality fix initial choices
and set $r_(i k)=alpha_i v_i/(alpha_k v_k)$.
Changing signs by $epsilon_i$, each numerator
squared becomes
$1+abs(r_(i k))^2+2epsilon_i epsilon_k Re r_(i k)$.
Summing over signs with $epsilon_1=1$, only
the empty and full sets of mixed terms survive.
The latter contribution has modulus no larger
than the former. This proves the inequality
including cycles of length one and two. In the
second inequality use telescoping to write the
product as that of $cosh(log abs(v_i/v_k))$
and apply (6).

#pagebreak()
= A global integral

On $Y$ use $omega=dc norm(y)^2$ and choose
$R=e^(C L)$ so $norm(y)<=R$ on $norm(F)<=3$.
Set
$
       V=exp(norm(y)^2/R^2) abs(Phi)^2 .
$
Then $dc V>=R^(-2) V omega$ by differentiating
off the zero set and by continuity, with
identically zero components immediate.

For $P>=10$ take
$
  f=frac(1,2)log(norm(F)^2+e^(-2P)), quad T=dc f .
$
This is smooth plurisubharmonic by the logarithm
of the norm of a nonvanishing holomorphic tuple.
Take a nonnegative smooth probability density
$psi$ supported in $(0,1)$ with mean $1/2$ and put
$
    a(t)=integral (r-t)_+ psi(r) dif r .
$
Thus $a''=psi$, $a'<=0$ and $a(t)=1/2-t$ for
$t<=0$. The function $a(f)$ has compact support
inside $norm(F)<=3$ by (5). With $S_0=omega+T$,
Stokes on $Y$ gives
$
  &integral a(f)(dc V) S_0
                   +integral V (-a'(f)) T S_0 \
  &quad = integral V psi(f) dif f dif^c f S_0 .                quad (8)
$
All three integrals are nonnegative. On the
support on the right, $norm(F)$ is bounded
above and below by absolute positive constants.
The first derivatives of $F$ in the local
$y$ coordinates have size at most $e^(C(L+h))$
by (5) and the explicit formulas. Hence there
both $T$ and $dif f dif^c f$ are at most
$e^(C(L+h)) omega$.

#pagebreak()
= An integral on a single chart

Integrate the right side of (8) over $norm(y)<=R$,
summing over the contributing choices. By (7)
the result is at most $exp(C(K+h))$. Thus
$
  integral_(f<=0) V ((1-f) omega+T)(omega+T)
                       <= exp(C(K+h)) .                       quad (9)
$
Here we absorbed $2 R^2$ in the bound.
This estimate works for every choice of phases
and is independent of $P$.

At any point of $norm(F)<=e^(-P/2)$ use the
$y$-ball of radius
$
                         r=e^(-C_1(L+h))
$
around its projection with a sufficiently large
absolute $C_1$. It supports a chart through
that point with single analytic root choices,
$norm(F)<1/2$ and root arguments varying by
at most $1/(100n)$ from their central values.
Indeed by (5) the $G_i$ have relative changes
at most $1/(200 n)$ there after increasing
$C_1$. The explicit formulas then bound all
first derivatives of $F$ by $e^(C(L+h))$ and
allow the claimed small variation.

Choose $alpha_i$ so $alpha_i v_i$ is positive
at the center. Then $V>=c$ throughout this chart.
In fact whenever all rotated arguments are
within $1/n$ of zero the inequality
$
            abs((1+a e^(ii theta))/2)>=sqrt(a) abs(cos(theta/2))
            quad (a>0)
$
and telescoping give $abs(Phi)>=cos(1/n)^n>=c$.
This permits the same phases for many such
charts, which will matter in counting them.

#pagebreak()
= Applying the diameter estimate

Rescale the chart ball by $r$ to the unit ball.
In (1) the Euclidean form there corresponds to
$r^(-2) omega$. By (9) and $V>=c$ the rescaled
integral (1) is bounded by
$
                       M=exp(C_2(K+h)) ,
$
absorbing a loss at most $C r^(-4)$. Also $f<=0$
and its gradient in rescaled coordinates is at
most $exp(P+C(L+h))$. On $norm(F)<e^(-P/2)$ we
have $f<=-P/3$. Thus take $N=P/3$ on page five
and apply (2), since $exp(P+C(L+h))<=e^(4N)$
for $P>=E$ with $C_0$ sufficiently large.

Consider any path on $Y$ in this last field
range starting at the chart center. It cannot
reach rescaled radius $1/11$. Otherwise the
path up to the first such point would give
diameter at least $1/11$, contradicting (2)
by the choice of $C_0$. A path projecting into
the ball stays on the chosen chart until it
leaves, by uniqueness of continuation of
nonvanishing roots. Applying (2) to any such
path therefore gives rescaled diameter at most
$C exp(-c P/M)$.

On the original chart the derivatives of $z$
and the roots with respect to $y$ are bounded by
$e^(C(L+h))$. After increasing $C_0$ the diameter
in $(z,(v_i))$ is thus at most $exp(-P/E)$.
Every path on $X$ lifts by page nine. The open
sublevel on $X$ is locally path connected,
including at the vertex by the cone coordinates
and local choices of roots. This proves the
first assertion of the theorem.

#pagebreak()
= A fixed mass per component

Consider on $Y$ any component of $norm(F)<e^(-P/2)$
containing a point $p$ with $norm(F)<=e^(-P)$.
By page fourteen the closure is compact in the
chart through $p$. In the unscaled $y$ coordinates,
writing $y_p$ for the center, put
$
    g=-P/2+frac(1,16) log(norm(y-y_p)^2+e^(-6P)).
$
On the boundary we have $f>=-P/2>g$. On the ball
of radius $e^(-3P)$ at $y_p$ we have $g>=-7P/8$
and $f<=-P+2$ by the derivative estimate on
page thirteen. In particular this ball stays
in the component.

We claim that on the component
$
                          integral T^2 >=c .                  quad (10)
$
Choose a small positive regular value $s<1$
of $g-f$. On the region $g-f>s$ in the component
the integral of $T^2$ is at least that of
$(dc g)^2$. Indeed the difference of the two
integrals is the boundary integral of
$
                  dif^c (f-g) (T+dc g)
$
by Stokes. It is nonnegative by the outward
derivative of $f-g$ and positivity of the
second factor. More explicitly, wedging on
the left by the outward conormal $dif(f-g)$
gives a nonnegative top form.
The region contains the small ball just used,
taking $P$ large enough. Rescaling that ball
to unit size turns $dc g$ into
$
                     frac(1,16) dc log(1+norm(y)^2)
$
in the new coordinates, whose square integrates
to a positive absolute constant. This proves (10).

#pagebreak()
= Counting in one packet

For each component in the second assertion
choose a point of the deeper closed sublevel
in the indicated packet and lift it to $Y$.
Take the component on $Y$ through this lift
as on page fifteen. Those components are
pairwise disjoint by projection. It suffices
to bound the number for any finite selection.

There are at most $n^C$ lists of phases needed
to have $abs(arg(alpha_i v_i))<=1/(10 n)$
at every selected point, with the list allowed
to depend on the point. Indeed on the specified
half-plane divide the argument of each $v_i$
into $ceil(20 pi n)$ equal intervals, resolving
endpoints consistently. Squaring identifies
these intervals with arcs on the circle, since
the original argument range is open of length
$pi$. The joint lists of intervals are determined
by signs of $O(n^2)$ real affine forms on
$(z,u) in CC^4$, testing the rays for $G_i$.
The hyperplane arrangement bound in fixed
dimension, including faces, gives the claim.
Rotate by the negative midpoints.

For one such list the weight $V$ is bounded
below by $c$ throughout each selected chart
using that list, by page thirteen. By (9) and
(10) this bounds the number of its components
by $exp(C(K+h))$. The polynomial number of
lists is absorbed by increasing $C_0$. This
finishes the theorem.

#pagebreak()
= Motions very close to the cone

Here is one consequence off the cone. Keep the
data and constants of the theorem. Suppose
$P>=E^2$ and consider a continuous path in the
coordinates $(z,(v_i)_(i in S))$ with the same
radical equations and choices allowed on $S$.
Replace $G_j=0$ by the two inequalities
$
       abs(G_j)<=e^(-P), quad
          norm(H_S+a C_j)<=e^(-P)                             quad (11)
$
for some scalar $a$ at each point. No regularity
or bound on $a$ is required.

*Corollary.* The path has diameter at most
$exp(-P/(3 E))$. Along the entire path at most
two distinct labels other than $j$ can ever have
$abs(G_i)<=e^(-C L)$, for a sufficiently large
absolute $C$. This conclusion includes labels
outside $S$.

Indeed the proof on page ten still bounds $norm(z)$
and the reciprocals of $abs(G_i)$ on $S$ as
in (5). In both small lists there $j$ still
occurs, by $P>=E^2$. Use the distance bound
in (11) directly instead of dividing by
$norm(C_j)$.

To correct continuously to the cone, write
$Z=z-z_j$ and form the real matrix $M$ of the
two columns $Re Z$ and $Im Z$. Its singular
values $s>=t>=0$ satisfy
$
                      s^2-t^2=abs(Z dot Z)
$
by the two by two Gram matrix. Replace $M$
by $t M (M^tr M)^(-1/2)$ for $t>0$ and zero
for $t=0$. This is continuous even at a rank
drop since the new singular values are both
$t$. It gives orthogonal columns of equal
length, as required on the cone.

#pagebreak()
= The accuracy required for transfer

The Frobenius norm of the difference of the
two matrices is $s-t$.
Thus the corrected position $z'$ satisfies
$
     norm(z'-z)<=sqrt(abs(Z dot Z))
         <=e^(C L-P/2).
$
By (5) the roots on $S$ continue along each
correction segment and are continuous along the
corrected path. One can take the square roots
of the ratios of the squared distances near one.
On each segment the roots and $F$ have derivatives
bounded by $e^(C(L+h))$, by the explicit formulas
in $z$. At the original point
$norm(F)<=e^(C L-P)$ by (11). Thus the corrected
path is in $X(P/4)$ and its displacement in all
the coordinates together is at most $e^(-P/3)$,
increasing $C_0$ if needed. Apply the theorem
with parameter $P/2$. The claimed diameter
follows by the triangle inequality.

If three other labels reached the threshold
of the corollary, then at the first point of
the path all three together with $j$ would have
$abs(G_i)<=2e^(-C L)$, by the diameter bound
and the polynomial formulas. This contradicts
the four-contact exclusion on page four of
the #pa.

For the full field one may take $a=q_j/v_j^3$
where defined, provided the other omitted
contributions together and the full residual
are small enough for (11). For general $S$, smallness
of the full field alone leaves both conditions
to check. In
particular the threshold $e^(-P)$ for the marker
here can be much smaller than the threshold
for a transfer in the #ct. The #cc allows
long paths at a negative logarithm of field
size of order $n log n$. The present theorem
leaves a range of accuracies between these
results.

This is a paper proof.
