#set document(title: "Green functions and inverse distances for planar Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.4pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let ic = link("maxwell-infinity-chart.typ")[inverse-distance chart]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let tc = link("maxwell-tilted-cuts.typ")[tilted cuts]
#let av = math.op("Avg")
#let re = math.op("Re")
#let grad = math.nabla
#let difA = $dif A$

= A planar count through exterior levels

Place $n>=5$ charges $q_i$ of either sign at planar sites
$(p_i,0)$, $p_i in RR^2$. At a real position $(x,Z)$ off
the sites write
$
    r_i=sqrt(norm(x-p_i)^2+Z^2), quad V=sum_i q_i/r_i .
$
We count the zeros of $grad V$ off the plane. The estimate
uses a lower bound on the potential or its normalized
size on page two. The potential can be
arbitrarily close or equal to any nonzero exterior level
from the #tc. There is no limit of four sites per circle.

For example take $p_i=(t_i,t_i^2)$ with $abs(t_i)<=1$,
$t_i$ separated by at least $n^(-A)$ and
$n^(-A)<=abs(q_i)<=1$, for fixed $A>=1$.
For $L>=1$ the number with $abs(V)>=e^(-L)$ is at most
$
                exp(O_(A)((L+log n)(log n)^2)).                quad (1)
$
This includes all heights $Z!=0$ and counts complex local
multiplicities. In particular the bound is quasipolynomial
at inverse polynomial potential, without any assumption
on how densely the parameters sample the interval.
It is subexponential for $L=o(n/(log n)^2)$. The same
holds for sites on a fixed ellipse with the analogous
separation of points and strength magnitudes.

This is a paper argument. We use a test with poles near
projective infinity, averaged over a small annulus before
taking a positive part. A Green function on a strength
line charges the resulting failure of subharmonicity.
The main estimate is a weighted integral on a different
cover, over an inverse distance. It uses the differential
of the potential and an auxiliary function selecting
a small set of radical signs.

#pagebreak()
= Radius and height

Take $H>=log(n+2)$ and assume
$
  norm(p_i)<=2, quad e^(-H)<=abs(q_i)<=1
$
and all double triangle areas at least $e^(-H)$.
Use a cyclic ordering with at most $kappa>=1$ edges
crossing any threshold of
$
          abs(a norm(p_i)^2-2 p_i dot x+D)
$
for arbitrary complex $a,x,D$. A crossing has exactly
one endpoint at or below the threshold. Such orderings
with $kappa=O(sqrt(n))$ are available on planar sites
by the low-crossing argument of the #ann in dimension
two. On a bounded number of rational curves of bounded
degree one can use bounded $kappa$ by parameter order.

For each triangle let $c,R$ be its circumcenter and
radius. Test it if for some other label $i$
$
       abs(norm(p_i-c)^2-R^2)<=e^(-C_0 H) ,
$
with a sufficiently large absolute $C_0$. Fix
$0<=m<=M$, $1<=M<=e^H$, requiring
$m<=R<=M$ for the tested triangles. For a height
threshold $s>=0$ with $s^2+m^2>0$ define
$
            d=max(1,ceil(frac(2M,sqrt(m^2+s^2)))) .
$

*Theorem.* Set $V_*=abs(V) max(1,max_i abs(r_i)^3)$.
For every $L>=1$ the number of roots with $Z!=0$,
$abs(Z)>=s$, $V_*>=e^(-L)$ is at most
$
               exp(O(kappa d^2 H^2 (L+H))) .                quad (2)
$
These roots are isolated on their complex lifts and the
count includes local multiplicities. It is enough to have
$a=1$ in the crossing hypothesis, since strict separation
of two finite lists persists under small perturbations.

#pagebreak()
= The examples and the projected system

For the parabola the double area is the absolute product
of the three parameter differences. Each chord length is
between the corresponding parameter gap and $sqrt(5)$
times that gap. The circumradius equals the product of
the three lengths divided by twice the double area.
Thus $1/2<=R<=5^(3/2)/2$ for every triangle.
For a fixed ellipse apply a fixed invertible real linear
map to a circle. Lengths and areas change by bounded
positive factors, so radii are again bounded above and
away from zero. The same formula gives the area margin
from the pair margin. Use a fixed similarity if necessary
to fit the sites into radius two, adjusting $L$ by a
constant for the change of potential. Both examples
give (1) by taking $H=O_(A)(log n)$, $s=0$ in (2).

Complexify with the bilinear dot product and write
$D=x dot x+Z^2$. We use $x,D$ as three independent
complex coordinates. For all choices of radicals impose
$
 Q_i=D-2p_i dot x+norm(p_i)^2, quad r_i^2=Q_i!=0, \
      sum_i frac(b_i,r_i^3)(1,p_i)=0 , quad V=sum_i b_i/r_i .  quad (3)
$
The off-plane field gives exactly these rows by its
normal component and then its tangential components.
Projection forgets a choice of $Z$ with at most two
preimages. It is locally invertible at $Z!=0$.

Write $P$ for a positive bound $exp(O(H))$, increasing
the constant when needed. Allow
$1/(2n)<=abs(b_i/q_i)<=2n$. With $b$ fixed, along
any curve of (3) the potential is constant, since
$
          dif V=-1/2 sum_i frac(b_i,r_i^3) dif Q_i=0.
$

#pagebreak()
= Isolation and the collar

Put $S=norm((1,x,D))$, $g_i=Q_i/S$ and
$u=min_i abs(g_i)$. All $abs(g_i)$ are bounded by an
absolute constant. Invert the columns $(1,p_i)$ on the
three smallest labels. Their inverse norm is at most
$P$ by the area hypothesis. Thus the fourth smallest
modulus is at most $P u$ by (3), since the largest
coefficient among the three has magnitude at least
$P^(-1) (S u)^(-3/2)$.

For any three of these labels, solve for $(x,D)$ from
their $Q_i$. At three zeros the solution is
$(c,norm(c)^2-R^2)$. Both its norm and the norm of the
inverse matrix are at most $P$. Consequently
$
   norm((x,D)-(c,norm(c)^2-R^2))<=P u S .
$
If $u$ is sufficiently small this gives $S<=P$ by
absorption. In particular at $S->infinity$ all $abs(g_i)$
stay bounded away from zero, for fixed data, so $V->0$.
Any algebraic curve through a root of (3) has unbounded
$S$, since its projection to position is nonconstant and
some coordinate has a pole on the compact normalization.
Thus nonzero potential gives isolation. Any locus of
positive dimension contains a curve through the point.

Using inverse radicals and clearing denominators gives
a bound $2^n n^(O(1))$ on isolated multiplicities by
Bézout, or use the $n$ quadratic rows in $r_i$ and
multiply the three other rows by $product_i r_i^3$.
This proves (2) if $d>n$, so take $d<=n$.

Fix $tau=e^(-B_0 H)$ for $B_0$ sufficiently large.
On the collar $tau/2<=u<=2tau$ the fourth label tests
the triangle, and
$
       D-x dot x=-R^2+O(e^(-30H)).
$
The same holds for $u<=2tau$, which excludes real
physical lifts since pair distances are at least $1/P$.
Here we take $B_0$ large also compared to $C_0$.

#pagebreak()
= Two numerators

Use the Chebyshev polynomial $T_d$ of the first kind
and the numerators
$
 N_1=T_(d)(1+frac(D-x dot x+m^2,M^2)), quad
 N_2=frac(D,100(M+2)^2) .
$
Their degrees are at most $a_1=2d$, $a_2=1$ in $x,D$.
Both have modulus at most $1+1/100$ on the collar.
Indeed $abs(c)<=2+R$ so the second bound follows from
page four. The first argument is within $e^(-30H)$
of $[0,1]$. For $t$ that close to a real $t_0$ in this
interval, both $t plus.minus sqrt(t^2-1)$ have modulus
at most $1+C e^(-15H)$ by matching the square roots
with those at $t_0$. Their $d$th powers have average
$T_(d)(t)$ and $d<=n$. One can increase the exponent
30 in the collar estimate if necessary.

At a physical root in the theorem,
$
   N_1>= T_(d)(1+4/d^2)>=5 .
$
Indeed $T_(d)(cosh t)=cosh(d t)$ and
$sinh(d t/2)>=d sinh(t/2)$ for $t>=0$.
When $D>=500(M+2)^2$ we can also use $N_2>=5$.
This second numerator will handle even arbitrarily
large real positions.

Choose a fixed label $k$. Let $rho=e^(-B_1 H)$ with
$B_1$ sufficiently large, to be fixed below. With a
smooth probability density in the complex plane,
radial and supported on $1<=abs(lambda)<=2$, put
$
    J(Q)=av_lambda log abs(1-rho lambda Q) .
$
Circle means of the logarithm give
$
  log^+ abs(rho Q)<=J(Q)<=log^+ abs(2 rho Q).
$

#pagebreak()
= The averaged pole

Take one pair $(N,a)=(N_i,a_i)$ at a time and put
$
                J_*=log abs(N)-a J(Q_k).
$
On the collar $J_*<=1/100$. At each selected physical
root at least one of the two tests satisfies $J_*>=log 5$.
Indeed for $D<=500(M+2)^2$ we have $J(Q_k)=0$ by
the choice of $rho$. For larger $D$ use $N_2$,
$Q_k<=4D$ and $rho$ sufficiently small compared to
$(M+2)^(-2)$.

On $u>=tau/2$ we have
$
                    J_*<= C d H .                            quad (4)
$
In fact $abs(N)<=e^(C d) S^a$ by the Chebyshev
recurrence and the formulas, while
$exp J(Q_k)>=rho tau S/2$. This bound is uniform
even when positions go to infinity. Constants in
what follows may use $B_1$, an absolute constant.

The function $J$ is smooth. On a complex curve take
the ordinary real Laplacian in local holomorphic
coordinates and multiply by area, giving the
coordinate independent measure denoted by $Delta$.
For a holomorphic $f$, use $abs(dif f)^2$ to denote
the measure $abs(f')^2$ times area. Set $l=1/Q_k$.
Since
$
    J(Q_k)=log abs(Q_k)+av_lambda log abs(l-rho lambda),
$
the negative part of $Delta J_*$ is at most
$
    C a rho^(-2) bold(1)_(rho<=abs(l)<=2 rho) abs(dif l)^2 .   quad (5)
$
Indeed the Laplacian of the averaged logarithm in
the $l$ plane is $2pi$ times the scaled density.
The term $log abs(N)$ can only help.

#pagebreak()
= The test on a lift

Use the product over the directed cycle edges,
$
                Y=product_(i arrow.r h) frac(1+r_i/r_h,2) .
$
On $u>=tau/2$,
$
   log abs(Y)<=C kappa H, quad
   av_sigma abs(Y(sigma r))^2<=2^(-n) exp(C kappa H) .          quad (6)
$
The signs $sigma_i$ are independent and uniform.
Indeed the sum of absolute changes of $log abs(Q_i)$
along the cycle is at most $C kappa H$ by threshold
integration. For the mean, edge signs are independent
up to one product constraint, which costs a factor
two. The independent mean per edge is
$(1+abs(Q_i/Q_h))/4$. At positive distances the
arithmetic and geometric means give $abs(Y)>=1$.

Fix $P_0=exp(C H)$ large enough to exceed $V_*$
on this region. Indeed $V=sum_i b_i norm(p_i)^2/r_i^3$
by (3), so the radical ratios suffice, using also the
lower bounds on $abs(Q_i)$. For constants $C_1,C_2$
sufficiently large take
$
 W=(log abs(Y)+C_1 kappa H
       (J_*-1/2+frac(log(V_* / P_0),C_(2)(L+H))))_+          quad (7)
$
on $u>=tau$, zero elsewhere. At any zero of a
logarithm's argument set $W=0$. This gives zero on
the whole collar, and $W>=2$ on a physical lift
where $J_*>=log 5$, $V_*>=e^(-L)$.

Along holomorphic branches the negative Laplacian
is bounded by (5) times $C_1 kappa H$, restricted to
the closure of $W>0$. Indeed locally at a finite
boundary value add the smooth pole term to both
entries of the maximum, which then has subharmonic
entries, since $log V_*$ is a finite maximum of log
moduli. Near a logarithmic zero $W$ vanishes.
By (4) and (6), throughout this closure
$
 log abs(Y)>=-C kappa d H^2, quad
 log V_*>=-C d H (L+H) .                                   quad (8)
$

#pagebreak()
= Where the error can occur

Fix all strengths but $b_j=q_j z$, allowing $j=k$.
Use the #ic with these data. Use lower case $v=1/r_j$
and a disk $abs(v)<2 delta$ with $delta=exp(-C H)$.
We recall exactly what we use, with $xi=v/delta$,
$r=abs(xi)$. There is a proper finite cover of the
disk by normalized curves with holomorphic functions
$
        z, quad U=V-q_j v(z-1), quad l=v^2 Q_j/Q_k .
$
In particular $l=1/Q_k$ at actual lifts. From (2),
(3), (7) and pages eight and nine there we have
$
     abs(z)<=P, quad abs(U)<=P r, quad
                 dif U=-q_(j)(z-1) dif v , \
     l=P_1 v^2 h, quad abs(h)<=1, quad 1<=P_1<=P ,            quad (9)
$
using holomorphic $h$. The path product $Y_j$ formed
by removing the two edges incident to $j$ is holomorphic
with
$
            sum_("fiber over "v) abs(Y_j)^2<=exp(C kappa H) .  quad (10)
$
Here we can count local degrees on the normalization.

By taking $B_1$ large, (8) of the chart ensures that
every actual lift with $rho<=abs(l)<=2 rho$ and
$1/(2n)<=abs(z)<=2n$ has $r<=e^(-H)$.
This choice depends only on the chart, not on the
test coefficients in (7) above. We also have
$abs(Y)<=P abs(Y_j)$ and $V_*<=P abs(V)$ there since
all $abs(r_i)<=P abs(r_k)<=P rho^(-1/2)$. Choose
$y=Y_j exp(-C kappa H)$ with $C$ large so that
$sum abs(y)^2<=1$ in (10). On the error set we obtain
$
     0<r<=e^(-H), quad log abs(y)>=-C_3 kappa d H^2 ,
     quad abs(V)>=e^(-C_3 d H (L+H)).                        quad (11)
$
The same fixed pole was used for every $j$.

#pagebreak()
= A Green integral on the cover

We claim that on the set in (11)
$
 integral log frac(P_2,abs(z-1)) abs(dif l)^2
                      <=exp(C kappa d^2 H^2 (L+H)),             quad (12)
$
where $P_2=exp(C H)$ exceeds $4n$ and $2 abs(z-1)$
throughout the chart. We use the components with
$z$ nonconstant. Everything is summed on the
normalizations. In particular no uniform local choice
of signs on the punctured $v$ disk is needed.

Choose $B=C_4 kappa d H$ with $C_4$ sufficiently
large compared to $C_3$ and let $K=ceil(4B+10)$.
Write
$
      w=log frac(P_2,abs(z-1)), quad F=abs(U)^(2K), quad T=F w .
$
The log singularities are locally integrable.
With Euclidean gradients in a local coordinate,
$
      Delta T <= 2 "div"(w grad F)                           quad (13)
$
as distributions, using area on the right. Indeed
the difference of the left and right sides is
$F Delta w-w Delta F<=0$. The factor $z-1$ in
(9) now controls the full logarithm in the divergence.
We have
$
        w norm(grad F)<=exp(C K H) r^(2K-1) norm(grad xi) .     quad (14)
$
Here and below $norm(grad xi)$ can be taken to mean
$abs(xi')$ up to an absolute factor. Apply
$s log(P_2/s)<=P_2$ to $s=abs(z-1)$.

We will test (13) against a nonnegative function.
The weight $F$ permits that function to be singular
at the fiber of zero, where the number of signs
that must be retained can be very large.

#pagebreak()
= A subharmonic cutoff

Take a smooth convex nondecreasing function $chi$
vanishing on $(-infinity,0]$ with $chi'=1$ on
$[1,infinity)$. For $0<r<1$ put
$
 G=chi(log abs(y)+B log(1/r)+r^2+abs(h)^2-4)
$
with $G=0$ at zeros of $y$. This is smooth and
subharmonic, vanishing near the outer boundary.
On (11) the argument is at least one, hence
$
       Delta G >=4(abs(dif xi)^2+abs(dif h)^2)
                            >=P^(-1) abs(dif l)^2             quad (15)
$
by (9). Outside (11) we still have $Delta G>=0$.

For $0<a<=1/2$ consider $a<=r<=2a$. In integrals
involving $G$ or its derivatives we may omit $r>=1$,
extending $G$ by zero there. On $a/2<=r<=4a$ the
function is bounded by $B log(2/a)$ wherever nonzero,
and there $abs(y)>=(a/2)^B$. Thus by (10)
$
   integral_(a/2<=r<=4a) G^2 abs(dif xi)^2
        <= C a^2 B^2 log^2 (2/a) (2/a)^(2B).
$
Use the extension on $r<2$, with value zero
outside $r=1$.
With $d A$ local Euclidean area, this implies
$
   integral_(a<=r<=2a) norm(grad G)^2 difA
       <= C B^2 log^2 (2/a) (2/a)^(2B).                       quad (16)
$
Indeed use a smooth radial cutoff $psi$ equal to one
on the smaller band, supported inside the larger,
with $norm(grad psi)<=C abs(xi')/a$. Integrate
$psi^2 G Delta G>=0$ by parts and apply Cauchy–Schwarz.
This argument takes place on the cover itself.

#pagebreak()
= Transposing the logarithm

By (10) the $abs(dif xi)^2$ area where $grad G$
can be nonzero in the band of (16) is at most
$C a^2 (2/a)^(2B)$. Therefore (14), (16) and
Cauchy–Schwarz give
$
 integral_(a<=r<=2a) w norm(grad F) norm(grad G) difA
       <=exp(C K H) B log(2/a) a^(2K-2B) .
$
Sum over dyadic $a$. Testing (13) yields
$
              integral T Delta G<= exp(C K H).              quad (17)
$
To justify the test at zero, first cut off $G$ on
$r<=epsilon$, with a transition up to $2 epsilon$.
The added gradient on the right has the same estimate
as a band above, using the bound on $G^2$.
On the left the terms with derivatives of the cutoff
tend to zero. Indeed at each point over zero take a
local coordinate $t$ with $xi=t^e$, $e>=1$. Then
$w=O(1+abs(log abs(t)))$, $F=O(abs(t)^(2K e))$,
and $G$ and its first derivatives are respectively
$O(1+abs(log abs(t)))$ and $O(1/abs(t))$. On the
transition band the first and second derivatives of
the cutoff are $O(1/abs(t))$, $O(1/abs(t)^2)$.
These local constants can depend on the cover.
The remaining term passes by nonnegativity.

By (15) and (17) we have (12) with $F$ in the
integrand and right side $exp(C K H)$. The same
argument with $w=1$, $F=r^(2K)$ in (13)–(17) gives
a bound with this weight as well. We finish the
removal of the weights directly.

#pagebreak()
= Recovering the integral on the error set

Put $M_0=C_3 d H (L+H)$.
Where $abs(U)>=e^(-M_0)/2$, (17) and (15)
bound the integral in (12) by
$
          exp(C K (H+M_0))<=exp(C kappa d^2 H^2 (L+H)).
$
Elsewhere on (11) the identity in (9) for $U$ gives
$abs(q_j v(z-1))>=e^(-M_0)/2$. Consequently
$w<=C(H+M_0)$ there. Also $abs(V)<=P r$ throughout
the chart, by (9), so on all of (11) we have
$r>=e^(-M_0)/P$. The second estimate at the end of
page eleven with weight $r^(2K)$ controls this
remaining contribution by the same bound. This
proves (12).

Here is the role of the potential in the proof.
A strength may stay extremely close to its central
value $z=1$ over a large portion of the inverse
distance disk. The Green function can then be large
throughout that portion. On the actual solution curve
the identity $dif U=-q_(j)(z-1) dif v$ allows a power of
$abs(U)$ to control the logarithm by (13) and (14).
Keeping $abs(V)$ away from zero at the positions
contributing to the error removes that power.

Averaging the pole over its annulus by itself would
not give the estimate. Even on a single disk with
$z=1+epsilon v$ the mean of $log(1/abs(z-1))$
over any fixed inner band grows without bound as
$epsilon$ tends to zero. This last observation only
concerns the analytic estimate.

#pagebreak()
= A trace on strength lines

For generic complex strengths the projected fibers of
(3) are finite and simple with at most $2^n n^(O(1))$
points. Indeed the three rows are independent in
strengths, so the smooth incidence away from radical
zeros has dimension $n$. Use regular values of its
projection and constructibility, allowing the generic
fiber to be empty. Work on a Zariski open set of
such good inputs with constant count and intersect
over all changes of strength signs. We may assume
that on this set the roots locally continue as the
full list, by simplicity and constancy of the count.

For the chosen numerator let $f(b)$ be the sum of $W$
over this list. This is nonnegative and continuous on
good inputs. By (4), (6), (7) we have
$
    W<=exp(C kappa d H^2) abs(Y)^2 quad (u>=tau).
$
Changing strength and radical signs together permutes
the lifts between fibers. Thus the full sign mean of
$f$ is at most $exp(C kappa d H^2)$ over the strength
annuli, by (6).

Fix a good input $b^0$ arbitrarily close to $q$.
In applying the comparison we use normalized variables
$b_i=b_i^0 z_i$, $1/n<=abs(z_i)<=n$. In the estimates
(9) through (12), when varying $b_j=b_j^0 z$ use
$b_j^0$ in place of $q_j$ throughout, including in
$U$. The size bounds change only by fixed factors.
The #ic applies with this same change. All estimates
are uniform when the other strengths run over their
normalized annuli. In particular the numerator,
$rho$ and (7) are unchanged. Lines through good inputs
have only finitely many bad values.

#pagebreak()
= The negative Laplacian

Write $f(z)$ for the trace on such a line, with
$1/n<=abs(z)<=n$. Off its exceptional values
$
                        Delta f>=-mu
$
for a finite positive measure with
$
    integral log frac(4n,abs(1-z)) dif mu(z)
                         <= E, quad
    E=exp(C kappa d^2 H^2 (L+H)).                              quad (18)
$
Indeed use the measure (5) multiplied by $C_1 kappa H$,
summed by projection to $z$ from the portions of
the normalized cover satisfying (11) and the annulus
bounds. Only components with nonconstant $z$ are
needed. At a good input each contributing branch of
(3) is simple over $z$ and is identified with a
branch in the chart by its explicit formulas.
There is no component at fixed $v$ by finiteness
over $v$. At the finitely many bad values we do not
require the inequality. All the indicated portions
lie over a compact subdisk of the chart, so (12)
applies. Its bound absorbs the prefactors in (5)
and (7) after increasing $C$ in (18).

The measure may be chosen with a continuous logarithmic
potential. In fact in the cover the densities just used
are bounded for each fixed line in finitely many local
coordinates over that compact subdisk. Under a local
power map of degree $e$ they have densities bounded
by a constant times $abs(z-z_*)^(-2+2/e)$, hence
locally in $L^p$ for some $p>1$. We may restrict the
measure to the closed annulus and extend by zero.
Continuity follows by Hölder's inequality on a
shrinking disk and continuity away from the diagonal.
These qualitative constants need no uniformity.

Both the lower bound on the Laplacian and (18)
hold for any finite average of such traces,
with the corresponding average measure.

#pagebreak()
= Removing one sign

Suppose $f$ now denotes such an average on a line
good at one, satisfying
$
                    (f(z)+f(-z))/2<=M_1
$
at all good pairs in the annulus. Enlarge the finite
exceptional set by negation and conjugation. Work on
the right half of the annulus with
$g(z)=(f(z)+f(overline(z)))/2$ and let $nu$ be
the conjugation average of $mu$. Put
$
       R_(*)(z)=1/(2 pi) integral log frac(4n,abs(z-t)) dif nu(t).
$
This is nonnegative and continuous on the annulus.
Since $Delta R_*=-nu$ there in the interior,
$g-R_*$ is subharmonic away from the finite
exceptions. Its upper bounds on the imaginary
boundary and the circular arcs are respectively
$M_1$ and $2M_1$ by nonnegativity of $f$.

The same harmonic majorant as in the #ann works,
$
     M_1 re(1+frac(2 z,n+z)+frac(2,1+n z)).
$
The two fractions have nonnegative real parts in
the right half. One of the real parts equals one
on each circular arc. The exceptional points cause
no problem since $f$ is bounded above off them by
$2M_1$. Add to the subharmonic side a small positive
multiple of $sum_t log(abs(z-t)/(4n))$ over the
exceptions, use the maximum principle and let the
multiple decrease to zero.

Using (18) at one now gives
$
             f(1)<= (1+4/(n+1)) M_1+E .                      quad (19)
$
In particular the Green error enters additively.
We never require a bound for the density of bad
strengths in the original array.

#pagebreak()
= Returning to the physical roots

Start with the full sign average on page thirteen.
Remove one sign average at a time by fixing that
coordinate at its original $b_i^0$ and using (19)
on the average over the other signs still present.
The bound at a step holds for every good choice of
the remaining variables in their annuli, so the
hypothesis on the pair mean holds at the next step.
The total multiplicative loss is at most $e^4$.
Thus
$
       f(b^0)<=e^4 (exp(C kappa d H^2)+n E).
$
This holds for each of the two numerators with
the same bound.

At the initial input $q$, take any finite sample of
selected physical projected roots. By page four all
are complex isolated. Take small disjoint neighborhoods
and choose for each root a numerator with $W>=2$ there
at the root. Local conservation of number and continuity
give at least its full multiplicity in contributions
to the corresponding trace at sufficiently nearby
good $b^0$, since the simple roots each have $W>=1$.
Allowing the two possible heights proves (2).

== Scope

Take the smaller of the supplied crossing bound and the
available $O(sqrt(n))$ bound for $kappa$. When $d$ is
bounded and $H=O(log n)$, the estimate is subexponential
at every $L=o(n/(kappa (log n)^2))$.
In particular it applies to any sign pattern and to
any prescribed nonzero potential of inverse polynomial
size in the examples on page one. The bound does not
control roots on the zero level or arbitrarily close
to it with uniform cost. The estimate (17) holds
without removing its weight. At $V=0$ that weight
can vanish at the central strength, precisely where
the Green function in (12) is singular.

#pagebreak()
= A separating circle

The normalization in (2) keeps the test effective even
when the distance scale tends to infinity. For instance
suppose there are $a in RR^2$, $b in RR$ such that
$
   C_i=norm(p_i)^2-a dot p_i-b, quad
   q_i C_i>=0 quad (1<=i<=n), quad
                sum_i q_i C_i>=e^(-L).
$
A simultaneous reversal of all charges is allowed. Then
(2) counts *every* off-plane root with $abs(Z)>=s$.
Indeed by (3) at the original strengths,
$
     V=sum_i q_i C_i/r_i^3, quad
     V_*>=sum_i q_i C_i>=e^(-L),
$
using the positive radicals and comparing each distance
to the largest. Thus it suffices that the charge signs be
separated by a circle with a quantitative margin at even
one site. The other sites can lie on the circle.

For example with the size assumptions of page one,
take one sign on the inside of a circle and the other
on the outside, allowing either sign on the circle.
If the difference between squared distance to its center
and squared radius has modulus at least $n^(-B)$ at
one site for fixed $B$, we obtain a quasipolynomial
count at all heights $Z!=0$ by taking
$L=(A+B) log n$ enlarged to at least one. No bound on
the positions of the roots or their unnormalized potential
is used in this consequence.
