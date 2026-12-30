#set document(title: "Near-linear packing by projected Coulomb moments")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let area = math.cal("H")
#let oliveira = "https://arxiv.org/pdf/2609.00336#page=2"
#let logunov = "https://sites.math.washington.edu/~blwilson/Nodal/LogunovYauconjecture.pdf#page=3"
#let simon = "https://lwmath.github.io/files/Simon_GMT.pdf#page=71"
#let shen = "https://arxiv.org/pdf/2611.29500#page=7"

= Near-linear packing by projected Coulomb moments

Take $N>=2$ distinct sites $p_i in RR^3$ with nonzero real charges
$q_i$. Off the sites put
$
 d_i=norm(x-p_i), quad d=min_i d_i, quad V=sum_i frac(q_i,d_i),
 quad F=-nabla V, \
 B=sum_i frac(abs(q_i),d_i), quad S=sum_i frac(abs(q_i),d_i^3),
 quad A=sum_i frac(q_i,d_i^3), quad D=sqrt(B/S).
$
Let $Z$ be any finite set of zeros of $F$ off the sites. Take pairwise
disjoint open balls $B(x,r_x)$ with $x in Z$ and $0<r_x<=d(x)/2$.
The function $B$ takes one argument and balls take two.

*Theorem (paper proof).* With an absolute constant,
$
    sum_(x in Z) frac(r_x^2 abs(A(x)),B(x)) <= C N log^3(2N). quad (1)
$
In particular for positive charges this is
$
    sum_(x in Z) (r_x / D(x))^2 <= C N log^3(2N).
$
There is no condition on the charge ratios, the derivative of the
field, isolation of the roots or separation of the sites. In the signed
case the cost is the same squared ratio multiplied by $kappa=abs(A)/S$.
The cancellation factor can vanish. The alternating square in
#link("maxwell-packing.typ")[Packing positive Coulomb equilibria]
shows why the same estimate with the factor omitted would fail.

The linear power of $N$ is necessary already for positive charges,
as seen from widely separated pairs of unit charges. Whether one
can remove the logarithms is left open. The cost can be arbitrarily
small at individual roots, so (1) does not bound the unweighted
number of equilibria.


#pagebreak()
= How the estimates fit together

Discard terms with $A=0$. Use the effective length
$
   L=sqrt(B/abs(A))=frac(D,sqrt(kappa)), quad
   sigma=d/L, quad 0<sigma<=1.
$
The cost is $(r_x/L(x))^2$. All logarithms are natural unless a
base is displayed. Constants denoted by $C$ or $c$ are absolute,
and can change from line to line.

The proof uses three analytic steps.

+ We approximate fields in a large region by keeping some sites
  exactly, replacing distant sites by a harmonic polynomial and
  replacing a tight cluster by exterior multipoles. A linear bound
  for zeros on lines survives both truncations. A sign change of
  one approximating component inside each half ball will pay for
  all their squared radii at once.
+ For very small balls a polynomial bound for the number of
  separated critical points of a harmonic function suffices.
  We prove one by a planar area estimate for a polynomial gradient
  and a Sobolev inequality on two-spheres. This part allows us to
  truncate at precision independent of the smallest radius.
+ A rational function of one complex variable records the moments
  of the potential in a complex null direction. The signed second
  radial moment of its poles is detected by residues. This forces
  the field to attain a quantitative size inside each ball. The
  precision needed depends on how many sites were kept exactly.

We group centers at the scale $L$, even when their clearances $d$
are much smaller. Only $O(N log(2N))$ groups with $sigma>=1/N$
are needed. The sum of the numbers of sites kept exactly over these
groups is $O(N log^2(2N))$, by telescoping logarithms of local site
counts. The discarded range $sigma<1/N$ is inexpensive by the full
line bound and a distance gap. All summations may be restricted to
the finitely many occupied scales.

#pagebreak()
= A line bound stable under truncation

For a coordinate $t$ on a line set $R=(t-a)^2+b^2$, where $b>0$.
By #link(oliveira)[Oliveira, _Critical points of point charge potentials
along lines_, Theorem 2] with exponent one, a nonzero sum of $J$
terms
$
               (alpha+gamma (t-a)) R^(-3/2)
$
has at most $2J-1$ distinct real zeros. Combine identical profiles.
We will use this preprint theorem for *arbitrary* real coefficients
and only for lines missing all the relevant centers.

*Extension.* To $M$ such terms add an arbitrary polynomial of
degree at most $K$ and a single expression
$
      frac(P(t),R^(K+3/2)), quad deg P<=2K+1 ,
$
with its own pair $(a,b)$. For $K>=0$ an integer, any resulting
function that is not identically zero has at most $C(M+K+1)$
distinct real zeros.

Indeed the last expression is a linear combination of $R^(-3/2-j)$
and $(t-a) R^(-3/2-j)$ for $0<=j<=K$, by expanding $P$ in
$(t-a)$ and using $(t-a)^2=R-b^2$. These functions arise by
differentiation in $b^2$. Forward finite differences with a common
step approximate their entire linear combination by just $K+1$
profiles, uniformly on compact intervals. Likewise differentiate
$(1+s t^2)^(-3/2)$ at $s=0$ and multiply by $1$ or $t$ to obtain
all the polynomial terms up to degree $K$. Use steps at
$s=h,2h,dots,(K+1)h$ and let $h$ decrease to zero. Each positive
$s$ gives an allowed profile after a constant rescaling.

The limit retains the sign-change bound, since any finite list of
strict signs persists at the same sample points. To count also
tangencies, enclose finitely many zeros in disjoint intervals with
nonzero endpoint values. Each interval has a sign change after at
least one of two small opposite constant shifts, using the value
at the zero. Both shifts are allowed in the polynomial part. This
gives the claim even without transversality.

#pagebreak()
= From line zeros to squared radii

The approximating vector fields will be sums of the following
three types.

+ The fields of $M$ individual point charges.
+ A polynomial field of degree at most $K$.
+ The gradient of a sum of terms
  $frac(P_(j)(y-c),norm(y-c)^(2j+1))$, where $P_j$ is homogeneous of
  degree $j$ and $0<=j<=K$, at one fixed center $c$.

All their components will be harmonic away from the indicated
points. On any line missing these points, each component has the
form on the preceding page. For the third type, differentiation
gives numerator degree at most $j+1$ and denominator $R^(j+3/2)$.
The common denominator leaves numerator degree at most
$j+1+2(K-j)<=2K+1$.

For a component not identically zero, its nodal area in a ball
of radius $s$ is at most $C(M+K+1)s^2$. To justify this, the
zero set off the poles lies in countably many smooth surface
charts. At a zero of finite order some derivative vanishes with
nonzero gradient, and analyticity on the connected punctured
space guarantees finite order. Partition the zero set into Borel
pieces of the charts. In particular it has volume zero, so almost
every line in any fixed direction has a nonzero restriction.
The three coordinate projections of a chart have area factors
whose sum is at least one, by the unit normal formula. The
#link(simon)[area formula] now gives the claim by integrating the
line bound over disks of radius $s$.

Suppose disjoint balls of radii $r_x$ lie in that enclosing ball,
miss all poles of the approximation and each have a strict sign
change of some component in the concentric half ball. A zero in
the half ball admits a ball of radius $r_x/2$ inside the original.
By #link(logunov)[Logunov, Theorem 1.2] the component has nodal
area at least $c r_x^2$ there. Summing over the three components,
$
               sum_x r_x^2 <= C (M+K+1) s^2. quad (2)
$
For the original field we can always use $C N s^2$ since a
nonzero harmonic component changes sign at a zero.


#pagebreak()
= A truncated energy for harmonic gradients

Let $u$ be real harmonic on $B(0,2)$ in three dimensions.
Write $G=nabla u$ and assume $sup_(B(0,2)) norm(G)<=1$.
For $0<epsilon<1/2$ we claim
$
   integral_(B(0,1/2)) frac(norm(D G)^2,(norm(G)+epsilon)^2) dif y
       <= C log^3(2/epsilon). quad (3)
$
Here the matrix norm is Hilbert–Schmidt. The argument uses
polynomial approximation and slicing as in
#link(shen)[Shen and Zhuge, _A near-quadratic bound for critical sets
of harmonic functions_, Section 4].

Take a polynomial truncation $P$ of $G$ at the origin of degree
$k<=C log(2/epsilon)$ with $C^1$ error at most $epsilon$ on
$B(0,1/2)$. Indeed the
#link("https://www.axler.net/HFT.pdf#page=106")[homogeneous harmonic expansion]
on the unit sphere has degree $j$ term bounded by $(2j+1)$ by
the #link("https://dlmf.nist.gov/14.30.E9")[addition formula]
and Cauchy–Schwarz. On $B(0,3/4)$ this gains $(3/4)^j$.
Use the interior derivative estimate on the harmonic remainder,
or differentiate ball means on radius $1/8$. Since $D G$ is
symmetric and trace-free, so is $D P$ by comparing degrees.

We can replace $G$ in (3) by $P$ at a cost of an absolute factor
and an additive constant. Indeed $norm(P)+epsilon<=2(norm(G)+epsilon)$
and $norm(D G)<=norm(D P)+epsilon$. Now
$norm(D P)^2="tr"((D P)^2)$ is minus twice the sum of the three
principal two by two minors. For each minor slice in the same two
variables and call the corresponding pair of outputs $H$. On each
slice use the #link(shen)[area formula and Bézout, Lemmas 4.1–4.2],
$
   integral frac(abs(det D H),(norm(H)+epsilon)^2)
       <= k^2 integral_(norm(v)<=2) frac(dif v,(norm(v)+epsilon)^2)
       <= C k^2 log(2/epsilon).
$
Only nonsingular preimages enter, even for exceptional slices.
Since $norm(H)<=norm(P)$, integration in the third variable
proves (3).

#pagebreak()
= A lower bound on concentric spheres

Suppose $G(x)=0$, $B(x,r) subset.eq B(0,1/2)$ and
$sup_(B(x,r/8)) norm(G)>=epsilon$. Then
$
    integral_(B(x,r)) frac(norm(D G)^2,(norm(G)+epsilon)^2) dif y >= c r . quad (4)
$
For $r/2<=t<r$ write $g(omega)=G(x+t omega)$ on the unit
two-sphere with probability area measure. Then $g$ has mean zero
and $norm(g)_2>=c epsilon$. The latter follows from a ball mean
at a point in $B(x,r/8)$ with magnitude at least $epsilon/2$, using
radius $r/4$, Cauchy–Schwarz and the monotonicity of spherical
means of the subharmonic function $norm(G)^2$ centered at $x$.

The endpoint Sobolev–Poincaré inequality gives
$
   norm(g)_2 &<= C norm(nabla_S g)_1 \
      &<= C (norm(g)_2+epsilon)
          norm(frac(nabla_S g,norm(g)+epsilon))_2 .
$
Thus the last norm is bounded below. Since angular
differentiation costs one factor $t$ in the chain rule,
the integral in (4) on each sphere of radius $t$ with its actual
area measure is at least a constant. Integrate over the radii.

== The endpoint inequality

For a smooth compactly supported scalar function $v$ in a plane,
bound $abs(v)$ by the line integral of the absolute partial
derivative in each coordinate direction. Multiplying those bounds
and integrating gives $norm(v)_2^2<=norm(partial_1 v)_1 norm(partial_2 v)_1$.
A fixed smooth partition in sphere charts therefore gives
$norm(g)_2<=C(norm(nabla_S g)_1+norm(g)_1)$ componentwise.
For the last term average $norm(g(omega)-g(eta))$ over independent
uniform endpoints and use the mean-zero condition. Integrate
the gradient on the shorter geodesic parametrized on $[0,1]$,
of speed at most $pi$. At each parameter its position is uniform
by rotational invariance. This gives the stated inequality.

#pagebreak()
= Packing arbitrary critical points at one scale

For a nonconstant harmonic $u$ write
$
     K=1+log frac(sup_(B(0,2)) norm(nabla u),sup_(B(0,1)) norm(nabla u)).
$
For $0<r<1/8$, the number of disjoint radius $r$ balls centered
at critical points in $B(0,1/4)$ is at most
$
                frac(C,r) (K log(2/r))^3. quad (5)
$
In particular the volume of the $r$-neighborhood of this interior
critical set is at most $C r^2 (K log(2/r))^3$, by taking a maximal
disjoint collection and using triple radii. This estimate also
sees isolated points. A bound for the one-dimensional Hausdorff
measure alone would give no control of a finite set.

Normalize $sup_(B(0,2)) norm(G)=1$, assuming this supremum
finite. For $norm(x)<=1/4$ write $a(t)$ for the root mean square
of $G$ on $B(x,t)$. Orthogonal homogeneous expansion gives
$a(t)^2=sum_(j>=0) c_j t^(2j)$ with $c_j>=0$, so $log a(t)$
is convex in $log t$ by Hölder's inequality. Ball means of radius
$1/16$ at points in $B(0,1)$ imply
$a(11/8)>=c exp(-K)$ and $a(3/2)<=1$. Convexity therefore gives
$
  sup_(B(x,r/8)) norm(G) >= a(r/8)>=exp(-C K log(2/r)).
$
Apply (3) and (4) with this final lower bound as $epsilon$,
increasing $C$ so that $epsilon<1/2$. Summing proves (5).

The argument at small radii is local to a harmonic gradient.
We will use (5) on balls much smaller than the clearance $d$.
A rough bound polynomial in $N$ for $K$ suffices because at these
radii we are estimating a sum of squares.


#pagebreak()
= A lower bound from projected moments

Fix a point $x$ off the sites with $A(x)!=0$. In this part $d,L,
sigma$ are evaluated at $x$. Put
$
      a=2^(-12) sigma, quad b=a^4/16 .
$
We may exclude an arbitrary cluster of sites of diameter at most
$b d/2$, or the empty set. Let $M$ count the remaining sites within
distance $2d/a$ of $x$, or take any larger number.

*Lemma.* For $0<tau<=1/2$,
$
    delta=frac(d,B(x)) sup_(B(x,tau d)) norm(F)
      >= exp(-C (M+log(2/a)) log(2/(a tau))). quad (6)
$
No equilibrium assumption is needed. The exclusion is important in
nested configurations where counting every site each time could
lead to quadratic growth.

== Complex moments

Define
$
   v_i=frac(d(p_i-x),d_i^2), quad lambda_i=frac(q_i,B(x) d_i).
$
Then $norm(v_i)<=1$, $sum_i abs(lambda_i)=1$ and
$abs(sum_i lambda_i norm(v_i)^2)=sigma^2$. Choose a coordinate
plane for which the complex projections $z_i$ satisfy
$
       abs(sum_i lambda_i abs(z_i)^2)>=2 sigma^2/3 . quad (7)
$
Indeed summing the three signed expressions counts each coordinate
square twice. Write $e_1,e_2$ for the chosen orthonormal vectors,
$e=e_1+"i" e_2$, so that $z_i=e dot v_i$ with complex bilinear
dot product. For real displacement $y$ with $norm(y)<1$,
$
  u(y)=frac(V(x+d y),B(x))
    =sum_i frac(lambda_i,sqrt(1-2v_i dot y +norm(v_i)^2 norm(y)^2)).
$
Let $P_k$ be its homogeneous harmonic Taylor term of degree $k$.
Since $e dot e=0$, expansion of the inverse square root gives
$
      P_(k)(e)=2^(-k) binom(2k,k) sum_i lambda_i z_i^k .
$

#pagebreak()
= A holomorphic function outside two disks

We have $norm(nabla u)<=delta$ on the ball of radius $tau$.
The bound $abs(u(y)-u(0))<=tau delta$ and the harmonic projection
as on page five give for $k>=1$
$
    max_(norm(y)=1) abs(P_(k)(y))<=(2k+1) tau^(1-k) delta
$
for real $y$. On the real unit circle in the chosen plane the Fourier
coefficient at frequency $-k$ is $2^(-k) P_(k)(e)$, by expanding
$e_1 cos theta+e_2 sin theta$ into its two frequencies. Since
$2^(-k) binom(2k,k)>=1$, the rational function
$
   H(z)=sum_i lambda_i frac(z_i,z-z_i)
       =sum_(k>=1) z^(-k) sum_i lambda_i z_i^k
$
has $abs(H)<=delta$ on $abs(z)=T=16/tau$, by the convergent
series there and $sum_(k>=1) (2k+1) 8^(-k)<1$.

Let $w$ be the projection of the inverted vector of one excluded
site, or zero if none. For two sites
$
     norm(v_i-v_j)=frac(d norm(p_i-p_j),d_i d_j).
$
Thus excluded projections are within $b/2$ of $w$. Sites farther
than $2d/a$ project inside $abs(z)<=a/2$. For each of the remaining
indices $i$ in the counted set $I$, insert a factor
$
    B_(i)(z)=frac(a(z-z_i),(a+abs(z_i)) z), quad
    P(z)=product_(i in I) B_(i)(z).
$
In $abs(z)>=a$, $abs(B_(i)(z))<=1$ and
$abs(B_(i)(z) z_i/(z-z_i))<=1$, using the removable value.
The product $H P$ is holomorphic with these removals in
$
    Omega= {a<abs(z)<T, quad abs(z-w)>b},
$
and continuous up to its boundary. Everywhere there
$abs(H P)<=2/b$ by the bounds on the omitted poles and the sum
of the absolute weights. On the outer circle $abs(H P)<=delta$.

#pagebreak()
= A circle carrying signed mass

For $0<rho<1$ put $J(rho)=sum_(abs(z_i)>rho) lambda_i$. Away
from the finitely many pole radii the circle average of $H$ is
$-J(rho)$, by residues or a geometric series. By (7),
$
   abs(integral_0^1 J(rho) 2rho dif rho)>=2 sigma^2/3 .
$
Since $abs(J)<=1$, we can discard exceptional radii of sufficiently
small $2rho dif rho$ measure. Discard $rho<16a$ and
$abs(rho-abs(w))<a^2/rho$. These cost at most $256a^2+6a^2$,
since the second event for $rho>=16a$ implies
$abs(rho^2-abs(w)^2)<3a^2$.

Consider dyadic intervals $[R,2R)$ starting with $R=16a$.
Write $X_i=max(0,log(R/abs(rho-abs(z_i))))$. The average of
$exp(X_i/2)$ on each such interval is at most five, by integrating
the inverse square root of distance to a point. When $I$ is
nonempty write $X$ for the average of $X_i$ over $i in I$,
otherwise set $X=0$. By Jensen's inequality the same estimate
holds for $X$. Discard $X>16 log(R/a)$. This costs length at most
$5R(a/R)^8$, hence $2rho dif rho$ measure at most
$20 R^2(a/R)^8$, summing to less than $a^2$.

The discarded measure is less than $sigma^2/6$. There is a
remaining radius with $abs(J(rho))>=sigma^2/2$, avoiding all pole
radii. For every $z$ on its circle we have
$
   abs(B_(i)(z))>=frac(a,10R) exp(-X_i).
$
For $abs(z_i)<=4R$ use radial distance in the numerator. For larger
$abs(z_i)$ use $abs(z-z_i)>=abs(z_i)/2$. Consequently some point
on this circle satisfies
$
    log abs(H P) >= log(sigma^2/2)- C M log(rho/a). quad (8)
$
The argument allows arbitrarily close or coincident projections,
even with coefficients of opposite signs.


#pagebreak()
= The two-disk barrier

Assume $delta<1$, the only case to prove. We have $delta>0$
by analyticity and the singularity at any nonzero site.
For $z in Omega$ put
$
  h(z)=frac(1,2 log(T/a))
       log (frac(abs(z),a)
         (frac(abs(z-w),a+abs(w)))^(1/4)).
$
This function is harmonic. It is at most one on the outer circle.
It is nonpositive on the boundary of each removed disk. On
$abs(z)=a$ this is immediate. On $abs(z-w)=b$ the argument of
the logarithm is at most
$
  frac(abs(w)+b,a) (frac(b,a+abs(w)))^(1/4)
      <= frac(1,2) (a+abs(w))^(3/4) <= 1,
$
using $b=a^4/16$ and $abs(w)<=1$.

At the point in (8) we have $abs(z)=rho>=16a$ and
$abs(z-w)>=a^2/rho>b$. If $abs(w)<=2rho$ the logarithm argument
is at least $3^(-1/4) (rho/a)^(1/2)$. Otherwise
$abs(z-w)>=abs(w)/2$ gives the same lower bound. In particular
$
      h(z)>=frac(log(rho/a),8 log(T/a)).
$
By the maximum principle for $log abs(H P)$,
$
     log abs((H P)(z))<=log(2/b)- h(z) log(1/delta).
$
Indeed the right side is a harmonic majorant on the boundary,
also when the inner disks meet. Equivalently apply the principle
on each component with the convention $log 0=-oo$.

Combine with (8) and divide by $log(rho/a)>=log 16$. Since
$log(2/b)<=C log(2/a)$ this gives
$
      log(1/delta)<=C (M+log(2/a)) log(T/a),
$
as asserted in (6). The factor $log(rho/a)$ in (8) cancels with
the lower estimate on the barrier. Keeping it at its actual scale
is useful for signed charges.

#pagebreak()
= Equilibria and occupied scales

Here is the geometric fact needed to count the regions. If $x$ is
a chosen equilibrium, $p$ a nearest site and $A(x)!=0$, then
some site $p_j$ satisfies
$
       sigma^2 d/2 < norm(p_j-p)<= 8 L^2/d . quad (9)
$
Indeed set $t_i=norm(p_i-p)$ and use the probability weights
$nu_i=abs(q_i)/(S d_i^3)$. By the signed equilibrium equation,
$
  sum_i nu_i t_i >= norm(sum_i frac(q_i (p_i-p), S d_i^3))
        = kappa d, quad
  sum_i nu_i t_i^2 <=2D^2+2d^2<=4 D^2 .
$
There is some $t_i>kappa d/2$. The least such value $t$ satisfies
$t_i^2>=t(t_i-kappa d/2)$ for all $i$, so $t<=8 D^2/(kappa d)$.
Use $kappa>=sigma^2$ and $D^2=kappa L^2$ to obtain (9).

== Nested finite nets

Write $P$ for the sites and take decreasing subsets $P_k$ for
integer $k$, separated by strictly more than $2^k$, covering $P$
at distances strictly less than $2 dot 2^k$. Start below the
minimum separation with all sites and at each step take a maximal
separated subset of the preceding one. Sum the finite geometric
series of moves to obtain coverage.

For $p in P_k$ let $l(k,p)$ be the least distance from $p$ to a
site strictly farther than $2^k$, skipping pairs with no such site.
For every fixed integer $j>=0$,
$
   #text("at most ") 10(N-1) #text(" pairs have ")
   2^(k+j)<=l(k,p)<2^(k+j+1). quad (10)
$
This is the finite net estimate in
#link("maxwell-packing.typ")[Packing positive Coulomb equilibria]
and #link("../proofs/Max/Hypotheses/PolyMax/Packing/Net/Bins.lean")[#raw("Packing.Net.bin_card")].
We recall the argument to make the scale summation explicit.

#pagebreak()
= Counting the occupied regions

To prove (10) write $h=k+j$. Project $p$ and a minimizing site
to representatives in $P_(h-2)$ within $2^(h-1)$. The images are
distinct and within $3 dot 2^h$. At these fixed scales the map on
the first entries $p$ is injective. Two with the same image would
be closer than $2^h$, hence within $2^k$ by the defining gap,
contrary to separation. Each image either disappears by level
$h+3$ or has a neighbor within $3 dot 2^h$ which disappears.
Such a neighbor serves at most one survivor by separation.
This bounds the count by $2 abs(P_(h-2) without P_(h+3))$.
Summation counts each disappearance five times.

== Two applications of the same grouping

Suppose $sigma>=eta$ for some $0<eta<=1$. Group roots either
by $s=2^k<=d<2s$ or by $s=2^k<=L<2s$, fixing the rule for
the entire family. In each case choose a representative $p in P_k$
within $2s$ of a nearest site $u$. A group is indexed by $(k,p)$.
Its centers lie in $B(p,4s)$ and the selected balls in $B(p,5s)$.

The number of nonempty groups is at most
$
                  C N log(2/eta). quad (11)
$
Indeed by (9) there is a site $v$ with
$eta^3 s/2<norm(v-u)<=8L/sigma<=16s/eta^2$, using
$d>=eta s$ and $L<=2s/eta$. If either site is farther than $s$
from $p$ then
$l(k,p)<=18s/eta^2$ and (10) suffices. Otherwise take
$J=ceil(log_(2)(16/eta^3))$ and project $u,v$ to $P_(k-J)$.
The two images are distinct and within $2s$ of $p$. At least one
disappears by level $k+3$. By separation at scale $s$ each such
image can be charged by at most a constant number of centers at
that scale, by comparing disjoint radius $s/2$ balls with a ball of
radius $3s$. Summing costs $O(N(J+3))$, proving (11).


#pagebreak()
= Thin configurations and a sum of local counts

First dispose of $sigma<1/N$. Use bands $eta<=sigma<2eta$
with $eta=2^(-j)/N$ for $j>=1$ and group by $d$. In each group
the original nodal area argument (2) gives $sum r_x^2<=C N s^2$.
Since $s/L<=2eta$, (11) bounds the cost of the band by
$C N^2 eta^2 log(2/eta)$. The geometric series costs $O(log(2N))$.

For all remaining roots group by $L$, with $eta=1/N$. In a
nonempty group $g=(k,p)$ put
$
   H=2^15, quad h=2^(-60) N^(-5), quad
   P_g=P ∩ B(p,H s).
$
Take a cluster $E_g$ of maximum size among the intersections
of $P_g$ with closed balls of radius $h s$ centered at members
of $P_g$. This is a nonempty finite choice. Put
$M_g=abs(P_g)-abs(E_g)$. For each root of this group (6)
applies with $M=M_g$. Indeed $2d/a=2^(13)L$ and the center is
within $4s$ of $p$, while $2 h s<=b d/2$ by $sigma>=1/N$,
$d>=s/N$ and the definitions of $a,b$.

We claim
$
                  sum_g M_g <= C N log^2(2N). quad (12)
$
For $u in P$ write $n(u,r)$ for the site count in the closed ball
of radius $r$ at $u$. Every closed ball
of radius $h s/2$, with arbitrary center, misses at least $M_g$
members of $P_g$. Indeed if it meets the set, recentering at
one of those members and doubling the radius preserves the
intersection. This is the only use of maximality. In summing the
logarithms of counts we must also allow sites just outside the
boundary of $P_g$.


#pagebreak()
= Telescoping with a boundary buffer

Write $Q=P ∩ B(p,2H s)$ and $Q'=P ∩ B(p,3H s)$.
For the group under consideration we show
$
   M_g <= C sum_(u in Q) log frac(n(u,4H s),n(u,h s/2)). quad (13)
$
If $abs(Q')>2 abs(Q)$, each $u in P_g$ sees all of $Q'$ in the
large count and at most $abs(Q)$ in the small count. This pays
for $abs(P_g)$ up to a constant.

Otherwise take all $u in Q$. The small count is at most
$abs(Q')<=2 abs(Q)$, while the large count includes the small
ball and all of $P_g$. It is therefore at least the small count
plus $M_g$. Each logarithm is at least
$
    log(1+M_g/(2 abs(Q)))>=frac(M_g,3 abs(Q))
$
since $M_g<=abs(Q)$. This proves (13) in both cases.

At any given scale a site $u$ belongs to at most a constant number
of the sets $Q$, by separation of the representatives at distance
$s$ and volume comparison. Choose $J=ceil(log_(2)(8H/h))$.
The logarithm at scale $s=2^k$ is at most
$
      log n(u,4H dot 2^k) - log n(u,4H dot 2^(k-J)).
$
Over all integers $k$ this sums to $J log N$, by telescoping each
residue class modulo $J$. Indeed the counts stabilize at one and
$N$ at the two ends. Since $J<=C log(2N)$, (12) follows.

== The precision per group

For use below let $Lambda=log(2N)$ and
$
                  K_g=(M_g+Lambda) Lambda.
$
By (11) and (12) the sum of $K_g$ is at most $C N Lambda^3$.
It will suffice to approximate with orders proportional to $K_g$.


#pagebreak()
= Uniform precision within one group

Fix a nonempty group $g$ with $sigma>=1/N$. Translate its net
representative to zero and rescale its length $s$ to one. Divide
the potential by the original $B(x_0)$ at a chosen center $x_0$
of the group. Equivalently the new charges are the old charges
divided by $s B(x_0)$. This does not change the costs or the root
condition. Retain the same notation in the new coordinates, so
$
  B(x_0)=1, quad norm(x)<4, quad 1<=L(x)<2, quad
              1/N<=d(x)<=2
$
for centers $x$ of the group. In particular
$
      (1+8N)^(-1) <= B(x)<=1+8N ,
$
since any site distance at one center is at most $1+8N$ times its
distance at another center.

Let $r_0=1/(32 N)$ and consider first the balls of radii
$r_x>=r_0 N^(-10)$. Apply (6) with $tau=r_x/(4d(x))$. Then
$1/(256 N^11)<=tau<=1/8$, $a>=2^(-12)/N$ and $M=M_g$.
The bounds on $B$ and $d$ give
$
       sup_(B(x,r_x/4)) norm(F) >= exp(-C K_g). quad (14)
$
In the same way, taking $tau=r_0/d(x)$ gives
$
       sup_(B(x,r_0)) norm(F) >= exp(-C K_g) quad (15)
$
for *all* centers of this group.

In (14) choose a coordinate component attaining at least a constant
fraction of this lower bound somewhere. Its mean over $B(x,r_x/2)$
is zero. The average of its absolute value is at least a constant
times the same bound, by taking a ball mean of radius $r_x/4$
at the chosen point. Thus its positive and negative parts each
attain at least $exp(-C' K_g)$ in the half ball, for an absolute $C'$.
This step is independent of the order of vanishing.

#pagebreak()
= One approximation for all the larger balls

Keep the $M_g$ sites of $P_g without E_g$ exactly. We construct
a single approximation to the other contributions with field
error at most
$
      C N^2 2^(-k) quad (16)
$
on the union of *all* selected balls of the group, using a
polynomial and exterior multipoles of orders at most $k$.

For the distant sites $norm(p_i)>=H$, the potential on $B(0,16)$
is bounded absolutely by a constant. Indeed
$norm(x_0-p_i)/norm(y-p_i)<=2$ there and $B(x_0)=1$.
Truncate its homogeneous harmonic expansion about zero at
degree $k$. On $B(0,6)$ the tail is bounded by
$C sum_(j>k)(2j+1)(6/16)^j<=C' 2^(-k)$ as on page five.
The same bound up to constants holds for its gradient on
$B(0,5)$ by interior estimates.

Let $c$ be the chosen site at the center of $E_g$, so that
$norm(p_i-c)<=h$ for the cluster sites. Their total absolute charge
is at most $H+4$ by $B(x_0)=1$. For a point $y$ in a selected
ball, $rho=norm(y-c)>=1/(2N)$. Expand each cluster potential
about $c$ through order $k$. For clarity the order $j$ term of
the unit kernel at displacement $v=p_i-c$ is
$
    frac(norm(v)^j,rho^(j+1))
       P_(j)(frac(v dot (y-c),norm(v) rho)),
$
with $P_j$ the Legendre polynomial. At $v=0$ only order zero
remains. These are harmonic in $y$ off $c$ by Taylor expansion
in the source displacement. By parity they have the form required
on page four. On $B(y,rho/2)$ the series ratio for the absolute
majorant is at most $2h/rho<=4N h<1/4$, using $abs(P_j)<=1$.
The tail is bounded by $C rho^(-1) 2^(-k)$, so its gradient at $y$
is bounded by $C rho^(-2) 2^(-k)$. This proves (16).

#pagebreak()
= Completion of the packing bound

Take $k=ceil(C_0 K_g)$ with a sufficiently large absolute $C_0$.
Then (16) is less than half the sign margin from page sixteen,
since $K_g>=Lambda^2$. All the balls with $r_x>=r_0 N^(-10)$
admit the required sign changes. The approximation has no poles
inside them because the cluster center itself is a site.
By (2) in the enclosing ball of radius five, their total cost is
at most $C(M_g+k+1)<=C' K_g$ in this group.

== The very small balls

Cover the group centers by $O(N^3)$ balls of radius $r_0/4$
centered at group centers, using a maximal separated subset
and volume comparison. Assign each remaining center to one
covering ball. About its center $x$, the potential is harmonic on
$B(x,2r_0)$ and $norm(F)<=C N^2$ there. Indeed each distance is
at least half its value at $x$, so use $B(x)<=1+8N$ and
$d(x)>=1/N$. By (15) the doubling parameter $K$ of page seven
on scale $r_0$ is bounded by $C K_g<=C' N Lambda$.

For $j>=0$ set $t=2^(-j-1) N^(-10)$. Among balls assigned to this
covering ball with $t r_0<=r_x<2t r_0$, shrink them to radius
$t r_0$. Formula (5) bounds their number by
$C(N Lambda log(2/t))^3/t$. Thus the costs before shrinking,
summed over $j$, are at most
$
   C r_0^2 (N Lambda)^3 sum_j t log^3(2/t)
     <= C' N^(-9) Lambda^6
$
since $L>=1$ in these coordinates. Multiplication by $O(N^3)$
covering balls and $O(N Lambda)$ groups gives a bounded total.

Together with the cost of the thin range, this proves (1) by
$sum_g K_g<=C N Lambda^3$. The two approximation orders were
chosen after the effective scale and the number of retained sites.
They do not depend on the smallest selected radius.


#pagebreak()
= Sharpness and limits

For $N=2m$ take $m$ copies of the pair of unit charges at
$plus.minus e_1$, with midpoints at $j R e_2$, $1<=j<=m$.
In coordinates at a midpoint, the isolated pair has a zero at the
origin with field derivative $"diag"(-4,2,2)$. For fixed $m$ the
other contributions tend to zero in $C^1$ on the ball of radius
$1/2$ as $R$ increases. The inverse function theorem gives a root
tending to the midpoint, since these terms extend smoothly in
$1/R$ from the right to zero. Indeed, after extracting $R^(-2)$
from a field term, its remaining denominator stays away from
zero. At these roots $d,D$ tend to one. Disjoint balls of radius
$1/4$ therefore cost at least $c N$ in (1) for sufficiently large
$R$. This works with regular selected roots and equal charges.

For a signed example put unit positive charges at $plus.minus e_1$
and unit negative charges at $plus.minus e_2$. Along the third axis
$F=A=0$ and $D=d$. Centers $2^j e_3$, $j>=1$, with radii $2^(j-2)$
give disjoint admissible balls, each with $(r_x/D)^2>=1/32$.
This example uses nonisolated roots. It rules out simply omitting
$kappa$ in the stated generality.

== What the cost counts

Among the selected balls, at most
$C epsilon^(-2) N log^3(2N)$ have $r_x>=epsilon L(x)$ for any
$epsilon>0$, with $L=oo$ if $A=0$. The proof permits arbitrarily
small radii and uses no lower bound on the field derivative.
The logarithms come from counting occupied scales, telescoping
local site counts and choosing a common truncation accuracy.
#link("maxwell-entropy.typ")[Sharpness of the local site count] shows
that (12) can be sharp for positive collinear sites. The resulting
loss in the proof may overestimate the actual cost.

This is a paper argument. Lean covers the net estimate (10) and
the entropy bounds #link("../proofs/Max/Hypotheses/PolyMax/Packing/Entropy.lean")[(12)]
and #link("../proofs/Max/Hypotheses/PolyMax/Packing/Entropy/Local.lean")[(13)].
The analytic
estimates and their combination here rely in
particular on the line theorem and the harmonic nodal lower bound
cited on pages three and four.
