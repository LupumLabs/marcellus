#set document(title: "Changing just two Coulomb strengths")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.73in), numbering: "1")
#set text(size: 14.6pt, lang: "en")
#set par(leading: 0.72em, spacing: 1.03em)
#show heading: set text(fill: rgb("#18494a"))
#let co = link("maxwell-conditioning.typ")[conditioning estimate]
#let mv = link("maxwell-moving-arrays.typ")[moving array argument]
#let gr = link("maxwell-graph.typ")[full perturbation estimate]
#let dd = math.upright("d")
#let pr = math.op("Pr")

= Changing just two strengths

Fix $n>=2$ sites $p_i$ in the unit ball of $RR^3$, with
pairwise distances at least $e^(-L)$, $L>=log(n+2)$.
Choose *any two* sites, indexed by 1 and 2. Fix arbitrary
real strengths $abs(q_i)<=1$ at all the others. Sample
$(q_1,q_2)$ uniformly in any square parallel to the axes
of side $e^(-H)$ in $[-1,1]^2$, $H>=0$.

*Theorem.* Let $Z$ count the isolated off-site real zeros of
$
 F(x)=sum_i q_i frac(x-p_i,r_i^3), quad r_i=norm(x-p_i).
$
With an absolute $C$ and every $s>=0$,
$
 pr[Z> n^C (L+H+s)^3]<=e^(-s).                              quad (1)
$
In particular $bb(E) Z <= n^C (L+H)^3$. Zero strengths
are allowed. There are no angle, Hessian or transversality
hypotheses. Even singular isolated points count.

For example at polynomial spacing, for fixed $a>0$, the
fraction of pairs retaining $exp(a n)$ isolated equilibria
in any square with $H<=exp(b n)$ tends to zero at least
as fast as $exp(-exp(b n))$, for every $0<b<a/3$.

The #gr has a better dependence on $n$ and
requires no spacing, with independent changes at all sites.
Here the other strengths may be arbitrarily small or large
relative to the two chosen ones. This paper proof exploits
the field derivative *on the line of the two sites*. Off
that line we leave one dense equation exact.

#pagebreak()
= Three regions

Write $B=L+H+s$. Absolute constants can increase in the
proof. Use orthonormal coordinates about $p_1$ with
$p_2=(d,0,0)$, $d>=e^(-L)$, and write $x=(t,y,z)$ in
these coordinates. Thus $norm(p_i)<=2$ in this frame.

We will count the following points separately.

+ Near a site, one field derivative dominates the others.
  Far away the total strength excludes equilibria.
+ In the remaining range, very close to the line, a
  univariate grid and a cubic in a random coefficient give
  a lower bound on the least singular value of $D F$.
+ Elsewhere we can solve for both random strengths.
  The range of coefficients in this operation costs
  $O(B)$ in the approximation degree. We use an area
  integral on a surface and a univariate Wronskian
  estimate on its slices.

The first two steps hold outside events of small probability.
On the last region we prove a local mean bound, then get
(1) using algebraic curves in the plane of the two strengths.
The curves can have exponential degree. Only its logarithm
enters the estimate.

We use the #co in the following form. For any assigned
strengths with at least one nonzero, put
$
             S(x)=sum_i abs(q_i)/r_i^3 .
$
The number of zeros satisfying
$
               sigma_min (D F(x)) >= kappa S(x)                quad (2)
$
is $O(n(1+log(1/kappa))^3)$ for $0<kappa<=1$.
Inactive labels can be dropped in this application. All
counts and events below are measurable by semialgebraicity
or countable limits.

#pagebreak()
= The poles and the exterior

Let $F^i$ omit the term from site $i$. Except with probability
at most $e^(-s)/4$ we have, with a sufficiently large
absolute $C_0$,
$
 abs(sum_i q_i) >= e^(-C_0 B), quad
 min_i norm(F^i (p_i)) >= e^(-C_0 B).
$
Indeed in each test hold one random strength fixed and
vary the other, using a site different from $i$ in the
second test. The coefficient has norm at least $1/4$.
Project onto it and use interval length, then sum the
$n+1$ bounds.

For $norm(x)>=4$,
$
 norm(F(x)-(sum_i q_i) x/norm(x)^3) <= C n/norm(x)^3
$
by differentiation along the segments to the sites.
Thus all zeros have $norm(x)<R=e^(C_1 B)$ for an absolute
$C_1$ chosen sufficiently large after $C_0$.

For $r_i<=e^(-L)/2$ all other terms together contribute
at most $C n e^(3 L)$ to $S$ and to the operator norm
of $D F^i$. Enlarge $C_1$ so that on $r_i<=rho=1/R$ we
have $norm(F^i (x))>=e^(-C_0 B)/2$. At a zero there,
$
    abs(q_i)/r_i^3 = norm(F^i (x))/r_i
           >= e^(-C_0 B)/(2 rho).
$
This exceeds ten times both other contributions. The
single-site derivative has absolute eigenvalues $2,1,1$
times $abs(q_i)/r_i^3$. Hence (2) holds with $kappa=1/2$.
This includes the case of arbitrarily small nonzero
strength. A label of strength zero cannot have such a
nearby zero on this event.

#pagebreak()
= A cubic on the line

Consider $norm(x)<=2 R$, all $r_i>=rho/2$. A bound
$K=e^(C_2 B)$ controls $S$, $F$ and its first two
derivatives for every pair in the square. At a point
$(t,0,0)$ in this range change the two strength coordinates
to
$
     u=F_1 (t,0,0), quad v=q_1/r_1^3+q_2/r_2^3 .
$
The absolute Jacobian is $d/(r_1^3 r_2^3)$, since the
numerators of the first row are $t,t-d$. Thus the joint
density is at most $K$ after increasing $C_2$.

At that point the full derivative has the form
$
 D F=J(t)+v "diag"(-2,1,1)
$
with $J$ independent of both strengths. In particular its
determinant is a cubic in $v$ with leading coefficient
$-2$, even if the other sites also lie on this line.
For $0<tau<1$,
$
 pr[abs(u)<=2 tau, quad sigma_min (D F)<=2 tau]
                         <= C K^(5/3) tau^(4/3).               quad (3)
$
Indeed the determinant has modulus at most $2 K^2 tau$,
placing $v$ within $(K^2 tau)^(1/3)$ of one of the three
complex roots. Integrate the density over the resulting intervals
and the allowed $u$.

Smallness of the field along just one axis thus pays
for the one-dimensional grid. Invertibility of the common
matrix multiplying $v$ supplies the extra power. A rank
test on the two field columns alone would fail throughout
the line.

#pagebreak()
= Using the grid

Choose $tau=e^(-C_3 B)$ with $C_3$ sufficiently large
after $C_2$. Set $eta=tau/(10 K)$ and take a grid of
step $eta$ on the line covering $[-R,R]$, retaining
points in the preceding range. For a zero with
$
 norm(x)<=R, quad min_i r_i>=rho, quad
                       max(abs(y),abs(z))<=eta,
$
a nearest grid point is at distance at most $2 eta$.
The segment stays in the enlarged range. If the least
singular value at the zero is less than $tau$, the grid
point passes both tests in (3) by the derivative bounds.
The union bound costs at most
$
    C R K^(8/3) tau^(1/3) <= e^(-s)/4.
$
Hence (2) holds with $kappa=tau/K$ throughout this
part of the zero set outside that event. The two regions
already treated together cost $O(n B^3)$ points.

For the remaining count use two compact sets obtained
by taking $w=y$ and $w=z$ in
$
 D_w={x: norm(x)<=R, min_i r_i>=rho, abs(w)>=eta}.
$
Work first on an open enlargement $V_w$ where the bounds
are $2R,rho/2,eta/2$ with strict inequalities. We count
isolated solutions in $D_w$ with isolation taken in
$V_w$. Overlap between sets only increases the bound.
The cutoffs are deterministic throughout the square.

#pagebreak()
= Eliminating the two strengths

On $V_w$ write $P$ for the projection onto the first
coordinate and $w$. Put $a_i=P(x-p_i)$ and, for
$k=1,2$ and $i>=3$, let
$
 m_(k i)=frac(det(a_i,a_(3-k)),det(a_k,a_(3-k)))
             (r_k/r_i)^3 ,
$
so $a_i$ replaces $a_k$ in the minor. Since
$det(a_1,a_2)=d w$, the equation
$P F=0$ is equivalent to
$
          (q_1,q_2)=A(x), quad
          A_k = - sum_(i>=3) m_(k i) q_i .
$
All $abs(m_(k i))<=e^(C B)$. Let $F^*$ omit both chosen
sites. The one remaining equation is
$
               h(x)=((x-p_1) times (x-p_2)) dot F^* (x)=0.
$
It is independent of the two random strengths.

For any regular value $lambda$ of $h$ on $V_w$ write
$Y={h=lambda} inter V_w$. Let $N_lambda$ count the points
of $Y inter D_w$ over a given value of $A$. For every
axis-parallel square $I$ of side $0<ell<=1$ in the
target plane, we claim
$
 frac(1,ell^2) integral_I N_lambda
                  <= n^C (B+log(1/ell))^3.                    quad (4)
$
By the area formula the numerator is
$
 integral_(Y inter D_w inter A^(-1) (I)) abs(dd A_1 ∧ dd A_2).
$
Critical values are null by Sard. We follow the #mv,
using the smaller degree available on a shell.

#pagebreak()
= Approximating the ratios

Use the $O(n)$ boxes and shells of the #co. On a box
take $T_i$ equal to the distance from its center to site
$i$. On a shell about $a$ write $x=a+t' nu$, $t'>0$,
using two stereographic charts for the unit vector $nu$.
Take $T_i=t'$ for inner sites and $T_i=norm(p_i-a)$
for outer ones. In either case
$
        z_i = r_i^2/T_i^2-1, quad abs(z_i)<=0.21.
$
Here $x,T_i$ are rational of bounded degrees in three
real coordinates on each chart. The squared distances
are positive. Denominators used for all $z_i$ divide a
fixed power of the common stereographic denominator times
$(t')^2$ on a shell, up to constants.

In $m_(k i)$ replace $(r_k/r_i)^3$ by
$
              (T_k/T_i)^3 B_m^+ (z_k) B_m^- (z_i),
$
where $B_m^plus.minus$ are the Taylor polynomials through
order $m$ of $(1+z)^(plus.minus 3/2)$. Both errors are at
most $C 2^(-m)$ here, since the coefficients at order
$j$ are bounded by $2^j$. Choose
$
                 m=ceil(C (B+log(1/ell))).
$
The rational replacements $tilde(m)_(k i)$ satisfy
$abs(tilde(m)_(k i)-m_(k i))<=ell/n$ by the bounds on
the cutoffs. Indeed the factor outside the two Taylor
polynomials has size at most $e^(C' B)$. Their
denominators divide a common polynomial of degree
$O(m)$ by also including the numerator of $w$ in chart
coordinates. Their numerators have degree $O(m)$.

#pagebreak()
= Two small target intervals

In this chart write
$
   U_k=-sum_(i>=3) tilde(m)_(k i) q_i, quad
   E_(k i)=(tilde(m)_(k i)-m_(k i))q_i .
$
Thus $A_k=U_k+sum_(i>=3) E_(k i)$. Expand the wedge
in (4), bounding by the sum of the absolute densities
$
                     abs(dd f_1 ∧ dd f_2),
$
with $f_k$ either $U_k$ or one $E_(k i)$. Each pair of
values lies in a rectangle of area at most $9 ell^2$,
since $A in I$ and $abs(E_(k i))<=ell/n$. No bound on
derivatives of approximation errors is needed.

At regular preimages on $Y$ of almost every target
$(b_1,b_2)$ for $f$, we have two polynomial equations
of degrees $O(m)$ with independent differentials on $Y$.
For $U_k$ clear denominators. For an error use
$
       q_i^2 m_(k i)^2 - (q_i tilde(m)_(k i)-b_k)^2=0.
$
The square $m_(k i)^2$ is rational and the differential
before clearing is $-2 q_i m_(k i) dd E_(k i)$ there.
If $q_i m_(k i)=0$ then $b_k=0$ by the shared minor
factor, so discard these null target lines.

The two equations cut a smooth algebraic curve locally
and $h-lambda$ has nonzero tangential derivative there.
Apply (9) of the #mv in dimension three. In these
coordinates $h-lambda$ has $O(n)$ terms, each rational
times a product of powers of positive square roots with
bounded degrees and exponents. Thus each map has at most
$n^C m^3$ regular preimages for almost every target.
Apply the area formula to each pair and sum over charts
and pairs to prove (4).

#pagebreak()
= The exceptional curves

We need a bound for (4) outside a small set, uniform in
the choice of regular level. Require $lambda$ regular
also on each individual boundary surface of $D_w$ in
$V_w$, namely the spheres and the two planes. These
are finitely many additional Sard conditions.

*Claim.* All critical values of $A$ on $Y$ and images
of $Y inter partial D_w$ lie in the zero set of a nonzero
real polynomial of degree $exp(O(n))$ in two variables.

Use auxiliary coordinates $u_i$ with $u_i^2 r_i^2=1$,
taking the positive roots at real points and using the
polynomial squared distances over $CC$. To invert $d w$
adjoin one more variable with $(d w) v=1$. Then $A,h$
are polynomials of bounded degree on this graph. Impose
$h=lambda$ and append the two target equations. Add either
one boundary equation or
$
                     det D_x (A_1,A_2,h) = 0,
$
computed on the graph. This too has bounded degree,
since derivatives of $u_i$ are $-u_i^3 (x-p_i)$ and those
of $v$ are $-d v^2 nabla w$.

For the boundary keep the open locus of independent
differentials of the level and boundary equations in $x$.
It has dimension at most one. For the determinant keep
the locus $dd h!=0$. On the smooth surface $h=lambda$
the differential of the target map then has rank at most
one wherever the determinant vanishes. On each component
of this critical set the image closure has dimension at
most one, by generic rank in characteristic zero. These
open loci contain all the required real points.

#pagebreak()
= From the local mean to a tail

By affine Bézout the sum of degrees of components meeting
the indicated opens is $exp(O(n))$, since there are
$O(n)$ bounded-degree equations. Linear projection cannot
increase the degree of the image closure of each component.
Use its plane equation, or a line for a point, multiply
over the components and $O(n)$ systems, and take a nonzero
real or imaginary part. This proves the claim.

For a nonzero real polynomial of degree $D>=1$ in the
plane, the fraction of a square of side $a$ within distance
$ell<=a$ of its zero set is at most
$
                          C (D+1)^2 ell/a .
$
Indeed use a grid of mesh $ell$ in a slightly enlarged
square. Translate to avoid line components. At most
$O(D a/ell)$ cells meet the curve on their edges by
univariate root counting. A cell meeting it only inside
contains a connected component. The polynomial sign
bound used in the #mv gives $O((D+1)^2)$ components.
Include a bounded number of neighboring cells per cell.

Away from this zero set $N_lambda$ is locally constant.
There are only regular preimages in the interior and
compactness prevents additional ones appearing. Choose
$
                  ell=e^(-C_4 (n+B))
$
with $C_4$ sufficiently large. Except on a fraction at
most $e^(-s)/16$ of the original square, the
test square of side $ell$ about each target misses the
curve. It need not stay in the original square. Thus (4)
bounds $N_lambda$ there by
$
                         n^C B^3,                             quad (5)
$
absorbing the additive $n$ in a polynomial in $n$.

#pagebreak()
= Returning to the original equation

Choose $delta_j>0$ tending to zero with both $plus.minus
delta_j$ regular in every required test on both charts.
Almost every pair of strengths is a regular value of $A$
on each $V_w$, again by Sard. Work with such a pair.
The fiber there is a smooth curve if nonempty.

An isolated equilibrium in the interior of $D_w$
is an isolated zero of $h$ on this curve. On every
sufficiently small interval of the fiber around it, $h$
takes a nonzero value. Hence for all sufficiently large
$j$ it takes at least one of the two values
$plus.minus delta_j$ in that interval. Use disjoint
intervals for any finite sample. When $h$ vanishes
identically there can be no isolated point on that arc.

Consequently, if the count with strict cutoffs exceeds
twice (5), for all large $j$ at least one of the two
level counts exceeds (5). This event has probability at
most $e^(-s)/8$ by the lower limit inequality for events.
Sum over the two charts. The points outside the strict
cutoffs were covered by the pole, exterior and line
estimates, including $r_i=rho$ in the pole estimate. This proves (1). Integrating the tail gives the
stated mean.

== Removing the spacing would suffice

A geometry-free polynomial *mean* at $H=0$ would imply
a polynomial bound for the general maximum. Take a
#link("../proofs/Max/Hypotheses/PolyMax/Challenge/Maximum.lean")[regular maximizer]
on $n-2$ sites and scale into a ball of radius $delta$
about zero, normalizing its largest strength to one.
Add the two varying labels at fixed distinct sites of
norm one. In the old coordinates their contribution
to the rescaled field tends to zero in $C^1$ on
neighborhoods of all old zeros, uniformly in the square,
by the factor $delta^2$. Every old zero therefore persists
for all pairs when $delta$ is small. The same argument
works for a subexponential mean. At fixed spacing (1)
still allows exceptional pairs of strengths.
