#set document(title: "Positive completion as the radii coalesce")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 11.5pt, lang: "en")
#set par(leading: 0.63em, spacing: 0.89em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Positive completion as the radii coalesce

*Theorem (paper proof).* Let $D>=1$ be an integer, $0<tau<=1$ and $0<=b<=1$.
Let $mu,nu$ be nonnegative measures on $[-1,b]$ of combined mass
one. For Legendre polynomials normalized by $P_j (1)=1$, assume
$
  mu(P_j) + e^(-j tau) nu(P_j) = 0 quad (1<=j<=D).
$
There is an absolute $C$ such that
$
  D(1-b) <= C (tau + 1/D).
$
In particular, for $theta=arccos b$ we have $D theta^2=O(tau+1/D)$.
There is no lower bound on either mass. The proof concerns a common
open cap. It allows nodes on its boundary.

Write $w(dif x)=(dif x)/2$ on $[-1,1]$, $h=1-b$, $lambda=sqrt(h)$.
We may assume $lambda>0$. Letters $c,C$ denote positive absolute
constants whose values may change. The main case is $lambda <= 2^(-36) tau$.
There we use a disk of radius comparable to $tau^2$ in the height
variable. A reflected transform forces a Taylor coefficient on this
scale. Positive completion makes that coefficient incompatible with
a large degree budget. The last implication is formalized in Lean.

== Smoothing and positive exactness

Lift both measures to the unit sphere by distributing each height
uniformly in longitude around the north pole $a$. Write $sigma$ for
probability area, whose height law is $w$. Use the Poisson kernel
$
  Phi_s (x) = (1-e^(-2s))/(1-2e^(-s)x+e^(-2s))^(3/2)
  = e^(s/2) K(s,x), quad
  K(s,x) = (sinh s)/(sqrt(2)(cosh s-x)^(3/2)).
$
For $s>0$, the Legendre generating function gives
$Phi_s=sum_(j>=0)(2j+1)e^(-j s)P_j$.
Define $g_s (y)=integral Phi_s (y dot z) dif nu(z)$, where $y,z$
are unit vectors. We also write $g_s$ as a function of height.
Azimuthal averaging of $P_j (y dot z)$ gives
$P_j (a dot y)P_j (a dot z)$. Indeed the average in $y$ is a zonal
harmonic of degree $j$ about $a$, with its scale fixed by its value
at $a$. Thus $g_s=sum_(j>=0)(2j+1)e^(-j s)nu(P_j)P_j$.
Orthogonality gives the semigroup identity
$integral Phi_s (y dot z)g_tau (z) dif sigma(z)=g_(tau+s) (y)$.
It follows that
$
  rho=mu+g_tau sigma
$
is a positive probability exact for area on every spherical polynomial
of degree at most $D$. To see this for a general test, average in
longitude. Each even horizontal power contributes a polynomial in
height and odd powers integrate to zero, preserving the degree bound.
In particular $f=1-g_tau$ satisfies $mu(p)=w(p f)$ through degree $D$.

#pagebreak()
= A relative estimate without a logarithm

There is an absolute $K_0$ such that for every unit $y$ and every
$s>0$ with $D s>=K_0$,
$
  0.99 <= integral Phi_s (y dot z) dif rho(z) <= 1.01 . quad (1)
$
Set $n=floor(D/2)+1$, $a_s=cosh s$ and $v>=0$. The quotient
$
  q_v (x) = (1-(T_n (x))/(T_n (a_s+v)))/(a_s+v-x)
$
is a polynomial of degree at most $n-1$, by cancellation at $a_s+v$.
Here $T_n$ is Chebyshev's polynomial. Since $T_n (a_s+v)>=cosh(n s)$,
the relative error of $q_v$ against $(a_s+v-x)^(-1)$ is at most
$delta=1/cosh(n s)$ throughout $[-1,1]$. Exactness on $q_v^2$ and
positivity sandwich the $rho$ integral of $(a_s+v-y dot z)^(-2)$
between the area integral times $((1-delta)/(1+delta))^2$ and its
reciprocal factor. Integrate in $v$ by Tonelli using
$
  integral_0^infinity v^(-1/2)(u+v)^(-2) dif v
    = pi/2 u^(-3/2) quad (u>0).
$
The identity follows by $v=u tan^2 t$. The factors are independent
of $v$ and the area integral of $Phi_s$ is one. This proves (1).

== A coarse bound and the regime of interest

Suppose $lambda>=256 tau$. Set $s=lambda/16$ and $s'=s/16$.
For $x<=b$ and $0<d'<=d<=lambda/8$,
$
  K(d',x)/K(d,x) <= 2 d'/d. quad (2)
$
Indeed $(sinh d')/(sinh d)<=d'/d$, $1-x>=lambda^2$, and
$cosh d-1<=d^2$. Thus (2) applies both to $s',s$ and to
$tau+s',tau+s$, with ratios at most $1/4$ in both cases.
Writing $A_eta (t)=integral K(t,x) dif eta(x)$, the left-hand
integral in (1) at $y=a$, multiplied by $e^(-s/2)$, equals
$
  A_mu (s)+e^(tau/2) A_nu (tau+s).
$
Replacing $s$ by $s'$ reduces this sum by a factor of at least four.
This contradicts (1) if $D s'>=K_0$. Consequently
$lambda<=256(tau+K_0/D)$ in all cases.

If $D tau<2K_0$, this already gives $D h<=C/D$. Henceforth take
$D tau>=2K_0$. We first prove $D h<=C tau$ for
$0<lambda<=2^(-36) tau$, and return to the remaining range at the end.

#pagebreak()
= Two samples force a large value on a fixed fraction of the strip

By (1), positivity and the semigroup, $g_(tau+s) (y)<=1.01$
whenever $s>=tau/2$. Also $Phi_tau <= 7 Phi_(2 tau)$ pointwise.
Indeed $(cosh(2 tau)-x)/(cosh tau-x)<=2(cosh tau+1)$ and
$(sinh tau)/sinh(2 tau)<=1/2$. Thus $0<=g_tau<=8$ everywhere.

For $abs(Re z)<tau$ define the even holomorphic function
$
  F(z)=e^(tau/2)(A_nu (tau+z)+A_nu (tau-z))-2 cosh(z/2).
$
Use the branch of $K$ positive on the real axis, given by its absolutely
convergent series in the open right half-plane. Put $u=lambda/16$ and
$v=u/64$. At least one $d in {u,v}$ satisfies
$
  abs(F(tau-d)) >= (1+A_nu (d))/8. quad (3)
$
Otherwise positivity at $u$ gives $(e^(tau/2)-1/8)A_nu (u)<=3+1/8$,
so $A_nu (u)<=4$. At $v$ the far term is
$e^(-(tau-v)/2)g_(2 tau-v) (a)<=1.01 e^(-(tau-v)/2)$.
Hence $(e^(tau/2)+1/8)A_nu (v)>=1-0.01-1/8$, so $A_nu (v)>1/3$.
This contradicts $A_nu (v)<=(2 A_nu (u))/64$ from (2).

== Propagation over a constant ratio of radii

For $0<d<=1$, $Re s>=d/2$, $abs(s)<=2$ we have
$
  abs(K(s,x)) <= C(1+abs(s)/d)^4 K(d,x).
$
Indeed $abs(cosh s-x)>=c d^2$ by factoring at $x=cos alpha$ into
$2 sinh((s+i alpha)/2) sinh((s-i alpha)/2)$ and taking moduli.
Also $abs(cosh s-cosh d)<=C(abs(s)^2+d^2)$ and $abs(sinh s)<=C abs(s)$.
The triangle inequality gives the claim.

On $abs(z)<=tau-d/2$, use
$
  W(z) = (d(tau+d))/((tau+d)^2-z^2), quad G(z)=W(z)^4 F(z)/(1+A_nu (d)).
$
On the right half-disk the far argument $tau+z$ is controlled by
the comparison with reference $tau$ and $g_tau (a)<=8$.
For $s=tau-z$, $abs(W)<=d/abs(d+s)<=sqrt(2)d/(d+abs(s))$.
The left half follows by symmetry. Thus $abs(G)<=C$ throughout,
while $abs(G(tau-d))>=4^(-4)/8$ by (3).
Hadamard's three-circles theorem at radii $tau/128,tau-d,tau-d/2$
gives the inner maximum weight
$log((tau-d/2)/(tau-d))/log((tau-d/2)/(tau/128))>=c d/tau$.
Since $abs(W)<=1$, it follows that
$
  max_(abs(z)<=tau/128) abs(F(z)) >= exp(-C tau/lambda). quad (4)
$

#pagebreak()
= From reflection to Taylor coefficients

Put $R=tau^2/128$. The density $f(1-t)$ is holomorphic and bounded
by 32 on $abs(t)<=R$. To verify this, write the longitude average
of the kernel with source height $y$ and observation height $1-t$.
Its argument is
$
  y(1-t)+sqrt(2t-t^2) sqrt(1-y^2) cos phi .
$
Its distance from $y$ is bounded by
$
  R+sqrt(6 R(1-y)) <= 4 R+(1-y)/2 < (cosh tau-y)/2.
$
Thus the continued kernel has modulus
at most $2^(3/2) Phi_tau (y)$. The average is even in the square root,
so extends through zero. Integrating gives the bound by $g_tau (a)<=8$.
Write $f(1-t)=sum_(i>=0)a_i t^i$, so $abs(a_i)R^i<=32$.

== An exact change of basis

For $Q_j (cosh z)=cosh((j+1/2)z)/cosh(z/2)$ the generating series are
$
  sum_(j>=0) Q_j (1-t) q^j = (1-q)/((1-q)^2+2t q), quad
  sum_(j>=0) P_j (1-t) q^j = 1/sqrt((1-q)^2+2t q).
$
Comparing the coefficients of $t^i$ shows that passing from $P_j$
to $Q_j$ multiplies that coefficient by $c_i=4^i/binom(2i,i)$.
The series for $K$ therefore yields
$
  -F(z)/(2 cosh(z/2)) = sum_(i>=0) c_i a_i (1-cosh z)^i
  quad (abs(z)<=tau/128).
$
All interchanges follow by absolute convergence. The coefficients
of $P_j (1-t)$ alternate by the second generating function.
At $abs(t)<=R$ their absolute sum weighted by $abs(t)^i$ is bounded
by $P_j (1+R)$. Summing with $(2j+1)e^(-j tau)$ converges since
$1+R<cosh tau$. For the transformed series use $c_i<=4^i$ and
$abs(1-cosh z)<=tau^2/128^2=R/128$.

By (4) there is an integer $4<=m<=C tau/lambda$ with
$abs(a_i)R^i>=2^(1-m)$ for some $i<=m$. Indeed if all these
coefficients are smaller, the series is bounded by
$2^(1-m) sum_(i>=0)32^(-i)+32 sum_(i>m)32^(-i)$.
Taking $m=ceil(C' tau/lambda)$ with $C'$ sufficiently large gives
a contradiction to (4), since $abs(2 cosh(z/2))<=3$ on this disk.

#pagebreak()
= Completion cancels the area factor

Truncate the Legendre series of $f$ at a sufficiently large order
$K>=D$ to obtain a polynomial $f_K$. Orthogonality preserves
$mu(p)=w(p f_K)$ through $D$. The series converges uniformly both on
the real interval and on the complex disk just used. By Cauchy's
estimate, for sufficiently large $K$, the polynomial
$F_K (t)=f_K (1-R t)$ obeys
$
  norm(f_K)_infinity <=128 quad "on " [-1,1], quad
  abs([t^j]F_K)<=128 dot 8^j, quad
  abs([t^i]F_K)>=2^(-m) quad "for some " i<=m .
$
Here $K$ costs no test degrees. Also $h/R<=2^(-64)$ by our choice of
$lambda$. These are the hypotheses of #raw("scaled_cap_bound") in
#raw("CommonCapScale.lean"). It gives $D sqrt(h)<340m$, and therefore
$D h <= C tau$. The following explains why its constants are uniform.

== The weighted tests

Use the polynomial $H$ from the half-radius argument, $N=2m$, and
$L=H^(10N)$. Let $p$ be the degree-$N$ Taylor truncation of $f_K$ at
one, $A=p L$, and $M$ the largest absolute coefficient of $p(1-t)$
weighted by $h^j$ at order $j$. The Taylor argument in the coordinate
$t/R$ gives $M>=(h/(2R))^m$. With $s=M 2^(-25N)$ it gives $A<=s$ on
the outer support and $abs(A-L f_K)<=s$ on the full interval.

If the tests $H^2 A L$ and $H^2 L$ fit, positive completion and
expansion of the square give
$
  w(H^2 A^2) <= s^2 w(H^2) + w(H^2(A-L f_K)^2) <= 2s^2 h.
$
Indeed $0<=H<=1$ and $32(1-x) H<=h$ imply
$H^2<=2h^2/(h+1-x)^2$, so $w(H^2)<=h$. The same short-interval
estimate as at half radius, retaining $h$ and paying for one extra
factor of $H$, gives $w(H^2 A^2)>2s^2 h$. Thus
$D<N+(20N+2)deg H$. Since $sqrt(h) deg H<=8$, this gives the claim.
Keeping $h$ on both sides removes any lower cutoff on the area.

== All remaining gaps

If $lambda>2^(-36)tau$, enlarge the allowed interval to the cutoff
$1-(2^(-36) tau)^2$. The result just proved gives $D tau<=C$.
The coarse estimate on page two now gives $lambda<=C/D$.
This proves the theorem in all regimes. The angular bound follows
from $1-cos theta>=2 theta^2/pi^2$.

*Verification boundary.* Lean checks the weighted polynomial implication.
The smoothing, reflection, coefficient transfer and selection of $f_K$
above are paper arguments. The fixed-half-radius theorem in
#raw("CommonCapHalf.lean") is independently formalized end to end.
