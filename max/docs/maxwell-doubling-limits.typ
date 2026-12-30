#set document(title: "Many regular Coulomb zeros with quadratic directional growth")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.5pt, lang: "en")
#set par(leading: 0.77em, spacing: 1em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Many regular zeros with quadratic growth

For distinct unit vectors $p_i in RR^3$ and positive charges of total
mass one, put
$
  V(X)=sum_i q_i / norm(X-p_i), quad F=-nabla V.
$
The examples below place arbitrarily many regular equilibria in
one small ball. Every scalar projection of the field satisfies a
quadratic growth bound on all subballs, even after subtracting any
affine function and extending the larger ball to complex space.

*Theorem (paper proof).* There are absolute constants $c,C>0$ and
$0<rho<1/8$ with the following property. Let $m>=2$ be an integer. Prescribe
distinct real numbers $a_1,...,a_m$ with $abs(a_i)<=s<=c m^(-7)$ and signs
$epsilon_i in {-1,1}$. There is a configuration on the unit sphere with
$8m+4$ positive charges for which all $a_i e_3$ are regular zeros of
$F$, with determinant signs $epsilon_i$. Another such configuration
has at most $C m^2$ charges, all equal. Other zeros are allowed.

In both cases $D^2 V$ at each prescribed point is diagonal. Its first
two entries have opposite signs and magnitudes at least $1/8$. The
last entries may be made arbitrarily small in magnitude simultaneously.

For $b in CC^3$ and any complex affine function $L$ on $CC^3$, write
$g=b dot F-L$ with the bilinear dot product. For $K=RR$ or $CC$ let $W_K (X,r)$ be the
supremum of $abs(g)$ on the closed ball about $X$ of radius $r$ in
$K^3$, using the Euclidean norm. For every real $X$ and
$0<r<=R$ with $norm(X)+R<=rho$,
$
 W_RR (X,r) >= c norm(b) r^2, quad
 W_CC (X,R) <= C (R/r)^2 W_RR (X,r). quad (1)
$
The constants are independent of the point separations. The exponent
two is sharp. For $b!=0$, subtract the first-order Taylor polynomial
at the center and let $r$ tend to zero with $R$ fixed.

*Growth along the axis.* We may take $8s<=rho$. In the same examples
the scalar function $z mapsto F_3 (z e_3)$ on the complex line satisfies
$
 max_(abs(z)<=8s) abs(F_3 (z e_3)) >= (7/5)^m max_(abs(z)<=4s) abs(F_3 (z e_3)) > 0.
$
Thus even uniform quadratic growth on ambient balls permits exponential
growth under a single doubling of a disk in the line.

*Conventions.* For a single target near zero one can add a second point and apply the case $m=2$. All equal charges can be rescaled to one if the field in (1)
is normalized by total mass.

#pagebreak()
= Choosing the heights

Use Legendre polynomials $P_j$ with $P_j (1)=1$ and the uniform probability
measure $sigma$ on $[-1,1]$. We use
#link("https://dlmf.nist.gov/18.3")[orthogonality] with
$integral P_j^2 dif sigma=1/(2j+1)$, and $abs(P_j)<=1$ there by the
#link("https://dlmf.nist.gov/18.10.E5")[Laplace integral].
Set $d=2m$. For $u in RR^d$ let
$
 P=sum_(j=1)^d u_j P_j, quad
 N(u)=integral_(-1)^1 abs(P'(t)) dif t, quad B={u | N(u)<=1}.
$
This is a norm since $P$ has mean zero. On $B$, the same fact gives
$norm(P)_infinity<=1$ and hence $abs(u_j)<=2j+1$.

We construct continuous families $mu_u$ of discrete probability
measures on $(-1,1)$, for $u in B$. Write
$M_j (u)=integral P_j dif mu_u$. In both families, for an absolute
$gamma>0$,
$
 u dot M(u) = integral P dif mu_u >= gamma d^(-4)
 quad "when" N(u)=1, quad (2)
$
where the vector $M$ uses degrees $1,...,d$.

The reason for (2) is stability. Any continuous map $G$ from $B$ to $RR^d$
with $u dot G(u)>0$ on the boundary has a zero. Otherwise
$u mapsto -G(u)/N(G(u))$ maps $B$ continuously to its boundary and
has a fixed point by Brouwer. Its dot product with $G$ there is negative.
We will apply this to a small perturbation of $M$ that interpolates
the axial field exactly.

== Positive weights on fixed heights

Take the $d+1$ distinct interior nodes $t_i$ and positive weights $w_i$
of #link("https://dlmf.nist.gov/3.5.v")[Gauss–Legendre quadrature]
for $sigma$, exact through degree $2d+1$. Give $t_i$ mass
$w_i (1+P(t_i)/2)$. These masses are positive and sum to one. Then
$
 integral P dif mu_u=1/2 integral P^2 dif sigma.
$
For $N(u)=1$ the derivative estimate on the next page gives
$integral abs(P) dif sigma >= 1/(2 A d^2)$. Cauchy–Schwarz proves (2).

#pagebreak()
= Equal weights at distinct heights

We first prove the estimate used for both constructions. There is an
absolute $A>=1$ such that for any polynomial $Q$ of degree at most $d$,
$
 integral_(-1)^1 abs(Q') <= A d^2 integral_(-1)^1 abs(Q). quad (3)
$
Put $T(theta)=Q(cos theta)$, using probability measure on the circle.
Cauchy–Schwarz and orthogonality give the following derivative bound
for the Fejér kernel,
$
 K_n=1/n abs(sum_(j=0)^(n-1) e^(i j theta))^2, quad
 norm(K_n')_1 <= 2/n sqrt(n) sqrt(sum_(j=0)^(n-1) j^2)<=2n.
$
The Fourier coefficients of $K_n$ are $max(1-abs(k)/n,0)$.
Thus $T=T ast (2K_(2d)-K_d)$ by convolution and
$norm(T')_1<=10d norm(T)_1$.

Also $norm(T)_infinity<=(2d+1) norm(T)_1$ by bounding each Fourier
coefficient. The arcs within $1/(10d)$ of $0$ and $pi$ therefore hold
at most half the integral of $abs(T)$. Elsewhere $abs(sin theta)>=1/(5pi d)$.
It follows that $norm(T)_1<=10pi d norm(T sin theta)_1$. Changing
variables gives (3) with $A=100pi$, since the two circle integrals of $abs(T')$ and
$abs(T sin theta)$ are the respective interval integrals divided by $pi$.

== Moving one node per interval

Take $n=ceil(40 A d^2)$ equal intervals of length $h=2/n$ and
midpoints $y_i$. Give mass $1/n$ to each height
$
 t_i=y_i+h/4 frac(P'(y_i),abs(P'(y_i))+1/8).
$
The heights are interior and separated by at least $h/2$.
Suppose $N(u)=1$. On each interval the error from the tangent
line at its midpoint is at most $h/2$ times the integral of
$abs(P'')$ there. Subtract the interval average of $P$ from $P(t_i)$ and sum,
using zero mean and $a^2/(abs(a)+1/8)>=abs(a)-1/8$. This gives
$
 sum_i P(t_i) &>= h/4 sum_i (abs(P'(y_i))-1/8)-h integral_(-1)^1 abs(P'')  &>= 3/16 - (5h)/4 integral_(-1)^1 abs(P'') >= 1/8.
$
The second step uses $h sum_i abs(P'(y_i))>=1-h integral abs(P'')$,
and the last uses (3). Thus $u dot M(u) >=1/(8n)$, which gives (2).

#pagebreak()
= Prescribing the axial zeros exactly

Split each height mass equally among four sites at that height on
the unit sphere. Their angles will be chosen on the next page.
Along the third axis the
#link("https://dlmf.nist.gov/18.12.E11")[Legendre generating function]
gives, for $abs(z)<1$,
$
 U(z)=V(z e_3)=sum_(j>=0) M_j z^j, quad
 U'(z)=sum_(k>=0) (k+1) M_(k+1) z^k.
$
For $j>d$ the same moment formula defines $M_j$. We keep $u$ implicit.

Take $D(z)=product_(i=1)^m (z-a_i)^2$ and let $R_k$ be the remainder
of $z^k$ modulo $D$. Use the sum of absolute coefficients as polynomial
norm. If $d s<=1/4$, then
$
 beta=norm(D-z^d) <= (1+s)^d-1 <= 2 d s <= 1/2, quad
 norm(R_k)<=beta^floor(k/d).
$
Indeed $R_k=z^k$ below $d$. For $k>=d$ the relation from $D$
expresses $R_k$ in terms of the previous $d$ remainders with total
absolute coefficient $beta$, proving the estimate by induction.

Replace powers by their remainders in $U'$, obtaining
$
 sum_(j=1)^d j M_j z^(j-1)+E(z), quad
 norm(E) <= d^2 sum_(q>=1) (q+1) beta^q <= 12 d^3 s.
$
Here $abs(M_j)<=1$ and each block of $d$ terms costs at most
$d^2 (q+1)beta^q$. Uniform convergence gives continuous coefficients
in $u$. This polynomial matches $U'$ in value and first derivative
at every $a_i$, by the double factors and termwise differentiation.

Let $J$ be the polynomial of degree below $d$ with $J(a_i)=0$ and
$J'(a_i)=epsilon_i$. The interpolation map is invertible by the same
double factors. Put
$
 G_j (u)=M_j (u)+frac([z^(j-1)](E-lambda J),j), quad 1<=j<=d.
$
Here brackets extract a coefficient. Choose $lambda>0$ arbitrarily small with $lambda norm(J)<=d^3 s$.
Then $abs(u dot (G-M))<=39 d^3 s$ since $abs(u_j)/j<=3$.
For $s<=c m^(-7)$ and small enough absolute $c$, (2) gives a zero
of $G$. There $U'(a_i)=0$, $U''(a_i)=lambda epsilon_i$ and
$abs(M_j)<=13 d^3 s$ through degrees $1,...,d$.

#pagebreak()
= Keeping the transverse derivatives large

For each chosen height $t$ set $w(t)=(1+t)/4$ and take the four
independent sign choices
$
 (plus.minus A_t,plus.minus B_t,t), quad
 A_t^2=(1-t^2)(1+w(t))/2, quad B_t^2=(1-t^2)(1-w(t))/2.
$
Both horizontal coordinates have positive magnitude and distinct
heights give disjoint groups. Reflections make $V(x,y,z)$ even in
$x$ and in $y$. Thus on the axis its gradient is axial and its
Hessian diagonal. The heights already force all prescribed zeros. There are $4(d+1)=8m+4$ sites in the first construction and $4n$ in the second.

== The first three layers

For $X=(x,y,z)$ the single-site terms of degrees one to three are
$
 p dot X, quad (3(p dot X)^2-norm(X)^2)/2, quad
 (5(p dot X)^3-3(p dot X) norm(X)^2)/2.
$
After averaging the four signs, each coefficient is a polynomial
in $t$ of degree at most four. By the moment estimate and $d>=4$,
its average over our heights differs from the uniform average
by $O(d^3 s)$ with absolute constant.

For uniform heights the linear term vanishes. The quadratic and cubic
terms are respectively
$
  1/8 (x^2-y^2), quad 1/8 z(x^2-y^2). quad (4)
$
Indeed the pure axial coefficients vanish by orthogonality. The other
coefficients in each layer sum to zero by harmonicity. Taking half
their difference gives the two factors
$
  3/4 integral (1-t^2)w(t) dif sigma = 1/8, quad
  15/4 integral t(1-t^2)w(t) dif sigma = 1/8.
$

The single-site derivatives through order four are bounded uniformly
on the closed ball of radius $1/2$ by compactness, and total mass is one. By taking
$c$ small, the transverse diagonal entries of $D^2 V$ at every target
are within $1/8$ of $1/4,-1/4$, respectively. Since $D F=-D^2 V$ and
the remaining Hessian entry is $lambda epsilon_i$, this proves regularity
and the prescribed signs. The ratio of the largest singular value of
$D F$ to the smallest can grow without bound at every target.

#pagebreak()
= Growth on every subball

For complex $X$ with $norm(X)<=1/4$ the kernel continues as
$(1-2p dot X+X dot X)^(-1/2)$ since the argument differs from one
by at most $9/16$. Use the branch equal to one at zero. The derivatives
through order four are uniformly bounded there.

Fix $g=b dot F-L$ as on page one. The cubic in (4) contributes
$
  -1/8 (2b_1 x z-2b_2 y z+b_3 (x^2-y^2))
$
to $g$. Its Hessian determines $b$ even over $CC$, using entries
$(1,3),(2,3),(1,1)$. Hence by the coefficient errors on page five and the
uniform derivative bounds, after decreasing $c,rho$ we have
$
  max_(norm(u)=1,u in RR^3) abs(D^2 g(X)[u,u]) >= c_0 norm(b)
$
throughout the real $rho$-ball for an absolute $c_0>0$. Here a symmetric
matrix is determined by its quadratic form on real vectors.

Take a maximizing $u$. Taylor expansion of
$g(X+r u)+g(X-r u)-2g(X)$ has leading term $r^2 D^2 g(X)[u,u]$
and error $O(norm(b) r^3)$. Decrease $rho$ again so this gives the
first inequality in (1). The first difference along each coordinate
now gives
$
  r norm(D g(X)) <= C (W_RR (X,r)+norm(b)r^2) <= C' W_RR (X,r).
$
On the complex ball of radius $R$, Taylor's estimate through first
order bounds the supremum by
$abs(g(X))+R norm(D g(X))+C norm(b)R^2$. This proves (1).

== Where the oscillation occurs

For the ratio $f_eta$ of #raw("maxwell-doubling.typ"), fix $0<eta<=1/16$
and $tau>0$. On the closed $s$-ball the field has norm at most $32s$
by comparison to a prescribed zero. Indeed the single-site derivative
has norm at most $2/(1-s)^3<=16$. Each nearest-site distance is at
least $1/2$, so (1) bounds each unit-direction denominator below by
$c min(eta/2,rho/2)^2$. Thus whenever
$
  32s < tau c min(eta/2,rho/2)^2,
$
the whole ball belongs to one component of $f_eta<tau$.

On the complex line write $F_3 (z e_3)=H(z) product_i (z-a_i)$.
The quotient $H$ is holomorphic through the $m$ simple zeros and
is not identically zero. On $abs(z)=8s$ each factor has magnitude
at least $7s$, and on $abs(z)<=4s$ each has magnitude at most $5s$.
The maximum modulus principle for $H$ gives the claimed line estimate.

A bound depending on the number of sites could still use extra
information about restrictions to curves. These are paper results.
