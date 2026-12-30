#set document(title: ". A quadratic bound for represented two-radius rules")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.73in), numbering: "1")
#set text(size: 10.5pt, lang: "en")
#set par(leading: 0.55em, spacing: 0.85em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

=. A quadratic bound for represented rules

Use probability area $sigma$ on $S^2$, real spherical polynomials $Pi_b$
of degree at most $b$, and their $L^2(sigma)$ norm. Let $mu$ be a nonzero positive Borel
measure on the outer sphere. Let $nu=sum_(i=1)^n w_i delta_(x_i)$ on the
inner angular sphere, with $n>=1$ and $w_i>0$. Include the two physical masses in the measures, so their
sum has mass one. Write $r=e^(-t)$ with $t>0$. On spherical harmonics of
degree $ell$, let $T_r$ act by $r^ell$. Assume
$
  mu(g) + nu(T_r g) = integral g dif sigma quad (g in Pi_(2m)). quad (1)
$
This follows by harmonic extension of each boundary polynomial under
exactness through $2m$ on radii one and $r$. Throughout, $T_r$ acts on
the entire indicated polynomial, including when it is a product.

*Theorem.* Put $q=floor(m/2^17)$. If a nonzero restriction $p in Pi_j$
vanishes on the support of $mu$ and $8j <= q$, then
$
  n > (q+1)^2 / 4 .
$
For any represented rule (1), if $s$ is the rank on $Pi_m$ of
$(f,g) mapsto mu(f g)$, then
$
  n+s > (q+1)^2 / 2 >= (m+1)^2 / 2^35 .
$
If $mu$ is supported on a finite set, its cardinality can
replace $s$. All constants are independent of $t$, both masses, and
separation. The theorem only needs the low-degree range of the proposed
kernel/source lemma. It leaves open its full dependence on $m-j+1$.

== Two witnesses of large average

For any subspace $U subset.eq Pi_q$ let
$D_U(x)=sum_a a(x)^2$ over an area-orthonormal basis of $U$. Completing
the basis gives $0<=D_U<=D_(Pi_q)=(q+1)^2$. The full diagonal is constant
by rotational invariance and has integral equal to the dimension.
The normalized diagonal belongs to $Pi_(2q)$, has integral
$frac(dim U,(q+1)^2)$ and vanishes at every common zero.

Suppose either claimed strict bound fails. Since $n>=1$, we have $q>=1$.
Take $Q$ to be the normalized projection diagonal for the subspace
of $Pi_q$ vanishing at every inner site. Take $F$ to be the normalized
projection diagonal for $U$ below. Both have degree at most $2q$.
Then $integral Q dif sigma >= 1-n/(q+1)^2$. We have two choices for $F$.

- If $8j<=q$ and $n<=(q+1)^2/4$, take $U=p Pi_(q-j)$. Multiplication
  by $p$ is injective since a spherical polynomial vanishing on an open
  patch vanishes everywhere. Thus
  $integral F dif sigma = (q-j+1)^2/(q+1)^2 >= 49/64$.
- If $n+s<=(q+1)^2/2$, take $U$ to be the kernel of the outer form
  restricted to $Pi_q$. Its rank is at most $s$, so
  $integral F dif sigma >= 1-s/(q+1)^2$. Every member of $U$ vanishes
  on the support by continuity and positivity.

In either case $g=F Q$ satisfies $0<=F,Q<=1$, $mu(F f)=0$ for every
polynomial $f$, $nu(g)=0$, and
$integral g dif sigma >= integral (F+Q-1) dif sigma >= 1/2$. The rank
claim uses $q+1>=(m+1)/2^17$. Each outer point contributes at most
one to the rank.

#pagebreak()
== A uniform energy bound from both positive measures

For a measure $eta$ write $eta_ell$ for its degree-$ell$ moment density,
the unique spherical harmonic representing integration on that layer.
Use $eta_(<=b)$ for the sum through degree $b$. By (1),
$mu_ell = -r^ell nu_ell$ for $1<=ell<=2m$.

Let $M=(m+1)^2$ and $D(x,y)=sum_a a(x) a(y)$ for an area-orthonormal
basis of $Pi_m$. Let $B$ have kernel $D(x,y)^2/M$ relative to area.
It is nonnegative pointwise, integrates to one in each variable and
preserves each harmonic layer. Indeed the kernel is rotation invariant,
so $B$ commutes with all rotation generators and their sum of squares,
the spherical Laplacian. Its range lies in $Pi_(2m)$.

For every real spherical polynomial $f$,
$
  ⟨ f,B f ⟩ = 1/M sum_(a,b) ⟨ f a,b ⟩^2 >= 0 .
$
For $f in Pi_ell$, $ell<=m$, choose a basis beginning with a basis of
$Pi_(m-ell)$ and retain just these $a$. Since $f a in Pi_m$, summing over
$b$ gives $norm(f a)_2^2$. Summing over the retained $a$ gives the bound
$
  ⟨ f,B f ⟩ >= (m-ell+1)^2/M norm(f)_2^2 .
$
Integrating the nonnegative kernel against $mu times nu$, using layer
preservation and the moment identities, gives
$
  0 <= mu(1) nu(1) - sum_(ell=1)^(2m) r^ell ⟨ nu_ell,B nu_ell ⟩ .
$
It follows that
$
  sum_(1<=ell<=(2m)/3) r^ell norm(nu_ell)_2^2 <= 9 . quad (2)
$
The section on positive semidefinite residuals derives (2) from positivity on squares.

== Smallness after multiplication

Set $L=floor(m/2)$, $d=2q$, $b=4q$. In particular
$L>=2^16 q$, $L+d<=(2m)/3$ and $b+1/2 <= L/8192$.
Let $h=mu_(<=L)$ and $v=mu_(<=L+d)-h$.
Equation (2) gives
$
  norm(h)_2 <= sqrt(1+9)<4, quad norm(v)_2 <= 3 e^(-(t L)/2) .
$
Since $F h in Pi_(L+d)$ vanishes on the outer support,
$
  norm(F h)_2^2 <= integral F h^2 dif sigma
  = -⟨ v,F h ⟩ <= norm(v)_2 norm(F h)_2 .
$
Thus $norm(F h)_2 <= 3 e^(-(t L)/2)$. This bound only concerns the product.
The next step transfers it to derivatives of $h$ multiplied by the same
$F$, without dividing by a polynomial near its zeros.

#pagebreak()
== A weighted derivative estimate

Let $X_1,X_2,X_3$ be infinitesimal rotations about the coordinate axes,
in radians, and $X_0=I/2$. The spherical Laplacian is
$Delta=sum_(i=1)^3 X_i^2$, as follows by expanding the rotations
$x_i partial_j - x_j partial_i$ for cyclic coordinate pairs. On $Pi_N$,
$N>=1$, all four operators have $L^2$ norm at most $N$. Indeed each
rotation orbit is a trigonometric polynomial of degree at most $N$.
The squared derivative norm integrated over its angle is bounded by
$N^2$ times the squared function norm by Fourier orthogonality.
Integrate over $x$ and use rotational invariance.

For every word $X_(i_1) dots X_(i_a)$ of length $a>=1$ we claim
$
  norm(F X_(i_1) dots X_(i_a) h)_2
  <= 4 ((100 a)/t)^a e^(-(t L)/8) . quad (3)
$
For complex $z=(z_1,dots,z_a)$ write
$U_z=e^(z_1 X_(i_1)) dots e^(z_a X_(i_a))$, with the order fixed.
For $f in Pi_N$ and $rho>0$ let
$S_f(x)=max_(abs(z_i)<=2rho) abs((U_z f)(x))$.
The power series, triangle inequality and operator bound give
$
  norm(S_f)_2 <= sum_(k_1,dots,k_a>=0)
    ((2 rho N)^(k_1+ dots +k_a))/(k_1! dots k_a!) norm(f)_2
    = e^(2 a rho N) norm(f)_2 .
$
This use of the series is valid in the finite-dimensional polynomial
space, with absolute uniform convergence on every compact polydisc.

Fix $x$ and $abs(z_i)<=rho$. As functions of the complex variable $w$
put $H(w)=(U_(w z) h)(x)$ and $A(w)=(U_(w z)' F)(x)$, where the prime
means omitting every scalar generator $X_0$. Then
$A(0)=F(x)$ and $A(w) H(w)=(U_(w z)(F h))(x)$. The identity follows
first for real rotation parameters by composition with rotations and
then for complex parameters by analytic continuation. The scalar
exponentials occur exactly once.

On the circle $abs(w)=2$ the Poisson density for evaluation at one
relative to angular probability is $3/abs(w-1)^2 >= 1/3$. With bars
denoting circle averages, subharmonicity of log modulus gives
$
  log abs(H(1)) <= 1/3 overline(log abs(H)) + 2/3 log S_h(x)
  <= 1/3 (log S_(F h)(x) - log abs(F(x))) + 2/3 log S_h(x).
$
The second step uses Jensen at zero for $A$. Zeros on the circle are
harmless by using radii increasing to two that avoid the zeros, with
lower density bound $(R-1)/(R+1)$ at radius $R$. If $F(x)=0$ or $H$
vanishes identically the next inequality holds directly. Since
$0<=F(x)<=1$, we have
$
  abs(F(x) H(1)) <= S_(F h)(x)^(1/3) S_h(x)^(2/3) .
$
Cauchy's coefficient estimate in the polydisc of radius $rho$ now
bounds the left side of (3) by
$rho^(-a) norm(S_(F h))_2^(1/3) norm(S_h)_2^(2/3)$, by Hölder. The mixed
coefficient of $z_1 dots z_a$ is exactly the ordered word.
Set $rho=t/(100a)$. The bound is at most
$4 rho^(-a) exp(2a rho (L+d)-(t L)/6)$, proving (3) since $d<=L/8$.

#pagebreak()
== Reflection and summation

The inverse $T_(1/r)$ on polynomials multiplies degree $ell$ by
$e^(t ell)$. Define $W=T_(1/r)+r T_r$ and $P=1/4-Delta$. As
$P$ has eigenvalue $(ell+1/2)^2$, the multiplier of $W$ is
$2e^(-t/2) cosh(t(ell+1/2))$. Apply (1) to $T_(1/r)g$. We get
$mu(T_(1/r)g)=integral g dif sigma$ because $nu(g)=0$.
The maximum principle for the harmonic extension gives $T_r g>=0$, so
$
  mu(W g) >= integral g dif sigma >= 1/2 . quad (4)
$
This argument imposes no sign assumption on the inverse operator.

Write $g=sum_(ell=0)^b g_ell$ in harmonic layers. Put
$c_ell=mu(g_ell)=⟨ h,g_ell ⟩$ and $x_ell=t(ell+1/2)$.
The sum of the $c_ell$ is zero since $mu(F Q)=0$.
Changing each layer's sign preserves the norm of $g$, so Cauchy-Schwarz
gives $sum_ell abs(c_ell) <= norm(h)_2 norm(g)_2 <= 4$.
For every $k>=1$ we claim
$
  abs(sum_ell c_ell x_ell^(2k))/(2k)! <= 4 dot 256^(-k). quad (5)
$

*High orders.* If $256 k>=t L$, then $x_ell <= (t L)/8192 <= k/32$.
Using $u^u/u! <= e^u <= 3^u$ at $u=2k$ gives
$x_ell^(2k)/(2k)! <= (3/64)^(2k) <= 256^(-k)$.
Apply the absolute sum bound.

*Low orders.* If $256 k<=t L$, the numerator on the left of (5) is
$t^(2k) abs(⟨ P^k h,F Q ⟩)$ by self-adjointness.
Expand $P^k=(X_0^2-X_1^2-X_2^2-X_3^2)^k$ into $4^k$ ordered words.
For each word of length $a=2k$, apply (3) to its action on $h$ with
weight $F$, then pair against $Q$ of norm at most one.
The resulting bound after division by $(2k)!$ is
$
  4 dot 4^k (100 dot 2k)^(2k)/(2k)! e^(-(t L)/8)
  <= 4 (4 dot 300^2 dot 2^(-32))^k <= 4 dot 256^(-k).
$
Here $e>2$ and $(t L)/8>=32k$. The argument uses no commutation
of distinct rotations.

The constant term cancels. Summing (5) over positive orders gives
$abs(sum_ell c_ell cosh(x_ell))<=4/255$. Thus $abs(mu(W g))<=8/255$,
contradicting (4). This proves both bounds for every $0<r<1$.

#pagebreak()
== Extension to positive semidefinite residuals

*Theorem.* Both strict bounds still hold if $mu$ is a real linear
functional on $Pi_(2m)$ with $mu(1)>0$, $mu(a^2)>=0$ for $a in Pi_m$,
and (1) holds with the same positive atomic $nu$. For the first bound
replace the support condition by $mu(p^2)=0$. Keep $s$ as the rank of
the degree-$m$ form. No representing measure is assumed.

*Kernel.* Cauchy-Schwarz for the positive semidefinite form shows that
$mu(a^2)=0$ implies $mu(a c)=0$ for every $c in Pi_m$ if $a in Pi_m$.
When $deg a<m$ the sphere equation gives
$
  0=mu(a^2)=sum_(i=1)^3 mu((x_i a)^2).
$
Every term vanishes by positivity. Iterating and taking linear combinations
in the kernel gives $mu(a^2)=0$ on $U=p Pi_(q-j)$. For the rank argument
the same conclusion is immediate by the definition of $U$. In both
cases, for each basis element $a$ of $U$ the product $a h$ has degree
at most $q+L<=m$, so $mu(a (a h))=0$. Summing gives $mu(F h)=0$,
the only such identity needed in the product estimate. The constant term
also needs $mu(F Q)=0$, which follows from $3q<=m$ in place of
$q+L<=m$.

*Energy.* For each fixed $y$, the function $D(⋅,y)^2$ is a square of
a degree-$m$ polynomial. Apply $mu$ in the first variable then integrate
against $nu$. This gives the same nonnegative quantity used in (2).
Layer densities here represent the action of the functional on the
individual finite-dimensional layers. All energy estimates remain valid.

*Reflection.* We do not assume $mu(T_r g)>=0$. Write $alpha=mu(1)$
and $I=integral g dif sigma$. In the energy argument the factor
$(m-ell+1)^2/M$ is at least $4/9$ when $ell<=b<=m/3$. Thus
$
  sum_(ell=1)^b norm(mu_ell)_2^2
  <= sum_(ell=1)^b r^ell norm(nu_ell)_2^2
  <= 9/4 alpha (1-alpha) <= 9/16.
$
As $0<=g<=1$, $norm(g-I)_2^2<=I(1-I)<=1/4$. By contraction on each
layer and Cauchy-Schwarz, $mu(T_r g)>=alpha I-3/8$. Therefore the
replacement for (4) is
$
  mu(W g) = I + r mu(T_r g) >= 1/2-3/8=1/8 > 8/255 .
$
This still contradicts the series estimate. In notation, take
$mu$ to be the residual functional divided by $lambda$ and $nu$ the
inner probability divided by $lambda$ for $lambda>1$. The same bound
on $n+s$ follows. This argument neither extracts outer atoms nor assumes
that a general positive semidefinite moment functional has them.

#pagebreak()
== A radius-dependent bound for every kernel degree

Return to the represented case and let $j<=m$. Use the normalized
projection diagonal $F=D_(p Pi_(m-j))/(m+1)^2$ of degree at most $2m$.
It is bounded by one and vanishes on the outer support. Thus (1) implies
$
  (m-j+1)^2/(m+1)^2 = nu(T_r F) <= nu(1).
$
Write $K_m(r)=sum_(ell=0)^m (2ell+1)r^(2ell)$. At the inner node
$x_i$ choose the area reproducing kernel of each harmonic layer centered
at $x_i$, multiply by $r^ell$ and sum to get $f in Pi_m$.
Each layer kernel has both squared norm and value at its center equal
to $2ell+1$, by the difference of consecutive full diagonals.
Orthogonality and radial extension give
$norm(f)_2^2=(T_r f)(x_i)=K_m(r)$.
Positivity and preservation of constants give Jensen's inequality, so
$
  w_i K_m(r)^2 <= w_i (T_r (f^2))(x_i) <= K_m(r).
$
Summing gives $nu(1) K_m(r)<=n$. The projection onto the outer kernel
also yields $1-s/(m+1)^2<=nu(1)$. Since $K_m(r)>=r^(2a)(a+1)^2$ for
any integer $0<=a<=m$, the first mass estimate gives
$
  (m-j+1)^2 r^(2a) (a+1)^2 <= n (m+1)^2 .
$
Take $D=max(1,4(m+1)(1-r))$ and $a=ceil((m+1)/D)-1$. Then
$a<=m$, $(a+1) D >= m+1$ and Bernoulli gives
$r^(2a)>=1-2a(1-r)>=1/2$. Consequently
$
  (m-j+1)^2 <= 2 n D^2 .
$
Coincident directions can first be merged. When $4(m+1)(1-r)<=1$
this yields the desired dependence on $m-j+1$ with constant $1/2$.
Outside this region the loss grows. The first theorem avoids the
loss for low-degree annihilators.

== Verification scope

For finite supports, `sphere_estimates` in `KernelSphereCount` supplies the two
estimates used by `KernelCount`. In Lean these theorems live in the
`RepresentedKernel` namespace. The operator version takes `Radial T r m`
and the multiplier law through $2m$. The latter range is needed when
pairing the squared projection kernel against both rules. Coincident
directions are merged and zero weights removed before counting. The
rank bound already uses the outer evaluation rank at degree $q$.

`KernelSphereEnergy` proves (2) and the product estimate. To see why
the squared kernel preserves layers, reflect the sphere to exchange the
centers in its convolution with any lower projection. The two symmetric
kernels then commute. For (3), `KernelRotationCasimir` gives the simpler
operator bound $sqrt(N(N+1))<=N+1$. The product and the unweighted
factor therefore have growth rates $N=L+d+1$ and $B=L+1$. Whenever a
positive low order occurs, $L>=1$ and $d+3<=3L$. Hence $N+2B<=6L$,
so the exponent in the cubed estimate is at most
$ t (N+2B)/50 - t L/2 <= -3 t L/8. $
`KernelEnvelope` bounds the series pointwise and in area norm.
`KernelSphereWord` recovers the ordered derivative by reversing the
word for the action on evaluations. This proves (3) with the stated
constants, including for mixed, noncommuting rotations.

For finite rules, `KernelTwoRadius` starts
with the two moment equations (normalization and harmonic balance)
and positive inner mass. The layer projections construct the extension.
A minimum argument in radius and angle proves positivity, using the
same rotation identity as the norm estimate. The kernel of the weighted
outer Gram form consists exactly of restrictions vanishing at the active
outer sites. With $s_q$ the degree-$q$ Gram rank,
`TwoRadius.rank_bound_at_cutoff` gives $n+s_q>(q+1)^2/2$.
Monotonicity and $q+1>=(m+1)/2^17$ then give
$n+s>(m+1)^2/2^35$ in `TwoRadius.rank_bound`.
Neither theorem assumes an analytic estimate.

The general Borel and square-positive extensions remain outside this
finite-rule formalization. The conjecture $n+s>=(m+1)^2$ and the
radius-uniform kernel estimate at arbitrary $j$ remain open.

#pagebreak()
== Complementary zeros in finite rules

Allow $0<r<=1$ and either mass to vanish. A complementary pair consists
of nonzero restrictions $p in Pi_j$ and $q in Pi_d$ vanishing on the
active outer and inner directions respectively, with $j+d<=m$.
Their product is a nonzero restriction vanishing on both supports.
The converse can fail. At $m=3$ the axes and normalized edge directions
admit a common cubic $x y z$, yet both supports span affinely.

*Near a common radius.* Suppose $f in Pi_m$ vanishes on both supports.
Write $f^2=sum_ell g_ell$ in harmonic layers and $E=sigma(f^2)$.
Balance and both zeros give
$
 E + r mu(T_r (f^2)) = 2 e^(-t/2)
 sum_ell mu(g_ell) cosh(t(ell+1/2)).
$
The constant term vanishes. The quadratic coefficient is nonpositive
because $(1/4-Delta_(S^2))f^2<=0$ at every outer zero. By (1),
$abs(mu(a b))<=norm(a)_2 norm(b)_2$ on $Pi_m$. Moving a rotation to
the product costs at most $2(m+1)$ by the product rule. Expanding
the $k$th power of $1/4-Delta_(S^2)$ as $4^k$ words of length $2k$
(including the scalar generator $1/2$) gives
$
 abs(sum_ell mu(g_ell) (ell+1/2)^(2k)) <= (4(m+1))^(2k) E.
$
With $z=4(m+1)t<=7/4$, `KernelCoshTail` gives
$cosh z-1-z^2/2<1/2$. Positivity now forces $E=0$.
Thus `KernelComplement` proves $n+s>=(m+1)^2$ and excludes every
complementary pair in this range. The latter implies $n>=(m-j+1)^2$
for any such outer $p$, by injectivity of inner sampling on $Pi_(m-j)$.

*Inner planes at any radius.* Take $j+1<=m$ and suppose the inner
directions lie on $a=c$ for a nonzero linear form $a$. Put
$R=r^2$, $H=r c$, $b=2H/(1+R)$ and $F=(a-b)p^2$.
Write $a F_ell=u_ell+d_ell$ in layers $ell+1$ and $ell-1$, with $d_0=0$.
Let $U,D$ be the sums of their outer integrals, and $A,B,N$ the
sums weighted by $ell$ for $u_ell,d_ell,F_ell$ respectively.
Put $I=sigma(F)$ and $S=sigma(a F)$. Balance applied to the inner
identity $u_ell+d_ell=c F_ell$, summed with weights one and $ell$, gives
$
 U+R D=R S-H I, quad A+R B-H N=R S .
$
At each outer zero, $F$ and its first derivatives vanish. Thus
$U+D=0$, and commuting the spherical Laplacian past $a$ gives
$A+U-B=0$. The harmonic extension of $(a-b)F$ is nonnegative and
vanishes there. Its outward slope gives $A+U+B-D-b N<=0$.
The choice of $b$ eliminates $N$, yielding
$
 R(5-R)(1+R) sigma(((a-b)p)^2) <= 3H(1-R)^2 sigma((a-b)p^2).
$
The left side is positive, so $c sigma(a p^2)>0$.
This excludes every great circle. If $p$ also vanishes at the
antipodes of the outer support, reflection reverses the bias, excluding
all affine planes. `KernelAffineSupport` then gives $n>=4$. The same
conclusion follows when $2j+1<=m$ by using $p(x)p(-x)$.
For a general offset the bias has no a priori sign.

#pagebreak()
== An offset inner latitude excludes zonal outer zeros

Take $0<r<1$ and both masses positive. Suppose every active inner
direction has height $c$ along the same unit axis, with $0<c<1$.
With balance through $2j+2$, there are at least $j+1$ distinct active
outer heights. In fact, any polynomial in height of degree at most $j$
vanishing there is zero. No longitude condition enters the proof.

*Concrete profile.* For $t in [-1,1]$ write
$
  s=c t+sqrt(1-c^2)sqrt(1-t^2)cos phi, quad
  K_r(s)=frac(1-r^2,(1+r^2-2r s)^(3/2)).
$
Let $M_c f(t)$ be the mean of $f(s)$ over one turn and $B=M_c K_r$.
The denominator before taking its power is at least $(1-r)^2$.
Differentiating under the integral on compact interior intervals and
integrating an angular derivative over a full turn give the companion
equations of `KernelCircleShape`. The earlier sign argument in
`KernelLatitudeShape` now gives interval strict superlevels for $B$.

*Moving the average.* For a height harmonic $p$ of degree $n$, rotating
its pole and averaging preserves orthogonality to every lower degree.
The average is a polynomial of degree at most $n$. Cancelling its top
coefficient against $p$ shows $M_c p=k p$ with $k p(1)=p(c)$.
Distinct layers are orthogonal on $[-1,1]$ because normalized area
integrates height polynomials against $dif t/2$. Thus $M_c$ is
self-adjoint on polynomials. Its uniform norm is at most one, so
polynomial approximation extends the pairing identity to $K_r$.

On the axis the equation $((1-t^2)p')'=-n(n+1)p$ and integration by
parts give the moment recurrence in `KernelLegendrePoissonRecurrence`.
Consequently
$
 integral_(-1)^1 p(t) B(t) dif t
 = k integral_(-1)^1 p(t) K_r(t) dif t
 = 2r^n p(c).
$
The constant case gives mass two. Neither step divides by $p(1)$.

*The degree margin.* Write $beta=nu(1)$. The outer height moments agree
with $W(t) dif t/2$ for $W=1-beta B$ through the cutoff. If $W$ is
negative on an interval with ends $a,b$, put $h=(t-a)(t-b)$. Otherwise
put $h=1$. Then $h W>=0$ and positive outer mass ensures a nonzero
interval of density. For nonzero $q$ of degree at most $j$, the integral
of $q^2 h W$ is strictly positive. Vanishing at all outer sites would
make it zero. `KernelLatitudeConcrete` proves this directly from
`TwoRadius` and the geometric and mass hypotheses.

#pagebreak()
== Detecting a family of singular cubics at every radius

Let $f_c=x y (z-c)$ on the unit sphere, with $abs(c)<=1/4$. Assume
harmonic balance through degree six and $0<r<=1$. If $f_c$ vanishes
at every active outer direction, some active inner direction has a
nonzero first jet of $f_c$. This conclusion concerns the individual
cubic. It leaves injectivity on an arbitrary outer kernel open.

*Two layers suffice.* Suppose $g,h$ are harmonics of positive degrees
$d<=e$ within the cutoff. Assume $g+h>=b>0$ on the outer zeros and
on the inner singular zeros, with $g>=0$ on the latter. Then there
$ T_r (g+h)=r^d ((1-r^(e-d))g+r^(e-d)(g+h))>=r^e b. $
If every inner jet vanished, summing over the two shells would give
at least $r^e b$ by mass normalization. Balance gives zero.
This is the obstruction in `KernelTwoLayer`.

*The certificate.* Write $P_i$ for the Legendre polynomials normalized
at one and put $t=z^2$, $p=8x^2 y^2$, $R=(1-t)^2-p$. Take
$
  g=3 P_4(z)+R, quad h=-2 P_6(z)+2(11t-1)R.
$
The rotation Laplacian has eigenvalues $-20$ and $-42$ on these
restrictions, respectively. `KernelJetsCubicLayers` checks both
identities and the degree bounds. The choice of coefficients gives
$
  g+h=frac(6-3t+60t^2-55t^3,8) - (22t-1)p .
$
On the meridians $p=0$. On the latitude $t<=1/16$ and
$0<=p<=2(1-t)^2$. The first term is at least $(6-3t)/8$.
The subtracted term can be positive only if $1/22<t<=1/16$, in
which case the difference is at least
$
 frac(6-3/16,8) - 3/8 dot 2 (21/22)^2 > 1/32.
$
Thus $b=1/32$ works on every zero. A singular zero lies at a pole
or on the latitude with $x y=0$. At a pole $g=3$ and at each latitude
crossing $g=(113t^2-106t+17)/8>=1$. This proves the claim in
`Cubic.band_detection`. Both the vanishing premise and the detecting
witness ignore zero weights.

*Why use an unrestricted test?* At $c=1/4$, $r=1/2$, the two pole
weights $2264/17515$ and $14104/17515$ match all the products
$f_c q$ for $q in Pi_3$ rational certificate. They force
$mu(z^2)=-227/1695$, so no positive outer measure completes those
data. At that particular offset and radius the lower degree test
$1+3z^2+120x y f_c$ also works for every distribution on the singular
locus. Its mean is zero, its outer value is at least one, and its three
distinct inner values are $127/56$, $3/56$ and $491/1792$.
See `Cubic.active_detection` in `KernelJetsCubicSeparator`.

#pagebreak()
== Two meridians with an arbitrary additional factor

Let $f=x y F$ with $F$ any spherical polynomial whose sphere zeros all
satisfy $t=z^2<=1/10$. If $f$ vanishes at every active outer site,
then some active inner site has nonzero first jet of $f$. As before,
$0<r<=1$ and balance through six suffice. The degree budget pays for
the two tests, independently of the degree of $F$.

*Repeated zeros change the sign test.* Take $F=(3z-x)^k$. Its zeros
satisfy $10z^2+y^2=1$ for $k>=1$. At $k=2$ the whole tilted circle is
singular. At $(3/4,sqrt(6)/4,1/4)$ the preceding cubic certificate has
$
 H_4+H_6=3977/32768, quad 2^(-4) H_4+2^(-6) H_6=-28999/2097152.
$
This outer sign is local. At $(3 sqrt(2)/5,sqrt(5)/5,sqrt(2)/5)$
on the tilted circle the sum is $-347/3125$.

For a global outer bound, instead square the latitude factor in
$x y (z-1/4)$. The zero set stays fixed, so the old sum is at least
$1/32$ everywhere on it. The first point above now has zero jet too,
with the same negative half-radius value. `KernelJetsTilted` checks
both examples. Outer positivity alone cannot certify the inner sign.

*Replace the pair.* Keep $R=(1-t)^2-8x^2 y^2$ and use
$ g=19 P_4(z), quad h=7(11t-1)R. $
The second test is $7H_6/2+7 P_6(z)$, a pure sixth layer.
On either meridian, $8(g+h)=1+t Q(t)$ where
$
 Q(t)=616t^2-623t+158, quad 352 Q(t)=7(176t-89)^2+169.
$
When $11t<=1$ the meridian minimizes the sum at that height.
Throughout the strip $g>=133/160$. If $11t>1$ there, then $h>=-7/10$
since $abs(R)<=(1-t)^2<=1$. Thus $g+h>=1/8$ at every outer zero.
Outside the strip $F$ is nonzero. Differentiating $x y F$ in the
missing coordinate at a meridian zero forces the other horizontal
coordinate to vanish if the jet is zero. Only the poles remain,
where $g=19$. This proves `Meridian.detection` even for multiple zeros.

*An obstruction for all pairs in these degrees.* The single quartic
$x y (z^2-1/9)$ prevents any strictly positive outer separator in layers
four and six. Take uniform averages over independent sign flips and
exchange of $x,y$, with the indicated relative masses.
#table(columns: (1.5fr, 1fr, 1.5fr, 1fr), inset: 4pt, stroke: 0.35pt,
  [*Squared coordinates*], [*Mass*], [*Squared coordinates*], [*Mass*],
  [$(1,0,0)$], [1024], [$(0,0,1)$], [70],
  [$(8/15,0,7/15)$], [1125], [$(4/9,4/9,1/9)$], [1701],
)
For every unit $u$ the resulting measure integrates $P_4(x dot u)$ and
$P_6(x dot u)$ to zero, with $x$ now denoting the full point.
`KernelJetsOrbit` verifies the expansions exactly. The layer kernels
are $9P_4$ and $13P_6$ by their area norms and pole values. Pairing
with any harmonic in the corresponding layer gives zero orbit mean.
Hence some zero has $g+h<=0$ even for nonsymmetric tests. This proves
`Meridian.no_four_six`. The normalized orbit has mean $z^2=1/5$,
so it fails the degree-two area moment. The following argument determines
the sharp strip width for these two layers.

#pagebreak()
== Sharp separation in degrees four and six

Use $t=z^2$ and write $s$ for the largest allowed squared height of the
extra zeros. A strip certificate requires $g+h>=b>0$ on the meridians
and $t<=s$, together with $g>=0$ on the strip and at the poles.
For $s>=0$ such a pair of degrees four and six exists exactly when
$s<alpha$, where
$
  Delta(s)=105s^4-56s^3-10s^2-8s+1, quad Delta(alpha)=0,
  quad 0.10479809 <= alpha <= 0.10479810.
$
The polynomial strictly decreases on $[0,1/9]$. Thus on this interval
even rational inputs arbitrarily close to the cutoff can be decided by
the sign of $Delta(s)$. Equality fails.

*Why four coefficients suffice.* Sum an arbitrary pair over the 16
sign changes and horizontal exchanges, with repetitions. This preserves
strict positivity on each orbit. Expanding the reproducing kernels gives
$
  g=A P_4(z)+B R, quad h=C P_6(z)+D(11t-1)R.
$
The horizontal variable $R$ ranges from $-(1-t)^2$ on the diagonals
to $(1-t)^2$ on the meridians. The sum is affine in $R$, so its two
endpoint values $N(t),M(t)$ control the entire circle.

*The obstruction.* The meridian value $M$ is a cubic. On its monomials
$1,t,t^2,t^3$, the functional $-4N(s)$ has values
$
  w_0 &= 105s^3-210s^2+105s-4, & w_1 &= 84s^3-175s^2+94s-7, \
  w_2 &= 63s^3-136s^2+75s-6, & w_3 &= 46s^3-105s^2+60s-5.
$
They satisfy $w_1 w_3-w_2^2=-(1-s)^2 Delta(s)$.
For $alpha<=s<=1/9$ let $v=(w_2-w_3)/(w_1-w_2)$, strictly between
zero and one. Cubic interpolation gives
$
 -4N(s) = (w_0-w_1-frac(w_1-w_2,v))M(0)
   + frac(w_1-w_2,v(1-v)) M(v) + frac(w_2-v w_1,1-v) M(1).
$
The first two coefficients are positive. The last has the sign of the
determinant, vanishing at $alpha$. Hence even the single zero set
$x y(z^2-s)=0$ precludes strict outer positivity in this interval.

*The matching construction.* At $alpha$ put $u=w_2/w_1$, about
$0.427719$. For $0<=s<alpha$ use $epsilon=(alpha-s)/128$ and prescribe
$M(t)=t(t-u)^2+epsilon$. Inverting the four coefficients gives the
pair in `KernelJetsContact`. At zero perturbation the diagonal value
vanishes at $alpha$ and is at least $alpha-t$ for $0<=t<=alpha$.
The perturbation changes that value by $-frac(epsilon w_0(t),4)>=-2epsilon$.
Thus the sum is at least $epsilon$ everywhere required. The leading
quartic stays nonnegative on the strip and at the poles.
`Meridian.sharp_threshold` proves both directions. The upper bound
leaves first-jet detection at the degree-six cutoff open beyond the threshold.

#pagebreak()
== What changes at degree eight?

*The original orbit.* Keep both meridians in the zero set. The two
latitudes alone at $t=1/9$ would already give $P_4(z)=1/81$ and
$P_6(z)=47/243$, both positive. The orbit which obstructs their layers
on the union has a nonzero eighth zonal moment. In normalized units,
$
 frac(1024 P_8(0)+1125 P_8(sqrt(7/15))+70 P_8(1)+1701 P_8(1/3),3920)
 = 13/210 .
$
Write $L=(65t^2-26t+1)R$ and $J=2R^2-(1-t)^4$. Along with $P_8(z)$,
these are the three terms surviving the symmetry reduction of an octic.
`KernelJetsOctic` derives them from horizontal axes and diagonals.
In Lean `P₈` takes squared height.

*Two layers for a band away from the equator.* On the meridians and
$1/10<=t<=1/9$, take
$ g=10P_6(z), quad h=-5P_8(z)+4L+2J. $
On a meridian, subtracting $7/32$ leaves a polynomial with nonnegative
coefficients in $t,1-t$. In the band, completing the square in $R$
gives $(2R+65t^2-26t+1)^2$ plus a remainder decreasing in $1/9-t$.
The remainder exceeds $7/32$ even at $t=1/10$. The leading layer is
at least one throughout the band and at the poles. Hence any positive
measure on this union annihilating $P_6(z)$ has mean of $h$ at least
$7/32$. `Meridian.latitude_detection` covers repeated factors throughout
the band. For $x y(z^2-1/9)$, degrees two and eight fail together, as
do four and eight. Merely increasing the higher degree can fail.

*Two layers for a whole strip.* For $s>=0$, some pair of positive degrees
through ten works exactly when $s<alpha$. Degrees four and six cover
the entire feasible range. Degrees two and six fail on the meridians alone.
Antipodal averaging eliminates odd summands. Positive orbit sums rule
out the remaining even pairs at and above $alpha$.
For example, to annihilate layers six and eight use these six orbits.
Here $x^2=(1-t)q$ and $y^2=(1-t)(1-q)$ before sign changes and exchange.
#table(columns: (1fr, 1fr, 1.3fr, 1fr, 1fr, 1.3fr), inset: 3pt, stroke: 0.35pt,
  [$t$], [$q$], [*Mass*], [$t$], [$q$], [*Mass*],
  [0], [1], [33600], [0], [$1/2$], [9504],
  [1], [1], [3113], [0], [$1/4$], [19968],
  [$1/5$], [1], [19125], [$1/10$], [$1/6$], [64000],
)
The two equatorial orbits off the meridians explain why this witness
does not obstruct the previous band.

== What can a higher degree change?

Suppose $s>=alpha$. For any leading degree $d>=6$, project the layer
onto functions of height. Its projection $p$ is a polynomial satisfying
$ ((1-z^2)p')' + d(d+1)p = 0 . $
Test against $w=(4-41z^2)^2$ between its two double roots. Both boundary
terms vanish. On this interval $p>=0$, while
$ ((1-z^2)w')' + 42 w = 16 + 8364 z^2 + 36982 z^4 > 0 . $
Thus $p$ vanishes identically. The sign on the open belt now forces
pointwise vanishing there. Restricting to great circles gives vanishing on
the sphere. This leaves a single layer, which cannot be strictly positive
on the required set. The same single-layer argument handles an odd
summand or a quadratic leading term whose orbit sum vanishes.

For the quartic, sum both layers over the sixteen signed horizontal
permutations. The pole coefficient must be positive, since otherwise the
equator forces the whole averaged quartic to vanish. Scale to
$P_4(z)+B R$. At $t=alpha$ the two extreme longitudes give
$ abs(B) <= (35alpha^2-30alpha+3)/(8(1-alpha)^2) < 19/500 . $
The upper degree ten already fails on the meridians and the equator. Five positive
orbit masses sum to $205135095$, give zero mean for every tenth-degree
harmonic and for $R$, and have $P_4$ mean $-1724472/13675673$.
`Meridian.pair_through_ten_iff` gives the sharp criterion even if the
two degrees coincide. `Meridian.StripPair.degrees` leaves only a quartic
followed by an even degree at least twelve.

== A fixed cap for every even degree from 112

For upper degree $n$ put $lambda=n(n+1)$ and $epsilon=(-1)^(n/2)$.
Take angle $theta$ about the first axis on the circle with first
coordinate $x$. Write $P=P_n$ with $P(1)=1$ and
$Q(x)=(1-x^2)^2 P^((4))(x)/(lambda(lambda-6))$.
The superscript denotes four derivatives. For an arbitrary upper layer
$h$ its mean and its mean against $cos(4theta)$ are $A P(x)$ and
$C Q(x)$ with fixed real $A,C$. Indeed, the mode of order $m=0,4$
has a factor $(1-x^2)^(m/2)$. After division in the polynomial identity,
the remaining height polynomial is orthogonal to every degree below
$n-m$ with weight $(1-x^2)^m$. Integration by parts gives the same
orthogonality for $P^((m))$. The resulting identities include the poles.

*Tune the weight.* Set $x=1-c/lambda$. Choose $c=10$ for $epsilon=1$
and $c=85/4$ otherwise. In both cases $13/50 < q=-epsilon P(x) <= Q(x)$.
Thus $1+epsilon q cos(4theta)/Q(x)$ is a nonnegative density of mean one.
The circle has $z^2<=1-x^2<1/10$. On the meridian $x=0$, use the weight
$(1-cos(4theta))/8$. Since $Q(0)=P(0)=epsilon abs(P(0))$, the two
weighted integrals of $h$ are $epsilon abs(P(0))(A-C)/8$ and
$-epsilon q(A-C)$. Adding the latter with coefficient $abs(P(0))/(8q)$
annihilates $h$ exactly. For the quartic the first integral is
$-17/1024+5B/128 <= -387/25600$. The correction is at most
$ abs(P(0)) 413/2080 <= binom(112,56) 2^(-112) 413/2080 < 387/25600 . $
The sum therefore takes a strictly negative value on this support.

*Checking both caps.* With $r=1/lambda$, the normalized Taylor tails at
order $m$ satisfy
$ F_j = 1 - frac(c(1-(j+m)(j+m+1)r),2(j+1)(j+m+1)) F_(j+1), quad F_(n-m)=1 . $
Every multiplier from $j=13$ up to $n-m-1$ lies in $[0,1]$, so
$F_13 in [0,1]$. For $m=0$ we have $P(x)=F_0$. For $m=4$ multiply $F_0$
by $c^2 (1-c r/2)^2 (1-2r)(1-12r)/96$ to obtain $Q(x)$. Divide
$[0,1/12656]$ into eight equal cells and propagate rational intervals
backward for thirteen steps. Lean checks the signs before multiplying.
This proves the two cap bounds without locating a root.

`Meridian.StripPair.residual` now leaves exactly fifty candidate upper
degrees, the even integers from 12 through 110. The finite obstruction
hypothesis in `pair_iff_of_residual` is separate from this tail theorem.

== A finite test for a whole degree

For unit sites $u_i$ in the meridians or $t<=1/10$ and positive weights
$w_i$, use the ordinary Legendre polynomial with $P_n(1)=1$. Test
$ sum_i w_i sum_k w_k P_n(u_i dot u_k)=0 . $
The difference of consecutive reproducing kernels at a pole $a$ is
constant on each latitude about $a$. Its angular mean therefore gives
its value, and the diagonal fixes the scale to $2n+1$. The displayed
form times $2n+1$ is the squared norm of the weighted sum of those
differences. If it vanishes, the weights annihilate every harmonic of
degree $n$, even when sites repeat.

`Meridian.OuterWitness` also requires zero horizontal moment and strictly
negative fourth zonal moment. These three checks force a negative value
of $P_4(z)+B R+h$ for every real $B$ and every degree-$n$ harmonic $h$.

*Checking the finite cases.* Write squared coordinates over $D=5120$.
For two sites let $A,B,C$ be $D$ times the three coordinate products.
Their squares are integers. With $v=A+B+C$ put
$ F_k=k! D^k P_k(v/D), quad F_0=1, quad F_1=v . $
The three-term recurrence clears to
$ F_(k+1)=(2k+1)v F_k-k^2 D^2 F_(k-1) quad (k>=1). $
Reducing squares leaves the basis $1,A B,A C,B C$ in even degree
and $A,B,C,A B C$ in odd degree. Store each coefficient as a difference
of naturals. For even $n$, summing over the eight signs keeps eight times
the constant coefficient. Add both horizontal orientations, counting
repetitions, then weight the columns. Zero in every row implies the
Gram identity. Each kernel reduction checks at most four rows.

The fifty certificates use 900 weighted entries from 257 distinct orbits.
`Certificate.sound` converts
each accepted list into an `OuterWitness`. Together with the tail bound,
`Meridian.unrestricted_threshold` gives
$ (exists i,j in NN, i<=j and "StripPair"(i,j,s)) <==> s<alpha quad (s>=0). $
Here the physical degrees are $i+1,j+1$. Thus four and six attain the
full two-layer range. `strip_unbounded_verdict` proves the three possible
outcomes of the captured Rust comparison, including invalid ratios.

== Three layers suffice for the larger strip
 Use
$
 g=72 P_4(z), quad h=16 P_6(z)+22(11t-1)R, quad k=7 L .
$
On the meridians and $t<=1/9$, the total is at least $504/2197$.
At the poles and throughout the strip $g>=8/9$ and $g+h>=0$.
With $a=r^2$, the inner test divided by $r^4$ becomes
$ (1-a)g+a(1-a)(g+h)+a^2(g+h+k). $
Thus balance through eight detects $x y F$ whenever every sphere zero
of $F$ has $t<=1/9$. Three distinct layers are necessary for this uniform
strip certificate at cutoff eight. It supplies no counterexample to first-jet detection.

#pagebreak()
== The optimal three-layer strip

Let $s>=0$ be the squared strip height. Require a strict uniform margin
for $g+h+k$ on the meridians and the closed strip $t=z^2<=s$. At the
poles and on the strip require $g>=0$ and $g+h>=0$. With these signs
the exact feasible range over all triples of ordered positive degrees is
$
  0<=s<=beta, quad beta=frac(15-2 sqrt(30),35) approx 0.115587109997.
$
The first zero of $35t^2-30t+3$ is included. At this latitude only the
first partial sum of the following certificate touches zero.
$
  g &= 1000 P_4(z), \
  h &= 303 P_6(z) + 277(11t-1)R, \
  k &= 61 P_8(z) + 114 L + 58 J .
$
Here $L=(65t^2-26t+1)R$ and $J=2R^2-(1-t)^4$. The prefix $g+h$
is affine in $R$. Testing the endpoints $plus.minus(1-t)^2$ gives
$g+h>=1$ for $0<=t<=29/250$ and its pole value is $1303$.
Completing the square in the full sum uses
$(232R+7410t^2+83t-163)^2/464$. The remainder is at least one on
the same strip. On the meridians $R=(1-t)^2$, a separate quartic
bound gives $g+h+k>=1$ at every height. Thus `triple_detection`
extends the first-jet guarantee through $s=beta$ at degree eight.

*Exact decision.* For $s=n/d$ with $0<=n<=d$ and $d>0$,
`three_layer_strip` first rejects $8n>d$. Within that bracket the
comparison $35n^2+3d^2>=30n d$ selects the smaller root and includes
equality. Without the bracket the sign at $s=1$ would give a false
positive. Lean proves the captured verdict for every input pair,
including the separate invalid-width case.

*Why higher degrees cannot improve it.* Suppose $s>beta$. A leading
degree of at least six vanishes by the belt argument. Odd degrees
vanish by antipodal symmetry on the belt and continuation. For a
quadratic the pole and equator force the orbit average to vanish.
For a quartic write the orbit sum as $A P_4(z)+B R$. The pole gives
$A>=0$. At a height just past the first root, add the signs at opposite
extremes of $R$. Since $P_4(z)<0$, this forces $A=0$ and then $B=0$.
In both cases every term of the zero orbit sum is nonnegative on the
belt. Continuation gives $g=0$ on the sphere. The surviving prefix sign
$h>=0$ would make $h,k$ a feasible pair beyond $alpha$, a contradiction.

*Three checks on the hypotheses.* At $t=3/26<beta$ on a diagonal,
the earlier certificate has $g+h=-23177/17576$. Conversely, the new
certificate still passes the second and full sum tests at $s=29/250$,
where its leading sign fails. Finally, no choice of coefficients can
omit the order-eight mode in an endpoint certificate of degrees four,
six and eight. After orbit averaging, the signs at $beta$ force $B=0$.
Test the full sum on meridians at $t=1/6,1/2,3/5$ and the second
prefix on an equatorial axis and the diagonal at $t=3/26$. Positive
weights cancel both sextic modes and the zonal and order-four octic
modes. The remaining quartic coefficient is nonpositive. Strict
positivity therefore forces a positive coefficient of $J$.

== Using a measured radius

For this test put $q=r^2$, $0<q<=1$, and allow either shell to be empty.
Only balance through degree eight is required. For $Z_d=P_d(z)$ and
$S=(11t-1)R$, use the ordered basis
$ (Z_2, Z_4, R, Z_6, S, Z_8, L, J). $
Evaluate an `OcticProfile` on the outside as written and on the inside
with the four degree blocks scaled by $q,q^2,q^3,q^4$. A strict sign on
each allowed support contradicts balance since some weight is positive.
Assume $x y F$ vanishes at every active outer site and all sphere zeros
of $F$ lie in the belt. Each such site lies on a meridian or in the belt.
An active inner zero jet forces a pole or a zero of $F$. Strict separation
therefore forces detection independently of degree or multiplicity.

*Moving width.* Choose $(-100q,100,-35q,51,49,-47,40,5)$.
The outer profile interpolates between two positive polynomials on the
meridians and $t<=201/1000$. On the inner support let
$G=100(Z_4-Z_2)$, $C=2G+51Z_6+49S-35R$ and let $B$ be the outer
profile at $q=1$. For $s<=1/5+q/1000$ the inner value divided by $q^2$ is
$
 (1-q)^2 (G+7q/16) + q(1-q)(C-7/16) + q^2 (B+7(1-q)/16).
$
The first term uses $G+7q/16=7((1-t)(200-1000t+q)+q t)/16$
on the belt. The poles give $G=0$. Square identities prove $C>=7/16$
and $B>0$ on this support, so the last term gives strictness.

*Half radius.* For $q=1/4$ choose $(-341,1000,-117,1527,375,-180,511,16)$.
Completing the square in $R$ up to $t=1/100$ and comparing with the
meridian above it proves the outer sign through $s=1/4$. The inner
value exceeds $1/4$. Replacing 16 by 17 passes every outer axis and
diagonal and the entire inner test, yet fails at $t=0$, $R=-7/25$.
The original test itself fails at the inner pole when $q=1/16$.

*Contact.* Write $M_d=mu(Z_d)$ and $N=nu(1)$. The first two even zonal
rows give the identity
$
 35(s-1/5)(q^2 N + q M_2) - 12(M_4-q M_2)
 = 105/2 q^2 nu((s-t)(1-t)).
$
On the allowed inner support the right side is nonnegative. Equality
forces every active inner height to be a pole or the belt edge. This
necessary condition makes no assumption about the outer sites.

*Sharpness criterion.* Suppose a nonnegative profile has only two possible
outer meridian heights, an outer equatorial orbit, an inner edge orbit and
the poles on the inner shell as contacts. Two double roots determine the
meridian quartic up to scale. The outer test then bounds the quadratic
in $(1-t)^2-R$. On the inner belt the difference from the edge at fixed
$R$ is affine in $R$. Divide by $s-t$ and test the four coefficient
partial sums at $s$ for each of $R=plus.minus 1$.

Balance restricts active sites to these contacts. Use rows $Z_2,Z_6,S,J$.
Take the three outer columns $(q^2 Z_2,Z_6,S,J)$ and the edge column
$(Z_2-1,Z_6-1,S,q J)$. If the determinant is nonzero, the inner total
determines all masses, even when that total is zero. A normalized rule
with positive edge mass then excludes every narrower strip.
This conditional criterion requires separate evidence for the contacts.

*Negative verdict.* At $q=1/4$, `Half.rule` places six outer orbits on
meridians and the equator, two inner orbits at $t=25159/100000$ and one
at a pole. Each orbit splits its mass equally across sixteen sign and
exchange images, including repetitions. The eight invariant moments
cancel exactly. Squaring the product of $z^2-t_i$ over the required
belt heights gives $F$. At the poles $x y$ already kills the first jet.
This realizes a failure of detection under balance through eight.

`radial_strip` returns `Bad` at that radius from the witness width inclusive.
`Safe` supplies a strict separator. `Unknown` leaves existence open,
including the interval between the two half-radius certificates.
