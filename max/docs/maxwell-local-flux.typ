#set document(title: "Local flux around Coulomb equilibria")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let lean(file, names) = link("../proofs/Max/Hypotheses/PolyMax/Energy/" + file + ".lean", raw(names))

= Local flux around Coulomb equilibria

For $N>=1$ distinct sites $p_i$ and nonzero real charges $q_i$
in space, off the sites write
$
  d_i=norm(x-p_i), quad d=min_i d_i, quad
  V=sum_i frac(q_i,d_i), quad F=-nabla V .
$
Choose any finite set of equilibria $x$ and pairwise disjoint open
balls $B(x,R_x)$ with $0<R_x<=d(x)/2$. No isolation, regularity or
bound on derivative variation is required.

*Theorem.* For positive charges,
$
    sum_x frac(R_x^2 norm(D F(x)), V(x)) <= 2^21 (N-1) . quad (1)
$
The derivative norm is the Euclidean operator norm. For arbitrary
signs,
$
   sum_x R_x^(3/2) sqrt(norm(D F(x))) <= 2^28
      (sum_i sqrt(abs(q_i)) - sqrt(abs(sum_i q_i))) . quad (2)
$
The constants here are chosen for simple comparisons. There are
also estimates of the full field on the concentric half balls and
of every higher homogeneous term of its expansion at the center.

== A consequence without a derivative condition

For positive charges put
$
   S=sum_i frac(q_i,d_i^3), quad D=sqrt(V/S).
$
If the sites are coplanar then
$
   sum_x frac(R_x^2,D(x)^2) <= 2^21 (N-1).
$
Indeed each equilibrium is a barycenter with weights $q_i/d_i^3$
and lies in the site plane. Its normal is an eigenvector of $D F$
with eigenvalue $S$. The order in $N$ is attained up to constants
by widely separated pairs of equal charges, as in
#raw("maxwell-packing.typ").

#pagebreak()
= The two measures

Use the following functions $f$ and measures $mu$ off the sites,
setting $g=Delta f$ classically away from field zeros and $g=0$
on those zeros. Normalize $dif mu=frac(g,4 pi) dif x$.
For positive charges,
$
     f=norm(F)/V, quad mu(RR^3)=N-1.
$
For arbitrary signs,
$
     f=sqrt(norm(F)), quad
     mu(RR^3)=sum_i sqrt(abs(q_i))-sqrt(abs(sum_i q_i)).
$
In both cases $f$ is nonnegative and continuous off the sites,
$mu>=0$ and
$
      integral f Delta phi dif x = 4 pi integral phi dif mu quad (3)
$
for nonnegative compactly supported $C^2$ tests away from the
sites. These facts include the assertion that no singular measure
at the field zeros is missing. See #raw("maxwell-curvature.typ")
and the Lean theorems
#lean("Representation", "Energy.ratio_law and Energy.root_law"),
#lean("Flux", "Energy.integral_fluxDensity") and
#lean("RootFlux", "Energy.root_flux").

== Localization

Fix one chosen ball $B(x,R)$, writing $R=R_x$. We prove
$
   R^2 frac(norm(D F(x)),V(x)) <= 2^21 mu(B(x,R))
$
for the first choice of $f$, and
$
   R^(3/2) sqrt(norm(D F(x))) <= 2^28 mu(B(x,R))
$
for the second choice. Summation proves (1) and (2).

Only the local identity (3) is needed. In particular the local
argument also applies to positive Radon measures with (3), without
a density. The field must be harmonic componentwise, and in the
first case the positive potential must have the local comparison
used on page five.

#pagebreak()
= A compactly supported difference of kernels

For a center $x$ and radius $R>0$ put $r=norm(z-x)$ and define
$
   P(t)=frac(15-10t+3t^2,8), quad
   K_(R)(x,z)=cases(
       frac(P(r^2/R^2),R) & quad r<=R,
       1/r & quad r>R
   ).
$
As a function of $z$ this is $C^2$. At $r=R$ the inner radial
profile and its first two derivatives have values
$1/R,-1/R^2,2/R^3$. Its Laplacian and radius derivative are
$
 w_(R)(x,z)=-Delta_z K_(R)(x,z)
     &=frac(15,2R^3) (1-r^2/R^2)_+, \
 partial_R K_(R)(x,z)
     &=-frac(15,8R^2) (1-r^2/R^2)_+^2 .
$
Here the subscript $+$ means positive part. Radial integration gives
$integral w_(R)(x,z) dif z=4 pi$. Write
$
    A_(R)(u,x)=frac(1,4 pi) integral u(z) w_(R)(x,z) dif z .
$
Abbreviate $A_R=A_(R)(f,x)$. As $s$ decreases to zero, $A_s$ tends
to $f(x)$ by continuity, positivity, support and normalization.

For $0<s<=R$ the function $K_s-K_R$ at the same center is
nonnegative and vanishes off the open ball $B(x,R)$. Its closed
support misses the sites. It is bounded by $15/(8s)$ by the
decreasing profile in $r$. Test (3) against this difference to get
$
   0<= A_R-A_s=integral (K_s-K_R) dif mu
      <= 15/(8s) mu(B(x,R)). quad (4)
$
This gives $f(x)<=A_R$. Applied with zero measure to a harmonic
function $u$, the same computation gives $u(x)=A_(R)(u,x)$.
Here Green's identity suffices since the test has compact support,
and there is no sign restriction on $u$.

#pagebreak()
= Comparing means at nearby centers

Let $A=A_(R)(f,x)$. First,
$
    f(y)<=256 A quad "if " norm(y-x)<=R/2. quad (5)
$
Indeed $f(y)<=A_(R/4)(f,y)$, whose weight vanishes for
$norm(z-x)>=3R/4$. On the remaining ball it is at most
$64 dot 15/(2R^3)$ and the weight at scale $R$ from $x$ is at
least $(7/16)15/(2R^3)$. This gives (5).

Now take $t=norm(y-x)<=R/6$. For every $z$ we have
$
   abs(w_(R/3)(y,z)-w_(R/3)(x,z))
      <= 256 t/R w_(R)(x,z) . quad (6)
$
The left side vanishes outside $B(x,R/2)$. In that ball use the
Lipschitz constant $15/(R/3)^4$ of the radial weight and the lower
bound $(3/4)15/(2R^3)$ on $w_(R)(x,z)$. Their ratio is $216/R$.

Suppose $B>=0$ and $norm(F(z))<= B f(z)$ throughout $B(x,R/2)$.
Subtract the two exact harmonic averages of the field at radius
$R/3$. Equation (6) gives
$
   norm(F(y)-F(x))<=256 t/R B A . quad (7)
$
The same estimate holds with $B A$ replaced by any upper bound
for $norm(F)$ on $B(x,R/2)$, by normalization. One can prove (7)
using only scalar averages. Project onto the unit direction of
the difference when it is nonzero.

== A small inner mean

At a root $F(x)=0$, (7) will imply $A_s<=A/2$ for an appropriate
fixed fraction $s/R$ in each case. Equation (4) then yields
$
       R A <= frac(15 R,4s) mu(B(x,R)). quad (8)
$
This step uses the positivity of the local measure. It also works
when $A=0$.


#pagebreak()
= Paying for the field near a root

For positive charges and $norm(z-x)<=R/2$,
$
     4/5 V(x)<=V(z)<=4/3 V(x).
$
Indeed no distance changes by more than a quarter of its initial
value. Thus we may take $B=(4/3)V(x)$ in (7), giving
$
    f(y)<=2^9 t/R A quad (t<=R/6).
$
Use $s=2^(-10) R$. The bound $A_s<=A/2$ follows by averaging.
Consequently $R A<=2^12 mu(B(x,R))$ by (8). Combining with (5)
and taking directional derivatives in (7) gives
$
    R sup_(B(x,R/2)) f &<= 2^20 mu(B(x,R)), \
    frac(R^2 norm(D F(x)),V(x)) &<= 2^21 mu(B(x,R)).
$

For arbitrary signs, $norm(F)=f^2$ and (5) gives
$norm(F(z))<=256 A f(z)$ on the half ball. With $B=256 A$,
equation (7) becomes
$
    f(y)^2<=2^16 t/R A^2 quad (t<=R/6).
$
Take $s=2^(-18) R$ to obtain $A_s<=A/2$. Thus
$R A<=2^20 mu(B(x,R))$ by (8). This proves
$
     R sup_(B(x,R/2)) f &<= 2^28 mu(B(x,R)), \
     R^(3/2) sqrt(norm(D F(x))) &<= 2^28 mu(B(x,R)).
$
In the second line use $R norm(D F(x))<=2^16 A^2$ by the limit
of the difference quotients in (7). All derivative estimates hold
also when $D F(x)=0$. In particular they apply without a lower
bound for the smallest singular value.

#pagebreak()
= Higher terms and smaller radii

Let $H_j$ be the homogeneous term of degree $j$ in the Taylor
expansion of $F$ at the chosen root, in displacement coordinates.
Write $norm(H_j)$ for its maximum length on the unit sphere.
For each $j>=1$ let $C_j=(2j+1)2^j$. Then
$
  sum_x frac(R_x^(j+1) norm(H_j), V(x))
     &<= 2^21 C_j (N-1), \
  sum_x R_x^(1+j/2) sqrt(norm(H_j))
     &<= 2^28 sqrt(C_j)
       (sum_i sqrt(abs(q_i))-sqrt(abs(sum_i q_i))).
$
Again the first inequality assumes positive charges. In both,
$H_j$ in the sum is taken at the indicated center.

To see this, recover the term on the sphere of radius $R/2$
by the #link("https://dlmf.nist.gov/14.30.E9")[spherical harmonic
addition theorem]. In direction $v$ the value is the average of
$F(x+(R/2)u)$ against $(2j+1)P_(j)(u dot v)$ on the unit sphere,
where $P_j$ is the Legendre polynomial. The absolute value of $P_j$
there is at most one by Cauchy–Schwarz in the same addition formula.
Thus $R^j norm(H_j)<=C_j sup_(B(x,R/2)) norm(F)$ by continuity.
Apply the preceding page and sum over the disjoint balls.

== The local measure decays at the zero

For $0<r<=R/12$ the kernel difference $K_r-K_(2r)$ is at least
$c/r$ in $B(x,r)$, by integrating the negative radius derivative over
$[3r/2,2r]$. Thus
$
      mu(B(x,r)) <= C r A_(2r)
         <= C' (r/R)^(1+beta) mu(B(x,R)),
$
where $beta=1$ for the ratio and $beta=1/2$ for the square root.
The last step uses the bound on $f(y)$ for $t<=2r$ on page five
and (8) at the original scale. This explains why repeatedly
shrinking the balls at the same centers cannot recover an
unweighted root count.

#pagebreak()
= What controls the quadratic weight?

In the positive setting use the probability weights
$lambda_i=q_i/(S d_i^3)$ and unit vectors $u_i=(x-p_i)/d_i$.
Then
$
    frac(D F(x),S)=I-3 sum_i lambda_i u_i u_i^top .
$
Thus (1) gives a linear bound on $sum_x R_x^2/D(x)^2$ over any
subfamily for which the matrix on the right has norm bounded below
by a fixed positive constant. For example a direction $v$ with
$sum_i lambda_i (v dot u_i)^2<=1/6$ and $norm(v)=1$ at each chosen
root suffices, even if the directions vary between roots.

The regular tetrahedron with equal charges illustrates a limitation.
At its center the second moment matrix is $I/3$ by symmetry.
The field vanishes there to order at least two, so the ratio mean
$A_R$ is $O(R^2)$ for shrinking $R$. By (4) at scale $2R$,
$mu(B(x,R))=O(R^3)$ while $R^2/D(x)^2$ is of order $R^2$.
Consequently a uniform estimate of the latter by this local
measure fails even if the radius on the right is increased by
any fixed factor.

== A different potential

For positive charges the function $W=1/D$ is also subharmonic off the sites.
Set $s_j=sum_i q_i/d_i^j$ and $a_j=sum_i frac(q_(i)(x-p_i),s_j d_i^(j+2))$.
Using $nabla log s_j=-j a_j$ and
$Delta s_j=j(j-1)s_(j+2)$ in $W=sqrt(s_3/s_1)$ gives
$
    frac(Delta W,W)
     =3 (s_5/s_3-norm(a_3)^2)+3/4 norm(a_3-a_1)^2 .
$
The first term is three times a variance. At a root $a_1=0$,
so $Delta W >=(3/4) W^3$ by Cauchy–Schwarz. The total Laplacian
off the poles is again $4 pi(N-1)$ by the divergence theorem,
since $W$ has leading term $1/r$ at each pole and at infinity.
Its density is smooth at a root and hence also gives only cubic
mass there on sufficiently small balls.


#pagebreak()
= Comparison with a harmonic majorant

Here is another derivation of the estimate up to absolute factors.
Use the global Newton representations
#lean("Representation", "Energy.ratio_representation") and
#lean("Representation", "Energy.root_representation"). On the ball
$B=B(x,R)$ they give a positive harmonic majorant
$
  h(v) &= f(v)+integral_B frac(dif mu(z),norm(v-z)) \
       &= sum_i frac(m_i,d_(i)(v))
          - integral_(RR^3 without B) frac(dif mu(z),norm(v-z)),
$
with $m_i=1$ or $m_i=sqrt(abs(q_i))$, respectively. Harmonicity
follows by differentiation under the integral on compact subsets
of $B$. If $h$ vanishes at a point it vanishes throughout $B$ and
the bounds are immediate.

On a small fixed concentric fraction of the ball, $h$ is comparable
to $h(x)$. For example applying ball means at $x$ and at
$norm(v-x)<=R/4$ with radii $R/4$ and $R/2$ gives ratios at most
eight in either direction by inclusion and positivity.
Thus the sup version of (7), now on the smaller ball, gives
$
     f(v)<=C (norm(v-x)/R)^beta h(x)
$
for $norm(v-x)<=R/24$. Here use $f<=h$ and the comparison for $V$
in the positive case. On a sufficiently small fixed fraction
$B(x,r)$ we obtain $h-f>=h(x)/16$. Integrating there and exchanging
integrals gives $r^3 h(x)<=C r^2 mu(B)$. Indeed for every $z$
the integral of $1/norm(v-z)$ over $B(x,r)$ is $O(r^2)$, by direct
integration inside $B(z,2r)$ and a constant bound outside.
This recovers the local estimate.

The compact kernel difference on page three avoids the global
representation and the singular integral exchange. It requires
only a local test identity and is enough for the explicit constants.
Page eighteen lists the formal results.


#pagebreak()
= Local units for a signed field

Return to the charges of either sign and put $f=sqrt(norm(F))$,
$mu=frac(Delta f,4 pi)$ off the sites in the sense of measures.
Choose *reference strengths* $b_i>=abs(q_i)$ and write
$
   s_j=sum_i frac(b_i,d_i^j), quad B=s_1, quad S=s_3, quad
   W=sqrt(S/B), quad U=sqrt(W/B).
$
From now on the vector $a_j$ of page seven uses these same positive reference
strengths. Write $Q=sum_i q_i$, $P=sum_i b_i$.
The following bound is independent of the geometry,
$
    integral U dif mu <= frac(3,4)(N-1)
       + sum_i sqrt(frac(abs(q_i),b_i)) - sqrt(frac(abs(Q),P)). quad (9)
$
In particular the right side is $7(N-1)/4$ for positive charges
with $b_i=q_i$, and $3(N-1)/4+N$ for neutral charges with
$b_i=abs(q_i)$. Each term of the integral is nonnegative.

== A pointwise comparison

Cauchy–Schwarz gives $norm(F)<=s_2<=sqrt(B S)=B W$, hence $f U<=W$.
Differentiating $U$ gives
$
  nabla log U &= frac(3,4) (a_1-a_3), \
  frac(Delta U,U) &= frac(3,4)
      (frac(Delta W,W) - (frac(s_5,S)-norm(a_1)^2)).
$
Indeed $log U=(log S-3 log B)/4$. The remainder inside the
parentheses is nonnegative since
$norm(a_1)^2<=S/B<=s_5/S$ by two applications of Cauchy–Schwarz.
Together with $Delta W>=0$ from page seven this proves
$
       f Delta U <= frac(3,4) Delta W .
$
The sign of $Delta U$ itself is immaterial. The free-space boundary
terms in (9) are evaluated on the next page.

#pagebreak()
= Testing at the poles and infinity

Here is the form of Green's identity needed for the extensions.
Suppose $f$ is continuous off the sites with positive distributional
Laplacian $4 pi mu$ there. Assume $r f$ tends to $m_i$ at $p_i$
and to $M$ at infinity, with $r$ the corresponding radial distance.
Take a nonnegative continuous weight $U$ with limits $u_i$ and $u_oo$,
smooth off the sites, with $r norm(nabla U)=o(1)$ at every end. If
$f Delta U$ is integrable off the sites, then
$
   integral U dif mu =
      sum_i m_i u_i - M u_oo + frac(1,4 pi) integral f Delta U dif x . quad (10)
$
To prove this, insert the test $chi U$ with smooth radial cutoffs
rising from zero to one over $[s,2s]$ at each site and falling from
one to zero over $[T,2T]$ at infinity. Use fixed rescaled profiles.
On each shell $integral r^(-1) Delta chi dif x$ is $+4 pi$ for
a rise and $-4 pi$ for a fall, by integrating
$4 pi (r chi''+2 chi')$. The integral with $abs(Delta chi)$ instead is
bounded uniformly. Thus the $f U Delta chi$ terms give the stated
residues. The $f nabla chi dot nabla U$ terms tend to zero by the
scaled derivative assumption. Take nested cutoffs and use monotone
convergence on the left, dominated convergence for the last term.

For (9), near site $i$ we have $s_j=b_i r^(-j)+O(1)$ for $j=1,3$,
with smooth remainder. At infinity $s_j=P r^(-j)+O(r^(-j-1))$,
where differentiating the error up to order two costs one factor
$1/r$ per derivative, directly by translation of the radial power.
Hence $U=b_i^(-1/2)+O(r)$ at a site and $U=P^(-1/2)+O(1/r)$
at infinity, with the same derivative rule for both errors. In
particular $U$ extends continuously even when it has a cusp and
$f Delta U$ is $O(r^(-2))$ and $O(r^(-4))$, respectively.
Use (10) with $m_i=sqrt(abs(q_i))$ and $M=sqrt(abs(Q))$.
The source comparison and $integral Delta W dif x=4 pi(N-1)$
off the sites prove (9).

#pagebreak()
= The second and third moments

Write $L$ for the right side of (9). On each original ball the
inverse distances change by factors in $[2/3,2]$, so
$U(y)>=3^(-3/4) U(x)>=frac(U(x),3)$ there. Apply the local square-root
bound from page five and the harmonic projection on page six.
For every $j>=1$ this gives
$
   sum_x R_x^(1+j/2) sqrt(frac(W norm(H_j),B))
      <= 3 dot 2^28 sqrt(C_j) L . quad (11)
$
All factors in each summand are evaluated at its center.
Write $D=1/W$ and $lambda_i=b_i/(S d_i^3)$. The factor on the
left for a single root is exactly
$
     (R_x/D)^(1+j/2) sqrt(frac(D^(j-1) norm(H_j),S)).
$
In particular the *quadratic* term gives the desired power
$(R_x/D)^2$ with no extra small factor depending on $R_x$.

Let $sigma_i=q_i/b_i$ and $u_i=(x-p_i)/d_i$. Write $"tf"$ for
symmetric trace-free projection. Direct differentiation gives
$
   frac(H_1,S)&=-3 sum_i sigma_i lambda_i "tf"(u_i^(⊗ 2)), \
   frac(D H_(2)(v),S)&= frac(15,2) sum_i sigma_i lambda_i frac(D,d_i)
           "tf"(u_i^(⊗ 3))[dot,v,v].
$
Here $H_1$ denotes its matrix. The two contractions are obtained
from $u u^top-I/3$ and
$u (u dot v)^2-(u norm(v)^2+2 v (u dot v))/5$, respectively.

At a regular tetrahedron centered at zero with unit circumradius
and unit charges, $D=1$ and $H_1=0$. Choose the four $u_i$ with
coordinates $plus.minus 1/sqrt(3)$ of positive product. The mixed
entry with three distinct indices of the averaged third tensor is
$1/(3 sqrt(3))$. Thus (11) detects this root even though (1) assigns
it zero weight. At the center of a regular octahedron with equal
charges both moments vanish by isotropy and antipodal symmetry.


#pagebreak()
= Other distance means

Keep the positive reference strengths. For real $ell>=2$ and
$0<beta<=1$ put
$
 W_ell=(s_ell/B)^(1/(ell-1)), quad
 U_(ell,beta)=(W_ell/B)^beta, quad c_ell=s_(ell+2)/s_ell.
$
The power mean $W_ell$ of $1/d_i$ with probabilities $b_i/(B d_i)$
increases with $ell$ from $s_2/B$ to $1/d$. In particular $W_3=W$.
Define $v_ell=c_ell-norm(a_ell)^2$, the variance of the inverse
radial vectors with probabilities $b_i/(s_ell d_i^ell)$.
Using $Delta log s_ell=ell (ell-1)c_ell-ell^2 norm(a_ell)^2$
gives
$
  frac(Delta W_ell,W_ell)
    &=ell v_ell+frac(ell,(ell-1)^2) norm(a_ell-a_1)^2, \
  frac(Delta U_(ell,beta),U_(ell,beta))
    &=frac(beta ell,ell-1)(ell v_ell-c_ell+norm(a_1)^2) \
    &quad + frac(beta^2 ell^2,(ell-1)^2) norm(a_ell-a_1)^2 .
$
Here $c_ell>=S/B>=norm(a_1)^2$. Indeed $d_i^(-2)$ and
$d_i^(1-ell)$ have nonnegative covariance under $b_i/(B d_i)$,
seen by averaging products of differences over two independent
samples. Consequently
$
  frac(Delta U_(ell,beta),U_(ell,beta)) <=
    C_(ell,beta) frac(Delta W_ell,W_ell), quad
  C_(ell,beta)=max(frac(beta ell,ell-1), beta^2 ell).
$
The pole and exterior expansions on page ten apply with
$U_(ell,beta)$ having limits $b_i^(-beta)$ and $P^(-beta)$.
Again $W_ell$ has unit residues at all ends so the total Laplacian
off the sites is $4 pi(N-1)$. For $beta=1/2$ we have
$f U_(ell,beta)<=W_ell$. Thus (9) still holds after substituting
this weight and replacing $3/4$ by $C_(ell,1/2)$.
The coefficient in this proof grows at large $ell$. A geometric
argument below gives a finite estimate directly at $ell=oo$.

#pagebreak()
= Higher derivatives of the potential

Let $m>=1$ be an integer and $beta=1/(m+1)$. Use the full tensor
norm, summing squares over ordered indices, and set
$
 T_m=frac(nabla^m V,h_m), quad
 h_m=norm(nabla^m norm(x)^(-1)) bar_(norm(x)=1), quad
 f_m=norm(T_m)^beta .
$
The normalization is well defined by rotation invariance. In fact
$h_0=1$ and $h_m^2=m(2m-1) h_(m-1)^2$ by applying $Delta$ to
$h_(m-1)^2 norm(x)^(-2m)$, using componentwise harmonicity.
Thus $T_1=-F$ and $f_1=f$.

By #link("https://matwbn.icm.edu.pl/ksiazki/sm/sm24/sm24112.pdf#page=2")[Calderón and Zygmund, _On higher gradients of harmonic functions_,
Chapter I, Theorem 1], $f_m$ is subharmonic off the sites.
The appendix gives a direct proof in our normalization.
Write $4 pi mu_m=Delta f_m$ there as a positive
Radon measure, including any mass on tensor zeros. For clarity,
one can mollify the continuous subharmonic function on compact
subdomains. The mollifications satisfy the submean inequality,
so they have nonnegative Laplacian by Taylor expansion. The
limiting distribution is positive. Its action on a compact set
is bounded by the sup norm times its value on a smooth cutoff
equal to one there, giving the measure by Riesz representation.

The residues are $abs(q_i)^beta$ and $abs(Q)^beta$ by homogeneity
and expansion at infinity, also for $Q=0$ by cancellation of the
leading tensor. By the triangle inequality $norm(T_m)<=s_(m+1)$.
Thus $f_m U_(ell,beta)<=W_ell$ whenever $ell>=m+1$. Applying (10)
gives, with $A_beta$ the contribution from the ends,
$
 A_beta&=sum_i (abs(q_i)/b_i)^beta - (abs(Q)/P)^beta, \
 integral U_(ell,beta) dif mu_m &<= A_beta+C_(ell,beta)(N-1). quad (12)
$
For $ell=m+1$ the coefficient is simply $1/m$.

#pagebreak()
= Normalization by the nearest distance

Use $m,beta,f_m,mu_m$ from page thirteen. Take the limiting
weights
$
     W_oo = 1/d, quad U_(oo,beta)=(W_oo/B)^beta .
$
Thus $f_m U_(oo,beta)<=W_oo$. We prove the direct bound
$
  integral U_(oo,beta) dif mu_m <= A_beta+
       (beta+1024 beta^2)(N-1). quad (13)
$
The numerical constant allows a short proof with a spanning tree.

== Interfaces

On each open Voronoi cell $W_oo$ is harmonic away from its site.
It is continuous off the sites and its distributional Laplacian
there is a nonnegative measure on the planar faces. In fact,
integration by parts cell by cell gives surface density equal to the
jump of the normal derivative, taking the derivative on the entered
side minus that on the exited side. It is nonnegative since $W_oo$
is the maximum of the two neighboring inverse distances. Edges
and vertices have zero surface area. Using (10) with the function
$W_oo$ and constant weight one gives total mass $4 pi(N-1)$.

Write $U_*=U_(oo,beta)$. This weight has the same end limits as
before. Its one-sided gradients are $O(1)$ at the sites and
$O(r^(-2))$ at infinity by the expansions on page ten applied
on each cell. Its smooth Laplacians are $O(1/r)$ and $O(r^(-3))$
there, respectively. The singular part of $Delta U_*$ on faces is
$beta (U_* / W_oo) Delta W_oo$ by the derivative jump formula.
After multiplication by $f_m/(4 pi)$ its total is at most
$beta(N-1)$.

Formula (10) holds for this weight with the last integral taken
against the full Laplacian measure. Indeed for fixed cutoffs mollify
$chi U_*$ on a compact set away from the sites. The Laplacians of
the tests are mollifications of a finite signed measure, so their
pairings converge against continuous $f_m$. The shell estimates
still hold and the weighted face part is integrable as just shown.


#pagebreak()
= Paying for the interiors of the cells

In the cell of $p_i$ put $u=(x-p_i)/d$, $a=d a_1$ and
$v_j=d(x-p_j)/d_j^2$. Then $a$ is a convex combination of the
$v_j$ with weights $b_j/(B d_j)$. As $nabla log W_oo=-u/d$
and $nabla log B=-a/d$,
$
  d^2 frac(Delta U_*,U_*) =
  beta (norm(a)^2-1)+beta^2 norm(a-u)^2 =: Phi(a).
$
By convexity $Phi(a)<=max_j Phi(v_j)$. With $r=d_j/d>=1$ and
$t=norm(p_j-p_i)/d$ we have $norm(v_j-u)=t/r$ by expanding
squares. Hence
$
 Phi(v_j)=beta frac(1-r^2+beta t^2,r^2).
$
If positive, $0<t<4$ since $r>=t-1$ and $beta<=1/2$.
Also $Phi(v_j)<=beta^2 min(4,t^2)<=2 beta^2 t$.

Choose a minimum spanning tree of the sites using Euclidean edge
lengths $l_e$. For a maximizing $j$ with positive contribution,
every edge on the path from $p_i$ to $p_j$ has length at most
$t d$, since a longer edge could be replaced by the direct link.
Stop this path just as its traversed length first reaches or exceeds
$t d/4$. Each used edge starts within $d+t d/4<=2d$ of $x$.
Together with $f_m U_*<=1/d$ this gives the pointwise upper bound
$
 f_m Delta U_* <=8 beta^2
   sum_e sum_(z in e) frac(l_e,d^4)
      bold(1)_{l_e<=4d, norm(x-z)<=2d},
$
where $z$ ranges over the two endpoints. The estimate holds also
if the maximum is zero. For each term, $rho=norm(x-z)$ lies between
$d>=l_e/4$ and $2d$. Its integral without the coefficient $8 beta^2$
is at most
$
   4 pi dot 16 l_e integral_(l_e/4)^oo rho^(-2) dif rho=4 pi dot 64 .
$
Sum over two endpoints and $N-1$ edges. This proves (13).

#pagebreak()
= A local bound uniform in derivative order

Let $L=m+1$ and $A=A_(R)(f_m,x)$ in one of the balls. The argument
only needs a ball missing the sites even on its boundary. Suppose
$
               norm(T_(m)(x))<= A^L/4 . quad (14)
$
In particular this holds when $T_(m)(x)=0$. We claim
$
          R A <= 2^17 L^2 mu_(m)(B(x,R)). quad (15)
$
The test (4) applies to $f_m$ because compactly supported $C^2$
tests follow by smoothing. If $t=norm(y-x)<R$, compare the
weights at radii $R-t$ and $R$ about $y$ and $x$ to get
$
   f_(m)(y)<= (1-t/R)^(-5) A.
$
Indeed $(R-t)^2-norm(y-z)^2<=R^2-norm(x-z)^2$ on the smaller
ball by the triangle inequality, and the two positive parts in
the weights have denominators proportional to the fifth powers.

Put $r=R/(16 L)$. Then $norm(T_m)<=2 A^L$ on $B(x,r)$, since
$(1-1/(16 L))^(-5L)<=exp(1/3)<2$. Apply the sup version of
(7) with radius $r$ to the harmonic tensor $T_m$. For
$norm(y-x)<=s=r/2048$, the change from its central value is at
most $256 dot 2 A^L/2048=A^L/4$. By (14),
$
   A_(s)(f_m,x)<=2^(-1/L) A <= (1-1/(2L))A
$
by concavity of the $L$th root. Formula (4) proves (15), since
$(15/8) dot 2L dot R/s <= 2^17 L^2$.

The same weight comparison gives $f_m<=32 A$ on the half ball.
Consequently if $H_(m,j)$ is the term homogeneous of degree $j$
in the expansion of $T_m$, then for $1<=j<=L$ the projection on
page six yields
$
      R^(j/L) norm(H_(m,j))^(1/L)<= 32 C_j^(1/L) A <= 192 A .
$
The last inequality uses $2L+1<=3^L$.


#pagebreak()
= Packing consequences

Throughout a ball with $R_x<=d(x)/2$ we have
$U_(ell,beta)(y)>=frac(U_(ell,beta)(x),3)$ whenever $ell>=2$ and
$0<beta<=1/2$, including $ell=oo$. Indeed the ratios of all
inverse distances lie in $[2/3,2]$, giving the lower factor
$3^(-beta ell/(ell-1))$ for finite $ell$ and $3^(-beta)$ at infinity.
Hence for fixed $m$ and $1<=j<=m+1=L$, over disjoint balls
satisfying (14) at their centers,
$
   sum_x R_x^(1+j/L) U_(ell,beta)(x) norm(H_(m,j))^(1/L)
    <= 2^27 L^2 integral U_(ell,beta) dif mu_m . quad (16)
$
Use $beta=1/L$, $ell>=m+1$ and the totals (12) or (13).
The constant follows from $3 dot 192 dot 2^17<=2^27$.

== The nearest distance and the quadratic weight

For $m=1$, (14) holds at every equilibrium. With $b_i=abs(q_i)$,
$ell=oo$ and $D=sqrt(B/S)$, the two terms $j=1,2$ in (16) give
$
   sum_x (R_x/D)^2 sqrt(max(
        frac(D^2 norm(H_1),R_x d S),frac(D^2 norm(H_2),d S)))
       <= C (N-1). quad (17)
$
Indeed these two factors after taking square roots and multiplying
by $(R_x/D)^2$ are the corresponding summands in (16).
The end contribution in (13) is at most $N$, and there are no
equilibria for $N=1$. Thus one can take $C$ absolute.

In particular (17) gives linear packing in the original squared
length units if at each chosen root either the second or the third
moment in the maximum is bounded below by a fixed positive
constant. The thresholds for $norm(H_1)/S$ and $D norm(H_2)/S$
are proportional to $R_x d/D^2$ and $d/D$, respectively.
The estimate can help even if $d/D$ is small.

#pagebreak()
= Selecting the order of a zero

Suppose $F$ first has a nonzero term at degree $m>=1$ at $x$.
Then $T_(m)(x)=0$ and
$
   norm(H_(m,1)) >= frac(h_(m+1),sqrt(3) h_m) norm(T_(m+1)(x))
     >= norm(T_(m+1)(x)).
$
Indeed the operator norm from the three coordinate directions
dominates the full derivative tensor norm divided by $sqrt(3)$.
Put $b_i=abs(q_i)$ and define the dimensionless number
$
    E_m=(frac(D^(m+1) norm(T_(m+1)(x)),B))^(1/(m+1)).
$
Using $ell=oo$, $j=1$ in (16) over centers of this order gives
$
    sum_x (R_x/D)^(1+1/(m+1)) (D/d)^(1/(m+1)) E_m
       <= C (m+1)^2 (N-1).
$
In particular the squared length cost with factor $E_m$ is
controlled. The possible orders are $1<=m<N$ by
#link("../proofs/Max/Hypotheses/PolyMax/JetOrder.lean")[#raw("exists_field_jet_ne_zero")].
No lower bound for $E_m$ follows from finite order alone.
#link("maxwell-tensor-obstruction.typ")[The companion note] shows
that even summing all the tensor measures with polynomial weights
can give too little mass in a single ball around a regular root.

== Scope of the verification

The compact kernels and harmonic averaging are treated in
#lean("Mean", "Energy.Mean"), and (1), (2) and the coplanar estimate
in #link("../proofs/Max/Hypotheses/PolyMax/Packing/Flux/Positive.lean")[#raw("Packing.Flux.Positive")],
#link("../proofs/Max/Hypotheses/PolyMax/Packing/Flux/Signed.lean")[#raw("Signed")] and
#link("../proofs/Max/Hypotheses/PolyMax/Packing/Flux/Plane.lean")[#raw("Plane")].
The comparison, end limits and total (9) are covered by
#lean("Scale", "Scale.weighted_total") and
#lean("Scale/Signed", "Scale.weighted_total_of_dom").
#link("../proofs/Max/Hypotheses/PolyMax/Packing/Flux/Scale.lean")[#raw("Packing.Flux.Scale")]
applies this weight to derivatives, including the positive coplanar
bound on the sum of $(R_x/D)^(3/2)$. The higher homogeneous terms,
general exponents and nearest-distance argument are paper results.


#pagebreak()
= Appendix. Contraction of a trace-free tensor

For a symmetric trace-free tensor $A$ of order $m>=1$ in three
dimensions and a unit vector $v$, use $A_v$ for contraction in
one slot. We prove
$
       norm(A_v)^2 <= frac(m,2m-1) norm(A)^2
$
by induction. Order one is Cauchy–Schwarz. Identify a symmetric
tensor with its polynomial $A(y)=A[y,dots,y]$. Trace-free means
harmonic. For order $m$ define
$
   P(y)=(v dot y) A(y) - frac(m,2m+1) norm(y)^2 A_(v)(y).
$
This is the orthogonal projection of $v ⊗ A$ onto symmetric
trace-free tensors. Indeed the two Laplacians before the coefficient
are $2m A_v$ and $2(2m+1) A_v$. The removed tensors are orthogonal
to that space by symmetry and the trace condition.

Contract $P$ by differentiating in direction $v$ and dividing by
$m+1$. Pair with $A$, discarding the term divisible by $norm(y)^2$.
By the induction hypothesis,
$
    norm(P)^2 &= ⟨ P_v,A ⟩
       = frac(1,m+1) (norm(A)^2+
           frac(m(2m-1),2m+1) norm(A_v)^2) \
       &<= frac(m+1,2m+1) norm(A)^2 .
$
For a symmetric trace-free $B$ of order $m+1$ we have
$⟨ B_v,A ⟩=⟨ B,P ⟩$. Take the supremum over unit $A$ to prove
the contraction bound at the next order.

Apply this with $A=nabla^m V$, $B=nabla A$ away from the sites.
For $s=norm(A)^2+epsilon^2$ with $epsilon>0$, the bound gives
$norm(nabla s)^2<=4 s (m+1) norm(B)^2/(2m+1)$, since each
directional derivative is $2 ⟨ B_v,A ⟩$. Also $Delta s=2 norm(B)^2$
by harmonicity. Thus $Delta(s^(beta/2))>=0$ for $beta=1/(m+1)$
by the chain rule. Let $epsilon$ decrease to zero in the submean
inequality and divide by $h_m^beta$ to get subharmonicity on
page thirteen, including at tensor zeros.
