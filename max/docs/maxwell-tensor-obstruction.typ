#set document(title: "A local obstruction for all harmonic derivative fluxes")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= A local obstruction for all derivative fluxes

For distinct sites and positive strengths in three dimensions let
$
 V=sum_i q_i/d_i, quad F=-nabla V, quad d_i=norm(x-p_i), \
 d=min_i d_i, quad D^2=V/(sum_i q_i/d_i^3).
$
Write $h_m$ for the full Euclidean tensor norm of the $m$th
derivative of $1/norm(x)$ on the unit sphere. For $m>=1$ set
$
 T_m=frac(nabla^m V,h_m), quad f_m=norm(T_m)^(1/(m+1)), quad
 4 pi mu_m=Delta f_m
$
off the sites, including any singular part at zeros. These are
positive measures by
#link("https://matwbn.icm.edu.pl/ksiazki/sm/sm24/sm24112.pdf#page=2")[Calderón and Zygmund,
Chapter I, Theorem 1]. A direct proof appears in the appendix of
#link("maxwell-local-flux.typ")[Local flux around Coulomb equilibria]
which also gives integral bounds and applications to packing.

*Theorem.* There are fixed distinct sites, with a unique one
nearest to zero, and positive strengths varying in a compact
subset of the positive orthant such that zero is a nondegenerate
equilibrium throughout the family. There are radii $R -> 0$ with
$
    sum_(m>=1) (1+m)^k mu_(m)(B(0,c R))
        = o((R/D(0))^2)
$
for every fixed $k>=0$ and $c>0$. The same family works for all
these choices. Both $d(0)$ and $D(0)$ stay bounded away from zero
and infinity.

This also covers the weighted measures of the companion note, with
arbitrary positive reference strengths dominating the physical
strengths. The condition number of $D F(0)$ is bounded. Its
absolute scale tends to zero. The family has variable strengths
and no condition is imposed on other equilibria.


#pagebreak()
= A positive supply of the first four derivatives

For a site at $u$ on the unit sphere let $K_(m)(u)$ be its unit
strength contribution to $T_(m)(0)$. Write $E_m$ for symmetric
trace-free tensors of rank $m$ with the Euclidean tensor inner
product. Thus $K_(m)(u) in E_m$ by harmonicity. Its norm is one.
By homogeneity a site at $h u$ contributes $h^(-m-1) K_(m)(u)$
for unit strength.

For $A in E_m$ the function $⟨ A,K_(m)(u) ⟩$ on the
sphere is a nonzero constant multiple of $A[u,dots,u]$. To see this
differentiate $norm(x-u)^(-1)$ at zero. The term without any
Kronecker delta is $(2m-1)!! u^(⊗ m)$ before division by $h_m$.
Its coefficient follows inductively by differentiating the radial
power, and every derivative hitting a numerator adds a trace term
in the pairing. This proves the assertion.

Let $E$ be the direct sum of $E_m$ for $1<=m<=4$ and let $K(u)$
be the tuple of these four tensors. For any nonzero $A in E$ the
function $⟨ A,K(u) ⟩$ takes both signs. Indeed its
summands are homogeneous harmonic polynomials restricted to the
sphere, with zero average. If the sum vanished identically there,
its harmonic extension to the ball would vanish by the maximum
principle. Comparing homogeneous degrees and polarizing would
give $A=0$.

For each unit $A in E$ choose a direction giving positive pairing.
Compactness gives finitely many distinct directions $u_i$ working
together for all $A$. Thus zero lies in the interior of the convex
hull of their tuples, by separation. Choose a convex combination
giving zero with all coefficients $w_i$ strictly positive. For
example cancel a small positive multiple of the arithmetic mean
by another point of the hull. The map
$
    (a_i) mapsto sum_i a_i K(u_i)
$
is onto $E$, so fix a linear right inverse $J$.

#pagebreak()
= A fixed site for the entire tail

Add one site at $h u$ with unit vector $u$, radius $0<h<1/8$ and
charge $10h^6$. For ranks one through four its tuple $H$ at zero
has components $10 h^(5-m) K_(m)(u)$ and hence $norm(H)=O(h)$ as
$h -> 0$. Fix nonzero $A_m in E_m$ for $m=2,3,4$ and take
$A_2="diag"(1,1,-2)$. For $epsilon>0$ set
$
  Z=(0,epsilon^3 A_2,epsilon^2 A_3,epsilon A_4), quad
  q=w+J(Z-H)
$
for the vector of outer charges. Fix $h$ sufficiently small, then
take all $epsilon$ sufficiently small. The outer charges remain
between $w_i/2$ and $3w_i/2$, so their total is at most two.
The tuple at zero is exactly $Z$. In particular $F(0)=0$ and
$D F(0)=-h_2 epsilon^3 A_2$ has condition number two.

For $norm(y)<=h/10$ let $r=norm(y-h u)$ and $s=1-h/10$. The
contribution $P_(m)(y)$ from the added pole and the outer contribution
$G_(m)(y)$ satisfy
$
   T_m=P_m+G_m, quad
   norm(P_m)=10 h^6 r^(-m-1), quad norm(G_m)<=2 s^(-m-1).
$
It follows uniformly for $m>=5$ that
$
  frac(norm(G_m),norm(P_m)) <=
        frac(1,5) (frac(11,10s))^6 (frac(11h,10s))^(m-5)
     <= frac(1,2) 2^(-(m-5)).
$
In particular none of these tensors vanishes anywhere on this
fixed ball. The choice of a nearby extra pole decouples the small
prescribed moments from the tail without any genericity argument.

All sites and $h$ are fixed from here on. Constants may depend on
them, on the chosen tensors and on $c$. They are independent of
$epsilon$, and independent of the tensor rank in the tail estimates.

#pagebreak()
= Subtracting the harmonic part of the tail

We verify explicitly that the estimate survives two derivatives.
For $k=0,1,2$, the identity
$
 h_(m+1)/h_m=sqrt((m+1)(2m+1))
$
follows by applying $Delta$ to $h_m^2 norm(x)^(-2m-2)$ and
using harmonicity of each component. Thus
$
  norm(nabla^k P_m)&<=C (m+1)^k norm(P_m), \
  norm(nabla^k G_m)&<=C (m+1)^k 2^(-m) norm(P_m).
$
Indeed each differentiation of a single pole costs at most
$C(m+1)$ on the fixed ball for these first two orders. For the
outer estimate sum the absolute single-pole bounds as on the
preceding page. Likewise derivatives of $1/norm(P_m)^2$ up to
order two cost a factor $C(m+1)$ per derivative by the explicit
radial power.

For $m>=5$ write
$
   t_m=frac(2 ⟨ P_m,G_m ⟩+norm(G_m)^2,norm(P_m)^2).
$
Then $1/4<=1+t_m<=9/4$ and the product rule gives
$norm(nabla^k t_m)<=C (m+1)^k 2^(-m)$ for $k=0,1,2$.
For $beta=1/(m+1)$ the function $a mapsto a^(beta/2)$ and
its first two derivatives are uniformly bounded on $[1/4,9/4]$.
Consequently
$
    f_m - frac((10h^6)^beta,r)
       = frac((10h^6)^beta,r) ((1+t_m)^(beta/2)-1)
$
has second derivatives bounded by $C(m+1)^2 2^(-m)$. The
subtracted function is harmonic. In particular on the fixed ball
$
   0 <= Delta f_m <= C (m+1)^2 2^(-m) quad "for all " m>=5 . quad (1)
$
A bound obtained by simply estimating second derivatives of the
full tensor power could lose this summability.


#pagebreak()
= The low orders on a shrinking ball

Take $R=epsilon^(5/2)$ and put $s=c R$. All derivatives through
any fixed finite order are bounded on the fixed ball, uniformly in
$epsilon$. On $B(0,2s)$ we have for $2<=m<=4$
$
    norm(T_m) asymp epsilon^(5-m), quad
    norm(nabla T_m)<=C epsilon^(4-m).
$
To see this, first bound the variation of $T_4$ by $O(s)$ using
the uniform bound for $T_5$. Then use
$nabla T_m=(h_(m+1)/h_m) T_(m+1)$ successively for $m=3,2$.
In every case the variation is $O(s epsilon^(4-m))$, negligible
compared with the specified central norm since $s=o(epsilon)$.

There are no tensor zeros of these three orders on the ball.
Twice differentiating the norm power there gives
$
    0<=Delta f_m <= C f_m
       frac(norm(nabla T_m)^2,norm(T_m)^2) <= C epsilon^(-2).
$
Indeed the first two derivatives of the norm power on unit tensors
are bounded, with the corresponding homogeneous bounds elsewhere,
and the components of $T_m$ are harmonic.

For the remaining case $m=1$, integration of the derivative bound
$norm(nabla T_1)<= C epsilon^3$ along radii yields
$
    sup_(B(0,2s)) f_1 <= C epsilon^(3/2) s^(1/2).
$
For a nonnegative continuous subharmonic $f$ one has
$
    (Delta f)(B(0,s)) <= C s sup_(B(0,2s)) f .
$
Test against a fixed smooth nonnegative cutoff at scale $s$, one
on the smaller ball and supported in the larger one, with Laplacian
bounded by $C/s^2$. This estimate includes the mass at zeros and
applies directly to $f_1$.

#pagebreak()
= Summation and range of the obstruction

Combine the last two pages. For any fixed $k>=0$,
$
    sum_(m>=1)(1+m)^k mu_(m)(B(0,s))
         <= C_k (epsilon^(3/2) s^(3/2)
                  + s^3 epsilon^(-2) + s^3).
$
At $s=c R$, division by $R^2$ gives $O(epsilon^(1/4))$,
$O(epsilon^(1/2))$ and $O(epsilon^(5/2))$, respectively.
Also $h=d(0)<=D(0)<=1$, which proves the theorem.

In fact the bound is still $o(R^2)$ for every
$s=o(R^(14/15))$. Indeed $R^(14/15)=epsilon^(7/3)$, and the
small-ball estimates are uniform for $s<=epsilon^(7/3)$.
Thus even enlargements by factors slowly tending to infinity
can fail to pay the original cost.

== Other measures

With reference strengths $b_i>=q_i$ let $B=sum_i b_i/d_i$,
$W_ell=((sum_i b_i/d_i^ell)/B)^(1/(ell-1))$ for $ell>=2$, and
$W_oo=1/d$. On the fixed ball $B$ has a uniform positive lower
bound and $W_ell<=1/d$ is uniformly bounded. Hence inserting
$(W_ell/B)^(1/(m+1))$ in every integral does not affect the result,
even if the reference strengths and powers vary with $m$.
For the positive ratio $norm(F)/V$ the same cutoff estimate gives
mass $O(epsilon^3 s^2)$, also negligible at the stated scales.

This example excludes a uniform *single-ball* lower estimate
using these measures. It supplies only one chosen regular
equilibrium. A larger region, or an estimate for several balls
together, could still pay the total squared length cost.
The construction does not impose equal charges, global regularity
or a positive lower bound for the size of the derivative.
