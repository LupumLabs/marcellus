#set document(title: "Confluent line counts and growth of Coulomb restrictions")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)

= Line counts with multiplicity and growth

The following are paper proofs. Fix $p>0$ and set $beta=(p+2)/2$.
Let $Q_i$ be $N>=1$ nonzero positive semidefinite real binary
quadratic forms, pairwise nonproportional. The numerators $L_i$
are real linear forms, not all zero. Consider
$
  f=sum_(i=1)^N L_i Q_i^(-beta) . quad (1)
$
On the real projective line we omit the zeros of the denominators.
Rescaling the representative multiplies every term by the same
nonvanishing factor. Orders can thus be measured in any local chart.

*Theorem 1.* There are at most $2N-1$ real projective zeros counted
with analytic multiplicity, including when some $Q_i$ have rank one.
For $N$ distinct collinear point charges with arbitrary nonzero signed
strengths and inverse-power potential of exponent $p$, the sum of
axial field orders is at most $N-1$. An exact identity also counts
all the off-axis equilibrium circles.

#link("https://arxiv.org/pdf/2608.28376#page=4")[Duan, Theorem 2.3]
proves the projective multiplicity bound for positive definite forms.
#link("https://arxiv.org/pdf/2609.00336#page=2")[Oliveira, Theorem 2]
covers arbitrary heights and distinct zeros. We use Oliveira’s
dual potential with derivatives at repeated target points. Tracking
the winding of each multipole handles all the multiplicities together.

*Theorem 2.* Normalize the affine chart at an ordinary point so
$Q_i (t,1)=1-2a_i t+(a_i^2+b_i^2)t^2$, $b_i>=0$ and
$a_i^2+b_i^2<=1$, absorbing the constant factor in $L_i$.
Write $f(t)=sum_(k>=0) c_k t^k$ using the branch at zero. Uniformly
over all profiles and all coefficients,
$
  abs(c_k) <= C^N (3/2)^k max_(j<2N) abs(c_j), quad k>=2N , quad (2)
$
where $C$ depends only on $p$. The bound applies to complex
numerators too. It gives at most $C N$ complex zeros with
multiplicity in $abs(t)<=1/4$ and a doubling bound of $C^N$ on real
intervals with a complex larger disk. It also bounds the total degree
of every limiting potential under shrinking linear substitutions by
$2N$, even for arbitrarily different rates of shrinkage.

#pagebreak()
= Winding of an axial gradient

Use coordinates $(a,b)$ in a real plane. All the dual potentials $H$
are real analytic off finitely many poles on the axis $b=0$, even
in $b$, and solve
$
  H_(a a) + H_(b b) + p H_b / b=0 . quad (3)
$
For $b=0$ the last term extends by continuity. The kernel
$((a-t)^2+b^2)^(-p/2)$ satisfies (3) by differentiation.

Put $r^2=a^2+b^2$ and introduce the homogeneous polynomials
$
  sum_(k>=0) Z_k (a,b) t^k
    =(1-2a t+r^2 t^2)^(-p/2).
$
They satisfy (3) by moving the pole to $1/t$ and expanding.
The axis coefficient $Z_k (1,0)>0$ follows from $(1-t)^(-p)$.
Every homogeneous polynomial solution even in $b$ of degree $k$
is a multiple of $Z_k$. Equating coefficients determines successive
even powers of $b$, with nonzero factors $2j(2j-1+p)$ for $j>=1$.

In polar coordinates write $Z_k=r^k Y_k (cos theta)$.
The binomial expansion shows that $Y_k$ has degree $k$.
Substitution into (3) gives
$
  ((1-u^2)^((p+1)/2) Y'_k (u))'
  =-k(k+p)(1-u^2)^((p-1)/2) Y_k (u).
$
Integration by parts gives orthogonality with the indicated positive
weight to all lower-degree polynomials. The boundary terms vanish
since $p>0$. Multiplying by the product of the linear factors at the
interior sign changes shows that there must be $k$ such changes, so
all roots are simple and interior.

Let $Y(theta)=Y_k (cos theta)$. On a circle the complex vector
$H_a+i H_b$ for $H=r^s Y(theta)$ is a positive factor times
$
  e^(i theta) (s Y + i Y').
$
For $s!=0$ it never vanishes there. The factor in parentheses crosses
the positive imaginary ray at the $k$ upward zeros of $Y$, each
clockwise for $s>0$ and counterclockwise for $s<0$. For $k=0$ it is
constant. Thus the winding is $1-k$ for regular multipoles $s=k>=1$
and $1+k$ for exterior multipoles $s=-p-k$.

#pagebreak()
= The index budget

At a critical point of a nonconstant $H$ let $j>=2$ be the first
nonconstant Taylor degree. On the axis this term is a multiple of
$Z_j$ by (3). Elsewhere the highest derivatives in (3) show that it
is a nonzero planar harmonic homogeneous polynomial. Both gradients
wind $1-j$ and are nonzero off zero, the planar harmonic case
following from the real part of a complex monomial. The leading term
controls the gradient on all small circles. Thus each critical point
is isolated and contributes $j-1$ units of negative index.

On a compact region whose boundary avoids zeros and poles, the
winding on its oriented boundary is the sum of the local indices
inside, poles included. Indeed remove small disks about these points
and integrate the closed angle differential of the nonzero gradient.
In particular a nonconstant polynomial solution of (3), even in $b$,
of degree $d$ has exactly $d-1$ units of negative index over the
whole plane, by its leading homogeneous part at infinity.

== Multipoles at finitely many poles

Consider a nontrivial real combination
$
 H(a,b)=sum_j sum_(h=0)^(m_j-1)
    w_(j h) partial_(t_j)^h ((a-t_j)^2+b^2)^(-p/2) quad (4)
$
for distinct real $t_j$, omitting inactive poles. At each pole the
highest active derivative $h_j$ dominates. The generating function
shows its leading term is a nonzero multiple of
$r^(-p-h_j) Y_(h_j) (cos theta)$ in local polar coordinates.
Hence the winding at that pole is $1+h_j<=m_j$.

At infinity expand the same kernel in powers of $t_j/r$ and
differentiate. Let $ell$ be the first degree for which the functional
$P mapsto sum_(j,h) w_(j h) P^((h)) (t_j)$ is nonzero on $t^ell$.
Such a degree exists by polynomial interpolation with multiplicities,
since divisibility by $product_j (t-t_j)^(m_j)$ gives injectivity below
degree $sum_j m_j$ and the dimensions agree.
The winding on a large circle is $1+ell$. All these expansions
converge with derivatives, so there are no critical points near
infinity or near the poles. Consequently
$
 sum_("critical points") (j_"Taylor"-1)
    = sum_("active poles") (1+h_j) - 1 - ell . quad (5)
$

#pagebreak()
= Applying the index budget

For collinear charges (4) uses only derivative order zero. At an
axial equilibrium the axial field order is precisely the first
nonconstant Taylor degree minus one, since $Z_j (1,0)!=0$.
The full field order agrees by rotational symmetry. Each off-axis
circle gives a reflected pair of critical points of the planar
potential. Thus (5) reads
$
 sum_"axis" k + 2 sum_"circles" k = N - 1 - ell ,
$
where $k$ is the gradient order on the meridian. The first exterior
moment $ell$ is computed from the signed strengths.
For $p=1$, Lean proves this identity in
#link("../proofs/Max/Hypotheses/PolyMax/Meridian/Orders/Balance.lean")[#raw("Meridian.Orders.balance")].

In that case #link("../proofs/Max/Hypotheses/PolyMax/Meridian/Weighted.lean")[#raw("Meridian.split_family")] proves that increasing any one charge by $s>0$ sufficiently small produces
at least $k$ distinct nearby meridian zeros at each of finitely many
off-axis zeros of spatial order $k$. At scale $s^(1/k)$ the normalized
equation tends to $z^k+c=0$ with $c!=0$. Its simple roots persist by
winding. Thus #raw("Meridian.weighted") deduces the strict bound $sum k<N$
over off-axis points from the distinct-point bound #raw("Meridian.count").
Both reflected points count in this sum.

== Repeated real target points

Suppose (1) has $2N$ zeros counted with multiplicities. Choose
distinct targets $t_j$ with required orders $m_j$ summing to $2N$.
Take a chart whose point at infinity avoids both the targets and
the denominator zeros. Each form becomes a positive multiple of
$
 R_i (t)=(a_i-t)^2+b_i^2, quad b_i>=0 ,
$
and the profiles $(a_i,b_i)$ are pairwise distinct. Use columns
$R_i^(-beta)$ and $(t-a_i) R_i^(-beta)$ and rows of evaluation of
derivatives of orders $0,...,m_j-1$ at $t_j$. The real square matrix
is singular by the numerator hypothesis. Take a nonzero left null
vector $w$ and form (4).

Differentiating (4) in $a$ gives the second column condition times
$p$, so $H_a (a_i,b_i)=0$. The first column condition gives
$H_b (a_i,b_i)=0$ when $b_i>0$, and $H_(b b) (a_i,0)=0$ when $b_i=0$.
In the latter case evenness supplies $H_b=H_(a b)=0$ and (3)
gives $H_(a a)=0$. The Taylor degree is at least three there.
These points all avoid the poles because the targets are in the
domain of (1).

Thus each off-axis profile supplies two negative-index points and
each axial one supplies at least two units at one point. Distinct
profiles give disjoint contributions. This requires at least $2N$
units in (5), which has at most $2N-1$. This contradiction proves
Theorem 1, including linear independence.

#pagebreak()
= Choosing a circle of controlled gradient

To make the interpolation quantitative we need a lower bound on
one whole circle. Let $H=sum_(k=1)^d u_k Z_k$ have real coefficients
and degree $d>=1$. All constants in the remaining estimates depend
at most on $p$, and may increase between occurrences. We claim
there is $1<r<5/4$ such that
$
  min_(a^2+b^2=r^2) norm(nabla H) >= C^(-d) max_k abs(u_k). quad (6)
$

Normalize $h(a)=H_a (a,0)$ by $max_([-1,1]) abs(h)=1$.
We use the elementary fact that for a polynomial bounded by one on
$[-1,1]$ of degree at most $d$, all coefficients and the maximum on
any fixed larger disk are bounded by $C^d$. Indeed the cosine
coefficients after substituting $cos theta$ are bounded by two, and
the recurrence of the cosine polynomials gives the disk bound,
hence the coefficient bound by Cauchy. Now
$
 [a^(k-1)] h=k u_k Z_k (1,0), quad
 Z_k (1,0)=product_(j=0)^(k-1) frac(p+j,1+j)>=min(1,p)^k .
$
Thus $max_k abs(u_k)<=C^d$. The generating function, differentiated
in the two coordinates and estimated on $abs(t)=1/4$, gives
$max_(a^2+b^2<=4) norm(nabla H)<=C^d$.

Identify the real plane with $w=a+i b$. List the gradient zeros $v$
with their negative index multiplicities. There are $d-1$ by page 3.
We can choose a radius in the indicated range with
$
  abs(h(r)), abs(h(-r)) >= C^(-d), quad
  product_v min(1,abs(r-abs(v))) >= C^(-d). quad (7)
$
For the axis polynomial, factor over $CC$. The normalization gives a
lower bound on $abs(h(plus.minus r))$ by the product over its roots
$xi$ of $abs(plus.minus r-xi)/(1+abs(xi))$. For each factor, including
those for the gradient zeros, the integral of the negative part of
its logarithm on $(1,5/4)$ is bounded by an absolute constant. This
follows from integrability of $-log abs(t)$ near zero and the ratio
being bounded below for large $abs(xi)$. Average the sum of these
nonnegative losses to get (7).

#pagebreak()
= From the axis to the rest of the circle

Write $G=H_a-i H_b$. Fix $z=a+i b$ on the chosen circle with $b>0$.
By reflection and (7) this is the only case left. Use a disk
$D$ centered at $z$ of radius $b/3<R<b/2$, avoiding zeros on the
boundary. The nearer of $plus.minus r$ on the axis is within $2 b$
of $z$. Apply the polynomial disk bound from page 5 on the real
line joining these points, starting on the centered interval of
radius $R/2$. By (7) this gives
$
  max_(abs(w-z)<=R/2) abs(G(w)) >= C^(-d) . quad (8)
$
The extrapolation factor is uniform even when $b$ is very small.

For each zero $v$ inside $D$ use the factor
$
 B_v (w)=frac(R(w-v),R^2-overline((v-z))(w-z)) .
$
Its modulus is one on the boundary and at most one inside.
Let $B$ be their product with the same multiplicities as in (7).
The quotient $G/B$ extends continuously and without zeros on the
closed disk. Indeed at an off-axis critical point of order $k$ the
leading term of $G$ is $c(w-v)^k$ with $c!=0$, by planar harmonicity
of the first nonconstant Taylor term.

Take a continuous logarithm $L$ of $G/B$. Off the zeros, (3) yields
$
  abs(overline(partial) L)=abs(frac(overline(partial) G,G))
    <= p / (2 abs(Im w))<=p/b .
$
Here $overline(partial)=(partial_a+i partial_b)/2$. The Cauchy
integral $A$ of $L$ on the boundary is holomorphic inside, with
$
  abs(L(w)-A(w)) <= p/(pi b) integral_D frac(d "area"(u),abs(u-w))
     <= 4p R/b <=2p .
$
This is the Cauchy–Pompeiu formula, obtained by Green’s theorem
after excising small circles at $w$ and the zeros. Continuity of
$L$ makes the extra boundary integrals vanish, and the estimate
extends across those zeros.

On the boundary $Re L<=d log C$. The comparison and the maximum
principle give $Re A<=d log C+2p$ inside. By (8) and $abs(B)<=1$,
$Re A>=-d log C-2p$ somewhere in the half disk. Apply Harnack to
the nonnegative harmonic difference from the upper bound, with
factor three at half radius. This gives $abs(G(z)/B(z))>=C^(-d)$.
At the center each factor has modulus $abs(z-v)/R$ with $R<1$,
so (7) bounds $abs(B(z))$ below by $C^(-d)$. This proves (6).

#pagebreak()
= Interpolating every later coefficient

Define $G_j (a,b)$ by the same generating function as $Z_j$, with
exponent $-beta$ in place of $-p/2$, and set $G_(-1)=0$.
Differentiation gives
$
  (Z_(j+1))_a=p(G_j-a G_(j-1)), quad
  (Z_(j+1))_b=-p b G_(j-1) .
$
For each profile let its two data on an even polynomial $H$ be
$H_a$ and $H_b/b$, using $H_(b b)$ on the axis. On the span of
$Z_1,...,Z_(2N)$, these $2N$ data give an isomorphism to $RR^(2N)$.
A nonzero kernel polynomial would have at least $2N$ units of
negative index from the profiles as on page 4, exceeding its budget.

Fix $k>=2N$ and interpolate the data of $Z_(k+1)$ by
$H=sum_(j=0)^(2N-1) u_j Z_(j+1)$. We claim
$
 max_j abs(u_j) <= C^N (3/2)^k .
$
Indeed on $a^2+b^2<=(5/4)^2$ the gradient of $Z_(k+1)$ is bounded
by $C(3/2)^k$ using the differentiated generating function on
$abs(t)=2/3$. Both linear factors of the denominator there are
bounded away from zero. If the claim failed for a sufficiently large
constant, (6) would give a circle enclosing the unit disk on which
$norm(nabla H)>norm(nabla Z_(k+1))$. On that circle $H-Z_(k+1)$ and
$H$ have the same gradient winding by linear homotopy. Yet the former
has at least $2N$ index units inside from the profiles and the latter
at most $2N-1$. This proves the claim.

The two data for $Z_(j+1)$ encode exactly the pair $(G_j,G_(j-1))$
by an invertible linear transformation at each profile, independent
of $j$. For the affine numerator $A_i+B_i t$, its contribution to
$c_j$ is $A_i G_j+B_i G_(j-1)$ at that profile. Consequently
$
 c_k=sum_(j=0)^(2N-1) u_j c_j ,
$
giving (2) after absorbing $2N$ into the constant. Repeated profiles
can first be combined. None of the estimates involves a lower bound
on their separation.

#pagebreak()
= Zeros in complex disks and doubling

Let $M(r)=max_(abs(t)<=r) abs(f(t))$ on complex disks around zero.
For $f$ nonzero, (2) and Cauchy’s estimate give
$
  0<M(1/2)<=C^N max_(j<2N) abs(c_j) <= C_1^N M(1/8).
$
If there are $J$ zeros with multiplicities on the closed quarter
disk, divide by the corresponding factors as on page 6, centered at
zero with radius $1/2$. By the maximum principle the quotient is
bounded by $M(1/2)$. Each factor has modulus at most $6/7$ on the
eighth disk, by the triangle inequality. Hence
$M(1/8)<=(6/7)^J M(1/2)$, proving $J<=C N$.

By the three-circle inequality the logarithmic slope on radii up
to $1/8$ is bounded by $C N$. Using also the displayed ratio gives
$
 M(R) <= (C R/r)^(C N) M(r) quad (0<r<=R<=1/2).
$
To replace the last maximum by real values, take the Taylor
polynomial through degree $j$ at zero. On $abs(t)<=r/16$ the error
is at most $16^(-j) M(r)$ by Cauchy. By the cosine polynomial
estimate on page 7 of #raw("maxwell-intrinsic.typ"), its value on
that complex disk is bounded by $3^(j+1)$ times its maximum on
the real diameter. The same recurrence used there gives the bound
on the whole disk. Thus
$
 M(r/16)<=3^(j+1) max_(-r<=t<=r) abs(f(t))
    +(3^(j+1)+1)16^(-j) M(r).
$
Choose $j=ceil(C' N)$ with a large enough constant to absorb the last
term by the ratio estimate. It follows that
$
 M(R) <= (C R/r)^(C N) max_(-r<=t<=r) abs(f(t))
    quad (0<r<=R<=1/2). quad (9)
$

For a real line through a field point take the length unit equal to
the nearest source distance. The denominator divided by its constant
term has the stated normalization, and any fixed projection of the
field has affine numerators. In particular (9) applies even when
the line contains sites. Applying it to rays separately also permits
real balls in any norm whose doubled ball stays within half the
nearest Euclidean distance.

#pagebreak()
= Shrinking linear substitutions

*Theorem 3.* Fix $N$ and $p>0$. At step $j$ take any signed
inverse-power potential $V_j$ of $N$ sites, any center $x_j$ at
positive nearest-site distance $d_j$, any real linear map
$T_j: RR^l -> RR^3$ with $l$ fixed, and any scalar $lambda_j$. Let
$
 s_j=norm(T_j)/d_j -> 0, quad
 P_j (X)=lambda_j (V_j (x_j+T_j X)-V_j (x_j)).
$
Suppose the $P_j$ are uniformly bounded on the real unit ball.
Then every subsequence has a further subsequence converging
uniformly on every compact complex set, with all derivatives, to a
polynomial of total degree at most $2N$. No bound on the ratios
between the singular values of $T_j$ is required.

== Proof

Omit steps with $T_j=0$, which already give the zero polynomial.
Suppress $j$ and write $P=sum_(k>=1) H_k$ in homogeneous layers.
For a real unit vector $u$, the derivative of $t mapsto P(t u /s)$
has form (1) in the normalization of Theorem 2. Indeed each site
distance squared after division by its constant term has quadratic
coefficient at most one, and the derivative numerator is affine.
The result also covers a vanishing derivative. Set
$
 A=max_(1<=k<=2N) max_(norm(u)=1) k abs(H_k (u)).
$
Since the derivative coefficients are $frac(k H_k (u),s^k)$, (2) gives,
for $s<=1$ and $k>2N$,
$
  k abs(H_k (u))<=C^N (3/2)^k s^(k-2N) A . quad (10)
$
Thus the tail on the real unit ball is at most $C_1^N s A$ for
$s<=1/3$. If $abs(P)<=B$ there, the first $2N$ layers together have
maximum at most $B+C_1^N s A$. Extracting coefficients on each real
diameter by the polynomial bound on page 5 yields
$A<=C_2^N (B+C_1^N s A)$. This bounds $A$ uniformly for all sufficiently
large steps since $N$ is fixed.

For a homogeneous polynomial of degree $k$ its complex unit ball
maximum is at most $C^k$ times its real unit ball maximum. Apply the
same disk estimate to $t mapsto H_k (u+t v)$ for $norm(u),norm(v)<=1$,
using homogeneity on the real interval and evaluating at $i$.
Consequently (10) makes the tail tend to zero on each fixed complex
ball. The analytic branches there exist for all large steps since
$s_j -> 0$. Extract a convergent subsequence of the bounded first
layers and apply Cauchy estimates for derivatives.
