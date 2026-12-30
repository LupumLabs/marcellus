#set document(title: "A signed count on one Coulomb orthant")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let sgn = math.op("sgn")
#let rank = math.op("rank")
#let sig = math.op("sig")
#let proj = math.bb("P")
#let bin = math.op("Bin")

= A signed count on one Coulomb orthant

Let $p_i in RR^3$ be $n>=1$ distinct sites and $q_i$ arbitrary
nonzero real strengths. Off the sites put
$ F(x)=sum_i (q_i (x-p_i))/norm(x-p_i)^3 . $

*Theorem.* The number of nondegenerate equilibria is at most
$ C 2^n n^(5/2) (1+log n) $
with an absolute constant $C$. The same estimate holds for all
isolated equilibria by the
#link(base+"Challenge/Bound.lean")[one-site regularization theorem].
It does not require that all equilibria be isolated.

*Method.* The polynomial equations for signed distance ratios account
for all sign choices together. With $m=n-1$ independent ratios the
two-block Bézout number is
$ M=2^n (9n^3+9n-2)/16 . $
The estimate above saves a factor of order $sqrt(n)/(1+log n)$
over this budget. Two ingredients are essential.

- A complex deformation completes the system to $M$ simple points.
  Conjugate pairs have zero signature. At real points a determinant
  multiplier gives the parity of the ratio signs. The signed sum
  against the sign of any polynomial of logarithmic bidegree costs
  only a central window in the binomial expansion.
- On the distance graph, a test of the same logarithmic bidegree
  detects the positive orthant using just four polynomial signs.
  The key inequality is the triangle inequality for two sites and
  the observation point, applied to ordered pairs of ratios.

On that orthant the parity is positive. Thus a signed estimate
counts every root there with the same weight. The physical strengths
themselves can have either sign. No estimates on the site separation,
charge ratios or inverse Jacobians enter the proof.

The proof concerns real roots of one sheet. It leaves the exponential
base unchanged. The final page records the role of the Lean files.

#pagebreak()
= A compact real problem

Fix an anchor $a$, take $t>0$, and use variables $(u,x)$ in the first
block, of dimension four, and $v_i$ for $i!=a$ in the second, of
dimension $m$. Set $v_a=1$ and
$ D_i=u+norm(p_i)^2+t^2-2 x dot p_i . $
For a fixed unit vector $e$ and a small constant vector $b$, use the
following equations in row order matching the variables:
$ u-norm(x)^2=0 , $
$ G=sum_i q_i v_i^3(x-p_i) - t (D_a-t^2)e-b=0 , $
$ D_i v_i^2-D_a=0 quad (i!=a). $
Their bidegrees are $(2,0)$, three times $(1,3)$ and $m$ times $(1,2)$.
On the real graph put $d_i=sqrt(D_i)$ and $d=d_a$. There are $2^m$
smooth branches over all $x$, with $abs(v_i)=d/d_i$.

*No real roots at infinity.* Homogenize separately in the two blocks,
using coordinates $X_0$ and $Y_0$. If $X_0=0$, the first row forces
$x=0$, so $u!=0$ and each homogenized $D_i$ equals $u$. The last
rows give $v_i^2=Y_0^2$, hence $Y_0!=0$. But the middle block then
equals $-t u Y_0^3 e!=0$. In the affine spatial chart all $D_i>0$,
so $Y_0=0$ is impossible there too. The real zeros in
$proj^4 times proj^m$ are therefore compact and affine.

*Reduction to simple real roots.* At $t=b=0$ the positive branch of
the middle block is $norm(x-p_a)^3 F(x)$ away from the sites.
Any finite selection of nondegenerate roots persists in disjoint
neighborhoods for all small $t,b$ by the implicit function theorem.
Fix $t>0$ small and choose $b$ arbitrarily small and regular for all
branches by Sard's theorem. The norm and ratio rows have invertible
derivative in $u$ and the ratios. Hence every real zero is simple
and the compact zero set is finite.

Alternatively, when the sites affinely span space one can keep $b=0$
and vary $q$ slightly. The columns $v_i^3(x-p_i)$ span at every point,
so parametric Sard applies on every branch. For $n>=4$ affine spanning
is obtained by a small preliminary perturbation retaining the selected
regular roots. The bounded cases $n<4$ also follow from the original
two-block count.

#pagebreak()
= Orientation and parity

Let $J$ be the full affine Jacobian determinant. There is a polynomial
$H$ of bidegree at most $(6,15)$ such that at every simple real zero
$ sgn(H J) = chi(v) := product_(i!=a) sgn(v_i) . $

Indeed set $r_i=x-p_i$ and use column vectors, so $r_i^T$ denotes a
row. Along any branch the scaled log derivative of the ratio is
$ D_a nabla log abs(v_i)=r_a -v_i^2 r_i . $
This includes the anchor. The derivative of $G$ along the graph,
multiplied by $D_a$, is
$ A=sum_i q_i v_i^3 (D_a I+3 r_i (r_a-v_i^2 r_i)^T)
     - 2 t D_a e r_a^T . $
Every entry has bidegree at most $(2,5)$. Set $H=det A$.

Place the three force rows first and the three spatial coordinates
first, making the same permutation in both blocks of the Jacobian.
Replace the three spatial columns by the graph tangents with spatial
parts given by the coordinate basis. These column additions preserve
the determinant. The norm and ratio entries of the new columns are
zero. The remaining auxiliary block is triangular with entries
$1$ and $2D_i v_i$. Thus
$ J D_a^3 = H product_(i!=a) 2D_i v_i . $
This proves the sign assertion and also shows $H!=0$ at these points.

== What a signed count must do

Write $Z$ for this finite set of real roots. Put
$ r=2(3(floor(log_2 n)+1)+2) . $
We will prove, uniformly for every real polynomial $P$ of bidegree
at most $(4r,16r)$ nonvanishing on $Z$, that
$ abs(sum_(z in Z) chi(v(z)) sgn(P(z))) <=
  C_0 2^n n^(5/2) (1+log n). quad (1) $
Before proving this estimate, we reduce the entire orthant problem
to a constant number of its instances.

#pagebreak()
= The ordered-pair detector

Choose the least odd integer $k>=3(floor(log_2 n)+1)+1$. Then
$ 2k<=r, quad (3/2)^(2k) >= 2^k > 2n^3 . $
Write $R_(i j)=norm(p_i-p_j)$. On the real graph define
$ T=sum_j v_j^k, quad
  Z_(i j)= d(2 v_j-v_i)-R_(i j) v_i v_j , $
$ Delta=2 n^2 (2d)^(2k) T^2 - sum_(i,j) Z_(i j)^(2k) . $

*Detector.* All ratios are positive exactly when $T>0$ and
$Delta>0$. Moreover $Delta$ is strictly negative on every other
branch at points where $T>0$.

To prove this, regard $d_i$ as the Euclidean distance in four
dimensions from $(x,t)$ to $(p_i,0)$. We have
$ R_(i j) <= d_i+d_j, quad d_i <= d_j+R_(i j). $
For positive ratios the first inequality and $d_i v_i=d$ give
$ -2d v_i <= Z_(i j) <= 2d v_j . $
Thus every $Z_(i j)^(2k)$ is at most $(2d)^(2k) T^2$, and both
tests are strictly positive.

Conversely take $v_i<0$ and $v_j>0$. The second triangle inequality
gives
$ d abs(v_i) + R_(i j) abs(v_i) v_j >= d v_j , $
hence $Z_(i j)>=3d v_j$. If $T>0$, then by oddness and Cauchy–Schwarz,
$ T^2 <= (sum_(v_j>0) v_j^k)^2 <= n sum_(v_j>0) v_j^(2k). $
Already the row of that one negative $i$ contributes
$ sum_j Z_(i j)^(2k) >= (3d)^(2k) T^2/n
   > 2n^2 (2d)^(2k) T^2 . $
This proves the claim. The use of ordered pairs is important when
a negative ratio is tiny compared to every positive one. Its site
distance supplies the missing factor. No cut into spatial regions
or approximation to a sign near zero is needed.

#pagebreak()
= From a square root to four polynomial signs

Expand the detector using $d^2=D_a$. We get
$ Delta=A_0 + d B_0, quad C_1=A_0^2-D_a B_0^2 . $
Here $A_0,B_0$ have bidegree at most $(k,4k)$, and $B_0$ has first
degree at most $k-1$ as its terms come from odd powers of $d$.
Thus $C_1$ has bidegree at most $(2k,8k)$. In particular each of
$T,A_0,B_0,C_1$ has bidegree at most $(r,4r)$.

Use the strict sign $s(x)=1$ if $x>0$ and $-1$ otherwise. At any
point where $Delta != 0$ we have
$ s(Delta) = (s(A_0)+s(B_0))/2 +
     s(C_1) (s(A_0)-s(B_0))/2 . $
For equal signs the first term gives the answer. For opposite signs
compare $abs(A_0)$ with $d abs(B_0)$. The convention at zero works
also for $A_0=0$ or $B_0=0$. If $C_1=0$ and $Delta != 0$ then the two
terms in $Delta$ have the same strict sign.

The positive orthant indicator on the whole graph is therefore
$ (1+s(T))/4 (1 + (s(A_0)+s(B_0))/2
    + s(C_1) (s(A_0)-s(B_0))/2 ) . $
When $T<=0$ the prefactor vanishes, so no tie in the last tests can
affect the result. On the finite sample $Z$ subtract from each test
a sufficiently small positive constant. None of its new values
vanish and its ordinary sign is the old strict sign. Products of
signs are now signs of products, all within bidegree $(4r,16r)$.

The sum of absolute coefficients after expansion is $3/2$, including
the constant term. Multiply by $chi(v)$ and sum over $Z$.
On the positive orthant $chi=1$, so the quantity obtained is exactly
the desired count. Applying (1) proves the theorem once the signed
estimate is established.

#pagebreak()
= Completing the complex sample

Use complex projective blocks of dimensions $4,m$ and the indicated
bidegrees. For each row of degree $(a',b')$ take a product of $a'$
real linear forms in the first homogeneous block and $b'$ in the
second. Use distinct factors in general position within each block,
including the hyperplane at infinity in the general position tests.

*Product model.* At a common zero each row needs a vanishing factor.
At most four first-block factors and at most $m$ second-block factors
can vanish. Thus there is exactly one per row and both bounds are
attained. Every choice of four first-block and $m$ second-block
factors, one per row, gives a distinct affine point and a nonsingular
Jacobian. For $m=0$ a linear form in the last block is just a nonzero
multiple of its homogenizing coordinate. The count is
$ M=[X^4] 2X (X+3)^3 (X+2)^m
   =2 sum_(k=0)^3 binom(3,k) 3^k binom(m,k) 2^(m-k) . $
Terms with $k>m$ are zero. Expansion gives the closed form on page one.

*Deformation.* Join the original system at parameter zero to this
model at parameter one by a complex affine pencil of coefficient
vectors. Except at finitely many parameters all solutions are simple
and affine. Indeed existence of a projective root at infinity, or
of an affine root with vanishing Jacobian, is a constructible condition
on the parameter. One can use the finitely many standard projective
charts and eliminate the variables, or apply the elementary
#link("maxwell-carriers.typ")[specialization argument on page two of the carrier note].
Each bad set is finite or cofinite. Both miss a neighborhood of one
by compactness and the implicit function theorem.

The number of complex roots is locally constant on the good set
by the same argument. This set is connected, so the number is $M$.
For good real parameters sufficiently near zero, all real roots
are exactly the nearby continuations of $Z$. Every limit of real
roots is a real projective solution of the original system, and there
are no real solutions at infinity. All original real roots are simple.
This argument does not require any control over the original complex
roots, which could even have positive-dimensional components.

#pagebreak()
= A signature from divided differences

Fix $P$ as in (1). At the real continuations the sign of $H P$ times
the new Jacobian equals the original $chi(v) sgn(P)$, by continuity.
At a fixed good real parameter near zero let $Z'$ be the full set of
$M$ complex roots. Add a small real constant to $H P$ to obtain $Q$
nonvanishing on $Z'$ without changing any of these real signs.

Write $f$ for the deformed affine system. Form a square matrix by
telescoping each $f_(i)(z)-f_(i)(w)$ in the individual coordinates
and dividing each summand by the corresponding $z_j-w_j$ as a
polynomial. Use the same coordinate order in every row, and write
$K(z,w)$ for its determinant times $Q(z)$. At distinct roots the
matrix kills $z-w$, so $K$ vanishes there. On the diagonal
$K(z,z)=Q(z)det D f(z)$.

A divided difference in a first-block coordinate costs one first
degree across both points together. The same holds in the second
block. Subtracting one per column from the sums of the row degrees
and then adding the multiplier degrees shows that every separated
monomial of $K$ has combined bidegree at most
$ (m+7+4r, m+24+16r) . $
Set $a_*=m+7+4r$ and $h=floor((m+24+16r)/2)$. Each such term has
at least one factor of bidegree bounded by $(a_*,h)$.

Let $E$ be the real vector space of complex weights on $Z'$ satisfying
$c_(overline(z))=overline(c_z)$. It has dimension $M$. The real
quadratic form
$ sum_(z,w in Z') c_z c_w K(z,w)=sum_(z in Z') c_z^2 K(z,z) $
is nonsingular. Each nonreal pair gives twice the real part of a
nonzero complex multiple of a complex square, with one sign of each
kind. Its signature is therefore exactly the sum in (1).

If $R$ is the rank of evaluations of polynomials of bidegree
$(a_*,h)$, the weights annihilating them have dimension $M-R$ and
form a totally isotropic subspace by the separated expansion.
Here real rank on conjugate-symmetric evaluations equals complex
rank by complexification. Each inertia index is at least $M-R$,
by projecting to the positive and negative spaces. Consequently
the absolute signature is at most $2R-M$.

#pagebreak()
= Bounding the truncated rank

In the bihomogeneous coordinate ring take the quotient in bidegree
$(a_*,h)$ by all row multiples of that degree. Its dimension bounds
the affine evaluation rank $R$ from above by homogenization.
A finite coefficient matrix for the row multiples depends polynomially
on the pencil parameter. A maximal nonzero minor at the product
model remains nonzero away from a finite set. Thus we may take the
parameter near zero so that $R$ is at most this quotient dimension
for the model itself.

*Splitting rule.* For an existing homogeneous ideal and one extra
row $L P_1$, first impose just the linear factor $L$, then add a
second budget imposing $P_1$ with the available degree reduced by
the degree of $L$. Indeed the kernel of further quotienting by $L$
is covered by multiplication by $L$ from the second quotient.
For a product row, choosing a factor spends the degrees of all
earlier factors in that row. Keep spatial factors first throughout.

Split the spatial quadratic, then the three $(1,3)$ rows. If $k$
of those three select a ratio factor, there are
$ 2 binom(3,k) 3^k $
choices. Now $k$ more spatial factors must be chosen and $m-k$ more
ratio factors. Any excess of chosen factors in a block kills the
budget while its remaining degree is positive, by general position.
The already selected ratio factors cost at most six ratio degrees
in skipped predecessors. The remaining spatial degree $x$ satisfies
$ m<=x, quad x+k<=m+c, quad c=7+4r . $
Indeed the skipped spatial costs so far are $k$ and possibly one.

Process the remaining $m$ binary rows, each with one spatial and
two ratio factors. With $l$ rows left, $k$ spatial slots left and
ratio degree $b$, the same bounds hold with $l$ in place of $m$.
If $b>0$, the three children have states
$ (l-1,k-1,b), quad (l-1,k,b), quad (l-1,k,b-1) , $
omitting the first if $k=0$. In the latter two states $x$ falls
by one, and in the first it stays fixed. Stop when $b=0$.
Only spatial polynomials then matter, of dimension at most
$binom(x+k,k)<=binom(l+c,k)$ after the selected linear equations.

#pagebreak()
= The central window

For $S(l,b)=sum_(i=0)^b binom(l,i)$ an upper bound for the preceding
recursion is
$ U(l,k,b)=binom(l,k) S(l-k,b)
   + (binom(l+c,k)-binom(l,k))2^l , $
taking the first term as zero when $k>l$. For $b=0$ it dominates the
terminal budget. For $l=0$, $b>0$, there is at most one dimension
if $k=0$ and none otherwise, by excess ratio factors.

For the induction step, the first term satisfies equality in the
three-child recursion by Pascal's identity. For $k>=1$ the difference
$E(l,k)=binom(l+c,k)-binom(l,k)$ satisfies
$ E(l,k)=E(l-1,k)+E(l-1,k-1) . $
This gives the required inequality for the second term, since
the two ratio children together cost $2^l E(l-1,k)$ and the
spatial child costs $2^(l-1) E(l-1,k-1)$. For $k=0$ the second
term vanishes.

Use $b<=h$ and sum over the first four rows. This gives
$ R<=2 sum_(k=0)^3 binom(3,k) 3^k U(m,k,h) . $
For $0<=k<=3$ and $m>=6$, by symmetry and the central binomial estimate,
$ S(m-k,h)<=2^(m-k) (1/2 + O((1+r)/sqrt(m))) . $
Indeed at most $O(1+r)$ additional coefficients beyond half the mass
occur, each bounded by $O(2^(m-k)/sqrt(m))$ by Stirling's formula.
The contribution from these first terms is at most
$ M/2 + O(2^m m^(5/2) (1+r)) . $
The remaining contribution is $O(2^m c (m+c)^2)$ by telescoping
the binomial differences for $k<=3$. Since $c=O(1+log n)$, the
signature bound $2R-M$ proves (1). Enlarging the absolute constant
covers bounded $m$ by the full budget $M$.

The argument uses the complete complex root count only on the
generic pencil. On an incomplete real sample the same isotropic
subspace estimate would give the weaker bound by $R$ on a positive
diagonal, losing the subtraction of $M$.


#pagebreak()
= The checked upper bound

Let $M_("iso")(n)$ here denote the largest number of isolated
equilibria with $n$ distinct sites and nonzero signed strengths,
with no restriction on the total charge. For $n>=1$ put
$
     h=2(3(floor(log_(2)(n))+1)+2).
$
The theorem
#link(base+"Challenge/Concentration.lean")[`concentration_bound`]
gives the explicit estimate
$
     M_("iso")(n)<=12 dot 2^n n^2 (floor(sqrt(n))+1)(h+2).
$
For $n>=4$, `concentration` retains the truncated dimensions
and `concentration_sharp` bounds them with explicit lower-order
terms. The uniform estimate above uses the latter for $n>=2^18$
and a separate bound below that threshold. All three statements
concern the maximum, so one may change arrays before applying
the signed count.

The formal proof uses an extremizer which spans space and
has nonzero total charge when $n>=4$. On such arrays the
#link(base+"Sheet/Imbalance.lean")[physical estimate] keeps the
$n$ extra positive points near the poles and one from infinity
after #link(base+"Sheet/Soft.lean")[softening].
It only needs regularity for the physical roots being counted.
#link(base+"Sheet/Orthant.lean")[The sign test] uses the
#link(base+"Sheet/Orthant/Moment.lean")[logarithmic order] $h$.
The comparison is first made before simplification at the level of
#link(base+"Sheet/Relative/Window.lean")[finite binomial sums].

This check gives an absolute bound for every $n$. A saving of a
power of $n$ in front of $2^n$ leaves the central problem open.
The #link("../proofs/POLYMAX_CHALLENGE.md")[challenge guide]
states a necessary and sufficient bound on how much of the real
degree can concentrate on one signing.
