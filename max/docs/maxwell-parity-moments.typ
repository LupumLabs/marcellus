#set document(title: "A central binomial obstruction for Coulomb parity moments")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.74in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let deg = link("maxwell-trace-obstruction.typ")[the complex degree theorem]
#let mom = link("maxwell-trace-moments.typ")[the moment law]
#let spin = link("maxwell-forests.typ")[spinor interpolation]
#let ref = link("maxwell-reference-signs.typ")[the agreement argument]
#let ii = math.upright("i")
#let card = math.op("card")
#let tr = math.op("Tr")
#let sgn = math.op("sgn")

= A central binomial obstruction for parity moments

A natural way to bound a signature is to exhibit a large
totally isotropic subspace. For several choices of parity at
once, can one do this just by selecting monomials? We show
a limitation at the scale $2^n n^(5/2)$ on the *actual*
Coulomb trace forms. The sites and strengths are common to
all choices of parity. On these same forms, linear combinations
of the monomials do better.

Take $n>=5$ distinct real sites $p_i$ in three dimensions,
with labels $0,...,n-1$. Use the full complex fiber $Z$ of
$
 Q_i (x)=(x-p_i) dot (x-p_i)=r_i^2 != 0, quad
 sum_i q_i (x-p_i)/r_i^3=0 .                                  quad (1)
$
The dot product is bilinear. All the lifts are simple and
their number is
$
 D=2^(n-3)(n-1)(9(n-1)(n-2)+16).
$
We use positive real strengths $q_i$. For a weight $W$
respecting conjugation, work on the real space of functions
$g:Z -> CC$ satisfying $g(overline(z))=overline(g(z))$.
It has real dimension $D$. Use the symmetric form
$
       (g,h)_W=tr(W g h)=sum_(z in Z) W(z) g(z) h(z) .
$
A real lift contributes $sgn W(z)$ to the signature. Each
conjugate pair contributes zero. A totally isotropic subspace
of dimension $d$ gives an absolute signature bound $D-2d$
when the weight is nonzero everywhere.

#pagebreak()
= The monomials and the result

For a triple $I$ of labels other than $0$, let $h_I$ be
signed height above its plane using a fixed unit normal.
Use all functions
$
 f_(I,b,a,S) = h_I (x)^b product_(i in I) r_i^(-a_i)
                                product_(i in S) r_i ,
 quad b in {0,1}, quad a_i in {1,2,3}, quad S subset.eq I^c .
                                                               quad (2)
$
These scalar coordinates use the two contacts and the three
radial orders per site of #spin. Their number is
$
             R=54 dot 2^(n-3) binom(n-1,3)=D-O(2^n n^2).
$
For a set $U$ of even size $u>=4$ take
$
 e_i=cases(1 & quad i in U,2 & quad i in.not U),
 quad W_U=product_i r_i^(-e_i).
$
Its real sign is the parity of the negative radii in $U$.

*Theorem.* There are sites in general position and a single
list of positive strengths giving a full fiber on which (2)
are independent. Simultaneously for every such $U$, any
totally isotropic subspace for $W_U$ spanned by a subset of
(2) has dimension at most
$
 frac(R,2)-2 binom(u-1,3) 2^(n-u) binom(u-4,(u-4)/2).          quad (3)
$
For $u>=delta n$ with $delta>0$ fixed the loss from half is
at least $c_delta 2^n n^(5/2)$ for large $n$. Yet the span
of (2) contains totally isotropic subspaces of dimension
$D/2-O(2^n n^2)$ for each of these forms. We also give
a version with a shifted detector.

#pagebreak()
= The specialization used in the proof

Assume no three sites collinear, no four coplanar and no
right triangle. For any label $j$ take $q_j=1$ and
$q_i=epsilon^6$ at every other site, the weak sites. We
recall the complete list from pages two to seven of #deg
for small $epsilon>0$. Put $l=n-1$.

#align(center)[
#table(columns: (auto, auto), inset: 6pt, stroke: 0.5pt + luma(175),
  [Limiting location], [Number of lifts],
  [A weak site], [$4 dot 2^(n-1) l$],
  [Two weak distances vanish off-site], [$2 dot 3^2 dot 2^(n-2) binom(l,2)$],
  [Three weak distances vanish], [$2 dot 3^3 dot 2^(n-3) binom(l,3)$],
)]
All are simple. At a weak site only its own radius tends
to zero, with order $epsilon^3$. In the other rows, for the set
$K$ of vanishing labels each $r_i/epsilon^2$ with $i in K$
tends to a finite nonzero $v_i$. The other radii have nonzero
limits $s_i$, with all their signs free. The two locations
for each $K$ are nonreal and conjugate.

When $K=I$ is a triple these locations are
$Y_±=c_I plus.minus ii R_I nu_I$, using circumcenter, circumradius
and the unit normal. At either one define $lambda_i$ by
$
             Y-p_j=sum_(i in I) lambda_i (Y-p_i).
$
The columns form a basis, with all $lambda_i!=0$. The
limiting force equation gives
$
           v_i^(-3)=-lambda_i/s_j^3 quad (i in I).             quad (4)
$
All three choices at each of these three slots occur
independently for each fixed choice of the exterior radii.

#pagebreak()
= Independence on one open set

Take $j=0$ and use just the third row as evaluation points.
There are $R$ such lifts. Multiply the column of each
$f_(I,b,a,S)$ by $epsilon^(2 sum_(i in I) a_i)$. At a limiting
triple other than $I$ at least one pole is missing, so that
entry tends to zero. At $I$ the entry tends to
$
        h_I (Y)^b product_(i in I) v_i^(-a_i) product_(k in S) s_k .
$
These square blocks are invertible. To see this, start with
a linear relation. Fix $Y$ and every $s_k$. Vary the three
cube choices in (4). The exponents $1,2,3$ occupy all
residue classes modulo three, so the three finite Fourier
transforms separate the choices of $a$. Remove the common
nonzero factor for each $a$.

Now vary all exterior signs. The sign characters separate
the subsets $S$, since the unsigned factors are nonzero.
Finally $h_I (Y_±)=plus.minus ii R_I$ separates the two choices
of $b$. This proves the claim even though the cube choices
in (4) depend on the sign at the strong site.

Invertibility persists for small positive $epsilon$ and in
a real open neighborhood of such strengths. The full fiber
condition holds in that neighborhood by the specialization
theorem. We may also keep exactly
$
                         2^n (n-1)                              quad (5)
$
real lifts. Indeed the two off-site rows stay nonreal.
At a weak site the four scaled choices solve
$v^4 (A dot A)=1$ in the limit, with $A$ a nonzero real field
from the strong site. Exactly two are real, and the simple
real branches persist. Each exterior signing contributes
these two.

#pagebreak()
= Which entries must be nonzero?

Fix $U$. Pair columns with the same $I,b$. To a triple of
exponents $a$ assign $a'$ by applying the following involution
at each site.
$
#table(columns: (auto, auto, auto, auto), inset: 6pt, stroke: 0.5pt + luma(175),
  [$a_i$], [$1$], [$2$], [$3$],
  [$a'_i$ in $U$], [$1$], [$3$], [$2$],
  [$a'_i$ outside $U$], [$3$], [$2$], [$1$])
$
Thus $mu_i=e_i+a_i+a'_i$ is three or six on $I$. Put
$
                  L=sum_(i in I) mu_i/3 .
$
For the exterior bits $S,S'$ leave those outside $U$
unchanged. In $U without I$ complement every bit if $L$
is even. If $L$ is odd, complement all but one bit $j$,
keeping that bit unchanged. We require nonvanishing for
*every* such $j$. There is at least one since $u>=4$.

Write $f,f'$ for the columns. The product $W_U f f'$ has
the form
$
   h_I (x)^(2b) product_(i in I) r_i^(-mu_i)
                         product_(k in.not I) r_k^(-m_k).      quad (6)
$
Outside $U$ the exterior exponents are zero or two. At
complemented bits they are zero. At the single unchanged
bit in $U$ in the odd case the exponent is one or minus
one. In the even case choose any $j in.not I$.

In both cases $3L+m_j$ is even and every other exterior
exponent is even. This is essential when adding the signs
at the two contacts.

#pagebreak()
= The leading term from a single triple

Use the specialization with this $j$ strong. We compute the
limit of the trace of (6) after multiplying by $epsilon^(6L)$.

At a weak site the growth exponent in $epsilon^(-1)$ is
at most $3 max_(i in I) mu_i < 6 L$. Indeed a maximum
of six forces $L>=4$, and a maximum of three gives $L=3$.
For a pair or triple $K$ other than $I$, the exponent
is at most twice the sum of the denominator orders on $K$. That
sum is strictly less than $3L$. At least one of the orders
on $I$ was lost, and each lost order is at least three
while any replacement costs at most two. The height stays
bounded in every chart. Thus only the branches at $I$
can contribute to the limit.

For each of $Y=Y_+,Y_-$, equation (4) gives the common limit
$
 C(Y) &= h_I (Y)^(2b) product_(i in I) (-lambda_i)^(mu_i/3) \
      &quad dot Q_j (Y)^(-(3L+m_j)/2)
                  product_(k in.not I union {j}) Q_k (Y)^(-m_k/2) .
$
There is no dependence left on the cube choices or the
exterior signs. The limit of the scaled trace is therefore
$
                27 dot 2^(n-3) (C(Y_+)+C(Y_-)).              quad (7)
$
The two numbers being added are conjugate. To show that
they do not cancel, we now choose the sites.

The use of different strong labels so far is only a way to
check individual functions of the strengths. Below we fix
one list of strengths for all the entries.

#pagebreak()
= One configuration works for every choice

Start with distinct points in a plane, with no three
collinear, no four concyclic and no right triangle. They
can be chosen successively by avoiding finitely many lines
and circles at each step. At these positions evaluate just
the expression (7).

The $lambda_i$ are the ordinary real barycentric coordinates
of $p_j$ in the triangle, since these coefficients represent
$p_j$ and sum to one. None vanishes. At both contacts,
$
 h_I (Y)^2=-R_I^2, quad Q_k (Y)=norm(c_I-p_k)^2-R_I^2
                                        quad (k in.not I).
$
The latter numbers are real and nonzero by nonconcyclicity.
Thus the two values of $C$ agree and are real and nonzero,
also for $b=1$. By continuity this gives nonvanishing of
(7) for all the finitely many entries and choices of $U$
simultaneously on perturbing the sites sufficiently little.
Choose one such perturbation with no four coplanar. This
is where we apply the full specialization theorem.

For these fixed sites each trace of (6) on full fibers is
one Laurent polynomial in the strengths by #mom. Indeed
move any positive power $r_j$ to $Q_j/r_j$. After that
the sum of denominator exponents is even and at least
eight. The numerator has degree at most three in
$(1,x,x dot x)$, so it can be homogenized to half that sum
using the first coordinate. By (7) every one of these
Laurent polynomials is nonzero.

Their common nonvanishing set is dense in the positive
orthant. Choose one point in it in the open neighborhood
on page four. This proves all the required entries are
nonzero on the same fiber, including those for parity sets
chosen after seeing that fiber.

#pagebreak()
= A loss on each of many disjoint blocks

Choose the least eligible bit when one is needed. The
pairing of page five is an involution. At most one column
from each two-cycle can belong to a totally isotropic
coordinate subspace. Fixed points, if any, are forbidden
by their own nonzero diagonal entry. Thus half is an upper
bound, even after setting aside any union of whole cycles.

Set aside the blocks with $I subset.eq U$ and all $a_i=1$,
for each fixed $b$ and choice of bits outside $U$. These
are unions of whole cycles. Here $L=3$ and there are
$m=u-3$ free bits, with $m$ odd. In each such block every
pair differing in exactly $m-1$ bits has nonzero entry,
since all choices of the unchanged bit work.

On the $2^m$ binary strings use the symmetric matrix $A$
with entry one at that distance and zero elsewhere.
For $m=1$ this is the identity. A sign character on $k$
bits has eigenvalue
$
                 (-1)^k (m-2k).
$
Indeed complementing every bit multiplies by $(-1)^k$,
then restoring one bit adds a minus sign for each of
the $k$ choices in the character. None of the eigenvalues
vanishes. By symmetry in $k,m-k$ and Pascal's identity
the signature is
$
  2 sum_(k=0)^((m-1)/2) (-1)^k binom(m,k)
          =2 (-1)^((m-1)/2) binom(m-1,(m-1)/2).
$
The selected indices span a totally isotropic coordinate
space for $A$, hence number at most its smaller index.
This loses the central coefficient from half in each
block. There are at least $2 binom(u-1,3) 2^(n-u)$ such
blocks since the anchor is omitted. This proves (3).
The stated order follows by Stirling's formula.

#pagebreak()
= The order is sharp for these weights

For $W_U$ itself we exhibit a coordinate subspace losing
at most a constant times the order in (3) when $u>=delta n$.
In (2) select every column with
$
                      card (S inter U)<=u/2-12 .
$
Fix two selected columns, now allowing any two triples.
In the product of the columns times $W_U$, write $m_i$ for
the net denominator exponent of $r_i$. Then
$
   -1 <= m_i <= 8, quad sum_i m_i >= 24.
$
Indeed the contributions outside $U$ are nonnegative, and
inside $U$ the two sets of exterior bits together subtract
at most $u-24$ from the initial $u$. At least $24-6=18$
labels in $U$ have no exterior bit in either set and are
in neither triple. Each of those has $m_i=1$.

If the total exponent is odd the trace vanishes by reversal
of all radii. Otherwise replace each $r_i$ in the numerator
by $Q_i/r_i$. Each replacement adds one to the numerator
degree in $(1,x,x dot x)$ and two to the denominator sum.
The initial numerator apart from radii was of degree at
most two, so homogenization as on page seven applies.
The maximum denominator exponent is still at most eight
and at least eighteen exponents are odd. The vanishing
criterion on page two of #mom applies since $18>2 dot 8$.

Thus the selected span is totally isotropic. For each triple
the free bits in $U$ number between $u-3$ and $u$. The
cutoff discards at most a constant number of central layers
from the lower half of that cube. Hence the chosen dimension
is at least $R/2-O(R/sqrt(u))$, as claimed. This matching
estimate concerns the unshifted weights only.

#pagebreak()
= With an agreement test

Let $E$ be any tested labels and $h(i)$ reference labels
outside $E$. At a real lift put $sigma_i=sgn r_i$. The
parity remaining in #ref after the reference correction
is
$
               product_(i in E) sigma_i sigma_(h(i)).
$
Indeed normalizing signs by the anchor leaves each pair
unchanged. This gives precisely $sgn W_U$ with $U$ the
labels occurring an odd number of times in these pairs.
Thus $u$ is even and $u>=card E$.
Assume $u>=4$ as in the theorem.

For any real test $B$ on the real lifts, extend it to the
other lifts respecting conjugation. Take $eta>0$ small
enough that $B-eta$ is nonzero on the real list and
$B-eta>0$ there at exactly the points with $B>0$.
For each required pair of columns the entry for the
shifted weight is
$
   tr(W_U B f f') - eta tr(W_U f f').
$
Its slope in $eta$ is nonzero by the theorem. Thus except for finitely many choices of $eta$,
(3) still holds, and we can ensure nonvanishing of the
weight on the full list as well. This works for any fixed
extension and simultaneously for any finite family of
tests with their extensions fixed before choosing the shift.

In particular one may use the test from #ref
with the ordinary distances in (1), extending arbitrarily
at any nonreal poles. Acceptance implies agreement, so
the number of accepted real lifts equals half the sum
of the signatures for $W_U$ and $W_U (B-eta)$. The bound
on coordinate subspaces applies separately to both for
generic small shifts. This application concerns the
unsoftened fiber and the indicated trace weights. It
makes no assertion about arbitrary positive rescalings
of those weights or the deformed system used in #ref.

#pagebreak()
= What changes for linear combinations?

Return to the very same sites and strengths. On a nonreal
pair $z,overline(z)$ the form for any weight respecting
conjugation is
$
                      2 op("Re")( W(z) g(z)^2 )
$
on the diagonal. One real line in this two-dimensional
space is isotropic. For example if $W(z)!=0$, take the
real span of a square root of $ii/W(z)$ in the $z$ slot
and its conjugate in the other slot. For weight zero any
line works.

Different pairs are orthogonal. By (5), taking one such
line for each gives dimension
$
                       (D-2^n (n-1))/2.
$
Intersect with the span of (2). The loss in dimension
is at most $D-R=O(2^n n^2)$. This gives the lower bound
claimed on page two. For $u$ at least a fixed positive
fraction of $n$ it strictly exceeds (3) for large $n$.

These examples have few real lifts compared with the
complex degree. They give no lower bound of central
binomial size on the true signature or on the number of
physical equilibria. They show why choosing individual
monomials, even with full knowledge of their entries and
freedom to vary the tested labels, can lose that much.
Adjoining another $O(2^n n^2)$ individual coordinates,
for instance all triples through the omitted anchor,
can increase the maximum selected dimension by at most
the number adjoined.

The construction of the larger subspace uses the known
number of conjugate pairs here. Finding a large subspace
on arbitrary fibers without first controlling the real
count remains open.
