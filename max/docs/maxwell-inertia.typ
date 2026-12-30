#set document(title: "Inertia and branch count on a positive ratio sheet")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.5pt, lang: "en")
#set par(leading: 0.73em, spacing: 1.01em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let base = "../proofs/Max/Hypotheses/PolyMax/"
#let rank = math.op("rank")
#let diag = math.op("diag")
#let sym = math.op("sym")
#let ii = math.upright("i")

= Inertia and branch count on a positive ratio sheet

Dividing out the ratio pivots in the softened Coulomb equations gives
a small rational determinant. It vanishes between distinct roots, and
a polynomial of fixed bidegree makes its diagonal positive at all simple
roots with positive ratios. Can one then bound the positive index of the
kernel on the surrounding graph? Such a bound would also count the roots.

There is an exponential obstruction to this approach. It already occurs
on a line in physical space. All charges will be positive and equal.

*Convention.* A real kernel has rank at most $r$ if it is a sum of $r$
products $a(x)b(y)$. Its positive and negative indices, when symmetric,
are the suprema of the numbers of strictly positive and strictly negative
eigenvalues on finite samples. We count eigenvalues with multiplicity.
A multiplier acts entry by entry. Write
$ sym K(x,y) = (K(x,y)+K(y,x))/2 . $

*Theorem.* For each $m>=1$ there are examples whose reduced determinant
on the line is $S(x,y)=c(x)L(x,y)$ with $c(x)>0$ and $L$ symmetric.
On every nonempty open interval the following thresholds are exact.

- For a real symmetric multiplier $P$ with nowhere zero diagonal,
  the minimum rank making either index of $P L$ finite is $2^m$.
- For an arbitrary real multiplier $W$ with nowhere zero diagonal,
  the minimum rank making either index of $sym(W S)$ finite is $2^(m-1)$.

The multipliers need no regularity. At the thresholds the resulting
symmetric kernels can even have finite rank. The examples have $n=m+1$
sites, or $n=m+3$ with a whole line satisfying the two transverse
force equations. In the second case we can center the interval on a
simple root, and the sites have full affine span.

The lower bounds use a general fact about Loewner kernels. Bounded
one-sided inertia after a finite-rank weighting limits the number of
branches accessible by continuation in the upper half-plane. The
proof begins on page five.

*Scope.* The multipliers here are fixed on the interval, before taking
samples. The theorem concerns the ambient graph and gives no lower
bound on the number of roots. The appendices treat several classes of weights chosen after sampling.

#pagebreak()
= The reduced determinant

Fix $t>0$, sites $p_i in RR^3$, strengths $q_i$ and an anchor $j$.
Write $e_0,e_1,e_2$ for the coordinate vectors. Use variables $u in RR^3$,
$h in RR$ and $v_i in RR$ for $i!=j$, setting $v_j=1$. Put
$
 D_i=h+norm(p_i)^2+t^2-2 p_i dot u .
$
The equations, in force, norm and ratio order, are
$
 G &= sum_i q_i v_i^3 (u-p_i) - t(D_j-t^2)e_0 = 0, \
 H_0 &= h-norm(u)^2 = 0, quad R_i=v_i^2 D_i-D_j=0 quad (i!=j).
$
On the positive graph set $h=norm(u)^2$ and $v_i=sqrt(D_j/D_i)$.
The squared distances $D_i=norm(u-p_i)^2+t^2$ are positive.

== A fixed order of divided differences

Use two points $X,Y$ on this graph, writing $Delta$ for the first
value minus the second. For each row take the following linear form
on formal increments $(d u,d h,d v)$, with $d v_j=0$. Use the column
order $u,h,v$ and put $d D_i=d h-2p_i dot d u$.
$
 d H_0 &= d h-(u(X)+u(Y)) dot d u, \
 d R_i &= B_i d v_i+v_i (Y)^2 d D_i-d D_j, \
 d G &= A(X)d u+sum_(i!=j) q_i C_i (u(Y)-p_i)d v_i -t e_0 d D_j,
$
where
$
 B_i &= D_i (X)(v_i (X)+v_i (Y)), quad A(X)=sum_i q_i v_i (X)^3, \
 C_i &= v_i (X)^2+v_i (X)v_i (Y)+v_i (Y)^2 .
$
Evaluating at the actual increments $Delta$ gives the differences of
the rows by direct multiplication. At $X=Y$ these are their derivatives.

The auxiliary block in $h,v$ is lower triangular with diagonal
$1,(B_i)_(i!=j)$, all positive. Solve $d H_0=d R_i=0$ for $d h,d v$
and substitute in $d G$. Denote the resulting three by three matrix
by $T(X,Y)$ and its determinant by $S(X,Y)$. In particular, for distinct roots $T(X,Y)$ kills the nonzero difference
of their spatial variables. The full determinant is
$S(X,Y) product_(i!=j) B_i$ by block elimination.

#pagebreak()
= An exact Loewner kernel on a line

Take $m$ axial sites $a_i e_0$ with distinct positive $a_i$. Add $k$
sites in the $e_1,e_2$ plane, each of radius $b$, where $0<b<=t$. Use either
$k=1$ with site $b e_1$ or $k=3$ at the vertices of a centered equilateral
triangle. Choose the anchor among these $k$ sites. Take every $q_i=1$.
For $u=x e_0$ let $X$ be its positive graph point. The $k$ extra sites
have common squared distance $D(x)$ and unit ratio. Thus
$
 D(x)&=x^2+b^2+t^2, quad v_i (x)=sqrt(frac(D(x),(x-a_i)^2+t^2))
      quad (1<=i<=m), \
 A(x)&=k+sum_(i=1)^m v_i (x)^3, \
 f(x)&=G(X) dot e_0=k x+sum_(i=1)^m (x-a_i)v_i (x)^3-t(x^2+b^2).
$
The transverse force is constant, equal to minus the sum of the extra
sites. Take $Y$ from $y e_0$ in the same way. Each extra site has
$d v_i=(p_i-p_j) dot d u / D(x)$, also true at the anchor.
The axial sites contribute no transverse term to the sum with $C_i$.
The last two rows of $T$ therefore act only on transverse increments,
with block
$
 B(x)=A(x)I_2 - frac(3,D(x)) sum_("extra " i) p_i (p_i-p_j)^top
$
in transverse coordinates. For one extra site this is $A(x) I_2$.
For three, their sum is zero and their outer products sum to
$(frac(3 b^2,2)) I_2$. The block is positive definite since
$frac(9 b^2,2D(x))<=9/4<3$.

The first column is determined off the diagonal by
$T(X,Y) (x-y)e_0=G(X)-G(Y)$, since the actual auxiliary increments
solve the auxiliary equations. By continuity this gives
$
 S(x,y)=c(x)L_f (x,y), quad c(x)=det B(x)>0,                   quad (1)
$
$
 L_f (x,y)=frac(f(x)-f(y),x-y) quad (x!=y), quad L_f (x,x)=f'(x).
$
Here and below we abbreviate $S(X,Y)$ to $S(x,y)$. Set $L=L_f$.

#pagebreak()
= Counting the branches and clearing the radicals

Start at any real interval. Continue each $v_i$ from its positive branch
into the upper half-plane with the $m+1$ points $a_i+ii t$ and
$ii sqrt(b^2+t^2)$ removed. A small loop around
$a_i+ii t$, reached and left by the same path, reverses just $v_i$.
Its square has a simple pole there and the other squares are holomorphic
and nonzero. Thus the continuations give all $2^m$ sign choices in $f$.
They are distinct as germs. In an alleged equality, reverse a single
sign where the two choices differ and subtract the previous equality.
This would give $4(x-a_i)v_i (x)^3=0$ identically.

The branch bound proved below now gives the first lower bound. For the
second use
$
 P(x,y)=(c(x)W(x,y)+c(y)W(y,x))/2 .
$
Then $sym(W S)=P L_f$, $P(x,x)!=0$, and $rank P<=2 rank W$.

== Matching upper bounds

Use the symmetric multiplier
$
 P_0 (x,y)=product_(i=1)^m (v_i (x)+v_i (y)).
$
It has positive diagonal and rank at most $2^m$ by expansion. In
$P_0 L_f$, splitting each difference of $(x-a_i)v_i (x)^3$ leaves
only separated terms and multiples of
$
 frac(v_i (x)^2-v_i (y)^2,x-y).
$
Indeed the factor $v_i (x)+v_i (y)$ pairs with the difference of the
ratios after factoring the difference of cubes. The displayed kernel
has finite rank since $v_i^2$ is rational without real poles. After
clearing its two denominators the numerator is a polynomial divisible
by $x-y$. All identities extend to the diagonal by continuity, and
finite rank is preserved under finite sums and products.

Each term of the expansion of $P_0$ is paired with its transpose by
taking the complementary subset. Sum just the terms using $v_1 (x)$,
double the sum, and divide by $c(x)$ to obtain $W$. Its diagonal is
positive, its rank is at most $2^(m-1)$ and $sym(W S)=P_0 L_f$.

#pagebreak()
= The branch bound for weighted Loewner kernels

Let $f$ be real analytic on a nonempty open real interval $I$, and let
$P$ be real symmetric of finite rank $r$, with $P(x,x)!=0$ throughout
$I$. Use the divided difference $L_f$ from (1).

*Branch bound.* Suppose $P L_f$ has finite positive or finite negative
index. Then the germ of $f$ from $I$ admits at most $r$ distinct germs
at any one point reached by analytic continuation in the open upper
half-plane.

Start just above the interval using its local holomorphic extension.
One can change the starting location along $I$, since the extension
along any compact subinterval allows a connecting path just above it.
Only continuations along paths inside the upper half-plane are counted.
The bound concerns germs, even when several branches have the same
value at the chosen point.

We prove this by obtaining a polynomial relation in $f$ of degree at
most $r$ with single-valued holomorphic coefficients on that half-plane.
For the examples on page three, the punctures are strictly inside that
half-plane because $t>0$. Branching only at boundary points would
give no such lower bound. No analytic extension is assumed of the
multiplier.

== Reduction to bounded data on a dense set

Change $P$ to $-P$ if necessary so that $K=P L_f$ has finite negative
index. Write
$
 P(x,y)=V_x^top J V_y, quad V_x in RR^r,
 quad J=diag(plus.minus 1,dots,plus.minus 1).
$
Indeed give the free real span of the point symbols the form with
matrix $P$. The quotient by its radical has dimension $r$, since its
image under pairing with point symbols is the span of the kernel
sections. That span has dimension equal to the minimum number of
separated products, by expanding in a basis. Diagonalize on the quotient.

There is a nontrivial compact subinterval $I_0$ and a dense subset
$E subset.eq I_0$ on which, for some $M_0<infinity$,
$
 norm(V_x)<=M_0, quad abs(V_x^top J V_x)>=1/M_0.                 quad (2)
$
In fact the sets satisfying (2) for positive integer $M_0$ cover $I$.
By the Baire category theorem one of their closures contains an open
interval. Choose $I_0$ strictly inside it and use the corresponding set
there. This step allows completely arbitrary real functions as weights.

#pagebreak()
= Removing the finite negative part

Work only on $E$. The kernel $K$ is bounded here by (2) and the
mean value theorem. Again use the free real span of point symbols,
this time with form $K$. Choose vectors $c_1,dots,c_d$ spanning a
negative definite subspace of largest dimension, with
$K(c_i,c_j)=-delta_(i j)$. Here $d$ is finite since any finite family
uses only finitely many point symbols. The case $d=0$ is allowed.

Put $g_x=(-K(x,c_j))_(j=1)^d$. The orthogonal complement of the
negative subspace is nonnegative by maximality. Projecting there
and quotienting by the radical gives a Gram representation
$
 K(x,y)=⟨X_x,X_y⟩ - g_x^top g_y .
$
Explicitly $X_x$ is the class of $x-sum_j (g_x)_j c_j$ with $x$
denoting its point symbol. Extend $X,g$ linearly on the free span.
We have
$
 X(c_j)=0, quad g(c_j)=e_j.                                  quad (3)
$
Both $g_x$ and $X_x$ are uniformly bounded since the $c_j$ have finite
support, $K$ is bounded, and $norm(X_x)^2=K(x,x)+norm(g_x)^2$.
Complete and complexify the Gram space to a Hilbert space $cal(H)$.
Use inner products linear in the first entry.

== A contractive map

Set $zeta_x=(x-ii)/(x+ii)$, and put
$
 Y_x &=(x+ii)X_x, quad G_x=(1-ii x)g_x, quad U_x=f(x)J V_x, \
 R_x &=(V_x-ii U_x,G_x), quad S_x=(V_x+ii U_x,-zeta_x G_x).
$
The input and output vectors below have equal Gram matrices,
$
                 (zeta_x Y_x,R_x) |-> (Y_x,S_x).               quad (4)
$
Indeed $U_x^top V_y-V_x^top U_y=(x-y)K(x,y)$ and
$(1-zeta_x overline(zeta_y))(x+ii)(y-ii)=-2ii(x-y)$.
Since $G_x=-ii(x+ii) g_x$, we get
$
 ⟨R_x,R_y⟩-⟨S_x,S_y⟩
  &= -2ii(x-y)(K(x,y)+g_x^top g_y) \
  &= (1-zeta_x overline(zeta_y))⟨Y_x,Y_y⟩ .
$

Extend (4) linearly and continuously on the closed input span, and
by zero on its orthogonal complement. This gives a contraction $T$
on $cal(H) ⊕ CC^(r+d)$ which is isometric on the input span.

#pagebreak()
= Interpolation from inside the disk

Write $T=mat(A,B;C,D)$ in the Hilbert and finite-dimensional blocks.
For $abs(z)<1$ the inverse in
$
 M(z)=D+z C(I-z A)^(-1)B
$
exists by the geometric series. This matrix is holomorphic. For any
$R in CC^(r+d)$ and $u=(I-z A)^(-1)B R$ we have
$
 T(z u,R)=(u,M(z)R), quad
 norm(M(z)R)^2+(1-abs(z)^2)norm(u)^2<=norm(R)^2.              quad (5)
$
In particular $M$ is contractive.

On approaching the unit circle radially,
$
 sup_(x in E) norm(M(rho zeta_x)R_x-S_x) -> 0
                 quad "as " rho ↗ 1 .                  quad (6)
$
To see this, set $z=rho zeta_x$ and take $R=R_x$ in (5).
By the first component of (4),
$(I-z A)(Y_x-rho u)=(1-rho)Y_x$. The second component gives
$
 S_x-M(z)R_x=zeta_x (1-rho)C(I-z A)^(-1)Y_x .
$
For any $Y$, contractivity on vectors $(Y,0)$ yields
$norm(C Y)^2<=norm(Y)^2-norm(A Y)^2$. Summing the telescoping
inequality over iterates and using Cauchy–Schwarz gives
$
 norm(C(I-z A)^(-1)Y)
 <= (sum_(ell>=0) rho^(2ell))^(1/2)
    (sum_(ell>=0) norm(C A^ell Y)^2)^(1/2)
 <= frac(norm(Y),sqrt(1-rho^2)).
$
The bound on $Y_x$ proves (6). We do not need a general theorem on
boundary values, nor any continuity of the vectors on $E$.

== The finite matrix pencil

Use block sizes $r,d$ in $M$ and define
$
 Q(z,w)= M(z) mat(I-ii w J,0;0,I)
              - mat(I+ii w J,0;0,-z I).
$
Its lower right block is $M_(22)(z)+z I$. By (6), uniformly on $E$,
$
 Q(rho zeta_x,f(x))(V_x,G_x) -> 0 .                          quad (7)
$
The extra term $(rho-1)zeta_x G_x$ also tends to zero uniformly.

#pagebreak()
= Why the correction block can be eliminated

We claim that
$
             b(z)=det(M_(22)(z)+z I)
$
is not identically zero. For $d=0$ this determinant is one.
Otherwise suppose the block is everywhere singular. Then it has a
bounded holomorphic kernel vector $a(z)$ which is not identically zero.
Indeed take a maximal nonvanishing minor, meaning one of the largest
size among the minors that do not vanish identically. Add one more
column and take the signed vector of maximal minors on those rows and
columns, extended by zeros. Expansion by a row shows that every row
kills it. The original minor is one of its entries. If the block is
identically zero, use a constant basis vector instead.

Apply (5) with $R=(0,a(z))$. Then $M(z)R=(ell(z),-z a(z))$ and
$
 norm(ell(z))^2 <= (1-abs(z)^2) norm(a(z))^2 .
$
By the maximum modulus principle on expanding concentric disks,
$ell$ vanishes identically. We now have
$
 T(z u,0,a(z))=(u,0,-z a(z)).
$
Take inner products with (4). This preserves the inner product even
though the new vector need not be in the input span, since $T$ is the
isometry there extended by zero on the orthogonal complement. We get
$
 (1-z overline(zeta_x)) ⟨u,Y_x⟩
   =(1-z overline(zeta_x)) ⟨a(z),G_x⟩ .
$
Cancel the nonzero factor. Since $G_x=-ii(x+ii)g_x$, this gives
$⟨u,X_x⟩=ii ⟨a(z),g_x⟩$.
Taking the finite real combinations $c_j$ in (3) shows that every
component of $a(z)$ vanishes for every $z$, a contradiction.

== The minor to be continued

Let $ell_0$ be the maximum rank of $Q(z,w)$ over $abs(z)<1$, $w in CC$.
It is positive. This follows from $b$ for $d>0$. For $d=0$, the
constant and linear coefficients of $Q$ cannot both vanish since
$J$ is invertible. Choose an $ell_0$ by $ell_0$ minor $p(z,w)$ that is
not identically zero. Its degree in $w$ is at most $r$ because only
the first $r$ columns involve $w$.

#pagebreak()
= Isotropy at a point of maximum rank

We will show
$
  sup_(x in E) abs(b(rho zeta_x)p(rho zeta_x,f(x))) -> 0
            quad "as " rho ↗ 1.                            quad (8)
$
Otherwise choose a sequence $rho ↗ 1$, $x in E$ on which this product
stays bounded away from zero. Pass to a subsequence along which
$
 x->x_star, quad rho zeta_x -> z_star, quad M(rho zeta_x)->M_star,
 quad V_x -> V_star, quad G_x -> G_star .
$
The star denotes a limit. This uses only compactness of $I_0$, (2),
and boundedness in fixed finite dimensions. Let $w_star=f(x_star) in RR$.
We have $abs(z_star)=1$ and $M_star$ is a contraction.

Write $Q_star (w)$ for the pencil with $M_star,z_star$ in place of $M(z),z$.
Its rank never exceeds $ell_0$ by passage to the limit of the larger
minors. At $w_star$ its rank is exactly $ell_0$, and the lower right block
$D_star=M_(star,22)+z_star I$ is invertible, by the choice of sequence.
By (7), $Q_star (w_star)(V_star,G_star)=0$ with $V_star^top J V_star !=0$ by (2).

The last $d$ rows determine the last $d$ coordinates uniquely from
the first $r$. Substituting this solution into the first $r$ rows gives
$
   N(I-ii w J)-(I+ii w J), quad
   N=M_(star,11)-M_(star,12)D_star^(-1) M_(star,21) .
$
Here $N$ is contractive. For any vector $u$, set
$g=-D_star^(-1)M_(star,21)u$. Then $M_star (u,g)=(N u,-z_star g)$, so the
$g$ terms cancel in the norm inequality.

Consequently the reduced pencil kills $V_star$ at $w_star$. Its rank
is $ell_0-d$ throughout a complex neighborhood of $w_star$ since the
full pencil retains rank $ell_0$ and the eliminated block has rank $d$. Its kernel therefore
has a continuous local section $v(w)$ with $v(w_star)=V_star$.
Indeed freeze the free entries at their given values and solve the
independent rows using an invertible minor. For rank zero use a
constant section. Consequently
$
 0 <= norm((I-ii w J)v)^2-norm((I+ii w J)v)^2
   =4 (Im w) ⟨J v,v⟩.
$
Approaching $w_star$ from above and below gives $V_star^top J V_star=0$.
This contradiction proves (8).

#pagebreak()
= Continuation and the branch count

The Cayley map $z=(x-ii)/(x+ii)$ takes the open upper half-plane
onto the unit disk. Use its inverse to regard $f$ as a holomorphic
function $tilde(f)(z)$ near the arc corresponding to $I_0$.
Real analyticity and compactness give such a neighborhood by gluing
local extensions. On the inner side of this arc consider
$
                 b(z) p(z,tilde(f)(z)).
$
The coefficients of $p$ are bounded on the disk, being fixed
polynomials in the entries of $M$ and in $z$. Also $b$ is bounded.
Therefore (8) still holds with $f(x)$ replaced by
$tilde(f)(rho zeta_x)$, since the change tends to zero uniformly on
the compact arc. The resulting expression is continuous in $x$
for each fixed $rho$ sufficiently close to one. As $E$ is dense in
$I_0$, the convergence to zero holds uniformly over the entire arc.

The holomorphic function thus extends continuously by zero at the
open arc. It vanishes identically near that arc on the inner side.
For instance, flatten the arc by the inverse Cayley map and extend
by zero across the interval. The extension is holomorphic by Morera's
theorem, splitting triangles at the real axis and taking limits from
each side. The identity theorem now applies.

Since $b$ is not identically zero,
$
           p((x-ii)/(x+ii), f(x)) = 0
$
on an open set immediately above $I_0$. The coefficients in this
relation extend holomorphically throughout the open upper half-plane
and are single-valued. They are not all identically zero. The relation
therefore persists under every allowed continuation of $f$.

If there were $r+1$ distinct germs over one point, take representatives
on a common disk. Move slightly within it to avoid the zero sets of all
pairwise differences and of one nontrivial coefficient. At that point
a nonzero polynomial of degree at most $r$ would have $r+1$ distinct
zeros. This proves the branch bound.

The use of a maximal minor in (8) matters. The determinant of the full
pencil could vanish identically, leaving no polynomial relation at all
from that determinant alone.

#pagebreak()
= Roots and diagonal signs

For $k=3$ the transverse force is identically zero on the chosen
line. To obtain a simple root, first set all $a_i=b=0$ as a limiting
configuration with fixed $t>0$. All ratios are one and
$
                 f(x)=(m+3)x-t x^2 .
$
The zero at $x=0$ is simple. The formula for $f$ on page three is
smooth in the site parameters near this limit. The implicit function
theorem gives a real zero with $f'!=0$ for all sufficiently small
positive $b$ and sufficiently small positive distinct $a_i$.
The transverse block stays positive definite. By (1) and the auxiliary
pivots, the lifted root has invertible full Jacobian. The
sites span space, since the three extra sites span the transverse plane
and there is a site outside it.

The two inertia thresholds apply in every open interval about this root.
On a sufficiently small interval about it, $f'>0$ throughout. For $k=1$ the nonzero transverse
force precludes a root on the line, but the same thresholds hold there.

== Which orientation is being tested?

On the graph put $D_j=D_j (X)$. Multiply each spatial tangent column
by $D_j$ before applying the derivative of the force rows. In direction
$e_ell$, the increments of $u,h$ are $D_j e_ell, 2D_j u_ell$. Differentiating
the ratio rows gives
$
 d v_i=v_i ((u-p_j)_ell-v_i^2 (u-p_i)_ell).
$
Substitution into $d G$ gives a three by three matrix of bidegree at
most $(2,5)$ in $(u,h)$ and $v$. Its determinant $H$ has bidegree at
most $(6,15)$. Indeed each entry involves products of at most two spatial differences
and five ratio factors. By elimination,
$
 H(X)=D_j^3 S(X,X), quad
 det("Jacobian at " X) = S(X,X) product_(i!=j) 2 v_i D_i .
$
The Lean Jacobian places the norm row and the squared-norm variable
before the three spatial rows and coordinates. Our simultaneous row
and column permutation leaves its determinant unchanged.

Thus $H$ times the Jacobian determinant is positive at every simple
positive-graph point. Yet even where $H$ never vanishes, using it as
a row weight and symmetrizing cannot bound either index for $m>=2$.
The raw row weight has rank one.

#pagebreak()
= Finite samples and the limits of the obstruction

For a fixed multiplier below the corresponding threshold, both indices
are unbounded. Given any target for the two indices, one finite sample
witnesses both by taking the union of separate witnessing samples.
A finite-rank additive correction cannot remove this obstruction.
Indeed restricting to its kernel costs at most its rank in either index.
Likewise, imposing finitely many homogeneous linear conditions on the
test vectors costs at most that many dimensions.

== Positive semidefinite weights may be chosen after sampling

For the symmetric kernel $L_f$, fix $r<2^m$ and a positive integer $ell$.
There is a finite sample in any nonempty open interval such that *every*
real positive semidefinite matrix $P$ on that sample with positive diagonal
and rank at most $r$ gives at least $ell$ positive and $ell$ negative
eigenvalues of the entrywise product with $L_f$.

Otherwise take an increasing exhaustion of a countable dense subset
of a compact subinterval by finite sets. On each set choose an offending
matrix, keeping one failed sign on a subsequence. Normalize its diagonal
to one by positive diagonal congruence, which acts by the same congruence
on the entrywise product. Realize each matrix by unit vectors in $RR^r$.
Take a diagonal subsequence so that every point's vector converges.
Every finite product matrix on the dense set now has the failed index
at most $ell-1$, since this condition is closed. But the proof from (2)
onward applies directly on this dense set, using these unit vectors
and $J=I$ or $-I$. It gives the same contradiction.

== Scope and status

For distinct roots, the actual increments solve *all* the homogeneous
divided-difference equations. Thus $S(X,Y)=0$ there, and a diagonal
matrix with positive entries remains possible on a root sample.
The obstruction uses points between the roots. It leaves open arguments
using further root equations, other kernels, and unrestricted indefinite
weights of higher rank chosen separately for each sample. The next
appendices treat rank two and polynomial weights of any fixed degrees.

#link(base+"Sheet/Orientation.lean")[Lean checks the diagonal identity
and sign] and #link(base+"Sheet/Orientation/Degree.lean")[the bidegree
of the polynomial multiplier]. The off-diagonal formulas and the
inertia and branch results in this note are paper proofs.

#pagebreak()
= Appendix. Arbitrary diagonal weights after sampling

For $m>=2$ and any integer $k>=0$, there is a finite sample in every
nonempty open interval such that *every real symmetric multiplier of
rank at most two with nonzero diagonal* gives both indices greater than
$k$ when multiplied entrywise by $L_f$.

This includes arbitrary row and column scalings of the raw Schur
determinant followed by symmetrization. Indeed after absorbing $c(x)$
from (1), the multiplier has the form $a(x)b(y)+b(x)a(y)$ up to a
factor of two. Here $a,b$ can be chosen after seeing the entire sample,
with arbitrary magnitudes and signs, provided neither vanishes.

It suffices to handle this latter form. Any indefinite real symmetric
matrix of rank two is a difference $u u^top-v v^top$, hence of the
displayed form by taking $a=u+v$ and $b=(u-v)/2$. Semidefinite
multipliers were treated on page twelve, allowing an overall sign.
Take the union of the two samples. Restriction to either sample only
decreases rank, and preserves the factored form when applicable.

== Cross matrices

On a compact subinterval $J$ of positive length choose a countable
dense set $E$ on which any two disjoint tuples of distinct points
$x_1,dots,x_(k+1)$ and $y_1,dots,y_(k+1)$ give an invertible matrix
$
             C=(L_f (x_i,y_j))_(i,j=1)^(k+1).
$
For fixed distinct $y_j$, the functions $x |-> L_f (x,y_j)$ are
linearly independent. Any nonzero relation would express $f$ as a
rational function, since $sum_j c_j/(x-y_j)$ cannot vanish identically
with some $c_j!=0$. This contradicts the branch count on page four.
The evaluation rows span the full space, so the determinant is not
identically zero. By real analyticity the nonvanishing tuples are dense
and open. This includes the case of entries evaluated on the diagonal,
where the divided difference has a removable singularity.

Now apply Baire to the complete metrizable countable product $J^NN$.
Require this determinant condition for each choice of disjoint index
tuples. Also require pairwise distinctness and a hit in each member of
a countable basis of nonempty relative opens. All are dense open tests.

#pagebreak()
= Separated scales force both signs

Divide the rows and columns of the factored product by $a(x)$, a
diagonal congruence preserving inertia. Put $h_x=b(x)/a(x)!=0$.
The kernel on the sample becomes
$
                K_h (x,y)=(h_x+h_y)L_f (x,y).
$
Suppose the desired finite sample does not exist. Take an increasing
exhaustion of $E$ by finite samples. On each sample choose offending
weights $h$. Pass to a subsequence on which the same index stays at
most $k$ and, for every pair of points, $h_x/h_y$ converges in the
extended real line. The weights in this sequence may vary freely from
one sample to the next.

Here is the obstruction to widely separated scales. In each sample of
a sequence take two tuples of size $k+1$, called high and low, converging
to two tuples whose cross matrix $C$ is invertible. Write $H$ for the
minimum absolute weight in the high tuple and $L$ for the maximum in
the low tuple. Suppose $L/H -> 0$. With $lambda=sqrt(H L)$, apply the
diagonal congruence with factors
$
     sqrt(lambda)/h_x quad "on high points", quad
     1/sqrt(lambda) quad "on low points".
$
Since $L_f$ is bounded on $J^2$, the diagonal blocks tend to zero.
Their multipliers are bounded by $2 lambda/H$ and $2L/lambda$,
respectively. Across the blocks the multiplier $1+h_y/h_x$ tends
to one for $x$ high and $y$ low. The limiting matrix
$
                          mat(0,C; C^top,0)
$
has $k+1$ eigenvalues of each sign, by congruence to the same matrix
with $C=I$. This is impossible if either index stays at most $k$.

In the exhaustion, declare two points equivalent if their limiting
ratio is finite and nonzero. The equivalence classes are totally ordered
by growth of absolute weights, since all ratios converge. There can
be at most $2k+1$ classes. Otherwise take one point in each of $2k+2$
ordered classes. Use the upper half as the high tuple and the lower half
as the low tuple. Their cross matrix is invertible by construction of $E$.

#pagebreak()
= From comparable weights to bounded data

The closures of finitely many classes cover $J$, so one class is dense
on some nonempty open subinterval $I_1$. On the points of this class
in $I_1$, normalize each sample's weights by the absolute weight at one
fixed point of the class. This is a positive rescaling of the matrix.
After keeping the sign of that reference weight fixed on a subsequence,
all normalized weights have finite nonzero real limits $h_x$.
On every finite subset, the resulting kernel $K_h$ retains the bound
$k$ on the chosen index by passage to the limit.

Write $E_1$ for these points. We claim there is a further nonempty
open subinterval on which the limiting absolute weights are uniformly
bounded above and away from zero on $E_1$.

First suppose the weights are unbounded in absolute value on every
open subinterval of $I_1$. Choose two disjoint tuples of size $k+1$
in $E_1$. Keep the low tuple fixed and approximate each point of the
high tuple by points of $E_1$ with absolute weights tending to infinity.
The limiting cross matrix is invertible. The separated-scales argument
on page fourteen applies to these finite samples of the limiting kernel,
a contradiction.

On an open subinterval where the absolute weights are bounded above,
repeat this argument with the high tuple fixed. Unless a smaller
subinterval admits a positive lower bound, we can approximate every
point of a low tuple by points with absolute weights tending to zero.
Again this is impossible.

Finally the symmetric multiplier $h_x+h_y$ on the resulting dense
set has bounded vectors in (2), since with $J_0=diag(1,-1)$ one may
take
$
     V_x=frac(1,sqrt(2)) (1+h_x,1-h_x)^top, quad
     V_x^top J_0 V_x=2h_x.
$
Use $-J_0$ instead if the positive index was bounded. The branch proof
starting at (2), on a compact subinterval of positive length, now gives
at most two germs. But $2^m>=4$. This proves the appendix claim.

The argument does not give a bound on the size of the witnessing sample.
It uses a line of ambient points even when the interval is arbitrarily
small around a simple root.

#pagebreak()
= Appendix. Polynomial multipliers chosen after sampling

Retain the examples of page three. Write $d=2^m$. Fix nonnegative
integers $a,b_0$. Allow a real polynomial multiplier $P(x,y)$ on the
graph of the line. At each endpoint separately, its degree in the line
variable is at most $a$ and its total degree in the $m$ ratios is at
most $b_0$. For instance, first substitute $h=x^2$ and the spatial
coordinates $x e_0$ in an ambient polynomial. Spatial degree $s$
then costs at most $a=2s$.

*Theorem.* For any nonempty open interval and any integer $k>=0$,
there is a finite sample on which the following holds for every such
$P$ chosen after seeing the sample. Require just that its sample
matrix be symmetric with nowhere zero diagonal. If either
$
          rank(P_"sample") < d quad "or" quad b_0<m,             quad (9)
$
then both indices of the entrywise product with $L_f$ exceed $k$.

The polynomial $P_0$ on page four attains rank at most $d$ and
ratio degree $m$ with no spatial degree. Its product kernel has finite
rank independently of the sample. Thus both thresholds are sharp
for bounded one-sided inertia. The size of the obstructing sample can
depend on the degrees. In particular the spatial degree is fixed before
selecting the sample.

== A basis over the line

Put $B_i (x)=(x-a_i)^2+t^2$ and $h_0=floor(b_0/2)$. For each subset
$S subset.eq {1,dots,m}$, use
$
 W(x)=product_(i=1)^m B_i (x)^(h_0), quad
 Phi_S (x)=frac(product_(i in S) v_i (x), W(x)), quad e=a+2m h_0 .
$
Every endpoint monomial is a linear combination of
$x^ell Phi_S (x)$ with $0<=ell<=e$ and $abs(S)<=b_0$.
Indeed reduce pairs of ratios by $v_i^2=D/B_i$ and clear the common
denominator. Replacing a factor $B_i$ by $D$ does not increase its
degree. The functions for all subsets and $0<=ell<=e$ are linearly
independent on any interval. Continue a relation around the loops on
page four and average against each sign character to isolate its
polynomial coefficient.

#pagebreak()
= Keeping rank on the branch matrix

Use the full column $Phi=(Phi_S)_S$ and write
$
    P(x,y)=Phi(x)^top A(x,y) Phi(y).
$
The polynomial entries of $A$ have degree at most $e$ in each variable.
Rows and columns with $abs(S)>b_0$ vanish. Fix an initial sample of
$(e+1)d$ points giving invertible evaluation on the full basis from
page sixteen. It exists by linear independence. Include these points
in all later samples. In the full basis the constant coefficient matrix
of $P$ is then symmetric, of rank exactly the sampled rank. Indeed the
initial submatrix is an invertible congruence of that matrix, and all
larger samples are evaluations of the same form.

For a sign vector $sigma in {plus.minus 1}^m$ put
$U(x)_(sigma S)=Phi_S (x) product_(i in S) sigma_i$.
This square matrix is invertible at every real $x$ by character
orthogonality. Define
$
                R_P (x)=U(x) A(x,x) U(x)^top .                quad (10)
$
Its entries evaluate $P$ at the same line coordinate on independently
chosen branches. Explicitly each
new evaluation row has entries $x^ell U(x)_(sigma S)$ indexed by $(ell,S)$.
The branch matrix is therefore a congruence with this rectangular
array and has rank at most the sampled rank. Also it has rank at most
$sum_(h=0)^min(b_0,m) binom(m,h)$ by the vanishing rows. Under either
condition in (9), $det R_P (x)=0$ identically.

== The kernel of this evaluation

If $R_P$ vanishes identically, every entry of $A(x,x)$ vanishes by
invertibility. Hence $A(x,y)=(x-y) A_1 (x,y)$ with entry degrees at
most $e-1$ in each variable, or $A=0$ for $e=0$. Thus
$
 P(x,y)L_f (x,y)=Phi(x)^top A_1 (x,y) Phi(y)(f(x)-f(y))
$
has rank at most $2e d$, by taking the $e d$ basis functions with
powers below $e$ and their multiples by $f$. The formula extends to
the diagonal. This uniform rank cost allows us to discard the whole
kernel of (10).

#pagebreak()
= Compactness modulo the kernel

Suppose no finite sample works. Exhaust a countable dense subset of
a bounded open subinterval by increasing finite sets containing the
initial sample, chosen inside this subinterval. Choose offending
multipliers and keep one failed sign on a subsequence.

In the finite-dimensional real space of symmetric polynomial kernels
of the allowed degrees, choose a fixed linear complement to the kernel
of (10). Project each multiplier onto this complement along the kernel.
The projected multiplier is nonzero since the original one was nonzero
on the sample diagonal. Its product with $L_f$ has the chosen index
at most $k+2e d$ on that sample by the rank bound on page seventeen.
Normalize by a positive scalar to coefficient norm one in the complement.

A subsequence converges to a symmetric polynomial multiplier $P$ in the
complement with norm one. On the dense set every finite product matrix
retains the chosen index bound by continuity of eigenvalues, hence so
does every finite sample on the subinterval by continuity of the kernel.
Moreover
$
                   R_P ≢ 0, quad det R_P equiv 0 .       quad (11)
$
Indeed projection preserves the entire branch matrix and normalization
preserves singularity. We make no claim that the projection preserved
the rank of the ambient multiplier.

== Continuing a positive kernel

We derive a contradiction to (11) even though the limiting multiplier
could a priori vanish everywhere on the physical diagonal. Change the
overall sign if needed. As on page six, add to $P L_f$ finitely many
kernels $g(x)g(y)$ to obtain a positive semidefinite kernel $K$. Each
$g$ is a finite real linear combination of sections of $P L_f$ at fixed
real points.

Let $Omega$ be the connected surface of all sign choices over the
punctured upper half-plane on page four. It is connected by the
independent sign reversals. Continue $K$ holomorphically in its first
argument and conjugate-holomorphically in its second on $Omega times
Omega$. The denominator of the divided difference becomes
$z-overline(w)$, which never vanishes there. A section with one real
point fixed is likewise holomorphic in the other variable.

#pagebreak()
= The off-diagonal test at conjugate points

The continued kernel is positive semidefinite on every finite subset
of $Omega$. Here are details of this continuation step.

Start with a small disk about a point of the real subinterval on the
original branch. The apparent singularity at equal arguments is
removable in the two holomorphic variables. On the real diameter the
kernel is positive. The finite Taylor coefficient matrices at the center
are positive semidefinite, since the mixed derivatives are limits of
Gram matrices of real finite differences, followed by factorial scaling.
Summing the double Taylor series by square partial sums gives positivity
on a smaller disk.

Positivity extends along any finite collection of paths in $Omega$.
Indeed, at a center already having a neighborhood in the positive set,
form the same derivative matrices jointly with any finite list of old
points. They remain positive by the difference argument. Taylor summation
adds the points of any coordinate disk about that center lying inside
$Omega$, retaining positivity jointly with old points. The series converge
on smaller concentric disks since the kernel is holomorphic in the two
local coordinates after conjugating the second one. Over each compact
path a finite chain of such extensions suffices.

Choose a real $x$ away from the finitely many section centers and with
the $d$ branch values $f_sigma (x)$ pairwise distinct. This is possible
on an open dense subset by page four. At points over $z=x+ii epsilon$,
each diagonal of the continued kernel stays bounded as $epsilon ↘ 0$.
Indeed $f_sigma (z)-overline(f_sigma (z))=O(epsilon)$ since every branch
is real over $x$. The added sections are bounded there. Cauchy–Schwarz
bounds all cross entries as well. Multiplication by $2ii epsilon$ and
passage to the limit give
$
            (R_P (x))_(sigma tau) (f_sigma (x)-f_tau (x))=0 .
$
Hence $R_P$ is diagonal by continuity. Its diagonal entries are all
analytic continuations of one another by simultaneous sign changes
in the two arguments of $P$. If one is nontrivial, all are nonzero at
a generic real point, contradicting (11). This proves the theorem.

#pagebreak()
= Costs for the original determinant

Return to the raw kernel $S(x,y)=c(x)L_f (x,y)$. Put $lambda=0$
for one extra site and $lambda=frac(9b^2,2)$ for three, so
$
  c(x)=B(x)/D(x)^2, quad B(x)=(D(x)A(x)-lambda)^2 .
$
Here $B$ denotes a scalar numerator on this page only. For an arbitrary
polynomial multiplier $W$ with endpoint degrees $(a,b_0)$ and nonzero diagonal at each sample
point, multiply the
symmetrized product by $D(x)^2 D(y)^2$. This is an invertible diagonal congruence. The new multiplier of $L_f$ is
$
              P=sym(B(x)D(y)^2 W(x,y)).
$
Its endpoint degrees are at most $(a+4,b_0+6)$ and its sampled rank
is at most twice that of $W$. Theorem (9) therefore obstructs bounded
one-sided inertia whenever the sampled rank of $W$ is less than
$2^(m-1)$, or $b_0+6<m$, for each fixed pair of degree bounds.

The rank threshold is attained with polynomial weights. Write $U$ for
the half expansion of $P_0$ on page four using just the terms containing
$v_1 (x)$. Use $W(x,y)=2D(x)^2 B(y) U(x,y)$. This has rank at most
$2^(m-1)$ and degrees at most $(4,m+6)$ at each endpoint. Direct
substitution gives $sym(W S)= B(x) B(y) P_0 L_f$, of finite rank.

Separate bounded-degree denominators are harmless. For a multiplier
$N(x,y)/(d_1 (x)d_2 (y))$ with both factors nonzero at the samples,
diagonal congruence by $d_1 d_2$ gives the polynomial multiplier
$N(x,y)d_2 (x)d_1 (y)$, preserving rank and commuting with symmetrization.
Increase each endpoint budget by the larger corresponding denominator
degree. This applies to either kernel.

== Remaining question

Can arbitrary indefinite multipliers of sampled rank below $2^m$
defeat the obstruction for $L_f$ when all degree restrictions are dropped?
Already $1+M(x-y)^2$ has rank three and diagonal one, but its entries
off the diagonal diverge as $M->infinity$. Its leading product term
$(x-y)(f(x)-f(y))$ has finite rank. The polynomial proof removes
such terms in a fixed finite-dimensional space. That step has no
automatic counterpart for unrestricted adaptive weights.
