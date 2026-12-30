#set document(title: "Common curves of two folded Coulomb sums")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let os = link("maxwell-one-strength.typ")[one free strength]
#let oi = link("maxwell-orbit-interpolation.typ")[orbit interpolation]
#let tr = math.op("tr")
#let dd = math.dif

= Two folded sums on one curve

Put $m$ distinct real levels $u_l$ on a line. Take a
monic quadratic $Q$ and let
$
     R_l=Q(u_l), quad r_l^2=R_l!=0, \
          G=sum_l A_l/r_l^3, quad F=sum_l D_l/r_l .
$
Suppose $A_l!=0$ at every level, with real $D_l$
not all zero. Use arbitrary complex radicals, the
same in both sums. We classify curves where $G$
vanishes and $F$ is constant. They are exactly lines
in the two coefficients, with pairwise cancellation
on the lift satisfying the equations.

For signed Coulomb charges in reflected pairs
on a parabola, this answers the question of
*identical* vanishing of the scalar test at first
order in the amplitude of the pair sums. There
is no exceptional set of odd strengths in this
classification.

The proof reads the normal derivatives of a
plane curve on a list of lines. Their compatibility
gives a matrix identity. Positivity of Cauchy
determinants with suitable signs then gives a
partition of the levels. This step works even with
small errors in the tangent and quadratic terms.

The proof is on paper. The classification alone
gives no uniform lower bound on a nonzero analytic
test in a single contact chart. This distinction
matters for the counting problem.

#pagebreak()
= Classification

Let $m>=2$. We allow complex nonzero $A_l$ and
retain all other hypotheses of page one. Write
$
 Q(v)=v^2+B v+D ,
$
where $D$ without a subscript is a coefficient,
independent of the $D_l$.

*Theorem 1.* On a nonconstant analytic arc of
$(B,D,(r_l))$ suppose $G=0$ and $F$ is constant.
Then $F=0$, the projection to $(B,D)$ lies on a
line, and the $m$ indices split into pairs $i,j$.
On each pair, with a constant $w!=0$ depending on
that pair,
$
     r_j=w r_i, quad A_j=-w^3 A_i, quad D_j=-w D_i .    quad (1)
$
The line is $R_j=w^2 R_i$ for *every* such pair.
Conversely (1) suffices. In particular $m$ must
be even. When $m>=3$ all the ratios $w$ are real,
and a single real projective involution exchanging
the partners reverses cyclic order.

Here and below an arc may be restricted to a
connected disk where the coordinates and radicals
are holomorphic. Since the conditions are algebraic
and the radical map is finite, the projected arc is
contained in an irreducible algebraic curve $C$.
Indeed the algebraic set in question has dimension
at most one. An identity $G=0$ over an open set of
quadratics is impossible by continuing toward a
general point of $R_i=0$ with all other evaluations
nonzero. Only one term would be unbounded there.
The arc belongs to one component by the identity
theorem.

#pagebreak()
= Where the curve meets a line

Take the projective closure of $C$ in the plane of
$
           Q(v)=a v^2+B v+D, quad R_l=Q(u_l).
$
We continue the equations on a finite cover of the
normalization. Indeed the original algebraic component
maps dominantly to $C$, so after normalizing projective
closures the map is surjective onto the normalization.
All branch comparisons below hold on a further finite
cover if needed. They give the same order inequalities
downstairs after division by the local degree.

On $a=0$ at most one evaluation is zero. There
cannot be even one such zero on $C$, since after
common rescaling of the radicals the equation $G=0$
would have a single unbounded term. Every projective
plane curve meets $a=0$. There all monic evaluations
$R_l/a$ tend to infinity, so the constant value of
$F$ is zero.

At any zero of $R_i$ on $C$ there is exactly one
other vanishing evaluation $R_j$. This follows
from the same comparison for $G$ and quadratic
interpolation. In monic coordinates the point is
$
           p_(i j): quad Q(v)=(v-u_i)(v-u_j).
$
The two terms in $G$ must be comparable in size.
Their radicals have ratio tending to a nonzero $w$
and $A_i+A_j/w^3=0$. Indeed the quotient is
meromorphic on the cover and its modulus stays
bounded above and below.

Call an index active when $D_i!=0$. If $i$ is active
then so is $j$, by the equation for $F$. In this case
$w=-D_j/D_i$ on every branch.

#pagebreak()
= A geometric statement with errors

Set $x=R_i$, $y=R_j$ in the monic chart near
$p_(i j)$. At the active crossings just considered,
$
      y=frac(D_j^2,D_i^2) x+O(abs(x)^(5/2)) .               quad (2)
$
Indeed $A_i+A_(j)(r_i/r_j)^3=O(abs(x)^(3/2))$,
so $r_j/r_i$ differs from its limit by the same order.

Here is the geometric fact we need. Relabel just
the active indices in increasing order, now writing
$u_1<dots<u_h$ and using weights $alpha_i>0$.
In (2) we take $alpha_i=D_i^2$. We may suppose
$h>=2$ since a single term cannot give $F=0$.

*Theorem 2.* Let $C$ be an irreducible complex
projective plane curve as on page three, distinct
from the lines $R_i=0$. Require each such line
to meet $C$ only at points $p_(i j)$ with $j!=i$
among these $h$ indices. Use a bound $L>=2$ for
$
    h, quad abs(u_i), quad abs(u_i-u_j)^(-1), quad
                              alpha_i, quad 1/alpha_i .
$
At each crossing require a common slope $s_(i j)$.
On every local branch require
$
   y=s_(i j) x+b x^2+o(abs(x)^2), quad
         abs(s_(i j)-alpha_j/alpha_i)+abs(b)<=L^(-C_0) .    quad (3)
$
Here $C_0$ is an absolute sufficiently large constant.
The quadratic coefficient may depend on the branch.
It suffices to impose (3) for $i<j$, since inversion
costs a fixed power of $L$.

#pagebreak()
= Consequences of the geometric statement

Under these assumptions $h$ is even. Each meeting
on $C$ joins an odd index to an even one, and
$C$ lies in a member of the pencil
$
         product_(i " odd") R_i =
                k product_(j " even") R_j, quad k!=0 .       quad (4)
$
Consequently $C$ is smooth and transverse to both
lines at every meeting, and has degree at most $h/2$.

To see how this gives Theorem 1, take any active
crossing. There is at least one by projectivity.
On $C$ the coordinate $x$ is a local parameter and
$y/x$ a holomorphic unit. With $r_i=t$, $x=t^2$,
the ratio $r_j/t$ is a unit holomorphic in $x$,
and all exterior radicals are holomorphic units in
$x$. Use the branches on which the equations hold.
In $t F$ the active pair gives the entire even part.
Hence
$
                   D_i+D_j t/r_j=0
$
identically. This proves the line assertion at the
chosen pair and therefore on $C$ by irreducibility.

Each other line $R_l=0$ meets $C$ at a finite point,
by page three with *all* the labels. Again there is
a unique partner and the two linear forms restricted
to $C$ are proportional, since they have the same
zero. The ratio of radicals is constant on the arc,
and the leading comparisons give (1), including
pairs with both $D_l=0$.

The real involution will be described below.
We first prove Theorem 2.

#pagebreak()
= The multiplicities

Write $d=deg C$ and let $P$ be its homogeneous
irreducible equation. For $i!=j$ put
$
           M_(i j)="multiplicity of" C "at" p_(i j),
           quad M_(i i)=0 ,
$
taking multiplicity zero off $C$. This symmetric
nonnegative integral matrix satisfies
$
                          M bold(1)=d bold(1) .              quad (5)
$
Indeed the two coordinates $x,y$ are independent
at $p_(i j)$ and have equal orders on each branch
by (3). Thus the intersection multiplicity with
either line is the point multiplicity. Sum over
the intersections on a line to obtain (5).

First bound $d$ independently of the precision in
(3). At every $p_(i j)$ use affine coordinates
$x,y-s_(i j)x$, choosing the slope freely off $C$.
Give them weights one and two. Ask a homogeneous
form of degree $h^2-1$ to vanish in monic coordinates
through all weights strictly below $2h$. The cost
per point is
$
                   sum_(j=0)^(h-1) (2h-2j)=h(h+1) .
$
The total cost at $binom(h,2)$ points is strictly
less than $binom(h^2+1,2)$. Take a nonzero such
form. Its order on each branch at a meeting is at
least $2h$ times the order of $x$. This gives
total intersection at least $2h dot frac(h d,2)=h^2 d$,
so Bézout forces the form to contain $C$. Hence
$
                          d<=h^2-1 .                         quad (6)
$
This argument uses no smallness of $b$.

#pagebreak()
= First derivatives on the lines

Use $P_*$ for changing bounds $L^(O(1))$ with
absolute exponents. Write $epsilon=L^(-C_0)$.
In either order of a pair we have
$
       abs(s_(i j)-alpha_j/alpha_i)+abs(b)<=P_* epsilon .
$
In particular the slopes and their inverses are
bounded by $P_*$. For convenience extend the slopes
at nonmeetings by $alpha_j/alpha_i$.

For a constant direction $V$ in the homogeneous
coefficient space the following identity holds
on the line $R_i=0$ as rational sections of degree
minus one.
$
    frac(dd P(V),P)=sum_(k!=i) M_(i k)
                 thin frac(dd R_(k) (V)-s_(i k) dd R_(i) (V),R_k) .   quad (7)
$
Indeed work at $p_(i j)$ in $a=1$. Locally we have
$
         P=U(x,y) product_(l=1)^(M_(i j)) (y-y_(l)(x)) ,
$
with a holomorphic unit $U$ and the converging
Puiseux roots $y_l$, counting all determinations.
This is Weierstrass preparation and the local
parametrization of plane curves. The number of
roots is $M_(i j)$ by the order on $x=0$.
They all have expansions (3).

Thus along $x=0$ the principal part of the
logarithmic derivative is
$
                 M_(i j) (dd y-s_(i j) dd x)/y .
$
For homogeneous directions one adds a regular
term from scaling and uses the same principal part.
The right side of (7) has precisely these principal
parts. The difference is a global regular section
of negative degree on a projective line, hence zero.

#pagebreak()
= The regular terms

Fix $i!=j$ and abbreviate $m_0=M_(i j)$.
In monic coordinates the constant term of
$P_y/P$ along $x=0$ is $frac(U_(y)(0,0),U(0,0))$,
after removing $m_0/y$. On $y=0$ use
$
 frac(P_y,P)=frac(U_y,U)-sum_l frac(1,y_(l)(x)) .
$
Here $frac(1,y_(l)(x))=1/(s_(i j)x)-b_l/s_(i j)^2+o(1)$.
Thus after removal of the pole the constant term
differs from the first by at most $P_* epsilon$,
using (6). This also holds for $m_0=0$, when we
are evaluating the same regular function.

Write $Delta=u_j-u_i$. At $k!=i,j$ we have
$
 R_k=(u_k-u_i)(u_k-u_j)+
       frac(u_j-u_k,Delta)x+frac(u_k-u_i,Delta)y .
$
Apply (7) in direction $partial_y$ along each line.
The terms involving $m_0$ are just the poles.
In the other terms replace $s_(j k)$ by
$alpha_k/alpha_j$ at cost $P_* epsilon$.
Equating the constant terms up to this accuracy gives
$
  sum_(k!=i,j) frac(M_(i k),u_k-u_j)
   = sum_(k!=i,j) M_(j k)
          ( frac(1,u_k-u_j)
             -frac(alpha_k Delta,alpha_j (u_k-u_i)(u_k-u_j)) )
             + O(P_* epsilon) .                              quad (8)
$
Here both sides were multiplied by $Delta$.
We need the relation also at pairs with no actual
meeting. No division by $M_(i j)$ has occurred.

#pagebreak()
= A skew matrix

Use $H_(i j)=1/(u_i-u_j)$ off the diagonal and
zero on it. Write $A="diag"(alpha_i)$,
$
      K=H A+A H, quad
      N=H A-A H, quad v_j=(M N)_(j j) .
$
Thus $K$ is skew and $N$ symmetric. Multiplying
(8) by $alpha_j$ and using
$
         frac(Delta,(u_k-u_i)(u_k-u_j))=H_(k j)-H_(k i)
$
gives, with $circle.stroked$ denoting entrywise
product,
$
       M H A+H A M
         =bold(1) v^top - M circle.stroked N+O(P_* epsilon) .
$
Indeed the left side in entry $i,j$ is
$alpha_(j)(M H)_(i j)-(M A H)_(j i)$.
On the right the omitted $k=i$ in the sum
producing $v_j$ accounts for $-M_(i j) N_(i j)$.
The diagonal equality is exact by the definition
of $v$. Subtracting the transpose gives
$
             M K+K M=bold(1)v^top-v bold(1)^top
                               +O(P_* epsilon) .             quad (9)
$
Since $h<=L$ we can use operator norm for errors.

Let $e=bold(1)/sqrt(h)$, $E=e^perp$ and $Pi$ the
orthogonal projection onto $E$. Use on $E$
$
         T=Pi K|_E, quad S=frac(1,d) M|_E .
$
The latter restriction is possible by (5).
Projecting (9) and using the zero diagonal of $M$
gives
$
         S T+T S=O(P_* epsilon), quad tr S=-1 .              quad (10)
$

#pagebreak()
= A Cauchy expansion

We give the bounds on $T$ needed for (10).
They involve only fixed powers of $L$, even for
matrices of growing size.

On any ordered even subset of size $2p$ consider
the principal Pfaffian of $K$. Expand its entries
$
                    K_(i j)=frac(alpha_i+alpha_j,u_i-u_j)
$
in the weights. For a partition $I,J$ of the
subset into two lists of size $p$, each in
increasing order, the coefficient of
$product_(i in I) alpha_i$ is
$
                (-1)^(b+p(p-1)/2) det H_(I,J) ,
$
where $b$ counts pairs $j<i$ with $j in J,i in I$.
Indeed each matching must join the two lists.
Move $I$ first and expand the off-diagonal block
as a determinant, with the sign from interlacing
the two lists.

The Cauchy determinant gives the absolute value
$
  frac(product_(i<i' " in " I) abs(u_i-u_(i'))
          product_(j<j' " in " J) abs(u_j-u_(j')),
                   product_(i in I,j in J) abs(u_i-u_j)) .    quad (11)
$
The determinant sign is $(-1)^(p(p-1)/2+p^2-b)$.
Indeed with increasing orders one Vandermonde
product is reversed and exactly $p^2-b$ denominator
factors are negative. The formula follows also by
clearing the denominators, taking out both
Vandermonde factors by alternation and comparing
a pole at coincident entries. Thus every term of
the Pfaffian has sign $(-1)^p$.

#pagebreak()
= Bounds by adjoining two indices

For an even list $I$ denote the absolute Pfaffian
by $p(I)$, with $p(emptyset)=1$. We may adjoin
a final infinity index whose column above the
diagonal is $-bold(1)$ and whose row is determined
by skew symmetry. This is the limit with $u=alpha$
tending to positive infinity, using the same order.

For two new finite indices $i,j$,
$
    p(I union {i,j})>=
                frac(min(alpha_i,alpha_j),abs(u_i-u_j)) p(I) .   quad (12)
$
To see this in the finite case, extend each term
of (11), including its weights, by placing $i,j$
in opposite parts. After removal of the new
weight and of $1/abs(u_i-u_j)$, the two ratios to
the old term are reciprocal. Each old index enters
once in the numerator and once in the denominator,
with the roles interchanged. Take the larger of
these ratios and sum without cancellation or
duplication. Passing to the limit allows infinity
in $I$.

For a finite old list and new $j,infinity$ we
will prove the slightly weaker bound
$
           p(I union {j,infinity})>=p(I)/P_* .               quad (13)
$
In the limit only the terms placing infinity in
the weighted part survive. Their factors involving
infinity, including its weight, have product
tending to one. All surviving terms have one sign,
but we no longer have two placements available
for each old term.

#pagebreak()
= The infinity column

Write $U,V$ for the weighted and unweighted parts
of one old term, of equal size $p$. Set
$
       f(z)=frac(product_(l in V)(z-u_l),
                        product_(i in U)(z-u_i))
            =1+sum_(i in U) frac(c_i,z-u_i) .
$
Adding $j$ to $V$ and infinity to $U$ gives a ratio
$abs(f(u_j))$ of the new term to the old one in
absolute value. This suffices if at least $1/2$,
including the case $p=0$.

Otherwise there exists $i in U$ with
$abs(c_i/(u_j-u_i))>=1/(2p)$. Interchange $i$ and
$j$ in the new term. Now the ratio to the old one
is
$
       frac(alpha_j,alpha_i abs(f(u_j)))
                       abs(frac(c_i,u_j-u_i))^2 .
$
Indeed
$
                 c_i=frac(product_(l in V)(u_i-u_l),
                               product_(k in U,k!=i)(u_i-u_k)) .
$
The factors at the old index $i$ are reversed,
those at $j$ are reversed except for the distance
to $i$, and the weight changes by $alpha_j/alpha_i$.
Substituting gives the ratio asserted.

Thus each old term leads to a new one of magnitude
at least $1/P_*$ times the old magnitude. Each new
term arises at most $p+1$ times, since when $j$
is weighted it suffices to specify which unweighted
index was interchanged. This proves (13).

#pagebreak()
= The compression

Each even principal submatrix, allowing the added
infinity column, has inverse norm at most $P_*$.
Indeed its determinant is its squared Pfaffian.
Off-diagonal entries of its inverse are, up to
sign, ratios of Pfaffians deleting the corresponding
two indices to the original Pfaffian. This follows
by differentiating the determinant identity in a
skew pair of entries. Use (12), (13) and the size
bound on the matrix.

For odd $h$ use the inverse with infinity to
see that $T$ on $E$ is invertible with inverse
norm at most $P_*$. Indeed solving
$
                K x-c bold(1)=y, quad bold(1)^top x=0
$
for $y in E$ solves $T x=y$.
For even $h$ the full $K$ is invertible and
$
                  z=K^(-1) bold(1)
$
spans the kernel of $T$. It lies in $E$ by skew
symmetry. On $E ∩ z^perp$ the inverse of
$T$ has norm at most $P_*$. In fact for $x$ there,
$K^(-1) T x$ is $x$ plus a multiple of $z$.

Moreover the entries of $z$ alternate strictly in
sign and $abs(z_i)>=1/P_*$ for every $i$. To see
the signs, adjoin infinity to $K$. A kernel vector
of this odd skew matrix has entries
$(-1)^i$ times the Pfaffians deleting $i$. Expand
a Pfaffian with a duplicated row and column to
verify the kernel relation. Divide by the final
entry. The first $h$ entries now give $z$, and the
common sign calculation on page ten gives alternation.

#pagebreak()
= An exact partition

For the size assertion let $I$ be the full finite list.
Expanding at $i$ gives
$
 p(I)<=sum_(j!=i) abs(K_(i j)) p(I without {i,j})
   <=P_* p((I without {i}) union {infinity})
$
by (13). This proves the claim by the same kernel
formula. Hence for the unit vector $k=z/norm(z)$
all entries still have absolute value at least
$1/P_*$.

On the orthogonal complement of $ker T$ in $E$
compress (10), writing $S_0,T_0$ for the resulting
operators. Multiply by $T_0^(-1)$ and take the
trace. The inverse bound and cyclic invariance give
$
                          abs(tr S_0)<=P_* epsilon .
$
For a zero dimensional complement this is immediate.
By (10) the case of odd $h$ is impossible. For
even $h$ we obtain
$
        k^top S k=-1+O(P_* epsilon), quad
     sum_(i,j) M_(i j) (k_i+k_j)^2<=P_* epsilon .
$
The second inequality uses (5), (6) and the first.
All implicit powers are absolute and independent of
$C_0$. Take $C_0$ sufficiently large. Every positive
entry of $M$ is at least one. Since the signs of $k$
alternate, the inequality rules out a positive entry
joining indices of the same parity.

On the normalization of $C$ the products in (4)
now have identical divisors by the equal orders on
each branch. The quotient is constant. At a meeting
the two sides of (4) are units times $x,y$ respectively,
giving smoothness and both transverse intersections.
The polynomial is nonzero since the lines are
distinct. This completes Theorem 2.

#pagebreak()
= The involution

Return to Theorem 1, using all $m$ levels. Fix
an active pair $i,j$ and put $c=w^2>0$ from (1).
On the line write $R_i=U$, $R_j=c U$. Then
$
 R_l=L_(l)(1+lambda_l U), quad L_l=(u_l-u_i)(u_l-u_j), \
         lambda_l=frac(1+(c-1)(u_l-u_i)/(u_j-u_i),L_l)
                                  quad (l!=i,j) .
$
The slopes in this display are nonzero since no
evaluation vanishes at projective infinity on the
line. On an exterior pair $l,l'$ they agree by
proportionality. Thus
$
    (u_l-u_j)(u_(l')-u_j)
                   =c (u_l-u_i)(u_(l')-u_i) .                quad (14)
$
This follows by clearing the denominators in the
slope difference and using $u_l!=u_(l')$.

Consequently all pairs are exchanged by the real
projective involution
$
              y mapsto c/y, quad y=frac(v-u_j,v-u_i) .
$
It exchanges $u_i,u_j$ too. Since $c>0$ it reverses
cyclic order. Also $L_l,L_(l')$ have equal sign by
(14), so their ratio has real square roots. This
establishes the remaining assertions of Theorem 1.
A reversing permutation of this cyclic list is
determined by the partner of any specified index.
For $m>=3$ the projective map is then determined
by three images.

Many different choices of radicals may still occur
on one line. The ratio condition (1) is imposed on
the lift of interest.

#pagebreak()
= A finite test with a global curve

Here is one quantitative consequence. Use all the
levels and coefficients of Theorem 1, with $A_l$
real. Let $L>=2$ bound $m$, all absolute values
of levels and coefficients, inverse level gaps and
$1/abs(A_l)$. Choose any subset of $h>=2$ levels
and any weights as in Theorem 2 with the same $L$.
Assume given a curve satisfying that theorem for
this subset, with its level indices relabeled there.
In particular one may use the active levels and
$D_l^2$ as weights if $L$ also bounds these squares
and their reciprocals.

Take one meeting $i,j$ on the curve among the
subset. Use $R_i=t^2$, $r_i=t$ and any compatible
radicals on this local arc. They exist by smoothness
and transversality. Test the coefficients through
degree $2m+3$ of
$
                   t^3 G, quad t(F-f_0)                      quad (15)
$
for some complex constant $f_0$. Suppose all tested
moduli are at most $eta<=L^(-C_1 m)$ with $C_1$
sufficiently large and absolute.

*Corollary.* Then all $m$ levels pair. With
$xi=L^(O(m))eta$, the ratios of the radicals at the
crossing, taking the limit for the pair $i,j$, are
within $xi$ of real ratios satisfying the equalities
of (1) up to errors at most $xi$. A real projective
involution carries every level to within $xi$ of
its partner in the original affine coordinate.
Also $abs(f_0)<=xi$. For the pairing and the
conclusion about $A_l$ one may omit the second
test in (15).

Unlike the exact theorem this assumes global
incidence data on the projected curve, including
the absence of other meetings on the selected lines.

#pagebreak()
= A parity comparison on that curve

Use the bounds $P_*=L^(O(1))$ as before.
Put $U=t^2$ and $s(U)=R_j/R_i$ on the smooth
branch of the given curve through $p_(i j)$.
The slope $s(0)$ has positive real part bounded
below by $1/P_*$, by (3). Choose a root $w$ of
$s(0)$ matching $r_j/t$. The even part of $t^3 G$
is exactly
$
                    A_i+A_j s(U)^(-3/2) ,
$
using the power specified by $w$. Its constant
term has modulus at most $eta$. Thus $w$ differs
by $O(P_* eta)$ from the real cube root $w_0$
of $-A_j/A_i$. Indeed the other two cube roots
have squares with negative real part, and all
three roots are separated by $1/P_*$.
Set $c=w_0^2$. The coefficients of $s-c$ through
degree $m$ are bounded by $L^(O(m)) eta$. To
check this, invert the display by the power
$-2/3$ near the constant term. After factoring
out the constant, the powers of the series without
constant term through degree $m$ cost at most
$2^(O(m))$ times the size of that series, by
counting compositions. All fixed scale factors
are bounded by $P_*$.

For the crossing pair, the even part of $t(F-f_0)$
gives $abs(D_i+D_j/w)<=eta$. For use in the
corollary we take as crossing ratio the *limiting
model* $w_0$. The actual ratio $w$ may be nonreal
if the slope is nonreal. The replacement changes
both the ratio and the second comparison by at most
$O(P_* eta)$.

#pagebreak()
= Exterior pairs from finite moments

Use the line of page fifteen with this $c$,
and $s_l=r_(l)(0)$ on the exterior.
The odd parts in (15) give
$
  abs(sum_(l!=i,j) frac(A_l,s_l^3) lambda_l^a)&<=xi
                                     quad (0<=a<=m), \
  abs(sum_(l!=i,j) frac(D_l,s_l) lambda_l^a)&<=xi
                                     quad (1<=a<=m) .
$
Here $xi=L^(O(m))eta$ may increase in successive
steps. Indeed replacing $s(U)$ by $c$ in the
exterior radicals costs at most this much through
degree $m$. Their squares are $L_l$ times one plus
a series starting with $lambda_l U$ up to errors
of size $xi$. Expand by binomial series using
the same composition bound as on page seventeen,
then divide by the nonzero binomial coefficients
whose reciprocals cost at most $2^(O(m))$.

As on pages twelve and thirteen of #pl, no three
slopes are within a sufficiently small $1/P_*$ of
one another. Otherwise interpolate
$
   1+(c-1) frac(v-u_i,u_j-u_i)-lambda (v-u_i)(v-u_j)
$
at the three levels using one common slope and
evaluate at $u_i$. The affine numerator also shows
that at most one slope is that close to zero.

In the first moment bound test the polynomial
$product_(k!=i,j,l) (v-lambda_k)$. Its coefficient
sum is at most $L^(O(m))$. Since $abs(A_l/s_l^3)
>=1/P_*$ and all but at most one of the factors
at $lambda_l$ have modulus at least $1/P_*$,
there must be a partner with slope difference
at most $xi$. This pairs the exterior with
separations between pairs and from zero at
least $1/P_*$.

#pagebreak()
= The quantitative conclusion

Replace both slopes of each pair by one of them
in the moment bounds. This costs at most $xi$
through degree $m$. Lagrange interpolation at the
separated representatives costs $L^(O(m))$. For
the second sum use also a factor $v$ in the test
polynomial, dividing by the selected slope.
Thus on each exterior pair $l,l'$
$
  abs(frac(A_l,s_l^3)+frac(A_(l'),s_(l')^3))<=xi, quad
  abs(frac(D_l,s_l)+frac(D_(l'),s_(l')) )<=xi .
$
The remaining coefficient of degree one in
$t(F-f_0)$ gives $abs(f_0)<=xi$ by summation.

Relation (14) holds up to $xi$ by the slope
difference. Since $c>0$ and every factor there has
a lower bound $1/P_*$ in modulus, $L_l,L_(l')$
have the same sign. Hence the exterior ratios
$s_(l')/s_l$ are real, and multiplying the displayed
bounds gives the desired estimates on the
coefficients. In the coordinate $y$ on page fifteen
we have $y_l y_(l')=c+O(xi)$. The inverse change
has derivative bounded by $P_*$ in a neighborhood
of radius $1/P_*$ at the specified exterior values,
by the gaps. Therefore $y mapsto c/y$ exchanges the
levels up to $xi$ in the affine coordinate. This
proves the corollary.

The powers in $xi$ are absolute. In particular
only a fixed number of products of $L^(O(m))$
losses has occurred. Choose $C_1$ larger than
the total power per level and sufficiently large
to absorb the fixed polynomial margins.

#pagebreak()
= The Coulomb contact charts

Take the sites and strengths
$
  (T,T^2,0), quad T=plus.minus a_l, quad 0<a_1<dots<a_m, \
   q_(l,plus.minus)=plus.minus b_l+sigma D_l, quad
              u_l=a_l^2, quad A_l=a_l b_l .
$
Here $b_l$ are real nonzero and $D_l$ real with
at least one nonzero entry. Use complex
independent $X,Y,D$, with $D=X^2+Y^2+Z^2$ at
actual positions. The change is regular at
$Z!=0$. Write
$
  Q(v)=v^2+(1-2Y)v+D, quad
  r_(l,plus.minus)^2=R_l minus.plus 2a_l X, \
   V=sum_(l,plus.minus) q_(l,plus.minus)/r_(l,plus.minus).
$
Stationarity in $X,Y,D$ is the off-plane Coulomb
system. Use the contact charts of #pp and #os
with radicals agreeing within a level at $X=0$.
At a contact $i,j$ take $w^3=-A_j/A_i$, $c=w^2$,
$
            R_i=t^2, quad R_j=t^2(c+z), quad X=t^2 x .
$
Use internal roots $t$ times the branches near
$1,w$, respectively, and fixed exterior signs.
For $p=t V$ take the small solution of
$p_x=p_z=0$ and denote the value there by $p_*$.

This is well defined near $(t,sigma)=(0,0)$.
The factors of $t$ remove the active denominators.
At zero parameters the potential $p$ is odd in
$x$ with linear term $2x(A_i+A_(j) (c+z)^(-3/2))$.
The Hessian is invertible since the derivative
of the linear coefficient in $z$ is $frac(3A_i,c)$.

#pagebreak()
= The first amplitude coefficient

At $sigma=0$ the solution has $x=0$ by oddness
and uniqueness. With $r_l=r_(l,+)=r_(l,-)$ we have
$
              p_x=2t^3 G, quad partial_sigma p=2t F
$
there. In particular $G=0$ on the punctured
disk. Differentiating the value uses only the
partial derivative by transverse stationarity.
Hence on that disk
$
   partial_sigma (t partial_t-1)p_* |_(sigma=0)
                           =2t^2 frac(dd F,dd t) .            quad (16)
$
The left side is the value at $sigma=0$ of the
continued quotient $(t partial_t-1)p_* / sigma$,
since $p_*=0$ at $sigma=0$.

By Theorem 1, (16) vanishes identically precisely
on a matching line with (1) on these radicals.
Indeed $i,j$ must pair as they are the only
vanishing evaluations at the contact. Their
ratio at the center forces $z=0$ throughout
this disk. Conversely on such a line $G=0$
puts us on the small stationary graph, and
$F=0$ gives (16). This includes $D_i=D_j=0$
provided some other $D_l$ is nonzero.

For instance take levels in pairs $u,1-u$ with
the first in $(0,1/2)$ and give the partners
opposite values in both lists $(A_l),(D_l)$. On $Y=1$ paired evaluations agree and
equal radicals in each pair give (1). This
is the line example of #pl. When $m$ is odd
there are no identically vanishing first tests
at all.

#pagebreak()
= Isolation away from exact opposition

For comparison there is a direct isolation
statement *at the actual strengths*. Keep the
reflected sites, $m>=3$, but now allow any
nonzero real charges $q_(l,plus.minus)$ with
at least one nonzero pair sum. Assume every set
of four distinct signed nodes with sum zero
consists of two complete pairs. No quantitative
margins are needed.

Then every off-plane physical root is isolated
on its complex lift. Suppose otherwise and take
a curve of critical points through the lift. Use
the compact normalization as on page three. On
this curve the homogeneous squared distances are
$
      g_T=a(T^4+T^2)-2 Y T^2+D-2 X T
$
in projective coordinates $[a:X:Y:D]$. We have
the three derivative equations
$
             sum_T frac(q_T,r_T^3)(1,T,T^2)=0
$
in monic coordinates. Scaling all the radicals
equally preserves them.

At a point with a vanishing $g_T$ the four
smallest moduli are comparable. Indeed invert
the three Vandermonde columns for the three
smallest and use the equations to bound their
coefficients by a fixed multiple of the largest
remaining coefficient. Four vanishing evaluations
force $a!=0$, since otherwise a nonzero polynomial
of degree at most two would have four zeros. The
quartic then has these four roots of sum zero.
Thus the vanishing evaluations occur on two
complete pairs, with equal orders.

#pagebreak()
= Equal divisors and the remaining gap

Each quotient $g_(a_l)/g_(-a_l)$ is now constant
on the compact normalization. If $X$ is not
identically zero, taking the difference of the
evaluations within each pair shows that all
$g_T$ are constant multiples of $X$. For $m>=3$
quadratic interpolation of the pair averages then
makes the projective position constant, which
cannot give a curve.

Consequently $X=0$ on a putative curve.
The two radicals at each level agree identically
since they agree at the physical lift. Thus
$
          sum_l frac(q_(l,+)+q_(l,-),r_l^3)(1,u_l)=0 .
$
These equations have only finitely many monic
quadratics, as on page four of
#link("maxwell-folded-potential.typ")[the folded potential estimate].
For one or two surviving columns use independence.
For at least three, a curve would have a varying
ratio of surviving evaluations and hence a zero
of one such homogeneous evaluation somewhere.
At most two can vanish there. The two rows with
their independent columns preclude this by the
same largest coefficient comparison.

For a count, #pp requires a quantitative lower
bound on a disk, allowing also the matching
treatment of #oi. Neither isolation nor Theorem 1
ensures (3) for a curve inferred from a very small
local test. In particular a uniform polynomial bound
over all reflected arrays remains open.
