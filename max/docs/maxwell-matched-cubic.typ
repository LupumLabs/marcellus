#set document(title: "A linear signed count with positive partners on the twisted cubic")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let pos = "maxwell-positive-cubic.typ"
#let slice = "maxwell-slices.typ"
#let id = math.op("I")
#let span = math.op("span")
#let diag = math.op("diag")

= A linear signed count with positive partners

Use $p(t)=(t,t^2,t^3)$ at any $n>=2$ distinct real parameters
$t>=1$ spaced at least one apart. Put
$
 D_(i j)=norm(p(i)-p(j)), quad Delta_i=min_(j!=i) D_(i j).
$
Choose real strengths $q_t!=0$. Write $P,N$ for the positive
and negative labels.

*Theorem.* For each fixed $K>=1$ there are constants
$epsilon>0$ and $C$ depending only on $K$ with the following
property. Assign each negative label $i$ to a positive partner
$s=s(i)$ so that
$
      D_(i s)<=K min(Delta_i,Delta_s), quad
      sum_(i in N : s(i)=s) abs(q_i)<=epsilon q_s quad (s in P).
      quad (1)
$
Then for every constant $c>=0$, the field
$
      F(x)=sum_t q_t frac(x-p(t),norm(x-p(t))^3)-c e_3
$
has at most $C n$ distinct real zeros off the sites.

In particular on the consecutive integer grid the signs can
alternate, with arbitrary variation among the positive
strengths, if each negative magnitude is sufficiently small
compared with its adjacent positive partner. There is no lower
strength bound, no restriction on distances between zeros and
no nondegeneracy assumption. In (1) the partners themselves may
be arbitrarily far apart in space.

The proof builds on the #link(pos)[positive count]. It is
qualitative in the constants. The main new difficulty is that
at a negative pole the natural limit can have a whole circle
of zeros. A fourth scalar equation survives the limit and cuts
this circle.

#pagebreak()
= Proof by sequences

Suppose the statement fails at some fixed $K$. Then there are
arrays satisfying (1) with $epsilon -> 0$ and finite samples of
zeros whose sizes divided by $n$ tend to infinity. All limits
and uniform estimates below refer to this sequence or its
subsequences. Constants may depend on $K$ and on any explicitly
fixed parameters. We use the positive proof with its original
page numbers.

First fix $eta>0$ and consider just zeros with
$
                   d_t=norm(x-p(t))>=eta Delta_t
                         quad "for every" t . quad (2)
$
Here $d_s<=(1+K/eta)d_i$ for a negative label and its partner.
Define
$
 S_(+)=sum_(s in P) q_s/d_s^3, quad
 M_(+)=sum_(s in P) q_s s^3/d_s^3 ,
$
and $S_(-), M_(-)$ similarly using the absolute negative strengths.
At any point satisfying (2), $S_(-)<=C_eta epsilon S_(+)$. Also
$
      M_(-)<= C_eta epsilon (norm(x) S_(+) + M_(+)).
      quad (3)
$
Indeed $i^3<=norm(x)+d_i$. For the term with $d_i$ use
$1/d_i^2<=C_eta /d_s^2$ and $d_s<=norm(x)+sqrt(3) s^3$.
This works without comparing the parameters $i,s$ themselves.

At a zero put $S=S_(+)-S_(-)>0$. Then
$
            S x=sum_t q_t p(t)/d_t^3+c e_3 . quad (4)
$
Thus $S norm(x)<=sqrt(3)(M_(+) + M_(-))+c$. Absorb the
$O_(eta)(epsilon S_(+) norm(x))$ term from (3) for sufficiently
late arrays. We get
$
         M_(-)=o(M_(+) + c), quad S=(1+o(1))S_(+) .
$
The constant force is included in this estimate, even when it
is much larger than the contributions of nearby sites.

#pagebreak()
= The two limits away from the poles

By (4), $T=x_3^(1/3)$ is defined with
$
 T^3=(1+o(1))frac(M_(+) + c,S_(+)), quad T>=1-o(1).
$
For $k=1,2$, the power mean inequality on each sign gives
$
     -o(1)T^k<=x_k<=(1+o(1))T^k. quad (5)
$
Indeed the negative $k$th moment is at most
$S_(-)^(1-k/3) M_(-)^(k/3)$. All errors are uniform under (2).

For zeros at large height, the distances in (2) are at least
$c_eta T^2$ with a positive constant. Use $Delta_t>=t^2$
when $t>=T/2$, and vertical distance otherwise. Rescale around
a zero in units $T^2$ and divide the field by $S T^2$. The
subtraction formula on #link(pos)[page seven] uses signed
weights $q_t/(d_t^3 S)$ with negative part of mass $o(1)$.
All kernels in that formula are uniformly bounded on a fixed
small complex neighborhood. The limiting probability and
linear term on page eight are therefore unchanged. The
inequality $1-a>=sum_l w_l$ there still holds, by (5) and
the vanishing normalized second moment of the negative part.
The isolated limit and local count on page ten apply.

For zeros at bounded height, normalized as on page fifteen,
the negative mass $sum_(i in N) abs(q_i)/i^6$ is negligible
compared to $c+sum_(s in P) q_s/s^6$. Indeed $d_t$ is uniformly
comparable to $t^3$ here. The upper bound follows from bounded
position and the lower from (2) on a bounded parameter range
and vertical separation elsewhere. Since $t^3/d_t^3$ is then
comparable to $t^(-6)$, use $M_(-)=o(M_(+) + c)$ from page two.
All sites are uniformly separated from the center. Again the
limiting probability gives a field of the positive class and
the local count applies.

#pagebreak()
= Empty gaps and selection of a pole

As on #link(pos)[page sixteen], the shrinking-cube argument
gives a bounded count under (2) in any one unit interval of
heights $T$. By contradiction this bound holds uniformly over
the late arrays. Take the intervals within forty of at least
one site parameter. They require at most $80 n$ unit intervals.

There is at most one remaining zero satisfying (2) in each
connected gap of $T>=1/2$ farther than forty from all labels.
To check this suppose two such zeros lie in one gap. Throughout
their segment $abs(x_k)<=2T^k$ for $k=1,2$ by (5) and concavity
in $x_3$. For each $t$ the ratio of horizontal to vertical
distance is then at most
$
       frac(6(T^2+t^2),abs(T-t)(T^2+T t+t^2))<=3/20 .
$
Also the vertical distance to this site is monotone along the
segment. It is at least $eta Delta_t/2$ at both ends and
therefore throughout. Thus $S_(-)=o(S_(+))$ on the entire segment.
After reflection of the vertical output, the symmetric part
of the derivative of the positive field is at least
$(1-9/20) S_(+) id$ by the projection estimate on page seventeen.
The negative terms have norm at most $2 S_(-)$. Integration
excludes the two distinct zeros.

It follows that for every fixed $eta>0$, the number of sampled
zeros satisfying (2) is $O_(eta)(n)$ on the given sequence.
By diagonal selection, we can pass to a subsequence and to
samples still of size divided by $n$ tending to infinity such
that for each retained zero there is a site $j$ with
$
                        r=d_j=o(Delta_j) quad (6)
$
uniformly. Indeed use $eta=1/k$ successively, taking an array
late enough that the complementary sample has size at least
$k n$. Assign each retained zero to such a $j$. Some site in
each array then has a number of assigned zeros tending to
infinity. Use these sites from now on.

#pagebreak()
= The background at one site

Write $H_j$ for the field with label $j$ omitted and put
$
 S_j=sum_(t in P,t!=j) frac(q_t,D_(j t)^3), quad
 b_j=norm(H_j (p(j))), quad q_j^+=max(q_j,0).
$
For each negative $i!=j$ assigned to $s!=j$ we have
$
           D_(j s)<=(1+K) D_(j i)
$
since $D_(i s)<=K Delta_i$. If the partner is $j$ itself,
use $D_(j i)>=Delta_j$ instead. Consequently
$
 sum_(i in N,i!=j) frac(abs(q_i),D_(j i)^3)
             <= C epsilon (S_j + q_j^+ /Delta_j^3). quad (7)
$
All comparisons use the actual distances at the pole. They
remain valid up to absolute factors near it by (6). In
particular the partner of a negative pole can be at distance
much greater than $r$. No comparison of that distance with
$r$ from above is used.

The positive part of the background has the same spectral
bounds as on #link(pos)[page five of the positive proof] in units of $S_j$ when
$S_j>0$. Its increment over distance $r$ has norm between
$S_j r/3$ and $3 S_j r$ for late arrays. Use the Taylor
remainder there with $Delta_j$ in place of $j^2$. From (7)
the negative increment is at most
$
             o(S_j r + abs(q_j)/r^2).
$
In particular with $A=abs(q_j)/r^2$, $B=S_j r$ and
$E=norm(H_j (x)-H_j (p(j)))$, we have
$
        B/4 - A/10 <= E <= 4 B + A/10
$
also when $S_j=0$. At any assigned zero $A,E,b_j$ satisfy the
triangle inequalities. Thus the two largest of $A,B,b_j$ are
within a factor ten of one another.

#pagebreak()
= Reduction to a fixed annulus

The last comparison follows explicitly from
$
 A<=b_j+4 B+A/10, quad b_j<=1.1 A+4 B,
                         quad B<=4.4 A+4 b_j.
$
One of the three pair comparisons therefore holds on a
subsample of unbounded size. Since each pair has different
powers of $r$, the radii in this subsample have ratios bounded
by $100$. The pair involves only nonzero terms since $A>0$.

Fix one such radius $r$ per array, set $Y=(x-p(j))/r$ and
divide the field by $r L$ with $L=S_j+abs(q_j)/r^3$.
All these zeros lie in the compact annulus
$1/100<=norm(Y)<=100$. After subsequence selection the
normalized fields converge locally with all derivatives off
zero to
$
 f(Y)=b+M Y+alpha frac(Y,norm(Y)^3), quad
 alpha=lim frac(q_j,r^3 L), quad abs(alpha)<=1. quad (8)
$
The constant $b$ is the limit of $frac(H_j (p(j)),r L)$, bounded
by the equation at the chosen radius and page five. The matrix
$M$ is the limit of the positive background derivatives at
$p(j)$ divided by $L$. Indeed (7) makes the negative background
derivative negligible. Taylor remainders after normalization
are $O(r/Delta_j)$ on bounded sets, also on fixed bounded
complex neighborhoods for the background terms.

The matrix $M$ is symmetric trace free. On the horizontal
plane its quadratic form is at least
$(1-abs(alpha))29/59$ on unit vectors, and its norm is at most
$2(1-abs(alpha))$. If $alpha>=0$ the positive proof on page
six applies without change. If $abs(alpha)=1$, a pure pole
plus a constant also has the local count. In all these cases
the annulus contradicts the unbounded sample by compactness.
We may therefore assume $-1<alpha<0$ and $j$ negative.

#pagebreak()
= Transverse balance at a negative pole

Let $v_j=frac((1,2j,3j^2),norm((1,2j,3j^2)))$ be the unit tangent
at $j$, and let $Pi_j$ be orthogonal projection onto $v_j^perp$.
For $t!=j$ put
$
 z_t=Pi_j (p(t)-p(j))
       =(t-j)^2 (a_j+t h_j), quad
 a_j=Pi_j (0,1,2j), quad h_j=Pi_j e_3.
$
These identities follow by subtracting the linear term of the
cubic at $j$. The two generators have positive inner product,
since
$
         a_j dot h_j = frac(2 j+2 j^3,1+4 j^2+9 j^4).
$
Every $z_t$ therefore has component at least $norm(z_t)/sqrt(2)$
on the unit bisector of the two generator directions. Moreover
$
      norm(z_t) asymp (t-j)^2 (j+t) norm(h_j), quad (9)
$
with absolute constants. Indeed the norm ratio of the generators
is $sqrt(j^4+4 j^2+1)/sqrt(1+4j^2)$ by taking cross products
with the tangent, and this is comparable to $j$.

For a negative $i!=j$ and its partner $s$, necessarily $s!=j$.
We have both $D_(j s)<=(1+K)D_(j i)$ and
$D_(j i)<=(1+K)D_(j s)$ by (1). It follows that
$
                  abs(i-j)<=C abs(s-j), quad i+j<=C(s+j).
$
For the first inequality only the case $abs(i-j)>abs(s-j)$
needs checking. Then $s<=2j+i$, so use
$D_(j t) asymp abs(t-j)(t^2+j^2)$ for $t=i,s$. The second
inequality follows from the first. In particular
$norm(z_i)<=C norm(z_s)$ by (9). These constants depend only
on $K$, even when a matched pair is far from $j$ and very
close together relative to that distance.

#pagebreak()
= An additional scalar equation

In the same scaled coordinates as before, form
$
   B(Y)=sum_(t!=j) q_t frac(z_t,norm(p(j)+r Y-p(t))^3),
   quad B_*=sum_(s in P) frac(q_s norm(z_s),D_(j s)^3)>0.
$
The negative terms in $B(0)$ have total norm at most
$C epsilon B_*$ by the partner comparisons on page seven.
The positive terms have the common bisector bound, so
$
       norm(B(0)) >= (1/sqrt(2)-C epsilon) B_* .
$
In particular, on every bounded set of $Y$,
$
     frac(B(Y),norm(B(0)))=frac(B(0),norm(B(0)))+O(r/Delta_j).
$
This holds also on fixed complex balls using the positive local
branches, since the relative change in each inverse cube is
$O(r/Delta_j)$ there. Thus even if the transverse moment is
negligible on the main field scale, its direction is controlled
on the new scale.

The uniform vertical force term needs a small adjustment.
The actual transverse vector for (1) is
$
                       B_(c)(Y)= B(Y)+c h_j .
$
As $h_j$ belongs to the same cone, all the estimates just proved
hold with $B_c$ and $B_*+c norm(h_j)$. In particular, after
a subsequence, $v_j -> v$ and $frac(B_(c)(Y),norm(B_(c)(0))) -> w$
for perpendicular unit vectors $v,w$.

At every zero of the original field,
$
         det(v_j,Y, frac(B_(c)(Y),norm(B_(c)(0))))=0 . quad (10)
$
Indeed its transverse part is a scalar multiple of $Pi_j Y$
minus $B_(c)(Y)$, since the self term points along $Y$.
This proves (10) without dividing by that scalar. Equation
(10) converges holomorphically to the linear equation of the
plane $L_0=span(v,w)$.

#pagebreak()
= A planar limit with indefinite background

From the unbounded sample in the compact annulus choose a
subsequence with unboundedly many points concentrating at
one point $Y_0$. Then $Y_0 in L_0$, $Y_0!=0$, and $f(Y_0)=0$.
Solve (10) near $Y_0$ for the coordinate normal to $L_0$.
The derivative in that coordinate tends to $plus.minus 1$.
The resulting holomorphic graphs over a fixed complex
neighborhood converge to the zero graph. This follows from
the contraction argument on #link(pos)[page four] in one
complex unknown, using the uniform convergence on a larger
neighborhood.

On each graph restrict the two field components parallel to
$L_0$. They converge holomorphically near $Y_0$ to
$
      h(Y)=b_0+A Y+alpha frac(Y,norm(Y)^3), quad Y in L_0 ,
$
where $A$ is the symmetric compression of $M$ to $L_0$ and
$b_0$ the orthogonal projection of $b$. As always, the complex
version uses the bilinear square and the root positive at the
real center.

The matrix $A$ has one positive and one negative eigenvalue.
The plane contains a horizontal direction, positive by page
six. The tangent direction $v$ is negative. In fact, with the
secant unit vector $d$ chosen with positive coordinates and
vertical component, the bounds on #link(pos)[page five] give
$
            v_j dot d >= frac(3,sqrt(14)) frac(7,sqrt(59))
                          >1/sqrt(3).
$
This uses $j>=1$ and only the vertical components. The
quadratic form of each positive background kernel derivative
on the tangent is therefore negative by a fixed fraction of
its inverse cube. On dividing by $L$ and passing to the limit
the normalized positive mass tends to $1-abs(alpha)>0$.
This verifies strict negativity, also at a bounded pole index.

#pagebreak()
= The axial collision

Every real zero of $h$ is isolated. Set
$lambda=alpha/norm(Y)^3<0$ and solve
$
        (A+lambda id)Y=-b_0, quad lambda^2 norm(Y)^6=alpha^2 .
$
Off the exceptional scalar this yields a nontrivial rational
equation as on #link(pos)[page six]. Indeed the substituted
left side in the second equality tends to zero as the scalar
tends to negative infinity. The exceptional scalar has
a one-dimensional kernel and the remaining sphere constraint
cuts the affine line in at most two points. The local count on
page four there, in two variables with one unknown eliminated,
applies whenever $D h(Y_0)$ has rank at least one.

It remains possible that $D h(Y_0)=0$. With $d=Y_0/norm(Y_0)$
and $lambda_0=alpha/norm(Y_0)^3$, this requires
$
                   A=-lambda_(0)(id-3 d d^top).
$
In particular $d$ is the negative direction of $A$. Take
orthonormal coordinates with second vector $d$, rescale the
position by $norm(Y_0)$, and write the point as $(X,1+Z)$.
The affine terms of the field cancel the constant and linear
Taylor terms of the radial source. Up to a common nonzero
factor the remaining leading pair is
$
                X Z, quad X^2-2 Z^2 quad (11)
$
after individually rescaling the equations. Indeed the
quadratic part of
$
        frac((X,1+Z),(X^2+(1+Z)^2)^(3/2))
$
is $(-3 X Z,3 Z^2-3 X^2/2)$.

These two quadratic forms have no common nonzero complex
zero. We give the short uniform division argument for this
case so no simple-root hypothesis is hidden at the collision.

#pagebreak()
= Four tests suffice at the collision

Write $A_1=X Z$, $A_2=X^2-2 Z^2$. Consider any sequence of
holomorphic pairs tending on a complex neighborhood of zero
to a pair with leading forms $A_1,A_2$. On a sufficiently
small bidisk about zero, the late pairs have at most four
distinct common zeros.

To see this, shrink both variables by a common factor $rho$,
and divide each function by $rho^2$. In the space of power
series with absolutely summable coefficients, each resulting
function $f_i$ can be made arbitrarily close in coefficient
sum to $A_i$. First choose the factor small for the limit by
Taylor convergence, then take the index large. For the latter
step use uniform convergence on the closed bidisk of radius
two in scaled coordinates and the Cauchy inequalities.

Every series $P$ in this space has a decomposition
$
         P=R+A_1 Q_1+A_2 Q_2,
            quad R in span(1,X,Z,Z^2),
$
linear in $P$ with bounded coefficient-sum norms. Mixed
monomials are divisible by $A_1$. Use
$
 X^2=A_2+2 Z^2, quad
 X^3=X A_2+2 Z A_1, quad
 Z^3=(X A_1-Z A_2)/2
$
for the remaining monomials of higher degree. The uniform
bounds allow summation. Replacing $A_i$ by $f_i$ in the
decomposition gives an error operator of norm less than $1/2$
for sufficiently small perturbations by submultiplicativity.
Decompose the error repeatedly. Summing the remainders
shows that on the common zeros in the unit bidisk the values
of every polynomial lie in the span of those four test values.

Any five distinct points admit arbitrary polynomial data,
by choosing a separating linear function and interpolating
in one variable. Thus there can be at most four, proving the
assertion. This is the order-two instance of the technique in
the #link(slice)[local slice argument].

#pagebreak()
= Conclusion and uniformity

Every original zero in the concentrating sample satisfies (10)
and both projected field equations. The graph over $L_0$ is
single valued near $Y_0$, so distinct original points give
distinct points of the planar system there. At a rank-zero
collision the preceding four-test bound applies. In every
other case the one-variable local count applies. Both
contradict unbounded sample sizes. This completes the proof
of the theorem.

We used $epsilon ->0$ only in a contradiction argument.
Failure of the existence of a fixed pair of constants for a
given $K$ would give a sequence with (1) for $epsilon=1/k$
and samples larger than $k n$. Consequently some single
positive $epsilon$ and some single linear count constant work
simultaneously for every allowed array with this $K$. No
rate of compactness or numerical dominance ratio is asserted.

As a simple sufficient assignment rule, suppose every negative
label has a positive partner at parameter distance at most
a fixed $L>=1$. Then the geometric condition in (1) holds with
$K=O(L^3)$. Indeed the chord length is at most a constant
times $L(i^2+s^2)$, each nearest distance is at least the
square of its own parameter and $max(i,s)<= (1+L) min(i,s)$.
It remains to satisfy the strength condition on each partner.
More general choices can use the full local spacing allowed
in (1).

All charges may vary with the configuration. The required
dominance is local and one-sided. This result leaves open
alternating charges of comparable magnitudes, and arbitrary
assignments of signs without dominance. The argument is on
paper and uses no additional formalized claim.
