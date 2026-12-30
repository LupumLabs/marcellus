#set document(title: "Patching a Coulomb potential at four small distances")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = math.bb("P")
#let quadric = math.cal("Q")
#let ii = math.upright("i")
#let av = math.op("Avg")
#let conf = link("maxwell-conformal.typ")[the contact span argument]
#let ann = link("maxwell-annulus.typ")[the annulus comparison]
#let sc = link("maxwell-scalar.typ")[the scalar potential estimate]
#let PM = "../proofs/Max/Hypotheses/PolyMax/"

= Patching the potential at a near-circle

For $n$ real sites $p_i$ in the unit ball of $RR^3$ and real
$0<abs(q_i)<=1$, consider off-site real equilibria
$
      sum_i frac(q_i (x-p_i),norm(x-p_i)^3)=0,
        quad U(x)=sum_i frac(q_i,norm(x-p_i)).
$
One circle may come arbitrarily close to four sites. We give
a subexponential upper bound under a quantitative exclusion
starting at *five* sites. No condition on cancellations of
the strengths at a circle is used, even at exact incidences.
There is no lower bound on a nonzero strength.

The first result applies to $abs(U(x))>=c n$, hence to *all*
equilibria of positive charges of sum at least $2c n$, since
then $x$ lies in the convex hull by the equation. A second
result allows signed cancellation, including the zero level,
under a condition on groups of sites. We exhibit examples
with arbitrarily accurate near-circles and *every* choice of
unit signs. The rate in both results is
$
                   exp(O(n (log log n)^2/(log n))). quad (1)
$

The argument is on paper. It uses #sc and #ann.
The new step is a local replacement of the potential,
with a subharmonic comparison across the transition.
A tiny positive slope introduced in this replacement may act
over an arbitrarily long interval. Its cost is controlled by
using the same geometric defect twice, first in the error
of replacement and then in the length of that interval.

#pagebreak()
= A fifth-site threshold

Use the quadric and linear forms
$
 quadric &= { [h:y:w] in pp^4 : h w=y dot y }, \
 g_i &= w-2 p_i dot y+h norm(p_i)^2 .
$
The dot product is bilinear and vector norms are Hermitian.
For any unit representative $Z=(h,y,w)$ on $quadric$ and
$epsilon>0$ write $I(Z)={i:abs(g_i)<=epsilon}$.

*Theorem A.* Fix $0<c<=1$, $D>0$ and an integer $k>=3$ with
$D<=8k/9$. Require the following.
+ Pair distances are at least $c n^(-1/3)$ and triangle
  altitudes at least $c n^(-D)$.
+ For every unit $Z$ we have $abs(I(Z))<=4$, where
  $
        epsilon=c n^(-a), quad
          3/2<=a<3/2+2/(9k).
  $
Then for $a=3/2$ the number of equilibria with $abs(U)>=c n$
satisfies (1). For the indicated $a>3/2$ it is at most
$(2-eta)^n$ for some $eta>0$ and sufficiently large $n$.
Constants may depend on $c,D,k,a$. For example $D=3$ and
$k=4$ give the range $a<14/9$.

The fourth label in #sc had to lie on an exact circle with
the other three once all four were inside the threshold.
Here their departure from a circle has no forbidden scale.
The strict exponential range quoted above is shorter than
the one there. We prove the subexponential result including
the exponent $3/2$ without a stronger threshold for the
transition between the two formulas.

#pagebreak()
= Signed blocks at polynomial margins

Here is a separate result. Fix $A,C>=1$, $0<c,alpha<=1$,
and a positive integer $d$. Assume affine span $RR^3$, pair
distances and triangle altitudes at least $n^(-A)$, and
uniformly for unit $Z$ on $quadric$ and $0<t<=1$,
$
 abs(I(Z)) &<=4 quad (epsilon=n^(-A)), \
 op("card"){i:abs(g_i)<t} &<= C(n t^alpha+n^(1-alpha)). quad (2)
$
Select at least $c n$ disjoint nonempty blocks $G$ of size
at most $d$, each with complex coefficients $v_i$ on $G$,
$abs(v_i q_i)<=1$, $abs(v_i)<=exp(n log log n)$. Extend each such row by
zero outside its block. Require
$
  v_i " constant on " J
      quad "if" quad abs(J)=4, quad
      min_(Z) max_(i in J) abs(g_i)<exp(-n). quad (3)
$
The minimum is over the same unit representatives.
Here (3) applies to each row separately.

*Theorem B.* Under these assumptions (1) bounds the number
of equilibria where at least $c n$ blocks satisfy
$
        abs(sum_(i in G) frac(v_i q_i,R_i))>=c,
       quad
        R_i=frac(norm(x-p_i),sqrt(norm((1,x,x dot x)))) . quad (4)
$
The constants may depend on $A,C,c,alpha,d$.
In fact we will use a slightly tighter cutoff than (3) in
the proof, so the stated exponential threshold suffices.
For a block at an exact contact meeting its support, the
whole contact must be inside the block and the row constant
there. No relation is required at polynomially small errors.

The condition is on the individual block sums. It allows an
arbitrarily distant counted point and imposes no lower bound
on $abs(U)$ or on the total charge.

#pagebreak()
= The two expressions on the lifts

Put $L=2 log n$. At complex strengths $a_i$ with
$abs(a_i/q_i)<=L$ use all lifts
$
    r_i^2=(x-p_i) dot (x-p_i)!=0, quad
                 sum_i a_i (x-p_i)/r_i^3=0 .
$
Choose the frame
$
   Z_0=(1,x,x dot x), quad h=1/norm(Z_0), quad
   Z=h Z_0, quad R_i=sqrt(h) r_i .
$
Then $R_i^2=g_i$. Write
$
  lambda_i=frac(a_i,L R_i^3), quad
  V=sum_i a_i/R_i=L sum_i lambda_i g_i .
$
In particular $abs(lambda_i) abs(g_i)^(3/2)<=1$.
Let $H=product_(i arrow.r j) (R_i+R_j)/2$ on a cycle,
with the division by two on every edge.

The expressions to be used away from the patches are
$
    Y &= abs(H) (h^gamma abs(V)/n)^(k n),
                 quad gamma=frac(k-1,2k) quad "in A", \
    Y &= abs(H) product_(G in T) abs(V_G)^(n/b),
       quad V_G=sum_(i in G) v_i a_i/R_i quad "in B",
$
where $T$ consists of $b=ceil(c n)$ selected blocks. In B
we will take the maximum over these sets.
Both expressions have degree zero under the change from the
affine to the unit frame, including the power of $h$ in A.
Equivalently replace $R_i$ by $r_i$ and $h$ by one. Hence
the logarithms are plurisubharmonic on holomorphic branches.
We use
$
               (C_0 n+log Y)_+ , quad (5)
$
defined to be zero when $Y=0$, with $C_0$ a fixed large
constant. Taking the positive part gives uniform
room to patch near zeros of the factors.

#pagebreak()
= A common local calculation

Take a quartet of labels satisfying
$
     abs(g_i)<=u_*, quad
     u_*<=c_* h delta^2, quad "for all four labels", quad (6)
$
where pairwise separations are at least $c delta$ and $c_*$
is sufficiently small depending on $c$. Write $D_i=g_i/h$.
We will take $delta=n^(-1/3)$ in A, $delta=n^(-A)$ in B.
In estimates $≲$ allows constants depending only on the fixed
data of the corresponding theorem, and $asymp$ denotes the
two-sided estimate.

For any three of the four columns $x-p_i$ the determinant
has modulus comparable to the product of the three side
lengths. Indeed the bilinear Gram matrix has entries
$
                  (D_i+D_j-norm(p_i-p_j)^2)/2 .
$
At $D_i=0$ its determinant has modulus one fourth of the
squared product of side lengths. For triangle diameter $d$
this is at least a constant times $delta^2 d^4$. The change
under (6) is $O(c_* delta^2 d^4)$. The determinant of the
Gram matrix is the square of the spatial determinant.

Choose label 4 by requiring the triangle on the other
three vertices to maximize the side product, breaking ties
by a fixed rule. Use the holomorphic coefficients
$
       b_4=1, quad sum_(i=1)^4 b_i (x-p_i)=0 .
$
Cramer's rule gives $0<abs(b_i)≲1$ for all four with
no need for a constant lower bound. Use coordinates centered
at the circumcenter of the first triangle, whose plane is
horizontal and whose radius is $R$. Write the translated
position as $(u,z)$ and site 4 as $(d_0,z_0)$.

#pagebreak()
= The defect in a moving frame

In the coordinates just chosen,
$
           norm(u)≲ c_* R, quad
           abs(z-ii R)≲c_* R
$
after orienting the normal appropriately. Indeed subtracting
the first three equations determines $u$ by a two-by-two
real system with right side $O(c_* delta^2)$. The smallest
altitude of this triangle is at least a constant times
$delta^2/R$, by the formula for the circumradius.
Then $z^2=-R^2+O(c_* R^2)$ since $R≳delta$.
The two choices of contact are separated in this region.

Write $x_0$ for the position corresponding to $(0,ii R)$,
$h_0=1/norm((1,x_0,x_0 dot x_0))$ in the original coordinates,
and $Delta=(x_0-p_4) dot (x_0-p_4)$. We have $h asymp h_0$.
In fact for bounded $R$ both are comparable to one. For
large $R$, both positions have norms comparable to $R$ by
their imaginary parts, and the small first distance gives
$abs(x dot x)≲1+norm(x)$, also at $x_0$.

Using $sum b_i=z_0/z$ and the first three sites on the
horizontal circle gives the exact formula
$
    sum_i b_i D_i
       = Delta - frac(z_0,z) (u dot u+(z-ii R)^2).
$
Indeed the left side is
$norm(d_0)^2+z_0^2-R^2+(z_0/z)(R^2-u dot u-z^2)$.
As $abs(Delta)>=2R abs(z_0)$, the error is at most
$O(c_*^2 abs(Delta))$. In particular
$
                   abs(sum_i b_i g_i) asymp h_0 abs(Delta) .
                   quad (7)
$
All sums on this page involving $b_i$ use the quartet alone.

#pagebreak()
= Solving with each possible omitted column

Suppose a fixed number $T_0>=1$ on this region gives
$
      abs(lambda_j-lambda_i b_j/b_i)≲T_0
                 quad (i,j in I), quad (8)
$
where $I$ here denotes the quartet. It suffices to bound
the coefficients obtained on solving for each triple after
subtracting the multiple of $b$ that removes the remaining
column. We verify this separately for A and B.

Set
$
    Lambda=max_(i in I) abs(lambda_i)/T_0, quad
    zeta=T_0^(2/3) h_0 abs(Delta).
$
For $Lambda$ larger than a fixed constant we have
$
   abs(lambda_4) asymp Lambda T_0, quad
   abs(lambda_i-b_i lambda_4)≲abs(b_i) T_0, quad
   abs(lambda_i) asymp abs(b_i) Lambda T_0 .
$
For the first estimate use (8) omitting column 4. For
the second omit column $i$, then multiply by $abs(b_i)$.
This gives relative control even when one cofactor is tiny.
Using $abs(lambda_i) abs(g_i)^(3/2)<=1$ now yields
$
 sum_(i in I) abs(b_i g_i) &≲ (Lambda T_0)^(-2/3), \
 zeta &≲ Lambda^(-2/3), quad (9)
$
by (7). With $V_I=L sum_(i in I) lambda_i g_i$ put
$
          E=L lambda_4 sum_(i in I) b_i g_i .
$
Then
$
  abs(V_I-E) &≲ L T_0^(1/3) Lambda^(-2/3), \
  abs(E) &≲ L T_0^(1/3) Lambda zeta . quad (10)
$
In any range we also have $abs(V_I)≲L (T_0 Lambda)^(1/3)$.

#pagebreak()
= A subharmonic patch

Here is the precise gluing rule. It will only be used in
open regions with (6) and (8) where the quartet and the
choice of $x_0$ are locally fixed. Importantly,
$
  log Lambda = frac(3,2) log norm(Z_0)
         + log max_(i in I) abs(a_i / r_i^3) - log (L T_0)
$
is plurisubharmonic. Use a constant $B>0$ for which the
region $Lambda>=B$ stays away from the entrance boundary of
the patch. On $Lambda<=B$ keep (5). On $Lambda>=exp(2)B$
use
$
        (C_0 n+log Y' + n s (log(Lambda/B)-1))_+ , quad (11)
$
with $s>0$ constant and $Y'$ using the replacement potential.
In the overlap take the maximum of (5) and (11). The
replacement is also holomorphic in the affine frame.
For instance in (10),
$
              sqrt(h) E = frac(a_4,r_4^3) sum_(i in I)b_i D_i .
$

We check in each application that throughout the overlap,
whenever either test is positive,
$
                abs(log Y-log Y')<=n s/2 . quad (12)
$
In particular both arguments of the logarithm are nonzero
there. At the outer edge $Lambda=B$ the extra term in (11)
is $-n s$, so (5) wins there and just inside. At the inner
edge $Lambda=exp(2)B$ the term is $n s$, so (11) wins there
and just outside. This also covers a tie at zero. Thus the
glued test is continuous and plurisubharmonic, being locally
one test or a maximum of the two. Every choice is invariant
under simultaneous sign flips of strengths and radicals
except for the common cycle factor itself.

#pagebreak()
= The exterior estimate in A

In the rest of the proof of A, put
$
  delta=n^(-1/3), quad X=delta^(-3/4) epsilon^(-1/2)
            asymp n^(1+beta), quad beta=a/2-3/4 .
$
We use (2)–(4) of #sc, pp. 4–6, including their constants.
On writing $I=I(Z)$, they give
$
   op("card"){i:abs(g_i)<=s} &≲ n s
                 quad (delta^2<=s<=1), \
  sum_(i in.not I) abs(g_i)^(-1/2) &≲ X, \
  sum_(i in.not I) abs(g_i)^(-3/2)
       &≲ delta^(-1/4) epsilon^(-3/2). quad (13)
$
For clarity, these pages use only the bound by four on
the number of small labels. Packing a tube about a circle
or a ball gives $O(n s)$ labels at scale $s>=delta^2$
and $O(delta^(-1))$ at smaller scales. Translating the
complex level as on page five there gives the additional
bound $O((s/epsilon)^2)$ for $epsilon<=s<=delta^2$.
That translation puts each small disk of values in the
zero-level test at another normalized position. The fifth-site
hypothesis here suffices for that step. Summing on dyadic
scales gives (13).

Project $W_i=(1,p_i)$ orthogonally to the complement of
$(h,y)$ in the Hermitian metric, writing $A_i$ for the
projection. The field equation implies
$
                       sum_i lambda_i A_i=0 . quad (14)
$
We must control at most four contributions beyond the
exterior in (13). We need bounds both in the patch and at
its entrance.

#pagebreak()
= One or two small columns

As on pp. 7–11 of #sc, put
$
  l=c_1 n^(-D), quad
  tau=min(epsilon,c_* max(h,l) delta^2),
  quad J={i:abs(g_i)<tau}.
$
Choose $c_1,c_*$ sufficiently small. When $h<=l$ there
are at most two members of $J$. Indeed the real and
imaginary parts of $y$ then span two uniformly conditioned
directions if any $g_i$ is small, by $y dot y=h w$.
The differences of sites in $J$ have projections of size
$O(h+tau)$ in these two directions. Thus they lie within
$O(l)$ of a real line, excluding three by the altitude
bound with $c_1$ sufficiently small.

Whenever $abs(J)<=2$ we have
$
                       h^gamma abs(V) ≲ L X . quad (15)
$
Here are details of the estimates being used from #sc.
At small $h$ the least singular value of the columns in
$J$ is at least a constant times $delta$, using the
two uniformly conditioned directions. At $h$ bounded below
one has $tau=epsilon$ for large $n$. For a pair use
the minors with first coordinate of the columns before
projection and $(h,y)$, including the cross product of
the difference with $y-h p_i$. Its bilinear square has
modulus comparable to the fourth power of the separation
in this case, so the singular value bound is of order
$delta^2$. For a singleton the latter bound holds except
within distance $c delta/10$ of its site. There (14)
or the spatial force equation gives
$
     abs(lambda_i g_i) ≲ norm(x-p_i)
               sum_(j!=i) norm(p_j-p_i)^(-3) ≲ delta n log n
$
by separation and packing. This is sufficient for (15).

#pagebreak()
= Three columns and an extra term

To finish (15) away from that singleton, solving (14)
against (13) costs $O(X^3)$ in coefficients even with
the inverse bound $O(delta^(-2))$. Take cube roots using
$abs(lambda_i g_i)<=abs(lambda_i)^(1/3)$.
When $tau=epsilon$, any labels on the threshold itself
obey the same exterior estimates. If $tau<epsilon$ then
$h$ is small. Including up to four extra terms of size
$O(tau^(-3/2))$ now costs at most
$
     O(delta^(-4/3) max(h,l)^(-1/2))
$
after taking cube roots with the inverse bound
$O(delta^(-1))$, also covering those terms in the potential.
After multiplication by $h^gamma$ this is
$O(n^(4/9+D/(2k)))=O(n)$.

For $abs(J)>=3$ one has $h>l$ and the determinant comparison
of page five holds on any triple of $J$. The least singular
value of its three projected columns is at least a constant
times $h delta^2$. Indeed the product of their singular values
is the modulus of
$
      det(W_1,W_2,W_3,(h,y))
$
divided by $norm((h,y))<=1$. The determinant has modulus
comparable to $h$ times the product of the three side lengths.
The largest singular value is bounded and the second is at
most a constant times the diameter by subtracting three
identical columns. This proves the claim.

If there are just three small columns, solving (14)
against (13) thus costs $O(h^(-1) X^3)$, again allowing
terms at $epsilon$. There is one possible extra term from
a label in $I without J$ with $tau<=abs(g_j)<epsilon$.
A direct inversion estimate for that term would lose too
much near infinity.

#pagebreak()
= Suppressing the extra term near infinity

Write $s=abs(g_j)$ for that extra label. Thus
$h$ is small and $s>=c_* h delta^2$. The coefficient
of its column in any of the three projected basis directions
is at most
$
                   O(delta^(-2)(1+s/h)) . quad (16)
$
To see this by Cramer's rule, the numerator determinant
has the extra column, two of the original sites $r,t$ and
$(h,y)$ before projection. Its modulus is
$
    abs(((p_t-p_r) times (p_j-p_r)) dot (y-h p_r)).
$
The projection of $p_t-p_r$ on the plane spanned by the
real and imaginary parts of $y$ is $O(h norm(p_t-p_r))$.
Indeed subtract the equations for $g_t,g_r$, using
$tau<=c_* h delta^2$ and separation. That of $p_j-p_r$
is $O(h+s)$. Their cross product therefore has norm at most
$O(norm(p_t-p_r)(h+s))$. Divide by the lower bound
of order $h norm(p_t-p_r) delta^2$ to obtain (16).

Including $abs(lambda_j)<=s^(-3/2)$, the coefficient
cost is $O(h^(-3/2)delta^(-5))$, which bounds the extra
coefficient itself as well. Set
$
       T(h)=h^(-1) X^3+h^(-3/2) delta^(-5) .
$
For $h>=l$ we have
$
          h^gamma T(h)^(1/3) ≲ X
$
because $gamma>=1/3$ and
$delta^(-5/3)l^(-1/(2k))≲n^(5/9+D/(2k))<=n$ up to
a constant. Taking cube roots again proves (15) when
$abs(J)=3$. In this case every $abs(lambda_i)$ on $I$
is also $O(T(h))$.

#pagebreak()
= The four-label region in A

Patches will be used only where $abs(J)=4$.
Here $I=J$ and (6) holds with $u_*=tau$. The four labels
and the contact choice are locally fixed. Set
$T_0=T(h_0)$, comparable to $T(h)$ by page six.
For any omitted column in the quartet, the remaining three
solve (14) with right side just the exterior terms in (13).
The singular value estimate after (15) proves (8).

At any entrance boundary in the lift space,
$Lambda$ is bounded by a fixed constant. Indeed all four
labels are still at most $tau$ there by continuity.
We have $h>l$ also there by the same line argument with
nonstrict inequalities. If any label is at $tau$, put
it on the right side. The other three still satisfy the
determinant bounds with nonstrict inequalities. Use (13)
when $tau=epsilon$ and (16) otherwise. This bounds all
four coefficients by $O(T(h))$. These estimates apply on
the whole strength range.

Fix $B$ sufficiently large for the gluing rule and the
estimates on page seven. For $Lambda<=exp(2)B$ the crude
estimate below (10) gives (15). For $Lambda>=B$ the
replacement $V'=V-E$ satisfies
$
                         h^gamma abs(V') ≲ L X
$
by (10) and (13). When $zeta=0$ we have $E=0$, so no patch
is needed and (15) remains valid throughout. When
$
                      zeta>=n^(-beta) L^(-2)
$
we also leave the expression unchanged. Indeed by (9),
$Lambda ≲ zeta^(-3/2)$ when $Lambda>=B$, so throughout
this case
$
               h^gamma abs(V) ≲ L^2 n^(1+3beta/2). quad (17)
$
The smaller positive values of $zeta$ require the patch.

#pagebreak()
= Patching at every smaller scale

Take $0<zeta<n^(-beta)L^(-2)$ and use $V'$ in $Y'$.
On $B<=Lambda<=exp(2) B$,
$
       h^gamma abs(E)/n ≲ L n^beta zeta .
$
Use (11) with
$
                 s=C_1 L n^beta zeta
$
for a sufficiently large fixed $C_1$. Thus $s=o(1)$ uniformly.
Whenever either test is positive on the overlap, at least one
of $h^gamma abs(V)/n$ and $h^gamma abs(V')/n$ is bounded
below by a fixed positive constant, since $abs(H)<=C_2^n$.
Consequently both are bounded below there for large $n$.
Their logarithms differ by at most a fixed constant times
$L n^beta zeta$, by the absolute difference bound.
The constant here can be taken independent of $C_1$ once
$s<=1$. This proves (12) for large enough $C_1$, including
the factor $k n$ in $log Y$.

By (9), throughout the use of (11),
$
  s (log(Lambda/B)-1)
      ≲ L n^beta zeta (1+log(1/zeta)) ≲ 1 .
$
For the final bound the maximum on the given interval occurs
at its upper endpoint, and $L=2 log n$. Thus even if the
positive defect is smaller than every prescribed function
of $n$, the cost in (11) is at most $O(n)$.

Together with (17) we obtain a continuous nonnegative
plurisubharmonic test on every holomorphic branch, bounded by
$
       ( C_3 n +log abs(H)
            +k n log (L^2 n^(3beta/2)))_+ . quad (18)
$
The constants can depend on $C_0$. The gluing conditions
at the entrance were checked on the preceding page.
This finishes the local argument for A.

#pagebreak()
= Polynomial geometry in B

Write $P$ for $n^(O(1))$ with constants depending only on
the fixed data in B. It can increase at successive uses.
Here it suffices to patch on the open set where four
$abs(g_i)$ are below $tau=n^(-D')$ with $D'$ a sufficiently
large fixed constant. Near the closure of this set the four
labels are unique by (2). We have $h>=1/P$ there, with a
bound chosen before $D'$. Indeed the line argument on page ten
uses only the altitude bound and works with $l=c_1 n^(-A)$.
Taking $D'$ large then gives (6) and the estimates of pages
five and six, including at the entrance.

All outside $abs(g_i)$ are at least $n^(-A)$. The smallest
singular value on any of the three-column systems of page
eleven is at least $1/P$. Thus (8) holds with $T_0=n^(C_4)$
for some fixed $C_4$, uniformly in these regions. On their
entrance boundaries one label has $abs(g_i)=tau$ and therefore
$abs(lambda_i)<=tau^(-3/2)$. Solving for the other three gives
$Lambda<=P$. This includes labels whose strengths are much
smaller than any inverse power of $n$.

Outside the regions, $abs(lambda_i)<=P$ still holds for
all labels except possibly one, in which case
$abs(lambda_i g_i)<=P$ for that term too. To see this,
there are at most three labels with $abs(g_i)<tau$.
At small $h$ use the one- and two-column estimates of
pages ten and eleven. At $h>=1/P$ the Gram argument handles
a pair or triple. For a singleton, the field gives
$abs(lambda_i) norm(x-p_i)<=P$, and
$abs(g_i)<=norm(x-p_i)^2$. Thus each $abs(V_G)$ outside is at most
$P exp(n log log n)$ by the coefficient bound.

#pagebreak()
= The cost of a few exceptional blocks

Put $N=n log log n$. For any set of blocks all of whose
labels have $abs(g_i)>=n^(-D')$,
$
                     sum_G log^+ abs(V_G) ≲ N , quad (19)
$
with $log^+ 0=0$. Indeed $abs(V_G)<=d L max_(i in G) abs(g_i)^(-1/2)$,
and (2) by integration gives
$
     sum_i log^+ frac(1,max(abs(g_i),n^(-D')))
             <= integral_0^(D' log n)
                   C(n exp(-alpha u)+n^(1-alpha)) dif u = O(n).
$
The same applies to partial blocks using just these labels.

At most four blocks meet a quartet in the patching region.
If $zeta>=exp(-K N)$, for a fixed large $K$, (9) gives
$Lambda<=P exp(3K N/2)$. Thus each block has
$log^+ abs(V_G)=O_(K)(N)$. This also bounds the sum over all
blocks by (19) and disjointness. The estimates outside the
regions give (19) for the whole list there
by allowing up to three exceptional blocks.

For $0<=zeta<exp(-K N)$, (3) applies. Indeed at the unit
frame over the contact $x_0$, the largest modulus on these
four labels is
$
              h_0 abs(Delta)=T_0^(-2/3) zeta < exp(-n).
$
Thus at most one block uses any of the four with nonzero
coefficient, and it uses a common coefficient on all four.
If $zeta=0$, (10) and $E=0$ give $abs(V_I)<=P$ whenever
$Lambda$ is large, with the same bound directly otherwise.
Again the sum in (19) over the whole list is $O(N)$.

#pagebreak()
= Replacing a block

For $0<zeta<exp(-K N)$ take
$
                B=zeta^(-1/3), quad s=zeta^(1/12).
$
Thus $B$ exceeds the polynomial bounds at every entrance.
For $Lambda<=exp(2) B$ we have $abs(V_I)<=P$, by (10) and
the crude bound at small $Lambda$. In the replacement
expression simply delete the four labels from the block
where they occur, keeping a zero factor if it becomes empty.
The resulting logarithm, after taking the positive part
as in (11), then contributes zero for a selection containing
that empty factor. At all $Lambda$ the other terms and the
remaining partial block satisfy (19).

On the overlap,
$
              abs(V_I) ≲ P (Lambda^(-2/3)+Lambda zeta)
                           ≲ P zeta^(2/9).
$
After the common coefficient is applied the block difference
is therefore at most $P exp(N) zeta^(2/9)$.
If the changed block is in $T$ and either (5) or (11) is
positive, its value in the positive test has modulus at least
$exp(-C_5 N)$. Indeed all *other* block values together have
sum of positive logarithms bounded as in (19), $n/b$ is
bounded above and below by fixed positive constants, and
$abs(H)<=C_2^n$. Here $C_5$ is independent of $K$. Taking
$K$ large gives (12), since $2/9-1/12>0$.
If the block is absent the logarithms agree wherever needed.

By (9) the bias through the patch costs at most
$
              O(n zeta^(1/12) (1+log(1/zeta)))=O(n).
$
Consequently the maximum of the glued tests over all $T$
is continuous and plurisubharmonic on branches, bounded by
$
                   ( C_6 N + log abs(H) )_+ . quad (20)
$
No cardinal factor for the choices of $T$ occurs.

#pagebreak()
= Visibility at physical lifts

At a real equilibrium with positive radicals, no patch is
active. In A, for large real $norm(x)$ all $g_i$ have
constant lower bounds, and on bounded balls two small
labels in $J$ already contradict separation. The same holds
for the regions in B, taking $D'$ large.

For any cycle, at a counted physical input we have
$
                          abs(H)>=exp(-O(n)).
$
In A use $norm(x)<=1+1/c$ by the potential condition,
and packing to bound $sum_(i!=j) log^+(1/R_i)$ by $O(n)$
after omitting the closest site $j$. Indeed every other
distance is at least $c delta/2$ and the count below
radius $t>=c delta/2$ is $O(n t^3)$. In B use (2)
integrated as in (19) with a sufficiently deep polynomial
truncation. After excluding the closest site this truncation
has no effect by separation on bounded balls and the lower
bound for large real positions. In either case use the
arithmetic-geometric mean on the edges away from $j$ and
the other endpoint's radius divided by two on each of the
two incident edges.

In A we also have
$
         h^gamma abs(V)/n=h^(-1/(2k)) abs(U)/n>=c .
$
In B take the $b$ blocks of (4). Thus in each case a
sufficiently large fixed $C_0$ in (5) makes the final test
at least one at all the counted physical lifts. One may
fix this constant before choosing the constants that depend
on it in the patch.

#pagebreak()
= Averaging the signs

Simultaneous independent uniform flips of $(a_i,r_i)$ to
$(sigma_i a_i,sigma_i r_i)$ preserve the lifted equations.
The signs on the edges are independent uniform relative signs
conditioned on product one. This conditioning costs at most a
factor of two on a nonnegative mean.

In A order the points by cubes of side $delta log n$ as
in #sc. Only $O(n/(log n))$ edges join different cubes or
involve a label with $abs(g_i)<1/(log n)$, by (13).
On each other edge
$
            abs((R_i-R_j)(R_i+R_j)) ≲ delta log n,
$
and the larger factor has modulus at least $(log n)^(-1/2)$.
One relative sign therefore gives modulus at most
$C_7 delta (log n)^(3/2)$. Any edge under either sign costs
at most a fixed constant. For $p>0$,
$
 av abs(H)^p <= 2 exp(O(n p))
   (frac(1+(C_7 delta (log n)^(3/2))^p,2))^(n-O(n/(log n))).
$
In B use cubes of side $n^(-1/4)$, with $O(n^(3/4))$
edges between cubes. Within a cube one relative sign gives
modulus $O(n^(-1/8))$ by the product estimate alone,
without any lower bound on the individual moduli.

Apply $(log t)_+<=t^p/p$ for $t>0$ to (18) or (20).
For A at $a=3/2$ and for B take $p=32(log log n)/(log n)$.
The small factor raised to $p$ is then at most $(log n)^(-3)$.
The average of the final test at any lift is at most
$
                 2^(-n) exp(O(n (log log n)^2/(log n))) .
$

#pagebreak()
= Transfer to a count

For A with $a>3/2$ take $p=t/(log n)$ and choose small
fixed $t>0$ such that
$
                 3 k beta t/2+log frac(1+exp(-t/3),2)<0 .
$
The derivative of this expression at zero is
$3 k beta/2-1/6<0$ in the stated range. Thus the test
averages at most $exp(-eta' n)$ for some $eta'>0$.

Both arrays affinely span space. In A this follows by
packing in a bounded plane at separation $c delta$.
Use the sign-invariant Zariski open set of good strengths
as in #conf, pp. 12–13. There all lifts are simple and form a
finite covering of degree at most $2^n n^(O(1))$. Indeed
the strength columns span at every position off the
distance divisors, giving smooth incidence of dimension $n$,
and the degree bound follows by multihomogeneous Bézout
with distance rows of bidegree $(2,2)$ and field rows of
bidegree $(1,3)$ using inverse radicals. See also
#link(PM+"Annulus/Degree.lean")[the complex bound].

The sum of the glued test over a good fiber is continuous
and separately subharmonic. Sign flips match whole fibers,
so its independent sign average is bounded by the test
average times this degree. For good inputs within relative
error $1/2$ of $q$, apply #ann, removing one sign at a time
on annuli of radius $log n$. This stays within
$abs(a_i/q_i)<=L$. Every line through a good point has
only finitely many punctures, where the uniform bounds give
boundedness. The cost is at most $exp(4 n/(log n))$ in total,
by the half-annulus majorant on p. 13 of #conf.
Combined with the averages this gives the asserted rates
for the sum at good inputs near $q$.

#pagebreak()
= Counting even at a singular input

Each counted lift at $q$ is complex isolated. For A this is
the nonzero potential consequence of the span theorem of
#conf. For B recall the content used here. On an equilibrium
curve $ell_i=q_i/r_i^3$ belongs to the linear span of affine
relations on individual circles. There are no collinear
triples, and each circle contains at most four sites. At the
tested point, for every such relation $b$,
$
                    sum_i b_i D_i=0,
$
since on a circle squared site norms are affine functions of
the site coordinates. By (3), also $sum_i b_i v_i D_i=0$
for each block row. Thus
$
                 sum_i v_i q_i/r_i=sum_i v_i D_i ell_i=0
$
on every curve, contradicting (4) at a counted point.

A point on a positive-dimensional complex component belongs to
an algebraic curve in that component. This proves isolation,
so under all sufficiently small complex perturbations of the
strengths each listed zero has a nearby zero, by conservation
of local holomorphic multiplicity. One can apply this to the
three spatial equations on local analytic choices of radii.
Take good strengths tending to the input and disjoint
neighborhoods of any finite list of counted points. By
continuity of the test near these lifts and the physical
lower bound on page 18, the bounds for the sum pass to the
number of points. This proves both theorems.

The argument for B needs no restriction on signs or mass at
infinity. Nor does it require that the same selection $T$
be visible at every real root. The maximum on each branch
is taken before summing the fibers.

#pagebreak()
= Examples with independent signs

For all sufficiently large multiples $n$ of nine there are
arrays satisfying A at $a=3/2$, $D=3$ and B, on which
(1) bounds *all* equilibria for each of the $2^n$ unit
signings. The arrays can be chosen with a linear number of
positive four-site defects below any prescribed positive
threshold. We verify the needed uniformity in the choice of
the examples.

Use the fixed nine-site block on p. 16 of #sc. It consists of
three horizontal equilateral triangles, with no three sites
collinear and just the intended circles on two pairs from
different levels. No circle has five sites. Shrink the block
to fit within radius $r$ of zero, where $r$ is a small
fixed constant to be chosen. Place $n/9$ independent copies
by rotations, uniform scales in $[1,2]$ and translations in
the ball of radius $1/2$ as on pp. 17–19 there.

We may require with a fixed small $c_2>0$
+ separation $c_2 n^(-1/3)$ and triangle altitudes
  $c_2 n^(-3)$,
+ no quartet from more than one block with all four
  $abs(g_i)<=c_2 n^(-3/2)$ at a common unit frame.

In fact $c_2$ can be chosen before $r$. Here are the details
of this point in the probabilistic construction. The bad
pair, triple and quartet events from multiple blocks have
probabilities at most
$
             O(c_2^3/n), quad O(c_2^2 n^(-6)), quad
                          O(c_2^2 n^(-3))
$
respectively. The estimates are those of #sc, based on
bounded joint densities or, for a triple in one block,
an exterior point in a tube around its circle.

#pagebreak()
= Choosing the small radius

If the labels of an event come from distinct blocks, the
density bounds depend only on the translation distribution.
In particular the above constants for these events are
independent of $r$. A given block meets $O(n^(j-1))$ events
of size $j$ with distinct blocks. Choose $c_2$ first so their
total probabilities at this block are less than $1/64$.
After fixing $r$ the other mixed events have constants allowed
to depend on $r$, but each block meets only $O(n^(j-2))$
of these of size $j$. Their total probabilities tend to zero.
Thus the sum over events sharing a block with any one event is
less than $1/4$ for large $n$. The local lemma argument on
p. 19 there gives simultaneous avoidance. Conditions entirely
within a block, including the absence of five small labels,
follow for large $n$ by compactness of the family of copies.
At infinity three simultaneous distance zeros would require
three collinear sites.

Now allow arbitrary further movements of each site by at most
$n^(-5)$, keeping the original block partition. The separation
and triangle altitudes persist with a fixed factor of slack.
For the latter, the altitude to the longest side is the
cross-product norm divided by that side, so its change is
$O(n^(-5))$ by bounding the cross-product change by the
diameter times the displacement. The mixed quartet condition
persists with $c_2/2$ by the uniform Lipschitz dependence of
$g_i$ on $p_i$. Thus A applies. Also (2) follows for fixed
suitable constants by the tube estimate (2) in #sc, using
$alpha=1/2$ for instance. Taking for B the block rows equal to
one on their nine sites gives (3).

#pagebreak()
= Checking real visibility uniformly

A block lies within distance $3r$ of its translation center
after the perturbation. If the real position has distance
$t>=100r$ from the center, then
$
   abs(sum_(i in G) q_i / norm(x-p_i))
         >= frac(1,t) (1-9 dot 3/97).
$
Indeed the block sum of the nine unit signs has modulus at
least one and the relative change of each reciprocal distance
from $1/t$ is at most $3/97$. Multiplying by $1/sqrt(h)$
gives a constant lower bound in (4) since the centers are
bounded.

The number of centers within $100r$ of any real position
is at most $O((1+r n^(1/3)/c_2)^3)$, by packing one site
of each block in the slightly larger ball. Therefore we
can fix $r$ small compared with $c_2$ so this number is below
$n/18$ for large $n$. At least half the blocks satisfy (4)
for every signing, even at positions outside every fixed
bounded region.

Finally take the further movements as small as desired and
generic. All exact circle incidences disappear, yet the
previously exact defects can be simultaneously smaller than
any prescribed positive number by continuity. All the margins
and constants in the conclusions persist. Even with arbitrary
unit signs these quartets can fail every fixed quadratic test
of #link("maxwell-logarithmic-contacts.typ")[the logarithmic approach]
by choosing the movements sufficiently small at each $n$.
Indeed at each exact quartet the dependence entries are
proportional to $s,-s,-t,t$ for positive $s,t$, as on page
16 of #sc. Their real cube roots cancel, and this one local
choice continues continuously. This comparison concerns only
the quadratic test.

#pagebreak()
= Scope for unrestricted signs

Even singletons can be useful in B. For instance suppose (2)
and its polynomial site conditions hold, and at least $c n$
labels satisfy
$
            abs(q_i)>=exp(-n log log n)
$
and belong to no quartet in (3). The count (1) then holds for
all real equilibria. Indeed take those labels as singletons,
$v_i=1/q_i$. Their normalized potentials have a uniform
positive lower bound in modulus on the physical sheet, since
$g_i<=4$ there. The other charges may have arbitrary nonzero
magnitudes up to one, including arbitrarily small values.
This is a case where the visibility condition has no remaining
dependence on either the signs or the positions of the zeros.

The contact condition for the block test is real. If the
quartets in (3) connect all sites, every row satisfying (3)
is constant on the entire array. For large $n$ no nonzero row
of the required bounded size is then available. For example
small rotations of the stack in
#link("maxwell-near-circles.typ")[the fractional cover estimate],
with maximum angle $exp(-exp(n))$, can have this feature.
That estimate uses the different near-cancellation of
inverse-cube rows at a pair within each triangle. It still
covers those examples under its stated assumptions.

Theorem A has no such component condition. It still needs
the stated real potential lower bound and quantitative
control of the site geometry. These arguments give no
unconditional improvement of the exponential base on general
real arrays.
