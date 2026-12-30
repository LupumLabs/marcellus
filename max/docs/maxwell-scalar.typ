#set document(title: "A scalar potential test for three-dimensional Coulomb arrays")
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
#let masks = link("maxwell-contact-masks.typ")[the integer mask argument]
#let PM = "../proofs/Max/Hypotheses/PolyMax/"

= A scalar potential test

Consider $n$ real sites $p_i$ in the unit ball of $RR^3$, with
nonzero real strengths $abs(q_i)<=1$. At a real point outside
the sites put
$
 F(x)=sum_i frac(q_i (x-p_i),norm(x-p_i)^3),
 quad U(x)=sum_i frac(q_i,norm(x-p_i)).
$
We count equilibria with $abs(U(x))>=c n$, for fixed $c>0$.
For positive charges of sum at least $2c n$, this includes
*every* equilibrium. Indeed (positive) force balance puts $x$
in the convex hull, so all distances are at most two.

Assume spacing at least $c n^(-1/3)$, triangle altitudes at
least $c n^(-3)$ and the following contact condition with
threshold $c n^(-a)$. Near any common complex zero of four
squared distances, the corresponding sites must lie on one
exact circle, and a fifth distance cannot be small. Page two
gives the precise normalization.

*Theorem.* The number of counted points is at most
$
  cases(
    exp(O_(c)(n (log log n)^2/(log n))) & "for" a=3/2,
    (2-eta)^n & "for" 3/2<a<29/18,
  )
$
for large $n$, with $eta>0$ depending on $a$. No lower bound
on the individual strength magnitudes is required. Exact
circles may overlap and may satisfy strength resonances.

We also treat weaker polynomial bounds on triangle altitudes.
All new arguments are on paper. We prove nonvacuity with
explicit local patterns where the equal-load equations of
#masks have full rank.

#pagebreak()
= The normalized condition

Use the smooth quadric and its linear forms
$
  quadric &= { [h:y:w] in pp^4 : h w=y dot y }, \
  g_i &= w-2p_i dot y + h norm(p_i)^2 .
$
The dot product is bilinear. Norms of complex vectors are
Hermitian. For unit representatives $Z=(h,y,w)$, put
$
      epsilon=c n^(-a), quad I(Z)={i:abs(g_i)<=epsilon}.
$
Require that $I(Z)$ has at most three labels, or consists of
exactly four sites lying on a common real circle. This is
required over *all* of $quadric$. The fixed positive constant
$c$ may be decreased so it is at most one. All geometric
constants in estimates can depend on $c$.

This condition differs from requiring polynomial distance
from every four-site contact. Exact circles are allowed.
On the other hand we impose a particular exponent for
the separation from the remaining contacts. A quartet with
an arbitrarily small nonzero error is not treated as exact.

For a finite position use
$
   h=norm((1,x,x dot x))^(-1),
   quad Z=h(1,x,x dot x).
$
In particular $h$ is positive in this choice of unit frame.
For the estimates involving a real power of $h$ we always
use this frame. In any other unit frame that power in an
absolute value is interpreted using $abs(h)$.

The reference scale for lengths below is $delta=n^(-1/3)$.
We will take $3/2<=a<29/18$. The theorem for $a=3/2$ also
applies with any larger threshold by decreasing the threshold.

#pagebreak()
= Why the exponent matters

Vary the strengths to complex numbers $a_i$ with
$abs(a_i)<=2 log n$. Consider the complex lifts
$
 r_i^2=(x-p_i) dot (x-p_i)!=0,
 quad sum_i frac(a_i (x-p_i),r_i^3)=0 .
$
Write
$
         R_i=sqrt(h) r_i, quad V=sum_i a_i/R_i .
$
Thus $R_i^2=g_i$. We will prove
$
              h^(1/3) abs(V) ≲ (log n) n^(1/4+a/2) . quad (1)
$
Only the constants, not the exponent, pay for the three
labels that can approach a distance divisor together with
the fourth allowed by the contact hypothesis.

The expression $h (V/n)^3$ compensates for one power
of a normalized radius under a change of frame. We use its
modulus with $n$ factors $(R_i+R_j)/2$, one on each edge
of a suitable spanning cycle. This gives a holomorphic
expression in the affine frame. Under joint flips of
strengths and radicals the potential is unchanged. On
nearly all edges one of the two relative signs loses nearly
$1/3$ of a power of $n$. At a small positive power of the
test the saving approaches $1/6$ per edge on the logarithmic
scale divided by that power and by $log n$.
By (1) the opposing cost on that scale is
$
                       3(a/2 - 3/4)<1/6 .
$

This follows the numerator method of #conf. In place
of a linear number of separate inverse-cube sums we use one
scalar potential, with a bound adapted to the geometry near
the distance divisors and infinity.

#pagebreak()
= A uniform tube estimate

For $0<s<=1$ put $N_s=abs({i:abs(g_i)<=s})$.
We first prove
$
  N_s &≲ n s && (delta^2 <=s<=1), \
  N_s &≲ delta^(-1) && (0<s<=delta^2). quad (2)
$
Write $x=b+ii u$, $r=norm(u)$, with $b,u$ real. When $r>0$
write $e=u/r$. The conditions for a label are
$
  abs(norm(p_i-b)^2-r^2)<=s/h, quad
  abs((p_i-b) dot u)<=s/(2h).
$
If $h$ is below a sufficiently small absolute constant and
$s$ is also small, a single such label implies $h r$ is
bounded above and below by positive constants. Indeed
$abs(w)<=s+2norm(y)+h$ and $norm(Z)=1$, so $norm(y)$ is
bounded below. Now $y dot y=h w$ shows that real and
imaginary parts of $y$ have comparable lengths.

For $h$ bounded below, either $r<=C sqrt(s)$ and the labels
are within a ball of radius $C' sqrt(s)$, or
$r>=C sqrt(s)$ and the labels are within $O(s/(h r))$
of the circle of center $b$, radius $r$ and normal $e$.
For small $h$ the latter estimate always applies.
For the circle assertion use the normal coordinate bound
and the difference of squares for the radius. In both
cases the required neighborhood has thickness $O(sqrt(s))$.

The length of a circle inside a ball of fixed radius is
bounded uniformly. For large circles use the shorter arc
and the bound on its chord. Thus a tube of thickness $t<=1$
in the unit ball has volume $O(t^2)$, also allowing the ball
alternative. Thicken by a constant times $delta$ and pack
disjoint small balls about the sites to get (2). For $s$
bounded below use the trivial count.

#pagebreak()
= Translating the complex level

For $epsilon<=s<=delta^2$ we also have
$
                     N_s ≲ (s/epsilon)^2 . quad (3)
$
It suffices first to work with $s<=c_1 delta^2$ and $c_1$
sufficiently small depending on $c$. Suppose at least two
labels are present. Then
$
                      h r^2 >=100 s .
$
For small $h$ this follows from the preceding page.
For $h$ bounded below the contrary would place both labels
within $O(sqrt(s))$ of $b$, contradicting separation.

Cover the complex disk $abs(z)<=s$ by $O((s/epsilon)^2)$
disks of radius $c_2 epsilon$ centered in it, for sufficiently
small $c_2>0$. For one such center $z$ put
$
   v=frac(op("Im") z,2h r), quad b'=b-v e,
   quad (r')^2=r^2+frac(op("Re") z,h)-v^2 .
$
Then $r'$ can be taken positive and comparable to $r$.
Write $t=e dot (b-p_i)$. At the new position $b'+ii r'e$,
the new squared distance has real and imaginary parts
$
 op("Re") (g_i-z)/h-2v(t-v),
                 quad 2r'(t-v).
$
Thus after multiplication by $h$ its modulus is at most
$C c_2 epsilon$ for every $g_i$ in the small disk. The new
normalization factor is at most a constant times $h$,
since for small $h$ we have $r' ≳ 1/h$. By the contact
condition there are at most four labels in that disk.

This proves (3) up to $c_1 delta^2$. For larger $s$ in the
stated range it follows already from (2), since
$(delta^2/epsilon)^2 ≳ delta^(-1)$.

#pagebreak()
= Bounds on the exterior sums

Write $I=I(Z)$. The estimates needed outside $I$ are
$
 sum_(i in.not I) abs(g_i)^(-1/2)
      &≲ n + delta^(-3/4) epsilon^(-1/2) , \
 sum_(i in.not I) abs(g_i)^(-3/2)
      &≲ delta^(-1/4) epsilon^(-3/2) . quad (4)
$
For $abs(g_i)>=delta^2$ the first estimate costs $O(n)$ by
summing (2) on dyadic scales, and the second costs at most
$n delta^(-3)=n^2$ by the trivial estimate. The latter is
absorbed since $a>=3/2$.

For the remaining labels, combine (2) and (3). A scale $s$
costs at most a constant times
$
      min(delta^(-1),(s/epsilon)^2) s^(-b)
$
for $b=1/2$ or $3/2$. The transition occurs at
$s=epsilon delta^(-1/2)$. The dyadic sums on the two sides
are geometric, with total of order at most the value at
this transition. This proves (4).

It remains to handle at most four labels. Their distances
may be arbitrarily small, so (4) alone cannot prove (1).
We first control the inverse cubes *modulo* exact affine
relations among these sites. Those relations are invisible
to the scalar potential because the squared norms are
affine in the site coordinates along a real circle.

It suffices for the rest of the proof of (1) to take
$abs(a_i)<=1$. Divide all strengths by a common positive
factor and restore it at the end.

#pagebreak()
= Removing the radial direction

For later use allow the minimum triangle altitude to be
$c n^(-D)$ with $D>=3$ fixed. Put
$
       L_0=(h,y), quad W_i=(1,p_i), quad
       A_i=op("proj")_(L_0^perp) W_i,
       quad lambda_i=a_i/R_i^3 .
$
The projection uses the Hermitian inner product. The field
equation gives
$
         sum_i lambda_i A_i = 0, quad
         V=sum_i lambda_i g_i, quad
         abs(lambda_i) abs(g_i)^(3/2)<=1 . quad (5)
$
Indeed $sum_i lambda_i W_i$ belongs to the complex line
through $L_0$. We have $norm(A_i)<=2$.

Put $l=c_3 n^(-D)$ with sufficiently small fixed $c_3>0$.
Use the smaller of two thresholds to define
$
   tau=min(epsilon,c_4 max(h,l) delta^2),
   quad J={i:abs(g_i)<=tau},
$
where $c_4>0$ is sufficiently small. If $h<l$ then
$abs(J)<=2$. To see this, in the nonempty case the vectors
$op("Re") y, op("Im") y$ have a two-dimensional span
with both singular values bounded below by a constant.
This follows as in (2), using $y dot y=h w$. For any two
labels of $J$ the inner product of their difference with
$y$ is $O(tau+h)=O(l)$ by subtraction. Thus all the sites
of $J$ lie within $O(l)$ of one real line.
For three such sites the altitude to the longest side is
$O(l)$, by bounding the cross product by a constant times
$l$ times the diameter. This is excluded by the choice of
$c_3$.

The use of $l$ affects only the case of at most two labels
in $J$. With $D=3$ it will cost less than the exterior sum.

#pagebreak()
= At least three very small distances

Suppose $abs(J)>=3$, so $h>=l$. Take any triple of $J$.
Write $D_i=g_i/h$ and $d_(i j)=norm(p_i-p_j)$.
The bilinear Gram matrix of the columns $x-p_i$ has entries
$
                (D_i+D_j-d_(i j)^2)/2 .
$
At $D_i=0$ its determinant has modulus
$d_(12)^2 d_(13)^2 d_(23)^2/4$ in the local numbering.
Write $d$ for the diameter of the triple. At least two
sides are comparable to $d$, so this product is bounded
below by a constant times $delta^2 d^4$. Perturbing the
entries by $O(c_4 delta^2)$ changes the determinant by
$O(c_4 delta^2 d^4)$. Hence
$
  abs(det(W_1,W_2,W_3,L_0))
                ≳ h d_(12) d_(13) d_(23) .
$
This uses the square of the spatial determinant for the
bilinear Gram determinant.

If $I$ has four labels the same estimate holds on every
triple of $I$, even if one label is outside $J$. Indeed on
the common real circle, determinants with last column $L_0$
are proportional in absolute value to the areas of the
triangles, by taking affine coordinates in the plane.
These areas in turn are proportional to the products of
their side lengths by the common circumradius.

The product of the three singular values of the columns $A_i$
is the displayed determinant modulus divided by $norm(L_0)<=1$.
The largest is bounded and the second is $O(d)$, by subtracting
a rank-one matrix with three identical columns. Consequently
the least singular value for every triple of $I$ is at least
$
                             c_5 h delta^2 . quad (6)
$

#pagebreak()
= Limiting the coefficients

When $I$ has three elements set $lambda'_i=lambda_i$ on $I$.
For a quartet take a nonzero real affine dependence $b$
of its four sites. All coefficients are nonzero, and
$
           sum_(i in I) b_i A_i = 0,
           quad sum_(i in I) b_i g_i = 0 .
$
The second equality uses the circle. Choose $j$ minimizing
$abs(lambda_i/b_i)$ and put
$
        lambda'_i=lambda_i - (lambda_j/b_j) b_i .
$
Now at most three coefficients remain nonzero and
$abs(lambda'_i)<=2 abs(lambda_i)$. Both sums over $I$ in
(5) keep their values. The coefficient bound is important
for passing from inverse cubes to the potential.

Use (6) to solve for these coefficients in terms of the
outside sum in (5). By (4) we obtain
$
       sum_(i in I) abs(lambda'_i)
        ≲ (h delta^2)^(-1) delta^(-1/4) epsilon^(-3/2).
$
Since $abs(lambda'_i) abs(g_i)<=2^(2/3) abs(lambda'_i)^(1/3)$
and there are at most four terms,
$
         h^(1/3) abs(sum_(i in I) lambda_i g_i)
                       ≲ delta^(-3/4) epsilon^(-1/2) . quad (7)
$
Together with the first estimate of (4) this proves (1)
for $abs(J)>=3$. We have used neither the relative sizes of
the original strengths nor the size of an error term in
a local expansion of the equilibrium equation at a circle.

#pagebreak()
= One or two very small distances

It remains to consider $1<=abs(J)<=2$, and also to allow
$J$ empty. For sufficiently small $h$ each singleton or
pair of columns $A_i$, $i in J$, has least singular value
at least a constant times $delta$. For a singleton use
the nonzero first coordinate of $W_i$ and the lower bound
on $norm(y)$. For a pair use the three-column volume with
$L_0$. The minors involving the first row include the
components of
$
                  (p_j-p_i) times (y-h p_i).
$
This cross product has norm at least a constant times
$d_(i j)$ since the real and imaginary parts of $y$ span
two directions with uniform conditioning. The columns are
bounded above.

For $h$ bounded below we have $tau=epsilon$. For a pair
the same minors have norm at least a constant times
$d_(i j)^2$. Indeed with $u=p_j-p_i$ we have
$
  u dot (x-p_i)=(d_(i j)^2 + D_i-D_j)/2,
  quad (x-p_i) dot (x-p_i)=D_i ,
$
with $abs(D_i)+abs(D_j) =o(delta^2)$.
The bilinear square of $u times (x-p_i)$ therefore has
modulus comparable to $d_(i j)^4$.

For a singleton in this bounded chart,
$norm(A_i) ≳ norm(x-p_i)$ by the two-column volume with $L_0$.
Thus a bound by a positive constant times $delta^2$ holds
from below unless $norm(x-p_i)< c delta/10$.
In that case all other $abs(g_j) ≳ d_(i j)^2$. Then
$
   abs(lambda_i g_i)
     ≲ norm(x-p_i) sum_(j!=i) d_(i j)^(-3)
     ≲ delta n log n
$
by (5) and packing on dyadic shells around $p_i$.
This exceptional case satisfies (1) directly.

#pagebreak()
= Completing the potential estimate

For $h$ bounded below and no exceptional singleton, the
preceding lower bound of order $delta^2$ and (4) give (7)
by the same calculation as for three labels.

For small $h$, in solving for the coefficients on $J$ we
must include the labels of $I without J$ in the exterior.
Each such label contributes at most a constant times
$
              (max(h,l) delta^2)^(-3/2)
$
to the norm of the exterior sum with columns $A_i$.
There are at most four of them. The solution uses an
inverse bound of order $delta^(-1)$ for the columns on $J$.
Taking cube roots as in (7), the contribution to $abs(V)$
from $I$ is therefore at most a constant times
$
 delta^(-3/4) epsilon^(-1/2)
            + delta^(-4/3) max(h,l)^(-1/2).
$
Here we enlarged $delta^(-5/12)$ to $delta^(-3/4)$ in the
first term. This estimate includes the extra exterior
labels themselves, and also applies if $J$ is empty.

Multiplication by $h^(1/3)$ with $D=3$ makes the second
term at most $O(n^(4/9+3/6))=o(n)$. The first term is
$O(n^(1/4+a/2))$. This proves (1), after restoring the
factor $2 log n$ in the strengths.

More generally take any fixed integer $k>=max(3,D)$. We have
$
             h^((k-1)/(2k)) abs(V)
                 ≲ (log n) n^(1/4+a/2) . quad (8)
$
Indeed the same extra term after multiplication is now at
most $O(n^(4/9+D/(2k)))$, and the other estimates use just
$(k-1)/(2k)>=1/3$.

#pagebreak()
= The holomorphic expression

Take $k=3$ for the theorem, or use (8) for the extended
range. Order the sites by cubes of side $delta log n$,
keeping sites from each cube consecutive. Form a directed
cycle through this list. For $p>0$ use the test
$
  W=abs(product_(i arrow.r j) frac(R_i+R_j,2))^p
             (h^((k-1)/2) abs(V/n)^k)^(n p) .
$
The frame factors cancel. In affine coordinates this is
the $p$th power of the absolute value of
$
          (product_(i arrow.r j) frac(r_i+r_j,2))
                  (frac(1,n) sum_i a_i/r_i)^(k n).
$
Hence it is continuous and plurisubharmonic on the lifts
where no radical is zero, also as a function of the strengths.

At a counted physical input $a_i=q_i$ with positive $r_i$,
we have $abs(U(x))>=c n$, so $norm(x)<=1+1/c$. Let $j$ be a
closest site. By the arithmetic and geometric means on
all edges except those incident to $j$, we have
$
 product_(a arrow.r b) frac(r_a+r_b,2)
          >= frac(sqrt(r_(j_-) r_(j_+)),4) product_(i!=j) r_i ,
$
where $j_-,j_+$ stand for the two neighbors.
Every other distance is at least $c delta/2$ by separation.
By packing, the number below any radius $t>=c delta/2$ is
$O(n t^3)$, so $sum_(i!=j) log^+ (1/r_i)=O(n)$.
Consequently
$
                         W>=exp(-O(n p)) . quad (9)
$
Excluding one site in this calculation allows its charge
to be arbitrarily small.

#pagebreak()
= Averaging the signs

Under simultaneous flips of $(a_i,r_i)$ by independent
uniform signs, the potential factor is unchanged. Relative
edge signs have the law of independent uniform signs
conditioned on product one. This costs at most two in a
nonnegative upper bound.

At most $O(n/(log n)^3)$ edges cross between cubes.
By (2), at most $O(n/(log n))$ edges meet a label where
$abs(g_i)<1/(log n)$. Every remaining edge satisfies
$
 abs((R_i+R_j)(R_i-R_j))=abs(g_i-g_j)
                                     ≲ delta log n .
$
The larger of the two factors has modulus at least
$(log n)^(-1/2)$, so the smaller has modulus at most
$C delta (log n)^(3/2)$. All factors are bounded above
by a constant, also on the exceptional edges.

Put $beta=k(a/2-3/4)$. By (8) the average on each full sign
orbit of a lift satisfies
$
 av W <=
    2 exp(n p (beta log n + O(log log n)))
    (frac(1+ (C delta (log n)^(3/2))^p,2))^(n-O(n/(log n))).
    quad (10)
$
Constants may also depend on the fixed $D,k$.
The estimate is uniform on the indicated strength range,
regardless of the sizes of the individual nonzero radicals.

When $a=3/2$ take $p=12 (log log n)/(log n)$. Then
$(C delta (log n)^(3/2))^p<= (log n)^(-3)$ for large $n$.
The bound in (10) is
$
               2^(-n) exp(O(n (log log n)^2/(log n))).
$

#pagebreak()
= From an average to the initial signing

If $beta<1/6$, choose a small fixed $t>0$ with
$
                beta t + log frac(1+exp(-t/3),2)<0 .
$
The derivative at zero is $beta-1/6$. Thus taking $p=t/(log n)$
in (10) gives $av W<=exp(-eta' n)$ for some $eta'>0$ and
all large $n$.

For clarity we specify the transfer. The sites affinely span
space for large $n$, since a bounded planar set can accommodate
only $O(delta^(-2))$ points at the assumed separation. As in
#conf, page twelve, use the sign-invariant nonempty Zariski
open in complex strengths where all lifts are simple and form
a finite covering of degree $2^n n^(O(1))$ at most.
This follows from the spanning of the columns at every
position and multihomogeneous Bézout. The sum of $W$ over
a fiber is continuous and separately subharmonic there.
Sign flips identify whole fibers. The independent sign
average of this sum is bounded by (10) times the degree.

Use good inputs within relative error $1/2$ of $q$, and
apply #ann one coordinate at a time on annuli of radius
$log n$ about the input scales. These annuli stay inside
$abs(a_i)<=2 log n$. Each line through a good point misses
only finitely many inputs. The sign bound gives boundedness
near the punctures. The cost is at most $exp(4 n/(log n))$,
as detailed in #conf on page thirteen. This bounds the
full sum at the good inputs.

Every counted original lift is complex isolated by the span
theorem of #conf, since there are no collinear triples and
the potential is nonzero. Each therefore contributes a
nearby lift at all sufficiently close good inputs by
conservation of local holomorphic multiplicity. Use disjoint
neighborhoods and (9), passing to the limit.

#pagebreak()
= Range and consequences

For $a=3/2$, the degree and sign average combine to give
the asserted subexponential estimate after including the
annulus cost and the inverse of (9). For $beta<1/6$ the
same argument gives
$
               2^n exp(-eta' n + o(n)),
$
which is at most $(2-eta)^n$ for suitable fixed $eta>0$.
In particular $k=3$ gives the exponent $29/18$ in the
strict inequality on page one.

For any fixed $D>=3$ the same conclusions hold with the
minimum triangle altitude relaxed to $c n^(-D)$ and
$
                3/2<=a< 3/2 + 1/(3k),
       quad k=ceil(D).
$
This includes the same subexponential conclusion at $3/2$,
with the implicit constant now allowed to depend on $D$.

For signed strengths no assumption on the total mass is
needed. The estimate concerns the region $abs(U)>=c n$.
For example a fixed fraction of positive charges of order
one gives the required lower bound for a wholly positive
array after decreasing $c$. The argument gives no uniform
count for arbitrary signed equilibria on the zero level.

We finish with nonvacuity. In particular the threshold
$c n^(-3/2)$ can coexist with a linear number of quartets
at *exact* contacts, each satisfying the quadratic
cancellation in
#link("maxwell-logarithmic-contacts.typ")[the logarithmic contact argument].
It can also coexist with arbitrary smaller positive charges,
though prescribing those charges need not preserve the
quadratic cancellation.

#pagebreak()
= A fixed block of nine sites

Use three levels of the configuration in #conf, pages
fourteen and eighteen. With $u_1,u_2,u_3$ the vertices
of a horizontal unit equilateral triangle centered at zero,
take the nine sites
$
                  p_(l a)=(s_l u_a,z_l)
         quad (1<=l<=3, quad 1<=a<=3)
$
with distinct positive radii and distinct heights.
They can be chosen with no three collinear and no four
concyclic except
$
             (l a,l b,j a,j b), quad l!=j, quad a!=b.
$
These are always cyclic isosceles trapezoids.
For example choose three distinct radii first and vary
the heights successively. A new vertex avoids all old
lines and circles determined by two and three sites by
excluding finitely many heights. Pairs on two levels must
be parallel for coplanarity. For a new pair and singletons
on different older levels the old joining line is not
horizontal. Coplanarity requires it to meet the new edge
line. At most one height works, since neither old vertex
lies in the vertical plane swept by that line. Its equation
in horizontal coordinates is $u_d dot y=-s_l/2$ for the
third vertex $d$, impossible at another radius.
Three vertices on one level determine a horizontal circle.

At equal strengths, the affine dependence
$(s_j,-s_j,-s_l,s_l)$ on each indicated quartet cancels
in pairs after taking real cube roots, as in #conf.
A row with zero total on every quartet satisfies
$
      v_(l a)+v_(l b)+v_(j a)+v_(j b)=0 .
$
With three levels all pair sums on each level vanish,
hence the entire row vanishes. Thus even differences of
two equal-load rows on the union of disjoint copies must
be zero.

#pagebreak()
= Random placement of the blocks

Take $n$ a large multiple of nine. Place independent copies of
a fixed block by random similarities. First shrink the fixed
block into the ball of radius $1/8$ about zero. Use rotations
uniform in $op("SO")(3)$, scales uniform on $[1,2]$, and translations
uniform in the ball of radius $1/2$, independently.
Thus sites are in the unit ball. Every single site and
every ordered pair from a block have bounded densities in
three and six dimensions respectively. For the pair, the
difference has bounded density on a fixed spherical shell
by the rotation and scale, and translation supplies bounded
density for the remaining position conditionally on that
difference.

Within a block the separation, altitude and contact conditions
hold uniformly with fixed sufficiently small thresholds, by
compactness. Indeed violation by a sequence tending to zero
threshold gives an unintended exact contact or five common
labels in a limiting block, impossible. For a fixed triple
in a block and a fourth site from outside, the probability of
all four $abs(g_i)<=epsilon$ somewhere is $O(epsilon^2)$.
The three small values force a point within $O(epsilon)$
in a bounded affine chart of one of the two exact centers.
This follows uniformly by compactness and the invertible
spatial derivative at each center. The fourth site then
must lie in a tube of thickness $O(epsilon)$ about the
corresponding real circle, of volume $O(epsilon^2)$.

For the other mixed quartets the four positions have a bounded
joint density. The next page proves that the same probability
bound holds in this case. All constants in these probability
estimates are fixed for the chosen block. We use them with
$epsilon=c n^(-3/2)$.

#pagebreak()
= Probability for four freely placed sites

Assume just bounded joint density in the four unit balls.
For the part with $h$ bounded away from zero, work in a
bounded region of the complex $x$ chart. At a contact test
we have $abs((x-p_i) dot (x-p_i))<=C epsilon$ on all four
sites. If $norm(u)<=C' sqrt(epsilon)$, the four sites are
within $O(sqrt(epsilon))$ of one another. This costs
$O(epsilon^(9/2))$ by integrating the last three positions.

For a dyadic range $r<=norm(u)<=2 r$ above this cutoff,
take a grid in the six real coordinates of $b,u$, with
spacing $c' epsilon/r$. It has $O(r^9 epsilon^(-6))$
points, since $b$ remains bounded. A nearest grid point
still has squared distances $O(epsilon)$, since all four
$norm(x-p_i)$ are $O(r)$. The allowed volume per site is
$O(epsilon^2/r)$ by a tube of thickness $O(epsilon/r)$
around a circle of radius comparable to $r$. Multiplying
four volumes by the grid size gives $O(epsilon^2 r^5)$,
summable over the ranges.

For the part with small $abs(h)$ use a net of mesh $epsilon$
on the compact complex projective quadric. It has size
$O(epsilon^(-6))$ by smooth coordinate charts. At the nearest
point all four $abs(g_i)$ are still $O(epsilon)$, allowing for
the common phase of the representatives. The real and imaginary
parts of $y$ there span two directions with singular values
bounded below as on page seven. The volume per site is
$O(epsilon^2)$, since on each parallel two-plane in these
directions the real map $p mapsto (op("Re") g_p,op("Im") g_p)$
is an invertible affine map plus a perturbation of uniformly
small Lipschitz constant on the unit ball. This gives another
$O(epsilon^2)$ after multiplication by the net size.

#pagebreak()
= Simultaneously avoiding the bad events

For mixed pairs take as bad event a distance below
$c n^(-1/3)$, of probability $O(c^3 / n)$. For mixed triples
exclude any altitude below $c n^(-3)$, of probability
$O(c^2 n^(-6))$ by bounded density and tube volume about
the joining line of the other two sites. For mixed quartets
exclude the event on the preceding pages, of probability
$O(c^2 n^(-3))$. The constants are independent of $c$.
These events cover every possible violation outside the
individual blocks.

Events whose block sets are disjoint are independent,
also for one event against the joint collection disjoint
from its blocks. Each block meets $O(n^(j-1))$ events of
size $j$ for $j=2,3,4$. Thus for fixed small enough $c$,
the sum of the probabilities of the neighbors of any
event is below $1/4$, where neighbors share a block.

For completeness, given avoidance of any other events,
the conditional probability of one event is at most twice
its original probability. Induct on the number of conditions.
If no neighbors are present this is independence. Otherwise
condition first on avoiding the non-neighbors. After that,
the probability of avoiding the neighbors is at least
$1/2$ by induction and the union bound. Dividing by this
probability proves the assertion. The conditioning events
have positive probability at each step, by the same induction
since individual probabilities are below $1/4$.
It follows that joint avoidance has positive probability.

This proves nonvacuity at the threshold $c n^(-3/2)$ for
arbitrarily large $n$. Each block retains its exact circles
under similarity, so equal unit charges give a family at
the subexponential endpoint with a linear number of exact
quadratic cancellations. The geometric assumptions, including
the particular spacing and threshold, still restrict the
theorem to a class of configurations.
