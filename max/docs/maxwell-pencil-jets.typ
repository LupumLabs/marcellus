#set document(title: "Pencils and rational jets for symmetric parabolic arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let rt = link("maxwell-rational-tubes.typ")[rational tube argument]
#let og = link("maxwell-opposite-grid.typ")[opposite-pair estimate]
#let ic = link("maxwell-infinity-chart.typ")[inverse-distance chart]
#let cc = link("maxwell-contact-classification.typ")[curve classification]
#let gp = link("maxwell-green-poles.typ")[Green estimate]
#let poly = math.op("poly")
#let wedge = $∧$
#let PP = math.bb("P")

= A jet bound away from reflection

Take $n$ real parameters forming a union of opposite pairs
$
           {t_i}={plus.minus a_j:1<=j<=n/2}, quad
                          0<a_1<...<a_(n/2)<=1.
$
Use planar sites $(t_i,t_i^2)$ and nonzero real strengths
$q_i$. Take $L>=log(n+2)$ and require
$
     abs(t_i-t_l)>=e^(-L) quad (i!=l), quad
              e^(-L)<=abs(q_i)<=1.
$
The strengths need satisfy no pair relations. In particular
we allow arbitrary opposite strengths in each pair and
make no resonance tests on the four-site circles.

Use complex quartics without cubic term, including
degenerations at infinity. In the coefficient space write
$
        P(T)=h T^4+A T^2+B T+C, quad
        cal(F)(P)=sum_i frac(q_i (1,t_i,t_i^2),P(t_i)^(3/2)).
$
Take any choices of the radicals with all evaluations
nonzero, continuing them on disks. We use maximum norms,
including on coefficient vectors and exterior products.

*Pencil theorem.* Suppose $n>=6$ and take $P,H$ with
$
   norm(P),norm(H)<=1, quad norm(P wedge H)>=e^(-L), \
   min_i abs(P(t_i))>=e^(-L), quad
       max(abs(B(P)),abs(B(H)))>=e^(-L).
$
Then for every choice of the signs,
$
    max_(0<=k<n) norm([s^k] cal(F)(P+s H))>=e^(-c n L) .    quad (1)
$
Here and below the constants in the bounds are absolute unless dependencies are indicated.

#pagebreak()
= A bound on a rational disk

For $d>=1$ an integer put
$
 M=(1+L)(n+d+2)^(1+frac(log(d+1),log(n+2))).
$
Let $P(s)$ have four polynomial coordinates of degree at
most $d$, without any restriction on common factors.
On $abs(s)<=1$ require
$
   norm(P(s))<=1, quad abs(P(s)(t_i))>=e^(-L)
                                        quad "for every" i .
$
Also require
$
    sup_s abs(B(P(s)))>=e^(-L), quad
    sup_(s,v) norm(P(s) wedge P(v))>=e^(-L)                  quad (2)
$
on this disk.

*Rational disk theorem.* For $n>=64$,
$
     max_(0<=k<=M^c) norm([s^k] cal(F)(P(s)))>=exp(-M^c).    quad (3)
$
In particular the field has at least this supremum
on the disk. The logarithmic precision and order are
polynomial for polynomial $L,d$. Both are $exp(o(n))$
when $log(1+L)=o(n)$ and $log(d+1)=o(sqrt(n log n))$.

For physical points off the plane, before normalization use
$
          h=1, quad A=1-2Y, quad B=-2X, \
                      C=X^2+Y^2+Z^2.
$
Then the three rows are the zero-field equations in
the #og. In the #ic the case $h=0$ corresponds to zero
inverse distance. We give implications for both charts
at the end.

These are paper estimates. The #rt counts physical zeros
near a rational arc of tiny field, allowing the possibility
of an exact equilibrium circle. Here the projected
moments and symmetry rule out the small field itself
under (2), including on complex sheets.

#pagebreak()
= Grouping the slopes

For the proof of (1) put
$
     lambda_i=frac(H(t_i),P(t_i)), quad
               v_i=frac(q_i,P(t_i)^(3/2)) .
$
Write $E$ for upper bounds $exp(O(L))$ with adjustable
absolute constants. In the grouping argument these bounds
are independent of a large constant $D$ in the choice
$delta=e^(-D L)$. Join labels at slope distance at most
$delta$ and take connected groups. The slopes are bounded
by $E$. For any group choose one of its slopes $lambda$.
The quartic
$
                       H-lambda P
$
has norm at least $1/E$ by wedging with $P$. Its values
on the group have modulus at most $4 n delta$. Five
such values are impossible by interpolation, since the
inverse Vandermonde has norm at most $E$.

For a particular group $I$ there is a polynomial $p$
of degree at most $n-1$ taking value one at its slopes
and zero on the other groups, with coefficient sum in
modulus at most $exp(O_D (n L))$. To see this start with
$
                f(z)=product_(l in.not I)(z-lambda_l).
$
Multiply by the polynomial interpolating $1/f$ at the
distinct group slopes, of degree at most three. In
Newton's formula a divided difference of
$1/(z-lambda_l)$ at $j+1$ nodes $x_0,...,x_j$ is
$frac((-1)^j,product_(a=0)^j (x_a-lambda_l))$.
For products use the divided difference rule summing
over splits with one shared node, from the ordinary
recursion for differences. Thus through order three
we have at most $(n+4)^3$ terms bounded by
$delta^(-n-3)$. Expansion in powers gives the assertion
without any lower bound on gaps within $I$.

#pagebreak()
= A partition into quartets

The Taylor coefficient of order $k$ in (1) is
$
       binom(-3/2,k) sum_i v_i (1,t_i,t_i^2) lambda_i^k .
$
The binomial factor has modulus at least one. Thus if
(1) fails, with $c$ sufficiently large after $D$, the
polynomial on page three gives
$
        norm(sum_(i in I) v_i (1,t_i,t_i^2))<=delta            quad (4)
$
for every group. Since $abs(v_i)>=1/E$, each group
has four labels by the inverse bound $E$ on any three
Vandermonde columns. We proceed under this assumption.

For each group take the real monic quartic
$
  Q_I=product_(i in I)(T-t_i)
       =T^4+b_I T^3+A_I T^2+B_I T+C_I .
$
If $a$ is the leading coefficient of $H-lambda P$, the
difference $H-lambda P-a Q_I$ is cubic with values at
these four nodes of modulus at most $4 n delta$.
Its norm is at most $E delta$. Hence $abs(a)>=1/E$ and
$
   abs(b_I)<=E delta, quad
       norm(Q_I-(H-lambda P)/a)<=E delta .                   quad (5)
$
For distinct groups $I,J$ we have
$norm(Q_I-Q_J)>=1/E$, by evaluating at a node in $I$.

There are at least two groups, since $n>=6$.
Their approximants on the right of (5) have leading
coefficient one, so any two have wedge of norm at
least $1/E$. They form a basis of the span of $P,H$,
with coefficients bounded by $E$ for expressing
either $P,H$ or any other approximant, by a two-row
minor. It follows from the last hypothesis of (1)
that $max_I abs(B_I)>=1/E$.

#pagebreak()
= Three odd power sums

The full node set is symmetric. Summing third, fifth
and seventh powers gives
$
  sum_I B_I=O(E delta), quad sum_I A_I B_I=O(E delta), \
            sum_I (C_I-A_I^2) B_I=O(E delta).                quad (6)
$
Indeed within a group, setting $b_I=0$ in Newton's
identities gives $-3B_I$, $5A_I B_I$ and
$7(C_I-A_I^2)B_I$. The discarded terms are polynomial
in bounded coefficients and contain $b_I$.

Since the $B_I$ are real, the first relation and page
four give two differing by at least $1/E$.
Use the approximants for these groups as basis.
Their pairs of leading and linear coefficients are
independent, with inverse bound $E$. Thus for suitable
complex numbers of modulus at most $E$,
$
  A_I=a_0+a_1 B_I+O(E delta), \
  C_I=c_0+c_1 B_I+O(E delta).
$
By (6), $a_1 sum_I B_I^2=O(E delta)$, whence
$abs(a_1)<=E delta$. Now $sum_I A_I^2 B_I=O(E delta)$
too. The last relation similarly gives
$abs(c_1)<=E delta$. In particular $P$ is within
$E delta$ of
$
                      h(P) Q_I+beta T
$
for any fixed group $I$, with $beta=B(P)-h(P)B_I$.
Here we used the same basis and its inverse bound.

Consequently $P(t_i)=beta t_i+O(E delta)$ for
$i in I$, with $1/E<=abs(beta)<=E$. By the small sum
of the four nodes and their gaps to zero they have
both signs. Fix a square root of $beta$. After
multiplying by its cube, the coefficients $v_i$
are within $E delta$ of real numbers on positive
nodes and purely imaginary ones on negative nodes,
all of modulus at least $1/E$. This uses reality
of the strengths but allows all radical signs.

#pagebreak()
= The role of the linear coefficient

Take real parts in the rescaled (4). It would give
a combination of one to three independent real
columns with coefficients of modulus at least $1/E$
and result at most $E delta$, impossible by the same
Vandermonde bound. All the $E$ losses in pages
three to six used a fixed number of estimates with
absolute exponents independent of $D$. Thus take
$D$ sufficiently large and then $c$ large. This
proves (1).

When the quartets lie exactly on a line we can describe the step
quite simply. A line of monic quartets partitioning
the symmetric set, with nonconstant linear coefficient,
must vary just that coefficient. Such a line cannot
carry an open arc of equilibria even on complex signs. This also
explains why the argument treats projective infinity
without moving the sites or appealing to the #cc.

== An exception on the symmetry plane

A restriction on the pencil is necessary. For
$n=4k$, take levels
$
        a^2=1/2 plus.minus j/(4k), quad 1<=j<=k
$
and both signs of every site parameter $a$.
Put strengths $b,-b$ at parameters $a,-a$ for
$a>0$, where $b=1/(2a)$ on the higher level of a
matched pair and $b=-1/(2a)$ on the lower level.
All gaps and magnitudes have inverse polynomial
bounds. Use the pencil
$
          T^4-T^2+2+s
$
at $s=0$ with positive square roots. The rows of
even degree cancel within each opposite pair and
the odd row cancels between its matched levels
because the two quartic values coincide. The whole
field is identically zero on this pencil, which
includes physical positions $X=0,Y=1,Z^2=1+s$.
One may scale the pencil and shrink its parameter
disk by fixed constants to meet the size, wedge and
distance hypotheses. The linear coefficient vanishes
throughout.

#pagebreak()
= From a small disk to a loop

We prove (3) by contradiction. Take examples with
the exponent $j$ in (3) tending to infinity. In
this contradiction only, replace $M$ by $M^sqrt(j)$
so that it tends to infinity while the failed order
and precision still exceed every fixed power. Say a size
is moderate if it is at most $exp(M^a)$ for some fixed
$a$, visible if its reciprocal is moderate, negligible
if it is smaller than $exp(-M^a)$ for every fixed $a$.
All estimates concern sufficiently late examples.
Use uniform bounds over the indicated lists. We can
pass to subsequences, for instance to arrange a
visible lower bound if a maximum is not negligible.
A product of polynomially many moderate factors is
moderate, with polynomial referring here to $M$.

The field is negligible on the half disk, by the
coefficient assumption and the Taylor tail from the
unit disk bound $n e^(3L/2)$ per row. We will use the
following consequence of the #rt. There is a loop
from a starting point on this smaller disk such that
the field on returning is still negligible throughout
a disk of visible radius there. Exactly four radical
signs change, up to one common sign.

For clarity we prove this for the projected equations.
The winding and hidden-factor estimates on pages
fourteen to eighteen of the #rt concern the projective
derivative on a quadric. We use the same argument
in $PP^3$ with a complex starting disk. In this
setting every four small evaluations in a nonzero
frame give an invertible local chart by using three
evaluations. The proof does not need real motion
or a spatial Hessian bound.

Write $Z$ for the vector of the four coordinates of
$P(s)$ and $g_i$ for its evaluation at $t_i$. Homogenize
the polynomials to degree $d$, allowing common factors,
and $W=Z wedge Z'$ to degree $2d-2$. The latter rule
follows from cancellation of the derivative of any
common scalar. Thus changing the affine parameter by
a fractional linear transformation gives the same
projective derivative up to the corresponding frame.

#pagebreak()
= Leading coefficients and continuation

The coefficients of $Z$ are bounded by one before
any parameter change. At least one coefficient of
$W$ has visible size. Otherwise on the disk all
derivatives of the components of $Z/g_1$ of order
one would be negligible, by the lower bound for
$abs(g_1)$ and the quotient rule. Integration
contradicts (2).

Choose a new point at infinity in $2<=abs(s)<=3$
at inverse polynomial distance in $n+d$ from all
roots of all nonzero entries of $Z,W$ and all $g_i$.
A disk area estimate suffices. In the new coordinate
$z=1/(s-s_0)$ for that point $s_0$, the roots are
bounded polynomially in $n+d$. The coefficient bounds
remain moderate, and one coefficient of $W$ is still
visible, by undoing the change. Factoring the
polynomials gives visible leading coefficients for
that entry of $W$ and for every $g_i$. For the latter
use the visible evaluation on the starting disk.

The flag calculation on pages seven to nine of
the #rt continues the negligible field along any
paths of moderate length and size with visible
clearance from a polynomial list of points. We give
the details needed for moving signs. In the new frame
the field on a fixed smaller initial disk is still
negligible, since the common radical rescaling uses
bounded factors of powers $O(d)$. Use a basis over
the constants from the terms $g_i^(-3/2)$ and their
nonzero initial Wronskians $W_1,...,W_m$, setting
$W_0=1$. Independence implies nonvanishing as germs
by column reduction to distinct Taylor orders at
a regular point. Removing each column's radical
factor leaves a rational determinant of polynomial
degree. Indeed derivatives through order $n$ use
a common denominator given by powers of the $g_i$
of order $O(n)$ per column.

#pagebreak()
= Keeping the losses polynomial in the logarithm

Write
$
   v_1=W_1, quad v_j=frac(W_j W_(j-2), W_(j-1)^2)
                                          quad (2<=j<=m).
$
Starting with any field component $f_0$ the recursion
$f_j=(f_(j-1)/v_j)'$ gives $f_m=0$. Indeed dividing
by a first column and differentiating changes each
initial Wronskian of length $k$ to one of length
$k-1$ equal to $W_k/W_1^k$, by the triangular product
rule. Iteration gives these pivots.

Add all zeros and poles of the rational squares of
the pivots to the singularity list. Start on a smaller
disk of visible radius avoiding these points with
visible clearance and normalize each pivot by its
initial value. This only rescales the successive $f_j$.
The new pivots and inverses are moderate throughout
that disk and along the paths, by factoring the squares
and comparing distances to their zeros and poles with
the initial distances. Even arbitrarily remote roots
cause bounded ratios. Cauchy's estimates on $m$ nested
disks shrinking in total by a factor two give negligible
initial values for all $f_j$. Integrate in reverse order
along the paths, starting with $f_m=0$. Each step costs
only a moderate factor. This proves the continuation
rule, including on a visible disk about the endpoint
when the same clearance holds.

We may include any further polynomial list of points.
Circles below can be joined to the starting disk and
traversed in either direction once they have visible
clearance. Indeed take a line segment to the circle,
detouring along boundaries of unions of small disks
about the forbidden points. One may instead use two
segments through an intermediate point, avoiding
narrow angular sectors at the ends. For the latter
choose the clearance visibly smaller than at the ends
divided by a sufficiently large polynomial in the list
size and path length.

#pagebreak()
= Clusters of roots

Use the roots of the entries of $Z,W$ not identically
zero, and of the $g_i$. Choose $K=M^a$ with $a$ fixed
sufficiently large. In what follows initial moderate
bounds, including the inverse leading coefficients
just specified, are $exp(o(K))$. We can also arrange
this after fixed polynomial powers of those bounds.

At a resolution $l>=K$ use $r=exp(-l)$. We use only
resolutions polynomial in $M$. Exclude intervals of
length $10 K$ centered at the negative logarithms of
the nonzero distances between roots. The roots now
form clusters of diameter at most $r e^(-5K)$ with
mutual gaps at least $r e^(5K)$, by transitivity of
distance below $r$. About a root $z_J$ in a cluster $J$
put $z=z_J+r u$, $1<=abs(u)<=2$. For a listed polynomial
$f$ with $k(f,J)$ roots in $J$ counting multiplicity,
$
             f(z)=a_f r^k u^k (1+O(e^(-4K))),
                      quad k=k(f,J).                         quad (7)
$
The error has the same derivative bound in $u$.
Factor the roots outside the cluster at $z_J$ and
the inside ones at displacement $r u$. This works
on a slightly larger annulus as well.

Require for different orders among entries of $Z$
and the $g_i$ that the central sizes $abs(a_f) r^k$
differ by a factor at least $e^(3K)$. Between cluster
breakpoints the log ratios are affine in $l$ with
nonzero integer slopes. This excludes only a polynomial
number in $n+d$ of further intervals of length $6 K$.
Use fixed cluster representatives between breakpoints.

On each annulus a largest central entry $Z_j$ gives
a frame $U=Z/Z_j$ of bounded size, varying by
$O(e^(-K))$, by (7) and the size separation. Its
denominator is visible by comparison to $g_1$,
whose size is visible by factorization.

#pagebreak()
= The quartet rule

Put $m_J=k(Z_j,J)$ and $k_i=k(g_i,J)$ on this
annulus. When $k_i!=m_J$ the evaluation $g_i/Z_j$
is at most $e^(-K)$ in modulus. Indeed it cannot be
exponentially large in this bounded frame. All evaluations
and their inverses are moderate on the annulus by
factorization, taking the frame into account.

Test a circle in the annulus avoiding the continuation
list with visible clearance. This is possible by
moving its radius by at most $r$, excluding intervals
shorter than $r$ divided by a large polynomial. There
the field in the frame $U$ is negligible with the
continued signs. If some $k_i!=m_J$, the four smallest
evaluations are all at most $e^(-K+o(K))$ and have
mutually comparable sizes within factors $exp(o(K))$.
Indeed the force coefficients on the three smallest
are bounded by the inverse Vandermonde estimate applied
to the remaining terms and the negligible error.
The largest coefficient therefore bounds the fourth
smallest evaluation from above as claimed, by the
lower bound on strength magnitudes.

Four such evaluations determine a monic quartic up
to its leading coefficient with error $e^(-K+o(K))$,
by interpolating the cubic difference as on page four.
The leading coefficient in the frame has modulus at
least $exp(-o(K))$ since one entry is one. Every
other evaluation thus has modulus at least
$exp(-o(K))$ by the node gaps. By order separation
the four small ones have a common order different
from $m_J$. So for every cluster either all
$k_i=m_J$ or precisely four labels have common
excess $k_i-m_J=b_J!=0$ and the others have order
$m_J$. Set $b_J=0$ in the former case.

We seek $b_J=1$, allowing negative excesses
in this reasoning. The winding argument uses two
resolutions to handle common or very close factors
in the homogeneous coordinates.

#pagebreak()
= Winding and visible degree

Take complex linear functionals $A_*$ on the coordinate
space and $Lambda$ on its exterior square, of norm at
most one. We choose them simultaneously for two successive
resolutions below. Arrange $abs(A_* U)>=1/poly(n+d)$
on each annulus and $A_* Z$ of degree $d$. The first
requirement uses just one point per cluster and the small
variation of $U$. A random functional with independent
coefficients in small fixed disks avoids the forbidden
thin bands by conditioning on one coefficient and using
a union bound. Avoiding exact cancellation of a nonzero
leading vector costs zero probability.

The winding of $A_* Z$ on a cluster circle is $m_J$.
Thus $D_l=d-sum_J m_J>=0$ and summing the evaluation
orders gives
$
                          4 sum_J b_J=n D_l .                quad (8)
$
In fact $D_l>=1$. If all poles of $V=Z/(A_* Z)$ were
inside these circles, its values outside would be a
constant plus their principal parts. At test points
on the initial disk with clearance $exp(-o(K))$ from
cluster centers, each circle contributes at most
$r exp(o(K))$ by the Cauchy integral there and the
polynomial boundary bound on $V$.

For this test use two points with wedge at least
$exp(-o(K))$, from (2). Such a pair exists even on
the initial half disk by polynomial interpolation
in both variables. One can move them to the required
clearance by the derivative bound from the coefficients
and the polynomial number of centers. Require $A_* Z$
nonzero there too. Since the original $Z$ is bounded,
the two values of $V$ have wedge at least $exp(-o(K))$.
To use their difference we also arrange $norm(V)$
polynomial there by the same generic choice on the
two unit representatives. This contradicts the bound
on the sum of principal parts and proves the assertion.

#pagebreak()
= Winding of the derivative

Use $omega_J$ for the winding of $Lambda W$.
On a cluster with $b_J>0$,
$
                   omega_J=2m_J+b_J-1 .                     quad (9)
$
Indeed three of the incident evaluations $g_i/Z_j$
are coordinates in the frame $U$. To check the
inverse bound, in all four coordinates their common
kernel is a line spanned by the quartic with leading
coefficient one and these three zeros, by Vandermonde.
Its coefficients have size $exp(o(K))$, and its $j$th
coordinate has modulus at least $exp(-o(K))$ by
the approximation to $U$ on page eleven. This gives
an inverse bound $exp(o(K))$ in the frame.

By (7) the three evaluations are constant multiples
of $u^(b_J)$ to relative errors at most $O(e^(-4K))$,
also after differentiating the relative errors.
Consequently
$
  U wedge partial_u U = u^(b_J-1) (v+E(u)), \
         v!=0, quad norm(E(u))<=e^(-K/2) norm(v).
$
In fact apply the inverse map to the derivatives,
then wedge with the nearly constant $U$.
Wedging is injective on increments with $j$th
coordinate zero with bounded inverse on the image.
Thus the stated relative error follows even when
the derivative itself is small. Choose $Lambda$
with $abs(Lambda v)>=norm(v)/poly(n+d)$ on this
finite list, as on page twelve. Since
$
                 W=Z_j^2 (U wedge partial_u U)/r,
$
the winding is (9).

Also require $Lambda$ to satisfy the same projection
bound for a coefficient vector of $W$ with visible
size as on page eight. Then $Lambda W$ has a
coefficient of modulus at least $exp(-o(K))$.
Move the test radii within the annuli to avoid its
roots by $r/poly(n+d)$ in addition to the previous
exclusions. This has no effect on the orders.

#pagebreak()
= Common factors at a finer resolution

Use a second permitted resolution $l'> (n+d+2)^10 l$
with radius $r'=exp(-l')$. Each finer cluster $J'$
is contained in a coarser one $J$, and its circle
is inside that larger circle. Counting zeros of the
same $A_* Z$ gives
$
 e_J=m_J-sum_(J' subset.eq J) m_(J')>=0,
        quad sum_J e_J=D_(l')-D_l .
$
We have
$
                         omega_J>=2m_J-2 e_J .                quad (10)
$
For the proof subtract from $V$ all principal parts
from inside the finer circles and call the result
$V_0$. On every coarse circle $V$ and $V'$ change
by at most $poly(n+d) r'/r^2$, by the same boundary
integral as on page twelve.

On that circle $V,V'$ are bounded by $exp(O(d l))$
using the lower bound on $abs(A_* U)$, comparison
of $abs(Z_j)$ to $abs(g_1)$ and factorization. Also
$
       abs(Lambda (V wedge V'))
        =frac(abs(Lambda W),abs(A_* Z)^2)>=exp(-O(d l)).
$
For the numerator compare to a point on the unit
circle with modulus at least $exp(-o(K))$, by its
coefficient. Every distance to a root changes by
a factor at least $exp(-O(l))$ by page thirteen,
including for remote roots.
The separation of resolutions therefore preserves
the winding of this expression after replacing $V$
by $V_0$. The numerical factor in the separation
can be increased by an absolute constant if needed.
The poles of $V_0$ inside the coarse circle have
common-denominator order at most $e_J$. The wedge
with its derivative costs at most twice this order
since the derivative of a scalar cancels. Thus
$omega_J-2m_J>=-2 e_J$, as required.

#pagebreak()
= Isolating the four signs

Choose a list of successive permitted resolutions with
the separation just used. Its first entry may be at
most $K (n+d+2)^c$ and the growth factors at most
$(n+d+2)^c$, by the excluded intervals on page ten.
Use
$
          O(1+frac(log(d+1),log(n+2)))
$
steps with a large enough absolute constant. The
largest resolution is polynomial in $M$ by its formula.
Since $1<=D_l<=d$ and $n>=64$, some consecutive pair
satisfies $D_(l')<n D_l/16$. Fix that pair, making
the generic choices simultaneously. The degrees
$D_l$ were already determined by the clusters.

Add (9) over positive excesses and (10) over the rest.
Since $Lambda W$ has degree at most $2d-2$,
$
    sum_(b_J>0) (b_J-1)<=2 D_l-2+2(D_(l')-D_l)=2 D_(l')-2 .
$
If every positive excess were at least two, (8)
would make the left side at least $n D_l/8$,
a contradiction.

Go once around a circle with $b_J=1$ and return
by the reverse path. Relative to the common sign
$(-1)^(m_J)$ exactly four radical signs change, since
they have orders $m_J+1$ inside. Comparing with
the original field by page nine, we obtain
$
    sum_(i in I) frac(q_i (1,t_i,t_i^2),g_i^(3/2))
                      quad "negligible"                       quad (11)
$
on a visible starting disk for these four labels $I$.
Use the original coordinate and original signs again,
which costs only moderate factors. We can shrink this
disk by additional visible factors throughout.
All $g_i$ there have visible lower and moderate upper
bounds.

#pagebreak()
= Reduction to a line

Center this disk at $s_*$ and put $P_*=P(s_*)$.
Divide (11) by any one of its force coefficients.
The resulting four coefficients with one entry one
are negligibly close to a fixed vector, by inverting
the other three columns. Hence $g_i/g_l$ for $i,l in I$
have cubes negligibly close to constant. They are
themselves negligibly close to their starting ratios,
since these are visible and the disk is connected.
In particular their changes are negligible uniformly,
even if we choose the worst point along a sequence.

Choose three of these evaluations and normalize them
by the first. Near constancy imposes two linear
constraints on $P(s)$ up to negligible errors.
They are exact on $P_*$. The common kernel is a
two-dimensional space $W_*$, with a right inverse
of moderate norm for the constraints by Vandermonde.
Thus throughout this disk, and hence on the unit
disk by polynomial interpolation,
$
                        op("dist")(P(s),W_*) quad "is negligible" .
$
Indeed degree $d$ polynomials on the small disk
extrapolate with moderate cost by the coefficient
bounds there and the visible radius.

The line $W_*$ has a basis $P_*,H$ of norm at most
one with $norm(P_* wedge H)$ visible. Use a unit
second direction orthogonal for the Hermitian product.
By (2) at least one of $abs(B(P_*)),abs(B(H))$ is
visible. Apply (1) with a polynomial in $M$ in place
of $L$, using $P_*$ with its starting signs. For
$
                  f(w)=cal(F)(P_*+w H)
$
at least one coefficient of order less than $n$ has
visible size. The next page contradicts this without
assuming that the disk parametrization has nonzero
first derivative at its center.

#pagebreak()
= Using the parameter again

Write the orthogonal projection of $P(s)$ to $W_*$
as
$
                      a(s) P_*+b(s) H .
$
Both polynomials have degree at most $d$ and moderate
coefficients. At $s_*$ the coefficients in this basis
are $(1,0)$. By (2) the supremum of $abs(b)$ on
the unit disk is visible. Work on a visibly smaller
starting disk on which $a$ stays within $1/4$ of one
and $b/a$ stays in the domain of $f$ around zero.
We can do this by moderate derivative bounds, since
the evaluations at $P_*$ are visible. We have
$
                       f(b(s)/a(s)) quad "negligible"
$
on this disk. Indeed the original field is negligible
there, the distance to its projected argument before
common rescaling is negligible and the first field
derivatives along these short segments are moderate
by the distance bounds. The choices of radicals
agree by continuation from the center.

Inside this disk take a circle about $s_*$ of visible
radius avoiding the roots of $b$ with visible
clearance. On the circle $abs(b)$ has a visible lower
bound by comparing each factor to a point of visible
supremum on the unit disk. Thus $b/a$ maps its interior
onto a set containing a disk of visible radius about
zero, by Rouché. Cauchy's estimate now makes every
coefficient of $f$ of order less than $n$ negligible.
This proves (3).

The argument also shows why mere smallness of an
arbitrary approximation error need not suffice. The
logarithmic precision has to dominate the loss involving
$d$ in the continuation and winding argument.

#pagebreak()
= An error bound for the contact graph

Use the nonreflected disks on page six of the #og and
the references there. Here take inverse polynomial gaps
and strength magnitudes with fixed exponent $A_0$,
$n>=64$ sufficiently large and opposite charges in each
pair. For each listed quartet and each choice of initial
roots and exterior signs the disk has holomorphic
monic quartics $P_t$ of the shape on page one, with
$
     P_t (t_i)=t^2 w_i (t)^2 quad (i in I, i!=j), \
           R(t)=P_t (t_j)-t^2
$
for a reference $j in I$. The three force rows hold
using $t$ in place of the $j$th radical before imposing
$R=0$. The moduli and inverse moduli of $w_i$ and
of the exterior radicals, and the coefficient norms
of $P_t$, are polynomially bounded. Choose a common
radius $r=n^(-C_0)$ sufficiently small, depending
only on $A_0$ and the fixed contact thresholds there.
On this disk $abs(B(P_t))$ has an inverse polynomial
lower bound by nonreflection. These bounds use the
disk construction itself, before imposing any lower
bound on the first nonconstant coefficient of $R$.

For any fixed $b>0$ there is a $C$ depending only on
these choices and $b$ such that
$
   sup_(abs(t)<=r) abs(R(t))
     + sup_(abs(t-r/2)<=r/8) norm(P_t-U(t)) >=e^(-n^C)        quad (12)
$
for every vector $U$ of four polynomials of degree
at most $n^b$. This holds even when the geometric
defect and the first several radial coefficients vanish.

Indeed on the smaller disk the three prescribed
evaluations have inverse polynomial lower bounds.
If the left side is smaller than the displayed scale,
the fourth does too. Continue the square root close
to $t$ on the fourth label. The true field of $P_t$
has size at most a polynomial times $sup abs(R)$
there by the derivative of the inverse cube.

#pagebreak()
= The cost of approximating the graph

Two values of $t$ on the smaller disk give a wedge
of inverse polynomial size. Use monicity and one
evaluation $t^2 w_i (t)^2$ at $t=r/2$ and $t=5r/8$.
Indeed $w_i (t)=w_i (0)+O(n^(O(1)) abs(t)^3)$ with
an inverse polynomial lower bound on $abs(w_i (0))$.
Choose $C_0$ large enough before fixing $C$.
These bounds persist for $U$ with error as small
as assumed, and its field has size at most a polynomial
times the left side of (12), with the nearby branches.
Rescale the smaller disk to the unit disk and divide
$U$ by a polynomial bound on its size. Apply (3)
with $L=O(log n)$ to get (12), by Cauchy's estimate
on the unit circle. This argument is uniform over
all exterior signs.

The same conclusion holds for rational approximants
of the same degree with a common denominator bounded
above and below in modulus by fixed powers of $n$
on the smaller disk. Multiply by that denominator
before rescaling. The field changes by a common
factor of polynomial size and the wedge and distance
lower bounds incur only polynomial losses.

== Infinity

Similarly, in the #ic with all unvaried strengths real,
a branch whose position is so approximable and satisfies
the size and motion hypotheses cannot keep the single
multiplier $z$ this close to one. In the frame with
the varied evaluation one, replacing $z$ by one
changes the three rows by $q_j (1-z)(1,t_j,t_j^2)$
up to the chosen sign. Thus (3) applies even through
$h=0$ if the stated margins hold.

The finite covers in the #gp do not by themselves
supply approximations of the required quality. We
next give a test on the initial direction of bending
at the finite nonreflected contacts.

#pagebreak()
= Two forms on the exterior force

Continue with the hypotheses of page eighteen,
writing $E$ for polynomial bounds depending on $A_0$
and the fixed disk choices. Use signed charges $q_l$
at all labels. For each nonreflected quartet $I$
choose $j in I$, fix an ordering of the other three
labels $J$, and set
$
   Q_I=product_(i in I)(T-t_i), quad
   C_i=frac(Q'_I (t_j), Q'_I (t_i)), quad
   Delta=Q'_I (t_j) sum_(i in I) t_i .
$
Write $v_l=(1,t_l,t_l^2)$, $M=(v_i)_(i in J)$ with
the vectors as columns. Take any one choice
$
     (w_i^0)^3=frac(q_i,q_j C_i), quad
      d_i=(w_i^0)^2, quad D_i=C_i d_i quad (i in J),
           quad L_0=1+sum_(i in J) D_i .
$
Assume $abs(Delta)+abs(L_0)<=e^(-U)$ with
$U=n^b$ for a fixed $b>=2$. Thus all four absolute
parameters are distinct and the disk calculation
applies. In coordinates $y in CC^3$ let $P[y]$
be the monic quartic with no cubic term taking the
values $y_i$ at $t_i$ for $i in J$.

Fix any signs at the exterior labels, continuing
from the center $y=0$. Take the three components of
the exterior force in the basis $M$, with the normalization
$
 G_i (y)=frac(1,q_j C_i)
      (M^(-1) sum_(l in.not I) frac(q_l v_l,P[y](t_l)^(3/2)))_i .
$
We use the moments of this function on a *line*,
$
           g(u)=G(u d)=sum_(k>=0) a_k u^k .
$
The two forms on a vector $z in CC^3$ are
$
           l(z)=sum_i D_i z_i, quad Q(z)=sum_i D_i z_i^2 ,
$
with indices on $J$. All products are bilinear.

#pagebreak()
= A quantitative alternative

There is a fixed multiple $N=ceil(c_0 n)$, with
$c_0$ fixed below, for the following test. We use
$n$ sufficiently large depending on $A_0,b$ and the
fixed choices of radii.

+ There is an $x$ with
  $100 U<=x<=100(N+1)^2 U$ and $0<=k<=N$ such that
  $
    a_k!=0, quad norm(a_m)e^(-m x)<=
         e^(-4 U) norm(a_k) e^(-k x)
                     quad (0<=m<=N, m!=k).                   quad (13)
  $
+ Suppose on $abs(t)<=r$ of page eighteen
  $
                           abs(R(t))<=exp(-n^(b+6)).
  $
  Then at every such choice in (13),
  $
    max( abs(l(a_k))/norm(a_k),
          abs(Q(a_k))/norm(a_k)^2 ) <=e^(-2 U).              quad (14)
  $

Thus the direction of a dominant coefficient must
be very close to one of two lines. In fact the
quadratic form $Q$ is nondegenerate with all diagonal
entries and inverses bounded by $E$. Its bilinear
pairing with $(1,1,1)$ gives $l$, and
$Q(1,1,1)=L_0-1$ stays away from zero.
Projection to $l=0$ costs a factor at most $E$.
On this plane $Q$ is a nondegenerate binary form
with matrix and inverse bounded by $E$ in an
orthonormal basis, by the direct sum just given.
After projection of the normalized vector in (14),
its distance to a null line is at most $E e^(-U)$.
Indeed factor the binary form into unit linear forms
and a scalar, of modulus at least $1/E$ by the
coefficient bound from below.

The test uses no derivatives of the nonlinear
contact graph. To compute $a_k$ use the binomial
formula on the exterior evaluations, which are
affine in $u$.

#pagebreak()
= Visibility on the contact pencil

All the required coordinates and first two derivatives
of $G$ on a polydisk about $y=0$ of radius $1/E$
are bounded by $E$, by the exterior margins.
Choose $a=n^(-C_1)$ with $C_1$ sufficiently large.
Use (1) on
$
                       P[(a+a s/2)d] .
$
The three node values on $J$ are comparable to $a$
up to factors $E$ on $abs(s)<=1$. By interpolation
$
            P[y](t_j)=Delta-sum_(i in J) C_i y_i ,
$
so the fourth value differs from $u=a+a s/2$ by
$Delta-u L_0$. The initial and direction vectors
of this pencil have wedge at least $a/E$ by monicity
and evaluation on $J$. The linear coefficient at
$s=0$ is bounded below by $1/E$ by nonreflection.
Use a common polynomial normalization if needed
and take $L=O(log(1/a))$ with an absolute implied
constant by choosing $C_1$ large enough.

Choose the four internal radicals close to
$sqrt(u)$ at $j$ and equal to $w_i^0 sqrt(u)$
elsewhere, using one common $sqrt(u)$. If the
fourth value were exactly $u$, the four force terms
would sum to zero by $sum_(i in I) C_i v_i=0$.
Thus their actual sum on this disk has norm at most
$e^(-U/2)$. By (1) and Cauchy's estimate we obtain
$
             sup_(abs(u)<=2 a) norm(g(u))>=a^(c_2 n)
$
for an absolute constant $c_2$, absorbing the
normalizations. We used the freedom in all the signs
of (1). By increasing $C_1$, the coefficients satisfy
$norm(a_m)<=a^(-(m+1)/4)$ by Cauchy's estimate on
the initial disk of $G(u d)$. Taking $c_0$ sufficiently
large compared with $c_2$ bounds the tail after $N$
by half the displayed lower bound. In particular
$max_(k<=N) norm(a_k)>=e^(-U)$.

#pagebreak()
= The selected scale and the field equations

To obtain (13) exclude from the interval of $x$
all crossings within $4 U$ between the affine functions
$
             log norm(a_m)-m x, quad 0<=m<=N
$
for nonzero coefficients. Each pair costs length at
most $8 U$. At any remaining point use a maximizing
index. Conversely for any (13) write
$
                W=norm(a_k) e^(-k x)>=e^(-U-N x) .
$
On $abs(u)=e^(-x)$ we have
$
    norm(g(u)-a_k u^k) +
      norm(u g'(u)-k a_k u^k) <= e^(-3 U) W .                quad (15)
$
For the first $N+1$ terms use (13). For the rest
use page twenty-two, in particular the geometric
bound on the tail coefficients with $log(1/a)=O(log n)$.
The first omitted power pays at least $x>=100 U$
beyond $N x$, while the coefficient loss to that
point is $O(n log n)$ in the logarithm.

On the contact disk put $u=t^2$, $y_i=t^2 w_i (t)^2$,
and $z_i=G_i (y)$. The three rows and the scalar
equation of page eighteen read
$
 y_i=u d_i (1-t^3 z_i)^(-2/3), \
 R(t)=Delta-u L_0
     -u sum_i D_i ((1-t^3 z_i)^(-2/3)-1).                   quad (16)
$
In fact multiply the force rows by $t^3$, then apply
$M^(-1)$. Since $(M^(-1) v_j)_i=-C_i$, we get
$q_i/w_i^3=q_j C_i (1-t^3 z_i)$,
hence (16) with powers near one.

The exterior derivative obeys the symmetry
$
               C_i partial_k G_i=C_k partial_i G_k .         quad (17)
$
Indeed $partial_k P[y](t_l)=(M^(-1) v_l)_k$ by
quadratic interpolation. Each exterior derivative
term therefore contains a symmetric product.

#pagebreak()
= The two parities

Write $rho=e^(-x/2)=abs(t)$, so (15) applies. From
(16), $norm(y-u d)<=E rho^5 norm(z)$ and
$norm(z-g(u))<=E rho^5 norm(z)$. Absorbing gives
$norm(z)<=3W$ and
$
         y_i-u d_i=2/3 t^5 d_i g_i (u)+O(E rho^8 W) .
$
Here $W<=E$ by (15). Taylor expansion at $u d$ and
(17) give, writing $g=g(u)$,
$
 l(z)&=l(g)+sum_k C_k g'_k (u) (y_k-u d_k)
                                      +O(E rho^10 W^2) \
     &= l(g)+2/3 t^5 sum_i D_i g_i g'_i +O(E rho^6 W^2).
$
The primes in these expressions differentiate
*components* of $g(u)$, with indices on $J$.
For the second line use $norm(g')<=E W/rho^2$
by (15). This gain of $W$ is needed even if $W$
is very small. We also have
$Q(z)=Q(g)+O(E rho^5 W^2)$.

In (16) subtract $Delta-u L_0$ and divide by $-t^5$.
The result is
$
    2/3 l(g)+ t^3/9 (5 Q(g)+4 u sum_i D_i g_i g'_i)
                               + O(E rho^6 W^2).             quad (18)
$
Under the smallness hypothesis of page twenty-one
the result itself has modulus at most $rho^6 W^2$.
Indeed $Delta$ and $-L_0$ are Taylor coefficients
of $R$, so Cauchy's estimate costs only a polynomial
for them. The bound $W>=e^(-U-N x)$ and
$x<=100(N+1)^2 U$ give the assertion.

Use (18) at both $t$ and $-t$. We obtain
$
   abs(l(g))<=E rho^6 W^2, quad
   abs(5 Q(g)+4 u sum_i D_i g_i g'_i)<=E rho^3 W^2 .
$

#pagebreak()
= A count with an exterior moment test

By (15) we may replace $g,u g'$ in the last two
inequalities by $a_k u^k,k a_k u^k$ with additional
errors at most $E e^(-3 U)$ times $W,W^2$ respectively.
The quadratic expression becomes
$
                       (5+4k) Q(a_k) u^(2k) .
$
This proves (14), since $5+4k>=5$.

*Consequence.* Under the position and strength margins
of page eighteen, fix $b>=2$. For each nonreflected
quartet with $abs(Delta)<=e^(-2 U)$, each cube choice
with $abs(L_0)<=e^(-2 U)$ and every choice of exterior
signs, require at least one (13) for which (14) fails.
Then the number of isolated physical equilibria is
bounded by $n^(O_(A_0,b)(1))$. As in the #og this counts
complex local multiplicities at $X Z!=0$. This replaces
the quadratic test there. No test on a reflected
quartet is used.

Here are details of the comparison. For any of the
tested choices the supremum of $abs(R)$ on the common
disk of page eighteen exceeds $exp(-n^(b+6))$.
Hence for some absolute $c$ enlarged if necessary
$
             max_(0<=l<=n^(b+c)) abs([t^l] R(t))
                                     >=exp(-n^(b+c)).         quad (19)
$
Indeed we can take the disk of page eighteen with
double radius still in the initial holomorphic disk
with polynomial bounds. The geometric Taylor tail and
a sum of the first coefficients give (19). On the
other choices with at least one of $abs(Delta)$,
$abs(L_0)$ larger than $e^(-2 U)$ the constant
or quadratic coefficient suffices. In particular no
identically vanishing radial equation is possible.
Thus the isolation argument on page seven of the
#og still works.

#pagebreak()
= Jensen comparison and remaining cases

Use the perturbations and comparisons of pages eight to
eleven of the #og. For fixed data all sufficiently small
perturbations retain (19), with a factor two allowed
in the right side. This uses continuity of the finite
jets on the analytically specified disks, matching
the finitely many radical choices. Any newly listed
quartet whose original defect was larger than
$e^(-2 U)$ can use its constant term, with the same
slack. The upper estimates need no change.

To see the lower estimate of page eleven there, work
on a disk with the perturbed nonzero defect. Put
$rho_0=e^(-n^2)$. The supremum on $abs(t)=rho_0/2$
of $abs(R(t))$ is at least $exp(-n^(O(1)))$ by
(19) and Cauchy's estimate, with exponents depending
only on $A_0,b$. Since $abs(R)$ is polynomially
bounded, submean for its log from a maximizing
point bounds the mean on $abs(t)=rho_0$ below by
$-n^(O(1))$. Indeed the Poisson weights are at least
$1/3$. Jensen now gives
$
  sum_(R(t)=0, abs(t)<rho_0) log frac(rho_0,abs(t))
                     >= log frac(1,abs(Delta))-n^(O(1)).
$
On enabled disks all these zeros are inner lifts
with $X!=0$, counting multiplicities by the implicit
elimination. Each contributes at least
$
                (v_I+32/n) log frac(rho_0,abs(t))
$
to the test there. The exterior product, internal
bias bounds and nonzero linear coefficient cost only
$O(log n)$ in the logarithm as on pages six and
eleven there. Here $v_I>=1$ counts entering edges.
The polynomial number of enabled disks therefore
pays for the same subtraction. This proves the count.

At unrestricted prescribed magnitudes the test can
still encounter a dominant coefficient near a null
line. The result does not exclude such alignments or
give a bound for all nonlinear contact graphs.
#pagebreak()
= Beyond the first two tests

Here is an example where $Delta=L_0=[t^5]R=0$
for some choices, yet the count on page twenty-five
applies. Take
$
 I=(-6,1,2,3)/16, quad j in I, quad
   q_i=frac(epsilon,Q'_I (t_i)) quad (i in I)
$
with $epsilon>0$ a sufficiently small fixed constant.
Include opposite parameters and charges throughout.
The only other zero-sum nonreflected quartet will be
$-I$. For $I$ only $d_i=1$ can give $L_0=0$.
Indeed the $d_i$ are cube roots of unity.
The real coefficients $C_i$ including $C_j=1$ sum to
zero. Thus cancellation requires their sum in each
phase to vanish. No proper nonempty subsum vanishes,
since the four derivatives are proportional to
$(-504,14,-8,18)$.

Add three pairs with positive parameters
$
       3/16<p<6/16, quad 6/16<s<v<1
$
chosen rationally to avoid further nonreflected
relations. Complete to size $n$ with additional pairs
in a fixed closed interval in $(v,1)$ of positive
length. Use rational points with a common denominator
$O(n^5)$ divisible by the fixed denominators, choosing
successive parameters to avoid collisions and further
zero sums. Each step forbids $O(n^3)$ values. These
choices give all required position and nonzero defect
margins. Give the additional positive parameters
strength $epsilon^2/n$.

Write $V=(m_0,m_1,m_2)$ for the exterior force sum
of page twenty at zero, before $M^(-1)$. We have
$l(a_0)=m_0/q_j$ for the phase with $d_i=1$.
For a particular sign choice make $m_0=0$ as follows.
The evaluations of $Q_I$ on the three negative
mirrors of $1,2,3$ divided by sixteen are negative.
Choose radical signs to make their imaginary
contributions agree. Since $Q_I (p)>0>Q_I (-p)$,
the charge at $p$ can cancel the imaginary sum with
magnitude comparable to $epsilon$.

#pagebreak()
= Checking all the signs

Write
$
  alpha(x), gamma(x)=
       Q_I (x)^(-3/2) minus.plus Q_I (-x)^(-3/2)
$
in the displayed order with positive radicals for
$x>6/16$. Use these signs at the two large fixed pairs,
with strengths at $s,v$ given by
$
           1, quad -alpha(s)/alpha(v)+O(epsilon).
$
Choose the correction to cancel the real part of
$m_0$. The remaining small terms have uniformly
bounded total cost $O(epsilon)$ since they are away
from the four roots. Rescale all charges by a fixed
factor to meet the upper bound. Thus the coefficient
of order five vanishes by (16).

For arbitrary signs consider first the contributions
from these two large pairs alone without correction
or rescaling. If $m_0=0$, the signs must be as chosen
or all reversed. In fact the only alternative for
either pair replaces $alpha$ by $gamma$ up to sign.
The ratio $gamma(x)/abs(alpha(x))>1$ increases strictly
since $frac(Q_I (x),Q_I (-x))>1$ decreases strictly. For this
last claim divide both polynomials by $x$ and use that
$x^3-25x/16^2-36/(16^4 x)$ is increasing here.
Consequently when $m_0=0$, both
$
    m_2=plus.minus(s^2-v^2) alpha(s), quad m_1=plus.minus(s gamma(s)-v gamma(v) alpha(s)/alpha(v))
$
are nonzero. In that case with $b=M^(-1) V$,
$
       sum_(i in J) Q'_I (t_i) b_i^2=2 m_1 m_2 .
$
Indeed $b_i=frac(m_2+(t_i+t_j)m_1,Q'_J (t_i))$ by
interpolation. Use $Q'_I (t_i)=(t_i-t_j) Q'_J (t_i)$
and $sum_(i in J)t_i=-t_j$ in the sum.

Thus the two tests in (14) cannot both be small
for $k=0$, since $Q(a_0)$ is this sum divided by
$q_j^2 Q'_I (t_j)$. The strict bounds persist for
small fixed $epsilon$, uniformly in all other signs,
and (13) holds at $x=100 U$ by polynomial bounds
on $G$ on its initial disk. Reflection handles $-I$.
