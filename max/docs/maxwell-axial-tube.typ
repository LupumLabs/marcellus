#set document(title: "Positive harmonic moments in a thin axial tube")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let gp = link("maxwell-grouped-poles.typ")[grouped pole estimate]
#let tp = link("maxwell-thin-pressure.typ")[thin count theorem]
#let te = link("maxwell-trace-endpoint.typ")[endpoint example]
#let eps = math.epsilon
#let ii = math.upright("i")
#let avg = math.op("avg")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= Coupling the transverse moments

Take at most $n$ points $a_i$ in the real
unit ball of dimension three with positive
weights $w_i$ summing to one. Put
$
 M_k=sup_(z dot z=0,norm(z)=1)
          abs(sum_i w_i (z dot a_i)^k)
$
with the complex bilinear product and
Hermitian norm. We seek integers
$
             1<=k=o(n), quad M_k>=exp(-o(n log n)).         quad (1)
$

Here is a result for an axial tube of
radius $C/n$, with arbitrary fixed $C$.
We allow weights with exponential variation
along its length, shrinking clusters at
arbitrary rates and an arbitrary additional
population near finitely many axial
locations. The count condition uses
only the tube list and its axial coordinates.

The difficulty occurs when the weights
near the center are so much stronger that
a high power has to be used to see the
outer population. Even in a narrow tube
the phases at that power may cancel.
We will use *several* harmonic polynomials
together, coupling the axial derivatives
of a weight with a two-dimensional
differential equation. The result is
a paper proof.

#pagebreak()
= A count condition on the axis

Fix $C>=1$ and $0<gamma<=1$. Split the
labels into a tube list and an extra list.
Use orthonormal coordinates, allowed to
vary with $n$. Let $t_i$ denote the first
coordinate throughout. On the tube list write
$
   a_i=(t_i,Y_i/n), quad t_i in RR, quad
               Y_i in RR^2, quad norm(Y_i)<=C .              quad (2)
$
Take a fixed finite number of axial
centers $c_l in [-1,1]$ including zero.
They can vary with $n$. For each extra
label require
$
  min_l norm(a_i-(c_l,0))<=n^(-gamma) quad "or" quad
       w_i<=exp(-gamma n log n).
$
There are no lower bounds on radii or
individual weights.

*Theorem.* Suppose for every large $n$
there exists a label in either list with
$
             abs(t_i)>=c, quad w_i>=exp(-C' n)             quad (3)
$
for fixed $c>0$ and $C'<infinity$. If
every subsequential weak limit
$
           nu=lim frac(1,n) sum_("tube" i) delta_(t_i)
$
has
$
 liminf_(h arrow.b 0) frac(nu([b-h,b+h]),h)<infinity
$
except at finitely many $b$, then (1)
holds.

This includes a locally bounded density
away from any finite set, with arbitrary
atoms and concentrations at that set.
The exceptional set need not be uniform
over the limits. Page four also gives
a local criterion.

For the #sl use the inverse positions there
and normalize the positive weights $q_i/d_i$.
When their original sum is at least
$exp(-o(n log n))$, (1) supplies the moment
hypothesis at each $E=epsilon n log(n+2)$
for fixed $epsilon>0$. The other chart
and branch hypotheses remain necessary
for that application.

#pagebreak()
= An example with large phases

Take $floor(n/2)$ tube labels with
$t_i=i/n$, $1<=i<=floor(n/2)$, and
$
            log w_i=-p n t_i+o(n)
$
uniformly for fixed $p>0$. The remaining
labels can be anywhere in the ball of
radius $n^(-gamma)$ with any positive
masses compatible with the normalization.
The theorem applies for any $p,C$.

For comparison look at an even power
$k$ near $beta n$, using a null direction
proportional to $(1,ii v)$ for a real
transverse unit vector $v$. Among tube
labels, maximizing
$
               frac(log w_i,n)+beta log abs(t_i)
$
selects locations tending to $b=beta/p$
when $0<beta<p/2$. This follows by strict
concavity in the limiting variable and
the log penalty at zero. The angular
phase there can range up to
$
                   beta C/b=p C
$
in absolute value, up to a vanishing error,
by (2). Indeed at such positions the ratio
of $(t_i+ii v dot Y_i/n)^k$ to $t_i^k$ is
$exp(ii p v dot Y_i)+o(1)$.
So taking $beta$ small need not give the
single-sign real parts that would follow
from a uniformly small phase bound.

As an illustration, the average of
$exp(ii p v dot Y)$ on a transverse circle
of radius $r$ is the Bessel function
$J_(0)(p r)$. It can vanish simultaneously
for every $v$ for suitable $p r$. Indeed
its series $sum_(h>=0) frac((-x^2/4)^h,(h!)^2)$
at $x=p r$ follows by expansion and
integration. It is positive at zero and
negative at three by the alternating tail
bound after the term at $h=4$. This
only illustrates cancellation in the
leading phase. We prove (1) independently
of any choices of the $Y_i$.

#pagebreak()
= The pressure criterion

Suppose on a sequence that for fixed
$0<eta<=1$
$
         M_k<=exp(-eta n log n) quad (1<=k<=eta n).         quad (4)
$
Take a fixed finite list of numbers
$b_l in [-1,1]$, allowed to vary with $n$,
including $b_0=0$ and all the centers $c_l$
of the extra list. Repetitions are allowed.
For fixed positive $beta_l$ with
$sum_l beta_l<eta/8$ take even $k_l$
nearest to $beta_l n$. Use $beta_* = min_l beta_l$ and
$
 p(t)&=product_l (t-b_l)^(k_l), \
             W&=max_("tube" i) w_i p(t_i).
$
Suppose $W>=exp(-C' n)$ with a fixed
$C'<infinity$.

Form the compact list
$
      (t_i,Y_i,r_i), quad
            r_i=(frac(w_i p(t_i),W))^(1/n)
$
on the tube. Take a Hausdorff limit $K'$
of the lists and a simultaneous weak
limit $pi$ of their counts divided by $n$.
Here $r$ denotes the last coordinate.

*Criterion.* For each $b$ with
$(b,Y,1) in K'$ for some $Y$, necessarily
$
       liminf_(h arrow.b 0)
           frac(pi{abs(t-b)+1-r<=h},h)=infinity .                 quad (5)
$
This concerns approach to the winning
rate together with approach to its
position. We first derive the theorem
from this criterion.

#pagebreak()
= Removing finitely many exceptional positions

If (1) fails, we can assume (4) on a
subsequence by diagonal selection. Indeed
success for every fixed $eta$ and all
sufficiently large $n$, with an order in
that range and a value above the threshold
in (4), gives (1) by decreasing $eta$ in
steps. Take a limit $nu$ of the axial counts
and a Hausdorff limit $K_0$ of the tube
lists $(t_i,w_i^(1/n))$. Use $K_0=emptyset$
if they are empty along the subsequence.
Take the list $b_l$ to include the centers
on page two, the exceptional positions
of $nu$ and zero. Pass to limits
$b_l->overline(b)_l$.

First suppose $K_0$ contains $(t,s)$ with
$s>0$ and $t$ outside the finite set of
$overline(b)_l$. Fix small positive $beta_l$
for the degree budget. The value
$
 J=max_((t,s) in K_0)
             (log s+sum_l beta_l log abs(t-overline(b)_l))
$
is finite, using
$log 0=-infinity$. For each fixed choice,
$W^(1/n)->exp(J)$ by uniform
convergence of the corresponding products
on the compact parameter space. The floor
on $W$ in the criterion follows.

Take the limits on page four. At least
one winning point $(b,Y,1)$ exists since
every list has a maximizer. No such $b$
is among the $overline(b)_l$, since the product to
power $1/n$ tends to zero at those locations
and the weights are at most one.
The projection of $pi$ onto the axis is
$nu$. Thus (5) at this $b$ contradicts
the finite lower density there.

In particular one could equally use the
criterion directly at any single regular
position admitting an axial maximizer.
The alternative case below avoids needing
such a position among finitely many
limiting locations.

#pagebreak()
= When the remaining support is finite

In the other case all $(t,s) in K_0$ with
$s>0$ have $t$ among the $overline(b)_l$.
By (3), after selection some labels tend
to $(b,0)$ with $b$ a nonzero $overline(b)_l$
and weights at least $exp(-C' n)$.
This includes labels from the extra list.

Use the projection $z_i=t_i+ii (a_i)_2$
for *all* labels, where the second real
coordinate is a transverse one. Set
$
       f(z)=product_l (z-overline(b)_l), quad
       G(z)=sum_i frac(w_i,z-z_i)-frac(1,z).
$
For $j=floor(eta n/(2 "deg"(f)))$,
$
                     max_i (w_i abs(f(z_i))^j)^(1/n)->0 .
$
This follows by compactness for tube
labels and for extras by their small
weight or approach to a root.

Take a small circle around $b$ enclosing
no other distinct $overline(b)_l$ and separated from all
the $z_i$ by at least $n^(-2)$. Its radius
may vary in a fixed small interval away
from zero by deleting lengths $O(1/n)$.
In $f(z)^j G(z)$ subtract and add the
numerators $f(z_i)^j$ and $f(0)^j$. The
divided differences are polynomials in
the site coordinate of degree at most
$eta n$, with coefficients at most $exp(O(n))$
by expansion on this bounded set. Their
weighted sums minus evaluation at zero
are at most $exp(-eta n log n+O(n))$ by
(4), allowing the norm $sqrt(2)$ of the
projection. The other terms are smaller
than $exp(-A n)$ for every fixed $A$ eventually.
This remains true for $G$ itself, since
$abs(f)$ is bounded below on the circle.
The contour integral includes the positive
residues near $b$, a contradiction.

#pagebreak()
= Plan of the proof of (5)

Assume a violation of (5) at $b$. Write
$
                 K={Y:(b,Y,1) in K'}.
$
This is a nonempty compact subset of
the transverse plane, which we identify
with $CC$. We will use a slowly decreasing
width $delta$ around $b$, with
$
                        R=n delta ->infinity.
$
An analytic factor localizes the axial
polynomial to that interval. We form a
vector of its normalized derivatives. Only
$O(R)$ labels remain significant up to
error $exp(-R)$, and they approach $K$.
There is a label near each fixed point
of $K$ of strength at least $exp(-o(R))$
in the first component.

The use of a vector permits an exact
recurrence for the angular harmonics in
the transverse plane. In particular (4)
makes the associated planar field smaller
than $exp(-A R)$ for every fixed $A$ in a
fixed exterior region. We propagate this
to compact sets in the unbounded component
of $CC without K$.

The final contradiction is local to a disk
centered at an extreme point of $K$. There
a change of basis close to the identity
gives a meromorphic function with residues
in a fixed sector. Its logarithm divided
by $R$ will be bounded above by zero in
the limit and strictly negative on an
exterior half-disk. A pole approaching the
center with no exponential loss is then
impossible. This last argument needs the
count of the significant labels, even if
the entire limiting count is concentrated
at one point.

#pagebreak()
= A positive analytic factor

First we describe the localization for
any $delta arrow.b 0$ sufficiently slowly,
requiring $frac(R,log n)->infinity$. Use
$
 D(z)&=frac(sin(z+ii) sin(z-ii),(1+z^2) sinh(1)^2), \
 f(t)&=D((t-b)/delta)^q, quad q=floor(a R),
$
with removable singularities and small
fixed $a>0$. On the real line
$
 frac(1,1+x^2)<=D(x)=frac(1+frac(sin(x)^2,sinh(1)^2),1+x^2)
                     <=min(1,frac(C_1,1+x^2)).
$
Here $D(0)=1$, and the upper bound by one
uses $abs(sin x)<=abs(x)$ and $sinh(1)>1$.

For real $x$ and complex $z$,
$
            abs(D(x+z))<=D(x) exp(C_2 abs(z)).              quad (6)
$
Indeed in the strip $abs(Im z)<=1/2$ the
logarithmic derivative of $D$ is bounded
by the product formula, since the shifted
sines stay away from zero. This gives (6)
for $abs(z)<=1/2$. For larger $z$, use
$
         abs(D(u))<=C frac(exp(2 abs(Im u)),1+abs(u)^2)
$
by compactness on $abs(u)<=2$ and direct
bounds elsewhere. With $u=x+z$ the ratio
$(1+x^2)/(1+abs(u)^2)$ costs at most
$C(1+abs(z))^2$, proving (6).

In particular $abs(f(t+z))<=f(t) exp(C_2 a n abs(z))$
for real $t$. On $[-1,1]$ we have
$1>=f(t)>=exp(-o(n))$ uniformly, since
$delta log(1/delta)->0$.

#pagebreak()
= Replacing the factor by a polynomial

Let $P$ be the Taylor polynomial of $f$
at zero through degree $floor(eta n/8)$.
Take $a$ sufficiently small depending on
$eta$. On $abs(z)<=3$ we have
$
                    abs(P(z)-f(z))<=exp(-c n)
$
with a fixed $c>0$. Indeed use the preceding
bound from $t=0$ at radius six and the
geometric series for the tail. Thus $P$
is positive on $[-1,1]$, with
$P(t)=(1+o(1)) f(t)$ uniformly there.

Write
$
             g(t)=p(t)P(t), quad m="deg"(g)<=eta n/3
$
for large $n$. Its coefficients are bounded
by $exp(O(n))$ uniformly, by (6) and the
product defining $p$. For real $abs(t)<=1$
at distance at least a fixed $d>0$ from
all the $b_l$, we have
$
               abs(g^((j))(t))<=(C_d n)^j g(t)
                           quad (0<=j<=m).
$
Indeed on the circle of radius $j/n$
around $t$ with $1<=j<=m$, the factor
$p$ has modulus at most $p(t) exp(C_d j)$
by the product, and $P$ at most
$P(t) exp(C' j)$ by (6) and the approximation.
Use Cauchy's estimate and $j!<=j^j$.

Fix $d$ sufficiently small. For $t$ at
distance below $d$ from a $b_l$ we have
$
                max_(abs(z-t)<=d) abs(g(z))<=W exp(-c n).
$
Indeed one factor has bound $(2d)^(k_l)$,
all other factors together with $P$ cost
at most $exp(O(n))$ independently of small
$d$, and $W>=exp(-C' n)$.

#pagebreak()
= The vector of derivatives

Let $J=floor(beta_* n/4)$. For a fixed
large constant $B$ use the real vectors
$
             v_(i,j)=frac(w_i g^((j))(t_i),W (B n)^j)
                   quad (0<=j<=J)
$
on the tube list. Use Euclidean norms
and the associated operator norm, with
constants independent of vector dimension.
Call a tube label regular if its $t_i$
has distance at least $d$ from all $b_l$.
We have
$
  abs(v_(i,j)) &<= 2^(-j) v_(i,0)
                     quad "at regular labels", \
  abs(v_(i,j)) &<= 2^(-j) exp(-c n)
                     quad "otherwise".                     quad (7)
$
In fact these bounds hold through $m$ if
we extend the list of coordinates, by page
nine and Cauchy's estimate with radius
$d$ in the second case. In particular
$norm(v_i)<=2 v_(i,0)$ at regular labels,
where $v_(i,0)=r_i^n P(t_i)>0$. Everywhere
the vectors are uniformly bounded.

For each fixed $A>=1$ retain the regular
labels with
$
                         v_(i,0)>=exp(-A R) .               quad (8)
$
For large $n$ all these labels satisfy
$
        abs(t_i-b)<=L_A delta, quad
                  r_i>=exp(-2 A delta)
$
for a fixed $L_A$. Indeed $r_i<=1$ and
$P(t_i)<=2 f(t_i)<=2$. For
$abs(t_i-b)>L_A delta$, the power $q$ of
$C_1/(1+L_A^2)$ is smaller than $exp(-2 A R)$
on choosing $L_A$ large. Also any
nonregular label has $r_i$ bounded away
from one by the estimates on $g,P$.

#pagebreak()
= Choosing the width

The failure of (5) gives $h_j arrow.b 0$
with
$
             pi{abs(t-b)+1-r<=h_j}<=C' h_j .
$
For threshold $A=1$ on page ten, put
$delta_j=h_j/(L_1+2)$. At this width
the positions and rates in (8) satisfy
the displayed closed condition. Take a
subsequence with widths $delta=delta_j$,
choosing $n$ sufficiently large for each
$j$.

By weak convergence on this fixed closed
set for each $j$ we can ensure at most
$C'' R$ labels satisfy (8) for $A=1$.
We also arrange that $frac(R,log n) -> infinity$
and that the Hausdorff error for $K'$ is
$o(delta)$. Thus the following hold.

+ For *each* fixed $A>=1$ all the retained
  transverse locations approach $K$, meaning
  that the supremum of distances to $K$
  tends to zero. Indeed on any further
  convergent subsequence the positions
  have $t_i ->b$ and $r_i ->1$.
+ For every $Y in K$ there are labels with
  $Y_i ->Y$, $abs(t_i-b)=o(delta)$ and
  $1-r_i=o(delta)$ by the Hausdorff bound.
  They are regular and
  $v_(i,0)>=exp(-o(R))$, using the lower
  bound on $D$ on page eight.

The count $O(R)$ is required only for
the single threshold $A=1$. Keeping the
other thresholds available, possibly
with the full count $n$, will let us
propagate bounds through arbitrarily
long fixed chains of disks.

#pagebreak()
= From null powers to harmonic polynomials

We recall how to use (4). For a homogeneous
harmonic polynomial $H$ of degree $d>=1$
on real three-space, with real or complex
coefficients,
$
 abs(sum_i w_i H(a_i)) <= (2d+1) 2^(d/2) M_d
                              sup_(norm(x)=1) abs(H(x)).   quad (9)
$
This is the identity for spherical harmonics
against zonal harmonics. To see the constants,
the reproducing kernel of degree $d$ on
the unit sphere with probability measure
is $(2d+1) P_(d)(x dot y)$, with $P_(d)(1)=1$
for the Legendre polynomial $P_d$.
Indeed the kernel at fixed $y$ is rotation
invariant around $y$, thus a multiple of
the unique such spherical harmonic, and
its diagonal is the dimension $2d+1$ by
integrating the trace.

For fixed unit $y$, the homogeneous
extension of this normalized zonal
polynomial is
$
              avg_(v perp y) ((y+ii v) dot x)^d
$
over real unit $v$ in the perpendicular
plane. It is harmonic, rotation invariant
and one at $y$. Now reproduce $H(a_i)$ by
homogeneity and use the null vectors
$y+ii v$ of norm $sqrt(2)$, giving (9).
These standard spherical identities are
also used in the moment estimates of
the #tp and its references.

We use (9) term by term, since the
homogeneous parts of a harmonic polynomial
are separately harmonic.

#pagebreak()
= The transverse recurrence

Use the real shift matrix $S$ on coordinates
$0,...,J$ given by $(S v)_j=v_(j+1)$ with
zero at the end. Put
$
             T=B^2 S^2, quad norm(T)<=B^2 .
$
For $Y=(Y_1,Y_2)$ write $Y_+=Y_1+ii Y_2$,
$Y_-=Y_1-ii Y_2$. For $l>=0$ and either
choice of sign set
$
  U_(l)^(±)(Y)=Y_±^l sum_(h>=0)
      frac(l! (-T/4)^h norm(Y)^(2h),h! (l+h)!) .
$
The matrix series terminates by nilpotence.
It satisfies
$
                      Delta_Y U_(l)^(±) + T U_(l)^(±)=0
$
by applying $Delta_Y$ to each monomial,
which lowers $h$ by one and multiplies
by $4h(l+h)$.

For some fixed $a_0>0$ small enough in
terms of $eta,gamma,beta_*$, and for both
signs, we claim that
$
   norm(sum_("tube" i) U_(l)^(±)(Y_i) v_i)<=exp(-c n)
                         quad (0<=l<=a_0 n).                quad (10)
$
Here the sum uses the vectors of page ten
before any threshold deletion. The vector
dimension grows with $n$ and the angular
orders range over a fixed positive fraction
of $n$. This will permit exponential
smallness in $n$, which is stronger than
any fixed exponential rate in $R$.

We give the degree and error estimates
explicitly because an order-$l$ transverse
polynomial in (2) costs a factor $n^l$.

#pagebreak()
= Lifting back to three dimensions

For $0<=j<=J$ use coordinates $(t,X)$
in the original unit ball and the polynomial
$
 H(t,X)=frac((n X_±)^l,(B n)^j)
          sum_(h>=0)
             frac(l! (-1/4)^h norm(X)^(2h),h! (l+h)!)
                         g^((j+2 h))(t) .                  quad (11)
$
All terms beyond $j+2h=m$ are zero.
This is harmonic by the same recurrence,
as $partial_t^2$ supplies the next two
derivatives of $g$. Its degree is at
most $m-j+l$. In each shifted system
$(t-b_d,X)$ every monomial has degree
at least $k_d-j+l$ since $g$ vanishes
to order at least $k_d$ at $b_d$.

In all these systems the coefficient sum
is bounded by $n^l exp(C' n)$ for $l<=n$.
Indeed $g$ still costs $exp(O(n))$ by translation,
each derivative costs at most $m$, and
$frac(l!,(l+h)!)<=frac(1,h!)$. Sum the terms using
$
         sum_(h>=0) frac((C' n)^(2 h),(h!)^2)
                    <=exp(2 C' n),
$
allowing the binomial expansions. Take
$a_0<min(eta/4,gamma beta_* / 8)$. All degrees
in (11) are then between $beta_* n/2$
and $eta n$ for large $n$. By (4) and (9),
$
           abs(sum_i w_i H(a_i))<=exp(-c n log n).
$
Extra labels may be removed at the same
type of cost. Indeed for the ones close
to a center use the shifted minimum
degree, for others the small weight. Both dominate
the cost $n^l exp(O(n))$.
Dividing by $W$ also preserves this
exponential bound with a smaller constant.

#pagebreak()
= The end of the derivative list

On tube labels, substituting $X=Y_i/n$
in (11) shows that $frac(w_i H(a_i),W)$ is
$
  (Y_i)_±^l sum_(h>=0)
       frac(l! (-B^2/4)^h norm(Y_i)^(2 h),h! (l+h)!)
                        v_(i,j+2 h),
$
using the extended list of derivatives
up to $m$. Restricting to $j+2h<=J$ gives
exactly the $j$-th coordinate needed in
(10). By (7) the discarded part costs
at most
$
       C' C^l 2^(-J) sum_(h>=0)
              frac((B C/2)^(2 h),(h!)^2).
$
The sum is bounded independently of $n$.
Decrease $a_0>0$ further, depending also
on $C$, so this is $O(exp(-c n))$ uniformly
for $l<=a_0 n$. The preliminary restriction
on $a_0$ continues to hold. The number of
labels and coordinates costs a polynomial,
proving (10).

Discarding the high derivatives only here
is useful. In the original coordinates
the cutoff of the sum (11) at $j+2h<=J$
could destroy harmonicity. On the tube
the width in (2) cancels the powers of
$n$ from the two extra derivatives in
each term, so the truncation is harmless
after testing.

All estimates have been made for fixed
positive exponents $beta_l$ and fixed
$B,C$. In particular the allowable angular
order can depend on these constants,
without a dependence on $delta$.

#pagebreak()
= A planar field

In the transverse complex coordinate $z$
use the real matrix function
$
  G(z)=frac(1,2 pi) sum_(h>=0)
       frac((-T/4)^h abs(z)^(2 h),(h!)^2)
                     (log abs(z)-d_h),
  quad d_h=sum_(j=1)^h frac(1,j).
$
Use $d_0=0$. This is a fundamental solution
for $Delta+T$. Indeed the log term at
$h=0$ contributes the point mass times
the identity. For $h>=1$ the Laplacian
lowers $h$ by one and changes the log term
to
$
      4 h^2 (log abs(z)-d_h+1/h)
           =4 h^2 (log abs(z)-d_(h-1)),
$
giving the cancellation. No further
point masses arise since the terms
with $h>=1$ are continuously differentiable
at zero.

Use $dz=(partial_x-ii partial_y)/2$ and
$db=(partial_x+ii partial_y)/2$ for $z=x+ii y$.
On bounded disks we have
$
  norm(G(z))+norm(dz G(z)) <= C' (1+1/abs(z)), \
                  z dz G(z) -> frac(I,4 pi)                quad (12)
$
at zero, uniformly in matrix size by
the factorials and $norm(T)<=B^2$.

Define the vector field
$
   U(z)=sum_("tube" i) G(z-Y_i) v_i , quad
                          F=(U,dz U) .
$
Here each $Y_i$ denotes also its complex
coordinate. The vector $U$ is real and
solves $(Delta+T)U=0$ off the sources.
We will show that $F$ is exponentially
small on a fixed exterior annulus.

#pagebreak()
= Expanding in the source coordinate

For $z$ in the closed annulus
$
                           4 C<=abs(z)<=5 C
$
consider $G(z-Y)$ as a function of $Y$.
It extends analytically in the two
independent complex variables
$w=Y_+$ and $u=Y_-$, bounded on the
closed bidisk of radius $2 C$.
Indeed the squared distance becomes
$(z-w)(overline(z)-u)$. The log of
the distance becomes
$
   log abs(z)+frac(1,2)
       (log(1-w/z)+log(1-u/overline(z)))
$
using the power series at zero. The
factorials give a uniform bound in
matrix norm. All this also holds for
$dz G(z-Y)$ by direct differentiation.

Writing $D_(p,q)$ for the Taylor coefficient
of $w^p u^q$ in either expansion, we have
$
            norm(D_(p,q))<=C' (2 C)^(-p-q) .
$
Since $Delta_Y=4 partial_w partial_u$,
the differential equation and commutation
with $T$ give
$
         4(p+1)(q+1)D_(p+1,q+1)=-D_(p,q) T.
$
This determines all the coefficients from
those on the two axes. In particular the
expansion on the real transverse plane is
$
       sum_(l>=0) D_(l,0) U_(l)^(+)(Y)
                    +sum_(l>=1) D_(0,l) U_(l)^(-)(Y),
$
with no repetition of the angular constant.

#pagebreak()
= An exterior bound at every threshold

In the preceding expansions for tube
labels the terms with $l>a_0 n$ have total
norm $O(exp(-c n))$ by the geometric
bounds for $D_(p,q)$, since $abs(Y_i)<=C$.
The vectors $v_i$ are bounded. Use (10)
for the other terms and sum the geometric
bounds on the axes. This proves
$
                 norm(F)<=exp(-c n)
                       quad (4 C<=abs(z)<=5 C)              quad (13)
$
for some fixed $c>0$.

For each fixed $A>=1$ let $F_A$ be the
field from the labels retained in (8).
Their locations approach $K$. By (7),
(12) and (13) we have
$
        norm(F_A)<=exp(-A R+o(R))
                        quad (4 C<=abs(z)<=5 C).
$
Indeed deleted vectors have size
$O(exp(-A R))$ for large $n$, the number
of labels costs $o(R)$ in the log and
$n/R ->infinity$.

Write $Omega$ for the unbounded component
of $CC without K$. On each compact subset
of this component we have for every fixed
$A>=1$
$
         norm(F_A)<=exp(o(R)), \
       norm(F_A-F_1)<=exp(-R+o(R)).                          quad (14)
$
These follow from (7) and (12) again, since
the retained locations stay a fixed distance
away. The bounds on the differences use
only the labels retained at threshold $A$
but discarded at threshold one. They need
no separation of all the original labels
from the compact set.

#pagebreak()
= Making the field meromorphic

We give the analytic device for propagating
the exterior bound. For any of our finite
sums use $F=(U,dz U)$ temporarily, where
$U$ is real with $(Delta+T)U=0$ away from
the poles. Then off the poles
$
                db F=(overline(dz U),-T U/4).
$
There is a measurable complex matrix
$L(z)$ with
$
                 db F=L F, quad norm(L)<=1+B^2
$
there. At a nonzero value of $F$, take the
rank one map sending $F$ to the right
side of the first display and zero on its
Hermitian orthogonal complement. At zeros
and poles set $L=0$.

On any disk $D$ of sufficiently small
radius $r_0>0$ or less, depending only
on $B$, we claim there is a continuous
matrix $M$ with
$
              db M=-M L, quad norm(M-I)<=1/10
$
in distributions for the equation, with
the norm bound pointwise. Use on the disk
the operator
$
      cal(C)(h)(z)=frac(1,pi) integral_D
                  frac(h(w),z-w) dif "area"(w).
$
It takes bounded measurable matrices to
continuous ones with supremum norm cost
at most $4 r_0$, by integrability and
translation continuity of the kernel on
bounded sets. Its $db$ derivative is $h$
in the interior in distributions by the
Cauchy kernel identity. These bounds hold
in operator norm even as the dimensions
increase.

#pagebreak()
= Poles of the changed field

Solve
$
                      M=I-cal(C)(M L)
$
by contraction in the supremum norm.
Take $4 r_0 (1+B^2)<=1/12$. This gives
the claimed estimate and in particular
uniformly bounded inverse matrices.

Now $M F$ is holomorphic off the poles
in this disk, since $F$ is smooth there,
the product has zero $db$ in distributions
and it is continuous. At a location $Z$
of one or more poles, (12) gives
$
   lim_(z->Z) (z-Z) M(z) F(z)
       =frac(1,4 pi) M(Z) (0,sum_(Y_i=Z) v_i)
$
on the list in use. Indeed the first
component has at worst logarithmic
growth. This limit gives a removable
singularity of the product with $z-Z$.

When using retained labels, take the
complex scalar function $f$ given by
$4 pi$ times coordinate zero of the
second block of $M F$. Its residues $c_Z$
satisfy
$
  Re c_Z>=frac(4,5) sum_(Y_i=Z) v_(i,0), quad
  abs(c_Z)<=frac(6,5) sum_(Y_i=Z) v_(i,0).                  quad (15)
$
Indeed $norm(v_i)<=2 v_(i,0)$ at every
retained label, and the error of $M$ from
the identity is at most $1/10$. Thus all
residues have positive real part with a
common sector bound, including after
coalescence. The change of basis may
depend on the full field under consideration
and the disk, with no compatibility needed
between disks.

#pagebreak()
= Continuing from the exterior

We claim on every compact subset $E$ of
$Omega$ that
$
                     norm(F_1)<=exp(-R+o(R)).              quad (16)
$
First continue $F_A$ at arbitrary fixed
threshold $A$. Cover paths from the open
annulus of page eighteen to a neighborhood
of $E$ by finitely many chains of small
disks with closures in $Omega$. More
explicitly for a single path take a radius
$r>0$ so the disks of radius $4r$ along
it have closures there and $4r<=r_0$.
Start with a disk of radius $r$ within
the annulus and advance in steps of at
most $r$. Use finitely many such paths
by compactness. For all sufficiently
large $n$ these disks are free of retained
poles for that $A$.

At each step a bound $exp(-a R+o(R))$
on the radius $r$ disk gives
$exp(-a R/2+o(R))$ on the disk of radius
$2r$. Indeed change basis by pages nineteen
and twenty, and use Hadamard's three-circle
inequality with (14) on the outer disk.
It applies also to a holomorphic vector
by taking scalar products with unit vectors.
The bounded change of basis and inverse
cost only $O(1)$ in the log, independently
of dimension. One may work on slightly
larger disks initially for boundary values.

We obtain $norm(F_A)<=exp(-c_E A R+o(R))$
on $E$, with $c_E>0$ independent of $A$.
Choose $A$ large enough here and use the
difference bound of (14). This proves
(16) with the *same* retained field $F_1$
for every $E$. No uniform starting index
as $E$ approaches $K$ is required.

#pagebreak()
= At an extreme point

Take $Z_* in K$ of maximal real part.
The open half-plane to its right lies
in $Omega$. On the disk of radius $r_0$
about $Z_*$ use the scalar $f$ from page
twenty for $F_1$. Translate and rescale
by a fixed positive factor so the disk
is the unit disk centered at zero, and
keep the notation $f$. There are at most
$C'R$ poles in the disk, by page eleven.
The sector estimate persists, and at least
one pole tends to zero with real part of
the residue at least $exp(-o(R))$.

In this disk let
$
                      u_n=frac(log abs(f),R).
$
We have $u_n<=o(1)$ off disks of radius
$n^(-3)$ around all the retained locations,
including those outside the unit disk.
This follows from (7), (12) and the matrix
norm bound, since $log n=o(R)$. On each
compact subset of the open right half of
the disk,
$
                         u_n<=-1+o(1)                     quad (17)
$
by (16).

We finish by a local logarithm argument
related to the #tp. We include the
details for the changing normalization
and a pole that can move with $n$.
The only thin set needing removal here
is a singleton. In particular we will
not assume that the limiting counts of
poles have no atoms, or impose a gap
between any two projected locations.

#pagebreak()
= Local compactness of the logarithms

Multiply $f$ by the polynomial $Q$ with
one factor $(z-Z)/4$ for every pole $Z$
in the unit disk. Thus $abs(Q)<=1$ there.
The function $f Q$ is holomorphic and
has modulus at most $exp(o(R))$ on the
closed disk of radius $0.9$, using a
circle of radius between $0.9$ and $0.95$
avoiding the exceptional disks and applying
the maximum principle.

On a circle of some radius in $[0.01,0.02]$
we have $abs(Q)>=exp(-C'R)$ throughout.
Indeed for each pole average
$log(4/abs(r-abs(Z)))$ over these radii,
with cost bounded by a fixed constant.
By (15) the contour integral of $f$
divided by $2 pi ii$ has real part at
least $exp(-o(R))$ for large $n$. Thus
there is a point on this circle with
$abs(f Q)>=exp(-C''R)$.

Jensen's formula at that point with radius
$0.8$ bounds the number of zeros of $f Q$
in the central disk of radius $0.7$ by
$C'R$. Factor out these zeros with
multiplicities using factors $(z-Z)/4$
for their locations $Z$. The remaining
log modulus divided by $R$ is harmonic
in that disk, bounded below at the
chosen point and bounded above uniformly
on the central disk of radius $0.6$.
For the upper bound use another circle
in between with zero product bounded
below by $exp(-C'R)$ as above. Harnack's
inequality and interior estimates give
a locally uniformly convergent subsequence
of the harmonic terms on the disk of
radius $0.6$.

#pagebreak()
= A possible atom

Take also weak limits of the zero and
pole counts divided by $R$, both of bounded
mass. Thus on the central disk of radius
$0.5$ the $u_n$ converge locally in $L^1$
to
$
        u=h+integral log abs(z-Z) dif(lambda-mu)(Z),
$
where $h$ is harmonic, and $lambda,mu$
are the nonnegative limiting zero and
pole terms after cancelling their common
part. We also have uniform convergence
on almost every centered circle along a
further subsequence. For both assertions
truncate the log at distance $d$ and use
weak convergence for the bounded continuous
kernel. The truncation error on a circle
of radius $r$ costs at most
$
               log^+ frac(d,abs(r-abs(Z)))
$
per unit mass, with integral at most $2d$
in the radius. This gives the uniform
circle assertion by taking a subsequence
and the continuous traces of the limit as
on page five of the #tp.

The area of the exceptional disks on page
twenty-two tends to zero. Thus $u<=0$
almost everywhere, and $u<=-1$ in the
right half almost everywhere. These bounds
hold also on the corresponding portions
of almost every centered circle by Fubini
and continuity of the traces.

In particular $mu$ has no atom at zero.
Indeed divide the circle average of $u$
by $log(1/r)$ and let $r$ decrease to zero
through good radii. The limit equals
$
                   mu({0})-lambda({0}),
$
by the log mean $log max(r,abs(Z))$
and dominated convergence. It is nonpositive
by the upper bound for $u$, and the
measures are mutually singular.

#pagebreak()
= Using both sides of the disk

On almost every centered circle in this
smaller disk we also have
$
                          max u >=0 .
$
Indeed take the uniform convergence there,
avoiding circles through poles. The integral
of $f$ gives a lower bound $exp(-o(R))$
for its maximum modulus, since the moving
pole is eventually inside and all residues
have positive real part.

For any sufficiently small $r>0$ add to
$u$ the correction
$
         integral_(abs(Z)<=5r) log frac(abs(z-Z),10r)
                          dif mu(Z).
$
The result is subharmonic in the open disk
of radius $5r$, by cancellation of the
negative measure there. On a good circle
of radius in $[3r,4r]$ it is at most zero
and at most $-1$ on the right half.
Indeed the correction is nonpositive,
and on almost every circle all potential
traces agree with their representations
by the same truncation argument.

By the Poisson bound this sum is at most
$-c$ for $abs(z)<=2r$ with $c>0$ absolute.
The Poisson kernel in units of its central
value is bounded below by a positive
constant there. Compare with $max u>=0$
on almost every inner circle of radius
$t in [r,2r]$. This gives
$
        c<=integral_(abs(Z)<=5r)
                      log frac(10r,abs(t-abs(Z))) dif mu(Z).
$
Average in $t$. The integral is at most
$C' mu(overline(B)(0,5r))$ on average by
scaling and log integrability. This
contradicts the absence of an atom.

We have proved (5) and hence the theorem.

#pagebreak()
= A further use of the criterion

The finite exceptional set on page two
is sufficient. Another case permits any
axial count limit, provided there are
enough distinct winning locations.
For example take tube labels with $0<=t_i<=1$,
axial lists tending in Hausdorff distance
to $[0,1]$, and
$
                  log w_i=-n p t_i+o(n)
$
uniformly there for fixed $p>0$. Keep the
same extras and normalization as on page
three. There is no assumption that the
axis has a positive fraction of labels
in any particular interval.

In case of (4) take a limit of the axial
counts. At almost every $b$ in a small
positive interval this finite measure has
finite upper linear density, by measure
differentiation with respect to Lebesgue
measure. Choose such $b$ with $p b<eta/8$
and use the single factor at zero in
the criterion, with $beta_0=p b$.
The limiting log objective
$
                    -p t+beta_0 log t
$
has its unique maximum at $b$, with a
finite value. Thus $W>=exp(-C' n)$ and
maximizers tend to that position.
The joint count projected to the axis
is the given count limit, contradicting
(5). This proves (1).

The argument applies whenever the set
of attainable axial winning positions
for the allowed fixed polynomial factors
contains a set of positive Lebesgue measure,
working after subsequence selection on
which the compact axial lists with
$w_i^(1/n)$ and the axial counts converge.

#pagebreak()
= Remaining restrictions

The transverse equation uses the whole
family (11). For a single planar projection
the #te shows that even exact power
cancellation to large degree is compatible
with positive residues carried in the
limit on a very small set.

The proof here uses boundedness of the
*rescaled* transverse coordinates $Y_i$,
both in (10) and in the common exterior
annulus in (13). It does not address a
general tube with width tending to zero
at an unspecified rate. The arbitrary
additional clusters permitted on page two
are suppressed by the shifted minimum
degree of (11).

Compared with the #gp, there is
no individual polynomial floor on the
weights and the tube may fill an axial
interval at mesh $1/n$. We instead use
all the three-dimensional null directions.

The count hypothesis in (5) is about a
joint neighborhood, with both deviations
bounded at the tested scale. Controlling
only the restriction of the count to
$r=1$ would miss a possible large population
with $1-r$ small and nonzero. The argument
leaves open arbitrary axial arrays where
every attainable winner has such a
concentration. It also needs finite
exponential depth at some location away
from the origin for the theorem on page
two.

This test supplies a local moment bound.
It leaves the other assumptions of the
#sl in place and does not give an
unrestricted count of physical equilibria.
