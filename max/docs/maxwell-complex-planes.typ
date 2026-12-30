#set document(title: "Quantitative transverse planes on complex Coulomb sheets")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let grad = math.nabla
#let im = math.op("Im")
#let re = math.op("Re")
#let ord = math.op("ord")
#let res = math.op("Res")
#let HP = link("maxwell-harmonic-planes.typ")[the harmonic plane argument]
#let pack = link("maxwell-harmonic-packing.typ")[harmonic packing]
#let prof = link("maxwell-profile.typ")[the profile construction]
#let ann = link("maxwell-annulus.typ")[the annulus note]
#let ker = math.op("ker")
#let pol = math.op("poly")

= Transverse planes on complex Coulomb sheets

We give a uniform jet estimate on complex branches of the
Coulomb equations, with applications to local valence and
packing. The sizes needed are polynomial in the site count
on a logarithmic scale. Only one charge needs to be large.

Let $m>=1$, $L>=1$. Take distinct real sites
$p_1,...,p_m in RR^3$ of norm at most two with mutual
distances at least $exp(-L)$. Write $b_i=p_i-p_1$ and set
$
    X_i=(1,b_i,norm(b_i)^2), quad X_infinity=(0,0,1).
$
Assume that every four distinct columns in this list
*including* $X_1$ have least singular value at least
$exp(-L)$. We can equally impose this in the original
coordinates at the price of enlarging $L$ by a constant
factor, since translation acts by a uniformly bounded
invertible linear map with bounded inverse.

For complex strengths take
$
                   exp(-L)<=abs(q_1), quad abs(q_i)<=exp(L) .
$
Use the bilinear dot and cross products on complex vectors
and Hermitian norms for sizes. In the coordinates
of #prof put
$
 u=z dot z, quad G_i=1-2b_i dot z+norm(b_i)^2 u, \
 H(z)=(f(z),g(z))
        =sum_i frac(q_i,(G_i)^(3/2)) (z-u b_i,z times b_i).
$
At any $z_0 in CC^3$ with
$
       norm(z_0)<=exp(L), quad min_i abs(G_(i)(z_0))>=exp(-L)
                                                        quad (1)
$
choose any local square roots. All the estimates hold also
when $u=0$. We use the six-component list throughout.

#pagebreak()
= The estimates

Choose an absolute sufficiently large integer $A$ and put
$
   M=A(m+2), quad D=M^49, quad K=binom(D+1,2).
$
The large exponents keep the choices of scales independent.

*Jet theorem.* At every start (1) and every integer $Q>=K$
there is a real orthonormal two-frame $E$ such that the
Taylor matrix of
$
            w^alpha H_(j)(z_0+E w), quad abs(alpha)<=Q ,
$
on rows through degree $Q$ in two variables, including
degree zero, has a minor of size $binom(Q+2,2)-K$ of
modulus at least $exp(-Q^6 L)$. We use Taylor coefficients,
as in #HP. In fact the minor can use every row of degree
at least $D$ and none below.

*Local packing.* Take $R=exp(-C_0 L)$ for a sufficiently
large absolute $C_0$. Use a single branch on the complex
ball $B(z_0,R)$, where $z_0$ satisfies (1). Let the complex
balls $B(z,r_z)$ be disjoint with centers in $B(z_0,R/4)$
and $0<r_z<=R/8$. Suppose
$
              norm(H(z))<=(r_z exp(-C_1 L))^(M^200) ,
                                                        quad (2)
$
for a sufficiently large absolute $C_1$. Then
$
            sum_z r_z^2 <= M^900 R^2 . quad (3)
$
If the centers lie in a single translate of $RR^3$ in
$CC^3$, we also have
$
            sum_z r_z <= M^900 R . quad (4)
$
This includes exact zeros, with no regularity requirement.
As with the jet bound, these conclusions are local to the
specified branches. The proofs in this note are on paper.

#pagebreak()
= Why the complex case is different

The real proof in #HP uses orthogonality of real homogeneous
harmonics on the sphere to exclude certain repeated factors.
Complex homogeneous harmonics can be powers of a linear form.
Here we use the equations of the field to rule out a long
series of small derivatives in *every* null direction.

Here are the steps of the argument.

+ On a null line the squared distances are affine functions.
  Their slopes in normalized coordinates can nearly coincide.
  A class containing the marked label has at most three
  sites. Two vector sums on the class detect the large source.
+ Project one scalar equation to its nearby roots over two
  complex variables. If the entire field can be made very
  small over each fiber, it is very small along a graph on
  an open set. For quantitative control of this step we
  approximate by a harmonic polynomial and choose a disk
  avoiding its distinct-root discriminant.
+ The graph has nearly null normal. When several scalar
  roots form a tight group this follows from harmonicity.
  For a separated root it follows from symmetry and zero
  trace in the physical coordinates, or from the null
  quadric itself at infinity. A nearly null graph contains
  an almost straight null line, giving a contradiction.
+ Thus at one fiber the full field is bounded away from
  zero. A univariate product on a transverse plane then
  has a substantial Taylor coefficient. We use this both
  in a triangular matrix argument and to control the local
  valence of two projected equations.

Write
$
                 eta_j=exp(-M^j L) .
$
All unspecified constants are absolute. We always take
$A$ large enough to absorb fixed constants, including in
comparisons of these scales. For example any fixed power
of $eta_j^(-1)$ is less than $eta_(j+1)^(-1)$, and any
fixed power of $M$ is less than $eta_1^(-1)$.

#pagebreak()
= The equations in two coordinate charts

On $B(z_0,exp(-C L))$ for $C$ sufficiently large, each
$G_i$ stays within half its modulus at $z_0$ of its initial
value. The local roots are single-valued and all entries
of $H$ and their fixed-order derivatives are bounded there
by $exp(C' L)$, with constants depending only on the order.
Here $m<=exp(C L)$ by packing the separated sites.

Every component is harmonic in the complex sense
$sum_j partial_j^2 H=0$. Indeed
$
       V=sum_i q_i G_i^(-1/2)
$
is harmonic, since $G_i$ for $i!=1$ is a constant times
the squared distance to $b_i/norm(b_i)^2$, and $G_1=1$.
The first block $f$ is obtained by differentiating in the
site vectors, treating $b_1$ also as free and summing.
The kernel remains harmonic near $b_1=0$ under this
differentiation, by the same formula and continuation.
The second block is $z times grad V$, using rotation
derivatives which commute with the Laplacian.

Away from $u=0$ use $x=p_1+z/u$. Then the squared
distances in $x$ are $G_i/u$, and the physical force
with the corresponding complex signs is $sqrt(u) f$.
Also
$
          z times f=-u g, quad T=I-2z z^top/u,
          quad T^top=T, quad T^2=I.
$
The derivative of the inverse map $x mapsto z$ is $u T$.
Consequently
$
                       (D f+f z^top/u) T quad (5)
$
is symmetric and has trace zero. Indeed this is the
spatial force derivative divided by a common nonzero
factor, and that force is a harmonic gradient. These
identities hold on every choice of the roots.

#pagebreak()
= A null projection of the columns

On five coordinates use
$
    B((a,p,b),(c,q,d))=a d+b c-2p dot q .
$
For any nonzero null vector $Y$ for $B$, at most three
of the values $abs(B(Y,X_i))$ can be below
$exp(-C L) norm(Y)$ if the small list includes label one,
for a sufficiently large absolute $C$.

Here is the geometric argument of #ann in these coordinates.
A violation with four columns would place $Y/norm(Y)$
within $exp(-(C-C')L)$ of their complex common orthogonal
line for $B$, by the column assumption. The line is the
complexification of a real one, with $-B$ on its real
unit vectors at least $exp(-C' L)$. In fact the sum of
two of the real null columns has bounded norm and positive
bilinear square bounded below by $exp(-C' L)$, by site
separation. In fixed coordinates of signature $(1,4)$
write this sum as $(a,b)$, so $a^2-norm(b)^2>=exp(-C' L)$.
Any real orthogonal vector $(s,t)$ satisfies
$abs(s)<=norm(t)norm(b)/abs(a)$. This proves the assertion
on the line and contradicts nullity by continuity, since
on the complex line the modulus of the square scales by
the squared modulus of the scalar.

Fix a complex unit vector $v$ with $v dot v=0$ and a point
$z$ in the neighborhood on page four. Write
$
     Y=(u,z,1), quad T_v=(2 z dot v,v,0), \
     G_(i)(z+t v)=G_(i)(z)(1+c_i t), quad
     c_i=frac(B(T_v,X_i),G_(i)(z)).
$
Here $T_v$ is null of norm at least one, $c_1=0$, and
$abs(c_i)<=exp(C' L)$. At most three of the slopes can
be within $exp(-C L)$ of zero by the projection bound.

#pagebreak()
= The marked class

Write
$
  A_i=(z-u b_i,z times b_i), quad
  B_i=(v-2(z dot v)b_i,v times b_i).
$
For $I$ containing label one with $abs(I)<=3$, and
$abs(c_i)<=exp(-C_2 L)$ on $I$, we claim
$
 max(norm(sum_(i in I) l_i A_i),norm(sum_(i in I) l_i B_i))
                  >= exp(-C_3 L) max_(i in I) abs(l_i). quad (6)
$
Take the maximum of the absolute coefficients to be one
and put $alpha=sum l_i$, $b=sum l_i b_i$, summing on $I$.
Then $abs(alpha)+norm(b)>=exp(-C L)$. Indeed the columns
$(1,b_i)$ on a triple have this conditioning by adjoining
$X_infinity$ to the site columns and eliminating the
last coordinate. For a pair use separation directly.

Suppose the left side of (6) is at most $epsilon$.
We may take $epsilon$ as small as $exp(-C_3 L)$ with
$C_3$ sufficiently large. From
$
 norm(alpha v-2(z dot v)b)<=epsilon, quad
 norm(v times b), norm(z times b)<=epsilon
$
we get $norm(b)>=exp(-C L)$ and
$
             norm(z-t v)<=exp(C L)epsilon
$
for a complex $t$ of modulus at most $exp(C L)$. Indeed
$b$ is within $epsilon$ of a multiple of $v$ by the
Hermitian norm identity for the cross product. Its
multiplier has modulus at least $exp(-C L)$. Thus $z$
is close to the same line. In particular
$abs(alpha)<=exp(C L)epsilon$ by nullity of $v$.

A singleton is now impossible. For a pair $b$ is a
multiple of the one nonzero real site vector, so
$norm(v times b)>=norm(b)/sqrt(2)$ by nullity, another
contradiction.

#pagebreak()
= A resolvent on a null line

In the triple case the two nonzero $b_i$ are quantitatively
independent by the same column estimate. But
$
        c_i G_(i)(z)=2(z dot v) norm(b_i)^2-2v dot b_i .
$
Thus both $abs(v dot b_i)$ are at most
$exp(C L)(epsilon+exp(-C_2 L))$. This contradicts the
independence since the real and imaginary parts of $v$ are
orthogonal of length $1/sqrt(2)$. Take $C_2,C_3$ large
enough in (6). Increasing $C_2$ further preserves (6).

Put $l_i=frac(q_i,G_(i)(z)^(3/2))$. On the null line, dividing
the degree-$k$ Taylor coefficient of $H(z+t v)$ by
$binom(-1/2,k)$ gives
$
 m_k=sum_i l_i ((2k+1)c_i^k A_i-2k c_i^(k-1) B_i),
$
with the second term zero for $k=0$. The generating function
is
$
 sum_(k>=0) frac(m_k,w^(k+1))
   =sum_i l_i (frac(A_i,w-c_i)+frac(2(c_i A_i-B_i),(w-c_i)^2)).
$
Choose a circle $abs(w)=s$ with
$
      exp(-C_4 L)/4<=s<=exp(-C_4 L)/2
$
for $C_4$ sufficiently large. We can require its distance
from every slope to be at least $exp(-C_4 L)/40$ by the
three-label bound. Take $I$ to be the slopes inside,
using the corresponding site indices.

If every $m_k$ for $0<=k<2m$ had norm at most
$exp(-C_5 m L)$, the generating function on this circle
would have modulus at most $exp(-C_5 m L/2)$ for
$C_5$ sufficiently large after $C_4$.

#pagebreak()
= A derivative in every null direction

Indeed clear the product of all $(w-c_i)^2$. The numerator
is the polynomial part at infinity of the product times
the first $2m$ terms of the series. The coefficient sum
of the product is at most $exp(C m L)$ and its modulus
on the circle is at least $exp(-C' m L)$, allowing
dependence on $C_4$.

Integration around this circle, also after multiplying by
$w$, would bound both
$
       sum_(i in I) l_i A_i, quad
       sum_(i in I) l_i (3c_i A_i-2B_i)
$
by $exp(-C_5 m L/2)$ in norm. The terms with $c_i$ in the
second sum cost at most
$exp(-(C_4-C)L) max_(i in I) abs(l_i)$ with $C$ independent
of $C_4$. Since $abs(l_1)=abs(q_1)>=exp(-L)$, this
contradicts (6) by first choosing $C_4$ and then $C_5$.
The binomial factors have modulus at least $2^(-k)$.
We have proved
$
    max_(0<=k<2m) norm([t^k]H(z+t v))>=exp(-C m L). quad (7)
$
This holds for every unit null $v$ and *every* $z$ in
the neighborhood of page four. No condition on the remaining
charge magnitudes from below has been used.

We record an interpolation fact used below. For polynomials
of degree $d$ in a fixed number of variables, the supremum
on a fixed bounded complex box is at most $exp(C(d+1))$
times the supremum on any measurable subset of fixed positive
relative measure in a fixed real box with interior.
In one variable use Lagrange interpolation at $d+1$ points
of spacing at least $c/(d+1)$. The product denominators
give the bound by the factorials. In higher dimensions
apply Fubini and induct as on page nine of #pack.

#pagebreak()
= An initial cylinder

Choose a real row $a in [-1,1]^6$ and a real unit vector
$e$ so that $h=a dot H$ satisfies
$
               max_(0<=j<2m) abs([t^j] h(z_0+t e))>=eta_2 .
$
Indeed by (7) and interpolation this holds with probability
at least $99/100$ if the row is uniform and $e$ is sampled
by normalizing a vector uniform on any one of a fixed
collection of small cubes near the coordinate axes.
Apply interpolation jointly to the row and the unnormalized
vector, using the null witness and a coordinate row. The
coefficient is homogeneous of degree $j$ in the vector, so
normalization costs at most $2^j$.

Center real orthonormal coordinates $(t,y)$ at $z_0$,
with $t$ along $e$ and $y in CC^2$ in the complexified
perpendicular plane. Write functions also in these
coordinates. Cauchy bounds the degree-$j$ coefficients
on the $t$-axis by $exp(C(j+1)L)$. There exist
$
        eta_5<=r<=eta_3, quad 0<=k<2m
$
such that $h(t,0)$ is dominated on $r/8<=abs(t)<=2r$
by its degree-$k$ term, the norm of the sum of the other
terms being less than a tenth of its modulus. Indeed for
the first $2m$ terms choose $-log r$ in the indicated range
so the logarithms of nonzero weighted moduli at radius $r$
have pairwise gaps at least $100m$. Each pair excludes
length at most $200m$. This suffices throughout the annulus.
The largest modulus at $r$ is at least $eta_2 r^(2m)$, so
the geometric tail starting at $2m$ is negligible, using
the sharper lower bound $eta_2 r^(2m-1)$ for this comparison.

For $norm(y)<=eta_10$ the lower bound $abs(h)>=eta_8$
holds on the annulus by the derivative bound on page four.
Each fiber in $abs(t)<r$ has exactly $k$ roots with
multiplicity, by the one-variable Rouché theorem.

#pagebreak()
= Seeking one fiber with no small values

If $k=0$, $abs(h(0,0))>=eta_8$ and the Taylor matrix
already has the required minor by triangularity.
For the rest of the proof take $k>=1$. We claim
$
    exists y_(*), quad norm(y_(*))<=eta_12, quad
    min_(abs(t)<=r) norm(H(t,y_(*)))>=eta_40 . quad (8)
$
We prove this by contradiction.

Suppose the claim fails. Truncate $H$ about $z_0$ after
total degree $M^50$, writing $tilde(H)$ for this polynomial
and $tilde(h)=a dot tilde(H)$. On $abs(t)<=2r$, $norm(y)<=eta_10$
the error, including first derivatives, is below $eta_48$.
This follows by the geometric series with coefficient
bounds $exp(C(j+1)L)$ from page four. The polynomial
components are still harmonic by homogeneity. The cylinder
root count is unchanged, with roots in $abs(t)<r/8$.

We need a ball inside $norm(y)<eta_12$ on which those roots
are holomorphic functions, allowing identical repetitions.
Take the product of the distinct irreducible factors of
$tilde(h)$ depending on $t$. Use its leading coefficient
and its $t$-discriminant as polynomials in $y$. Both are
nonzero polynomials, and their product has degree
$O(M^100)$ by the resultant formula. Factors independent
of $t$ cannot vanish in the cylinder base, since we have
the annular lower bound.

A complex ball of radius at least $eta_14$ avoiding the
zero set of this product exists in the stated region.
In fact on a polydisk of radius $s=eta_12/4$ choose a
maximum point of the modulus. On expanding the polydisk
by a factor $1+1/(d+1)$, where $d$ is the product degree,
the bound grows by at most an absolute factor by radial
one-variable polynomial growth. Cauchy then gives a
zero-free neighborhood of that point of radius at least
$c s/(d+1)$.

#pagebreak()
= A graph where all six equations are small

On such a ball of radius $eta_14$ the simple roots of
the product continue as
holomorphic functions by uniqueness of continuation and
simple connectivity. Their number is constant since the
leading coefficient does not vanish. Retain just the
$k$ roots $lambda_j$ inside $abs(t)<r/8$, repeating by
multiplicity in $tilde(h)$. Put
$
        tilde(h)(t,y)=E(t,y) product_(j=1)^k (t-lambda_(j)(y)).
$
Here and below evaluation of a polynomial with a tilde
uses the same coordinate arguments. The factor $E$ is
nonvanishing and
$
                  eta_9<=abs(E)<=eta_9^(-1)
$
for $abs(t)<=r$, by comparison on the boundary followed
by the maximum principle in each fiber. The upper bound
uses $r>=eta_5$ and $k<2m$.

For each $y$ in the ball, some root on this list satisfies
$
               norm(tilde(H)(lambda_(j)(y),y))<=eta_37 .
$
Indeed by failure of (8) at some $t$ the norm is at most
$2eta_40$, so the product expression puts $t$ within
$eta_38$ of a root. Use the derivative bound.

One fixed branch $lambda$ therefore satisfies
$
           norm(tilde(H)(lambda(y),y))<=eta_35 quad (9)
$
on the concentric quarter ball. To see this take logarithms
after dividing by $exp(C L)$ to make them nonpositive.
The sum has average at most $-M^37 L/2$ on the half ball.
One summand has average no greater than this divided by $k$.
By the submean inequality on the ball of half the original
radius about the center this already bounds the central
value. For uniformity on the quarter ball use instead
the ball of three quarters the original radius about each
point there. It contains the half ball. The fixed volume
loss is absorbed in (9). If a summand is identically
minus infinity take that branch directly.

#pagebreak()
= A group of close roots

Work on the ball in (9) with center $y_c$. Write
$
    n=(1,-grad lambda), quad a_lambda=n dot n .
$
First and second derivatives of the roots there are bounded
by $eta_16^(-1)$ by Cauchy. We seek a small bound on
$a_lambda$ throughout a smaller ball. The derivatives
here are complex and no conjugates enter the square.

First suppose another entry in the list of $k$ roots
satisfies
$
               abs(lambda_j-lambda)<=eta_26
$
at $y_c$. This includes an identical repetition. Choose
a group of $J>=2$ entries containing these two, as follows.
List the depths $log(1/abs(lambda_j-lambda))$ at $y_c$,
counting identical entries at infinite depth. Inside
$
                  [M^26 L/2,M^26 L]
$
there is an empty open interval of length at least
$M^26 L/(2(k+1))$. Include the entries at or above its
upper endpoint.

On the ball of radius $eta_17$ at $y_c$, the distances to
$lambda$ of the group entries are at most $delta$ and
those of the others at least $r_1$, with
$
                  0<delta<=eta_24 r_1, quad 0<r_1<=1 .
$
Indeed finite depths are positive harmonic functions on
the ball of radius $eta_14$, as distinct holomorphic roots
do not meet there. On the smaller ball their ratios to
their central values are $1+O(eta_17/eta_14)$ by Harnack.
Thus we may take the two endpoints of the empty interval
moved inward by a quarter of its length as the new depth
thresholds. The claim follows by exponentiation.

#pagebreak()
= Harmonicity forces a nearly null normal

Put $s=t-lambda(y)$, and factor
$
 tilde(h)=D_(0)(s,y) (s^J+sum_(j=1)^J E_(j)(y) s^(J-j)).
$
The first factor contains $E$ and the outside roots.
On the ball of radius $eta_17/2$ at $y_c$ we have, for
derivatives of order $v<=2$ and $0<=l<=k$,
$
 abs(partial_y^v E_j)&<=eta_19^(-1) delta^j, \
 abs(partial_y^v [s^l] D_0)
      &<=abs(D_(0)(0,y)) eta_19^(-1) r_1^(-l-v).
$
For the first estimate use the symmetric sums and Cauchy.
For the second, apply the product rule. Taking an $s$
coefficient of degree $l$ and differentiating in $y$
replaces at most $l+v$ of the outside factors at zero.
Each replaced factor costs at most $r_1^(-1)$ times a
derivative bound or one. The bounds on coefficients of
$E(s+lambda(y),y)$ and their first two derivatives cost
at most $C eta_9^(-1)(4/r)^l eta_17^(-2)$ by Cauchy.
Division by $E(lambda(y),y)$ costs at most $eta_9^(-1)$.
Even with all combinatorial factors these give the stated
estimates since $l<=k<2m$.

The Laplacian in these coordinates is
$
 a_lambda partial_s^2-2grad lambda dot grad_y partial_s
          -(Delta lambda) partial_s + Delta_y .
$
In degree $J-2$ in $s$ the leading contribution is
$J(J-1)a_lambda D_(0)(0,y)$. Every other term uses $E_j$
for $j>=1$. With $p$ derivatives in $s$ it uses
$l=j-2+p$ and at most $2-p$ derivatives in $y$, so the
loss in powers of $r_1$ is at most $j$. The sum is bounded
by $abs(D_(0)(0,y)) eta_20^(-1) delta/r_1$. Since $tilde(h)$
is harmonic we get $abs(a_lambda)<=eta_23$ on this ball.

#pagebreak()
= A separated root

Otherwise all other entries at the center are farther
than $eta_26$ from $lambda$. By the same Harnack estimate
their distances stay at least $eta_27$ on the ball of
radius $eta_17$. This includes $k=1$ with no other entries.
On the graph there we have
$
        abs(partial_t tilde(h))>=eta_9 eta_27^(k-1)>=eta_29,
           quad norm(partial_t H)>=eta_30.
$
Also, expressed in the original frame at points on the graph,
$
                     D H=(partial_t H)n^top+O(eta_33).
$
Indeed (9) and the approximation give the small bound on
$H$ along the graph. Cauchy gives the corresponding small
bound for each tangential derivative
$partial_(y_j) H+(partial_(y_j) lambda) partial_t H$.
We identify $n$ with its image under the real rotation
of frames.

At any such point with $abs(u)>=eta_24$, differentiating
$g=-z times f/u$ gives $norm(partial_t f)>=eta_31$.
In fact $f$ itself has norm at most $2eta_35$ on the graph.
By (5),
$
                 (partial_t f) v^top + O(eta_32),
          quad v=T n, quad norm(v)<=eta_25^(-1),
$
is symmetric of trace zero. Hence the trace
$partial_t f dot v$ of its first term is $O(eta_32)$.
Apply the difference of that term and its transpose to $v$.
This gives
$
        norm(partial_t f) abs(v dot v)<= C eta_32 norm(v).
$
Here $v dot v=a_lambda$, so $abs(a_lambda)<=eta_30$.
Where $abs(u)<eta_24$ instead use the crude estimate
$abs(a_lambda)<=C eta_16^(-2)$. We conclude
$
                   abs(u a_lambda)<=eta_23
$
on the whole ball of radius $eta_17$.

#pagebreak()
= Graphs near the null quadric

The logarithmic averaging argument for (9), now with
two factors bounded by $eta_17^(-1)$, shows on the
concentric quarter ball that either
$
               abs(a_lambda)<=eta_22
           quad "or" quad abs(u)<=eta_22 .
$
In the second case express the points on the graph in
the rotated frame, *without* the centering translation,
as $(Lambda,Y)$ where $Lambda=lambda+$ constant and
$Y=y+$ constant. Then
$
    u=Lambda^2+Y dot Y, quad
    norm(Lambda grad lambda + Y)<=eta_22^(1/2)
$
on the concentric eighth ball, by differentiation and
Cauchy. Somewhere in its central half
$abs(Y dot Y)>=c eta_17^2$, by the fixed nonzero second
derivative in either coordinate. There
$abs(Lambda)>=c' eta_17$, so $abs(Lambda)>=eta_18$
on a ball of radius $eta_19$ by the derivative bound.
Use
$
 Lambda^2 a_lambda
    =u+(Lambda grad lambda-Y) dot (Lambda grad lambda+Y)
$
on that ball. The first vector in the dot product is
bounded by $eta_17^(-1)$, so $abs(a_lambda)<=eta_21$.

In all cases we have found a ball of radius $eta_19$ on
which
$
                  abs(a_lambda)<=eta_21 . quad (10)
$
This last argument allows a graph nearly contained in
the exceptional quadric $z dot z=0$, including graphs
passing close to its vertex. We used the derivative
of the physical force only away from this quadric.

#pagebreak()
= A short null line

Let $y_0$ be the center of the ball in (10).
On its half ball $norm(grad a_lambda)<=eta_21^(1/2)$
by Cauchy. Solve in complex time
$
             y'=-grad lambda(y), quad y(0)=y_0 .
$
This gives a holomorphic solution in the half ball up to
$abs(w)<=eta_20$ in the time variable $w$. Indeed the
first two derivatives of $lambda$ are bounded by
$eta_16^(-1)$, so integrating the right hand side from
zero gives a contraction on the closed half ball of
holomorphic paths with the uniform norm on the disk,
continuous up to its boundary.

The equations imply
$
         y''=frac(1,2) grad a_lambda, quad
            frac(d,d w) lambda(y)=1-a_lambda .
$
Consequently the graph along this path stays within
$C eta_21^(1/2)$ of the line from $(lambda(y_0),y_0)$
with velocity
$
        (sqrt(1-a_(lambda)(y_0)),-grad lambda(y_0)),
$
where the root is close to one. This velocity is exactly
null with norm at least one half. By (9), the polynomial
approximation and the derivative bound for $H$, we get
$
               norm(H)<=eta_21^(1/3)
$
on a disk of radius $eta_20/2$ in a unit null direction
at the point of the graph. All these points lie inside
the original holomorphic neighborhood, since the velocities
are bounded by $C eta_16^(-1)$.

Cauchy on this disk contradicts (7). Indeed
$eta_21^(1/3) (2/eta_20)^(2m)$ is smaller than
$exp(-C m L)$ for $A$ sufficiently large. This proves (8).

#pagebreak()
= A product for the true equations

Go back to the actual holomorphic equations, with $k>=1$.
Take a real row $b$ in $[-1,1]^6$ and write $l=b dot H$.
For $norm(y)<=eta_10$ let $W(t,y)$ be monic of degree $k$
with the roots, repeated by multiplicity, of $h(t,y)$
in $abs(t)<r$. Put
$
              Phi(y)=product_(W(xi,y)=0) l(xi,y).
$
The coefficients of $W$ are holomorphic by Newton's
identities and the power sums
$
     frac(1,2pi i) integral_(abs(xi)=r)
                   xi^j frac(partial_xi h(xi,y),h(xi,y)) dif xi .
$
As before $eta_9<=abs(h/W)<=eta_9^(-1)$ on this closed
cylinder. The quotient extends jointly holomorphically
by its Cauchy integral in the first variable.

Choose $b$ so that $abs(l)>=eta_42$ at all the roots over
$y_(*)$ from (8). Conditional on the previous choices this
succeeds with probability at least $99/100$ under a uniform
independent row. Indeed at each root there is a component
of $H$ of modulus at least $eta_40/sqrt(6)$. With all other
coefficients fixed, the excluded interval in that real
coefficient has length at most $2sqrt(6)eta_42/eta_40$.
Take a union bound over the $k$ roots. We have
$
            abs(Phi(y_(*)))>=eta_44,
            quad sup_(norm(y)<=eta_10) abs(Phi(y))<=eta_2^(-1).
$
Here the upper bound just uses $k<2m$ and the bound on
$H$ in the cylinder.

#pagebreak()
= A division identity

Divide $l$ by $W$. Its remainder $R_0$ is given by
$
  frac(1,2pi i) integral_(abs(xi)=r) l(xi,y)
    frac(W(xi,y)-W(t,y),(xi-t)W(xi,y)) dif xi .
$
It is a polynomial of degree less than $k$ in $t$, and
$l-R_0=W C$ with $C$ holomorphic by the Cauchy formula.
On $abs(t)<=r/2$ the bound for $abs(C)$ is $eta_9^(-1)$.
Indeed $abs(W(xi,y))>=(7r/8)^k$ on the contour. The
coefficients of $W,R_0$ are bounded by $eta_10^(-1)$
by the same formulas and Cauchy.

Multiplication by $R_0$ modulo $W$, on the basis
$1,t,...,t^(k-1)$, has determinant $Phi$ by triangularizing
multiplication by $t$, whose characteristic polynomial is
$W$. This proves holomorphy even at multiple roots.
Applying the adjugate to the constant one gives a
polynomial $B$ of degree less than $k$ in $t$ with
$Phi-B R_0$ divisible by $W$. Hence
$
                 Phi=A_0 h+B l, quad
              abs(A_0),abs(B)<=eta_14^(-1) . quad (11)
$
The bounds hold for $abs(t)<=r/2$, $norm(y)<=eta_10$.
Indeed reducing $R_0 t^j$ for $j<k$ needs at most $k$
monic division steps, each costing at most
$(k+2)eta_10^(-1)$ in coefficient sum. The adjugate
costs at most $k!$ times the resulting bound to power $k$.
Divide $Phi-B R_0$ once more and use $C$ and $W/h$.
These costs are absorbed by $eta_14^(-1)$.

#pagebreak()
= A second direction and a second circle

Write $Phi=sum_j Phi_j$ in homogeneous terms at $y=0$.
Some $j<=M^48$ has supremum at least $eta_45$ on the
complex unit sphere. Otherwise use $norm(y_(*))<=eta_12$
and for the tail use the coefficient bounds
$eta_2^(-1)(2/eta_10)^j$ on that sphere, contradicting (8)
and the product lower bound.

Take a real unit vector $theta$ in the $y$-plane, sampled
by normalizing a vector uniform on a fixed small square
near the first coordinate direction of that plane. By
interpolation, with probability at least $99/100$ the
function
$
                      psi(s)=Phi(s theta)
$
has a coefficient through $M^48$ with modulus at least
$eta_52$. Indeed the interpolation loss is at most
$exp(C(M^48+1))$.

There exists $eta_120<=sigma<=eta_60$ and an index
$d<=M^48$ such that, with $psi_j=[s^j] psi$,
$
 abs(psi_d) sigma^d >= eta_173, quad
 sum_(j!=d) abs(psi_j) sigma^j <= frac(1,2) abs(psi_d) sigma^d .
                                                        quad (12)
$
Choose $-log sigma$ avoiding gaps less than $M^4 L$
between any two finite logarithms of weighted coefficients
through $M^48$. The total excluded length is
$O(M^100 L)$. The largest weighted modulus is at least
$eta_52 sigma^(M^48)$. This dominates the tail since
$eta_2^(-1)(2/eta_10)^(M^48+1) sigma$ is much less than
$eta_52$. It also gives the first inequality of (12).

If $norm(H(z_0))<=eta_200$ then $k>=1$ and $d>=1$.
Indeed (11) makes $abs(psi_0)$ too small for the
dominant term. The case $k=0$ was already excluded by
the lower bound on $abs(h(0,0))$ in that case.

#pagebreak()
= The large jet minor

Use the plane with real frame $e,theta$, in the coordinates
$t,s$. Keep all rows $t^a s^b$ with $D<=a+b<=Q$. For
each such row take the corresponding column of Taylor
coefficients of
$
 cases(t^(a-k) s^b W(t,s theta) & "if" a>=k,
       t^a s^(b-d) psi(s) & "if" a<k).
$
Here $b>=d$ in the second case by $D=M^49$. This matrix
is triangular in blocks by the $t$-degree. For $a>=k$
the diagonal block is the identity. For $a<k$ conjugate
the block by the diagonal matrix with entries $sigma^b$,
multiplying rows by those entries and columns by their
reciprocals. In position $(b,b')$ the entry becomes
$
                    psi_(d+b-b') sigma^(b-b')
$
with negative indices giving zero. By (12) the sum of
the off-diagonal moduli in any row is at most half the
modulus of the diagonal entry $psi_d$. Thus all eigenvalues
have modulus at least $eta_173/2$, by the largest coordinate
of an eigenvector. The full determinant has modulus at
least $(eta_173/2)^((Q+1)^2)$.

Each column is a combination of the original Taylor
columns, by $W=(W/h)h$ and (11). Coefficients of the
combinations have sum of moduli at most $eta_20^(-Q)$,
using Cauchy for the holomorphic multipliers on
$abs(t)<=r/2$, $abs(s)<=eta_10/2$ and truncating through
degree $Q$. Expand the determinant by multilinearity.
Some original minor has modulus at least
$
         ((eta_173/2) eta_20^Q)^((Q+1)^2)>=exp(-Q^6 L)
$
since $Q>=K$. When $k=0$ use the columns $t^a s^b h$
with the same rows and the lower bound $eta_8$ for the
diagonal. This proves the jet theorem.

#pagebreak()
= Local valence on a transverse plane

Suppose $norm(H(z_0))<=eta_200$. With the choices above,
the pair $(h,l)$ on the plane has degree $d$ at zero in
the closed bidisk
$
                    abs(t)<=r, quad abs(s)<=sigma .
$
Its norm is at least $eta_177$ on the boundary. Indeed
for $abs(t)>=r/2$ use the annulus bound of page nine,
and on $abs(s)=sigma$ with $abs(t)<=r/2$ use (11) and
(12). Here degree means the real Brouwer degree on the
interior, with complex orientation.

To check the degree choose arbitrarily small generic
constant offsets of the two outputs. The perturbed first
equation still has $k$ roots over each $s$ by Rouché.
The product for the perturbed equations varies continuously
and uniformly on the closed $s$-disk, by the same contour
formulas. On the boundary it stays close enough to give
exactly $d$ zeros inside, with multiplicities, by (12).
Choose offsets making the pair regular at all its zeros,
and the first equation simple in $t$ there. The first
assertion follows by Sard. For the second the zero set
of $partial_t h$ has measure zero since this holomorphic
derivative is not identically zero by $k>=1$ and the
annulus bound. Its image under the pair has measure
zero by local Lipschitz continuity.

At any $s$ where the product vanishes, each contributing
$t$ gives a holomorphic branch by the first equation.
The second equation has simple zero on that branch by
regularity of the pair. All other roots contribute a
nonvanishing holomorphic factor by the local contour
formula. Thus the product order counts the contributing
points exactly, and all contribute degree one. Homotopy
invariance gives the asserted degree.

#pagebreak()
= A simultaneous local statement

Choose the rows $a,b$ once, independently and uniformly.
Independently choose three input frames as above so that
the real unit normals $nu_j$ of the planes are within
$1/100$ of the three coordinate vectors respectively.
For example sample $e$ near the next cyclic axis, and in
its orthogonal plane start the real frame by projecting
the remaining axis and normalizing, then sample $theta$
near that first frame vector. Take sufficiently small
fixed cubes in these constructions. Write
$
                   Pi_(j)(z)=nu_j dot z .
$
For any fixed start as on page twenty-one, with probability
at least $9/10$ all three degree conclusions hold. This
uses the separate success estimates and a union bound,
which allows common output rows. One may formulate success
using rational radii with strict inequalities in the scale
ranges, or use the open condition of a boundary lower
bound and degree between one and $M^48$, so the events
are measurable.

For each successful plane the degree in its bidisk
persists under translations by $tau nu_j$ with
$abs(tau)<=20 eta_200$ and uniform holomorphic perturbations
of the pair of size at most $10 eta_200$ on the translated
bidisks. This follows from the boundary lower bound and
first derivative control on page four. We obtain two conclusions.

+ A zero exists within $3 eta_3$ of the center after
  perturbation on the untranslated plane.
+ On each level of $Pi_j$ the perturbed pair has at most
  $M^48$ zeros inside $B(z_0,10 eta_200)$ at which its
  restriction to that level is regular. Indeed every
  such root is in the interior of the relevant translated
  bidisk. Each contributes one to the degree, and a further
  small generic constant perturbation keeps these roots
  and makes all contributions positive.

These assertions can be used separately at different
scales with the same random rows and frames.

#pagebreak()
= Charging disjoint balls to a curve

We explain the curve estimates used below. Let $Y$ be a
smooth complex curve relatively closed in an open part of
$CC^3$. For each $Pi_j$ assume fibers in a ball of radius
$s$ in that part have at most $V$ points where projection
on $Y$ has nonzero derivative. Then
$
                    "area"(Y ∩ B)<=C V s^2 .
$
Indeed the sum of the squared projection lengths of a
complex unit tangent is bounded below by a positive
constant, since the real normals are within $1/100$ of
a real orthonormal basis. Each square is the area Jacobian
of the projection along the curve. Integrate by change of
variables on countably many disjoint pieces in injective
coordinate charts.

Conversely if $Y$ passes within $s/200$ of the center and
the closed ball is in the open part then
$
                    "area"(Y ∩ B)>=c s^2 .
$
For a point $p$ of passage integrate on the curve in
$B(p,t)$ for regular radii $s/3<t<s/2$. With the induced
metric the Laplacian of $norm(z-p)^2$ equals four and
that of $log norm(z-p)$ is at least $2pi delta_p$, by
complex differentiation in conformal coordinates.
On the boundary the outward normal derivative of the
first function equals $2t^2$ times that of the second.
The divergence theorem gives area at least $pi t^2$.

For centers in $RR^3+i c_0$ with fixed $c_0 in RR^3$
we may instead charge to
$
          mu=Delta_Y sum_j abs(im Pi_(j)(z-i c_0)).
$
Pages three to five of #pack, translated by $i c_0$, give
the same statements with $s$ in place of $s^2$. That
proof counts projections onto real intervals, so it uses
only valence at noncritical points. The frame inequality
there follows from the stated closeness of the normals.

#pagebreak()
= Packing above a fixed small scale

Let $p=2$ for unrestricted complex centers and $p=1$
for centers on the specified real translate. We work with
a finite family as in (2). Enlarge $C_0$ to make the
bounds of page four hold on $B(z_0,2R)$. At each center
$z$ we can use page twenty-two with parameter
$
            L_r=C_1 L+log(1/r), quad r=r_z ,
$
taking $C_1$ sufficiently large. Indeed the new start
satisfies (1) with $L_r$ by the bounds on this ball, and
(2) is the new smallness requirement. Write
$eta_(j)(l)=exp(-M^j l)$ when varying the parameter.
The three bidisks lie inside $B(z,r/200)$ and inside the
original holomorphic chart. All constants can be chosen
so the local branches agree with the original ones there.

Put
$
             r_0=eta_(200)(L_(R/8))>=eta_(205)(L).
$
First consider families with all $r>=r_0$. Then
$eta_(200)(L_r)>=eta_(407)(L)$. Truncate $H$ about $z_0$
after degree $M^410$ on $B(z_0,3R/4)$. The uniform error
is at most $eta_(408)(L)$ by Cauchy and a geometric series.
Choose common rows and frames successful on at least
half the weight $sum r^p$, by expectation. Project the
polynomial to the two rows and perturb the outputs by
arbitrarily small generic constants. We have a smooth
curve by Sard, and by page twenty-two it meets every
successful ball within $r/200$ of center.

The global valence for each projection is at most $M^820$
by plane Bézout. We need only simple intersections, which
persist under a generic perturbation even if there are
common factors. Charge the disjoint balls to this curve,
using the upper measure estimate on $B(z_0,R/2)$.
This gives
$
                  sum_z r_z^p<=C M^820 R^p . quad (13)
$

#pagebreak()
= Paying for all smaller scales

From the remaining centers with $r_z<r_0$ choose a maximal
subfamily with disjoint open balls of radius $r_0$. They
satisfy (2) for the enlarged radii. By (13) their number
is at most
$
                  C M^820 (R/r_0)^p .
$
Group all remaining centers with one of these representatives
at distance at most $2r_0$.

For one group choose common rows and frames successful
at its representative with scale $R/8$ and at a subfamily
of the original balls carrying at least half of that
group's weight. Indeed (2) holds at the representative
at the larger scale. The probability of simultaneous
success at that scale and at any one of the group balls
at its own scale is at least $4/5$ by the union bound.
Take expectations of the weight counted only when both
succeed.

Project the original $H$ to those rows and apply generic
constant offsets sufficiently small for all the selected
balls, including the representative at the larger scale.
This is possible by finiteness. By Sard this gives a smooth
curve on the open chart. It meets all selected small balls
to the required accuracy. Moreover every projection has
valence at noncritical points at most $M^48$ on the ball
of radius $10r_0$ about the representative, by the
larger-scale assertion of page twenty-two. Indeed at each
such point the pair restricted to the fiber has full rank.

All balls in the group lie in the concentric ball of
radius $4r_0$. Thus the measure estimates give weight at
most $C M^48 r_0^p$ for the entire group. Multiply by
the representative count and add (13). This proves (3)
and (4), increasing $A$ once to absorb constants. For
infinite families apply the result to finite subfamilies.

#pagebreak()
= Consequences and remaining questions

For a fixed complex branch, the jet theorem prevents
an open piece of complex surface on which the equations
all vanish. For example at a smooth point of such a surface
the quotient of any transverse two-variable Taylor algebra
of order $Q$ by the equations has dimension at least $Q+1$.
Indeed their restrictions are multiples of a local defining
function vanishing at the point. This contradicts the
matrix estimate for large $Q$. The packing bounds control
sets with very small residual as well, independently of
singularities and of any separation among their points.

For #prof one can take $H$ here to be the list on the
strong labels, using the strongest site as the mark.
At any *complex* start with bounded inverse strong
denominators in the sense of (1), the estimate supplies
a minor for every $Q>=K$, even if some of the other strong
strengths have no lower bound. For a finite list of frame
choices, take the maximum of this minor over rotations.
It is polynomial in the frame entries of degree at most
$Q binom(Q+2,2)$ by Taylor substitution. The angle net
on page thirty-two of #prof therefore retains half its
maximum with only polynomially many frames. This step
does not require a new real start or any control of the
first derivative of the strong equations.

Several costs remain. The estimates use one branch
at a time. They control projections of a nearby curve
defined by *two* scalar equations in very small charts.
They do not control how often the other equations vanish
along it, nor the number of sheets or charts that occur
in continuation. Even (4) allows many isolated points
in an arbitrarily small cluster. Near a weak denominator
zero its term can also be large despite the small strength,
so small residual for the strong list requires a separate
argument. These issues prevent a polynomial count of
physical equilibria by the estimates given here alone.

#pagebreak()
= Appendix. A few large charges

We record a variant for the weighted stages of the
#link("maxwell-weighted-jets.typ")[weighted jet method].
Keep the assumptions on the sites with parameter $L$
but require the four-column bound on *all* quadruples,
including those without the mark. Assume for some
$1<=k<=m$ that
$
   exp(-L)<=abs(q_1), quad max_i abs(q_i)<=exp(L), \
   abs(q_i)<=exp(-C(k+1)L) quad (i>k)
$
with $C$ a sufficiently large absolute constant. Let
$H_0>=L$ and replace (1) by
$
          norm(z_0)<=exp(L), quad
             min_i abs(G_(i)(z_0))>=exp(-H_0).
$
Then the jet theorem, the local valence assertion of
page twenty-two and (2) through (4) hold with
$
                    M=A(k+5)
$
and $H_0$ replacing $L$ in all the analytic estimates
and chart scales. In particular the minor costs at most
$Q^6 H_0$ in the negative logarithm. The lower bound on
the depth of the small strengths still uses $L$ alone.
We use the six equations even at nonreal points and on
arbitrary strong signs. An independent set of small
strengths outside this list does not enter these estimates.

Only (7) needs a new proof. In that argument use
$z in B(z_0,exp(-C' H_0))$ with $C'$ sufficiently large.
All chart bounds hold with $H_0$ as parameter. The
inequality $m<=exp(C' L)$ still follows from site
separation. The projected class bound and (6) only
use the upper bounds on $norm(z)$ and $abs(G_i)$, so
hold with $L$ as before.

#pagebreak()
= Large slopes cost nothing extra

Retain $1,...,k$ and any other labels with
$abs(G_i)<exp(-C_6 L)$ for a sufficiently large absolute
$C_6$. There are at most three additional labels, by the
null projection bound on page five applied to $Y$ and
all quadruples. Set $h=k+3$.

First use the resolvent proof just on the retained labels,
with $2h$ terms. Normalize the denominator product as
$
                 product_(i " retained")
                  frac((w-c_i)^2,max(1,abs(c_i))^2).
$
This product has coefficient sum at most $4^h$ and modulus
at least $exp(-C' h L)$ on the contour of page seven.
Indeed for $abs(c_i)>=2$ each factor has modulus at least
a quarter, and the other factors have the original
separation bound with only a constant loss. Thus the
polynomial part argument is unchanged. The lower bound
$abs(l_1)>=exp(-L)$ and (6) hold regardless of the sizes
of the other retained coefficients. We obtain a Taylor
coefficient of the retained sum through order $2h-1$
of norm at least $exp(-C_7 h L)$ on each unit null line.

For each omitted term both the reciprocal distance factor
and the slope have size at most $exp(C' L)$ by construction.
Thus the total omitted contribution through these orders
is at most
$
              exp(C_8 h L) max_(i " omitted") abs(q_i) ,
$
by the series on page seven, interpreted as zero if none
are omitted. This proves (7) with $h$ replacing $m$ after
choosing the small strength threshold with $C$ sufficiently
large compared to $C_7,C_8$. Now use pages nine through
twenty-five with $h$ in the role of $m$, renaming their
local root count. Nothing there uses the number of terms
after (7), only the analytic bounds and the equations.
