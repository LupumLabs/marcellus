#set document(title: "Cutting the Coulomb critical curve by potential")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.6pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let cut = link("maxwell-scalar-patch.typ")[potential patch]
#let orth = link("maxwell-orthant.typ")[orthant estimate]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let split = link("maxwell-splitting.typ")[local splitting argument]
#let kps = link("https://arxiv.org/pdf/math/9911094#page=12")[affine Bézout]
#let fin = link("https://stacks.math.columbia.edu/tag/02NV")[generic finiteness]
#let grad = math.nabla
#let re = math.op("Re")
#let im = math.op("Im")
#let card = math.op("card")
#let av = math.op("Avg")
#let ii = math.upright("i")

= Cutting the critical curve by potential

Take $n$ sites $p_i$ on the unit sphere in three dimensions
with separation at least $c/sqrt(n)$, for fixed $c>0$.
Use nonzero signed real strengths $abs(q_i)<=1$. At points
away from the sites put
$
 V(x)=sum_i frac(q_i,norm(x-p_i)), quad
 F(x)=sum_i frac(q_(i)(x-p_i),norm(x-p_i)^3).
$

*Theorem.* The number of isolated zeros of $F$ with
$abs(V)>=c n$ is at most
$
           exp(O_(c)(frac(n (log log n)^2,log n))) .               quad (1)
$
In particular this holds for *all* isolated equilibria of
positive charges of sum at least $2 c n$. Indeed they lie
in the convex hull by the field equation.

Arbitrarily many sites can be on the same circle.
There are no restrictions on approximate circles or on
the smallest strength. Even near a pole of an extremely
weak charge the count uses the same bound.

The proof uses a complex curve containing the physical
points and cuts it at regular values of the potential.
We estimate a sum on the cut by changing the signs of
the radicals. On the curve we have a differential identity
which bounds the cost of returning to the physical roots.
This step uses a logarithmic derivative on a finite cover.

The argument is on paper. It gives a subexponential bound,
leaving the polynomial question open. At unrestricted sites
and strengths the #orth gives
$O(2^n n^(5/2)(1+log n))$.

#pagebreak()
= A larger class and quantitative bounds

Here and below logarithms are natural. Assume the sites
are in the unit ball, and take $B>=max(4,log n)$. Require

+ separation at least $delta=frac(n^(-5/8),B)$,
+ at most $B(1+n t^2)$ sites in every real ball of radius
  $t>0$,
+ noncollinear triples, each of circumradius at most $B$.

Use $abs(q_i)<=1$ as before. Set $beta=(log B)/(log n)$.
There are absolute $C$ and $beta_0>0$ such that for
$beta<=beta_0$ the count of isolated equilibria with
$abs(V)>=n/B$ is bounded by
$
                exp(C n beta log(e/beta)).                    quad (2)
$
This is subexponential for $B=n^(o(1))$. It also gives
a strict saving over base two for $B=n^epsilon$ with
a sufficiently small fixed $epsilon>0$.

On the sphere the circumradius condition is automatic
with radius at most one. Separation as on page one gives
the ball estimate by packing disjoint spherical caps,
since a spherical cap of chord radius $s<=2$ has area
$pi s^2$. This proves (1) from (2), taking $B$ a suitable
constant times $log n$ and treating bounded $n$ separately.
The hypotheses are nonempty for unbounded $n$, for example
by successively choosing points outside the preceding
caps of chord radius $1/sqrt(n)$.

This result and the #cut use the potential in different
ways. The latter allows more general spatial distributions
but imposes a quantitative exclusion at five small complex
squared distances. Here we use the geometry only near
spatial infinity for the complex estimate. At finite
contacts we will impose a cutoff on the potential itself.

#pagebreak()
= Notation and a choice of center

Write $A ≲_B D$ for $A<=B^C D$ with an absolute
constant $C$ which may change. We can take $n$ sufficiently
large and $beta_0$ sufficiently small throughout. Write
$
         cal(E)=exp(O(n beta log(e/beta)))
$
for an upper bound, also with adjustable absolute constant.
This absorbs fixed powers and polynomial factors in $n$.

We give the estimates for $norm(p_i)<=2$, allowing small
perturbations. Choose a real $b$ in the unit ball about
$(10B,0,0)$ so for all pairs
$
   d_(i j) op("dist")(b,L_(i j)) >= c_0 B^(-3)n^(-9/8) .   quad (3)
$
Here $L_(i j)$ is the line through $p_i,p_j$ and
$d_(i j)=norm(p_i-p_j)$. The constant $c_0>0$ is absolute.
Indeed dyadic summation using separation and the ball
bound gives
$
   sum_(i<j) d_(i j)^(-2)
        <= C B n (delta^(-2)+n log (8/delta))
        <= C' B^3 n^(9/4).
$
The volume in the unit ball of a tube of radius $u$ is
$O(u^2)$. Summing the volumes excluded by (3) proves
that we may choose $b$ in a set of positive measure.

Put $ell(x)=frac((x-b) dot (x-b),2)$, using bilinear dot
products and Hermitian norms over $CC$. We use a variable
$f$ and impose
$
                     F(x)= f (x-b) .                         quad (4)
$
The indices of spatial coordinates start at one.

#pagebreak()
= The complex curve

Take complex strengths $a_i!=0$, $abs(a_i)<=2B$. Use
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad x!=b,
 quad V=sum_i frac(a_i,r_i), quad
 F=sum_i frac(a_(i)(x-p_i),r_i^3).
$
A lift in (4) uses a choice of all the $r_i$. Put $v=V/n$.
The exact relation on every curve of these lifts is
$
                        n d v = -f d ell .                    quad (5)
$
It follows by differentiating the radicals with $a$ fixed.

We will only need curve components with $v$ nonconstant.
In particular we need a local fact at each selected
regular physical root $x$. There the spatial derivative
$J=D F(x)$ is invertible and the positive radicals have
analytic continuations. In (4) we can solve for $x$ as
a function of $f$ by the implicit function theorem. Then
$
        frac(d ell,d f) (0)=(x-b)^top J^(-1) (x-b).
$
For any finite list of such points we choose $b$ with
all these numbers nonzero. Indeed $J$ is real symmetric
at a physical lift, so each excluded quadric has measure
zero. These conditions, including $x!=b$, persist on
small perturbations. Thus the local curve is smooth, $f$
has a simple zero, and (5) shows $v$ is nonconstant.

For each label $j$ define $G=ell-ell(p_j)$. On any
component with $v$ nonconstant, both $G$ and $f G$ are
nonzero as meromorphic functions by (5). We will count
zeros of $f G$, allowing the extra zeros introduced by
$G$. This choice will be useful if $a_j$ is very small.


#pagebreak()
= Generic fibers

First use sites for which the vectors $(1,p_i,norm(p_i)^2)$
span five dimensions. We will take limits back to the
original sites. For the choices of $x,r$ on page four
and fixed $f$, the map from strengths to $(F,V)$ has
rank four. A linear relation on its columns, multiplied
through by $r_i^3$, would give
$
         u dot (x-p_i) + c (x-p_i) dot (x-p_i)=0
                        quad "for all" i .
$
Comparing the coefficients of squared norm and of the
three linear terms gives $c=0$ and $u=0$.

Consequently the incidence with (4) and $v=V/n$, over the
parameters $(a,v)$, is smooth of dimension $n+1$.
Indeed the radical graph has dimension three, $f$
adds one, and solving for the strengths adds $n-3$
when $v$ is an output. Off a proper algebraic exceptional
set in $(a,v)$ the fibers are finite and vary locally
as disjoint holomorphic graphs. For clarity, discard the
closures of the images of nondominant components. On
each dominant component we have #fin by equality of
dimensions. Over a smaller nonempty open set we may use
a separable primitive element for the function field
extension, excluding the discriminant and denominators
and the images of lower-dimensional remainders. This
gives the claimed graphs. Enlarge the exception by all
changes of signs of the $a_i$.

Thus for generic fixed $a$, only finitely many $v$ are
exceptional. On this fiber of $a$ any component with
$v$ nonconstant is a curve. At an ordinary value of
$v$ each point on such a component counts just once,
and no constant component occurs. We allow exceptional
values when working on the curve itself.

#pagebreak()
= Size of the algebraic data

On the open set in use clear denominators in the three
field equations and the equation of $v$. With variables
$(x,f,r,v)$ this gives $n$ quadratics and four equations
of degree at most $3n+2$. By #kps the sum of degrees of
the curve components just selected is at most
$
                         D=2^n dot (3n+2)^4 .                     quad (6)
$
We take projective closures of affine components meeting
the open set. Removing the forbidden divisors does not
add any component. The same bound holds on the number
of points at each ordinary $(a,v)$, using instead the
finite fiber equations.

Use the compact normalizations of the selected curves.
All coordinates extend meromorphically. The sum of
degrees of their maps by $v$ to the projective line is
at most $D$, by counting a general fiber. If one adds
$G$ by its quadratic equation before projecting to the
$(v,G)$ plane, the sum of degrees of the distinct image
curves is at most $2D$. Indeed a generic line in the
plane meets each image away from its exceptions and
pulls back to a hyperplane. Counting intersections on
the graph suffices even for multiple covers. We will
use only the logarithm of this bound for the derivative
estimate.

We now prepare uniform estimates on all solutions of (4).
Only the count of fibers at ordinary parameters will
require the algebraic qualifications above.

#pagebreak()
= A bound at spatial infinity

Set
$
 h=frac(1,norm((1,x,x dot x))), quad y=h x, quad w=h x dot x,
 quad g_i=h r_i^2=w-2p_i dot y +h norm(p_i)^2 .
$
In particular $y dot y=h w$. We claim, for an absolute
large $C$,
$
           abs(v) ≲_B sqrt(h) quad "when" quad h<=B^(-C).
                                                                  quad (7)
$
Write $R_i=sqrt(h) r_i$ and $lambda_i=a_i/R_i^3$.
We need to bound $sum_i abs(a_i/R_i)$ by $B^(O(1)) n$.
If $norm(y)$ is less than a small absolute constant,
$abs(w)$ is close to one and all $abs(g_i)$ are bounded
below. Otherwise the two real vectors $re y, im y$ are
uniformly independent, by $y dot y=h w$.

For $0<s<=1$, let $I_s$ denote the labels with
$abs(g_i)<=s$. If there are at least two take $i,j$
at maximum separation $d$ in $I_s$. For another label
$l in I_s$, put $D_i=norm(p_l-p_i)$, $D_j=norm(p_l-p_j)$,
and $Y=y-frac(h (p_i+p_j),2)$. Subtraction gives
$
 abs(Y dot (p_i-p_j)) &<=s, \
 abs(Y dot (p_l-p_i)) &<= s+frac(h D_i D_j,2) .
$
The latter uses the identity
$(p_l-p_i) dot (p_l-p_j)=norm(p_l)^2-
(p_i+p_j) dot p_l+p_i dot p_j$.

#pagebreak()
= Two small labels suffice at infinity

The altitude from $p_l$ to $L_(i j)$ is at most
$C_1(s+h D_i D_j)$ with absolute $C_1$.
Indeed the unit chord has projection $O(s/d)$ on the
span of $re Y, im Y$ by their uniform independence.
The vector $p_l-p_i$ has projection $O(s+h D_i D_j)$
there and length at most $d$. Taking their cross
product gives the claim. The altitude is also at least
$frac(D_i D_j,2B)$ by the circumradius formula. Absorb the
$h$ term to get
$
                           D_i D_j <= C_2 B s .
$
Thus $I_s$ lies in two balls of radius $sqrt(C_2 B s)$.
For $s_0=c_1 delta^2/B$ with $c_1$ small the set
$I_(s_0)$ has at most two labels. And
$
   card(I_s) ≲_B 1+n s, \
   sum_(i in.not I_(s_0)) abs(g_i)^(-1/2)
       ≲_B n+delta^(-1) ≲_B n, \
   sum_(i in.not I_(s_0)) abs(lambda_i)
       ≲_B delta^(-3)+n delta^(-1) ≲_B n^(15/8).
                                                                  quad (8)
$
These sums follow by dyadic decomposition down to $s_0$.

For the remaining terms (4) gives
$
              sum_i lambda_i (p_i-b) in CC (y-h b) .
$
Each single real column $p_i-b$ has projection of length
bounded below modulo the complex line on the right.
Indeed $p_i-b$ has length at least one, and the real
and imaginary parts of $y-h b$ are uniformly independent.

#pagebreak()
= Two projected columns

For a pair $i,j in I_(s_0)$ the unit chord has scalar
product of modulus $O(s_0/d_(i j)+h B)$ with $y-h b$ by
the previous subtraction. Thus a real unit vector $e$ orthogonal
to this chord has $abs(e dot (y-h b))$ bounded below.
In fact the chord is close to the real normal to the
span of the real and imaginary parts of $y-h b$.
Using the cross product of the two columns gives
$
 abs(det(p_i-b,p_j-b,y-h b))
   &>= c_2 d_(i j) op("dist")(b,L_(i j)) \
   &>= c_3 B^(-3) n^(-9/8).
$
Solve for the remaining one or two coefficients using
(8) and this determinant, or the single-column bound.
All columns have norm $O(B)$ and we obtain
$
            abs(lambda_i) ≲_B n^(15/8+9/8)=n^3 .
$
Now $abs(a_i/R_i)=abs(a_i)^(2/3) abs(lambda_i)^(1/3)$.
This proves (7), including both types of approach to
infinity.

The exponent $5/8$ in the separation was chosen to allow
the last equality in powers of $n$. In the spherical case
of page one there is slack. The geometry used in (7) also
indicates why a cutoff on the potential is advantageous.
We have imposed no upper bound on the number of tiny
$g_i$ at a *bounded* complex position.


#pagebreak()
= The test on a potential band

For real physical zeros with $abs(v)>=1/B$ we have
$norm(x)<=2+B$. Choose a nearest label $j$. At all
others $norm(x-p_i)>=delta/2$ by separation. The ball
bound, summed in dyadic shells down to $delta/2$, gives
$
   sum_(i!=j) norm(x-p_i)^(-1) &≲_B n, \
   sum_(i!=j) norm(x-p_i)^(-2) &≲_B n log n+delta^(-2).
$
If $norm(x-p_j)>=delta$ the omitted term in the potential
costs at most $delta^(-1)$. Otherwise the field equation
bounds its modulus by $delta$ times the second sum.
Fix $R=B^(C_4)$ large enough that all these real zeros
have $abs(v)<R/2$.

Fix $j$, write $m=n-1$, and order the other labels in a
cycle $E$, specified below. Take a large absolute $C_5$
and set
$
 H=product_({i,l} in E) frac(r_i+r_l,2), \
 Y=B^(C_5 n) (x_1-b_1) H (product_(i!=j) r_i) v^(4n).
                                                                  quad (9)
$
On the lifted curve set
$
 X=phi(log abs(Y)), quad W=(1+log abs(Y))_+ .
$
Take a smooth convex nondecreasing $phi$ zero on $(-infinity,0]$
with $(t-1)_+<=phi(t)<=t_+$, for instance by averaging
$(t-s)_+$ with a smooth probability density on $(0,1)$.
At $Y=0$ both tests are zero.

#pagebreak()
= Real capture and complex support

At the real zeros just described $abs(x_1-b_1)>=1$.
The product over the retained labels satisfies
$
                 sum_(i!=j) log^+ frac(1,r_i) <= C n log B .
$
Indeed above scale $1/B$ this costs at most $n log B$.
At smaller scales integrate the bound $B(1+n t^2)$
against $d t/t$ from $delta/2$ to $1/B$. By arithmetic
and geometric means $H>=product_(i!=j)r_i$ on these
positive branches. Hence $X>=n$ by choosing $C_5$ large.
The size of the omitted radius is irrelevant.

We use the complex tests in $abs(v)<=2R$.
On $W>0$ we have
$
 h^(-1) ≲_B 1, quad W<=C n log B, \
 abs(x_1-b_1), abs(r_i) >= exp(-C n log B) quad (i!=j).      quad (10)
$
Indeed the factor in (9) before $v^(4n)$ has modulus at
most $B^(C n) h^(-n)$ since every $abs(r_i)≲h^(-1/2)$.
For small $h$ the factor $v^(4n)$ is bounded by
$B^(C n) h^(2n)$ from (7). Thus $abs(Y)>1/e$ bounds
$h$ away from zero as claimed. Each remaining assertion
follows by bounding the other factors in (9).

For fixed nonzero strengths the support of $X$ in this
band is compact in the affine open locus, including
on the normalizations. In fact the identity
$
          frac(a_j,r_j) = n v-sum_(i!=j) frac(a_i,r_i)        quad (11)
$
also keeps $r_j$ away from zero by (10), and then $f$
is bounded by (4). These compactness statements extend
to strengths locally near the given strengths.

#pagebreak()
= The logarithmic upper bound

We need a bound independent even of $abs(a_j)>0$.
With $G$ from page four we claim, on $W>0$ in the band,
$
                   log^+ abs(f G)<=C n log B .               quad (12)
$
By (10) all field terms except the $j$th have norm bounded
by $exp(C n log B)$. Put $d=x-p_j$. The difference
$G=ell(x)-ell(p_j)$ has modulus $≲_B norm(d)$.

If $abs(r_j)^2>=frac(norm(d)^2,2)$, multiplying the $j$th
term by $G$ bounds its norm by $B^(O(1)) abs(a_j/r_j)$.
This suffices by (11) and (10), dividing the norm of
$G F$ by $norm(x-b)$.

Otherwise decompose $d$ along and orthogonal to the real
direction of $p_j-b$, as $d=z e+u$ with $e$ unit.
Since $abs(z)^2<=abs(r_j)^2+norm(u)^2$, we have
$norm(u)>=frac(norm(d),2)$. Thus
$
 norm(d times (x-b))=norm(d times (p_j-b))
                  >=frac(norm(d),2) .
$
Take the cross product of (4) with $x-b$. The sum of the
other terms after this operation has norm at most
$exp(C n log B)$ by (10). This bounds the $j$th field
term itself up to a factor two. Again (12) follows.

In particular, allowing the extra zeros of $G$ takes
care of the real pole at $p_j$. The second calculation
is needed because the bilinear square can be small
also away from that real pole.

#pagebreak()
= Few choices of signs

Tile the real site box by cubes of side $n^(-1/6)$.
In $E$ take the labels in each cube consecutively.
At most $O(sqrt(n))$ edges go between cubes. At any
lift with $W>0$ for at least one sign choice, (10)
bounds $norm(x)$ by $B^(O(1))$. On an edge in a cube
$
 abs((r_i+r_l)(r_i-r_l))=abs(r_i^2-r_l^2)
                    ≲_B n^(-1/6).
$
Declare one relative sign bad, choosing the smaller
modulus. At that sign the factor in $H$ has modulus
$≲_B n^(-1/12)$. The others have modulus $≲_B 1$.
Thus for $W>0$ the number $k$ of bad choices satisfies
$
              1/e < B^(C n) n^(-k/12),
                  quad k<= C n beta .
$
Here signs change the $a_i$ and $r_i$ together, leaving
$v$ and (4) unchanged.

The total number of signings giving $W>0$ at this lift
is at most $cal(E)$. Indeed there are at most four
vertex assignments per list of edge signs, including
both choices at $j$. The edges between cubes cost
$2^(O(sqrt(n)))$, and for the rest sum the binomial
coefficients through $C n beta$, using
$binom(n,k)<=(frac(e n,k))^k$. Take $beta_0$ small enough.
As $W<=C n log B$, we have on every lift in the band
$
                        av_"signs" W <= 2^(-n) cal(E).        quad (13)
$

#pagebreak()
= A small trace at every ordinary level

At an ordinary parameter $(a,v)$ with $abs(v)<=2R$ put
$S(a,v)=sum W$ over all the lifts in (4) at this prescribed
$v$. By (6), (13) and the simultaneous sign bijection,
$
                      av_sigma S(sigma a,v)<=cal(E) .
$
The exception on page five is invariant under these sign
changes. Off that exception $S$ is continuous and separately
subharmonic in the strengths, since $Y$ is holomorphic
on each local graph.

Apply the #ann, equation (12), successively on
$1/B<=abs(z_i)<=B$ with $a_i=q_i z_i$. In detail, the mean
over the first $l$ signs at arbitrary allowed $z_1,...,z_l$
and all remaining $z_i=1$ is bounded by
$
                   (1+frac(4,B+1))^(n-l) cal(E)
$
at ordinary parameters. The case $l=n$ was just proved.
At the induction step vary $z_l$ from the ordinary point
with $z_l=1$. Only finitely many points are exceptional
on this line. The mean over the first $l-1$ signs is
nonnegative and subharmonic away from them. Its two-sign
mean has the preceding bound, so the cited comparison
applies at one. The annuli stay inside the strength
range used above.

Since $B>=log n$, at the original strengths and every
ordinary potential level we get
$
                          S(q,v)<=cal(E).                    quad (14)
$
In particular this bounds the number of lifts there on
which $X>0$, since then $W>=1$. This last implication
explains the offset in $W$.


#pagebreak()
= Controlling the other logarithm

Work at generic fixed real $q$ on the compact normalized
curves with $v$ nonconstant. By (5), where $v$ is a local
coordinate and $G!=0$,
$
              log^- abs(f G)
                 = log^+ abs(frac(1,n) frac(d log G,d v)).   quad (15)
$
Here $log^- t=max(0,-log t)$. We claim there is a finite set
$A subset CC$ of size $exp(O(n))$ such that at ordinary
$v in.not A$, on all these branches,
$
       log^- abs(f G) <= C n+log^+ frac(1,op("dist")(v,A)).   quad (16)
$

To prove this use a squarefree equation $P(v,G)=0$ for
the union of plane image curves on page six. Its total
degree is at most $2D$. There are no vertical components
and $G$ is nonconstant on each. Include in $A$ the zeros
in $v$ of the leading and constant coefficients in $G$
and of the discriminant in $G$. None vanishes identically.
This costs $O(D^2)$ values by the determinant formula for
the resultant. Include zero too.

In any open disk missing $A$ there are single-valued
holomorphic branches of $G$ without zeros or poles, by
the simple-root theorem and continuation. Each takes
each value at most $2D$ times by the polynomial equation,
since no horizontal line is a component. This argument
concerns a branch in the plane and needs no degree-one
assumption on the map from the original curve.
The elementary estimate on the next page applied in a
disk of radius $frac(op("dist")(v,A),2)$ proves (16).

#pagebreak()
= A disk estimate

Suppose $G$ is holomorphic and never zero on a disk of
radius $r$ about zero, and takes each value at most $d$
times. Then
$
                   abs(frac(G'(0),G(0)))<= frac(C d,r) .
$
Take a holomorphic logarithm $L$. Choose $z$ maximizing
$(r/2-abs(z))abs(L'(z))$ in the closed half disk. Put
$rho=r/2-abs(z)$ and $a=abs(L'(z))$. Then
$rho a>=frac(r abs(L'(0)),2)$, and $abs(L')<=2a$ within
$rho/2$ of $z$. The case $a=0$ is trivial.

By the power series bound for $L'$ in this latter disk,
$abs(L'(w)-L'(z))<=a/2$ when $abs(w-z)<=rho/16$.
Compare $L$ to its linear part on that circle. Rouché's
theorem gives a disk about $L(z)$ of radius $frac(a rho,32)$
in the image. If that radius exceeds $2 pi d$, there are
at least $d+1$ distinct points in the disk with the
same exponential. This contradicts the hypothesis.

== Integrating the bound

Write $J(v)$ for the right side of (16). With $d A_v$
planar area in the $v$ variable,
$
                integral_(abs(v)<=2R) J(v)^2 d A_v
                        <= B^(O(1)) n^2 .                    quad (17)
$
Indeed for the second term to exceed $t>0$, the area is
at most $min(4 pi R^2,pi card(A) exp(-2t))$. Integrate
the distribution with weight $2t$, splitting at $C_6 n$
for a sufficiently large absolute $C_6$. This bound
is independent of the separation of the bad values.

#pagebreak()
= Cutoffs and energy on the curves

Integrate on the disjoint union of the compact
normalizations under consideration. Use any smooth
conformal metric with area $d A$, gradient $grad$ and
Laplacian $Delta$ with the plane sign $partial_1^2+partial_2^2$.
Write $d mu=v^* d A_v$ for the pulled-back plane area.
Let $chi$ be a smooth cutoff equal to one for $abs(v)<=R$,
zero for $abs(v)>=3R/2$, valued in $[0,1]$.
Let $psi$ be another such cutoff equal to one through
$3R/2$ and zero by $2R$. Use fixed radial profiles scaled
by $R$. We use the same notation for their pullbacks.
Thus
$
  (abs(Delta chi)+abs(Delta psi)+norm(grad chi)^2) d A
                            <= C d mu
$
on the band by conformality. Expressions supported in
these charts are integrated by zero elsewhere.

Equations (10), (12), (14), (16) and (17) show that
$
 integral_({abs(v)<=2R, X>0})
     (1+X^2+abs(log abs(f G))^2) d mu <= cal(E).              quad (18)
$
Indeed one sums over each ordinary fiber with $X>0$
before integrating in the plane, and $B<=n$.
Branch points and the finitely many exceptional levels
have measure zero. No inverse Jacobian enters this sum.

The function $X$ is smooth and subharmonic in this band.
It is identically zero near the ends outside the affine
open set by (10) and (11). Integrating by parts gives
$
 integral psi Delta X d A &= integral X Delta psi d A <= cal(E), \
 integral psi norm(grad X)^2 d A
   &<= frac(1,2) integral X^2 Delta psi d A <= cal(E) .       quad (19)
$
The inequality uses $X Delta X>=0$ in $Delta(X^2)$.

#pagebreak()
= Returning to the zeros

Apply the distributional identity for $Delta log abs(f G)$
on the compact curves. The test $chi X$ vanishes near every
pole of $f G$. Thus
$
 2pi sum_(f G=0) "mult" dot chi X
 &= integral log abs(f G) (chi Delta X + X Delta chi) d A \
 &quad + 2 integral log abs(f G)
                     grad chi dot grad X d A .                 quad (20)
$
Here $"mult"$ denotes the order of a zero. The identity
follows locally by factoring a meromorphic function as
a power of the coordinate times a holomorphic unit and
using $Delta log abs(z)=2 pi delta_0$.

For the $chi Delta X$ term we need only (12), since the
measure is nonnegative. Its mass is bounded by (19).
The $X Delta chi$ term has absolute value at most
$cal(E)$ by (18) and the bound on the cutoff derivative.
The last integral has absolute value at most
$
 2 (integral psi norm(grad X)^2 d A)^(1/2)
   (integral_(X>0) abs(log abs(f G))^2
                           norm(grad chi)^2 d A)^(1/2)
             <= cal(E)
$
by (18) and (19), since $grad X=0$ wherever $X=0$.

Consequently the sum on the left of (20) is at most
$cal(E)$. By real capture, each selected physical root
with nearest label $j$ contributes at least $n$.
Summing over the $n$ choices of $j$ proves (2) for the
regular roots retained in the generic construction.
At a distance tie one choice suffices.


#pagebreak()
= Removing genericity

Start with a finite set of isolated equilibria as in
(2). Choose disjoint small open balls about them missing
all poles. Require $abs(V)>frac(n,2 B)$ throughout the balls,
also for sufficiently close data. By the #split we can
retain at least the given number of regular equilibria
in their union by arbitrarily small motion of one site.
Indeed the local two-hit property at each chosen root,
with a common generic direction and magnitude, gives
twice the desired count over the two signs of the motion.
One sign suffices. This use of the checked
#link(pm+"Splitting/Selection.lean")[selection argument]
works even when other equilibria have not been selected.

Perturb the sites further to achieve the five-dimensional
span on page five. It is a nonempty Zariski open condition
for $n>=5$, as witnessed by a tetrahedron and a point off
its circumsphere. The selected regular equilibria persist
by the implicit function theorem. Now choose $b$ as on pages
three and four. Finally make an arbitrarily small change to
generic *real* strengths with $0<abs(q_i)<=1$. The excluded
algebraic set is proper over $CC$, so it cannot contain a
real open box. We keep the selected regular equilibria and
the nonvanishing condition on the derivative of $ell$.

The geometry and heights in the proof can use $4 B$ in
place of $B$. In fact separation and the circumradii are
continuous here, and if sites move by at most $u$, use
the initial ball estimate with radius $t+u$, taking
$n u^2<=1$. Enlarging $B$ this way changes the exponent
of (2) by at most an absolute factor. Take the original
$beta_0$ correspondingly smaller. We conclude (2) for every
finite selection, hence for the entire count.

#pagebreak()
= What matters at infinity?

The force equation for the estimate (7) is only the
two transverse equations in (4). In particular the
argument would still work in the following situation.
Retain the ball, height and separation conditions
but replace the circumradius condition by this one.

For some fixed $A>=1$ and every complex frame of page
seven with $h<=B^(-A)$, require
$
   card(I_s)<=B^A (1+n s) quad (0<s<=1), quad
   card(I_(delta^2/B^A))<=2 .                                quad (21)
$
Require the same for all sites in a sufficiently small
open neighborhood of the given ones. One can instead
assume strict reserves in the thresholds, by uniform
continuity of the finitely many normalized forms.
Constants can now depend on $A$.

Indeed (21) gives (8) from the indicated lower cutoff.
Increase $A$ to make the two projected columns independent
as on page nine. The rest is unchanged. The circumradius
hypothesis provides (21) by two-ball localization. It
also holds, for instance, on any fixed smooth closed
uniformly convex surface with the stipulated population
and spacing estimates. To see the circumradius bound
in this example, compactness and positive curvature
give $abs(nu_i dot (p_j-p_i))>=c d_(i j)^2$ for the unit
supporting normal $nu_i$, with common sign. At the
vertex of the largest angle of a triangle the two unit
chords have sum of length at least $c$ times the sum of
the adjacent side lengths by this normal. Since that
angle is at least $pi/3$, its sine is at least half that
length. Apply the sine formula.

The proof needs the lower potential cutoff for capture
in (9). Neither (21) without geometric control nor a count
near the zero level for arbitrary signed strengths follows
from this argument.
