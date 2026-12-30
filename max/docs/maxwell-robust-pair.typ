#set document(title: "A robust count after choosing two Coulomb strengths")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let pair = link("maxwell-two-strengths.typ")[two-strength estimate]
#let lin = link("maxwell-linear-precision.typ")[linear precision estimate]
#let co = link("maxwell-conditioning.typ")[box and shell cover]
#let ma = link("maxwell-moving-arrays.typ")[real curve estimate]
#let sl = link("maxwell-strength-lines.typ")[projection argument]
#let dist = math.op("dist")
#let vol = math.op("vol")
#let ii = math.upright("i")
#let pr = math.op("Pr")
#let dd = math.upright("d")
#let dom = math.cal("D")

= A robust count after two choices

Fix $n>=3$ sites $p_i$ in the unit ball of $RR^3$,
with pair distances at least $e^(-L)$, $L>=log(n+2)$.
Choose sites 1 and 2 and denote their line by $l$.
Fix real $abs(q_i)<=1$ at the remaining sites. Require
$
             M=max_(i>=3) abs(q_i) dist(p_i,l)>0,
                quad m=min(1,M).
$
In any axis-parallel square of side $e^(-H)$ in
$[-1,1]^2$, $H>=0$, sample $a=(q_1,q_2)$ uniformly.

*Theorem.* For $s>=0$ put $B=L+H+s$. With probability
at least $1-e^(-s)$ the following holds *simultaneously*
for every real array $p',q'$ satisfying
$
   norm((q'_1,q'_2)-a) &<= e^(-C B), \
   max_i norm(p'_i-p_i) + max_(i>=3) abs(q'_i-q_i)
                       &<= m e^(-C n B).                     quad (1)
$
The number of all real zeros, off the new sites, of
$
                   sum_i q'_i frac(x-p'_i,norm(x-p'_i)^3)
$
is at most
$
                  n^C min(B^3,B+log(1/m)).                    quad (2)
$
Here and throughout, sufficiently large constants $C$
are absolute. The result includes finiteness. It allows
zero strengths, both signs and singular equilibria.

For example if spacing, $m$ and the sampling side have
inverse polynomial lower bounds, the two sampled strengths can be rounded
to polynomial precision. Every other entry can still be
changed by $exp(-C n log n)$, even after rounding, with
a polynomial count outside polynomially small probability.

#pagebreak()
= Why an interval on a fiber matters

The #pair gives a bound in the unperturbed square,
without the condition on $M$. Its use of an integral of
the count does not give uniformity under the changes (1).
We give a separate paper proof of (2).

Off $l$, solve two equations for $a$ to obtain a map
$A$ from space to the plane. One equation $g=0$ remains.
At every point some derivative of $g$ through order
$2n$ is appreciable after a common normalization by $M$.
It need not be a derivative along the fiber of $A$.

+ A quantitative Sard estimate puts the relevant
  real fibers in regular coordinates on a scale
  $e^(-C B)$.
+ The small sublevel of $g$ has small volume. Thus
  on most fibers it cannot contain even a short
  interval in any coordinate projection. A polynomial
  description of a larger bad set makes this true even
  with the first line of (1).
+ This supplies two barriers to each component of
  small field on the fiber. A one-variable complex
  count bounds the number of equilibria between
  them, and a real component bound pays for the
  different intervals.

This argument does not require a uniform least singular
value bound at the equilibria. The use of a small
sublevel *in three dimensions* avoids proving a
derivative bound on each prescribed fiber, which remains
a separate problem.

We prove the estimate at fixed $s$. Events are measurable
by real quantifiers, or by the explicit exclusions below.
Making a sufficiently large constant larger is always
allowed, with the subsequent scales chosen afterward.

#pagebreak()
= The ordinary region

Translate and rotate so $p_1=0$, $p_2=d e_1$ with
$d>=e^(-L)$. Use $r_i=norm(x-p_i)$ and write $F$ for
the original field. We record a robust form of pages
three through five of the #pair. Outside probability
$e^(-s)/3$ there are deterministic cutoffs
$
            R=e^(C_1 B), quad rho=1/R,
                     quad eta=e^(-C_2 B)
$
such that the following holds for every change of all
entries by at most $e^(-C_3 B)$, for $C_3$ large.

+ Every equilibrium has $norm(x)<R$.
+ At any equilibrium outside
  $
     dom_0={norm(x)<=R, min_i r_i>=rho, dist(x,l)>=eta}
  $
  the new field satisfies
  $
         sigma_min (D F')>=e^(-C B) sum_i
                             frac(abs(q'_i),norm(x-p'_i)^3).    quad (3)
  $

Here $F'$ denotes the changed field. To verify the
slack, impose the total-strength and omitted-site
force bounds of page three there with failure probability
$e^(-s)/6$. They persist with half the lower bounds,
since at the sites all denominators in these tests have
inverse at most $e^(C L)$. The exterior estimate is
unchanged after increasing $C_1$. In $r_i<=rho$ we have
$norm(x-p'_i)<=2rho$. The same dominant derivative proof
gives (3), since the other terms and derivatives there
have bounds $e^(C L)$ and the omitted force still has
modulus at least $e^(-C B)$, with exponent chosen
before $C_1$.

#pagebreak()
= Slack on the axis

In the remaining range use the original line and the
original arrays for the grid. In $norm(x)<=2R$,
$r_i>=rho/2$, take $K=e^(C B)$ bounding the first two
spatial derivatives, the inverse-cube sum and the first
parameter derivatives of the field and its Jacobian,
also on the small perturbations. Increase $K$ for the
joint density bound on page four of the #pair.
At each grid point, except on an event of probability
$C K^(5/3) tau^(4/3)$, we cannot have both
$
         abs(F_1)<=2 tau, quad sigma_min (D F)<=2 tau .
$
This uses the cubic with leading coefficient $-2$
in $q_1/r_1^3+q_2/r_2^3$. With $tau=e^(-C' B)$ choose
$eta<=tau/(10 K)$ of comparable size. The union bound
over a grid of this spacing costs at most $e^(-s)/6$
for large $C'$. Allow the parameter changes to cost
at most $tau/2$ in the two tests by choosing $C_3$
last. Then any new zero within $eta$ of the old line
has least singular value at least $tau$ in the remaining
range, by comparison with a grid point within $2eta$.
This proves the assertions on page three.

By the #lin, (3) costs at most $n^C B$ points in all.
For later use enlarge $dom_0$ to $dom_j$ by multiplying
the upper radius by $2^j$ and dividing both lower bounds
by $2^j$, for $j=1,2,3$. All distances here and in
defining those sets use the original data.

#pagebreak()
= The two maps

On $dom_3$ use the three by two matrix $P$ of columns
$(x-p_i)/r_i^3$ for $i=1,2$. Let $F^*$ omit both.
Set
$
       A=-(P^t P)^(-1) P^t F^*, quad
       g=frac(((x-p_1) times (x-p_2)) dot F^*,d M).
$
Then $F=0$ precisely when $A=a$ and $g=0$.
Writing $c_i=q_i (e_1 times p_i)/M$ in these coordinates,
$
           g=sum_(i>=3) frac(c_i dot x,r_i^3), quad
                      max_(i>=3) norm(c_i)=1 .                quad (4)
$
For the primed maps use the primed columns, sites and
exterior strengths, retaining the original divisor
$d M$. Use $a'=(q'_1,q'_2)$. The same equivalence holds.

A bound $K=e^(C_4 B)$ suffices for both sets of maps
and their spatial derivatives through order three on
$dom_3$. They have holomorphic extensions bounded by $K$
on complex balls of radius $1/K$ there. Indeed the raw
cross product has norm at least $d eta/8$ originally
and $d eta/16$ after (1). The real distances have
corresponding upper and lower bounds, and
the squared distances extend as bilinear polynomials.
Use the positive branches locally. The coefficients in
(4) are bounded and the changes in the numerator
coefficients divided by $d M$ are at most $e^(C L)/M$
times the size of the changes outside $a$. This argument
also bounds the changes in $A,g$ and their first derivatives
by $K/m$ times that size. Increase $C_4$ if needed.
All these facts assume the second line of (1) with a
sufficiently large constant.

#pagebreak()
= A quantitative Sard estimate

Let $0<delta<1$ be small compared with a fixed inverse
power of $K$. The planar area of the set of $a$ with
$
  norm(A(x)-a)<=delta, quad sigma_2 (D A(x))<=delta
             quad "at some " x in dom_2                       quad (5)
$
is at most $K^C delta^(1/6)$. Here $sigma_2$ is the
smaller singular value. Enlarge $K$ to dominate the
spatial radii and inverse clearances, so the cubes used
below stay in $dom_3$ when they meet $dom_2$.

Where $norm(D A)<=delta^(1/6)$ use cubes of side
$delta^(1/6)$. The image of each meeting this part,
thickened by $delta$, has diameter $O(K delta^(1/3))$
by Taylor's formula. There are $O(R^3 delta^(-1/2))$
cubes, giving the assertion on this part.

Else use cubes of side $r=delta^(1/3)$. Split the set
in each cube according to the larger gradient row,
say $u=A_1$, and put $v=A_2$. At the indicated points
the projection coefficient
$
        b=frac(nabla v dot nabla u,norm(nabla u)^2)
$
has $abs(b)<=1$ and $norm(nabla v-b nabla u)<=2delta$
by the area of the parallelogram of the rows. For two
such points $x,y$,
$
                  abs(b(x)-b(y)) <= C K r delta^(-1/6)
$
by comparing the two projected gradients, since
$norm(nabla u)>=delta^(1/6)/sqrt(2)$.
We estimate the thickened image by vertical sections.

#pagebreak()
= The gain from both endpoints

In one vertical section, the preimages $x,y$ in the
cube satisfy $abs(u(y)-u(x))<=2delta$. For $f=u,v$
write $h=y-x$. The trapezoidal rule gives
$
 f(y)-f(x)=frac(nabla f(x)+nabla f(y),2) dot h
                             +O(K r^3).
$
For $v$ substitute the two projected gradients, at
cost $O(delta r)$. Using the mean of the two $b$ values
in front of the gradient sum for $u$ costs at most
$
 C abs(b(x)-b(y)) norm(nabla u(x)-nabla u(y)) r
                         <=C K^2 r^3 delta^(-1/6).
$
Thus the section has length at most
$C K^2 delta^(5/6)$, including the thickening. Its
horizontal range is at most $C K r$. Summing over
$O(R^3/r^3)$ cubes and both choices proves the area
bound for (5).

Choose $delta=e^(-C_5 B)$ so that multiplying this
bound by the density $e^(2H)$ costs at most $e^(-s)/3$.
Outside this event, on $dom_2$ we have
$
     norm(A-a)<=delta quad ==> quad sigma_2 (D A)>delta .
$
In particular at every new zero in $dom_0$, for
$norm(a'-a)<=delta/4$ and sufficiently small changes
in the other entries, we have
$
                   sigma_2 (D A')>=delta/2 .                  quad (6)
$
This estimate uses no angular equation.

#pagebreak()
= An ambient derivative of the angular equation

Uniformly on $dom_3$, at least one directional derivative
of $g$ through order $2n$ has modulus at least
$e^(-C n B)$, including order zero. The real unit
directions can be taken from a common list of size $n^C$.

To prove this, put $b_i=(p_i-x)/r_i^2$ for $i>=3$.
They have norms at most $e^(C B)$ and separations at
least $e^(-C B)$ since
$
             norm(b_i-b_j)=norm(p_i-p_j)/(r_i r_j).
$
Take $k$ with $norm(c_k)=1$. There is a unit complex
vector $w$ with $w dot w=0$ such that
$
  lambda_i=2 b_i dot w, quad
  min_(i!=j) abs(lambda_i-lambda_j)>=e^(-C B),
                     quad abs(c_k dot w)>=e^(-C B).
$
An empty pair test is dropped. Indeed take
$w=(u+ii v)/sqrt(2)$ for two orthogonal real unit
vectors in a random frame. The probability that the
projection of a specified unit vector on their plane
has length below $t$ is $O(t^2)$ by spherical cap area.
Use a union bound with $t=c/n$.

Write $alpha_i=frac(c_i dot x,r_i^3)$, $beta_i=frac(c_i dot w,r_i^3)$.
On the null line the summands are
$
       (alpha_i+z beta_i)(1-lambda_i z)^(-3/2).
$
Their Taylor coefficients therefore give the values of a
linear functional on low degree polynomials.

#pagebreak()
= Separating one summand

Let $C_j$ be the coefficient of $z^j$ in
$(1-z)^(-3/2)$. Direct expansion gives
$
 frac(2j+1,C_j) [z^j]g(x+z w) = cal(L)(X^j),
$
where
$
 cal(L)(P)=sum_(i>=3) lr(( alpha_i P(lambda_i)
         +2(alpha_i lambda_i+beta_i) P'(lambda_i))) .
$
Indeed $C_(j-1)/C_j=frac(2j,2j+1)$ for $j>=1$.
Take
$
       R(X)=product_(i>=3, i!=k)
               lr((frac(X-lambda_i,lambda_k-lambda_i)))^2 .
$
Using $R$ and $(X-lambda_k)R$ recovers first
$2(alpha_k lambda_k+beta_k)$ and then $alpha_k$ by
subtraction. Their degrees are below $2n$ and their
coefficient sums and $abs(R'(lambda_k))$ are at most
$e^(C n B)$. Since $abs(beta_k)>=e^(-C B)$, some
Taylor coefficient through that order has modulus
at least $e^(-C n B)$.

For the corresponding homogeneous Taylor polynomial in
the direction, interpolate on a Cartesian grid in
$[-1,1]^3$ of $2n+1$ equally spaced points per axis.
At the complex direction $w$ the sum of absolute
interpolation weights is at most $(C n)^(6n+3)$ by
the Lagrange formula. This costs $e^(C n B)$.
Normalize the nonzero grid directions, at further
cost at most $3^n$. A constant polynomial needs no
direction. This proves the derivative assertion.

#pagebreak()
= Small volume

For any fixed large $J$ one may take $C_6$ sufficiently
large to have, with $T=C_6 n B$,
$
    vol_3 {x in dom_3: abs(g(x))<=e^(-T/2)} <= e^(-J B).       quad (7)
$
Indeed fix a direction on the list and one order
$1<=j<=2n$. On lines parallel to it, cut where the
modulus of the $j$-th derivative crosses the lower
bound $e^(-C n B)$ on page eight. There are $n^C$
intervals per line on which that bound holds.
Isolated points of the line do not matter here.

For clarity, the restriction of the derivative is a
sum of $O(n)$ rational multiples of square roots of
quadratics, with degrees $O(n)$, off poles. Its
levels have polynomially many transverse crossings
by (9) of the #ma in dimension one. This also bounds
the number of open intervals above a threshold, by
moving the threshold slightly upward to regular
values and testing a finite sample of intervals.
One can use half the lower bound as the threshold.
Cuts for the region itself cost only $O(n)$.

On such an interval the length occupied by the
sublevel is at most
$
                 C j (e^(-T/2+C n B))^(1/j),
$
enlarging $C$ in the exponent. For length $a>0$
choose $j+1$ points of the sublevel at mutual distances
at least $a/(4j)$ by successive exclusions. The divided
difference formula and the mean value theorem give the
bound, using the ordered gaps in the denominators.
Order zero cannot contribute. Integrate along the
lines and sum over the list and orders, absorbing
polynomial factors and the projected area $O(R^2)$
by the choice of $C_6$.

#pagebreak()
= A uniform disk on the fiber

At a new zero $x_0 in dom_0$ choose a spatial coordinate
$x_j$ for which
$
                       x mapsto (A'(x),x_j)
$
has Jacobian determinant at least $c delta^2$ in
modulus, by (6) and the sum of squared minors.
There is an absolute $C_7$, chosen *before* $J,C_6$,
such that the following holds, with
$
             U=e^(-C_7 B), quad D=U e^(-10B).
$
In target coordinates $(b,t)$ the map has a holomorphic
inverse $X$ on the complex polydisk of radius $U$
about $(a',x_(0j))$. It maps the real polydisk into
$dom_1$. On the closed half polydisk it is a local
coordinate chart with first derivatives bounded by
$e^(C B)$.

Indeed the inverse derivative at the center has norm
at most $C K^2/delta^2$, by cofactors. On a small
complex ball the second derivatives are bounded by
a power of $K$ by page five. Take a ball of radius
a sufficiently small fixed power of $delta/K$, inside
the holomorphic chart, with the real ball in $dom_1$.
Invert the linear term and iterate the quadratic
remainder by contraction for a smaller target polydisk.
Reality follows from uniqueness. This also gives the
stated derivative bound by the inverse matrix estimate.
The proof works uniformly for every allowed perturbation.

To restrict the remaining equation to this disk we
need a lower bound at some nearby value of $t$. We will
obtain one on *both* sides of $x_(0j)$.

#pagebreak()
= A larger bad set of bounded complexity

Take $J$ large after $C_7$, and $T$ as in (7).
Put $epsilon=e^(-T)$. On $dom_2$ choose piecewise
rational maps $A_0,g_0$ with uniform error at most
$epsilon/10$ for $A,g$. Their graphs need only
$(n B)^C$ polynomial sign tests of degrees at most
$(n B)^C$ in a bounded number of variables, with
Boolean operations and a bounded number of quantifiers.

Indeed group each squared distance into intervals
$[b,2b]$ with dyadic endpoints. There are $O(B)$
scales, and the number of simultaneous choices
needed is polynomial by the sign bound in the
#sl in three variables. Use a fixed tie rule.
Expand powers $plus.minus 3/2$ about interval
midpoints. The relative argument has modulus at
most $1/3$, giving geometrically small errors for
degree $C T$. For $A$ first factor the two column
length denominators out of $P$. The matrix inverse
then uses just rational coordinates, with a
denominator equal to the squared raw cross product.
Thus the costs outside the approximations are at
most $e^(C B)$, also for (4). Increasing the Taylor
degree by an absolute factor suffices.

For each $j=1,2,3$ let $E_j$ consist of all $(b,t)$
for which there is $x in dom_2$ satisfying
$
 x_j=t, quad norm(A_0 (x)-b)<=epsilon,
                       quad abs(g_0 (x))<=epsilon.            quad (8)
$
Let $Z_j$ be the set of $b$ for which the section in
$t$ contains a whole closed interval of length $D$.
This too uses a bounded number of quantified variables.

#pagebreak()
= Thickening in the strength plane

We have
$
                  vol_3 E_j <= K^C e^(-J B).
$
To see this take cubes of side $epsilon$ meeting the
witnesses in (8). They lie in $dom_3$ and throughout
each cube $abs(g)<=e^(-T/2)$, by the Lipschitz bounds
on the original maps. Each cube contributes volume
at most $C K^3 epsilon^3$ to $E_j$, again using the
original map $A$ and the error in value. The disjoint
cube interiors together have volume bounded by (7).
Hence $vol_2 Z_j<=K^C e^(-J B)/D$.

By pages four and five of the #sl, the boundary of
$Z_j$ is contained in the zero set of a nonzero
polynomial of degree at most $(n B)^C$. Indeed use
the product of the nonzero projection tests. This is
the only complexity needed for thickening. By page
ten of the #pair, a neighborhood of this zero set
of radius $r<=e^(-H)$ costs a fraction at most
$
                         (n B)^C r e^H
$
of the sampling square. Thus by choosing $J$ large
enough and then $C_8$ sufficiently large, we can
exclude
$
                 dist(a,Z_j)<=e^(-C_8 B)
                         quad "for any " j
$
at total probability cost at most $e^(-s)/3$.
For points of $Z_j$ itself use its area times $e^(2H)$.
For points outside the set use the boundary estimate.
This order of choices is possible since $K,D$ were
fixed before $J$, and the degree bound is polynomial
after fixing $J,C_6$.

#pagebreak()
= Two barriers and a zero count

Choose the constant in (1) last, so that on $dom_2$
$
  norm(A'-A)+abs(g'-g)<=epsilon/10, quad
  norm(a'-a)<=min(delta/4,e^(-C_8 B)).
$
We use the good events of pages three, seven and
thirteen. Along $x=X(a',t)$ with $abs(t-x_(0j))<=3D$
and $t$ real, every point with $abs(g'(x))<=epsilon/2$
gives $(a',t) in E_j$. Since $a' in.not Z_j$, there
is a value $t_+$ in $[x_(0j)+D,x_(0j)+2D]$ and
$t_-$ in $[x_(0j)-2D,x_(0j)-D]$ where
$
                  abs(g'(X(a',t)))>epsilon/2 .
$
In particular the holomorphic function $g'(X(a',t))$
is nontrivial. On the disk of radius $U/2$ about $t_+$
it has modulus at most $K$. Its zeros in
$abs(t-x_(0j))<=2D$ are in the disk of radius $4D$
about $t_+$. Jensen's formula bounds their total
multiplicity by
$
                     frac(log(2 K/epsilon),log(U/(8 D)))
                               <= C n .                       quad (9)
$

Take a sufficiently large absolute $C_9$ and put
$xi=e^(-C_9 n B)$. The image under $X$ of
$
       norm(b-a')<xi, quad t_-<t<t_+
$
is an open real neighborhood of $x_0$ with compact
closure in $dom_1$. Throughout its boundary either
$norm(A'-a')=xi$ or $abs(g')>epsilon/4$, by the
derivative bounds for $X,g'$. It contains at most
$C n$ equilibria by (9), counting distinct points.

#pagebreak()
= Counting the neighborhoods

Off the new sites put
$
     f'=frac(norm(F'),(min_i norm(x-p'_i))
                   sum_i abs(q'_i)/norm(x-p'_i)^3).
$
The denominator is positive by the total-strength
test. On $dom_2$, by the geometric bounds and
the formulas on page five,
$
       norm(A'-a')+abs(g') <= e^(C B) f'/m .
$
Indeed the two maps applied to $F'$ are the left
inverse of the two field columns, up to sign, and
the indicated normal functional. The denominator
in $f'$ is bounded above by $e^(C B)$.

Thus on each boundary from page fourteen,
$f'>=m exp(-C n B)$ with a common constant.
The #lin bounds the number of components of the
global strict sublevel set containing a zero by
$
                  n^C (B+log(1/m)).
$
Each component meeting a zero in $dom_0$ stays
inside that zero's neighborhood by connectedness.
Thus it contains at most $C n$ zeros. This proves
the second bound in (2), including the zeros from
(3). No disjointness of the constructed neighborhoods
was presumed.

We give a separate bound without the logarithm of
the angular scale. It will use components of the
two normalized tests. Their thresholds no longer
contain $m$, even when the original sites are
almost collinear or the strengths off the line
are very small.

#pagebreak()
= A count uniform in the angular scale

Use the #co for the *new* sites, intersected with
$dom_2$. On each of $O(n)$ charts approximate $A',g'$
to error $xi/10$ by rational functions $A_*,g_*$ of
degree $O(n B)$ with nonvanishing denominators.
The value of $xi$ is as on page fourteen, taken
smaller than $epsilon/10$.

In detail, use ordinary coordinates on the boxes.
On shells take a radius and one of two stereographic
charts, exactly as on page seven of the #pair.
Each new distance is between $0.9$ and $1.1$ times
a scale which is constant or the radius. Taylor
expansion through degree $C n B$ in the squared
distance divided by the squared scale minus one
suffices. The denominators from the powers of
the scales and the stereographic formula divide
one common denominator of degree $O(n B)$. For $A'$
again use the raw cross product in the inverse.
The normalized coefficients of the angular
numerator in $g'$ are bounded by $e^(C B)$ by
the small changes already imposed.

In each chart count the connected components of
$
         norm(A_*-a')<xi/2, quad abs(g_*)<xi/2
$
on the indicated region. The polynomial sign bound
in three variables gives at most $n^C B^3$, since
the chart and $dom_2$ use $O(n)$ further tests of
bounded degree. Every new zero in $dom_0$ is covered.
Any component containing one stays inside its
neighborhood on page fourteen, by the two boundary
tests. Its contribution is again $O(n)$. This
proves (2).

#pagebreak()
= Consequences for weak charges

For illustration, prescribe arbitrary sites with
spacing at least $n^(-A)$ in the unit ball, $A$
fixed. Before choosing the two strengths, fix the
other strengths on any subset, with $abs(q_i)<=1$
and with one satisfying
$
                    abs(q_i) dist(p_i,l)>=n^(-A).
$
Put zero on the remaining labels for now. Sample
the pair in a prescribed square of side $n^(-A)$
in $[-1,1]^2$. For every fixed $b>0$, outside
probability $n^(-b)$ the count is polynomial
simultaneously for *every* assignment of strengths
of modulus at most $exp(-C_(A b) n log n)$
to the remaining labels. The number of these labels
may be proportional to $n$. The new strengths may
depend on both sampled values.

The theorem also holds in this example if the two
numbers are first rounded to a sufficiently fine
inverse polynomial mesh. The exceptional probability
refers to the original draw. The other entries can be
perturbed at the precision in (1). These conclusions
take $s=b log n$ and increase $L$ by a constant
factor if needed.

== Scope

The argument uses that the residual equation (4)
has one coefficient of norm one. It gives a tolerance
proportional to the original angular scale for
changes outside the two sampled strengths.
It does not apply when $M=0$. Nor does it bound
the count on every exceptional pair when $M>0$.
