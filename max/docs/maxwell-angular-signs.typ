#set document(title: "Signed angular kernels in three dimensions")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.70in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ang = link("maxwell-angular.typ")[angular weights]
#let cov = link("maxwell-angular-cover.typ")[linear cover]
#let upper = link("../proofs/Max/Hypotheses/PolyMax/ComplexDegree/Angular/Upper.lean")[Lean list bound]
#let tr = math.op("tr")
#let im = math.op("Im")
#let proj = math.op("proj")
#let loss = math.cal("L")
#let NN = math.cal("N")

= How much weight can all signings take?

Use the real kernel of #ang on $n>=1$ distinct sites in $RR^3$.
Fix a spanning path $pi$ and a center $y$ off the sites. For
vertex signs $sigma_i=plus.minus 1$ the weight at any off-site
point $x$ is
$
 K_(sigma)(x)=product_(a b in pi) frac(1+sigma_a sigma_b c_(a b)(x,y),2),
$
where $c_(a b)$ is the cosine recalled on page three. These weights
are nonnegative and sum to two. What happens if each signing
chooses its own best position?

*Theorem.* With absolute constants,
$
 NN(pi,y)=sum_sigma sup_x K_(sigma)(x)
  ≲ cases(n^2 & "for any prescribed order", n & "for a suitable order"). quad (1)
$
The suitable order depends only on the sites and is the same as
in the #cov. Both powers are sharp. The lower examples for (1)
use unrestricted off-site positions.

*Cover theorem.* For any prescribed order, the whole off-site
region can be partitioned into $O(n^2)$ classes of pairwise
positive loss at most $1/2$, defined by
$
        loss(x,x')=sum_(a b in pi) (1-c_(a b)(x,x'))/2 .
$
This is sharp even for total capture on off-site lists. With
an adapted order the sharp bound is linear by the #cov.

All estimates are uniform over site geometry. The results here
are paper proofs.

#pagebreak()
= A short list of strength signings

For fixed nonzero real strengths $q_i$, let $N(sigma q)$ count
the regular physical equilibria for the indicated signs.
Write $R_y$ for the sum of the kernel over simple real-position
lifts for $q$. Such a lift with signs $sigma$ corresponds to a
regular physical root for $sigma q$, by changing the distance
signs. Therefore
$
 R_y <= sum_sigma (sup_x K_(sigma)(x)) N(sigma q).
$
The coefficients lie in $[0,1]$. Thus $R_y$ is at most the sum
of the largest $ceil(NN(pi,y))$ of these counts, by moving
weight to larger entries. This sharpens the cubic list size
in the #upper. Neither estimate needs a full fiber.

For $n>=4$ on a full simple fiber of degree $D$ for general sites, let
$U_y$ be the sum of the real parts of the kernel at the
nonreal positions. By #ang,
$
        R_y=D/2^(n-1)-U_y .
$
Take $H=n^2$ for a prescribed order and $H=n$ for the order
from the #cov. For every center,
$
        -U_y <= R_y ≲ H max_sigma N(sigma q).
$
Conversely when $N(q)>0$, some physical equilibrium $y$ satisfies
$
        N(q) ≲ H (D/2^(n-1)-U_y).
$
Indeed choose a most populated class of physical roots in the
corresponding cover. Every root in the class contributes at
least $1/2$ at its chosen center since $K_+ >=1-loss$.
No estimate here bounds the grouped nonreal contribution by
a polynomial independently of the real root counts.

#pagebreak()
= Unit directions and quaternions

Write $d_(a)(x)=norm(x-a)$, $d_(a b)=norm(a-b)$, and put
$
 U_(a)(x)=frac(x-a,d_(a)(x)), quad W_(a b)(x)=U_(a)(x) U_(b)(x),
$
using pure Hamilton quaternions for vectors in $RR^3$. Then
$W_(a b)$ is a real unit four-vector and
$
   c_(a b)(x,y)=W_(a b)(x) dot W_(a b)(y). quad (2)
$
Indeed with $A=x-a$, $B=x-b$ one has
$
  A B (A-B) = (norm(B)^2-2 A dot B)A +norm(A)^2 B
            = d_(a b)^2 A - norm(A)^2 (b-a).
$
This follows from $A^2=-norm(A)^2$ and $A B+B A=-2 A dot B$.
Consequently $W_(a b)(x)(b-a)/d_(a b)$ is the direction from
the inverted $b$ to the inverted $x$ after inversion about
$a$. Its scalar product with the corresponding direction for
$y$ defines the cosine. Right multiplication by a unit
quaternion is orthogonal, proving (2).

In particular
$
   4 loss(x,x')=sum_(a b in pi) norm(W_(a b)(x)-W_(a b)(x'))^2.
$
To bound (1), we will also use these directions at nearby
complex arguments. Extend dot products and multiplication
bilinearly, retaining the Hermitian norm for size estimates.
Unit directions use the local analytic square root of the
bilinear squared length, with the positive choice at the
real center. Products still satisfy $W dot W=1$.

#pagebreak()
= One complex neighborhood pays for all signs

We use real cells with parameters in the inner half of
a polydisk of fixed dimension. The directions $W_e$ on the
cell must extend to holomorphic four-vectors on the polydisk
with $W_e dot W_e=1$. Suppose that throughout the polydisk,
relative to the real center values $W_e^0$,
$
              sum_(e in pi) norm(W_e-W_e^0)^2 <= 1/4 . quad (3)
$
The parameters need only give the actual directions at the
real points we wish to cover. Extra independent parameters
are allowed. Within the cell $loss<=1/4$ by the triangle
inequality.

For the complex extension of the weights use
$c_e=W_e dot W_(e)(y)$. Since $W_(e)(y)$ is a real unit vector,
$
 abs(1+c_e)+abs(1-c_e)
 &<= (norm(W_e+W_(e)(y))^2+norm(W_e-W_(e)(y))^2)/2 \
 &= 1+norm(W_e)^2 = 2+2 norm(im W_e)^2 .
$
The inequality bounds the modulus of a bilinear square by
the Hermitian square. Each assignment of edge signs admits
two vertex signings. Thus pointwise
$
   sum_sigma abs(K_(sigma))<=2 product_e (1+norm(im W_e)^2)
                          <=2 exp(1/4).
$
By the Cauchy integral formula over the torus of three quarters
of the radii, the supremum of each modulus on the inner half
is bounded by a constant times its torus average. The constant
depends only on dimension. Summing gives
$
             sum_sigma sup_"cell" K_(sigma) ≲ 1 . quad (4)
$
It suffices to count these cells. Cells can overlap, with any
ties assigned to obtain a partition. In the estimates below a
sufficiently small absolute mesh constant ensures (3) even
after enlarging to the required polydisk.

#pagebreak()
= Recalling the two kinds of charts

We use the construction and estimates (2)–(6) of the #cov.
Take nested dyadic nets of sites $P_k$ of spacing $2^k$
and the leaf order of their tree for the adapted path. Mark a
net point $c$ at level $k$ if another lies within $2^16 dot 2^k$.
Assign $x$ to level $k$ if its closest site distance lies in
$[64,128) dot 2^k$, and take the ancestor $c$ of this site.
There are $O(n)$ charts of two kinds.

+ For marked $(c,k)$, $S=2^k$, we have $d(c,x)<=130 S$
  and $d_(a)(x)$ comparable to $max(S,d(c,a))$ for every $a$.
+ For each maximal unmarked run $[l,u]$ at $c$, set
  $R=2^(l+1)$, $S=2^(u+13)$. Near sites are in the ball of
  radius $R$ at $c$ and form one subtree. All far sites
  are at least $S$ away. Here $32R<=rho=d(x,c)<= S/60$.
  When $l=-infinity$, $R=0$ and only $c$ is near.
  When $u=infinity$, $S=infinity$ and no sites are far.

For the adapted order put
$
 E(c,r)=sum_(min(d(c,a),d(c,b))<=r) min(1,d_(a b)^2/r^2),
 quad H(c,S)=sum_(j>=0)4^(-j)E(c,2^j S),
$
where the first sum runs over path edges. In the #cov the
function $H$ was denoted by $W$. The sum over all marked charts
of $(1+H(c,S))^(3/2)$ and over all runs of
$
                 (1+E(c,R)+H(c,S))^(3/2)
$
is $O(n)$, omitting zero and infinite radius terms. We first show
this budget still suffices for the complex neighborhoods in (3).

#pagebreak()
= Complex variation in the adapted order

One derivative estimate will be useful. At a real point $x$
and for complex arguments $z$ within a sufficiently small
constant times $min(d_(a)(x),d_(b)(x))$ we have
$
       norm(D W_(a b)(z)) ≲ d_(a b)/(d_(a)(x) d_(b)(x)). quad (5)
$
Each unit direction is bounded there with derivative
$O(frac(1,d_(a)(x)))$ or $O(frac(1,d_(b)(x)))$. This suffices when the sites
are separated by a fixed fraction of the larger distance.
Otherwise put $t=max(d_(a)(x),d_(b)(x))$. The first two derivatives
of the unit normalization on the whole segment between
$z-a$ and $z-b$ are $O(1/t)$ and $O(1/t^2)$, by scaling.
Differentiate
$
             W_(a b)+1=(U_a-U_b) U_b
$
and use these derivative bounds on the differences to get (5).

On a marked chart take a complex neighborhood of radius
$delta S$ at a point of the chart. Group edges by the least
$r=2^j S$ with the nearer endpoint within $r$ of $c$. The
two endpoint distances from $x$ are comparable to $r$ and
$max(r,d_(a b))$. Thus (5) shows the left side of (3) is
$O(delta^2 H(c,S))$. Using $delta$ a small constant times
$(1+H(c,S))^(-1/2)$ costs $O((1+H(c,S))^(3/2))$ cells,
by a mesh in the three scaled spatial coordinates.

For a run use a unit vector $s=(x-c)/rho$ and two ratios
$
                  u=R/rho, quad w=rho/S ,
$
with the usual zero conventions. We now vary $s,u,w$
independently. Complexify $s$ in any of finitely many
bounded analytic sphere charts, for instance by normalizing
a vector with one coordinate $plus.minus 1$ and two coordinates
in $[-1,1]$. These charts have a fixed complex margin.

#pagebreak()
= Two ratios but only one radial mesh cost

Write $V(A)=A/sqrt(A dot A)$. For a near label use
$
 U_a=V(s-u (a-c)/R)
$
with the second term zero when $R=0$. For a far label use
$
 U_a=V(w s-(a-c)/S).
$
These expressions agree with the unit directions at all
actual points. On a uniformly small complex enlargement the
directions and their first derivatives in the parameters are
bounded. For two near labels the derivative of $W_(a b)$
is $O(d_(a b)/R)$, by subtraction as in (5), since both
arguments stay close to $s$. For two far labels (5) in
units of $S$ bounds that derivative by
$
                   O(S d_(a b)/(d(c,a) d(c,b))).
$
Here apply (5) at $w s$ with the scaled sites. There are
at most two crossing edges since the near labels occupy one
interval. Thus a common parameter radius $delta$ gives
$
 sum_e norm(W_e-W_e^0)^2
            ≲ delta^2 (1+E(c,R)+H(c,S)).
$
This uses the same grouping by the nearer far endpoint
as on page six.

Choose $delta$ a small constant times
$(1+E(c,R)+H(c,S))^(-1/2)$. The two sphere coordinates
cost $O(delta^(-2))$ cells. Of the rectangles in $u,w$ of
mesh a small multiple of $delta$, only $O(delta^(-1))$
meet the actual parameter curve. Indeed $u$ decreases and
$w$ increases with $rho$ in bounded ranges. This includes
the cases of a constant or zero coordinate. Center each
polydisk at a representative from an occupied box.
The run therefore uses $O(delta^(-3))$ cells, as required.
Summing (4) proves the linear assertion of (1).

#pagebreak()
= The cost of a prescribed order

We will now control all $U_a$ at once. On our small complex
neighborhoods $W_(a b)=U_a U_b$ and each label is used at
most twice. Hence (3) follows from
$
                 sum_a norm(U_a-U_a^0)^2 <= c_0
$
for a sufficiently small absolute constant $c_0$. In fact
the resulting partition works simultaneously for every
path, though (4) still applies to one fixed path at a time.

At a real point put $d_a=d_(a)(x)$, $u_a=U_(a)(x)$ and let
$
 G(x)=sum_a frac(I-u_a u_a^T,d_a^2),
 quad F(x)=sum_a d_a^(-2) .
$
We have the global volume bound
$
           integral_(RR^3) sqrt(det G(x)) dif x ≲ n^2 . quad (6)
$
Indeed the largest eigenvalue is at most $F$. To bound
the smallest use the Rayleigh quotient at $u_b$, separately
for each term of $F$. Thus
$
 sqrt(det G)
  &<=sum_b d_b^(-2) sqrt(u_b^T G u_b) \
  &<=sum_(a!=b) frac(d_(a b),d_a^2 d_b^2) .
$
For the second line use
$norm((I-u_a u_a^T)u_b)<=d_(a b)/d_a$ by projecting
$x-a$ perpendicular to $u_b$, and bound the square root
of a sum of squares by the sum of absolute values.
Each integral on the last line is a fixed finite constant.
Translate, rotate and scale the two sites to distance one.
The singularities have order two and the decay at infinity
has order four. This proves (6).

#pagebreak()
= A local covering estimate

Consider a subset of diameter $O(t)$ where every site is
at least $c t$ away, with $c>0$ absolute. Put
$G_(t)(x)=G(x)+t^(-2) I$. A small ellipsoid in this metric at
$x$ supplies one of our cells. Indeed for complex $h$ with
$norm(h)<=c t/10$ we have
$
 norm(U_(a)(x+h)-U_(a)(x)) ≲ norm((I-u_a u_a^T)h)/d_a .
$
To see this, the component of $h$ parallel to $u_a$ has
no effect by itself. Apply the derivative bound while adding
the remaining component. Thus on
$norm(G_(t)(x)^(1/2) h)<=delta$ the sum of squared changes
is $O(delta^2)$. In real principal axes there is a polydisk
inside this complex ellipsoid whose inner half contains
a real ellipsoid of radius $delta/10$ in the same metric.

For real $x+h$ there, $G_(t)(x+h)$ is comparable to $G_(t)(x)$
as quadratic forms. Distances are comparable, and the sum of
squared changes of the orthogonal projections divided by
$d_a^2$ is $O(delta^2/t^2)$. Apply the triangle inequality
to the list of projected vectors weighted by inverse distance
in either direction, using $t^(-2)I$ to absorb this error.

Take a maximal disjoint family of real ellipsoids of a
sufficiently small fixed radius in these metrics. They exist
by bounded volume and a positive lower size for fixed $n,t$.
A constant enlargement covers by comparability at an
intersection, and fits in the inner halves just described.
Each disjoint ellipsoid contributes at least a constant to
the integral of $sqrt(det G_t)$. On their union $E$ the number
of cells is therefore at most
$
          C integral_E sqrt(det G) dif x
                  + C (1+sup_(x in E) t^2 F(x)). quad (7)
$
Indeed $sqrt(det G_t)<=sqrt(det G)+C(F/t+1/t^3)$
by multiplying the three eigenvalue square roots.
The volume of $E$ is $O(t^3)$.

#pagebreak()
= Summing the local costs

Apply (7) first to every marked chart with $t=S$.
For an unmarked run, move its center from $c$ to a near site
$c'$ minimizing the sum of distances to all near sites.
Write $N$ for the number of near sites and put
$
 A=sum_(a " near") d(c',a)/R, quad
 B^2=sum_(a " far") S^2/d(c',a)^2 .
$
Use zero for an empty sum or the singleton cost at $R=0$.
Now $rho=d(x,c')$ lies between $31R$ and $S/50$, and
$d(c',a)>=S-R$ for far labels.

On the part $B rho/S>=sqrt(N)$ use dyadic shells
$t<=rho<2t$ and (7). Then
$
        t^2 F(x) ≲ N+(B t/S)^2 ≲ (B t/S)^2 ,
$
also on a small enlargement. Summing the second term of (7)
costs $O(B^2)=O(n)$ per run by a geometric series.
Marked charts also use $O(n)$ each for this term.

Across all these applications the integrals of $sqrt(det G)$
cost $O(n^2)$ by (6) and bounded overlap. Here are details of
the overlap. At each application the closest site distance
is comparable to $t$, including on the little disjoint
ellipsoids. Thus at any one point only boundedly many dyadic
$t$ occur. Marked centers are separated by $t$ at that
scale. For a shell used on a run, $t$ is comparable to
$2^k$ up to absolute factors for some $k$ in the run,
since $rho$ differs from the original center distance by
at most $R$. There are boundedly many such $k$. The original
centers are separated by $2^k$ at each $k$, and each
$(c,k)$ belongs to at most one run. All relevant centers
are within $O(t)$ of the point. Packing gives the claim.

#pagebreak()
= Completing the arbitrary order cover

On the rest of a run, $B w<sqrt(N)$ with $w=rho/S$.
Use the sphere and the two independent ratios as on page seven
with the new center $c'$. For a fixed small constant $delta$,
take mesh sizes in the two angular coordinates, $u$ and $w$
respectively of order
$
          delta/sqrt(N), quad delta/(1+A), quad delta/(1+B).
$
The squared changes in the near directions sum to $O(delta^2)$.
Indeed the angular part costs $O(delta^2/N)$ per site, and
the $u$ derivatives have sizes $O(d(c',a)/R)$. For the far
directions use the change of $w s$. It has size
$O(delta/(1+B)+w delta/sqrt(N))$ using the initial real $w$,
and the normalization derivatives are $O(S/d(c',a))$.
Thus the far squared changes also sum to $O(delta^2)$.
These bounds hold on complex enlargements as before.

By monotonicity the occupied rectangles in $u,w$ number
$O(1+A+B)$, giving a cost $O(N(1+A+B))$ per run.
To sum it, omit terms with $R=0$ or $S=infinity$ in the
respective inequalities
$
 N A <= sum_(a,b " near") d(a,b)/R, quad
 N B ≲ sum_(a " near", b " far") S/d(a,b).
$
The first inequality uses the minimizing property of $c'$.
The second uses the sum in place of the Euclidean norm
and $d(a,b)$ comparable to $d(c',b)$.

For fixed $a$ the runs having $a$ near are disjoint intervals
of levels on its ancestor chain. The finite lower endpoint
scales $R$ are therefore distinct, as are the finite upper
endpoint scales $S$. For any pair in the first sum $R>=frac(d(a,b),2)$.
For the second $S<=2 d(a,b)$. Each pair pays a bounded
geometric series in either sum. Since there are $O(n)$ runs,
the total cost is $O(n^2)$. This proves both upper bounds.

#pagebreak()
= Separate lower bounds for the two questions

For any order take sites on a line and a center beyond the last
site on that line. Test one point in every bounded gap and one
beyond the last site. The $U_a$ are all parallel or antiparallel
to the line. Relative to the directions at the center there
are $n$ distinct patterns of reversals up to common reversal.
In each case both corresponding vertex signings have weight
one. Therefore $NN(pi,y)>=2n$ simultaneously for all paths.
The same order of magnitude persists after small perturbations,
by continuity at these finitely many points.

For the prescribed-order quadratic lower bounds we use $n=2m$
and $m$ large. Take unit vectors $a_i$, sites $T^i a_i$,
$i=1,...,2m$, with large $T$, and alternate the two extremes
in the order
$
                   1,2m,2,2m-1,3,2m-2,... .
$
Keep track of the disjoint edges $(i,2m+1-i)$ for $1<=i<=m$.
Set $y=0$. For $m/4<=j<=m/2$ use test points
$
                      x=T^(j+1/2) s
$
where $s$ is a unit vector. On the indicated edges the limiting
cosines at $x,y$ as $T -> infinity$ are
$
 c_i -> cases(-a_i dot s & i<=j, 1 & i>j).
$
Indeed for labels $i<=j$ the direction at $x$ tends to $s$,
and at all other labels it tends to the direction at zero.
Use (2) and the orthogonality of quaternion multiplication by
a unit vector. The same argument gives the limiting distances
between the $W$ vectors at any two test points.

#pagebreak()
= Distinguishing signings by a random experiment

Take $a_i$ alternately the first and second coordinate vectors.
Choose $s_1,s_2$ on a square grid in $[-1/4,1/4]^2$ of mesh
$D/sqrt(m)$ with $D$ a large absolute constant. Use the
positive third coordinate. Take $j$ at multiples of eight in
the allowed interval. There are at least a constant times
$m^2$ test points.

View $frac(K_(sigma)(x),2)$ as a probability distribution on the
vertex signs. The edge parities are independent and the
mean on the indicated edge $i$ tends to $c_i$ above.
In the limiting experiment recover $j$ by rounding the last
negative parity index among the indicated edges up to a
multiple of eight. This succeeds when at least one of the
last eight indices up to $j$ is negative, of probability
at least $1-(5/8)^8$.

Use the first $floor(m/4)$ indicated edges to estimate
$s_1,s_2$ by minus the respective means of the observed
odd and even parities, starting with $a_1$ the first vector.
Each variance is $O(1/m)$. By Chebyshev's inequality and a
union bound, rounding both to the grid succeeds with probability
at least $9/10$ for large fixed $D$. Both steps together
therefore succeed with probability at least $1/2$ even
for sufficiently large finite $T$, by continuity.

The sets of signings decoded as different test points are
disjoint. Each contributes at least one to the sum of suprema
in (1) by using its own test position. Thus the quadratic
power is necessary. The formal experiment makes no assumption
about which signings satisfy any field equation.

#pagebreak()
= Sharpness for total capture with a fixed order

Use the same points, now with positive signs only and with
an arbitrary off-site center $y'$. We show
$
             sum_x K_(+)(x,y') ≲ 1 . quad (8)
$
Here the sum is over the test list and the second argument
displays the choice of center. For any two test points
$x,x'$ indexed by $(j,s)$ and $(j',s')$, the squared
distance between their lists of $W$ vectors on the indicated
edges satisfies, for large enough $T$,
$
   sum_(i=1)^m norm(W_(i)(x)-W_(i)(x'))^2
           ≳ abs(j-j') + m norm(s-s')^2 .
$
Indeed the common initial edges see the difference between
$s$ and $s'$. On every differing index one direction tends to
a coordinate vector with negative sign, the other to a point
in the patch at distance bounded below from that vector.
Use the finite number of pairs to pass from the limit to
large finite $T$.

If both points have loss at most $B$ relative to $y'$, the
left side is at most $16B$. Hence the set of such points
uses $O(1+B)$ indices $j$ and $O(1+B)$ grid directions by
planar packing. This bound is independent of the center.
Summing $exp(-loss(x,y'))$ over unit intervals of loss gives (8).

Thus a linear number of classes can fail even for total
capture when an order is prescribed. The #cov supplies the
matching linear lower example for the site-dependent choice
of order, there even on selected regular positive equilibria.
The quadratic examples in the present note concern arbitrary
off-site points only. Neither lower bound estimates the weight
contributed by the rest of a complex Coulomb fiber.
