#set document(title: "A sharp linear cover for the angular kernel")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.70in), numbering: "1")
#set text(size: 14.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ang = link("maxwell-angular.typ")[angular weights]
#let deg = link("maxwell-trace-obstruction.typ")[generic degree theorem]
#let loss = math.cal("L")

= A sharp linear cover for the angular kernel

Let $P$ be $n>=1$ distinct sites in $RR^3$, with off-site points
$x,y$. Use the positive kernel from #ang. For sites $a,b$, put
$
 A=d(x,a)d(y,b), quad B=d(x,b)d(y,a), quad
 C=d(x,y)d(a,b), \
 l_(a b)(x,y)=(C^2-(A-B)^2)/(4A B), quad
 0<=l_(a b)<=1 .
$
For a spanning path $pi$ through the sites set
$
 loss_(pi)(x,y)=sum_(a b in pi) l_(a b)(x,y), quad
 K_(pi,y)(x)=product_(a b in pi)(1-l_(a b)(x,y)).
$
In particular $1-loss_pi<= K_(pi,y)(x)<=exp(-loss_pi)$.

*Cover theorem.* There is a single order $pi$ depending only
on $P$ with the following property. Any set of off-site points
can be partitioned into at most $C_0 n$ classes with
$loss_(pi)(x,y)<=1/2$ within each class. The constant is absolute.
For any nonempty finite list of $M$ points one point $y$ on
the list therefore satisfies
$
             sum_x K_(pi,y)(x)>= M/(2 C_0 n) . quad (1)
$
Repeats count with multiplicity.

*Sharpness.* There are lists of $M$ distinct regular equilibria
for positive strengths with $M$ comparable to $n$, for which
the left side of (1) is bounded by an absolute constant for
*every* center and *every* order, even with one edge deleted.
We discuss the distinction from counting all lifts below.
The linear bounds here are paper results. The Lean proof in
#ang gives a cubic cost with any prescribed order.

#pagebreak()
= One order at all scales

All implicit constants below are absolute. For each integer
$k$ let $P_k$ be a nested net of sites of spacing $2^k$.
Starting with all sites for sufficiently negative $k$, take
$P_k subset.eq P_(k-1)$ maximal with mutual distances greater
than $2^k$. Attach each site of $P_(k-1)$ to a nearest parent
in $P_k$, fixing survivors. Parent steps are at most $2^k$.
Eventually only one site remains. Descendants of a level-$k$
node $c$ are within $2^(k+1)$ of $c$.

Use any leaf order in which each subtree is contiguous. The
constant tails of this tree require no choices. Call $(b,k)$
a deletion if $b in P_(k-1) without P_k$. There are $n-1$ deletions.
At a node with $s$ children the $s-1$ connecting path edges
can be charged one each to the deleted children. An edge
charged at level $k$ has length at most $4 dot 2^k$.

For a dyadic radius $r$ and any center $c$, define
$
 E(c,r)=sum_(a b in pi, min(d(c,a),d(c,b))<=r)
            min(1,d(a,b)^2/r^2).
$
Write $N_(j)(c,r)$ for the number of deletions within $6r$ of
$c$ at level $k$ with $2^k=2^(-j)r$. Then
$
 E(c,r) ≲ 1+sum_(j>=0) 4^(-j) N_(j)(c,r),
 quad N_(j)(c,r) ≲ 8^j . quad (2)
$
Indeed the ball meets boundedly many subtrees at scale $r$,
by packing their ancestors within $3r$ of $c$. Each such subtree
has at most two exiting edges. Every remaining edge in the
sum has a deletion at scale $2^k<=r$, at distance at most
$r+4 dot 2^k$ from $c$. Packing also gives the second bound.

#pagebreak()
= Which scales need charts?

Mark $(c,k)$, $c in P_k$, if some other member of $P_k$ lies
within $2^16 dot 2^k$ of $c$. There are $O(n)$ marks. Of the
two net points at least one is deleted by level $k+16$.
Each deletion can be charged by only a bounded number of
marks, by packing at each of the sixteen possible levels.

For an off-site point $x$, take $k$ with
$
    64 dot 2^k <= d(x,P) <128 dot 2^k .
$
Let $c$ be the level-$k$ ancestor of a closest site. We have
$d(x,c)<=130 dot 2^k$. Break ties in any fixed way. Use one
chart for each marked pair $(c,k)$. For the other pairs,
use one chart for each maximal consecutive run of unmarked
levels for the same $c$. These runs also number $O(n)$
since the levels of membership for each $c$ form an interval.

*Marked charts.* Put $S=2^k$. Define
$
            W(c,S)=sum_(m>=0) 4^(-m) E(c,2^m S).
$
For two points in this chart with $d(x,y)<=delta S$,
$
             loss_(pi)(x,y) ≲ delta^2 W(c,S). quad (3)
$
In fact $d(x,a)$ is comparable to $max(S,d(c,a))$ for every
site $a$, and likewise at $y$. Group edges by the first
$r=2^m S$, $m>=0$, with the nearer endpoint within $r$ of $c$.
The distance scale of that endpoint is comparable to $r$.
For the other it is comparable to $max(r,d(a,b))$ by the
triangle inequality. Substitution in $C^2/(4A B)$ gives (3).
The chart has bounded diameter in units of $S$. Using cubes
of diameter $delta S$ with $delta$ a sufficiently small
constant times $(1+W(c,S))^(-1/2)$ costs
$O((1+W(c,S))^(3/2))$ classes.

#pagebreak()
= A single chart across a long gap

Consider an unmarked run $[l,u]$ for $c$, allowing infinite
endpoints. Put $R=2^(l+1)$ and $S=2^(u+13)$, with $R=0$
or $S=infinity$ at the corresponding infinite endpoint.

The subtree of $c$ is unchanged throughout the run.
At each unmarked level the node survives the next step
and acquires no other child there. Its sites, called near,
lie within $R$ of $c$. Every other site, called far, has
distance at least $S$ from $c$, by the separation at level $u$
and the descendant bound. At an infinite lower endpoint
only $c$ is near, and at an infinite upper endpoint there
are no far sites. Writing $rho_x=d(x,c)$ gives
$
   32 R <= rho_x <= 130 dot 2^u <= S/60.
$
Use two coordinates, taking the corresponding one to be zero
when $R=0$ or $S=infinity$,
$
 Y(x)= R (x-c)/rho_x^2, quad Z(x)=(x-c)/S .
$
They have bounded norms. For the edges internal to the two
groups we have
$
 loss_"near" ≲ norm(Y(x)-Y(y))^2 E(c,R), \
 loss_"far" ≲ norm(Z(x)-Z(y))^2 W(c,S). quad (4)
$
Omit a term if the radius defining it is zero or infinite.
For near edges use $d(x,a)$ comparable to $rho_x$ and
$norm(Y(x)-Y(y))=R d(x,y)/(rho_x rho_y)$.
Here the endpoints are at most $2R$ apart.
For far edges both endpoint distances at $x$ and $y$ are
comparable to their distances from $c$. Apply the same
grouping as in (3).

When $0<R<S<infinity$, split at $rho_x=sqrt(R S)$.
On the smaller side $Y$ differences dominate $Z$ differences,
and conversely on the larger side. Thus one three-dimensional
mesh per side suffices. In the infinite cases use just the
nonzero coordinate if there is one.

#pagebreak()
= Keeping the crossing edges

Near sites occupy one interval in the fixed order.
Thus at most two edges join near to far, regardless of the
number of scales skipped. For such an edge with $a$ near
and $b$ far, let
$
    I_(a)(x)=(x-a)/d(x,a)^2, quad
    v(x)=(I_(a)(x)-I_(a)(b))/norm(I_(a)(x)-I_(a)(b)).
$
The law of cosines after inversion gives
$l_(a b)(x,y)=norm(v(x)-v(y))^2/4$.
Normalizing two vectors changes their difference by at most
twice its norm divided by the length of the first.
Consequently for $s(x)=(x-c)/rho_x$ we have
$
 norm(v(x)-s(x))<=2 d(x,a)/d(a,b)+2 R/rho_x
                  <1/10 .
$
Indeed $rho_x<=S/60$ and $R<=2^(-12) S$, with finite $S$
whenever such an edge occurs.

Subdivide by a fixed finite partition of the unit sphere
into sets of diameter at most $1/8$. Each crossing edge now
costs at most $(2/10+1/8)^2/4$, leaving more than $1/4$ of
the loss budget for (4). The total cost of the run in classes is
$
             O(1+E(c,R)^(3/2)+W(c,S)^(3/2)) . quad (5)
$
This includes the case of one site, which is immediate.
More generally one can obtain any fixed positive loss
threshold by increasing the two separation constants
$64,2^16$ in order, adjusting $S$ between them and using a
finer angular partition. The order of the sites need not change.

#pagebreak()
= Paying for all the meshes

It suffices to sum $W(c,S)^(3/2)$, since $E(c,R)<=W(c,R)$.
Treat the marked radii and the two types of finite run
endpoints as three separate lists. In each list the centers
for a fixed radius $S$ have mutual separation at least
$2^(-13) S$, by their membership in the appropriate net.

By (2), with $N_(m j)=N_(j)(c,2^m S)$,
$
 W(c,S) ≲ 1+sum_(m,j>=0) 4^(-m-j) N_(m j).
$
The terms $j<m$ sum to $O(1)$ by $N_(m j) ≲ 8^j$.
For $j>=m$ apply weighted Hölder to power $3/2$, with
summable weights $2^(-(m+j)/2)$. Since
$N_(m j)^(3/2) ≲ 2^(3j/2) N_(m j)$, this yields
$
 W(c,S)^(3/2) ≲ 1+
 sum_(j>=m>=0) 2^(-11m/4-5j/4) N_(m j). quad (6)
$
For fixed $m,j$ a deletion fixes the radius $S$ by its own
scale $2^(m-j) S$. It contributes to at most $O(8^m)$
charts at that radius, by packing centers within $6 dot 2^m S$.
Summing (6) costs at most a constant times
$
  n+n sum_(m>=0) 2^(m/4) sum_(j>=m) 2^(-5j/4)
       = O(n) .
$
This proves the cover theorem with one fixed order, without
a diameter, separation or strength parameter. In (1) choose
any point in a most populated class.

#pagebreak()
= A list with bounded capture mass

Use the $m^3$ lattice points $j$ of $[1,m]^3$ as cluster
centers. Place sites in the ball of radius $1/20$ about each
$j$, at least one in each ball and none elsewhere. Choose an
off-site $x_j$ in each such ball. For every off-site $y$ and
every spanning path $pi$, even after deleting one edge, we
claim
$
            sum_j K_(pi,y)(x_j) ≲ 1 . quad (7)
$
The proof will allow arbitrary arrangements inside each ball.
Write $B_j=loss_(pi)(x_j,y)$ after any deletion. We first show
for distinct $j,k$, writing
$
      L=min(d(x_j,x_k),d(x_j,y),d(x_k,y)),
$
that for absolute $c_0>0,L_0<infinity$,
$
                L>=L_0 quad ==> quad B_j+B_k>=c_0 L . quad (8)
$

*Two projections.* Invert at $y$. Write $T$ for this inversion
followed by any similarity. For $x!=y$ define
$
 u_(x)(a)=(T(a)-T(x))/norm(T(a)-T(x)).
$
The distance formula for inversion and the cosine law now give
$
          4 l_(a b)(x,y)=norm(u_(x)(a)-u_(x)(b))^2 . quad (9)
$
This time we view both endpoints of the edge from a common
position. If $T(a)$ stays away from the line through $T(x_j)$
and $T(x_k)$, the two projections together see all three
directions of a small displacement. We need this estimate
even when the other endpoint is far away.

#pagebreak()
= A cube seen from both positions

If (8) fails take a sequence with $L -> infinity$,
$(B_j+B_k)/L -> 0$. Translate a member of $x_j,x_k$ belonging
to a closest pair to zero, and scale by $1/L$. Pass to a
subsequence. The three distinguished points converge to three
distinct limits on $RR^3 union {infinity}$, since two stay
at distance one and all three mutual distances are at least
one. These similarities do not change (9).

Use inversion at the scaled $y$. If $y$ stays bounded take
$T=I_y$. If $y$ escapes, use
$
              T(a)=norm(y)^2 (I_(y)(a)-I_(y)(0)).
$
Passing to a limiting direction of $y$ makes this map converge
on compact sets to a reflection. In both cases there is a
limiting inversion or similarity $T_*$, with $T(x_j)$ and
$T(x_k)$ tending to distinct finite points. Inversion sends
an escaping argument to zero when the center stays bounded.

The scaled lattice box contains a fixed open cube on this
subsequence. Indeed its side is $(m-1)/L$ with positive lower
limit, and the origin is within $1/(20L)$ of a grid point.
Pick inward coordinate directions and pass to a subsequence.
Choose a smaller closed cube of positive side inside it,
avoiding the finite limits of the distinguished points and
the inverse image by $T_*$ of the limiting line through the
two viewpoints. This is possible since a line or circle has
empty interior. Thus in the cube the two directions to $T(a)$
stay uniformly nonparallel, and all three images stay bounded.
Constants here may depend on the subsequence and cube.

#pagebreak()
= Counting exits from the grid clusters

For a site $a$ in the smaller cube and any site $b$ in a
different cluster let $s=T(b)-T(a)$. In scaled coordinates
$d(a,b)>=9/(10L)$, so
$
  norm(s) = lambda d(a,b)/(d(y,a)d(y,b)) ≳ 1/L,
$
where $lambda=1$ or $norm(y)^2$ as appropriate. Indeed
$d(y,b)<=d(y,a)+d(a,b)$ and $d(y,a)$ is comparable to
$sqrt(lambda)$ on the cube.

Some component of $s$ perpendicular to one of $u_(x_j)(a)$,
$u_(x_k)(a)$ has norm at least a constant times $norm(s)$.
For that viewpoint $x$ project $T(b)-T(x)$ onto the same
perpendicular plane and divide by its length. This gives
$
 norm(u_(x)(b)-u_(x)(a)) ≳ norm(s)/(1+norm(s)) ≳ 1/L.
$
By (9) leaving this cluster costs at least a constant times
$L^(-2)$ in $B_j+B_k$. The cube contains at least a constant
times $L^3$ whole clusters, by using a smaller concentric cube
for their centers. All but at most two have an exiting edge,
since the graph has at most two components. Counting each
edge at most twice contradicts $(B_j+B_k)/L -> 0$.
This proves the uniform claim (8).

For $B>=0$ the indices with $B_j<=B$ number $O((1+B)^3)$.
Indeed take $H=L_0+1+2B/c_0$. Those within distance $H$ of
$y$ obey this bound by packing. All others in the set have
pairwise distances below $H$ by (8), giving the same bound.
Summing $exp(-B_j)$ in unit intervals proves (7).

#pagebreak()
= What is sharp for equilibrium counts?

For $n=2m^3$, take a unit vector $e$ and two sites of charge
one at $j plus.minus epsilon e$ in every grid cluster. For fixed
$m$ and sufficiently small positive $epsilon$ each cluster
has a regular equilibrium in its ball. In coordinates
$x=j+epsilon z$ multiply the field by $epsilon^2$. The local
pair gives zero at $z=0$ with derivative $2(I-3 e e^T)$.
The other terms extend smoothly to zero at $epsilon=0$ near
$z=0$. The implicit function theorem applies. One may perturb
slightly to general position and then to positive strengths
giving a full simple fiber, by the #deg. The selected roots
remain in their balls.

By (7) each test captures only $O(1)$ of this list above
threshold $1/2$. Furthermore any positive combination of tests
that is at least one at every selected root must have total
coefficient at least a constant times $n$, by summing over
the list. This second statement would not follow from the
threshold lower bound alone. The cover theorem achieves both
objectives with linear cost.

On the upper side, for a full fiber let $M>0$ count *all*
physical roots. The notation of #ang gives, for the order
above and some physical root $y$,
$
 M <= 2 C_0 n (D/2^(n-1)-U_y).
$
Here $D$ counts complex lifts, and $U_y$ is the sum of the real
parts of the weights over all nonreal positions. The grid
argument only bounds the weight from a selected list of
physical roots. Other roots or other real signs can increase
the real mass. We have no corresponding lower bound on the
cost of comparing $M$ with the entire real mass, and no
control here on the sign of $U_y$.
