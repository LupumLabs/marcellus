#set document(title: "Coulomb counts with finitely many free real parameters")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.3pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let kps(page, label) = link("https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page="+str(page))[#label]
#let cost = math.op("≲")
#let ht = math.op("ht")
#let ph = math.op("ph")
#let st = math.op("st")
#let deg = math.op("deg")
#let crit = math.op("Crit")
#let T = math.bb("T")
#let ar = link("maxwell-arithmetic.typ")[the arithmetic note]
#let folds = link("maxwell-fold-heights.typ")[the one-parameter argument]

= A fixed number of free real parameters

Suppose the coordinates of $n>=1$ sites $p_i$ and their signed
strengths $q_i$ are polynomials in $k$ real parameters, of degree
at most $d$. Their coefficients belong to a common number field
$K subset RR$ of degree $D$. Write $H>=1$ for an upper bound on
their joint absolute logarithmic affine height.
At each specialization count the isolated zeros off the sites of
$
                  F(x)=sum_i (q_i (x-p_i))/norm(x-p_i)^3 .
$
The parameters can be arbitrary real numbers. Allow collisions,
zero strengths, and singular and nonisolated equilibria.

*Theorem.* Put $A=2^n$ and
$
 e_0=3/2, quad e_j=e_(j-1)+max(2,j) 2^(j-1) quad (j>=1).
$
Uniformly in the parameters the count satisfies
$
 M cost A^(1-1/(2 e_k)) (D^(k+1) H)^(1/e_k). quad (1)
$
Here $a cost b$ means $a<=C_k (1+n+d)^(C_k) b$ with a constant
depending only on $k$. The first exponents of $A$ are
$
   2/3, quad 6/7, quad 14/15, quad 38/39, quad 102/103 .
$
For every fixed $k$ the exponential base is below two when
$d,D,H$ are subexponential in $n$.

The proof starts from #ar and generalizes the two-sided sampling
in #folds. The new step is a weighted count on fibers. Projecting
a critical event in one more parameter can require two copies of
the root equations. In this case the jump to be paid for is also a
product. The two effects balance for fixed $k$. There is no uniform
saving in the exponent as $k$ grows. See (13) in the addendum for stronger exponents via linear precision.

#pagebreak()
= Compact parameter and position spaces

We prove the theorem for polynomials in the $2k$ coordinates on
$T^k$, where $T$ is the unit circle with its usual orientation.
The input on $RR^k$ reduces to this case by putting $t=b/(1+a)$
for each $(a,b) in T$ away from $(-1,0)$. Multiply all positions
and strengths by the same positive factor $product (1+a)^d$ there,
using one factor per parameter. This dilation preserves the isolated
count. The resulting degree and height are bounded by $C_k (1+d)$
and $C_k (1+d) H$ respectively, by the binomial theorem.

Use the sphere $S^3$ for physical space. For
$omega=(y,w) in S^3$ put $sigma=1+w$, $x=y/sigma$ off infinity,
$
 R_i=(1-w)/2-y dot p_i + sigma norm(p_i)^2/2.
$
This equals $sigma norm(x-p_i)^2/2$ and is one at infinity.
Consider the nonnegative function
$
 G=norm((product_i R_i^4) sum_i q_i (y-sigma p_i) R_i^(-3/2))^2,
$
extended by zero at the sites. Expand each term first, combining
its matching powers to $R_i^(5/2)$. Thus $G$ is semialgebraic and
$C^2$ jointly in positions and parameters. Its zeros are precisely
all sites, infinity and the physical equilibria.

Let $c(t)$ count connected components of ${G_t=0}$ on $S^3$.
Each isolated equilibrium is a component. We shall prove (1) for
$c(t)$ itself. This stronger convention makes it possible to pass
to slices without any assumption on the other equilibria.

For a fixed specialization we can merge coincident sites and remove
zero strengths when applying estimates for the physical field.
At most $n+1$ components meet the original sites or infinity.
Every remaining component is a compact connected component of
the active physical zero set. If all charges cancel, $c(t)=1$.

#pagebreak()
= Two starting estimates

Uniformly for all real inputs,
$
                         c(t) cost A. quad (2)
$
If the specialized data are algebraic in a field of degree $D'$
with joint height at most $H'>=1$, then
$
                 c(t) cost (A D' H')^(2/3). quad (3)
$
For (3) apply the merger proof in #ar, equations (9) to (11),
to the merged array. Its height is at most $H'+log n$. Use one
point on each compact physical component retained on page two.
In place of disjoint balls around isolated zeros, take disjoint
relatively compact neighborhoods of these components with positive
minimum of the energy on their boundaries. Such neighborhoods exist
since the zero set is semialgebraic with finitely many components.
This is all the separation that proof uses.

For (2) the same neighborhoods each give one interior critical
minimum of $norm(F)^2$ plus any sufficiently small linear tilt.
A generic tilt makes all these critical points simple by Sard's
theorem. Introduce one variable $V_i$ for each active site and the
rows $V_i^(2n) norm(x-p_i)^2=1$, using the bilinear square.
The three stationarity equations are polynomial of degree $O(n)$
by differentiating on the graph with
$
        v_i=V_i^n, quad partial_j v_i= -v_i^3 (x_j-p_(i j)).
$
Each simple physical minimum gives $n^m$ simple complex lifts for
$m<=n$ active sites, all over the reciprocal distances $v_i>0$.
Thus affine Bézout gives $O(n^3)(2+2/n)^m cost A$, as desired.

The arithmetic conventions and basic height inequalities are on
page two of #ar. Specializing one circle variable at
$
         t(b)=((1-b^2)/(1+b^2),2b/(1+b^2))
$
or at its negative increases the coefficient height to at most
$C_k (1+d)^(C_k) (H+ht(b))$ by the local triangle inequalities.
All logarithms without a displayed base are natural.

#pagebreak()
= A one-dimensional output

Fix $k>=1$, a parameter $a in T^k$ and $M=c(a)$. Rotate the first
circle by a possible minus sign to put $a_1=t(x)$ with $abs(x)<=1$.
For $j=2,...,k$ suppose the entire slice with $j$th coordinate
$t(0)$ has count at most $M/8$. Otherwise (1) for $k-1$ parameters
already gives the desired conclusion. Indeed for
$X=sqrt(A)/(D^(k+1) H)>=1$ it gives $M/A cost X^(-1/e_(k-1))$,
and for $X<1$ apply (2).

*Variation lemma.* There is a function $f:RR -> [0,1]$ with
$f(x)=1$ and $f(b)=0$ whenever the whole slice with first coordinate
$t(b)$ has count at most $M/8$. There are finite measures $mu_r$ on
algebraic numbers for integers $1<=r<=R=2^(k-1)$ such that for all
real $l<u$,
$
 abs(f(l)-f(u)) cost sum_(r=1)^R M^(-r) mu_r ([l,u]). quad (4)
$
The measures are invariant under Galois conjugation over $K$, and
$mu_r (CC) cost A^r$. Summing their conjugates over all $D$ embeddings
of $K$ gives measures $nu_r$ invariant over $QQ$, satisfying
$
        nu_r (CC) cost D A^r, quad
        integral ht(z) dif nu_r (z) cost D A^r H. quad (5)
$
One may extend each embedding arbitrarily to $overline(QQ)$ because
of the invariance over $K$. The closed interval in (4) matters.

Here $r$ counts copies of the distance equations. A jump of size
comparable to one in $f$ needs order $M^r$ events of some type $r$,
up to polynomial factors. The measure can have repeated atoms.
We first give the arithmetic induction assuming this lemma.
The proof of the lemma occupies the rest of the note.

#pagebreak()
= Near events and repeated atoms

Put $rho=M/A$, so $rho cost 1$ by (2). For each $r,s<=R$, (5) and
the product formula give
$
 integral_(b!=c) log^+ (1/abs(b-c)) dif mu_r (b) dif mu_s (c)
       cost D A^(r+s) H . quad (6)
$
Indeed sum the product measures of *matching* conjugates of $mu_r$
and $mu_s$ over the $D$ embeddings. This gives a Galois invariant
measure on ordered pairs containing the desired product. Its two
height integrals are bounded by $D A^(r+s) H$ up to polynomial
factors, since each conjugate factor has mass $cost A^r$ or
$cost A^s$, respectively. Average over the embeddings of a common
normal field. The enlarged integral is unchanged and the averaged
integrand is at most $ht((b-c)^(-1))=ht(b-c)$, bounded above by
$ht(b)+ht(c)+log 2$.

If $1 cost M^(-r) mu_r ({x})$ for any $r$, the center $x$ is
algebraic. Let $D'=[K(x):QQ]$. Its $[K(x):K]$ conjugates over $K$
occur with the same mass. Their images over the $D$ embeddings,
counting repetitions, all have height $ht(x)$. Hence
$
 D' cost D rho^(-r), quad D'(H+ht(x)) cost D H rho^(-r). quad (7)
$
Apply (1) in dimension $k-1$ to this slice over $K(x)$. In terms
of $rho$ this yields
$
 rho^(e_(k-1)) cost frac((D')^k (H+ht(x)),sqrt(A))
             cost frac(D^k H,sqrt(A)) rho^(-k r).
$
As $e_k>=e_(k-1)+k R$ and $rho cost 1$, we obtain
$
                 rho^(e_k) cost D^(k+1) H/sqrt(A), quad (8)
$
as required. This is the reason for tracking the extension degree
over the input field in (7).

#pagebreak()
= Two-sided sampling

Set $X=sqrt(A)/(D^(k+1) H)$. We may assume $X>=1$, since (2)
otherwise proves (8). Choose
$
 L=3+ceil(D H X^(2 R/e_k)).
$
Take the nearest strictly bracketing dyadic points of step $2^(-L)$
on the two sides of $x$. If either slice has count above $M/8$ at
some parameter, apply (1) in dimension $k-1$, still over $K$, to get
$
 rho^(e_(k-1)) cost frac(D^k dot (H+L),sqrt(A)) cost X^(-1+2 R/e_k).
$
This implies (8) since $e_k>=e_(k-1)+2 R$.

Otherwise $f$ vanishes at both bracketing points. Thus (4)
supplies a lower bound on the weighted mass in each closed
segment to $x$. If the atom at $x$ supplies half the required
mass, the preceding page applies. Otherwise there are types $r,s$
such that the left and right half-open segments, both excluding
$x$, have $mu_r$ and $mu_s$ masses respectively at least
$M^r$ and $M^s$ up to polynomial factors. Every pair across these
sets is distinct and at distance at most $2^(1-L)$. By (6),
$
               rho^(r+s) L cost D H .
$
Now $rho^(2R) cost D H/L <= X^(-2R/e_k)$ since $rho cost 1$.
This gives (8), completing the induction.

The proof does not require many different event values on each
side. If most events on one side have the same limiting value,
every one of them can still be paired with every retained event
strictly on the other side. If they instead concentrate at the
original parameter, the argument on page five treats their full
multiplicity without any separation cost.

#pagebreak()
= Small perturbations in a fixed order

We turn to (4). All families used below are semialgebraic, including
their connected component counts. We use semialgebraic choice,
monotonicity and triviality as in
#link("https://arxiv.org/pdf/2611.32426")[Coste, Theorems 2.1, 3.1
and 5.22]. In particular the number of points in a finite fiber
of a fixed family is bounded uniformly. No quantitative estimate
from triviality is used.

We use a finite tower of positive infinitesimals. Starting at $RR$,
adjoin one indeterminate smaller than every positive element of
the preceding field and take the real closure, repeating in the
stated order. Statements about these elements can equivalently be
read with successive “for all sufficiently small positive” quantifiers.
Indeed by real closed field quantifier elimination a finite system
of tests reduces to polynomial signs, decided by their first nonzero
coefficients in the last variable and then recursively. New variables
are algebraically independent. Thus they avoid every specified
lower-dimensional semialgebraic set over the preceding field.

A finite element has standard part in $RR$. Over an intermediate
real closed field the same assertion holds for elements bounded by
that field, with infinitesimals relative to that field. For one
extension this follows by taking the limit of a bounded semialgebraic
germ in one variable, and one iterates. In particular, a tower
inserted *before* another tower does not change the ordinary limit
of any bounded old point defined over the original coordinates.
Its difference from that limit is now infinitesimal even relative
to the inserted field. This follows by taking the same successive
limits over that larger field.

We use translated copies of the constructions, with independent
perturbations. A small rotation of $T$ means multiplication by
$t(b)$ as a complex unit, for a new infinitesimal $b$. Rotations
of a product use independent entries. All maps in these choices
are rational.

#pagebreak()
= Counting changes along paths

In a parameter torus $T^j$ a wall is a smooth semialgebraic map
$pi_i:Y_i->T^j$ from a compact smooth manifold of dimension $j-1$,
with a positive weight $w_i$. The source need not be connected.
Self-intersections and critical values of the map are allowed.

A finite-valued function $g$ into $[0,1]$ is controlled by the walls
if it is locally constant off their images, and its jump along any
smooth semialgebraic path transverse to the maps is at most the
sum of the weights of all hits there. A hit counts a point of
the source over the path point. We compare the two side limits,
without testing the value on the wall. Transversality means the
path tangent and the image of the derivative span the target
tangent space at every hit. On compact subintervals hits are then
finite. Changes between endpoints off the walls are bounded by
summing the jump bounds.

*Use over the tower.* All these assertions may be applied over
the tower by transfer. Compact means closed and bounded there.
The local arguments can first be made over the reals. For any
given semialgebraic path formula, the jump assertion, regularity
conditions, and the required finite counts are first-order tests
with parameters, using uniform finiteness for that formula. Side
limits are eventual values. Component counts in the real
constructions are extended by their finite semialgebraic descriptions.
Likewise a family of smooth compact manifolds and maps satisfying
a generic rank assertion by parametric Sard over the reals satisfies
it for independent new infinitesimals. The exceptional set is
semialgebraic of measure zero, hence of lower dimension. These uses
do not require a measure or integration over an ordered extension.

At each stage we also translate the entire construction on the
target torus by one last independent small rotation. This makes
each fixed ordinary point miss all images and each vertical circle
over a fixed ordinary base point transverse to all maps. For the
second assertion apply Sard to each projection onto the base.
Both assertions hold also for points in any field placed before
the whole tower.

#pagebreak()
= The initial walls

For real $s>0$ replace $R_i^(-3/2)$ in $G$ by $(R_i+s^4)^(-3/2)$,
keeping the original factor $product R_i^4$. Denote the result by
$G_s$. For independent small parameters $b_0 in RR$ and $b in RR^4$
put
$
        P=G_s-s+s^2 (b_0+b dot omega).
$
The $C^1$ error $G_s-G$ on the compact product is $O(s^4)$
with constants allowed to depend on the fixed family. Indeed for
$R>=0$ bounded, the derivative in $h>0$ of $R^4(R+h)^(-3/2)$
and its first $R$ derivative remain bounded as $h$ tends to zero.
The limiting function and first derivative extend continuously
at $R=0$.

At any fixed parameter the sublevel ${P<=0}$ in $S^3$ has exactly
$c$ components for all sufficiently small $s$, uniformly for bounded
$b_0,b$. First ${G<=s}$ has stable components. Positive critical
values of $G$ are bounded away from zero, by semialgebraicity and
constancy along paths of critical points. Each component of such
a small sublevel contains a zero by minimization. Distinct components
of the compact zero set have disjoint neighborhoods, and small
sublevels lie in their union.

Interpolate linearly from $G-s$ to $P$. A singular boundary point
at some interpolation time for arbitrarily small $s$ would give
a semialgebraic curve $omega(s)$ of such points, with
$
 G(omega(s))=s+O(s^2), quad norm(nabla_(S^3) G(omega(s)))=O(s^2).
$
After shortening, the curve is piecewise smooth and has finite
length by coordinate monotonicity and boundedness. The change in
$G$ from $s/2$ to $s$ would then be $O(s^2)$, impossible.
A compact homotopy with regular boundary preserves the sublevel
up to isotopy by integrating the normal velocity in a collar.
In particular the same count holds locally in the parameter at
each fixed point for the chosen small perturbation.

#pagebreak()
= An ordinary fold costs one hit

Take $s$ infinitesimal, then $b_0,b$ independent infinitesimals.
The initial wall source in $T^k times S^3$ is
$
              P=0, quad nabla_(S^3) P=0 .
$
It is smooth of dimension $k-1$ with independent equations,
using three tangent components for the gradient. Indeed the five
perturbation coefficients prescribe value and gradient freely,
so parametric Sard applies. Project to $T^k$. The function
$
      g=min(1, sharp pi_0 {P<=0}/M)
$
uses the component count on the physical sphere. It is controlled
by this wall with weight $1/M$.

To see this, away from events use regular boundary isotopy.
Along a transverse path the four equations in path time and the
three local physical coordinates have invertible derivative.
The first derivative row has only the time entry at a solution,
so the time derivative is nonzero and the spatial Hessian is
invertible. Thus the moving boundary is locally a graph of time
over a Morse critical point. At most one component can be born,
lost, joined or split per point. This follows by attaching a
handle or reversing the attachment, with disjoint Morse charts
for simultaneous hits. See also the local sublevel argument in
#folds. The clamp cannot increase jumps.

Finally translate both the wall map and function together as on
page eight. At ordinary points the value of $g$ is still
$f_k=min(1,c/M)$, by local constancy proved on page nine.
In general we denote by $f_j$ the restriction to ordinary
points of the function at stage $j$. Its values are real since
the finite list of possibilities consists of real constants.
It is semialgebraic by successive small-parameter specialization.
If we insert an earlier field, the restriction to that field is
the same semialgebraic function interpreted there. This follows
directly by deciding a formula for each value by polynomial signs.

#pagebreak()
= Descending by one parameter

Suppose $g$ on $T^j$ and its controlling walls are already constructed,
$j>=2$. Write a parameter as $(x,t)$, with $t$ the last circle
coordinate. For fixed ordinary $x$, take all hits of the vertical
circle with the walls in the ordered extension. Each has weight
$w_i$ and an ordinary limiting coordinate $t_0=st(t)$.
Write $m(t_0)$ for the sum of the weights with that limit.

The function $h(t)=f_j (x,t)$ is constant on each open arc between
these finitely many limits. Each of the two changes from a side
value $h(t_0-)$ or $h(t_0+)$ to $h(t_0)$ costs at most $m(t_0)$.
Indeed take ordinary endpoints close enough that the closed
subarc to $t_0$ contains no other limiting hit. Ordinary endpoints
miss the perturbed walls. The path inequality gives the claim.
It also gives constancy by using closed subarcs missing all limits.

Set $psi(u)=max(0,u-1/4)$ and define
$
 f_(j-1) (x)=min(1,8 sum_(t_0) m(t_0)
     sum_(nu in {-,0,+}) psi(h(t_0 nu))) . quad (9)
$
Here the middle value is $h(t_0)$ itself. If $h<=1/8$ throughout
the circle then (9) is zero. If $h$ reaches one and also a value
at most $1/8$, then (9) equals one. Indeed follow an arc from the
low point to the peak and telescope $Phi(u)=psi(u)^2/2$.
For each step between the center and a side use
$
 abs(Phi(u)-Phi(v)) <= abs(u-v) (psi(u)+psi(v)).
$
Counting a center at most twice shows that $9/32$ is bounded by
twice the sum in (9) before multiplication by eight.

We must realize (9) by another controlled function. Taking the
values on a single deformed problem too soon could count features
of very short arcs which disappear entirely in the limit.

#pagebreak()
= Independent scales for the samples

Use these perturbation groups in order, each new group smaller
than every positive element of the field so far.

+ Introduce a small positive circle displacement $delta$.
+ Make a fresh copy $hat(g)$ of the construction in dimension $j$,
  with its own walls $hat(pi)_l:hat(Y)_l -> T^j$.
+ Make an independent copy of the walls $pi_i:Y_i -> T^j$ that
  supply the vertical hits. Write $pi_i=(B_i,T_i)$ for base
  and last circle projections.
+ Perturb $B_i$ by a generic infinitesimal smooth map $L_i$
  as specified on the next page. More precisely $L_i$ is the new
  base map, infinitesimally close to $B_i$.
+ Apply a further independent infinitesimal translation to each
  sampling map
  $
    J_(i nu) (y)=(L_i (y), T_i (y) t(nu delta)), quad nu=-1,0,1 .
  $
  Denote the translated maps by the same letters.

Over a common regular value $x$ of the $L_i$, set
$
 g' (x)=min(1, 8 sum_i w_i sum_(y in L_i^(-1) (x))
          sum_(nu=-1)^1 psi(hat(g)(J_(i nu) (y)))) . quad (10)
$
Use zero at other $x$. Its range is finite by uniform finiteness.

For ordinary $x$, the original $B_i$ fibers are regular and finite.
By compactness and the implicit function theorem they persist
bijectively under the later perturbation, with unchanged ordinary
limits. If the old limit is $t_0$, the arguments of $hat(g)$
are infinitesimally close to $(x,t_0 t(nu delta))$ relative to
the field of the first two groups. The latter points miss the
fresh walls. Thus they give exactly the same values, which are
the two side values and the center in (9) by specialization
to the first group. This proves (10) restricts to (9).

#pagebreak()
= The new walls

Write $m=j-1$. All old sources $Y_i$ are compact smooth
$m$-manifolds with a specified embedding in a Euclidean space.
Later we keep its dimension bounded solely in terms of $k$.
Perturb each component of $B_i$ by a circle rotation $t(ell(y))$,
where $ell$ is an affine linear form on the embedding coordinates
with independent infinitesimal coefficients. These variations
prescribe value and first derivative freely at each point.
Use the standard unit tangent to identify tangent spaces of
the circles with $RR$.

*Critical values.* For each new map $L=L_i$ take the source
$
 C_i={ (y,alpha) in Y_i times S^(m-1) : alpha dot d L_y=0},
$
mapped by $L$ to the base. This is smooth compact of dimension
$m-1$. In fact the displayed equation is a cotangent vector
on $Y_i$, with $m$ entries in local coordinates. It is transverse
to zero by the freedom in the first derivative of $L$, followed by
parametric Sard. This includes $m=1$, with $S^0$ of two points.
Every critical value of $L$ is covered.

*Crossings.* For each $i,nu,l$ take
$
 W_(i nu l)={ (y,z) in Y_i times hat(Y)_l :
                 J_(i nu) (y)=hat(pi)_l (z) },
$
again mapped by $L_i (y)$. These sources are compact smooth
of dimension $2m-j=m-1$ by the independent translations of
the sampling maps. In particular the equations are transverse
even if the old maps before perturbation had coincident images.

Off all these images, the inverse lists in (10) vary by smooth
continuation and the sampled values stay constant. Consequently
$g'$ is locally constant there. We next verify jump bounds along
any transverse path. Only after this step translate the full new
construction as on page eight. The final translation preserves
all values at ordinary points, which already miss the critical
and crossing images by the argument on page twelve.

#pagebreak()
= Checking every jump

Suppose a path in the base is transverse to all new maps.
At a critical preimage $y$ of $L$ over a hit, $d L_y$ must have
rank $m-1$, since the derivative on $C_i$ factors through it.
For a unit conormal $alpha$ the projection of $C_i$ must also
have rank $m-1$ there, so its derivative is injective.

Let $xi$ span the kernel of $d L_y$. In local coordinates,
$alpha dot D^2 L(xi,xi)!=0$. Otherwise
$alpha dot D^2 L(xi,dot)$ annihilates $xi$, so there is
$beta perp alpha$ with
$
           beta dot d L_y=-alpha dot D^2 L(xi,dot).
$
Then $(xi,beta)$ is a nonzero tangent to $C_i$ in the kernel
of its projection derivative, a contradiction. Thus $L$ has a
simple fold. Indeed solve its first $m-1$ independent coordinates
and use the remaining coordinate as a function of the last variable
with nonzero second derivative. Along the transverse path this
changes the local list by two preimages. Charging their full cost
in (10) uses at most $48w_i$, even at simultaneous crossings.

For a regular preimage $y$, lift the path by $L_i$ locally.
Whenever the sampled argument meets a fresh wall, that path of
arguments is transverse to the fresh map. To see this, the tangent
image of the crossing source in the base consists exactly of the
velocities whose local lifts under $L_i$ map under $d J_(i nu)$
into the tangent image of the fresh wall. Hence transversality to
the crossing gives the assertion. Equivalently, locally the
crossing is the transverse pullback by $J_(i nu) compose L_i^(-1)$.
The old jump estimate and the Lipschitz property of $psi$ cost
at most $8 w_i hat(w)_l$ per such hit.

These regular points and folds are isolated in the inverse fiber,
hence finite by compactness. Their neighborhoods account for the
whole nearby list. Summing, and using that the final clamp is
1-Lipschitz, proves control by the new walls with the stated weights.

#pagebreak()
= Returning to one parameter

Repeat the construction down to dimension one. If a whole
slice with any retained coordinate fixed had initial count at
most $M/8$, then $f_j$ on that slice stays at most $1/8$, and
is zero after a descent. Moreover
$
                 f_j (a_1,...,a_j)=1
$
at every stage. Indeed at the peak base, the vertical circle
contains the preceding peak and a low point with last coordinate
$t(0)$. Thus (9) applies. Set $f(b)=max(0,(8 f_(1)(t(b))-1)/7)$.
This preserves the peak and kills low slices even for $k=1$, with
no descent. Variation increases by at most a factor $8/7$.

Label the initial wall with type $r=1$. A critical value wall
keeps its old type. A crossing wall receives the sum of the two
types. It follows by induction that
$
  1<=r<=2^(k-j), quad w_i <= C_k M^(-r)
$
in dimension $j$. The number of wall maps is bounded in terms of
$k$ alone. A single map here includes its entire source, with no
bound assumed on the number of connected components.

In dimension one the sources are compact smooth manifolds of
dimension zero, hence finite. For any $l<u$, the path $t([l,u])$
is transverse to their maps, and its ordinary endpoints miss
their images. The variation is bounded by the weights of hits
along this path. Each such hit has a finite output coordinate
$b$ under inverse stereographic projection, with
$st(b) in [l,u]$. We must count these limits *with repetitions*.
We will construct $mu_r$ dominating their counting measure for
all finite outputs of type $r$, without imposing the interval
test in the algebraic equations.

This is the only step in the variation lemma that uses a
quantitative algebraic bound. We describe the equations first,
so that the cost of adding each copy can be seen directly.

#pagebreak()
= Coordinates for the sources

Each source of type $r$ is smoothly embedded by $a=O_k (1)$ real
coordinates $z$, called its primary coordinates. Use $r n$ more
coordinates $v_i$ in the equations, determined smoothly by
$
                v_i^2 B_i (z)=1, quad v_i>0 . quad (11)
$
Here $B_i$ are positive on the source and independent of the
$v$ variables. Suppress the perturbation indeterminates.
In addition to (11) use $a-dim Y$ equations $E=0$ with independent
differentials along this graph and open conditions. Source maps
to the tori are rational in the primary coordinates. All rational
expressions have denominators nonzero at the required points.

For the initial source take the torus and sphere coordinates,
their defining equations, $B_i=R_i+s^4$, and the four equations
on page ten. For the three derivatives take the global tangent
frame on $S^3$ given by left multiplication by the three imaginary
quaternion units. Any differentiation on the graph uses
$
                    dif v_i=-(v_i^3)/2 dif B_i.
$
Crossings take a product of two such representations. Equality in
each circle is one determinant equation with the dot product
positive. The equations are independent by transversality.

For a critical value source add $alpha$ and multipliers $beta$ to
the primary coordinates. Use $norm(alpha)^2=1$ and
$
               (d L)^top alpha=(d E)^top beta
$
in all old primary coordinates, differentiating on (11). In
a circle $(u,v)$ use $u dif v-v dif u$ to express the derivative.
Independence of $d E$ determines $beta$ uniquely, smoothly and
boundedly on the compact source. Locally an invertible minor
solves for $beta$, leaving precisely the conormal equations
on page thirteen. Hence the new equations are independent too.
In particular there are no multipliers for (11). This proves the
representation and supplies the embeddings used in perturbing
the projections.

#pagebreak()
= Degree and coefficient cost

For each final source the numbers of primary coordinates and
perturbation indeterminates are bounded in terms of $k$. Regard
the latter as variables $tau$. Include the inverse stereographic
output $b=b(z,tau)$, restricting to the open chart.
Clearing denominators, the equations have total degrees
$cost 1$ and joint affine coefficient height $cost H$ over $K$.

Here are details of this bookkeeping. Use polynomial numerators
and denominators from the displayed constructions. At a finite
place bound a polynomial by its largest coefficient, and at an
infinite place by the sum of the absolute coefficients. Take at
least one in these bounds. They multiply under products as upper
bounds, and sums use a maximum at finite places and at most the
number of terms times a maximum at infinite places. They start
with logarithmic average at most $H+O_k (log(d+2))$.
The initial products use $O(n)$ factors. The remaining maps
involve rational circle rotations, products of sources, sums,
and differentiated equations. At each descent only a bounded
number of these operations in sequence is needed, allowing sums
or products of polynomial length. A derivative of a polynomial
costs at most its degree as an extra factor at infinite places.
For rational functions use the quotient rule, and for the graph
derivative add a sum of $r n$ terms using (11). Clearing the
resulting denominators therefore raises degree and logarithmic
bounds by at most polynomial factors in $1+n+d$ for fixed $k$.
The selection of signs and inequalities in the real construction
can just be dropped. In particular $M$ and the real coordinates
of the target parameter are absent from the equations.

Take an integer $d_0>=1$ bounding all these degrees, including
the degrees of numerators and denominators in (11), and put
$e=r n d_0$. We can and do take $e cost 1$. Substitute
$
                        v_i=V_i^e .
$
Each real source point gives $e^(r n)$ distinct simple complex
solutions over the tower, since the graph derivatives and the
reduced square derivative are invertible and $v_i != 0$.

#pagebreak()
= A separating output

Introduce a further row in a new variable $U$,
$
                U=b(z,tau)+lambda dot (z,V),
$
cleared of its denominator. Adjoin each entry of $lambda$ as a
fresh infinitesimal after the tower. These variables separate
all the solutions just counted, within the given source, including
every choice of the roots of order $e$. Even for unbounded coordinates
the added term is infinitesimal relative to the old field.
For complex coordinates use the algebraic closure obtained by
adjoining $sqrt(-1)$ to the real closed field.

Let $w=(tau,lambda)$ have length $s$. Treat $w$ as variables.
We have a square system in $(z,V,U)$ depending on $w$.
Each radial row has degree at most $2e+d_0$. All remaining rows,
of bounded number, have degree $cost 1$. The product of degrees
is at most
$
         C_k (1+n+d)^(C_k) A^r e^(r n),
$
since $(1+d_0/(2e))^(r n)<=exp(1/2)$. The coefficient height is
still $cost H$. A source with no hits may be omitted.

Work over $overline(QQ)$. Retain only irreducible components
of the full affine incidence of dimension $s$ dominating the
$w$-space. These cover every simple solution at the independent
indeterminates. Indeed the fiber derivative has full rank, giving
local dimension $s$, and a nondominant component would impose
a polynomial relation on $w$. The projections of the retained
components to $(w,U)$ have closures of dimension $s$.
Take the squarefree defining polynomial $Q(w,U)$ of their union.
Galois invariance permits coefficients in $K$.

By affine arithmetic Bézout and projection we have
$
  deg Q cost A^r e^(r n), quad ph(Q) cost A^r e^(r n) H, quad (12)
$
where $ph$ is the projective coefficient height. Indeed apply
equation (2) and the argument for (8) in #ar, using
#kps(22)[KPS Lemma 2.6] for coordinate projection. The number
of variables, the sum of reciprocal degrees, and the dimension
factors in passing from a Chow form to coefficients are all
$cost 1$ here.

#pagebreak()
= Retaining limiting multiplicities

Expand $Q$ in the $w$ variables. Choose the first nonzero
coefficient polynomial $Q_0 (U)$ in the order given by minimizing
the exponent of the last indeterminate, then the penultimate,
and so on. Its degree and projective height satisfy (12) since
its coefficients form a subtuple.

Divide $Q$ by the selected monomial and evaluate at the tower.
All coefficients of the result are finite and their standard
parts give precisely $Q_0$. Each other monomial ratio has positive
last nonzero exponent, hence is infinitesimal even if earlier
exponents are negative. The distinct separated outputs for
source points with finite $b$ are finite roots. Their product of
monic linear factors divides this polynomial. Ordinary long
division by this monic product keeps the quotient coefficients
finite, so taking standard parts preserves divisibility.
For complex numbers apply standard part to each coordinate.
Each hit with finite $b$ therefore contributes $e^(r n)$ to
the multiplicity at $st(b)$, cumulatively even when the limits
of many hits coincide.

Take the counting measure of *all* roots of $Q_0$, with their
multiplicities, divided by $e^(r n)$. It is invariant over $K$.
By (12) its mass is $cost A^r$. For any polynomial $P$ over
$K$ of degree $N$, the sum of the absolute logarithmic heights
of its roots, with multiplicities, satisfies
$
                   sum_alpha ht(alpha)<=ph(P)+log(N+1).
$
Indeed factor over a splitting field. The Gauss norm is
multiplicative at finite places. At infinite places the absolute
leading coefficient times $product_alpha max(1,abs(alpha))$
is the Mahler measure, bounded by the coefficient sum by Jensen.
Summing at all places cancels the leading coefficient by the
product formula. Thus summing the conjugate measures over the
$D$ embeddings costs $cost D A^r H$ in total height.

Add the measures over all final sources of type $r$. There are
only boundedly many for fixed $k$. Page fifteen now gives (4),
and the preceding bounds give (5). This proves the variation
lemma and completes the proof of (1).

#pagebreak()
= Range of the estimate

For example, take integer polynomials of degree at most $n^C$ in
a fixed number $k$ of variables, with coefficient bit lengths at
most $2^(beta n+o(n))$, $0<=beta<1/2$. Uniformly over their real
specializations,
$
           limsup M^(1/n)<=2^(1-(1/2-beta)/e_k)<2 .
$
A fixed list of transcendental constants can supply all the free
parameters. Rational functions work too, on the set where all
denominators are nonzero. Multiply all positions and charges by
the square of the product of the denominators. This is a common
positive dilation. Degrees and logarithmic heights grow by at most
polynomial factors by the bookkeeping on page seventeen.

*Dependence on the starting estimate.* One can omit the surface
interpolation argument of #ar and use only its first nine pages.
Then (3) holds with exponent $3/4$ by the same compact component
argument. Replace $e_0$ by $4/3$, and $sqrt(A)$ in the induction by
$A^(1/3)$. The rest is unchanged, giving
$
               M cost A^(1-1/(3 e_k)) (D^(k+1) H)^(1/e_k)
$
with this modified sequence. Even this version gives a strict
saving in the base for every fixed $k$ and subexponential
$d,D,H$. At $k=1$ its exponent of $A$ is $9/10$.

*Limitation.* Arbitrary real arrays can have $4n$ algebraically
independent coordinates over $QQ$. The argument gives no fixed
$k$ representation for such arrays, and the number of copies
allowed in a final source doubles at each descent. The counting
and height bounds alone do not yield a uniform base below two as
the number of unconstrained parameters increases. See also the
many-parameter example in #folds for a limitation of transferring
bounds from low-height slices.

All estimates here are mathematical arguments. This note does
not assert a Lean formalization of the descent or its applications.

#pagebreak()
= Addendum. Linear precision

#let lp = link("maxwell-linear-precision.typ")[the linear precision estimate]
The newer bound on components in #lp gives a stronger
starting point for the same descent. Use all the hypotheses and
notation of page one. Put
$
 E_0=2, quad E_j=E_(j-1)+max(2,j) 2^(j-1) quad (j>=1).
$
*Theorem.* Uniformly in the real parameters,
$
 M cost A^(1-1/E_k) (D^(k+1) H)^(1/E_k). quad (13)
$
This holds also for $c(t)$ on the compact parameter space. The
first exponents of $A$ are
$
 1/2, quad 3/4, quad 7/8, quad 19/20, quad 51/52 .
$
For fixed $k$, $d=2^(o(n))$ and $D^(k+1) H<=2^(beta n+o(n))$,
$0<=beta<1$, this yields
$
               limsup M^(1/n)<=2^(1-(1-beta)/E_k)<2.
$

*Starting estimate.* In the setting of (3) we now have
$
                       c(t) cost sqrt(A D' H').
$
As on pages two and three, discard at most $n+1$ components and
merge at the specialization. If at most one active site remains
the estimate is immediate. Otherwise let $m$ be the number of
active sites. The merged data have height at most $H'+log n$.

Select one point on each retained compact component and take
disjoint neighborhoods with positive boundary energy as on page
three. For any integer $L>=1$, the number of components of
${f<2^(-L)/m}$ meeting this selection is $cost 1+L$ by (1) of
#lp, using its normalized field size $f$ for the merged array.
This replaces $B_m (L)$ in the merger argument on pages five
to nine of #ar. The neighborhoods separate the selected points
at the initial level, and the joining paths in the open set give
the final level bound exactly as there. Its (9) therefore yields
$
                   c(t) cost 1+L+frac(A D' H',L).
$
Take $L=ceil(sqrt(A D' H'))$. This proves (13) for $k=0$.

#pagebreak()
= Descent with the new starting estimate

For $k>=1$ put $rho=M/A$, $M=c(a)$, and write
$
          X=frac(A,D^(k+1) H), quad R=2^(k-1).
$
We want $rho^(E_k) cost 1/X$. We may assume $X>=1$ by (2).
If one of the fixed slices on page four has a count above $M/8$,
induction gives $rho^(E_(k-1)) cost D^k H/A$, which suffices
since $rho cost 1$. Otherwise apply the same variation lemma.
It uses neither starting estimate in its construction.

If the center $x$ supplies a substantial atom as on page five,
use (7) and induction over $K(x)$ to get
$
 rho^(E_(k-1)) cost frac((D')^k (H+ht(x)),A)
                     cost frac(D^k H,A) rho^(-k r).
$
This suffices because $E_k>=E_(k-1)+k R$.

Otherwise bracket $x$ as on page six at dyadic step $2^(-L)$ for
$
                   L=3+ceil(D H X^(2 R/E_k)).
$
If either bracketing slice has count above $M/8$, induction
over $K$ gives
$
 rho^(E_(k-1)) cost frac(D^k dot (H+L),A) cost X^(-1+2 R/E_k).
$
Now $E_k>=E_(k-1)+2 R$ gives the desired bound by raising to
the power $E_k/E_(k-1)$.

In the remaining case take the two half-open segments excluding
$x$ as on page six. Their masses from (4) for some types $r,s$
give $rho^(r+s) L cost D H$ by (6). Consequently
$
               rho^(2 R) cost D H/L <= X^(-2 R/E_k).
$
This finishes the induction. The degree and coefficient height
costs of passing to the circles and specializing one variable
are still those on pages two and three. The same limitation for
growing $k$ remains. This strengthening is a paper result.
