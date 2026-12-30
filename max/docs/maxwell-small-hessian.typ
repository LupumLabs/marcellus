#set document(title: "A discrete logarithmic bound for small Coulomb Hessians")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let rz = link("maxwell-rank-zero.typ")[the rank-zero argument]
#let rt = link("maxwell-rational-tubes.typ")[rational tubes]
#let PP = math.bb("P")
#let grad = math.nabla
#let rank = math.op("rank")
#let ord = math.op("ord")
#let re = math.op("Re")
#let diam = math.op("diam")

= A discrete bound for the loss of two directions

Take $n>=1$ real sites $p_i$ and signed strengths $q_i$
in the counting theorem of #rz. Thus $L>=1$ and
$
            norm(p_i)<=1, quad e^(-L)<=abs(q_i)<=1 .
$
Pair distances and triangle double areas are at least
$e^(-L)$. Among any five columns $(1,p_i,p_i dot p_i)$
some four by four minor has modulus at least $e^(-L)$.
A condition on more than $n$ labels imposes no restriction.

Write $V=sum_i q_i/norm(x-p_i)$, $F= -grad V$ and
$T=D^2 V= -D F$, with the operator norm. On the
one-point compactification of $RR^3$ put
$
   [x,y]=frac(norm(x-y),⟨ x ⟩ ⟨ y ⟩),
   quad [x,infinity]=frac(1,⟨ x ⟩),
   quad ⟨ x ⟩=sqrt(1+norm(x)^2).
$
This chordal metric has diameter one.

*Theorem.* Put $M=L+log(n+2)$. There is a single
multiset $cal(C)$ of at most $D=exp(C n^(2/3) M)$ points
on this compactification such that at every real off-site
point
$
       norm(T(x)) >= e^(-D) product_(c in cal(C)) [x,c] .      quad (1)
$
Here $C$ is absolute. One may replace $n^(2/3)$ by the
crossing bound $kappa>=1$ on page two. Neither the
centers nor their multiplicities depend on the precision
at which $T$ is inspected. The centers may include
infinity and need not be zeros of $T$.

#pagebreak()
= Uniformity and immediate consequences

Use any cyclic order of the sites with at most $kappa$
edges having just one endpoint in each set
$
 {i:abs((z-p_i) dot (z-p_i))<=s},
           quad z in CC^3, quad s>=0 ,
$
using the bilinear dot product. We may always take
$kappa=O(n^(2/3))$ by page two of #rz, or $O(1)$ on
a bounded number of rationally parametrized curves of
bounded degree. We write
$
            K=kappa M, quad D=exp(C K).
$
In particular $D$ is subexponential when $K=o(n)$
and polynomial when $K=O(log n)$. The estimate requires
neither an arithmetic height bound nor a separation
from exact four-site contacts or charge resonances.

Since $T$ is symmetric of trace zero, its second largest
singular value is at least $norm(T)/2$. Consequently for
every $t>=0$, outside the same centers' chordal balls
of radius $e^(-t)$, we have
$
             sigma_2 (D F(x))>=frac(1,2)e^(-D(1+t)).          quad (2)
$
This applies to regular equilibria, however small the
third singular value. The entire set failing (2) has
a cover by at most $D$ such balls. In particular it
contains at most $D$ points mutually more than
$2 e^(-t)$ apart. There is no bound here on the number
of roots *inside one ball*. Very small singular values
and very small distances between the roots can occur
together.

We prove (1) on paper by using a holomorphic product
over the complex projected solutions, even those far
from the real sheet. The point is to use only a small
number of factors in its quantitative inverse estimate.

#pagebreak()
= The mechanism for transferring a count

Here is an abstract version of the step. Use real
parameters $P>=2$, $K>=log(n+2)$ with $log P=O(K)$,
and $N=exp(O(K))>=1$. Work in a complex parameter
polydisk of radius $1/P$ about $q$, in the maximum
norm. Outside a proper algebraic exceptional set suppose
we have locally holomorphic, possibly permuted lists
$
                      (X_j,Y_j) in CC^5 times CC ,
$
of length at most $2^n (n+1)^A$ for fixed $A$, with
$
 norm(X_j)<=P, quad abs(Y_j)<=e^(A K), quad
     op("card"){j:abs(Y_j)>=1/100}<=N.                  quad (3)
$
Use the Euclidean norm on $CC^5$. We call a parameter
outside the exceptional set good. All constants in this
step may depend on $A$ and the constants in the size
bounds.

*Product estimate.* There is a single list of at most
$N$ vectors $B_j in CC^5$ of norm at most $P$ such that,
at every good $a$ within $1/(4P)$ of $q$, every listed
$(X,Y)$ with $abs(Y)>=1/8$ satisfies
$
   product_j min(1,norm(X-B_j)) <=
              exp(C n K N) norm(a-q)_infinity .               quad (4)
$
The estimate also holds for limits of such entries along
good parameters. The lower threshold in (3) and the
larger one in (4) are fixed for convenience. The key
loss is proportional to $N$ in the logarithm, even
when the list length is exponential in $n$.

#pagebreak()
= Holomorphic comparison with a short list

Fix the marked pair $(X,Y)$ as in (4). For complex
linear forms $ell$ of norm at most $1/(4P)$ use
$
  H(b)=product_(j " at " b)
   (1-frac(Y_j^n (1+ell(X_j)),Y^n (1+ell(X)))) .
$
The product is holomorphic on the good locus. For each
entry with $abs(Y_j)<1/100$ the ratio being subtracted
is at most $2(8/100)^n$ in modulus. The contribution of
*all* these entries to the product's modulus lies between
two positive absolute constants depending on $A$, since
$
           2^n (n+1)^A (8/100)^n=O_(A)(1).
$
Each of the remaining at most $N$ factors is bounded
by $exp(O(n K))$. Thus $abs(H)<=exp(C n K N)$ uniformly,
and the removable singularities theorem across analytic
sets gives a holomorphic extension to the whole polydisk.
By $H(a)=0$ and Cauchy's inequality on complex lines,
for good $b$ within $1/(4P)$ of $q$,
$
  product_(j:abs(Y_j)>=1/100)
   abs(1-frac(Y_j^n (1+ell(X_j)),Y^n (1+ell(X))))
       <=exp(C' n K N) norm(a-b)_infinity .                  quad (5)
$
Here the left side uses the entries at $b$. We used
the lower bound on the other factors. The cost of the
Cauchy radius has been absorbed.

No enlarged power of the *whole* detector is integrated
over sign choices. Taking the $n$th power here is useful
only after obtaining (3).

#pagebreak()
= One linear form for the comparison

To lower bound (5), vary $ell$ with independent uniform
complex coefficients in disks of radius $1/(12P)$.
For each of the at most $N$ factors write
$
        b_j=Y_j^n/Y^n, quad h_j=1-b_j, quad v_j=X-b_j X_j.
$
The numerator after using the common denominator
$1+ell(X)$ is $h_j+ell(v_j)$, and
$
           norm(X-X_j)<=norm(v_j)+P abs(h_j).
$
If $P abs(h_j)>=norm(v_j)$, the numerator has modulus
at least $3 abs(h_j)/4$. Otherwise $v_j!=0$. Conditioning
on the coefficients except one at a largest coordinate
of $v_j$, the numerator is uniform on a translated disk
of radius at least $norm(v_j)/(12 sqrt(5) P)$. The
probability of modulus less than
$norm(v_j)/(100 P N)$ is at most $1/(4N^2)$.
By a union bound some form gives a lower bound of
$
                       frac(norm(X-X_j),500 P N)
$
for every factor in (5). The extra loss on multiplication
is $exp(O(K N))$.

Take a fixed sequence of good $b$ tending to $q$.
The lists of $X_j$ with $abs(Y_j)>=1/100$ have constant
length along a subsequence and, after ordering, converge
to a fixed list $(B_j)$ by compactness. The simultaneous
lower bound just proved holds for each marked pair with
this same subsequence, even though $ell$ can vary. This
gives (4) by passage to the limit.

#pagebreak()
= Projected equations and a uniform choice of frames

Return to the Hessian problem. We may assume $n$ large,
and treat bounded $n$ separately at the end. Hereafter
$P=exp(O(M))$ stands for adjustable upper bounds as in
#rz, including reciprocals when specified. Put
$
    S(v)=v v^top-frac(v dot v,3) I, quad
    E={B in CC^(3 times 3): B=B^top, "tr" B=0}.
$
Use complex linear maps $Pi:E->CC^3$ of norm at most one.
At variable complex strengths $a$, the projected equations
are
$
  sum_i frac(a_i Pi S(z-p_i),r_i^5)=0, \
    r_i^2=Q_(i)(z)=(z-p_i) dot (z-p_i)!=0.                  quad (6)
$
The sum on the positive real sheet at $q$ is $Pi T/3$.

Use the simultaneous projection tests of pages six to
ten and the generic fiber conditions of pages thirteen
to fifteen of #rz. The following additional requirement
can be made. Take ten such projections, so that their
determinants on triples of columns in $E$ give a basis
of the dual of $⋀^3 E$ with inverse norm bounded by
an absolute constant. Indeed the ten coordinate projections
in an orthonormal basis give such a system, also after
scaling them by $1/2$. Take small fixed real cubes of
complex projections around them. The selection argument
in #rz applies in each cube. For each fixed-size test
tuple the excluded volume is $O(e^(-8 M))$ after imposing
the $1/P$ margins there. There are $O(n^4)$ tuples, and
algebraic genericity costs zero volume. These choices
are made for the original $q$.

#pagebreak()
= Moving a small value to zero

At real off-site $x$ write
$
                A_i=frac(S(x-p_i),norm(x-p_i)^5).
$
At clearance at least $1/P$ as below, three columns
among the first seven have exterior
product of norm at least
$
                         P^(-1) ⟨ x ⟩^(-C).                    quad (7)
$
Indeed seven labels supply four distinct projective
directions by the absence of a collinear triple. Their
traceless squares have rank at least three by the argument
on page fourteen of #rz. Three distinct directions have
independent ordinary squares. A dependence of the
traceless squares forces the three directions to be an
orthogonal basis, which cannot hold for every triple
of four directions.

For the quantitative version, first keep clearance from
each site at least $1/P$ with a chosen sufficiently small
threshold. At smaller clearance $norm(T(x))>=1$ by the
dominant nearest term. In fact its norm is twice the
strength modulus divided by the cubed distance, while
all others together are bounded by $C n e^(3L)$ after
requiring clearance less than $e^(-L)/2$ in this latter
case. We only need (7) in the former region.

Set $s=e^(-M)/⟨ x ⟩$. Then the sites have separation and
triangle double areas at least $s$, the clearance is at
least $s^C$ for some absolute integer $C$, and
$norm(x)<=1/s$. With these relaxed constraints on just
seven sites and $x$, the maximum of the exterior product
norms has positive minimum on a compact semialgebraic
set when nonempty. As a one-variable semialgebraic
function of $s$, the minimum is bounded below by a
positive constant times a power of $s$ for small $s$.
This proves (7), with no restriction on spatial size.

#pagebreak()
= The perturbation is only in the strengths

By (7) one of our ten projections has the corresponding
determinant of projected columns bounded below by
$P^(-1) ⟨ x ⟩^(-C)$. Column norms are bounded by $P$ in
the clearance region. Solving the three linear equations
by changing just the three selected strengths gives a
complex $a$ with a positive-radical lift of $x$ solving
(6) and
$
                norm(a-q)_infinity<=
                  P ⟨ x ⟩^C norm(T(x)).                      quad (8)
$
The projection and three labels may vary pointwise.
The ten systems and their comparison lists stay fixed.

For each projection we will verify (3) on a polydisk of
radius $1/P$ about $q$. In particular if the right side
of (8) is smaller than one eighth the common polydisk
radius, (4) will be available. Otherwise
$
                    norm(T(x))>=P^(-1) [x,infinity]^C
$
already, which will suffice for (1) by including a fixed
number of copies of infinity.

There are two issues with applying the product estimate.
Analytic continuation of the full algebraic list need
not keep its affine positions bounded. Also the cyclic
test for sign choices can be arbitrarily large at
nearby complex contacts. We address both using the
same projective distance chart and a restriction of the
list that varies locally holomorphically. We spell out
which facts from #rz are needed, in particular for
complex strengths near $q$.

#pagebreak()
= A projective list away from poles

Fix one projection. On good strengths take the finite
simple fibers of (6) of constant size at most
$2^n (n+1)^C$ as on pages thirteen to fifteen of #rz.
We use
$
  (h,y,w)=frac((1,z,z dot z),norm((1,z,z dot z))),
  quad g_i=h Q_i, quad d=min_i abs(g_i).
$
There is a threshold $tau=1/P$ such that every solution
with $d<=2 tau$ is assigned locally constantly to a
four-label contact, on the locus of solutions with such
small $d$. This holds even before genericity in the
strengths. The contact labels are ordered by index.
The center $z_0$ is one of the two common complex zeros
of the first three squared distances. Put
$Delta=Q_(4)(z_0)$, with these labels written locally as
$1,2,3,4$.

We record a uniform consequence of pages eleven, twelve,
sixteen and seventeen of #rz. After shrinking the
polydisk about $q$ and $tau$ to inverse sizes $1/P$,
every such lift satisfies
$
                      P_0^(-1) d <= abs(Delta)<=P_0 d          quad (9)
$
for a fixed $P_0>=1$ of size $P$. The upper bound and
local uniqueness are the contact location result there.
It uses projections chosen to keep the two independent
columns at pairs even at infinity, after dividing a
difference by $h$. The bounded affine chart follows
because a triple cannot meet at infinity. In particular
real physical lifts are outside this range of $d$.
For such lifts, very small $d$ would require proximity
to a single site, which the projected nearest term
excludes.

#pagebreak()
= A fixed gap for each contact

For the lower bound in (9) the disk analysis in #rz
gives on the assigned lift, with $u=r_4$,
$
   d<=abs(u)^2<=P d, quad
                 Delta=u^2 H(a)+O(P abs(u)^4).
$
Here $H=1+sum_(i=1)^3 c_i (w_i^0)^2$, where $c_i$ are
the geometric coefficients of the dependence of
$z_0-p_i$, normalized by $c_4=1$. The fifth powers
$(w_i^0)^5=a_i/(a_4 b_i)$ use the analogous dependence
coefficients for $Pi S(z_0-p_i)$. All coefficients
and their reciprocals are bounded by $P$. The projection
test (6) of #rz gives $abs(H(q))>=1/P$ for every list.
The same holds with adjusted constants throughout a
polydisk of radius $1/P$, since the strengths are bounded
below and the fifth roots vary on that scale. Shrinking
$tau$ now gives (9). In particular $Delta=0$ forbids
such lifted solutions.

At any strength in this small polydisk *all* solutions
of (6) on the open radical graph are isolated. Otherwise
an algebraic curve of solutions would give a nonconstant
projective curve $[1:z:z dot z]$, since a fixed $z$ has
only finitely many lifts. On a compact normalization
a distance hyperplane must meet the curve, as on page
four of #rz. Hence $d$ tends to zero along solutions.
This contradicts (9), since there are only finitely many
fixed defects $Delta$.

#pagebreak()
= Keeping a locally holomorphic sublist

Discard, from each good fiber, just the solutions with
$d<tau$ whose assigned contact satisfies
$
                         abs(Delta)<=tau/(4 P_0).
$
By (9) they all have $d<=tau/4$. The remaining list has
$
                         d>=tau'=tau/(4 P_0^2).                quad (10)
$
These choices persist locally on holomorphic branches.
There need be no single distance band excluding roots
across all contacts. A separate gap at each discarded
contact suffices, since assignment is locally constant
in the collar.

For the retained list set
$
      X=frac((1,z,z dot z),Q_1), quad
             Y=product_(i arrow.r j) frac(1+beta frac(r_i,r_j),2),
                                                               quad (11)
$
using the original first label for $Q_1$ and the given
cycle. Use $1-2/n<=beta<=1-1/n$, to be fixed shortly.
These functions are holomorphic on the branches.
By (10), $norm(X)<=1/tau'$. This is why spatial infinity
costs no new pole in the product comparison. Also
$
                              abs(Y)<=e^(C K)
$
by charging the positive logarithms of the edge ratios
to crossings of distance levels between $tau'$ and $O(1)$.
Indeed a factor has modulus at most
$max(1,abs(r_i/r_j))$ and
$abs(r_i/r_j)=sqrt(abs(g_i/g_j))$.
The level estimate uses the actual affine point $z$,
with one common threshold rescaling by $h$.

#pagebreak()
= Uniformity of the short-list bound

The remaining assertion of (3) follows from an
intermediate estimate in #rz. Specifically pages
eighteen to twenty-three give, at good $a$ close to $q$,
$
  sum_("lifts with " d>=tau') (4 K+log abs(Y))_+
                             <=exp(C K).                     quad (12)
$
Zero factors give contribution zero. This is the
outer sum there with $tau'$ in place of the original
threshold. We give details on uniformity because here
both the parameter radius and the use of the *same*
$Y$ on all the lists are important.

Pick one bias $beta$ as on page nineteen of #rz, with
margin $2n^(-12)$ at $q$ for all tested ratios. Exterior
edge ratios at contact centers involve just two signs.
Interior ratios use the fifth-root lists at $q$.
There are $O(n^5)$ exclusions, each of length at most
$8n^(-12)$, so this is possible for large $n$.
All these tests retain margin $n^(-12)$ for the same
$beta$ at every initial $a$ in a polydisk of radius
$1/P$, by the derivative bounds on the fifth roots.
This choice works for every smaller collar.

The estimate uses signed fibers on the annuli
$1/(2n)<abs(a'_i/a_i)<2n$. These lie within the strength
bounds on page six of #rz by shrinking our initial
polydisk, since $abs(q_i)>=e^(-L)$. Contact location
on those larger annuli uses only the geometric estimates,
without a lower bound on $abs(H(a'))$. The outer average
after logarithmic subtraction is bounded by sign
averaging and Jensen on every good fiber there. At the
initial $a$ the lower bound on $abs(H(a))$ recovers
the subtraction. The stated outer bound then follows
from the annulus comparison.

#pagebreak()
= Applying the comparison

In particular (12) costs only $exp(C K)$ for any
sufficiently small fixed $tau'$ of size $1/P$. The
proof in #rz counts enabled exterior choices using
the center values of the exterior products. Its
threshold can use a sufficiently large fixed multiple
of $K$ in the logarithm since $log(1/tau')=O(M)$.
The two small roots used for recovery are inside this
new threshold once $abs(Delta)$ is sufficiently small
of size $1/P$. For larger defects the ignored logarithm
is $O(M)$. Thus the loss remains uniform. The argument
uses complex initial $a$ and the annulus in the ratios
to this $a$, with no reality requirement for (12).

Each retained entry with $abs(Y)>=1/100$ now costs at
least one in (12) for large $n$, proving (3). Increase
$P$ as needed in the product estimate, using a smaller
polydisk. The original $P$ costs on the other pages
do not depend on this last restriction.

At a real $x$ and the parameter from (8) in the smaller
polydisk, the positive-radical lift has $d>2 tau$ and
$
                Y>=beta^(n/2)>=1/4
$
for large $n$, by the arithmetic-geometric mean on
each factor followed by cyclic cancellation. Its
parameter need not be good. But this projected solution
is isolated by page ten. Conservation of local number
on the open radical graph gives approximating lifts at
good parameters as on page fifteen of #rz. They are
retained and eventually have $abs(Y)>=1/8$.
We can therefore apply (4) by passage to the limit.

#pagebreak()
= From complex competitors to fixed real centers

For each limiting vector $B_j$ of (4), choose a point
$c_j$ in the compact real region of clearance at least
$1/P$, including infinity, minimizing
$
                     norm(X(c_j)-B_j).
$
Here $X(x)$ uses (11) at real $x$ and extends at infinity
by $(0,0,1)$ in block notation. Then
$
            [x,c_j] <= C min(1,norm(X(x)-B_j))               quad (13)
$
for any $x$ in this region. Indeed $X(x)$ is a multiple
of $Z(x)=(1,x,norm(x)^2)/⟨ x ⟩^2$, with multiplier
$⟨ x ⟩^2 / Q_(1)(x)>=1/2$. Divide by the sum of its
first and last entries to recover the bounded vector
$Z(x)$. This recovery is Lipschitz on the real image,
by subtracting the two expressions before division.
The stereographic formula
$
     [x,y]^2=norm(frac(x,⟨ x ⟩^2)-frac(y,⟨ y ⟩^2))^2
             +(frac(1,⟨ x ⟩^2)-frac(1,⟨ y ⟩^2))^2
$
and the minimizing property prove (13).

Equations (4), (8) and (13) give for the chosen projection
$
 norm(T(x))>=exp(-C n K N) [x,infinity]^C product_j [x,c_j].
$
All other regions of the proof already satisfy this
bound with the product omitted. Use the union with
multiplicities of the ten lists and include the indicated
copies of infinity, rounding their number up. Extra
factors only weaken the estimate. As $N<=exp(C K)$ and
$K>=log(n+2)$, enlarging the absolute constant gives
(1).

#pagebreak()
= Bounded numbers of sites

Here is a separate argument for every bounded $n$,
including one and two. It avoids the use of three
independent strength columns. On the compactified real
space put $f=min(1,norm(T))$, extending by one at the
sites and zero at infinity. This is continuous and
semialgebraic. Continuity holds jointly for parameters
with any fixed positive lower bounds on separation and
strength moduli. One may work on a sphere in the
coordinates of the stereographic formula.

By finiteness in #rz and fixed semialgebraic complexity,
the zero sets have cardinality at most a constant $m$
depending only on the fixed upper bound for $n$. Indeed
the fibers are finite, so uniform bounds on the number
of connected components of fibers apply. The same
component bound, with a possibly larger constant, applies
to the relative local minima of $f$ on the sphere. This
set is semialgebraic by quantifier elimination. Choose
a center in each of its connected components. The
function is constant on each such component. For
instance along a semialgebraic path in it, every
interior point of the path parameter is a local minimum,
precluding any interval of strict monotonicity.

For $0<s<1$, require the input margins, including
strength moduli, to be at least $s$. On these compact
parameter sets the minimum over $m+1$ points mutually
at chordal distances at least $s$, and over the data, of
the largest of their $f$ values is positive whenever
the feasible set is nonempty. By the one-variable
semialgebraic growth bound the minimum is at least
$c s^A$ for small $s$, for some constants $c>0$ and
integer $A>=1$. We can take $c$ smaller to use the bound
on the entire range, by nestedness of the compact sets.

#pagebreak()
= A fixed choice through all precisions

Let $x$ be at distance $r>0$ from the nearest of the
chosen centers. The connected component containing
$x$ in $f^(-1)([0,f(x)])$ contains a local minimum,
hence a center. Indeed the sublevel set has finitely
many compact components, and a least point of $f$ on
one component is a local minimum. The whole connected
component of local minima through it stays at that same
value and hence lies in this sublevel component.

By continuity the distance from $x$ on the latter
component takes every value from zero through $r$.
Choosing $m+1$ equally spaced values gives points
mutually at least $r/m$ apart. Thus
$
             f(x)>=c min(e^(-L),r/m)^A
                   >=c e^(-A L) (r/m)^A.
$
Use $A$ copies of each chosen center in (1), which
is then immediate after increasing $C$, also at $r=0$.
This completes the proof in all cases.

== What the estimate does at a single point

At a finite zero $x$ of $T$, some centers must coincide
with $x$, and their total multiplicity must be at least
$ord_x T$. Indeed at nearby real points all other factors
are bounded below, while the tensor has the upper Taylor
estimate of this order. In this sense (1) is a metric
extension of a count. The sharper *cubic* order weight
at exact zeros in #rz uses a separate multiplicity
argument. The metric estimate does not assume any
equilibrium or isolation at its test points.

#pagebreak()
= A consequence for arbitrary regular equilibria

Combine (2) with the last three pages of #rt. Fix
$t>=1$ and retain isolated equilibria outside the
indicated balls. Increasing $D$ by an absolute factor,
take
$
   J=D(1+t), quad B=(1+J)(n+d+2)^(1+frac(log(d+1),log(n+2)))
$
for any integer $d>=1$. The roots have $norm(x)<=e^J$
because infinity is among the centers. We can always
add it once. They also have clearance at least $e^(-J)$,
since a sufficiently close site would dominate the
force. The strength and geometric requirements there
hold with $J$ in place of $L$, and
$sigma_2 (D F(x))>=e^(-J)$.

Consequently, except for $B^C$ such isolated roots,
the following two assertions hold simultaneously. As
there, choose a largest absolute two by two derivative
minor and solve the corresponding two force components
locally for those two coordinates as functions of the
remaining coordinate $s$, centered at the root. Use the
resulting graph over $[-r,r]$ with
$r=exp(-C_0 (J+log(n+2)))$ for a sufficiently large
absolute $C_0$.

+ The remaining force component has absolute value
  below $exp(-B^(C_1))$ over this whole graph.
+ The graph is farther than $exp(-B^(C_1))$, in
  Hausdorff distance, from every rational arc of
  coordinate degrees at most $d$. Such an arc is
  parametrized on a compact real interval without poles.

Here $C_1$ is the fixed sufficiently large constant
in that result. This statement includes every regular
root outside the balls and the stated exceptions.
Both the count and the logarithmic precision are
subexponential if $K+log(1+t)=o(n)$ and
$log(d+1)=o(sqrt(n log n))$. They are polynomial for
$K=O(log n)$ and $d,t$ polynomial in $n$.

#pagebreak()
= A limitation already at four charges

Even for fixed well-spaced sites with comparable
*positive* strengths, a single ball can contain distinct
regular equilibria at arbitrarily small separation and
with arbitrarily small Hessian. Use the four vertices
of a regular tetrahedron on the unit sphere and fix
one vertex $e$. Give this vertex strength $1-delta$,
the others strength one, with $delta>0$ small. Along
$u e$, rotational symmetry about $e$ gives a field
parallel to $e$. The potential at $delta=0$ has expansion
$
    frac(1,1-u)+frac(3,sqrt(1+2u/3+u^2))
                =4+frac(20,9)u^3+O(u^4).
$
The quadratic term vanishes. In particular after
$u=sqrt(delta) v$, dividing the derivative with respect
to $u$ of the perturbed potential by $delta$ gives
$
                frac(20,3) v^2-1+O(sqrt(delta))
$
with the estimate also for first derivatives on bounded
$v$ intervals. The two simple limiting roots therefore
give two nearby distinct equilibria. Both are regular
since the axial Hessian eigenvalue is nonzero and the
two transverse eigenvalues agree by the rotation of
order three. They are each minus half the axial value
by harmonicity. All three eigenvalues tend to zero.

This example does not rule out a bound on the number
in each ball. It shows why the fixed-center estimate
alone cannot pay for every regular root by attributing
it to a separate center at a prescribed scale. Bounding
the populations of the small-Hessian balls and the
exceptional graphs on page seventeen are different
remaining problems.
