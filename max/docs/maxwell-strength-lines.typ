#set document(title: "A short list of charge directions for every Coulomb array")
#set page(paper: "us-letter", margin: (x: 0.84in, y: 0.72in), numbering: "1")
#set text(size: 12.6pt, lang: "en")
#set par(leading: 0.65em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let gr = link("maxwell-graph.typ")[graph estimate]
#let co = link("maxwell-conditioning.typ")[box and shell cover]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"

= A short list of charge directions

Place $n>=2$ distinct sites $p_i$ in $RR^3$ and give them
nonzero signed strengths $q_i$. For $u in [1/4,1/2]^n$
let $Z_u (s)$ count the isolated zeros off the sites of
$
 F(x;s)=sum_i q_i (1+s u_i) frac(x-p_i,norm(x-p_i)^3),
                       quad -1<=s<=1 .
$
Only the scalar $s$ varies. The strengths stay within a
factor two of their initial magnitudes and keep their signs.

*Theorem.* For each $n$ there is a list of at most $C n$
directions with dyadic entries of at most $C n$ bits.
The same list works for every array of sites and strengths.
For each array at least three quarters of the list satisfy
the following estimate simultaneously at all integers
$m>=C log n$.
$
 {s: Z_u (s)>C n m^3} quad "is covered by" quad
 C n m^3 " intervals of length at most " e^(-c m).            quad (1)
$
In particular, on every interval of length $ell>0$ in
$[-1,1]$, the mean count is at most
$C n(1+log(n/ell))^3$. All constants $C,c>0$ are absolute
and can change from line to line.

Thus if an array attains at least $e^(a n)$ isolated zeros for a
fixed $a>0$, retaining even half this count along these directions
requires a set of parameters of doubly exponentially small length.
There is no exclusion of the original parameter $s=0$ in (1).
A covering interval can contain it. The maximum at a prescribed input remains open.

This paper argument uses rational approximation in the #gr.
We need control of the *number* of exceptional intervals, and of
how the exceptional directions vary with the entire input.
The construction of the list is probabilistic. Pages fifteen
and sixteen give an optimal order for a discrete variant.

#pagebreak()
= Polynomial changes with prescribed values

Here is the version we prove. Choose integers $n>=2$, $D>=1$.
Take any nonzero signed scales $q_i$ and polynomials $b_i,h$
of degrees at most $D$, with real coefficients and absolute
values at most one on $[-1,1]$. Use strengths
$
                      q_i (b_i (s)+h(s) u_i).                quad (2)
$
A zero strength is allowed in this version. We continue to
exclude all the original sites.

There is a list depending only on $n,D$, of length at most
$C n D$ with entries in $[1/4,1/2]$ of at most
$C(n+log(D+1))$ dyadic bits. For any data above at least three
quarters of the directions satisfy, for every integer
$m>=C log(n D)$,
$
 {s: abs(h(s))>=2^(-m/16), Z_u (s)>C n m^3}
  subset union_(l=1)^(ceil(C n D m^3)) I_l ,
  quad abs(I_l)<=e^(-c m).                                   quad (3)
$
We use $Z_u$ also for the count with (2). On the same
directions and for $m<=2^n$ we may include parameters above
the threshold having a singular isolated zero. The intervals
are closed and can depend on the data, direction and order.

For instance $h=1-s^2$ and affine interpolation by $b_i$
allow any two prescribed endpoint arrays at the same sites,
after choosing the scales. Higher order zeros of $h$ preserve
derivatives as well. With $b_i=1,h=s,D=1$ one additional
interval covers the missing parameters, giving (1).
With $h=1$ there is no missing interval.

For the mean estimate, (1) bounds the relative length in
any interval of length $ell$ by $C n m^3 e^(-c m)/ell$.
Sum over successive doubled orders starting at
$ceil(C'(1+log(n/ell)))$. Each band contributes at most the
next count threshold times this relative length, giving the
claim. Counts are measurable by semialgebraicity, or use the
compact witness argument of the #gr.

#pagebreak()
= Three elementary counting facts

We include the estimates needed for uniformity in the real
coefficients. For $s_0$ real polynomials of degrees at most
$b>=1$ in $k>=1$ variables, the total number of connected
components of all realizations of their signs, zeros included,
is at most
$
                       (C (s_0+1)b)^k .                      quad (4)
$
First count components of the complement of a single polynomial
zero set of degree $a$. Choose any finite list of points in
distinct components and a ball of radius $R$ containing them
in its interior. Multiply the square of the polynomial by
$R^2-norm(x)^2$. The resulting function is positive at the
points, zero on each component boundary in the closed ball.
A sufficiently small perturbation by
$epsilon sum_i x_i^(2a+3)$ still attains a maximum in the
interior of each selected region. The critical equations
express $x_i^(2a+2)$ by lower total degrees. By reduction
and interpolation at distinct points, as on page four of the
#gr, there are at most $(2a+2)^k$ such maxima.

For general signs take a finite sample again and a common
ball. Keep all strict signs at the sample at distance
greater than $2 delta$ from zero in value. Replace a positive
sign by $P>delta$, a negative one by $P< -delta$ and a zero
by $abs(P)<epsilon<delta$. Points in distinct components for
one sign pattern stay separated inside the ball for small
enough $epsilon$. Otherwise the corresponding closed conditions
in the closed ball would connect them for arbitrarily small
$epsilon$. The nested compact connected components containing
the first point would then have a connected intersection
containing both in the original sign set. This is impossible.
The open regions for different patterns are disjoint.
Use the complement estimate for the product of the sphere
equation and all four level equations per polynomial. Omit
constant tests. This proves (4).

#pagebreak()
= Projecting intervals and eliminating variables

*Separated degrees.* Suppose a set in $(w,s)$, $w in RR^d$,
$s in [-1,1]$, is given by a bounded number of polynomial
sign tests, with $d<=3$, degrees $O(m)$ in $w$ and $O(D)$
in $s$, where $m,D>=1$. Its projection onto $s$ has at most
$
                            C D m^d                          quad (5)
$
connected components. It suffices to work with $w$ in a
bounded open box containing any chosen finite sample of
witnesses, and with $-1<s<1$, adding two endpoints.
Rescale the box to $(-1,1)^d$. Write $L=max(m,D)$.
Substitute a Chebyshev polynomial of order $floor(L/m)$
in each box coordinate and of order $floor(L/D)$ in $s$,
restricting all new variables to $(-1,1)$. Over this open
target box there are
$floor(L/m)^d floor(L/D)$ disjoint copies, separated by
the excluded extrema. Each copy maps homeomorphically
onto the box. The new total degrees are $O(L)$. Apply
(4) and divide by the copy count. Projection preserves
connectedness, proving (5).

*Fixed number of quantified variables.* Start with a Boolean
combination of $S$ polynomial sign tests of degrees at most
$b>=1$, and quantify a bounded number of individual variables
in any order. There is a list of $(S b+1)^C$ polynomials
of degrees at most $(S b+1)^C$ in the remaining variables
such that truth is constant on each connected realization
of their signs. The constants do not depend on the number
of remaining variables.

Here are details of the projection argument. For one last
variable include all coefficients, and for each possible
actual degree include tests giving the degree of the gcd
of each nonconstant polynomial with its derivative and
of every pair of nonconstant polynomials. For the latter
tests use ranks of Sylvester matrices of the corresponding
truncations. Constant nonzero derivatives have gcd of
degree zero with the polynomial.

#pagebreak()
= Why the projection bounds are uniform

For polynomials $P,Q$ of degrees $a,b$ in the last variable
the Sylvester matrix represents $(A,B) mapsto A P+B Q$
for $deg A<b$, $deg B<a$. Its kernel dimension is the
gcd degree by dividing by that gcd. To test rank at least
$l$ use one polynomial, the sum of the squares of all
$l$-rowed minors. The number of tests and their degrees
increase at most polynomially in a single step. We need no
estimate on the size of expanded coefficient lists.

Over a connected set with constant projected signs, the
degrees and numbers of distinct complex roots of the
nonzero polynomials are constant. Locally each distinct
root therefore moves continuously with its multiplicity,
by continuity of the multiset of roots. A real root stays
real by conjugation. Coincidences between two polynomials
also persist locally, since any loss would decrease their
gcd degree and separate roots cannot meet locally.
The ordered union of the real roots consequently gives
continuous sections, with constant incidences. On the
sections and intervening open strips, including the two
unbounded ones, signs are constant by connectedness.
Identically zero polynomials have already been detected.
If there are no sections use the whole cylinder.
Each piece projects onto the entire connected set.
This proves the assertion by successive projection and
lifting, evaluating each quantifier on such a stack.

In particular in a fixed number of free variables the
boundary of the truth set is contained in these polynomial
zero sets after discarding identically zero polynomials.
The volume within distance $epsilon<=1$ of that boundary
in a fixed cube is at most $(S b+1)^C epsilon$. Indeed
use the translated grid proof on page five of the #gr
in dimensions at most three. We only use this volume
estimate in those dimensions. Also the fraction of a
regular grid of cell centers inside a fixed cube satisfying
the formula differs from the uniform probability by at
most $(S b+1)^C$ times the mesh, for a cube of fixed
positive side length. Only cells meeting the boundary
can contribute to the difference.

#pagebreak()
= Spatial charts with few input parameters

Work in orthonormal coordinates in the affine span of the
sites, of dimension $r$. There solve the $d=r$ tangential
equations. If $r=2$ use a second problem in $d=3$ dimensions
off the plane. When $r=1$ a zero off the line lies on a
circle of zeros. The listed problems therefore contain
all isolated zeros. Their matrices of columns $x-p_i$
have full row rank by taking column differences.

Use the #co in each spatial space. We recall the chart
construction of pages two and three of the #gr, with one
change of radii to keep the number of real parameters
linear in $n$. Fix a polyhedral norm $L$ in each dimension,
the maximum of a fixed finite list of linear forms, with
$
               norm(v)<=L(v)<=1.01 norm(v).
$
For example take a sufficiently fine symmetric net of
unit vectors for the forms and scale up by $1.01$.

On a box about $a$ use $x=a+T w$, $norm(w)<=1/10$,
$T=min_i norm(a-p_i)$, and $R_i=L(a-p_i)$.
On a shell about $a$ use $x=a+t e$, $e$ a unit vector,
$t>0$. The inner sites have $norm(a-p_i)< t/10$ and
the others have $norm(a-p_i)>10t$. Use $R_i=t$ for inner
sites and $L(a-p_i)$ for the rest. As in the graph proof,
$e$ is given by two stereographic charts with bounded
parameters $v$ and $w=(v,t)$, using the two directions
when $d=1$. Then
$
 z_i=norm(x-p_i)^2/R_i^2-1, quad
            (0.9/1.01)^2<=1+z_i<=1.1^2 .
$
In particular $abs(z_i)<=0.22$.
The inner labels for a shell can be specified by one
distance threshold at its center. One lower and one
upper bound on $t$ suffice for the shell itself.

#pagebreak()
= Bounded coordinates

Put $A_i=q_i (x-p_i)/R_i^3$. The chart supplies a list
$U(w)$ of bounded rational functions of bounded degrees,
with a common denominator of bounded degree and $D U$
of rank $d$. The length is bounded by an absolute constant.
There is a basis $I$ of $d$ columns such that
$
                    A_i=sum_(j in I) a_(j i) A_j ,
$
where all $a_(j i)$ and $z_i$ are bounded-degree polynomials
in $U$ with bounded coefficients.

Indeed start with $w$ on boxes or $v,t/(1+t),e$ on shells.
Include the largest inner ratio $norm(a-p_i)/t$ and
largest outer ratio $t/R_i$ on shells, setting absent
maxima to zero. These give the assertion for $z_i$ by
expansion. Choose a largest absolute basis minor in the
common span of the augmented columns
$
               (q_i/R_i^3)(1,p_i-a).
$
Only one candidate per number of inner columns is
needed across a shell, by the power of $t$ in each
minor. Cramer coordinates in this basis $J$ are bounded
by one. Their nonconstant types are constant multiples
of $t^3,t^(-3)$. For each type include its largest
absolute prefactor times the power in $U$. Upon projecting
to the $A_i$, take $I=J$ off the plane. In the span
choose a largest minor from the projected $J$ and append
the coordinates of the single omitted column to $U$.
This proves the assertions by substitution.

There are $O(n)$ charts with an absolute number of sign
tests of bounded degrees in $w$ per chart, since there
are only a bounded number of candidate bases to compare.
We include ties. Exhaust each chart by compact sets $K_L$
as on page six of the #gr. Here $L$ as a subscript
is an integer cutoff, shared across charts. Bound all
coordinates by $L$ and strengthen strict polynomial
inequalities $P>0$ to $P>=1/L$, using squares to express
nonzero denominators. Discard constant tests.

#pagebreak()
= Approximating the solved equations

Write $c_i=b_i (s)+h(s)u_i$, so $abs(c_i)<=3/2$.
Freeze $u$ outside $I$. The field equations are
$
 c_I=Phi(w,s), quad
 Phi_j =-(1+z_j)^(3/2)
    sum_(i in.not I) c_i a_(j i) (1+z_i)^(-3/2).
$
Replace the two scalar powers by their Taylor polynomials
of order $m$ to get $Psi$. As functions of the list $U$,
the exact functions and their first derivatives have size
$O(n)$, with errors $O(n 2^(-m))$. Indeed the coefficients
of the scalar series have modulus at most $2^k$ at order
$k$ and $2 dot 0.22<1/2$.

With $H$ running over $d$-entry sublists put
$
 J_0=(sum_H (det D_w U_H)^2)^(1/2)>0, quad
                         eta=C n^3 2^(-m).
$
On every chart $integral J_0 dif w<=C$ by the graph
estimate, page four. Each rational sublist has bounded
image and bounded multiplicity on its regular part by
the degree bound. For $Phi_t=(1-t)Phi+t Psi$, $0<=t<=1$,
Cauchy–Binet and multilinearity give
$
 norm(Phi_t-Psi)<=eta, quad
 abs(det D_w Phi_t-det D_w Psi)<=eta J_0 .                     quad (6)
$
Here the homotopy variable is independent of the shell
coordinate. The approximation $Psi$ has degrees $O(m)$
in $w$ after clearing denominators, and degree at most
$D$ in $s$. The same degree bounds up to fixed factors
hold in the tests below, since the denominators are
independent of $s$.

We also use the augmented equations with basis $J$
on charts in the span when $r<3$. These are given by
zero sum of the augmented columns with weights
$c_i (1+z_i)^(-3/2)$. Solve for $c_J$ by the same formula
using the augmented Cramer coordinates. This gives
$d+1$ outputs and the same value error in (6).

#pagebreak()
= The exceptional sets on a compact chart

For the ordinary problem let $B_s$ be the union of
the boundary of $K_L$ and the points in $K_L$ with
$
                    (det D_w Psi)^2 <= eta^2 J_0^2.
$
We may enlarge the boundary to the union inside $K_L$
of the nonconstant defining equalities, a null set.
For the augmented problem let $B_s=K_L$.
Write $I'$ for the output indices, either $I$ or $J$,
and $l$ for their number, always at most three.
Declare $s$ exceptional on this chart if
$
 abs(h(s))>=2^(-m/16), quad
 exists w in B_s , quad norm(c_(I')-Psi(w,s))<=eta .              quad (7)
$
This compact projection has at most $C D m^d$ interval
components by (5), allowing points. One may clear all
denominators in the tests using even powers.

For $s$ above the threshold and outside (7), all ordinary
solutions on $K_L$ are regular and there are at most
$C m^d$. Indeed by (6) no solution in the homotopy is
singular or on the boundary. Compactness and the implicit
function theorem preserve the count. At the polynomial
end use the regular rational fiber bound on page four
of the #gr. At the exact end, differentiating the solved
equations gives regularity in the current spatial space
since the selected columns are invertible and the chart
coordinates have nonsingular derivative.

The augmented test excludes simultaneous vanishing of
the field and $sum_i q_i c_i / norm(x-p_i)^3$ in the
span by the value error. This last sum multiplies the
identity on the normal block of the spatial derivative
and the mixed blocks are zero. Thus outside the union
of the exceptions all counted solutions on the compact
charts have nonsingular ambient derivative.

#pagebreak()
= A rare event for one chart

Fix the input including $K_L$. Freeze all direction
coordinates outside $I'$ at arbitrary allowed values.
For fixed $s$ the image $Psi(B_s,s)$ has $l$-dimensional
volume at most $C eta$. In the ordinary problem use change
of variables, the boundary null set and
$integral J_0 dif w<=C$. In the augmented problem the
image has measure zero by the dimension difference.
These are compact sets. Within a fixed cube their
$eta$-neighborhoods have volume at most $C m^C eta$
for $eta<=1$. Indeed the image is given by quantifying
at most three variables in a bounded number of degree
$O(m)$ tests at fixed $s$. Apply page five to its
boundary. Points outside the image have their nearest
image point on that boundary.

Choose the $l$ remaining direction coordinates uniformly
in their cube. At any fixed $s$ satisfying the first
test in (7), the output $c_(I')$ has density at most
$4^l 2^(l m/16)$. Consequently the expected length of
the set (7) is at most
$
                       C m^C n^3 2^(-13m/16) .
$
Declare the direction bad for this chart, cutoff and
order when (7) contains a closed interval of length
$2^(-m/4)$. By Markov its conditional probability is
at most $C m^C n^3 2^(-9 m/16)$.

Crucially we can now use the grid estimate on the
*direction event*. Express it by an existential interval
start in $[-1,1-2^(-m/4)]$, then for every parameter
in that interval impose (7), including its existential
witness. The number of quantified variables is bounded.
On a uniform grid of $2^B$ cell centers per direction
coordinate, the conditional probability is thus at most
$
                 C m^C n^3 2^(-9 m/16)+(m D+1)^C 2^(-B) .    quad (8)
$
We can average over the other grid coordinates. Testing
the grid at each $s$ before applying Markov could cost
an additional $2^(m/4)$ in the mesh error.

#pagebreak()
= How many patterns can the bad sets realize?

Take $R$ fixed candidate directions. For a fixed order
$m$ we need the pattern of which candidates are bad
on at least one chart. The data, charts and common
cutoff may all vary. The same question can be asked
for the union of bad events over an arbitrary *fixed*
set of orders up to $M$. The number of resulting subsets
of the $R$ candidates is at most
$
                      (C R n D M)^(C n D).                   quad (9)
$
We detail the parameter count, since an independent
real scale at each site of each box would spoil it.

Store the positions, strengths, polynomial coefficients
and one cutoff. In addition give each chart a bounded
number of real parameters, including the center, bounds,
the coefficients of its list $U$ as rational functions,
and the basis data and constants needed to normalize
the Cramer coordinates. The compact tests in $w$ have
bounded number and degree and can themselves be stored
by their coefficients. The coordinate systems for the
spatial spaces can also be supplied. We use $O(n D)$
real parameters in all. The choices of chart types and
basis indices cost at most $(C n)^(C n)$ possibilities.
For shells the inner labels and for boxes and shells
the active forms in the polyhedral norms are fixed
by signs of $O(n^2)$ polynomials of bounded degrees.
Use any consistent tie rule. By (4) this costs at most
$(C n D)^(C n D)$ possibilities.

Fix those choices. In the tests for (7), the functions
$z_i$ can now be written rationally from $x,p_i,R_i$
without additional radicals. Likewise the coefficients
$a_(j i)$ can be taken directly by Cramer's rule using
the selected basis, with one independent row choice
for the augmented span if needed. All these expressions
have bounded degrees before taking Taylor polynomials.
For $Psi$ use these expressions for the *values*,
differentiating the same rational expressions in $w$.
They agree as identities wherever denominators are
nonzero, so (6) still uses the bounded list description.

#pagebreak()
= Sampling uniformly over all inputs

After sums and clearing denominators, the tests defining
the direction event have total degrees at most
$(n D M)^C$ in the stored data and the quantified variables.
Even multiplying a separate denominator of degree $O(m)$
for each site has this cost. The number of tests before
projection is bounded for each chart and order. Project
for every candidate, chart and order separately as on
page four. Pool the resulting lists. The total number
of polynomials and their degrees are at most
$(C R n D M)^C$. On each connected sign component the
candidate pattern is fixed. This proves (9) by (4),
including the discrete choices. The estimates on bad
probability are needed only for actual chart descriptions.

We give the sampling detail for rare events. Consider a
family of subsets of a finite probability space, each
of probability at most $e^(-a)$, $a$ sufficiently large.
Suppose its number of patterns on $R$ sampled points is
at most $(P R)^k$, with $log P<=C_0 a$. Take $N$ independent
samples with $log N<=C_0 a$. Then
$
 Pr("some set hits at least " N/8 " samples")
          <= 2 (P R)^k (N/R)^(N/8),
       quad R=ceil(N e^(a/2)),                               quad (10)
$
provided $R e^(-a)<=1/2$.
Indeed add $R-N$ independent samples. Given a witnessing
set from the first $N$, with probability at least one
half the rest miss it. Randomly permuting the full sample
preserves its law. Conditional on the sample, each
pattern with at least $N/8$ hits must fit entirely among
the first $N$ positions. If it has $j<=N$ hits the
probability is at most $(N/R)^j$ by sampling without
replacement. Take the union bound.

For $N$ a sufficiently large constant times $k$, and
$a$ sufficiently large in terms of $log N$, the right
side is less than $1/4$. The required factor in $N$
depends only on $C_0$. We use this estimate twice.

#pagebreak()
= Two ranges of orders

Use powers of two from $A log(n D)$ through $2^(n+1)$,
with $A$ a sufficiently large absolute constant. Omit
empty ranges. Split these orders into two groups at
$m=B_0 (n+log(D+1))$, with fixed large $B_0$. For each
group take the union of the bad events over its orders
and all the charts for the input and cutoff. By (8)
we can choose
$
                     B=ceil(B_1 (n+log(D+1)))
$
so the probabilities for the two groups are at most
$e^(-a)$ respectively with
$
       a=A' log(n D), quad a=B'_0 (n+log(D+1)).
$
Indeed there are $O(n)$ charts, at most $n+2$ orders
and $m<=2^(n+1)$. The exponential in (8) absorbs any
fixed power of $m$. The constants $A',B'_0$ can be
made arbitrarily large by increasing $A,B_0$ respectively
and then $B_1$.

For (9) in the first group $M<=B_0 (n+log(D+1))$, and
in the second $M<=2^(n+1)$. Thus $k=C n D$ works in
(10) with $log P=O(a)$ in both cases. More explicitly
one can first take $A=B_0$ large with $A',B'_0$ a
fixed small fraction of it. The ratios $log P/a$
then have absolute bounds independent of this choice.
Take $N=ceil(C' n D)$ with a sufficiently large absolute
factor in (10), and enlarge $A=B_0$ further if necessary
for $a>=4 log(2 N)$ in each group.

Draw $N$ independent directions from the product grid.
With positive probability no input and cutoff has as
many as $N/8$ bad directions in either group.
Fix such a list. This gives the simultaneous fraction
claimed in (3), for now on the compact charts and the
sampled orders. Cell centers have the asserted bit cost.
The argument counts list positions throughout.

#pagebreak()
= Passing to the entire line

Fix the data. As the common cutoff tends to infinity,
some subset of at least three quarters of the finite
list is good along an unbounded subsequence. For each
such direction and each sampled order, the exceptional
sets on the compact charts are covered in total by
$C n D m^3$ closed intervals of length at most
$2^(-m/4)$, by (5) and the definition of bad. Pad the
list with points if needed and pass to limits of endpoints.

At any parameter meeting the threshold outside the
limiting intervals, every finite sample of isolated
zeros is eventually in the compact charts, and outside
all their exceptional sets in parameter. The estimates
on page nine give at most $C n m^3$ points, all regular.
This proves (3) on the sampled orders. Round a requested
$m<=2^n$ up to the next power of two. The threshold on
$abs(h)$ only decreases and the cost in the count and
number of intervals is at most a factor eight.

For $m>2^n$ the count bound is automatic. For example
the #link(pm+"Challenge/Degree.lean")[degree bound]
gives $C 2^n n^3$ for nonzero strengths with at least
three active sites. Drop zero strengths, since excluding
an additional finite set of sites cannot create isolated
zeros elsewhere. With two active sites any zero must
lie on their line and squaring the magnitude equality
gives a bounded count. With at most one active site
there are no isolated zeros.

== What is still needed

For $D=1$ there are just $O(n)$ available perturbations,
and even the choice of the useful fraction can depend on
the data. If one could retain a fixed fraction of a
maximum on a set of length at least $exp(-n^C)$ on one
of the good lines, (1) would give a polynomial bound.
A length at least $exp(-exp(o(n)))$ would suffice for
a subexponential one. The interval estimate gives no
such lower bound. It applies also to configurations
with very small stability neighborhoods.

#pagebreak()
= Discrete choices at a prescribed scale

For $0<epsilon<=1$ one can choose a list of at most
$C n$ dyadic directions in $[1/4,1/2]^n$ of bit cost
$O(log(n+log(1/epsilon)))$ per entry, with this property.
For every array, at least three quarters of the changes
$
                         q_i mapsto q_i (1+epsilon u_i)
$
make every isolated zero regular and give at most
$C n(1+log(n/epsilon))^3$ isolated zeros.
At inverse polynomial scale the entries thus have
logarithmic bit cost.

Indeed run the proof with $D=1$, $b_i=1$, $h=epsilon$
and a single order $m=ceil(C log(n/epsilon))$, even if
$m>2^n$. In (8) take $B=ceil(C' log(n m))$ so that
the sum of the bad probabilities over all charts is at
most $(n m)^(-A)$ for a sufficiently large absolute $A$.
This is possible by first increasing the factor in $m$.
Then (9) and (10) with $M=m$ and $a=A log(n m)$ give
the same fraction on a list of length $O(n)$. On a good
chart the exceptional set is empty because (7) is now
independent of $s$ and $epsilon>=2^(-m/16)$. Pass to the
exhaustion as before.

== A lower bound for regularity

For *every* list of $k$ strictly positive multiplier
vectors of length $n>=9k$, there are distinct sites and
positive initial strengths for which *each* listed change
has a singular isolated equilibrium. Thus the order of
the list length above is necessary even if the goal is
just one choice with regular isolated roots. This lower
bound uses the regularity requirement. It gives no lower
bound of that order for the count alone.

We construct one group of nine sites per vector. First
consider the following unit vectors about the origin.
At each height $z=1/2,-1/2$ take the four vertices of
a horizontal square on the unit sphere. Use azimuths
$l pi/2$ on top and $pi/4+l pi/2$ below, $0<=l<4$.
Add the north pole.

#pagebreak()
= Nine positive charges per choice

Use weight three at each upper vertex, five at each
lower vertex and four at the pole. The dipole and the
traceless quadratic moment vanish. Indeed by the rotations
only the sums of $z$ and $P_2 (z)=(3z^2-1)/2$ matter,
and these are zero. The eight rows of dipole and
traceless quadratic moment have rank eight. To see this,
a linear plus harmonic quadratic form vanishing at the
sites has first angular coefficients proportional to
$A+B z$ and $C+D z$ on the rings after dividing out
the horizontal radius. The four samples separate both
of these from the constant and second harmonics.
They vanish at both heights. The two square orientations
then kill respectively the cosine and sine coefficients
of order two. The constant modes on the rings force the
coefficients of $z$ and $P_2 (z)$ to vanish too.

These eight rows give the field and its symmetric
traceless derivative at the center up to fixed invertible
row changes. The leading nonconstant term of the Coulomb
potential there is a nonzero multiple of
$
                  5 Z^3-3 Z (X^2+Y^2+Z^2).
$
Indeed the cubic is harmonic and invariant under a
quarter turn. Its value on the unit vertical axis is
the sum of $P_3 (z)=(5z^3-3z)/2$ with the above weights,
equal to $15/2$. Its gradient has no real zero on
the unit sphere, by the two horizontal equations
$X Z=Y Z=0$ and the vertical equation
$2 Z^2=X^2+Y^2$. This last nonvanishing persists under
small coefficient changes and ensures isolation.

Translate the groups far apart, also keeping any extra
sites far away with fixed positive strengths. At each
center impose the eight equations after applying its
own listed multiplier vector. In the limit of infinite
separation this linear system in initial strengths is
block diagonal. Divide the nine weights of each group
by its own multipliers and fix one weight per group
so the other eight columns are independent. For all
sufficiently large separations the remaining square
system has a solution approaching these positive weights.
The cubic coefficients converge too. Each prescribed
center is therefore an isolated zero with zero derivative
for its assigned change, as claimed.
