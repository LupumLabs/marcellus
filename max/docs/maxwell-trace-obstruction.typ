#set document(title: "The complex Coulomb degree and optimal bounds for transferred traces")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.2pt)
#let avg = math.op("Avg")
#let chevall = "https://stacks.math.columbia.edu/tag/054K"
#let eps = "https://arxiv.org/pdf/2609.03965#page=1"
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let axis = "maxwell-axis-obstruction.typ"
#let ann = "maxwell-annulus.typ"

= The complex Coulomb degree

Fix $n>=1$ distinct real sites $p_i in RR^3$. Count all complex
lifts $(x,r) in CC^3 times (CC without {0})^n$ of
$
  r_i^2=Q_(i)(x):=(x-p_i) dot (x-p_i), quad
  sum_i a_i (x-p_i)/r_i^3 = 0 . quad (1)
$
The dot product is bilinear. Use $norm(x)^2=sum_k abs(x_k)^2$
for the complex Euclidean norm. Strengths $a_i$ are complex and nonzero. A simple
lift has invertible spatial derivative after solving locally for
the distance roots $r_i$. Equivalently the full square system
has invertible derivative, since $2r_i != 0$.

*Degree theorem.* Assume no three sites collinear, no four
coplanar and no triangle of sites right-angled. On a nonempty
Zariski open set of strengths all lifts are simple and their
number is
$
 8 D_n=2^n (n-1)(9(n-1)^2-9(n-1)+16). quad (2)
$
At arbitrary sites and strengths the number of simple lifts
is at most $D_n$. For $n=1,...,7$ these numbers are
$
            0, 8, 68, 420, 1984, 7840, 27456 .
$

Negative exponents of two have their usual rational meaning.
The first part of this note proves (2) by degenerating all but
one strength. It yields an all-sign bound for isolated real
roots. The second part shows a limitation even for tests
normalized by a direct estimate on their *full trace* over all
lifts. With three extra sites, at all transferred real roots
simultaneously, the best asymptotic gain against the constant
test is exactly $D_n/D_(n-3)$. This tends to eight. The degree
and trace arguments here are paper proofs.

#pagebreak()
= One fixed strong charge

The one-site case is immediate. For $n>=2$, label the sites
$0,...,n-1$ and write
$
       a_0=c_0, quad a_i=h^6 c_i quad (1<=i<n),
       quad h -> 0^+, quad c_i -> 1.
$
Allow complex $c_i$. The scale $h^6$ makes the changes of
variables below use integer powers of $h$. We will count all
lifts for $h$ sufficiently small and $c$ sufficiently close to
the all-ones vector, uniformly and without any genericity
restriction on these parameters.

Put $m=n-1$. The three contributions will be
#align(center)[
#table(columns: (auto, auto), inset: 7pt, stroke: 0.5pt + luma(175),
  [Limiting location], [Lifts],
  [One of the $m$ weak sites], [$4 dot 2^(n-1) m$],
  [Two weak squared distances vanish], [$2 dot 3^2 dot 2^(n-2) binom(m,2)$],
  [Three weak squared distances vanish], [$2 dot 3^3 dot 2^(n-3) binom(m,3)$],
)]
Their sum is (2). In the last two rows the limiting point is
off all sites. The second row requires the point to lie in the
complex plane spanned by the two sites and the anchor $p_0$.
In particular, an argument retaining only triple contacts and
ordinary site limits would already miss 36 lifts for $n=3$.

To justify exhaustion, consider any sequence of parameters as
above and any lifts at those parameters. We repeatedly take
subsequences. Write
$
              lambda_i=a_i/r_i^3, quad
              sum_i lambda_i p_i = (sum_i lambda_i) x .
$
We first exclude unbounded $x$ and then classify the finite
limits, including the scales of the vanishing distance roots.
Each limit in the resulting charts will be a simple zero.

#pagebreak()
= No escape to infinity

Suppose $rho=norm(x) -> infinity$. If $abs(x dot x)/rho -> infinity$,
then $frac(Q_(i)(x),Q_(0)(x)) -> 1$ for every $i$.
It follows that $lambda_i/lambda_0 -> 0$ at the weak sites.
Dividing the balance by $lambda_0$ would keep $x$ bounded.

Otherwise pass to a subsequence with
$
    x/rho -> X, quad (x dot x)/rho -> w, quad
    norm(X)=1, quad X dot X=0 .
$
Then $frac(Q_(i)(x),rho) -> w-2 X dot p_i$. At most two of these
limits can vanish. Three would make $X$ perpendicular to two
independent real directions. A nonzero multiple of a real
vector cannot have vanishing bilinear square.

Divide all $lambda_i$ by their largest modulus and take limits
$mu_i$. The weak labels with nonvanishing limiting $Q_i/rho$
drop out, since there $abs(r_0/r_i)$ stays bounded. Hence the
support of $mu$ has size at most three, including at most two
weak labels, and $max_i abs(mu_i)=1$. The normalized balance
gives
$
           sum_i mu_i=0, quad sum_i mu_i p_i in CC X .
$
Indeed the normalized coefficient sum times $rho$ is bounded by
the bounded vector sum, so we can take a limit of that scalar.

By affine independence on this support the vector sum cannot
vanish. Two labels would make $X$ a multiple of a real direction.
With three labels $X$ lies in the complexification of their
real direction plane. The two weak labels $i,j$ also give
$X dot (p_i-p_j)=0$. The remaining line in that plane again
has a real direction, a contradiction. One label alone is
incompatible with the zero coefficient sum.

This rules out all escapes, including approach to the isotropic
directions where some squared distances have smaller order than
$norm(x)$.

#pagebreak()
= Geometry of vanishing distances

Write $Y$ for a finite limit and $I={i:Q_(i)(Y)=0}$. There
are at most three labels in $I$. Four would determine $Y$ as
a real point by subtracting their equations in pairs against a
fixed one, impossible for distinct sites with zero squared
distance. If $Y$ is itself a site, only that label belongs to
$I$.

For $Y$ off all sites, the columns $Y-p_i$ with $i in I$ are
independent over $CC$. A single one is nonzero. With two,
dependence would put $Y$ on a complex line through distinct
real sites. On that line zero squared distance to one of them
forces equality with it. With three sites, the common zero
set consists of
$
                       Y=B plus.minus upright(i) R v ,
$
where $B$ is their circumcenter, $R>0$ their circumradius and
$v$ a real unit normal to their plane. Indeed the linear
differences first put $Y$ on the complex normal through $B$.
The remaining quadratic gives the two stated points. These
lie off the complexified plane of the three sites, giving
independence.

For two sites $i,j$, restrict instead to a real plane through
them and its complexification. The two common zeros there
are again given by this formula, now with $B$ the midpoint,
$R=norm(p_i-p_j)/2$ and $v$ a unit vector in the plane
perpendicular to the segment.

If any third site $p_k$ has zero squared distance at one
of these two points, then $norm(B-p_k)=R$ by taking real
parts. Thus $(p_i-p_k) dot (p_j-p_k)=0$. The exclusion of
right angles rules this out. This last exclusion is useful
also when leaving a coefficient out of a three-site balance.

#pagebreak()
= Lifts near one weak site

A limit $Y=p_0$ is impossible. The anchor term has norm
at least $abs(a_0)/abs(r_0)^2$ since $abs(r_0)<=norm(x-p_0)$,
and the other terms stay bounded. For $Y=p_i$ with $i!=0$,
fix any of the $2^(n-1)$ choices of signs of the other limiting
distance roots. They determine local analytic square roots.
Put
$
       A(x,h,c)=sum_(j!=i) a_j (x-p_j)/r_j^3 .
$
Its limit $A_0$ at this site is a nonzero real vector from the
anchor. In particular $A_0 dot A_0 != 0$. At an actual lift,
$
       x-p_i=-r_i^3 A/a_i, quad r_i^4(A dot A)=a_i^2 .
$
Consequently $r_i=h^3 u$ with $u$ bounded and bounded away
from zero, and $x=p_i+h^3 V$ with $V$ bounded.

In these variables the equations become
$
       V+u^3 A/c_i=0, quad u^2-V dot V=0.
$
At $h=0,c=bold(1)$ there are exactly four solutions with
$u!=0$, given by
$
       u^4(A_0 dot A_0)=1, quad V=-u^3 A_0 .
$
All four are simple. Eliminating $V$ from the limiting system
leaves $u^2(1-u^4 A_0 dot A_0)$ with derivative $-4u$ there.

The implicit function theorem therefore gives exactly one
nearby lift from each choice for nearby parameters. The
changes of variables and row scalings are invertible for
$h!=0$ at these lifts, so they are also simple in (1).
This gives the first row of the count.

#pagebreak()
= Limits off the sites

All $lambda_i$ outside $I$ remain bounded. By independence of
the columns inside $I$, their coefficients must also remain
bounded. For instance invert a nonvanishing minor. Thus
$0 in.not I$, since otherwise $abs(lambda_0) -> infinity$.
After passage to a subsequence the limiting balance is
$
         (Y-p_0)/r_0^3 + sum_(i in I) l_i (Y-p_i)=0, quad (3)
$
where $r_0$ denotes the limiting distance root and
$l_i=lim lambda_i$. The set $I$ cannot be empty.

One weak column cannot suffice. It would put $Y$ on the
complex line through the anchor and that weak site, forcing
equality with the weak site. With two weak columns the three
coefficients in (3) have nonzero sum, since the real sites are
affinely independent. Hence $Y$ is in their complexified plane.
There are exactly two possibilities from the midpoint
construction. Conversely at each of these points the two
weak columns form a basis for the direction plane.
Equation (3) determines both coefficients uniquely and
neither vanishes.

With three weak columns use the two circumcenter points.
The weak columns are a basis of $CC^3$, so again (3) has a
unique solution. No coefficient can vanish. If one did,
the other two would put $Y$ in their plane with the anchor,
giving a two-site midpoint point with a third vanishing
distance. This contradicts the right-angle exclusion.
At these points no further label has vanishing squared
distance, since we excluded four coplanar sites.

For either size of $I$, each
$
             u_i=r_i/h^2 quad (i in I)
$
therefore has a nonzero finite subsequential limit satisfying
$u_i^3=1/l_i$ in the limit. The $2^(n-abs(I))$ choices of the
other limiting distance roots include both signs at the anchor.

#pagebreak()
= All limiting branches are simple

Take one of the points $Y$ just found. Use the indicated local
square roots for labels outside $I$, and the scaled variables
$u_i$ inside. The equations are
$
 Q_(i)(x)-h^4 u_i^2=0 quad (i in I),
$
$
 sum_(i in I) c_i (x-p_i)/u_i^3 +
 sum_(i in.not I) a_i (x-p_i)/r_i^3=0 .
$
For each choice outside, there are $3^abs(I)$ choices inside
at $h=0,c=bold(1)$, all with $u_i!=0$.

If $abs(I)=3$, the first rows have independent spatial
derivatives $2(Y-p_i)^top$ and zero derivatives in $u$.
The derivatives of the force in $u_i$ are the independent
columns $-3(Y-p_i)/u_i^4$. This gives invertibility.

For $abs(I)=2$ the first rows restrict any spatial kernel
vector to the normal direction of the real plane of the
three sites in (3). The derivatives in $u_i$ of the force
span the direction plane. Its normal component at $h=0$
has the form
$
      (1/r_0^3 + sum_(i in I) 1/u_i^3) (x-p_0) dot v
$
at $c=bold(1)$, with $v$ a real unit normal and $r_0$ here a
function of $x$. The coefficient is nonzero at the solution
by affine independence. Thus the normal variation vanishes
as well, and then the two $u$ variations vanish.

The implicit function theorem gives all the counts claimed
on page two. Indeed different limiting locations, signs or
scaled roots distinguish the branches. Any sequence of
extra lifts approaching the limiting parameters would have
a subsequence converging in one of these charts, contradicting
local uniqueness. This also proves the asserted uniformity.

#pagebreak()
= Genericity and an unconditional bound

For fixed sites the condition of having exactly $D_n$ lifts,
all simple, is constructible by
#link(chevall)[Chevalley's theorem]. Use the existence of
$D_n$ distinct simple lifts and the absence of $D_n+1$
distinct lifts, clearing nonzero denominators. This condition
contains a complex open ball by the preceding construction
with $h$ fixed sufficiently small and $c$ varying. It is
therefore Zariski dense, and a dense constructible subset
of the irreducible strength space contains a nonempty Zariski
open subset. This proves the first assertion of (2).

At fixed arbitrary real sites any finite collection of simple
lifts persists under small changes of positions and strengths.
We can perturb the positions to meet all the geometric
hypotheses and then perturb the strengths to the generic set.
Thus even at the original data there were at most $D_n$ simple
lifts. We may make these perturbations real at real data,
since nonzero complex polynomials cannot vanish on real open boxes.

For distinct sites and nonzero real strengths $q$, write
$N(p,q)$ for the number of isolated real off-site equilibria,
including singular ones. Then
$
      sum_(s in {plus.minus 1}^n) N(p,s q) <= D_n . quad (4)
$
Indeed, use #link(pm+"Sheet/Regularize.lean")[the simultaneous
regularization theorem] with all the signings. One common
new array of sites makes all equilibria regular and preserves
or increases the total count. Each equilibrium at signing $s$
then gives a simple lift at $q$ by putting $r_i=s_i norm(x-p_i)$.
No two of these lifts coincide, even when distinct signings
share a physical equilibrium. This proves (4).
Reversing all signs preserves the equilibria, yielding
$N(p,q)<=D_n/2$.

#pagebreak()
= Scope of the degree bound

For comparison, #link(eps)[Enciso and Peralta-Salas] bound
the number of equilibria in the region
$sum_i q_i/norm(x-p_i)^3!=0$ by
$
           2^(n-4)(n-1)(9n^2+9n+10).
$
They prove finiteness there. Their
#link("https://arxiv.org/pdf/2609.03965#page=13")[Lemma 5.2 and
Propositions 5.3 and 5.4] use general sections of the indicated
bidegrees and account for zeros at the sites and a distinguished
point at infinity. The one-anchor degeneration counts actual
Coulomb lifts by varying the strengths. Equation (4) gives
$
           D_n/2=2^(n-4)(n-1)(9n^2-27n+34)
$
for the isolated count of one signing by reversal. The leading
coefficient on the scale $2^n n^3$ is the same. Equation (4)
also permits simultaneous use of all signings, and includes
isolated points where the indicated scalar vanishes.
It says nothing about the size of nonisolated real sets.

In fact the sum of local complex multiplicities of isolated
lifts in (1) is bounded by $D_n$. Use conservation of number
as in the proof of their Lemma 5.2 on any finite list of
disjoint isolating neighborhoods, perturbing the Coulomb data
to the generic set. The perturbed lifts are simple.
By their #link("https://arxiv.org/pdf/2609.03965#page=12")[Proposition 5.1],
a nonexceptional physical lift is isolated over $CC$.
Indeed their projective ratios $r_j/r_i$ determine the distance
roots locally with a choice of one nonzero $r_j$. This also
gives the bound $D_n/2$ on the nonexceptional region, using
both common sign choices.

The exactness in (2) concerns all complex lifts, which can
include very many nonreal ones. In the small-strength proof
all branches at two or three vanishing distances have a
nonreal limiting position. The one-site branches also involve
fourth roots, so even the first row of the count should not
be interpreted as a physical lower bound.

As a numerical check, start at the displayed limiting solutions
in their respective variables and apply Newton iteration for
$h=0.021$, $c=bold(1)$. With successively longer prefixes of
one real array of seven sites, this gave distinct numerical lifts
in all the counts listed on the first page for $2<=n<=7$.
The sites were triples of standard normal samples from NumPy's
#raw("default_rng(4528)"). The smallest observed separation in
the unscaled $(x,r)$ variables exceeded $5 dot 10^(-5)$.
These checks concern the local branches. The proof of
exhaustion is the sequence argument on pages two through seven.

#pagebreak()
= An obstruction for the full trace

Fix $m>=4$ old sites with nonzero signed strengths and any finite
nonempty list of distinct regular real off-site equilibria. We
allow an arbitrarily small preliminary perturbation preserving
the list. Take $n=m+3$.

For new data $(p,q)$ use strength boxes
$
  cal(A)_(R)(q)={a : 1/R<abs(a_i/q_i)<R " for all " i}, quad R>1 .
$
Take a nonnegative plurisubharmonic test $U(a,x,r)$ on (1)
over the box. Equivalently require upper semicontinuity and
subharmonicity on every holomorphic disk. We use full affine
span, so (1) is smooth. On generic strengths put
$
   T(a)=sum_((x,r) " over " a) U(a,x,r) .
$
A test may be defined only away from a proper algebraic set
of strengths, with values on missing lifts taken by upper
limits. Write $G_(R)(P)$ for the supremum of $U(P)$ at a lift
$P$ over $q$, under the generic normalization $T(a)<=1$.
The tests may depend arbitrarily on the array and the box.

*Full-trace theorem.* There are arrays with $n$ sites satisfying
the geometric assumptions of (2) and with regular physical roots
converging simultaneously to the selected ones. At their positive
distance lifts $P_l$, for every fixed $R>1$,
$
             G_(R)(P_l) -> 1/D_m quad "for every " l . quad (5)
$
The constant test is $1/D_n$. Thus the limiting factor over this
test is $D_n/D_m$, tending to eight as $m -> infinity$.
Even an optimal direct estimate of this full trace cannot
give a uniform improvement of the exponential base by
requiring high weight at the desired roots.

#pagebreak()
= Choice of the old and new arrays

Perturb the old sites $B_1,...,B_m$ so they satisfy the degree
hypotheses. Then perturb the old strengths $c_j$ to the generic
set for (2) and require that no complex lift projects into the
complex plane $Pi$ through the first three sites. This is
possible. At every $x$ the strength derivative of the force has
rank three wherever defined, since the old sites have full
affine span. For $x in Pi$ the incidence thus has complex
dimension $2+m-3=m-1$. Its strength image is constructible
and has empty interior by Sard's theorem, so it lies in a
proper algebraic set. The arbitrarily small real perturbations
can preserve all selected roots by the implicit function theorem.

Take three pairs, with the other labels remaining singletons.
The sites and indicated strengths are
$
  B_j, quad B_j+delta w_j, quad
  1, quad -1+epsilon c_j quad (1<=j<=3),
$
$
  B_j, quad epsilon c_j quad (4<=j<=m).
$
Here $epsilon -> 0^+$ and $0<delta=o(epsilon)$. The $w_j$ are
fixed generic real directions, specified more precisely below.
One may change the indicated strengths by $O(delta)$, writing
$q$ for the actual vector. The full field at $q$ divided by
$epsilon$ tends, with derivatives near each selected root, to
the old field by pair cancellation. Thus all selected regular
roots persist simultaneously, as in
#link(axis)[the axis construction].

For fixed $epsilon$ we will first take $delta$ as small as
needed. This order of choices is used for sharpness. The upper
bound in (5) holds whenever $delta=o(epsilon)$.

#pagebreak()
= What trace normalization supplies

We record two facts about generic exceptions. At full affine
span the incidence is smooth, with the inverse image of every
proper algebraic exception in strengths locally a proper
analytic subset. Here are details of the latter point.
Use $x$ and $l_i=a_i/r_i^3$, with the discrete local choices of
square roots. The equations in $l$ are $sum_i l_i (x-p_i)=0$.
There is a fixed three-dimensional subspace of $sum_i l_i=0$
on which this linear map is invertible by affine span. Thus
$x$ and the remaining $n-3$ parameters give coordinates with
$l$ polynomial in them.

In these coordinates the determinant of
$
       sum_i l_i (I-3 frac((x-p_i)(x-p_i)^top,Q_(i)(x)))
$
is rational and nonzero somewhere. Use just two positive
coefficients balancing at a point strictly between their sites,
missing all sites, with the others zero. The displayed matrix
has eigenvalues proportional to $1,1,-2$. This calculation
before the open strength restrictions proves density of simple
lifts in each chart. At such lifts the strengths themselves
are local coordinates, proving the assertion about exceptions.

Now $T<=1$ implies $0<=U<=1$ wherever the generic bound holds.
The extension by upper limits stays plurisubharmonic, as on
#link(axis)[pages eleven and twelve of the axis proof]. This
uses boundedness and the submean inequality on translated disks
whose centers avoid the exceptional set. If already defined
everywhere, the same submean inequality preserves its values.
For any finite list of distinct simple lifts over one input,
the sum of their values is still at most one. Indeed continue
these branches locally and use the disk submean inequality for
their sum on a line through that input avoiding the exception
except at isolated points.

#pagebreak()
= The corrected strengths as local coordinates

On the old radical cover $cal(X)$ use all
$
        (x,y), quad x in CC^3 without Pi, quad
        y_j^2=(x-B_j) dot (x-B_j) != 0 .
$
Let $C$ be the matrix of the first three columns
$(x-B_j)/y_j^3$. It is invertible. Keep the distance roots
$y_j$ and use on the displaced sites
$
    y'_j = y_j sqrt(frac(
        (x-B_j-delta w_j) dot (x-B_j-delta w_j), y_j^2)).
$
Use the square root near one. Every compact subset is in the
domain eventually, with $y'_j=y_j+O(delta)$ there.

Let $F$ be the old force with coefficients $c_j$ and $F_e$ the
new force at $q$ with these distance roots, writing $e$ for
the parameters tending to zero. On compacta we have
$
      F_e/epsilon -> F, quad
      b_e= -C^(-1) F_e/epsilon -> b=-C^(-1) F .
$
Convergence holds also for derivatives in the $x$ charts.
Change the strengths of just the three undisplaced members by
$epsilon b_e$. This solves the force equation exactly. The
resulting map into (1) is holomorphic on exhausting open sets
of $cal(X)$ since those strengths tend to one on compacta
and the others are unchanged. This works for every fixed $R>1$.

Pull back $U$ to obtain a plurisubharmonic function $f_e$
between zero and one there. At each transferred root on the
positive sheet, $b_e=0$ and $f_e$ takes the actual test value.
At all $D_m$ old lifts, $b=0$ and its derivative $-C^(-1) D F$
is invertible. The same three strengths thus give local
coordinates near *all* these points after rescaling.

#pagebreak()
= A common limit across sheets

Consider any sequence of arrays and tests as above. Pass to a
subsequence for which the suprema of $f_e$ on every member of
a countable basis of relatively compact open sets in $cal(X)$
converge. Let $v(P)$ be the infimum of these limits over basis
neighborhoods of $P$. This is upper semicontinuous. Every
sequence $P_e -> P$ satisfies $limsup f_(e)(P_e)<=v(P)$ and for
each $P$ some such sequence attains the limit $v(P)$. Use
shrinking neighborhoods and near maximizers, moving to a
smaller neighborhood once its supremum stays close to its limit.

In an $x$ chart apply the disk submean inequality at these
recovering centers on complex lines in any fixed direction.
Reverse Fatou on the translated circles shows that $v$ is
subharmonic along those lines. It lies between zero and one.

From any $P$ take a generic line $x+t u$. All squared distances
along it are quadratics with simple, pairwise disjoint roots.
Indeed avoid $u dot u=0$ and the discriminant zeros, proper
conditions since the constant terms are nonzero. For a pair,
subtract their equations to get $A+t L(u)$ with $L$ a nonzero
linear form. Avoid $L=0$. When $A=0$ this excludes common
roots. Otherwise substitution of $-A/L$ into one quadratic
and multiplication by $L^2$ gives a nonzero polynomial, seen on
a nonzero real direction with $L=0$.

Removing roots and intersections with $Pi$, this line lifts to
a connected cover since loops around individual roots change
one sign each. Filling finitely many points, including those
at infinity, gives a compact Riemann surface as on
#link(axis)[page five of the axis proof]. The bounded subharmonic
restriction extends across these points and is constant.
From any two starting points we can choose one common generic
endpoint, avoiding finitely many proper algebraic conditions.
All sheets there are reached, so $v$ has one constant value $c$.

#pagebreak()
= Integrating at one common strength vector

On every sufficiently small closed polydisk in an $x$ chart,
$f_e -> c$ in $L^1$ along this subsequence. Indeed the upper
bound is $c+o(1)$ uniformly there by compactness and the
moving-point upper-limit property. Take recovering centers
approaching the center of the polydisk. The iterated area
submean inequality on translated polydisks gives an average
at least $c-o(1)$, and translation back costs $o(1)$ by
boundedness. Together these statements imply the claim.

Use disjoint such neighborhoods at the $D_m$ old lifts.
For all small $e$, on one common small ball of parameters
$eta in CC^3$ about zero, the equations $b_e=eta$ give one
inverse branch $Z_(k,e)(eta)$ in each of these neighborhoods,
$1<=k<=D_m$. Indeed $b_e -> b$ with first derivatives there.
After composing with the inverse derivative of $b$ at each
center, the derivative is uniformly close to the identity
on a small ball. The fixed point equation for the inverse is
a contraction into that ball for all sufficiently small $eta$.

At every $eta$ these branches give distinct simple lifts for
the *same* new strengths, with the three corrections
$epsilon eta$. The field at these strengths is
$epsilon C(eta-b_e)$, so its spatial derivative at each zero
is invertible. Therefore
$
          sum_(k=1)^(D_m) f_(e)(Z_(k,e)(eta)) <= 1 .
$
Average this inequality on the parameter ball. Every summand
has mean tending to $c$ by the $L^1$ statement and change
of variables, since the real Jacobian $abs(det D b_e)^2$
is uniformly bounded on these neighborhoods.

It follows that $D_m c<=1$. The moving-point upper bound at
each transferred lift gives the upper limit in (5), uniformly
over all tests since we could start with any violating sequence.

#pagebreak()
= If the budget averages over strengths

Suppose instead that the assumption is
$
             avg_(s in {plus.minus 1}^n) T(s a)<=1
$
at generic strengths, taking a sign-invariant generic set.
Then each transferred value satisfies
$
          limsup_(e -> 0) U(P_l) <= frac((1+4/(R+1))^n,D_m). quad (6)
$

Indeed $T$ is plurisubharmonic on the generic set, by local
analytic continuation of the $D_n$ branches. The generic bound
gives $T<=2^n$, so $T$ extends by upper limits to the strength
box and its sign average remains at most one by submean on
lines. The test extends on the incidence as on page twelve.

Take any $1<B<R$. Near the original vector $q$, apply the
#link(axis)[one-variable comparison on page ten and its tensor
iteration] to $T(a_1 z_1,...,a_n z_n)$ on $1/B<=abs(z_i)<=B$.
These arguments stay in the original open box on a fixed
neighborhood of the all-ones vector in $a_i/q_i$. Hence
$
                       T(a)<=(1+4/(B+1))^n
$
there. The analogous bound for any finite list of simple lifts
follows there also by the argument on page twelve. All strengths
used on a given compact part of $cal(X)$ on page thirteen
eventually belong to this smaller neighborhood. Apply the
preceding proof and let $B$ increase to $R$.

For $R>=n$ the extra factor is at most $exp(4)$. Thus the
obstruction also covers the normalization in which one pays
for a full trace only after averaging over all strength signs.
The sharpness result below uses the unaveraged normalization.

#pagebreak()
= A test for sharpness

We now prove the opposite inequality in (5) along a suitable
sequence. Fix sufficiently small $epsilon>0$ throughout this
step and send $delta -> 0^+$. Denote the two strengths of
pair $j$ by $a_j,a'_j$ and the distance roots by $r_j,r'_j$.
Set
$
 v_j=r_j/r'_j, quad
 H=product_(j=1)^3
 frac(1+v_j,2) (a_j+a'_j v_j^3)
 (a_j^2-(a'_j)^2 v_j^4). quad (7)
$
The tests will be small positive powers of $abs(H)$, with a
constant normalization. The first factor selects agreeing
distance roots when the sites merge. The other factors will
remove contributions from roots approaching singularities.

Choose fixed nonzero $w_j$ so that $w_j$ is parallel to no
difference $B_j-B_k$. For every triple of centers containing
$B_j$, and either common zero $Y$ of their squared distances,
require
$
                 (Y-B_j) dot w_j != 0 .
$
These are finitely many proper exclusions. Also require the
new sites to satisfy the geometric assumptions of the degree
theorem for all sufficiently small $delta>0$. This is possible
by excluding the bad polynomial conditions at $delta=1$.
There the three displaced sites can be chosen generically.
Each resulting polynomial in $delta$ is then nonzero and has
only finitely many roots.

*Uniformity claim.* With strengths in any fixed compact subset
of $(CC without {0})^n$, all $abs(v_j)$ and their reciprocals
are bounded over (1) as $delta -> 0$. The bound can depend
on this compact set, the centers and the directions. In
particular it need not be uniform in $epsilon$. We give the
proof because unbounded ratios on rare branches could invalidate
the trace estimate.

#pagebreak()
= Where an unbounded ratio could occur

Suppose a sequence violates the claim at pair $j$. Take limits
so its ratio tends to zero or infinity. For bounded $x$ pass
to a limit $Y$. If $Y=B_j$, the two forces in this pair add to
a bounded vector, as all other sites stay away. Call the member
with smaller distance root the first one temporarily, so
$abs(r/r') -> 0$. Its force has norm at least $c/abs(r)^2$,
with $c>0$. The two force norms therefore have ratio tending
to one. This requires
$
           norm(x-p)/norm(x-p') -> 0
$
by the force formula. Thus $norm(x-p)=o(delta)$, and
$abs(r')/delta -> norm(w_j)>0$ by the real separation direction.
The first force has norm growing faster than $delta^(-2)$ and
the second only $O(delta^(-2))$, a contradiction. At a
different center the ratio has modulus tending to one.

For the remaining bounded case put $rho=1$. For unbounded $x$
pass to $rho=norm(x) -> infinity$. As on page three we need only
consider $x/rho -> X$, $X dot X=0$, $(x dot x)/rho -> w$
finite, since otherwise all ratios have modulus tending to one.
Use the scaled radicals $z_k=r_k/sqrt(rho)$ and likewise $z'_k$.
Their squares have common limits within a pair.
Let $I$ be the centers at which these limits vanish, including
singleton centers if applicable. We have $j in I$, and
$abs(I)<=3$ at a finite point or $abs(I)<=2$ at infinity.

For each pair
$
       (z'_k)^2-z_k^2 =
       -2 delta frac(x-B_k,rho) dot w_k
       + delta^2 norm(w_k)^2/rho . quad (8)
$
In particular this difference is $O(delta)$, so the smaller
modulus in pair $j$ is $o(sqrt(delta))$.

#pagebreak()
= Keeping the displacement terms in the balance

Use $l_k=a_k/z_k^3$, $l'_k=a'_k/(z'_k)^3$, setting $l'_k=0$
for a singleton. Put
$
 S=max_k max(abs(l_k+l'_k),delta abs(l'_k)).
$
Pair $j$ gives $S delta^(3/2) -> infinity$ since its larger
coefficient has that growth and the other one is negligible
in comparison. Take limits
$
       (l_k+l'_k)/S -> mu_k, quad delta l'_k/S -> nu_k .
$
These are supported on $I$, and at least one coefficient has
modulus one. We have $nu_j=0$ by the imbalance within pair $j$.

If $nu_k != 0$ then both $abs(l_k)$ and $abs(l'_k)$ have order
$S/delta$, since their sum is $O(S)$. In particular both
squared radicals are $o(delta)$ in modulus. By (8),
$
        (Y-B_k) dot w_k=0 quad "or" quad X dot w_k=0
$
in the finite or infinite case respectively.

In the finite case the normalized force gives
$
            sum_k mu_k (Y-B_k)=sum_k nu_k w_k ,
$
omitting singleton terms on the right. With three null centers
the imposed direction conditions make every $nu_k$ zero.
With just one center we already have $nu_j=0$. With two,
only the other label $k$ can have $nu_k!=0$. Taking the dot
product with $Y-B_k$ would force $mu_j=0$, since
$
       (Y-B_j) dot (Y-B_k) = -norm(B_j-B_k)^2/2 != 0 .
$
Then the nonzero real $w_k$ would be a multiple of $Y-B_k$,
impossible by its vanishing bilinear square. Thus in all cases
every $nu_k$ vanishes. Independence of the null columns on page
four forces all $mu_k$ to vanish as well, a contradiction.

#pagebreak()
= Infinity and the loss of singular branches

In the infinite case, a nonzero $nu_k$ would require $k!=j$
and $X$ perpendicular both to $B_j-B_k$ and to $w_k$, since
$j,k in I$. These two real directions are independent. Thus
every $nu_k$ vanishes. The balance becomes
$
              sum_k mu_k=0, quad sum_k mu_k B_k in CC X ,
$
by the same normalization as on page three. With at most two
labels this again contradicts nontriviality. This proves the
uniformity claim, so $H$ is uniformly bounded on the indicated
sets.

We next consider *any* sequence of lifts with the same compact
strength restrictions. If $x$ approaches a singleton center,
the diverging force there has no other term to balance it.
If $x -> B_j$ for a pair, write $A,A'$ for the two forces.
The vector $A+A'$ stays bounded. The identity
$
 a_j^2-(a'_j)^2 v_j^4
        = r_j^4 (A+A') dot (A-A')
$
shows that this factor tends to zero. Indeed
$abs(r_j)^4 norm(A) -> 0$, and likewise with $A'$ by the
uniform ratio bound.

At a finite off-center limit with $I!=emptyset$, or at infinity
with $I!=emptyset$, use instead $S_0=max_k max(abs(l_k),abs(l'_k))$.
This tends to infinity. Divide by $S_0$ and pass to limits.
All displacement terms now vanish automatically. The limits
of $(l_k+l'_k)/S_0$ must all be zero, by the same finite
independence or infinite balance just used. Hence at some
pair both coefficient moduli are comparable to $S_0$, and
$
            a_k+a'_k v_k^3=z_k^3(l_k+l'_k) -> 0.
$
Thus $H -> 0$ in every case on this page involving a vanishing
scaled distance. All other factors are bounded.

#pagebreak()
= Nonsingular limits for generic strengths

Suppose $a$ tends to a generic vector $a^*$ and $abs(H)$ stays
away from zero. By the preceding pages there is no vanishing
scaled distance. Consequently every pair has a common limiting
square after scaling, and we must have $v_j -> 1$ by (7).

Escape to infinity can be excluded for generic $a^*$.
Combine the two limiting strengths of each pair by addition,
leaving each singleton unchanged, and call the resulting
vector $d in CC^m$. This linear map onto $CC^m$ sends generic
inputs to generic vectors. If $abs(x dot x)/rho -> infinity$,
all ratios of squared distances tend to one. The balance after
multiplication of all coefficients by $r_1^3$ forces a signed
sum of the $d_k$ to vanish, a proper algebraic condition.

In the remaining infinite case take $X,w$ as on page three.
No $w-2X dot B_k$ vanishes. For some
$Z_k^2=w-2X dot B_k$, the limiting balance requires
$
      sum_k d_k/Z_k^3=0, quad
      sum_k (d_k/Z_k^3) B_k in CC X .
$
Indeed these are the equations with the scaled distance roots.
We can regard $(X,w)$ projectively, since multiplying them by
the same scalar permits rescaling all $Z_k$ by a common square
root. There are only two complex parameters, as $X dot X=0$
and $X!=0$. There are finitely many choices of square roots.
The equations in $d$ have rank three by affine span. Thus their
incidence has dimension at most $m-1$, with image contained
in a proper algebraic set by constructibility and Sard's theorem.
Equivalently use charts setting one nonzero coordinate of $X$
equal to one, with the indicated square roots and linear kernels
locally smooth in the parameters.

#pagebreak()
= Counting the branches that can contribute

We are left with finite limits off the centers with nonzero
distance roots. They give lifts at the $m$ centers with
strengths $d$, since all three pair ratios tend to one.
For generic $a^*$ these are exactly $D_m$ simple lifts.
At the coincident sites with agreeing distance roots they
remain simple for the larger system. Solving for the roots
locally gives precisely the old spatial derivative there.

It follows that along any sequence with $a -> a^*$ generic
and $delta -> 0$, at most $D_m$ branches can have $abs(H)$
bounded away from zero. More precisely, if one could select
$D_m+1$ such lifts along a subsequence, take simultaneous limits.
Two would tend to the same simple lift with both copies of
each distance specified. The implicit function theorem with
varying positions and strengths rules this out.

Fix a radius $R>1$ and still keep $epsilon$ fixed. On normalized
strengths $b_i=a_i/q_i$ with $1/(2R)<=abs(b_i)<=2R$, page
seventeen gives a finite upper bound $C>=1$ on $abs(H)$ for
all small $delta$, since each $q_i$ tends to a nonzero value.
For $beta>0$ use the test
$
                     U=abs(H/C)^beta .
$
It is plurisubharmonic since it is a positive power of the
modulus of a holomorphic function. Its generic trace $T_delta$
as a function of $b$ is bounded by $D_n$, and extends
plurisubharmonically across the exceptional set.

Along any sequence $delta -> 0$, for almost every $b$ in this
larger box we have
$
                 limsup_(delta -> 0) T_(delta)(b)<=D_m . quad (9)
$
Indeed we may discard all the exceptional sets for this
sequence and those where the limiting strengths fail the
generic requirements on this page and the preceding one.
The limiting diagonal map from $b$ to $a^*$ is invertible.

#pagebreak()
= Passing to the supremum over the smaller box

Equation (9) gives
$
  limsup_(delta -> 0) sup_(1/R<=abs(b_i)<=R) T_(delta)(b)<=D_m.
$
If this fails, take a violating sequence with $b$ convergent
in the smaller box. Apply the iterated area submean inequality
on fixed-radius polydisks centered at these points and contained
in the larger box. Translation to the limiting center costs
$o(1)$ by the bound $D_n$. Reverse Fatou and (9) now give the
contradiction. This step avoids any assumption of uniform
continuation through the singular fibers of the merging array.

At every selected physical root, the distance ratios tend to one
as $delta -> 0$. Indeed for fixed $epsilon$ the limiting field
there is $epsilon$ times the old one, with a simple zero.
At $a=q$, formula (7) gives
$
        H -> H_epsilon :=
        product_(j=1)^3 (epsilon c_j)(1-(-1+epsilon c_j)^2) != 0
$
for sufficiently small fixed $epsilon$. Consequently the test,
divided by $D_m+o(1)$ using the last trace bound, is admissible.
This gives at every selected lift
$
    liminf_(delta -> 0) G_(R)(P_l)
          >= frac(abs(H_epsilon/C)^beta,D_m).
$
Sending $beta -> 0^+$ gives the lower bound $1/D_m$.
The same small power works for all the selected roots.

Finally take $epsilon -> 0$ along a sequence, increasing $R$
to infinity and choosing at each step a sufficiently small
$delta<epsilon^2$ to achieve this lower bound up to a vanishing
error for that radius. The tests restrict to any smaller box.
The upper bound proved on page fifteen for each fixed radius
therefore gives (5) along this one sequence of arrays.
This conclusion about the optimum uses the stated class of
plurisubharmonic tests, including fractional powers.

#pagebreak()
= Implications for counting

For a fixed $R>1$, the constant normalized test at generic
positions has value $1/D_n$. Formula (5) gives the optimal
limiting improvement factor along the constructed arrays,
$
   frac(D_n,D_(n-3)) =
      8 frac((n-1)(9(n-1)^2-9(n-1)+16),
              (n-4)(9(n-4)^2-9(n-4)+16))
            -> 8 .
$
This is an iterated limit. The initial array can be chosen
separately for each $m=n-3$. There is no prescribed rate for
the two small scales and no uniform separation, strength or
height margin.

In particular let $M(m)$ be the maximum number of isolated
equilibria for distinct $m$-site arrays with active signed
strengths. By #link(pm+"Challenge/Maximum.lean")[the record
theorem] one can start with $M(m)$ regular equilibria.
All of them persist in the preliminary perturbation. If desired
one can make every signing of the final array globally regular
and of nonzero mass by the allowed $O(delta)$ perturbations of
strengths, using (2) and excluding the finitely many signed
mass hyperplanes.

Thus arrays with at least $M(n-3)$ regular roots can have
$G_(R)(P)<=9/D_n$ on that entire list for all sufficiently
large $n$. Even obtaining a polynomial bound on the size of
such a list would imply polynomial Maxwell. Equation (6)
gives the analogous constant obstruction for a sign-averaged
budget at radius $n$.

This concerns methods assigning a nonnegative plurisubharmonic
test on the complex incidence and bounding its generic trace.
It leaves open estimates using cancellations, a different
analytic domain, or additional global information on arrays
attaining the maximum at their own size. The argument does
not imply exponential growth of real equilibrium counts.

#pagebreak()
= Appendix. Other integer powers

Take $n>=1$ distinct real sites in dimension $d>=1$. In (1)
replace each force denominator by $r_i^k$, where $k>=2$ is
an integer. The exponent refers to the field coefficient,
so Coulomb in dimension three uses $k=3$.

Assume every set of at most $d+1$ sites is affinely
independent. For each subset of $2<=s<=d$ sites let $B$ be
its circumcenter in its own real affine span and let $R$ be
the radius. Require that no site outside the subset is at
distance $R$ from $B$. These are generic conditions. The
center is obtained by solving linear equations in that span,
and the excluded sphere condition on each further site is
proper, with polynomial denominators cleared.

*Degree formula.* At generic nonzero complex strengths all
lifts are simple and their number is
$
 D_(n,d,k)=2^n ((k-1)(n-1)+
       2 sum_(s=2)^min(d,n-1) (k/2)^s binom(n-1,s)). quad (10)
$
An empty sum is zero. At any real sites and complex strengths
the same expression bounds the number of simple lifts.

For even $k$ the field depends only on $r_i^2$.
Every projected solution $x$ therefore has exactly $2^n$
lifts. All have the same reduced spatial
derivative. Thus $D_(n,d,k)/2^n$ is exactly the generic number
of projected solutions, polynomial in $n$ for fixed $d,k$.

For odd $k$ the generic number of distinct complex $x$ is
$D_(n,d,k)/2$. Indeed common reversal preserves a lift's
position. Any further coincidence would split the labels into
two nonempty parts with both partial forces zero. If one part
has at least $d+1$ sites these equations have combined linear
rank at least $d+1$ in the strengths. Otherwise $x$ must lie
in both proper complex affine spans, since each part gives a
nontrivial dependence of its columns. For $n<=d+1$ the spans
are disjoint. For $n>=d+2$ the combined rank is $n-2>=d$,
as each part loses precisely one column rank on its span.
The base then has dimension at most $d-1$. In either rank
case the incidence has dimension at most $n-1$, including
the finite choices of distance roots, so the exceptional
strengths lie in a proper algebraic set.

#pagebreak()
= Possible limits in dimension $d$

For $n=1$ there are no lifts. Otherwise use $a_0=c_0$ and
$a_i=h^(k(k-1)) c_i$ at the weak sites, with $h -> 0^+$,
$c -> bold(1)$, and put $lambda_i=a_i/r_i^k$.

If $norm(x) -> infinity$ and $abs(x dot x)/norm(x) -> infinity$,
the anchor dominates as on page three. Otherwise pass to
$X=lim x/norm(x)$ and $w=lim (x dot x)/norm(x)$ finite, with
$X dot X=0$ and $X!=0$. At most $d-1$ labels have
$w=2X dot p_i$, since $d$ of them would give $d-1$ independent
real directions perpendicular to $X$.

Normalize the coefficients by their maximum modulus. The
limits sum to zero, their vector sum lies in $CC X$, and
only the anchor and weak labels with $w=2X dot p_i$ can
contribute. If there are $s$ such weak labels then $s>=1$,
and affine independence implies that the vector sum is nonzero.
Thus $X$ lies in the complexified direction space of their
$s$-plane with the anchor. It is perpendicular to the $s-1$
independent weak differences. This leaves just one real line
complexified, impossible for $X$.

At a finite off-site limit $Y$, at most $d$ squared distances
can vanish. Indeed $d+1$ such conditions determine a real
point by taking differences, and then force coincidence.
For $s>=2$ vanishing distances $Y$ lies in the complex normal
space through the circumcenter $B$, with
$(Y-B) dot (Y-B)=-R^2$. Thus the $s$ null columns $Y-p_i$
are independent. Their differences span the complexified
direction space of the sites and $Y-B$ is a nonzero normal.
A single null column is independent since $Y$ is off-site.

#pagebreak()
= Counting the limiting branches

The anchor cannot be a limiting site since its force norm
diverges there. Near a weak site take $A$ to be the sum of
the other forces. Its limit $A_0$ is nonzero and real. Then
$
 r_i^(2k-2) (A dot A)=a_i^2, quad x-p_i=-r_i^k A/a_i .
$
Set $r_i=h^k u$, $x=p_i+h^k V$. The limiting equations give
$V=-u^k A_0$ and $u^(2k-2)(A_0 dot A_0)=1$.
Each of the $2k-2$ choices is simple after eliminating $V$.
The other $n-1$ signs are arbitrary.

At a finite off-site limit, independence bounds the coefficients
at the vanishing distances and excludes the anchor among them.
The limiting balance uses the anchor and a nonempty subset
of these weak labels. The sum of its coefficients is nonzero
by affine independence. Hence $Y$ is in the complexified affine
span of the contributing sites. One weak label cannot suffice
since zero squared distance on its line with the anchor would
give equality with that weak site.

With $s>=2$ contributing weak labels this span is an $s$-plane.
Its intersection with the normal space on the last page gives
$Y=B plus.minus upright(i) R v$, with $v$ a real unit normal
within the plane. No further site is null by the sphere
exclusion and real parts. Conversely for each such subset
the weak columns span the direction plane, so the balance
determines their coefficients uniquely. None vanishes by
the same argument with the contributing subset.

Put $r_i=h^(k-1) u_i$ on these labels. For each limiting
coefficient $l_i$ we have $k$ simple choices from $u_i^k=1/l_i$.
The distance rows restrict spatial kernel vectors to the normal
complement of the $s$-plane. There the force derivative projects
to the nonzero coefficient sum times the identity. The $u_i$
columns are independent in the plane. Thus each chart is simple.
There are $2 dot k^s dot 2^(n-s)$ choices per subset.
The exhaustion and constructibility arguments of pages seven
and eight apply verbatim, proving (10).

For odd $k$ flipping one distance changes the corresponding
sign in the force equation. The real simple roots over all
strength signings therefore inject into the simple complex
lifts at a fixed strength vector as on page eight. Division
by $2^n$ then bounds the sign average of ordinary regular
counts. Passing to isolated real roots would also need an
argument such as simultaneous regularization in (4). We
assert no general regularization theorem in this appendix.
