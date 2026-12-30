#set document(title: "Coulomb counts with a very small transverse derivative")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let gr = link("maxwell-green-levels.typ")[Green level estimate]
#let wr = link("maxwell-weighted-rank.typ")[weighted rank argument]
#let wj = link("maxwell-weighted-jets.typ")[weighted jet argument]
#let gc = link("maxwell-green-corridor.typ")[Green corridor]
#let ann = link("maxwell-annulus.typ")[annulus comparison]
#let reg = link("../proofs/Max/Hypotheses/PolyMax/Splitting/Strength.lean")[strength regularization]
#let tr = math.op("Tr")
#let grad = math.nabla

= Paying a logarithm of the derivative depth

Let $n>=4$, $1<=m<=n$, $H,J>=L>=log(n+2)$.
Take real sites $p_i$ in the unit ball in three
dimensions and nonzero signed charges $q_i$, with
$1=abs(q_1)=max_i abs(q_i)$. Require least singular
value at least $e^(-L)$ for every matrix of four
distinct columns from
$
              (1,p_i,norm(p_i)^2), quad (0,0,1).
$
Write
$
 F(x)=sum_i q_i frac(x-p_i,norm(x-p_i)^3), \
 T=n L+H+J, quad B=m^(2/3) L+H+log T.
$
*Theorem.* Suppose
$
          abs(q_i)>=e^(-H) quad (i<=m), \
          abs(q_j)<=e^(-C_* T) quad (j>m),                   quad (1)
$
where $C_*$ is sufficiently large and absolute.
Then the number of isolated off-site zeros with
$
                          norm(D F(x))>=e^(-J)                quad (2)
$
is at most
$
               exp(C(B+L sqrt(n B))log(n+2)) .               quad (3)
$
Use operator norm. There is no test on the least
singular value.

In particular for $L=O(log n)$ and $H+log J<=2 n^(2/3)$
the bound is $exp(O(n^(5/6) log^(5/2)n))$. Thus
(2) can test down to $exp(-exp(n^(2/3)))$ if the
weak group is correspondingly small. There is no
restriction on the sizes of the two groups, nor on
the spread within the weak group.

#pagebreak()
= Two scales

This paper estimate complements the #wr. In that
argument the log of the count costs
$
                O(sqrt(T (m^(2/3)L+H+J))) .
$
For instance with $H,L=O(log n)$, one can now take
$J=n log n$ at the same order of gap in (1), or
$J=n^k$ for arbitrary fixed $k>=2$ with the gap
increased accordingly. The earlier bound is useful
at smaller $J$. The new bound still requires the
derivative test.

As in that argument call the first group strong
and the second weak. Use
$
            B_0=m^(2/3)L+H, quad D=B_0+J,
                  quad E=(B+L sqrt(n B)) log(n+2).
$
Thus $B_0<=B<=C T$ and $D<=T$. We make two
changes to the proof.

+ Use $D$ for the lower bounds on transverse
  minors and for small shells about weak poles.
  A different bound $B_0$ suffices for selecting
  strong signs.
+ Use a single harmonic construction on a curve
  for *all* the starts in one sign packet, by
  the #gr. Its cost uses only the logarithm of
  an area bound. We will have to approximate
  functions on the curve to accuracy $e^(-C T)$.
  Polynomial dependence of the degree on $T$
  suffices, even when $T$ is much larger than $n$.

We give the changes in detail. In particular
there will be no covering of starts by boxes
at the inverse radius of a derivative of size
$e^(-C D)$. Such a covering could be too costly
even near one weak charge.

#pagebreak()
= Signs at two sets of strengths

Begin with affinely spanning sites and generic
strengths as in the #ann. Use complex lifts and
notations from pages three through five of the #wr,
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
              sum_i a_i (x-p_i)/r_i^3=0, \
 Y=(u,y,b)=(1,x,x dot x)/r_1^2, quad v_i=r_i/r_1, \
 N=u b-y dot y, quad G_i=b-2 y dot p_i+u norm(p_i)^2 .
$
Use the bilinear dot product and Hermitian norms.
Thus $N=0$, $G_i=v_i^2$, $v_1=1$. On the strong
graph with just these identities for $i<=m$ put
$
  A=(Y/R_0,(1/(R_1 G_i))_(i<=m)), \
  W=product_(i arrow.r j) frac(1+v_i/v_j,2)
$
with the low-crossing strong cycle there.
Use $R_0=e^(C L)$ and $R_1=e^(C' H)$ large
as there. Then $norm(A)<=1/100$ on actual lifts
for $1/(2n)<abs(a_i/q_i)<2n$ at every label.
On the strong graph with $norm(A)<=3$ all
$abs(G_i)<=e^(C L)$ and at most three are below
$e^(-C' L)$. The estimate for the cycle is
$
            sum_("strong signs") abs(W)^2<=e^(C B_0)          quad (4)
$
at fixed $Y$. Indeed the proof of (4) and (5)
there uses just $O(m^(2/3)L)$ for clipped logs
and $O(H)$ on the edges meeting the at most three
small strong denominators. Also $abs(W)>=1$ on
positive lifts and the ambient first derivative
is bounded by $e^(C B_0)$ on this region, using
the same local branches as on page four there.

#pagebreak()
= The trace target

Freeze the strong strengths at $q_i$, varying
the weak in the indicated box. It suffices to
give a continuous nonnegative weight $U$ on the
actual lifts, subharmonic along local holomorphic
branches, which is at least one at the desired
physical lifts, with
$
            sum_("weak signs") U<=exp(C E) abs(W)^2 .         quad (5)
$
The sum changes weak strengths and corresponding
radicals by the same signs. Indeed at every generic
input in the box
$
                     tr abs(W)^2 <= 2^(n-m) exp(C B_0).
$
This follows by averaging in the strong strengths
using (4) and the #ann, exactly as on page five
of the #wr. The generic degree bound there is
$C n^3 2^n$ and the mean over strong signs costs
$2^(-(m-1)) exp(C B_0)$ per lift. The average of
$tr U$ over weak signs is then at most $exp(C E)$
by (5). The same comparison in just the weak
variables proves the required bound at the given
input. All traces are bounded on the generic
sets and the cost of each round of comparison
is at most $(1+4/(n+1))^n$.

For no weak labels the strong estimate alone
suffices. Otherwise use the strong field
$
       D_i=y-u p_i, quad f=sum_(i<=m) q_i D_i/v_i^3 .
$
The full equation is
$f+sum_(j>m) a_j D_j/v_j^3=0$.
There are two possible pairs of rows to be
used below. They depend only on the strong graph
and the fixed site and strong strength data.

#pagebreak()
= The local problem

Take $l_1,l_2$ to be two components of $f$,
or choose a weak index $i$ and a fixed real
orthonormal frame and use
$
              G_i, quad (D_i)_1 f_3-(D_i)_3 f_1 .
$
In the first case list all weak $G_j$ as
denominators $b_j$. In the second replace $G_i$
by $f_1$. Let $d$ denote the ambient Jacobian
determinant in $Y$ of
$
                     N,G_1,l_1,l_2,Y_s
$
for a fixed coordinate $s$. Throughout
$norm(A)<=3$ the rows and their first two
derivatives have bounds $e^(C H)$ on ambient
balls of radius $e^(-C' H)$ with the strong
branches continued there. Use $v_1=1$ also
in the extension.

At a launch, an actual lift in the weak box,
require
$
 abs(d)>=e^(-C D), quad abs(W)>=1/2, \
 min_j abs(b_j)>=e^(-C D), quad
        sum_j log(M_j/abs(b_j))<=C T                         quad (6)
$
where $M_j=e^(C' L)$ for $G_j$ and $e^(C' H)$
for $f_1$, large upper bounds as above.
For all actual solutions where each
$abs(b_j)>=e^(-C_0 T)/4$ we have
$
           abs(l_1)+abs(l_2)<=exp(C T-2C_* T/3).              quad (7)
$
Here $C$ can depend on $C_0$ chosen after (6).
This is immediate from the full equation for
the first rows. In the other case the $i$ term
cancels in the second row. The first component
of the full equation forces
$abs(a_i (D_i)_1/v_i^3)>=e^(-C_0 T)/8$
and gives the stated upper bound for $abs(G_i)$.

#pagebreak()
= The auxiliary domain

On the strong graph use the smooth curve
$l_1=l_2=0$, $d!=0$ with coordinate $Y_s$.
Choose large fixed $C_0,C_1,C_2$ and put
$
 V=(A,e^(-C_1 D)/d,e^(-C_2 B_0)/W,(e^(-C_0 T)/b_j)_j).
$
Use *all* of $norm(V)<c$ on that curve, with
one regular $1<c<2$. The closure is compact
in the smooth region by these bounds, and the
boundary analytic by regularity. In particular
there are only finitely many components, all with
boundary by the coordinate $Y_s$.

Each launch gives a point $P$ inside over the
same $Y_s$ at distance at most
$exp(C T-2 C_* T/3)$ in $Y$, on the same local
strong branches. Indeed at the launch the inverse
derivative costs $exp(C D)$ and a quantitative
inverse on a ball of radius $exp(-C' D)$ follows
by contraction from the second derivative bound.
Use (7), choosing $C_*$ sufficiently large last.
All the lower bounds in (6) persist at $P$ with
a factor two allowed, and $norm(V(P))<=1/8$.

From $P$ the boundary part with $norm(A)>=1/2$
has harmonic measure at least $9/10$. For the
$b_j$ use harmonicity of the nonnegative sum of
logs in (6) whose starting size is $O(T)$.
Similarly take the logs of upper bounds divided
by $abs(d)$ and $abs(W)$, of respective starting
sizes $O(D)$ and $O(B_0)$. Where $norm(A)<1/2$
at the boundary at least one of these three
quantities is at least $C_0 T/2$, $C_1 D/2$
or $C_2 B_0/2$ respectively. The factor from
the list length is absorbed since $T>=log n$.
Take the three constants sufficiently large.

#pagebreak()
= Area of the selected curve

Over the entire domain on page six,
$
                 sum_(j>m) integral norm(grad G_j)^2
                                     <=exp(C B).            quad (8)
$
We include the details of the adaptation of pages
twenty-three and twenty-four of the #wj.

Cover the $Y$ range by at most $exp(C B_0)$
boxes of diameter $exp(-C_3 B_0)$. In each occupied
box take the base of one point of the domain.
Continue the strong branches over the box by the
local charts on page five, without imposing the
curve equations. Every sign choice used anywhere
in this box has $abs(W)>=e^(-C_2 B_0)/2$ there,
so by the derivative bound it has at least half
this modulus at the chosen base. Take $C_3$ large
after $C_2$. Thus at most $exp(C B_0)$ different
strong branches are used in the box, by (4).

On each one use the ambient derivative matrix of
$N,G_1,l_1,l_2$. Partition the relevant curve part
according to a largest four-column minor, breaking
ties by index. For points assigned to each minor
project to the omitted coordinate. The minor has
modulus at least $e^(-C_1 D)/2$ since $d$ is among
the choices. The other four slopes over the
projection have modulus at most one by Cramer's
rule. In particular all the $G_j$ have bounded
derivatives in this parameter since their affine
coefficients have bounded size.

Fix any fiber of the projection. The assigned
points in it are regular roots of four equations
in four variables, with inverse derivative and
second derivative bounds $exp(C D)$. We claim
there are at most $C T^2$ such points in the box
on this strong branch.

#pagebreak()
= Count on a fiber

Continue ambient branches on the ball of radius
$exp(-C H)$ on page five about the chosen base.
It contains the box in its concentric quarter
ball by the choice of $C_3$. On the half ball
approximate the two functions $l_i$ by Taylor
polynomials of degree at most $C' T$, with errors
through the first derivatives at most $e^(-C'' T)$.
To do this use Cauchy's estimate on complex lines
for the tail on the three-quarter ball, then
differentiate on the half ball. The prefactors
are bounded by $e^(C H)$ and $C''$ may be made
as large as needed before fixing $C'$.

The regular roots under consideration have
disjoint balls of radius $e^(-C_4 D)$ in the fiber
within this half ball. Indeed on a ball of double
this radius the derivative of the four rows after
multiplying by the inverse at the center differs
from identity by at most $1/4$. This follows
from page seven using a sufficiently large $C_4$.
For sufficiently large $C''$, each root persists
as a regular root in its own ball when using the
two polynomials instead. Apply contraction to
the perturbed equations after the same left
multiplication, using $T>=D$.
The remaining rows $N,G_1-1$ have degrees two
and one. Thus Bézout gives the claimed $C T^2$
bound, even in the presence of other components
by a small further perturbation preserving any
finite selection of regular roots.

The projected coordinate range has area bounded
by $e^(C L)$. Change of variables for each projection
and the slope bound now give (8), since
$log(n T^2)<=C B$. This argument requires no
area bound for a curve using the *other* choices
of strong signs.

#pagebreak()
= One weight at all launches

On each component of page six use the #gr
for the weak $G_j$ in the denominator list,
omitting the one replaced by $f_1$ if applicable.
Each of these $G_j$ is nonzero on the closure.
Use its shorter-list convention with $n$, and
$C L,C' B$ for the size and area parameters.
The geometric hypotheses are on page three,
the sector hypothesis holds by affinity in $Y$,
and the area estimate is (8). Use a continuous
boundary function of $norm(A)$ equal to one from
$1/2$ on, zero below $1/3$ and between zero and
one everywhere. Use $p=1/2$. If the list is
empty the harmonic extension alone suffices.

Use directions one for all signs in the input
packet. With the optimized integer of that
estimate, the resulting function $h$ gives
$
    sum_v h<=exp(C E), quad h(P,v)>=exp(-C E)                quad (9)
$
at the points $P$ of page six in the second
inequality, provided the signs match the starting
packet. The first inequality holds everywhere,
summing over listed weak signs at fixed strong
data. Components can all use the same estimates
without summing a cost for their number.

We will use launches where the corresponding
actual weak ratios have angular distances at
most $pi/8$ from one, apart from at most one
additional label. In the latter case also take
the input packets with that direction changed to
the eight equally spaced choices. Sum the tests.
There are only $O(n)$ choices including the
label, absorbed by the constant in (9). The small
transport from the actual lift to $P$ preserves
the $pi/4$ allowance by the lower bounds for the
denominators. We give the uniform transfer next.

#pagebreak()
= Transfer to the actual equation

Over an actual lift at the varying weak strengths,
look for a point of the closed auxiliary domain
over the same $Y_s$ within $e^(-C_5 T)$ in $Y$
on the same local strong branches. Take $C_5$
large after the domain constants, before $C_*$.
There is at most one such candidate. Indeed
throughout this domain $abs(d)>=e^(-C_1 D)/2$.
The local inverse estimate of page six applies
also at each of these points, with its own
absolute constants. Uniqueness in a ball of
radius $e^(-C D)$ proves the assertion.

In the whole comparison ball the listed
denominators have lower bounds $e^(-C_0 T)/4$,
and $abs(W)>=e^(-C_2 B_0)/4$. If a candidate
exists the distance is strictly below half the
threshold by (7) and the same inverse estimate.
Use the square roots of the ratios of the listed
$G_j$ near one to transport actual signs to this
candidate. The ratios are uniformly within $1/100$
of one. Evaluate $h$ there, taking value zero
where there is no candidate.

This weight is continuous and subharmonic on
local holomorphic branches. Indeed inside the
domain the candidate continues holomorphically
in $Y_s$, and the signs agree under continuation.
A limiting candidate is still within the strict
distance threshold, by compactness and the
preceding bounds. On the domain boundary where
a candidate is possible, $norm(A)<1/3$ since
the actual lift has $norm(A)<=1/100$ and the
displacement is tiny even for derivatives
$e^(C H)$. Thus the boundary value is zero and
the pasted function is subharmonic by nonnegativity.
This is also the continuity argument of page ten
of the #wr.

#pagebreak()
= Which real points are covered?

By (9), scaling the weight by $exp(C E)$ with a
sufficiently large constant gives value at least
two at all the stated launches. This retains (5)
with a larger constant by the lower bound for
$abs(W)$ on the support and at most two choices
for the omitted weak sign. No candidate or domain
condition depends on a varying weak strength.

First take the physical roots with (2) and
$
             norm(x-p_j)>=e^(-M D) quad (j>m),              quad (10)
$
where $M$ is a sufficiently large fixed number.
Use the first case of page five and the real
launch calculation on pages eleven and twelve
of the #wr with its scale for derivatives replaced
by $D$. In detail $norm(x)<=exp(C J)$ by decay
and strong distances are at least $exp(-C H)$
by the marked ratio bounds and site separation.
All weak $G_j$ are bounded below by $e^(-C L)$
except possibly one of size at least $e^(-C' D)$,
giving the logarithmic sum in (6). The weak field
and derivative have size at most $exp(C D-C_* T)$.

The derivative of the full field is symmetric
and trace free, hence its second singular value
is at least half its norm. The derivative of $f$
in spatial coordinates therefore has a two-row
minor of modulus at least $exp(-C D)$ since
$f=r_1 F_"strong"$ and the strong field is tiny.
The graph change of coordinates and its inverse
$x=y/u$ cost $exp(C D)$. The normal rows of $N$
and $G_1$ have wedge of size at least $exp(-C L)$
by evaluation on $Y$ and $norm(grad N)>=c$.
Thus for one of boundedly many row choices and
one $Y_s$ we have (6). Sum these weights. The
positive weak ratios need no extra directions.

#pagebreak()
= A shell for each weak pole

We give the remaining details to check that
the smaller cost for the sign test is preserved
when (10) fails. Use pages twelve to fifteen of
the #wr and pages twenty-two to twenty-six of
the #gc with derivative scale $D$. In the
complex ball $norm(x-p_i)<=e^(-C L)$ at a weak
site choose the other branches positive at the
center. Take the ball small enough that all other
weak ratios have angular distances below $pi/8$
from one there. On the smaller balls of radius
$e^(-C' D)$ used below we have $abs(W)>=1/2$
by the derivative estimate of page three.

Write $A_*=D F_("strong")(p_i)$ and
$b_*=F_("strong")(p_i)$. If
$norm(A_*)<e^(-3D)/100$, at most one counted root
lies in the real ball of radius $e^(-M D)$.
Indeed the field omitting $i$ has Lipschitz constant
at most $e^(-D)/10$ there by the strong second
derivative bound $e^(C L)$ and the smallness
of other weak terms. Thus (2) gives
$abs(q_i)/norm(x-p_i)^3>=e^(-D)/4$. On two such
points the inverse square field of $i$ expands
their distance by at least $e^(-D)/4$. Compare
squared distances in polar coordinates, using
the larger radius in the denominator for both
the radial and angular terms.

Otherwise use a sphere $x=p_i+rho v$ in complex
space with $norm(v)=1$, at either
$rho=e^(-M_1 D)$ or $rho=e^(-M_2 D)$.
Take $M>M_2>M_1$ with sufficiently large constants
and separations. On these branches actual solutions
on the sphere satisfy
$
       (A_*+lambda I)v=-b_* /rho+O(e^(-2 K D)),
              quad lambda=a_i/r_i^3 ,
$
where $K$ is large and chosen before $M_1$.
The error uses Taylor's estimate and (1).

#pagebreak()
= The launch on the sphere

Take the first sphere if $norm(b_*)/rho<=e^(-K D)$
there. Otherwise on the second the right side
is much larger than $norm(A_*)+1$. Thus $lambda v$
would be relatively close to a large real vector,
forcing $abs(v dot v)>=1/2$ and hence tiny $lambda$
by (1), an impossibility.

On the first sphere with $abs(v dot v)>=1/4$ use
the two field rows on page five. The missing
distance has $abs(G_i)>=e^(-C D)$ and the small
term of label $i$ permits the same derivative
comparison as on page eleven, now using the
two large singular values of $A_*$.
If $abs(v dot v)<1/4$, use a fixed real orthonormal
eigenbasis of $A_*$. Two coordinates, say one and
two after permutation, have modulus at least $1/4$.
Their eigenvalues $mu_1,mu_2$ differ from $-lambda$
by at most $8e^(-K D)$. Zero trace and the lower
norm bound give
$
     abs(lambda),abs(mu_3-mu_1)>=c e^(-3D),
            quad abs(v_3)<=C e^(3D-K D).
$
Use the second system on page five. The replacement
denominator $f_1$ has modulus at least $e^(-C D)$.
The unnormalized spatial minor in coordinates one
and three is
$
  2 rho^2 (mu_3-mu_1)(v_1^2-v_3^2)+O(rho^2 e^(-K D))
$
by page fourteen of the #wr. The normalization
keeps a lower bound $e^(-C D)$ by the same calculation.
In either case all other denominators have lower
bounds $e^(-C L)$ so (6) holds. The row choices
and eigenbasis permutations require only a bounded
number of tests for each sphere. The one possibly
uncontrolled weak direction was allowed on page nine.

#pagebreak()
= Completion and scope

Sum the scaled weights for the sphere, giving
at least two there on the branches in question.
Take the maximum with one inside on just these
branches of the other ratios. If there were no
such solutions on the sphere use this interior
rule alone and zero elsewhere. As on page fifteen
of the #wr the rules agree in a neighborhood
of each interface point on the actual family.
This gives a continuous subharmonic weight on
local solution branches. The extra one satisfies
(5) up to a constant since only the sign at $i$
is free relative to the strong data, and
$abs(W)>=1/2$ there.

Sum over the weak indices and add the weights
from page eleven. The factor $O(n)$ is absorbed
by $exp(C E)$. Thus page four gives (3), adding
at most one counted root per weak pole in
the small derivative case of page twelve.

Finally take any finite set of isolated roots
satisfying (2) for the original data. Use the
#reg in a neighborhood where the full derivative
norm exceeds $e^(-J)/2$, exactly as on page
fifteen of the #wr. This gives at least the same
number of regular roots for arbitrarily close
data. They persist after passing to affinely
spanning sites and generic strengths. Constant
factor relaxations of the hypotheses, including
normalizing by a similarity and by a common
strength factor, are absorbed by increasing the
scales by absolute constants and taking $C_*$
large initially. This proves the theorem.

Neither the area comparison nor the harmonic
estimate requires a lower bound on a least
singular value of the field derivative. The
use of a *second* large direction, supplied by
real symmetry and zero trace at the real roots,
remains essential in constructing the projection
on page ten. Points below the threshold (2) are
not counted in this result.
