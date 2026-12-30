#set document(title: "An exponential cost for nonnegative complex lift tests")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let ann = link("maxwell-annulus.typ")[annulus argument]
#let scale = link("maxwell-carrier-scales.typ")[twisted cubic construction]
#let core = link("maxwell-weak-core.typ")[weak core estimate]
#let diff = link("maxwell-diffuse.typ")[averaged denominator argument]
#let survival = link("../proofs/Max/Hypotheses/PolyMax/Annulus/Survival.lean")[`Annulus.Survival.below_two`]
#let ii = math.upright("i")
#let disk = math.bb("D")
#let re = math.op("Re")
#let im = math.op("Im")
#let tr = math.op("Tr")

= How small can a physical weight be?

Fix $0<epsilon<1/2$. For all sufficiently large $n$ there are
distinct sites $p_i$ in the real unit ball, positive integer
charges $q_i$ and a regular physical equilibrium $P$ such that
$
                         U(P)<=2^(-(1-epsilon)n) quad (1)
$
for every test described below. All but four charges are one.
The site coordinates are rational with a common denominator at most
$n^A$. Every four distinct columns among
$
                 (1,p_i,norm(p_i)^2), quad (0,0,1)
$
have least singular value at least $n^(-A)$. Here $A$ can be
taken to be $O(1/epsilon)$.

For the test, use all the complex lifts
$
 r_i^2=(x-p_i) dot (x-p_i)!=0, quad
 sum_i a_i frac(x-p_i,r_i^3)=0, quad 1/2<abs(a_i/q_i)<2 . quad (2)
$
The dot product is bilinear. A physical equilibrium uses $a=q$,
real $x$ and positive $r_i$. Regular means invertible spatial
derivative with the radii continued locally.

Require $U>=0$ and plurisubharmonic on (2), including the strength
variables. Thus $U$ is upper semicontinuous and subharmonic on
holomorphic disks. Require also
$
              tr_a U:=sum_((x,r) " at " a) U(a,x,r)<=1 quad (3)
$
outside a proper algebraic exception in the strengths.

The proof uses positivity on complex sheets to keep part of
a sum. Positivity only at real lifts is insufficient for this
step. This is an obstruction to a counting method. The examples
give no large lower bound for the number of real roots.

#pagebreak()
= Quantitative form and strategy

Write $G$ for the supremum at $P$ over the tests on page one,
and $G_"log"$ for the supremum when $log U$ is also
plurisubharmonic, allowing $-infinity$ at zeros.
The latter class includes squared moduli and sums of squared
moduli of holomorphic functions subject to (3).

*Theorem.* For every $H>=C log n$ the examples can use four
charges comparable with $exp(H)$ and give
$
 G &<=2^(-(1-epsilon/3)n)+C n(log n)/H, \
 G_"log" &<=2^(-(1-epsilon)n) quad "if" H>=C n log n . quad (4)
$
Here $C$ can depend on $epsilon$. Taking $H=2^n$ gives (1).
For the logarithmic class the order $n log n$ of the threshold
is sharp, as shown at the end of the note.

The #scale motivates the proof. We use a planar cluster,
where each squared distance factors into linear terms in two
independent complex variables. As long as a sum of logarithms
is low enough, its level in the bidisk must reach a target
disk about some label, without decreasing a test value.
At a visit, a submean on a square-root disk randomizes
the sign at that label. We *delete* it from both coordinates
before continuing.

The initial sum uses both coordinates near the cluster. At the
outer boundary only one can be close. This difference pays for
the increase in the sum at every deletion. By putting the
cluster at a small inverse power of $n$ and tracking the
number of terms still present on the boundary we can delete
almost the entire list.

The four large charges make all sign choices for the remaining
charges available at common strength inputs. They also allow a
direct check of regularity at the physical lift.

#pagebreak()
= The model and its levels

Set $m=n-4$, $d=ceil(48/epsilon)$ and $rho=n^(-d-5)$.
Take $m$ distinct complex numbers satisfying
$
 n^(-d)<=abs(xi_j)<=2n^(-d), quad
               abs(xi_j-xi_l)>=n^(-d-2) quad (j!=l).
$
Write $xi_(j 1)=xi_j$, $xi_(j 2)=overline(xi_j)$.
In the open unit bidisk consider the cover
$
        b_j^2=(z_1-xi_j)(z_2-overline(xi_j)), quad 1<=j<=m . quad (5)
$
Off the divisors the choices in each fiber are independent.
Let $F>=0$ be plurisubharmonic there on the cover, zero in
a neighborhood of the divisors, and extend by zero. Assume
$sum_b F(z,b)<=1$. We will show for every starting branch that
$
                        F(0,b)<=2^(-(1-epsilon/3)n). quad (6)
$

For a set $S$ of deleted labels keep $z$ outside the open
target disks
$
            abs(z_l-xi_(j l))<rho, quad j in.not S, quad l=1,2 .
$
Define the height
$
     Phi_(S)(z)=frac(1,m) sum_(j in.not S)
                    sum_(l=1)^2 log frac(abs(z_l-xi_(j l)),2) .
$
Initially $Phi_(emptyset)(0)<=-2d log n$. On the outer boundary
of the closed bidisk, still outside the open targets, we have
$
  Phi_(S)(z)>=-(1-abs(S)/m)((d+5) log n+log 8) . quad (7)
$
Indeed at least one coordinate has modulus one, giving a
distance of at least $1/2$ to every center in that list.
The other distance for each remaining label is at least $rho$.

#pagebreak()
= Forcing a fresh visit

Over a projected point let $M_(S)(z)$ be the largest, over the
choices of signs outside $S$, of the *sum* of $F$ over all
choices on $S$. This lies in $[0,1]$ and is plurisubharmonic
in the bidisk. Locally off the divisors it is a finite maximum
of sums of plurisubharmonic functions. The maximum and sum do
not depend on the local labeling. The extension is zero near
the divisors.

Start at $z$ outside the open remaining targets, with
$Phi_(S)(z)$ strictly below the right side of (7). Then we may
move to a point of the same height outside the open remaining
targets, without decreasing $M_S$, where at least one coordinate
is on a remaining target boundary.

Indeed this restricted level set is compact inside the bidisk
by (7). At every point $w$ of it on no target boundary the
set contains a nonconstant holomorphic disk through $w$.
Locally $Phi_S$ is the real part of a sum of two holomorphic
functions, one in each coordinate. Keep their complex sum
constant. If one function is constant, vary that coordinate.
Otherwise the two increments are powers of local coordinates
centered at $w$, of orders $d_1,d_2$. Use a disk with
those coordinates equal to $s^(d_2)$ and $a s^(d_1)$ where
$a^(d_2)=-1$.

Consequently the maximum of $M_S+tau norm(z)^2$ for $tau>0$
on our restricted level must be at a target boundary. An
interior maximum would contradict strict submean on the disk.
Let $tau$ decrease to zero and use compactness and upper
semicontinuity. This proves the assertion without any regularity
assumption on the level.

#pagebreak()
= Randomizing one sign

Suppose the visit is at the first-coordinate target for
$j in.not S$. The other case exchanges coordinates.
At this point $z$ use
$
        w_1=xi_j+n rho zeta^2, quad w_2=z_2, quad
                             abs(zeta)<=1 .
$
The visit has a preimage $abs(zeta_0)=n^(-1/2)$.
If the value to be bounded is positive, no factor at the
fixed second coordinate vanishes. The root $b_j$ is a fixed
nonzero multiple of $zeta$. The other roots admit holomorphic
choices depending on $w_1$ alone, by separation.

Choose signs attaining $M_S$ and apply the Poisson inequality
on this disk to the sum over the choices on $S$, continuing
those signs. The function extends by zero through the center.
Relative to uniform angle the Poisson density is at most
$(1+n^(-1/2))/(1-n^(-1/2))$. Opposite boundary points in
$zeta$ project to the same $w$ and have opposite values of
$b_j$, with identical remaining roots. Pairing them and using
nonnegativity gives
$
     M_(S)(z)<=frac(1+n^(-1/2),2(1-n^(-1/2)))
                 max_(abs(zeta)=1) M_(S union {j})(w). quad (8)
$

Choose the maximizing exit. Remove $j$ from *both* lists.
The exit is outside all remaining open targets. At the visit
each of the two terms for $j$ was at least $log(rho/2)$
before division by $m$. Each surviving first-coordinate log
changes by $O(n^(-2))$, since the motion is at most $2n rho$
and distances to the other centers were at least
$n^(-d-2)/2$. Thus
$
    Phi_(S union {j})(w)-Phi_(S)(z)
          <=frac(2,m)((d+5)log n+log 2)+O(n^(-2)). quad (9)
$

#pagebreak()
= Almost all signs

Run the construction for $k=floor((1-epsilon/4)m)$ steps.
At a fraction $f=abs(S)/m$ of deletions, (9) bounds the height by
$
           (-2d+2 f (d+5)) log n+O(1) .
$
This is strictly below the outer boundary bound (7) for
$f<=1-epsilon/4$ and large $n$, since
$
        2d-(1+f)(d+5)>=(epsilon/4)(d+5)-10>=2.
$
The initial point avoids every target. Thus, unless the
starting value is already zero, all $k$ positive visits can
be made. Iterating (8) and using $M_S<=1$ gives
$
          F(0,b)<=2^(-k) exp(O(k/sqrt(n)))<=2^(-(1-epsilon/3)n).
$
This is (6).

*With holes.* We also need the case when $F$ is defined only
outside the closed holes
$
     abs(z_l-xi_(j l))<=s_0, quad s_0=exp(-H/100),
                          quad j=1,...,m, quad l=1,2 .
$
There put
$
      W(z)=sum_(j=1)^m sum_(l=1)^2 log frac(4,abs(z_l-xi_(j l))) .
$
This is positive and pluriharmonic. If $H>=C log n$ with $C$
large enough, the origin is outside all holes and
$W(0)<=C_d n log n$. Apply (6) to
$
                       (F-200W/H)_+ .
$
This function is zero near the holes since $F<=1$, so it
extends by zero as required. Its sheet sum is still at most
one. Thus in the version with holes the right side of (6)
increases by at most $200 W(0)/H$.

#pagebreak()
= Putting the cluster in physical space

Use four anchor positions
$
     p_1=e_1/4, quad p_2=e_2/4, quad p_3=e_3/4, quad
                      p_4=-(e_1+e_2+e_3)/4
$
in the standard basis. Place the $m$ other sites at
$
                      p_(4+j)=delta(re xi_j,im xi_j,0) .
$
Here $delta>0$ is a small fixed rational number, chosen
on the next page.

We can use a common denominator at most $n^(d+8)$, with
no three sites collinear and no four concyclic. Indeed the
anchors are affinely independent. Choose $xi_j$ in a disk
of radius $n^(-d-2)/10$ centered at
$
                  n^(-d) (1+j/n), quad j=1,...,m .
$
These disks meet the size and separation conditions of
page three. Choose successively, avoiding all earlier sites,
lines through pairs and circles through triples. In the
plane of a new disk each forbidden set is contained in a line,
a circle or a point, if nonempty. On an $l times l$ square
grid such a set excludes at most $2l$ points. Taking
$l=10 n^3$ works. A mesh of $n^(-d-7)$ fits such grids
inside the disks, and the fixed denominators from $delta$
and the anchors are harmless.

The lifted four-column lists on page one are independent.
With the infinity column this is noncollinearity. Otherwise
the only case requiring a check is four coplanar sites.
A dependence then makes the squared norm an affine function
on the four sites, giving a circle by completing the square.
A nonzero four-row minor has absolute value at least
$n^(-8(d+8))$ by clearing denominators. The column norms
are bounded, so we may take $A=10(d+8)$.

#pagebreak()
= The four anchor coefficients

For $z$ in the unit bidisk put
$
     X=delta ((z_1+z_2)/2,(z_1-z_2)/(2 ii),0).
$
The bilinear squared distances from $X$ to the model sites
are precisely $delta^2 b_j^2$ in (5). Distances to the
anchors have holomorphic square
roots nearby with magnitudes bounded above and below by fixed
positive constants, taking the positive values at zero.

Use the affine barycentric coefficients $lambda_(i)(X)$ with
respect to the four anchors, and put
$
   R_i^2=(X-p_i) dot (X-p_i), quad
               a_i^*(X)=R_i^3 lambda_(i)(X) quad (1<=i<=4).
$
These coefficients give zero anchor field at $X$. At zero the
$lambda_i$ are all $1/4$. Holding the strengths fixed, the
spatial derivative at zero for this anchor field is
$
    sum_(i=1)^4 frac(1,4) (I-3frac(p_i p_i^top,norm(p_i)^2))
        =frac(1,4)(I-u u^top), quad u=(1,1,1)^top .
$
This is invertible. Choose $delta$ so small that for every $X$
as above this spatial derivative at $X$ with strengths $a_i^*(X)$
is uniformly invertible and
$abs(frac(a_i^*(X),a_i^*(0))-1)<1/4$ for each anchor.

Let $M=ceil(exp(H))$. At the four anchors take $q_i$ to be the
nearest integer to $M a_i^*(0)$, and put $q_i=1$ elsewhere.
Use the common strengths
$
    a_(i)(X)=cases(q_i+M(a_i^*(X)-a_i^*(0)) & quad i<=4,
                         1 & quad i>4) .
$
These lie in the factor-two box, for large $n$, and do not
depend on any of the model signs.

#pagebreak()
= Distinct simple lifts at the same strengths

Off the holes of page six choose the square roots $delta b_j$
at $X$ according to any signs. Keep the other roots as on the
last page. We claim that these choices give a unique nearby
solution to (2) with strengths $a(X)$, inside the closed ball of
radius $s_0^5$ about $X$ and with the chosen roots continued
in this ball.

Indeed every model squared distance at $X$ has modulus at least
$delta^2 s_0^2$ and changes by $O(s_0^5)$ in the ball. Thus
each root continues by the square root of a ratio near one.
Divide the strengths by $M$. Relative to the unrounded anchor
field with coefficients $a_i^*(X)$, the errors in the field
and its derivative are at most
$
     O(n exp(-H) s_0^(-3)), quad O(n exp(-H) s_0^(-5))
$
respectively, including rounding. Both are $o(s_0^5)$ for
$H>=C log n$ with $C$ large enough. The unrounded anchor
field has bounded second derivatives. Subtracting the new
normalized field multiplied by the inverse of the unrounded
anchor derivative at $X$ from the spatial variable gives a
contraction of the ball into itself. This proves the claim
and invertibility at the solution.

Different model signs give distinct lifts, even for coincident
spatial solutions, by the continuation formula for the roots.
The lifts depend holomorphically on each local branch in
$z$ by uniqueness and the implicit function theorem. At zero
the all-positive choices give a real solution by conjugation
and uniqueness. This is the regular physical equilibrium $P$
in (1).

The construction realizes all the sign choices at common
strengths even very close to the deleted holes. We do not
assume any count bound or regularity at other solutions.

#pagebreak()
= Transferring the complex budget

At each input the sum of $U$ on this finite list of lifts
is at most one. To include exceptional inputs, continue the
distinct simple lifts over a common small ball of strengths.
The sum of their weights is plurisubharmonic. Restrict to a
generic complex line and apply submean, using (3) and
nonnegativity away from the finitely many exceptional values.
This proves the bound also at the center.

Pull back $U$ to the model cover off the holes using page nine.
The resulting function $F$ satisfies the hypotheses on page
six. This proves the first bound of (4), including the term
$C n(log n)/H$.

If $log U$ is plurisubharmonic, take instead
$
                (1+frac(log F,T)-200 W/H)_+
$
with value zero at zeros of $F$. It extends by zero across
the holes. Its sheet sum is at most $exp(T)$, since
$(1+frac(log F,T))_+<=exp(T)F$ for $T>=1$ and $F<=1$.
By (6) this test has value at most
$
                       exp(T) 2^(-(1-epsilon/3)n)
$
at the starting point. Put $T=(1-epsilon/2)n log 2$. For large $n$ the value
is at most $epsilon/8$. With $H>=C n log n$ choose the
constant large enough that $200 W(0)/H<=epsilon/8$. Thus
$log U(P)<=-(1-epsilon/4) T$, proving the second bound of (4).

*Locality.* The argument needs the submean property only on
the model family of actual lifts and in the small neighborhoods
used to establish its budget. In particular it applies to tests
on larger boxes, or to tests defined just near this family with
a bound on its sign sum. A prescribed value at one point without
a submean assumption does not suffice.

#pagebreak()

= The other side of the threshold

Assume now that the unit-ball sites span space affinely and
satisfy the full four-column margin of page one for any fixed
$A$. Use arbitrary nonzero real strengths, and put
$
        L=log frac(max_i abs(q_i),min_i abs(q_i)) .
$
If $L=o(n log n)$ then there is a test satisfying (3), with
$log U$ plurisubharmonic, giving weight at least $exp(-o(n))$
at *every* physical lift. Thus the order of the threshold
for $G_"log"$ in (4) cannot be reduced. The #diff already
gives subexponential counting in this range. We give the
extra logarithmic property directly.

Allow $1/n<abs(a_i/q_i)<n$. For each complex solution use
$
    Z=(1,x,x dot x), quad g_i=frac(r_i^2,norm(Z)) .
$
By (3) and (5) of the #diff, for a fixed sufficiently large
$D=D_A$,
$
   &abs(g_i)<=16, quad sharp{ i:abs(g_i)<n^(-D)}<=3, \
   &log frac(16,abs(g_i))<=C_A log n+200L .
$
Order the sites simultaneously for all ranges
$
    abs(g_i)<=t, quad re g_i<=t, quad im g_i<=t, quad t in RR .
$
Each range crosses $O(n^(2/3))$ consecutive pairs. Indeed
the low-crossing argument on page four of the #ann works for
the union, as each range is still a polynomial inequality of
bounded degree in the three real site coordinates.
Include the closing edge, which adds at most one crossing.

#pagebreak()
= A cyclic fractional power

Along this cycle the total variation of $log abs(r_i)$ is
$O_(A)(n^(2/3)log n+L)$. For the truncated $log abs(g_i)$,
cut off below at $-D log n$, integrate the crossing bound
for modulus thresholds. Restoring the three possible exceptions
costs $O_(A)(log n+L)$, and the common factor from $Z$ cancels.

Also, except on $o(n)$ edges $(i,j)$,
$
                       abs(g_i/g_j-1)=O(n^(-1/8)).
$
To see this, ignore edges incident to an exception. For
each dyadic $b$ with $[b,2b]$ meeting $[n^(-D),16]$,
use grids of step $b n^(-1/8)$ on both real and imaginary
axes from just below $-2b$ to just above $2b$. Only
$O_(A)(n^(2/3+1/8)log n)$ edges cross any grid threshold.
When $b<=abs(g_j)<=2b$ the remaining edges have both
coordinate differences bounded by the step.

Choose $alpha>0$ tending to zero with $alpha log n$ tending
to infinity and $alpha L=o(n)$, possible by the hypothesis
on $L$. Use
$
       V(r)=abs(product_((i,j)) frac(1+r_i/r_j,2))^alpha .
$
Its logarithm is plurisubharmonic, and $V>=1$ at physical
lifts by the arithmetic-geometric mean inequality.
For the average over independent signs, cut one edge to
leave a path. Bound that factor and all exceptional factors
by $max(1,abs(r_i/r_j))^alpha$. Their product is at most
$exp(o(n))$ by the variation bound.

#pagebreak()
= From signs to trace

On each remaining edge $r_i/r_j$ is within $O(n^(-1/8))$
of $1$ or $-1$, by factoring the difference of squares.
With sign chosen uniformly, the mean of the corresponding
factor in $V$ is at most
$
     frac((1+C n^(-1/8))^alpha+(C n^(-1/8))^alpha,2)
                                 =1/2+o(1).
$
Successive sign ratios on a path are independent. Thus
the sign mean of $V$ at any lift is at most $2^(-n+o(n))$.

We recall the transfer used here and for the lower bound.
By page three of the #ann, on a sign-invariant Zariski
open dense set of strengths the simple lifts exhaust the
fiber, vary locally as holomorphic graphs and number at
most $O(n^3 2^n)$. The trace of any nonnegative
plurisubharmonic test there is separately subharmonic.
A uniform bound $S$ on its independent strength-sign mean
in the larger box bounds the generic trace on the factor-two
box by $exp(8) S$. Indeed positivity first bounds the trace
by $2^n S$. Each coordinate slice through a generic point
has at most finitely many exceptions, removable for the
subharmonic comparison by this upper bound. Apply the right
half-annulus argument of #ann, centered at each input of the
smaller box with radius $n/2$, successively in all coordinates.
The cost is $(1+4/(n/2+1))^n<=exp(8)$.

For $V$, changing signs of strengths corresponds to the
same sign changes of radii. The sign mean of the trace is
therefore $exp(o(n))$ as an upper bound. Dividing $V$ by
the resulting trace bound on the smaller box proves the
claim of page eleven.

#pagebreak()
= Size and scope of the obstruction

Consider any nonnegative plurisubharmonic test on (2)
with weight at least one at $P$. The generic trace budget
on this box must be at least
$
                            2^((1-epsilon)n)
$
on the examples of (1), by rescaling. A bound only on the
independent strength-sign mean of the trace on the larger
box must be at least $exp(-8)$ times this much, by page
thirteen. The array is chosen *before* the test. Even an
input-dependent choice cannot avoid these losses.

In particular, for one fixed polynomial margin exponent
this method cannot guarantee subexponential cost. Over all
fixed margin exponents there is no uniform saving below
base two. Indeed for all large fixed $A$, take
$epsilon=1000/A$ on page seven. Any uniform logarithmic
saving per site from the leading rate $log 2$ in this
class is at most $O(1/A)$.

This agrees with the Lean theorem #survival,
which bounds the isolated count by
$
                  exp((log 2-delta_A)n), quad delta_A>0
$
for sufficiently large $n$, with the saving depending on
the exponent. That theorem requires the column bounds only
for lists through one suitably strong label. Our examples
satisfy its assumptions by choosing a strongest label,
padding shorter lists by zeros and increasing $A$ to pass
from Euclidean to maximum norms.

The #core in fact gives $n+O(1)$ for the actual
isolated count in our examples for (1) and the logarithmic
case in (4). The core consists of four anchors, since the
geometry is polynomially controlled and the remaining
strengths after normalization are smaller than every inverse
power of $n$.

*Limits.* The proof leaves open improvements for the actual
count, cancellations between complex lifts, and methods
requiring positivity only at real lifts. No new obstruction
or threshold statement here has been formalized in Lean.
