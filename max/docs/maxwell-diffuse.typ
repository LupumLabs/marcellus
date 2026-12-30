#set document(title: "Averaged denominators for subexponential Coulomb counts")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.74em, spacing: 0.96em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let ann = link("maxwell-annulus.typ")[the annulus note]
#let surv = link("maxwell-survival.typ")[the survival argument]
#let dist = link("../proofs/Max/Hypotheses/PolyMax/Annulus/Distance.lean")[the distance estimates]
#let pos = link("../proofs/Max/Hypotheses/PolyMax/Annulus/Physical.lean")[the real lift]
#let split = link("../proofs/Max/Hypotheses/PolyMax/Challenge/Bound.lean")[the regularization theorem]
#let re = math.op("Re")
#let avg = math.op("Avg")

= Averaged denominators

Consider a sequence of arrays of $n$ distinct real sites $p_i in RR^3$
and nonzero signed strengths $q_i$, as $n$ tends to infinity. Count
the isolated off-site zeros of
$
                 F(x)=sum_i (q_i (x-p_i))/norm(x-p_i)^3 .
$
Assume the following site margin for some fixed $A>=1$. Normalize
by similarities so $norm(p_i)<=1$ and every four distinct columns
from
$
           P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1)
$
have least singular value at least $n^(-A)$.
There is no regularity or separation hypothesis on the roots.
Write $Q=max_i abs(q_i)$ and $b_i=log (Q/abs(q_i))$.

*Theorem.* The isolated count is $exp(o(n))$ as an upper bound
under either of the following additional conditions.

+ $max_i b_i=o(n log n)$.
+ The empirical measures of the sites converge weakly to an atomless
  probability. Some nonempty subsets $J_n$ with
  $max_(i in J_n) b_i=O(log n)$ have empirical measures converging
  weakly to a probability giving mass zero to every circle and
  every line. There is no lower strength bound outside $J_n$.

The subsets in the second case can have density tending to zero.
The two limiting probabilities can be different. This result
uses a weighted criterion proved below. Its analytic step replaces
one denominator in #surv by a geometric mean of many distances.
We can then require almost all the local sign tests to pass.
The complex solutions to which we apply the tests still include
all choices of the inverse-distance signs.

#pagebreak()
= The weighted criterion

On $CC^5$ use the symmetric bilinear form
$
 B((s,y,t),(u,v,w))=s w+t u-2 y dot v.
$
Take $z!=0$ with $B(z,z)=0$ and put $g_i=B(z,P_i)$.
Norms here are Hermitian. For $h=20(A+2)$ put
$
 d_i (z)=log frac(16 norm(z),abs(g_i)), quad
 ell_i (z)=min(d_i (z),h log n),
$
taking $d_i=+infinity$ at zero. These are nonnegative even if
$norm(p_i)<=2$. The truncated functions are continuous.

Choose probability weights $w_i>=0$, $sum_i w_i=1$, and put
$
 P(z)=frac(1,n) sum_i ell_i (z)-sum_i w_i ell_i (z) .
$
Assume
$
 max_i w_i b_i=o(log n), quad max_i w_i=o(1), quad (1)
$
$
 sup_(z " complex null") (-P(z)) <= o(log n), quad
 sup_(z " real null") P(z) <= o(log n). quad (2)
$
Both suprema exclude zero. Under (1) and (2) the count is at
most $exp(o(n))$.

*Applications.* The uniform choice $w_i=1/n$ proves the first
case on page one. For the second, use uniform weights on $J_n$.
Its size tends to infinity since the limit is atomless.
Condition (2) follows by bounding the weighted average alone
in the first inequality and the unweighted average alone in the
second. The verification on the next page shows that it suffices
to impose the stated restrictions on every subsequential limit.

The test is one-sided. At complex arguments the weighted
average may be substantially smaller than the unweighted one.
The reverse comparison is needed only at physical arguments.

#pagebreak()
= Weak limits and contacts

Fix either class of null vectors in (2). Normalize them to unit
length. For a sequence of probability measures on the closed unit
ball with a weak limit, suppose every zero set
$
       {p : B(z,(1,p,norm(p)^2))=0}
$
for the chosen class has limiting measure zero. Then the average
of $ell$ divided by $log n$ tends uniformly to zero, where $ell$
is the same truncation with a variable site $p$.

Indeed, given a sequence of tests, pass to a subsequence on which
the tests converge to $z$. The pairings converge uniformly.
For fixed $eta>0$ the normalized integrand is $o(1)$ outside the
closed set where the limiting pairing has modulus at most $eta$.
Inside it the integrand is at most $h$. By the closed-set bound
for weak convergence, the upper limit of the integral is at most
$h$ times the limit measure of this closed set. Let $eta$ decrease
to zero. Compactness of the unit null vectors proves uniformity.

For $z=(s,y,t)$ with $s!=0$ write $y/s=u+i v$ with $u,v$ real.
By nullity the equation in $p$ becomes
$
        norm(p-u)^2=norm(v)^2, quad (p-u) dot v=0.
$
This gives a circle or a single point. If $s=0$ and $y!=0$,
the real and imaginary parts of $y$ are perpendicular nonzero
vectors of equal lengths. The equation is a pair of affine linear
conditions cutting out a line. With $s=y=0$ the zero set is empty.
In particular for a real test it is empty or a point. This proves
the asserted consequences of weak convergence.

More generally one may use nonuniform weights if every weak
limit of the *weighted measures* gives zero mass to each circle
and each line. This forces the largest weight to vanish. Under
the same atomless assumption on all the sites, only (1) remains
to be checked for those weights.

#pagebreak()
= The few deep contacts

For the proof allow site norms up to two and margin $n^(-A-1)$.
The estimates will be uniform also under this relaxation.
Use the following facts from #ann and #dist.
For all sufficiently large $n$, at any complex null $z$,
$
               sharp {i : d_i (z)>=h log n} <= 3 . quad (3)
$
Indeed the four-column exclusion on pages five and six of the
annulus note gives this for $abs(g_i)<= c n^(-5(A+1)) norm(z)$.
It applies to every unit null vector, with no force equation.
This is where we use the full margin.

Take complex strengths $a_i$ satisfying
$
       abs(q_i)/(2n)<= abs(a_i)<=2n abs(q_i).
$
Use all solutions with $x in CC^3$, $z=(1,x,x dot x)$, and
$
      r_i^2=g_i, quad r_i!=0, quad sum_i a_i (x-p_i)/r_i^3=0. quad (4)
$
There is a constant $C_A$ independent of the strengths such that
$
           d_i (z)<= C_A log n + 200 b_i . quad (5)
$
In fact for each $i$ the squared moduli $abs(r_j)^2$ are all at most
$M_i^200 abs(r_i)^2$, for $M_i=16 n^(A+5) exp(b_i)$, by
#raw("Annulus.distance_bound_at"). The Euclidean singular value
bound implies the reciprocal maximum-norm bound used there, losing
at most $sqrt(5)$, and $M_i$ dominates all ratios
$abs(a_j)/abs(a_i)$. By (3) some $d_j (z)<h log n$, proving (5).
One can also use the one-label argument on pages two and three
of #surv with the actual relative strength in place of its lower
bound.

Only three terms of $sum_i w_i (d_i (z)-ell_i (z))$ can be nonzero.
By (1) and (5), uniformly on these complex solutions,
$
                 sum_i w_i (d_i (z)-ell_i (z))=o(log n). quad (6)
$

#pagebreak()
= A collection of local normalizations

Fix an integer $k>=2$ and a small $tau>0$, both independent of
$n$. Partition the labels into groups of size $k$ and $o(n)$
singletons, with a norm $H_i$ of a holomorphic linear vector in
$z$ for each label, common within its group. Write $L=(log n)/20$.
For every complex null $z$ we arrange
$
 16 n^(-h) norm(z)<=H_i (z), quad abs(g_i)<= H_i (z) <= C norm(z),
 quad (7)
$
$
 abs(g_i-g_j)<=C exp(-2L) H_i (z) quad "in each group", quad (8)
$
$
 0<=frac(1,n) sum_i (log frac(H_i (z),16 norm(z))+ell_i (z))
         <= tau L. quad (9)
$
We give the construction, a repeated use of the normalization in
#surv.

First allow a proportion $gamma>0$ of singletons, and pick small
$b,theta>0$, $b<1$. From any pool of at least $gamma n$ labels
we can extract a set $J$ of at least $c n$ labels with a common
normalization, where $c>0$ depends on $A,gamma,b,theta$. Add
the five auxiliary columns $n^(-h-2) e_a$ in the standard basis.
Choose a basis $Q_1,...,Q_5$ among the pool and the auxiliary
columns maximizing absolute determinant. The other columns have
coordinates of magnitude at most one in this basis. Set
$
       H(z)=sqrt(5) (sum_a abs(B(z,Q_a))^2)^(1/2).
$
The upper bounds of (7) follow, with an absolute constant.
As long as at least four labels are present, (3) gives the
lower bound too.

If for some complex null $z$ at least a fraction $theta$ of the
current labels have $abs(g_i)<=exp(-b L) H(z)$, retain only
those labels and start again with the same auxiliaries.
Otherwise use the current set as $J$.

#pagebreak()
= Cost of changing frames

Each restriction reduces the maximal absolute determinant by a
factor at most $C exp(-b L)$. Indeed every retained or auxiliary
column in the old basis has pairing of modulus at most
$C exp(-b L)$ with the unit row of normalized $B(z,Q_a)$.
For auxiliaries this follows from (7) and their scale. Complete
the row to a unitary matrix. The first row of the transformed
coordinates is small while all entries are bounded. The claim
follows by determinant expansion. The maximum starts bounded and
is always at least $n^(-5(h+2))$ by the auxiliary basis, so there
are at most $O_A (1/b)$ restrictions. In this bounded number of
steps the size stays at least $c n>=4$ for large enough $n$.
This proves the extraction claim.

Extract disjoint sets $J$ until the remainder has size less than
$gamma n$. This takes boundedly many steps. In each $J$ partition
the real coordinate cube $[-1,1]^5$ of its basis into $O(n^(1/2))$
boxes of side at most $n^(-1/10)$, and form groups of $k$ within
each box. Inequality (8) follows by Cauchy–Schwarz. Make the
leftovers and the final remainder singletons, using
$H_i (z)=16 norm(z)$ for the final remainder.

Each summand of the mean in (9) is nonnegative by (7) and at
most $h log n+O(1)$. On $J$, except for at most $theta abs(J)$
labels, it is at most $b L$, since $ell_i<=d_i$. The total mean
is at most
$
             b L+(theta+gamma)(h log n+O(1)).
$
Choose $b,theta,gamma$ small enough for (9). The number of
singletons is at most $gamma n+O_(A,k,b,theta,gamma) (n^(1/2))$.
Taking successively smaller fixed $gamma$ and increasing the
thresholds for $n$ gives $o(n)$ singletons as claimed. All three
inequalities have constants independent of this last choice.

#pagebreak()
= A subharmonic threshold

At each lift (4) put $T_i=log(H_i (z)/abs(g_i))>=0$. In each
group choose one representative $j$. The group passes if
$re(r_l/r_j)>0$ for every label $l$ in it. Let $s_i$ be 1 for
a passing group and 0 otherwise. Form
$
 W=frac(1,n) sum_i s_i (1-T_i/L)_+, quad
 U=frac(1,n) sum_i log H_i (z)-sum_i w_i log abs(g_i).
$
The second term is the log of a geometric mean. No branches of
fractional complex powers will be needed.

*Subharmonicity.* The function $W+U/L$ is continuous and
subharmonic on any holomorphic branch in a scalar parameter.
For a label with $T_i<=L$, (8) shows that within its group every
$g_l/g_i$ is within $C exp(-L)$ of one. Thus every $g_l/g_j$
has positive real part for large enough $n$. In particular
$r_l/r_j$ avoids the imaginary axis and the flag is locally
constant, also at equality $T_i=L$.

Combine the terms for index $i$ inside the two uniform averages.
Where it passes and $T_i<=L$, the combined term equals, locally,
$
    max( frac(log H_i (z),L), 1+frac(log abs(g_i),L)).
$
This is subharmonic. The first function is the log norm of a
nonvanishing holomorphic vector divided by $L$, and the second
is harmonic. Where the label fails with $T_i<=L$, or $T_i>L$
whatever the flag, the term is locally just the first function.
The remaining weighted sum in $U$ is harmonic since no $g_i$
vanishes. This proves the assertion, including at the cutoff.

For any fixed $0<tau<1/8$ use the test
$
               V=(W+U/L-1+3 tau)_+ . quad (10)
$
It is again continuous and subharmonic on each branch.

#pagebreak()
= What the threshold detects

All bounds below are for fixed $k,tau$ and sufficiently large $n$.
On every complex lift in (4), equations (2), (6) and (9) give
$
 U=frac(1,n) sum_i (log frac(H_i (z),16 norm(z))+ell_i (z))
         -P(z)+sum_i w_i (d_i (z)-ell_i (z))
    <=2 tau L.
$
Thus $0<=V<=5 tau$. It can be positive only if
$
                W>1-5 tau . quad (11)
$
This requires more than $(1-5 tau)n$ labels in passing groups.

On positive lifts of real physical equilibria all groups pass.
For each label with $d_i<=h log n$, its combined contribution
from the two uniform averages is at least
$
          1+frac(log (16 norm(z))-ell_i (z),L).
$
For the at most three other labels the same lower bound minus
one holds by (7). Summing and using $d_i>=ell_i$ gives
$
             W+U/L>=1-3/n-P(z)/L>=1-tau .
$
Here we use the second, real part of (2). Thus $V>=2 tau$
at each positive physical lift.

At any fixed complex lift, change all $r_i$ by independent uniform
signs. A group of $k$ passes with probability at most $2^(1-k)$.
Given the sign of the representative each other sign has at most
one successful choice. The group events are independent. For $m$
groups of size $k$, (11) requires at least
$(1-5 tau)n/k-o(n)$ of them to pass. By summing over the at most
$2^m$ choices of passing groups,
$
          avg_s V(x,s r) <=
               5 tau dot 2^(-n+(5 tau+2/k)n+o(n)) . quad (12)
$
The configurations tested here are solutions with the corresponding
changes in the strengths. Their magnitudes are unchanged.

#pagebreak()
= From sign averages to isolated roots

Assume first that the sites affinely span $RR^3$. On a nonempty
sign-invariant Zariski open set of strengths there are a constant
number $D<=C n^3 2^n$ of simple solutions (4), locally holomorphic
in the strengths, by page three of #ann. Take the trace $S$ of
$V$ over these solutions. It is separately subharmonic. Choose
generic $a^0$ arbitrarily close to $q$ within a factor two in
each magnitude. Vary each entry by factors of modulus between
$1/n$ and $n$.

The independent sign average of $S$ is bounded everywhere on
these generic inputs by $D$ times the right side of (12).
Indeed $(x,r)$ at $a$ corresponds bijectively to $(x,s r)$
at $s a$. Use the right half-annulus
#link("../proofs/Max/Hypotheses/PolyMax/Annulus/Pair.lean")[pair comparison]
in each coordinate as in #ann. The full cost is
$(1+4/(n+1))^n<=exp(4)$, giving
$
                 S(a^0)<=5 tau exp(4) D dot 2^(-n+(5 tau+2/k)n+o(n)).
$
The comparison applies directly. The log norm of a holomorphic
vector has a touching harmonic minorant at each nonzero value,
using the log modulus of a unit linear functional attaining the
norm there. Sums, local maxima of finitely many such functions
and addition of harmonic terms preserve this property. Each slice
through a generic input has finitely many excluded points, and
the trace is uniformly bounded on approach to them.

Any finite selection of $M$ regular physical zeros has distinct
simple positive lifts, by #pos. Continue them locally as the
strengths vary. Taking $a^0$ to $q$ and using nonnegativity and
continuity yields the same upper bound for $2 tau M$. Consequently
$
                 M<=2^((5 tau+2/k)n+o(n)).
$
First letting $n$ increase for fixed $tau,k$, then taking $tau$
arbitrarily small and $k$ arbitrarily large proves the claim.

For the original arrays, use #split to move the sites arbitrarily
little with strengths fixed and preserve the isolated count as
regular roots. A further small perturbation gives affine span
while preserving any finite selection by the implicit function
theorem. Keep the relaxed geometric bounds of page four. Since
the truncated profiles are continuous on a compact test set for
each fixed $n$, these perturbations can also preserve (2), for
example changing each profile by at most $1/n$ uniformly.

#pagebreak()
= Scope and verification

The proof uses two distinct effects of the column margin. It
bounds the number of deep contacts at any one complex point,
and it allows the depth of such a contact to be charged to the
logarithmic strength loss at *that label*. The uniform weights
then permit $o(n log n)$ loss at even the weakest sites. The
nonuniform alternative ignores the strength loss on any subset
that carries no weight.

For instance, suppose $n$ sites are approximately uniformly
distributed in a three-dimensional ball, with a margin as on
page one. A growing but vanishing fraction can carry all the
substantial strengths, provided that subfamily too approaches
a diffuse distribution as specified there. All the other sites
can have arbitrarily small nonzero strengths. More generally
the weighted criterion compares the two distributions only
against the displayed truncated profiles. It does not require
weak convergence or absolute continuity.

These conditions can fail. With only a single appreciable charge
and all the others smaller by a factor $exp(n^2)$, (1) would force
each weight except the first to be $o(log n/n^2)$, contradicting
the required vanishing of the largest weight. This obstruction
concerns the criterion, without making any assertion of many
equilibria in that example. The argument also retains a quantitative
restriction on the sites.

*Formal status.* The isolated-to-regular reduction, the simple
lift and the one-label ratio estimate have Lean proofs in the
linked sources. #link("../proofs/Max/Hypotheses/PolyMax/Annulus/Fractional.lean")[A separate Lean argument]
covers the first regime and allows discarding a vanishing fraction
of labels from the controls. The weighted criterion, its analytic
test and the diffuse limit argument here are paper proofs.
