#set document(title: "Annulus bounds with arbitrary charge ratios")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 15pt, lang: "en")
#set par(leading: 0.71em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let ann = "maxwell-annulus.typ"
#let attain = "../proofs/Max/Hypotheses/PolyMax/Challenge/Bound.lean"
#let re = math.op("Re")
#let avg = math.op("Avg")
#let grad = math.nabla

= Annulus bounds with arbitrary charge ratios

Let $p_1,...,p_n in RR^3$ be distinct, with $norm(p_i)<=1$ after
a similarity. Set
$
 P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1).
$
Let the signed strengths $q_i$ be nonzero. Fix $A>=1$.
Suppose there is one label $o$ with
$abs(q_o)>= n^(-A) max_i abs(q_i)$ such that every matrix of
*four* distinct columns from this list *including* $P_o$ has
least singular value at least $n^(-A)$. The other three columns
may include $P_infinity$.

*Theorem.* There are $c_A>0$ and $n_A$ depending only on $A$
such that, for $n>=n_A$, the number of isolated off-site zeros of
$
 F(x)=sum_i q_i (x-p_i)/norm(x-p_i)^3
$
is at most $2^n exp(-c_A n)$.

If all four-column lists satisfy the margin, take $o$ of
largest strength magnitude. There is no restriction on the ratio
of the smallest strength
magnitude to the largest. The estimate includes singular zeros and
neutral arrays. The saving in the exponent can be very small.

#link("../proofs/Max/Hypotheses/PolyMax/Annulus/Survival.lean")[The Lean proof]
allows zero strengths off the anchor. The proof here uses a
different sign test. Both use the complex incidence and trace
comparison of #link(ann)[the annulus argument].

The change here is to test signs in disjoint groups of close
columns. A group contributes only where its distances are safely
away from zero. We use a subharmonic function to keep a large
total contribution at the initial positive lifts while suppressing
the average over all choices of signs.

#pagebreak()
= Complex lifts and one protected distance

First suppose the sites affinely span $RR^3$, allowing
$norm(p_i)<=2$. Use the same column hypothesis. On $CC^5$ use the
bilinear form
$
 B((h,x,w),(k,y,v))=h v+k w-2x dot y.
$
Write $z=(1,x,x dot x)$ and $g_i=B(z,P_i)$, so
$g_i=(x-p_i) dot (x-p_i)$ and $B(z,z)=0$. Vector norms are
Hermitian. For variable complex strengths $a_i!=0$ use all lifts
$
 r_i^2=g_i, quad r_i!=0, quad
 sum_i a_i (x-p_i)/r_i^3=0 . quad (1)
$
We need two geometric facts, for sufficiently large $n$.

+ At any such $z$, regardless of the field equation, there are
  no four labels *including* $o$ for which all
  $abs(g_i)<= c n^(-5A) norm(z)$.
+ At every solution of (1) with
  $abs(a_o)>=n^(-A-3) max_i abs(a_i)$,
  $
             abs(g_o)>= n^(-C_A) norm(z). quad (2)
  $
  The other magnitudes have no lower bound.

For clarity these follow from the distance argument in
#link(ann)[the annulus note] as detailed next. The first fact is
the four-column exclusion there with
$delta=n^(-A)$, $epsilon_0=c delta^5$. In brief, four such small
pairings would put $z/norm(z)$ within $O(epsilon_0/delta^3)$
of a single real line complexified. On that line the negative
of the real form is bounded below by $c' delta^2$ on unit vectors.
Nullity is impossible for sufficiently small absolute $c$.
The second fact requires a lower strength bound only at the
one specified label.

#pagebreak()
= Why the other strengths can be small

Normalize $max_i abs(a_i)=1$, put $eta=n^(-A-3)$ and
$Z=z/norm(z)$. Use
$
  I={i: abs(B(Z,P_i))<=epsilon_0}, quad
  l_i=a_i/(r_i/sqrt(norm(z)))^3 .
$
Suppose $o in I$, the only case left for (2). Then $1<=abs(I)<=3$.
The proof of the angle estimate (10) in #link(ann)[the annulus note]
gives
$
 "dist"(Z,"span"_CC ({P_i:i in I} union {P_infinity}))
      >= c eta delta^5/n =: gamma .
$
Indeed for at least two labels the stronger bound $c delta^4$
uses only the columns in $I$ and $P_infinity$, a list containing
$o$. For $I={o}$ use the exclusion of
$norm(x-p_o)<c eta delta^2/n$ from (9) there, which uses only
$abs(a_o)>=eta$ and the upper bounds for all other strengths.
In this last case if $abs(B(Z,P_o))>c' eta delta^5/n$
then (2) already holds, so the single-label angle argument
can use this smaller cutoff.

By (1), $sum_i l_i P_i in "span"_CC {Z,P_infinity}$.
The angle and the column margin imply
$
 c delta gamma max_(i in I) abs(l_i)
 <= "dist"(sum_(i in I) l_i P_i, "span"_CC {Z,P_infinity})
 <= C n epsilon_0^(-3/2).
$
For the first inequality, an error of size $e$ in approximation
by $alpha Z+beta P_infinity$ forces $abs(alpha)<=e/gamma$ by
the angle. Then $delta max_(i in I) abs(l_i)<= e+abs(alpha)$
by the singular value bound. The second inequality sums the
omitted terms. Finally
$
 max_(i in I) abs(l_i) >= eta abs(B(Z,P_o))^(-3/2).
$
This proves (2) with a constant depending only on $A$.

#pagebreak()
= A change of coordinates and a large subfamily

Fix $L=(log n)/20$. We will choose small constants
$0<b<1/4$ and $0<theta<1/4$ depending on $A$.
Fix a large $D$ depending only on $A$ as specified later. There is a subset $J$ of at least $c_(A,b,theta) n$ labels
and a real basis $Q_1,...,Q_5$ such that, writing
$
 N(z)= (sum_(a=1)^5 abs(B(z,Q_a))^2)^(1/2),
$
we have the following properties.

+ $N(z)<=C norm(z)$ with an absolute $C$. Every $P_i$, $i in J$,
  has all its coordinates in this basis bounded by one.
+ For every $z=(1,x,x dot x)$ in the region
  $N(z)>n^(-D) norm(z)$, fewer than $theta abs(J)$ indices $i in J$
  satisfy
  $
                 abs(g_i)<= 10 exp(-b L) N(z). quad (3)
  $

*Construction.* Start with all labels. At every stage adjoin the
five auxiliary columns $n^(-D-2) e_a$, with $e_a$ the standard
basis. Select five columns among the current list
and the auxiliary ones maximizing the absolute determinant.
Its value is between $n^(-5D-10)$ and an absolute constant.
All the current coordinates are bounded by one by Cramer's rule.
All basis columns have bounded norm.

Throughout the indicated region, pairings with every auxiliary
column are bounded by $2n^(-D-2) norm(z)<=exp(-b L) N(z)$ for
large $n$. Even if the current sites lie in a plane or on a
circle, the normalization is defined and the added columns have
small pairings. A later cutoff will let us ignore directions
with $N(z)<=n^(-D) norm(z)$.

#pagebreak()
= Selecting groups

If (3) fails as a bound on the number of small pairings, restrict
to the labels satisfying its displayed inequality at a witness $z$.
Every remaining column and every auxiliary column, expressed in
the current basis, now has a pairing of modulus at most
$10 exp(-b L)$ with the unit complex row
$
                 (B(z,Q_a)/N(z))_(a=1)^5.
$
Consequently the next maximal determinant drops by a factor
at most $C exp(-b L)$. Indeed rotate this row to the first
coordinate by a unitary change and apply the row norm bound
on determinants. All remaining entries have bounded size.
The determinant floor limits the number of restrictions to a
constant depending only on $A,b$. Each keeps at least a fraction
$theta$ of the labels. For sufficiently large $n$ all the lists
thus used have at least four labels. This proves the claim.

Fix an integer $k>=2$, independent of $n$, to be chosen later.
Divide the coordinate cube $[-1,1]^5$ into boxes of side at most
$n^(-1/10)$, using $O(n^(1/2))$ boxes. In each box form disjoint
groups of $k$ labels, discarding fewer than $k$ there.
Write $m$ for the number of groups, so $k m>=abs(J)/2$ for large
$n$, and choose one representative $i(j)$ per group $j$.
For labels $i$ in group $j$, put $G_j=g_(i(j))$. We have
$
        abs(g_i-G_j)<=sqrt(5) exp(-2L) N(z). quad (4)
$
Define
$
        T_j=log frac(4N(z),abs(G_j)).
$
These are nonnegative at every lift. In the indicated region at most $2theta m$
representatives have $T_j>=b L$, since then the entire group
satisfies the small-pairing inequality in (3).

#pagebreak()
= A local sign test

On $T_j<L$, all labels in group $j$ satisfy
$
 abs(g_i/G_j-1) <= sqrt(5)/4 exp(-L) < 1/2
$
by (4). In particular $r_i/r_(i(j))$ cannot have zero real part.
Put $a'_j=1$ if these ratios all have positive real part,
$a'_j=0$ otherwise. This flag is locally constant on $T_j<L$.
Only there will it be used. With $u_+=max(u,0)$ define
$
 h_j=a'_j (1-T_j/L)_+^2, quad
 W=1/m sum_(j=1)^m h_j, quad 0<=W<=1,
$
taking $h_j=0$ wherever $T_j>=L$.

Two features motivate this definition.

- At positive lifts of real physical roots in the region every
  tested group passes. Hence $W>=(1-2theta)(1-b)^2$.
- At an arbitrary complex lift, under independent uniform sign
  changes of the $r_i$, each tested group passes with probability
  $2^(1-k)$ and the groups are independent. Thus $m W$ is dominated
  by a binomial variable with parameters $m,2^(1-k)$.

We need to convert this gap into a comparison between different
inputs. At a point of a holomorphic branch of (1) each $T_j$ is
smooth with the same nonnegative Laplacian in any one complex
parameter. We have
$
        Delta T_j = Delta log N(z)=: Omega >=0.
$
Indeed $G_j$ is holomorphic and nonvanishing, and $log N(z)$
is the log norm of a holomorphic vector without a common zero.
The nonnegativity follows directly from Cauchy–Schwarz.

The weights $h_j$ and $W$ have continuous first derivatives
across the cutoff. The next two pages give an explicit correction
to $log(epsilon+W)$ to obtain a subharmonic function.

#pagebreak()
= A bounded subharmonic correction

Use the protected label $o$ satisfying (2). Set
$
 U=log frac(N(z),abs(g_o)) + (2A+3) log n.
$
By (2) and $N(z)<=C norm(z)$, we have $5 U/L<=B_A$ for some
$B_A>=1$ depending only on $A$. Also $Delta U=Omega$.
Choose $D=C_A+2A+10$ using the exponent in (2).
Where $N(z)<=2 n^(-D) norm(z)$ we have $U<=-2 log n$
for large $n$.

At physical lifts $U>=0$. Indeed any two distinct selected sites
have distance at least $c n^(-A)$ by the column margin, using
a list including $o$. At real $x$, at least one of their squared
distances is at least $c' n^(-2A) norm(z)$, by separation on
$norm(x)<=4$ and directly outside. Thus
$sqrt(5) N(z)>= c' n^(-2A) norm(z)$, and $abs(g_o)<= C norm(z)$.
In particular these lifts are in the region of page four.

Take
$
 epsilon=exp(-B_A-8), quad theta=epsilon/16,
 quad b=epsilon^2/16,
$
$
 Phi(t)=(b L)^2-(b L-t)_+^2, quad
 u=log(epsilon+W)+5U/L-frac(4,epsilon^2 L^2) avg_j Phi(T_j).
 quad (5)
$
Here $avg_j$ is the arithmetic mean over groups. The last
correction has size at most $4b^2/epsilon^2<=1$ since $T_j>=0$.
Replacing $u$ by $max(u,-6)$, we obtain
$
 u>=-2 quad "at positive physical lifts",
$
$
 u<= B_A+1 quad "everywhere", quad
 u<=-6 quad "if" W<=epsilon . quad (6)
$
The lower bound on $W$ on page six exceeds $1/2$ at positive lifts.
Where $N(z)<=2 n^(-D) norm(z)$ the modified function is locally
constant. It is enough to prove subharmonicity of (5) on the
region of page four and then take the maximum.

#pagebreak()
= The Laplacian calculation

Let $R=epsilon+W$ and abbreviate $s_j=sqrt(h_j)$.
Call $T_j<b L$ ordinary and the other indices exceptional.
At most $2theta m$ are exceptional. Write
$
 E=avg_(j) bold(1)_(T_j<b L) norm(grad T_j)^2, quad
 D=avg_(j) bold(1)_(b L<=T_j<L) a'_j norm(grad T_j)^2,
$
extending the flag by zero for $T_j>=L$. On ordinary indices
$s_j<=2h_j$. Thus $avg_j s_j<=2W+2theta<=2R$.
Differentiating the cutoff on either side gives
$
 Delta W >= 2D/L^2-4R Omega/L .
$
Also, by separating the two sums in
$grad W=-(2/L) avg_j s_j grad T_j$ and using Cauchy–Schwarz,
$
 norm(grad W)^2 <= 8/L^2 (E+2 theta D).
$
Since $R>=epsilon>=8theta$, the term $2D/(R L^2)$ absorbs
the exceptional gradient term in the logarithm. Consequently
$
 Delta log R >= -4 Omega/L-frac(8E,epsilon^2 L^2).
$
Finally
$
 Delta avg_j Phi(T_j)<=2b L Omega - 2E.
$
In (5) this gives $Delta u>=(1-8b/epsilon^2) Omega/L>=0$.

These inequalities hold distributionally. Locally the cutoffs
are continuously differentiable with locally Lipschitz first
derivatives. Near $T_j=L$ the ratios defining the flag still
avoid the imaginary axis by (4), so the flag extends locally
constantly across the threshold. The other threshold is handled
by the same squared positive part. Each level either has measure
zero or the real analytic $T_j$ is constant locally, when its
gradient vanishes. Thus the almost everywhere calculation has
no missing boundary terms.

#pagebreak()
= Exponential separation after averaging signs

Take $k$ sufficiently large depending only on $epsilon$, so
$p=2^(1-k)<=epsilon/4$. Under the independent signs the exponential
moment bound on page six gives
$
 "Pr"(W>epsilon) <= exp(-m epsilon)(1+p(exp(1)-1))^m
     <= exp(-m epsilon/2).
$
For
$
        lambda=frac(epsilon,4(B_A+7))>0
$
put $V=exp(lambda m u)$. This function is positive and
subharmonic along the branches by convexity and monotonicity
of the exponential. By (6) it satisfies
$
 V >= exp(-2 lambda m) quad "at positive physical lifts",
$
$
 avg_s V(x,s r)
   <= exp(-6 lambda m)
     +exp(-m epsilon/2+lambda m(B_A+1))
   <=2 exp(-6 lambda m). quad (7)
$
Here $s r$ denotes the componentwise sign changes. The lift
$(x,s r)$ belongs to the fiber at the changed strengths $s a$,
which still satisfy the hypothesis in (2).

This gives an exponential gain from even one selected subfamily
of positive density. The gain concerns the full trace, since the
summands are nonnegative. No labeling of branches across critical
values, stopping of random paths or independence across successive
branch choices is used.

The constants may be inefficient. In particular $m>=c n$
with $c>0$ depending on $A$ via the determinant iteration and
$k$, and $lambda$ depends on $A$ via $B_A$. Crucially both choices
are independent of all strength ratios.

#pagebreak()
= Passing from the trace to the physical count

Use the specified label $o$. By the generic trace
argument of #link(ann)[the annulus note], there is a nonempty
sign-invariant Zariski open set of strengths with a constant
number $D_0<=C n^3 2^n$ of solutions of (1), all simple.
Only full affine span is needed for this claim.

Take generic $a^0$ near $q$ with
$abs(a_o^0)>=n^(-A) max_i abs(a_i^0)/2$.
On the product of annuli
$
 a_i=a_i^0 zeta_i, quad 1/n<=abs(zeta_i)<=n,
$
we have $abs(a_o)>=n^(-A-3) max_i abs(a_i)$.
The trace $S(a)$, the sum of $V$ over all solutions, is separately
subharmonic at generic inputs by local analytic continuation.
It is uniformly bounded there by $D_0 exp(lambda m(B_A+1))$,
including on approach to the exceptional set.

By sign invariance of the generic set and (7), the average
of $S$ over independent signs is at most
$2D_0 exp(-6 lambda m)$ there. Apply the right half-annulus comparison and successive sign averages of #link(ann)[the annulus note]
with radius $n$, at total cost $(1+4/(n+1))^n<=exp(4)$. Each slice through a generic point
excludes only finitely many inputs, and the subharmonic
maximum principle used there applies to continuous
subharmonic functions. Thus
$
 S(a^0)<=2 exp(4) D_0 exp(-6 lambda m).
$
At any real regular equilibrium the positive lift is simple
in (1), by elimination of $r$ on its local analytic graph.
Continue any $M$ distinct such lifts locally, and let generic
$a^0$ approach $q$. By continuity of $V$ and positivity of all
summands,
$
 M exp(-2 lambda m)<=2 exp(4) D_0 exp(-6 lambda m).
$

#pagebreak()
= Isolated roots and scope

The resulting bound
$
 M<=C n^3 2^n exp(-4 lambda m)
$
implies the asserted strict saving for large $n$ since
$m>=c n$. It remains valid with a different constant after
replacing $A$ by $A+1$.

Now return to the original hypotheses. Apply the checked
one-site regularization
#link(attain)[`Challenge.attain`] to keep all strengths, move
the sites arbitrarily little, and obtain at least as many
regular roots as the original isolated count. If necessary move
the sites once more to attain full affine span, retaining the
list of regular roots by the implicit function theorem. This is
possible for $n>=4$. By continuity the two perturbations can keep
all norms at most two and all the required singular values at
least $n^(-A-1)$. This proves the theorem.

*Scope.* The analytic argument uses the column margin twice.
The protected distance bounds the correction in (5). Separately,
real site separation keeps the normalization large at physical
lifts. The cutoff permits the selected columns to be arbitrarily
nearly dependent away from $o$. For example, the estimate can
allow all sites other than $o$ on a common circle.

The proof gives a strict saving in the exponential base when $A$
is fixed. It does not give a subexponential estimate for arbitrary
strengths or a uniform saving for unrestricted supports. In
particular, applying a generic perturbation to an array with very
small geometric margin need not supply a polynomial lower bound
on that margin.


#pagebreak()
= Exact incidences and weighted field sums

A second variant allows exact dependencies even at the largest
charge. Keep $A>=1$, $norm(p_i)<=1$, distinct sites, nonzero
strengths normalized by $max_i abs(q_i)=1$. Assume every
*linearly independent* list of at most four columns among
$P_1,...,P_n,P_infinity$ has least singular value at least
$n^(-A)$. For off-site real $x$ set
$
 T=norm((1,x,x dot x)), quad
 cal(V)=sum_i q_i/norm(x-p_i), quad
 cal(S)=sum_i q_i/norm(x-p_i)^3 .
$

*Exact incidence theorem.* The same conclusion
$2^n exp(-c_A n)$ for large $n$ holds for each of these counts.

+ If no three sites are collinear, count the isolated roots
  satisfying $sqrt(T) abs(cal(V))>=n^(-A)$.
+ If $min_i abs(q_i)>=n^(-A)$, count the isolated roots
  satisfying $T^(3/2) abs(cal(S))>=n^(-A)$. Collinear triples
  are allowed.

For strengths all of one sign these value tests hold automatically
for large $n$, by using the largest charge and
$norm(x-p_i)<=C sqrt(T)$ at real points. The first case includes
arbitrary strength ratios and arbitrarily many *exact* circles.
The second includes all geometries obeying the stated independent
column condition. Neither case assumes full affine span.

For example, after scaling into the unit ball, integer sites of
polynomial size satisfy the independent column condition for a
suitable fixed $A$. Clear denominators after a common dilation
by a power of two and use a nonzero minor of each independent
list. Nonzero integer charges of polynomial size also satisfy
the strength condition of the second case after normalization.

#pagebreak()
= A tilt that keeps the dependencies

Moving a site can destroy an exact incidence. Instead choose a
real linear functional $ell$ on the five-space and use the family
$
   r_i^2=g_i!=0, quad
   sum_i a_i (x-p_i-b ell(P_i))/r_i^3=0, quad
   J=sum_i (a_i ell(P_i))/r_i^3 !=0 , quad (8)
$
with a small vector $b$ and the same distances as before.
We write $cal(V), cal(S)$ also for the holomorphic sums
$sum_i a_i/r_i$ and $sum_i a_i/r_i^3$ on these lifts.

Choose a finite list of roots to be counted, on the positive
lifts at the original $q$. In the second case use
$ell(h,y,w)=h$, so $J=cal(S)$. In the first case choose $ell$
nonzero on the finitely many vectors $sum_i (q_i P_i)/r_i^3$
at these roots. They are nonzero since pairing each one with
$z$ gives $cal(V)$. We may take $norm(ell)=1$.

For arbitrarily small real $b$, (8) at $a=q$ has at least
the size of our list in simple real roots near the old ones,
using positive distances. Here are details. On small disjoint
balls the map to invert is $F/J$. At each listed root its
first nonzero homogeneous term is a nonzero scalar multiple of
the leading harmonic gradient of $F$. Thus the two-cone argument
of #link("maxwell-splitting.typ")[the local splitting proof]
applies unchanged. We recall the lower-bound argument on the next
page. The balls can be chosen to retain $J!=0$ and the value
test with half its stated threshold.

We may also avoid a prescribed proper complex algebraic subset of
the $b$-space. This will let us use a generic trace with the same
fixed tilt.

#pagebreak()
= Opposite tilts

For clarity, let $H$ be the leading nonconstant homogeneous
harmonic term of the potential at one listed root. It exists
by analyticity and isolation. For almost every direction $e$,
the projection of $grad H$ onto $e^perp$ has a zero of nonzero
local degree in a spherical disk, and likewise in its opposite
disk. This is the spherical calculation on page two of
#link("maxwell-splitting.typ")[the splitting proof].
If $grad H$ has a spherical zero, its leading horizontal terms
give a conjugate power after an invertible projection. Otherwise
the projected pair has a zero by the phase argument and one
takes regular directions of $grad H/norm(grad H)$.

Take the disks disjoint and small with no zero on either rim.
On each small sphere the corresponding projection of $F/J$
still has a zero in each disk by degree, after dividing by the
leading power of the radius. Its value there before projection
is $s e$ with $s!=0$ by isolation, and $abs(s)$ tends to zero
with the radius. Each open cone thus realizes every sufficiently
small positive magnitude $abs(s)$, with either sign, since the
set of realizable magnitudes is semialgebraic. One can use
spherical caps as disks.

Choose $e$ common to the finite list. By Sard applied to $F/J$
on the balls and polar coordinates, almost every such $e$ gives
regular values at both signs for almost every small magnitude.
A proper algebraic exception in $b$ may also be avoided for both
signs since its real locus has measure zero. For each root the
two cones give at least two points across the two signs.
Summing and taking the better sign proves the claim.

This uses the local reasoning behind the checked one-site
argument. The tilted family (8) itself is used here on paper.

#pagebreak()
= Removing spurious solutions of the tilt

For generic $(a,b)$ the number of complex solutions of (8)
is constant, each simple, and at most $C n^3 2^n$.
Indeed on $J!=0$ variation of $b$ alone gives rank three.
Use Sard and constructibility as for the generic trace of
#link(ann)[the annulus note]. The polynomial lift has the same
bidegrees there, since only the force numerators changed.
The open condition on $J$ just retains a subset of the simple
solutions for the degree bound. Excluding a proper algebraic set
of $b$, we have a nonempty generic open in $a$ for each such
$b$, by testing a defining polynomial. Intersect its finitely
many sign translates to obtain sign invariance.

The tilted numerators can vanish very close to a pole. We will
drop those branches. Throughout the comparison allow
$
       abs(q_i)/(2n)<=abs(a_i)<=2n .
$
Fix a small radius $rho>0$, possibly depending on *all* these
bounds. Use disjoint closed complex balls of radius $rho$ at the
sites, disjoint from the old root neighborhoods. For sufficiently
small $rho$ there is no solution on any boundary if
$norm(b)<=c rho$. On the boundary about $p_i$ the $i$th numerator
has norm at least $rho/2$ and $abs(r_i)<=rho$, so this contribution
has norm at least $abs(q_i)/(4 n rho^2)$. The other squared
distances stay bounded away from zero by real site separation.
Their contributions are uniformly bounded as $rho$ decreases.

Keep only solutions outside these balls. This rule respects
all sign changes. Near each generic input the retained solutions
form a union of local branches, since none can cross the boundaries.
Their number need only be bounded above. Choose $b$ on the
previous page sufficiently small for this rule and for the estimates
that follow. The final constants will be independent of $rho$.

#pagebreak()
= The span at small distances

Return to $Z=z/T$ now with complex $x$ and $T=norm(z)$.
Put
$
   I={i:abs(B(Z,P_i))<=epsilon_0}, quad
   l_i=a_i/(r_i/sqrt(T))^3,
$
using the same $epsilon_0=c n^(-5A)$ as on page two. Write
$
 v=sum_(i in I) l_i P_i, quad
 v'=sum_(i in I) l_i (P_i+(0,b ell(P_i),0)).
$
These are related by a common linear map $v'=L_b v$ with
$norm(L_b-op("Id"))<=C norm(b)$, where $op("Id")$ denotes the identity.
The omitted terms in either sum have norm at most $n^(C_A)$.
By (8),
$
 v'=alpha Z+beta P_infinity+E, quad norm(E)<=n^(C_A).
 quad (9)
$

Suppose $abs(I)>=2$. The real span $W$ of these columns has
dimension at most three by the four-column exclusion applied
to any independent list. Use a basis from the columns, with
the assumed singular value margin. Then
$
 "dist"(Z,W_CC + CC P_infinity)>=c n^(-4A)
$
by the angle calculation on page six of
#link(ann)[the annulus note]. That calculation first projects
away $W$ and estimates the distance to the complex span of
any one real vector in its orthogonal complement. It applies
also when $P_infinity in W$.

For sufficiently small $b$ the same angle bound with half the
constant holds for $L_b W$ in place of $W$. In the first case
$P_infinity$ is independent of $W$, since no three sites are
collinear. In the second case $L_b$ fixes $P_infinity$.
Thus the relevant dimensions are stable, and the assertion
follows by continuity of orthogonal projections for the finitely
many spans, uniformly for unit $Z$.

#pagebreak()
= What the force controls

In (9), the angle bounds $abs(alpha)$ by $n^(C_A)$, since
$v' in (L_b W)_CC$. The first coordinate then gives
$
                T^(3/2) abs(cal(S)) <= n^(C_A).
$
This is what we need for the second case. For the first case,
the separation of $P_infinity$ from $W$ is at least $n^(-A)$
by the margin on a basis together with $P_infinity$.
After the small tilt at least half that bound remains. Thus
(9) bounds $abs(beta)$ and hence $norm(v')$ and $norm(v)$
by $n^(C_A)$. Pairing $v$ and the omitted terms with $Z$ gives
$
                sqrt(T) abs(cal(V)) <= n^(C_A).
$
These bounds are immediate for empty $I$.

For $I={i}$ use (8) and the exclusion of the small balls to get
$
 abs(l_i) norm(x-p_i)/T <= n^(C_A).
$
Indeed the numerator $x-p_i-b ell(P_i)$ retains at least half
the norm of $x-p_i$, and all other normalized terms are bounded.
For $u=norm(x-p_i)$ we have
$
 T<=C(1+u)+abs(g_i)<=C(1+u)+epsilon_0 T .
$
Consequently $abs(g_i)<=C u$, using also $abs(g_i)<=u^2$ for
$u<=1$. Thus $abs(l_i B(Z,P_i))<=n^(C_A)$, proving the
$cal(V)$ estimate even with no lower strength bound.

For $cal(S)$ in the second case, if $u<=1$ the lower bound
$abs(l_i)>= abs(a_i) T^(3/2)/u^3$ implies
$u>=n^(-C_A)$ using $abs(a_i)>=n^(-A)/(2n)$.
For $u>=1$ we already have $T<=C u$. In either case
$abs(l_i)<=n^(C_A)$ as required.

#pagebreak()
= Using the same sign test

In the first case use $H=abs(cal(V))^2$ and in the second
$H=abs(cal(S))^(2/3)$. On all retained lifts $T H<=n^(C_A)$.
At the selected positive lifts after tilting, the value tests
with half their thresholds give $T H>=n^(-C_A)$.

Run the selection and sign test on pages four to nine with
$
            U=log(N(z) H) + C'_A log n.
$
At positive lifts $N(z)>=c n^(-2A) T$ as on page seven,
since the sites have pairwise separation $c n^(-A)$ or greater.
Thus $C'_A$ can be chosen so that $U>=0$ at the selected lifts.
The upper bound gives $5U/L<=B_A$ everywhere on the retained
lifts for a suitable $B_A$. Taking $D$ large enough in terms of
$A$ gives $U<=-2 log n$ whenever $N(z)<=2 n^(-D) T$.

The quantity $H$ is unchanged by simultaneous sign changes of
$r_i$ and $a_i$. Where $H!=0$, its logarithm is harmonic along
holomorphic branches. Thus the required $Delta U=Omega$ is
unchanged. At zeros of $H$ extend the modified $u$ by $-6$.
This makes it locally constant there because the logarithm tends
to minus infinity.

All estimates now apply to the retained trace. The half-annulus
comparison uses $a_i=a_i^0 zeta_i$ with generic $a^0$ sufficiently
close to $q$ and the tilt fixed. Passing to the limit again counts
all the chosen simple positive lifts. Their number is at least
the original list size, proving the exact incidence theorem.

The proof leaves two limitations. The margin still controls
*nonzero* singular values. And for arbitrary mixed signs the
weighted sums can be small or zero even at physical equilibria.
The comparison supplies the stated bounds only where the
corresponding value test is met.
