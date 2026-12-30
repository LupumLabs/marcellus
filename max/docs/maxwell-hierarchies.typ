#set document(title: "Uniform Coulomb counts on binary hierarchies")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.5pt)
#let pp = "../proofs/Max/Hypotheses/PolyMax/Challenge/"
#let glue = link(pp+"Gluing/Exact.lean")[#raw("Gluing.exact_count")]
#let neutral = link(pp+"Neutral.lean")[the neutral spectrum]
#let attain = link(pp+"Bound.lean")[#raw("Challenge.attain")]
#let kink = link("https://shivakintali.github.io/papers/Maxwell-Cubic.pdf#page=2")[Kintali, Theorem 1.1]

= Uniform Coulomb counts on binary hierarchies

We give two linear bounds and a cubic obstruction. The distinction
is already visible with charges of absolute value one. Deep
separation of the children at every split gives a uniform exact
count if every cluster has nonzero total charge. Allowing neutral
clusters still gives a uniform linear bound under a restriction on
orientations. Without it, one annulus associated to just two
opposite unit charges can contain cubically many regular
equilibria, all generated in the presence of the other charges.

These are paper results. The Lean theorem #glue counts a
substitution into a regular array for all sufficiently small
scales depending on the two arrays. Here one cutoff works
simultaneously at all splits, with no regularity hypothesis and
arbitrary relative scales between disjoint subtrees. Our neutral
case uses dipoles and includes singular zeros of the limiting
equations. For the role of neutral arrays in the unrestricted
problem see also #neutral.

== The geometry

Write the field in three dimensions as
$
  F(x)= sum_(i=1)^n q_i K(x-p_i), quad K(X)=X/abs(X)^3,
$
with $n>=1$, real $q_i!=0$, and $abs(dot.c)$ the Euclidean norm
on real vectors. Count distinct zeros away from the sites. A
regular zero has invertible derivative.

Give the labels a full rooted binary tree, identifying nodes
with their sets of leaves. A leaf has center $c_i=p_i$ and
radius zero. For an internal node $A$ with children $B,C$, set
$
 c_A=(c_B+c_C)/2, quad r_A=abs(c_B-c_C)/2>0.
$
The radii measure separation of children. Write $delta$ for the
maximum of $r_B/r_A$ over all edges from a parent $A$ to a
child $B$, or zero for one leaf. When $delta < 1/10$ all sites below $A$ are within
$r_A/(1-delta)$ of $c_A$ by a geometric sum, and distinct
children have disjoint sets of sites.

Write
$
  Q_A=sum_(i in A)q_i, quad
  M=frac(sum_i abs(q_i), min_(A : Q_A != 0) abs(Q_A)).
$
Call nodes charged or neutral according as $Q_A!=0$ or $Q_A=0$.
Thus $M>=n$, with equality for unit absolute charges. A
_cancelling split_ is a neutral node with charged children.
The other possibility at a neutral node is two neutral children.

*Theorem 1.* There is an absolute $c in (0,1/10)$ with the
following properties.

+ If every node is charged and $delta <= c M^(-3/2)$, there
  are exactly $n-1$ zeros, all regular. There is no restriction
  on the split directions. For charges of one sign it suffices
  that $delta <= c M^(-1/2)$.
+ Allow neutral nodes and suppose $delta <= c M^(-3/2)$. Fix
  a unit vector $e$. At every cancelling split require that the
  unit direction from the negative to the positive child center
  is within $c$ of $e$. At every other split require that the
  absolute scalar product of its unit direction with $e$ is
  at most $c$. Then there are at most $40 000 n$ zeros.
  The horizontal azimuths at different splits are independent.

Both powers in the first assertion are sharp, already for three
sites, as we show below. This assertion includes cancellations short of zero, with a
loss in $M$ if the residual charge is small. The second permits
an arbitrarily small dipole moment relative to the diameter of a
neutral cluster. In both cases integral charges of absolute value
at most $n^a$ allow a cutoff $c n^(-frac(3(a+1),2))$. There is no
lower cutoff.

*Theorem 2.* For $n=4D$, $D>=2$, and every $eta>0$, there
are neutral arrays with $q_i in {+1,-1}$, $delta<eta$, and
at least
$
              (1/384-o(1)) n^3
$
regular zeros as $D -> infinity$. They can all be selected in
one ball of arbitrarily small radius around the origin on the
side of the hierarchy nearest the origin, with sites on two
perpendicular positive rays. Alternatively all zeros can be
made regular by allowing a small displacement of a site.
An extra distant positive unit charge gives the same asymptotic
lower bound at $n=4D+1$ with nonzero total charge.

== A local counting fact

Our limit fields are sums of at most two monopoles or dipoles
and a constant vector. We use
$
   D_u (X)=-D K(X)u
   =frac(3 X (X dot u)-abs(X)^2 u,abs(X)^5).
$
Here $D K$ denotes the Jacobian. For $abs(u)=1$, $abs(D_u (X))$
lies between $abs(X)^(-3)$ and $2 abs(X)^(-3)$.

When complexifying, all squared lengths inside the formulas
are bilinear squares, and square roots near a real off-site
point use the positive branch there. Convergence of fields to
a model will hold holomorphically on some fixed neighborhood
of each limiting point. The following observation permits us to
count nearby real zeros even at singular limits.

Suppose a model is a constant plus one or two nonzero dipoles,
and every real zero off the indicated centers is isolated
also in the local complex equations. Around any finite list
of distinct such zeros take small disjoint complex balls with
no zeros on their boundaries. Then the total number of distinct
zeros inside these balls for all sufficiently close holomorphic
fields is at most
$
                         4^2 dot 7^3=5488. quad quad (1)
$
Here closeness is uniform on their closures. Indeed the total
complex local degree, computed as ordinary oriented degree on
the underlying real spaces, is unchanged. The zeros inside are
finite since a compact analytic subset of a domain in complex
Euclidean space is finite, by the maximum principle on analytic
sets. See the #link("https://mingchenxia.github.io/Pome/sections/complex-spaces-and-modifications--analytic-curves-and-finite-maps/")[local curve theorem]
for reduction to the one-variable principle. Every isolated
complex zero has positive degree. For instance a small linear
perturbation fixing it makes its derivative invertible, then
a small regular constant shift retains a simple zero and counts
all preimages positively by holomorphicity.

To bound that degree, take a common small regular constant
shift of the model in all balls. Introduce one variable $v_i$
per center $a_i$, satisfying
$
                  v_i^2 (X-a_i) dot (X-a_i)=1.
$
At the chosen inverse lengths these equations eliminate the
$v_i$ locally. Replacing the inverse fifth powers by $v_i^5$
leaves three equations of degree at most seven. Each counted
solution gives a simple isolated solution of this polynomial
system. The affine Bézout inequality gives (1), regardless
of other components. For a model with at most one real zero,
known to be simple, we use the bound one by the same local
degree argument.

== Two vertical dipoles

Let $e$ be vertical and $u$ a horizontal unit vector. We need
the preceding complex isolation for the model
$
  w_1 D_e (Y)+w_2 D_e (Y-u)+H-b e, quad quad (2)
$
where $w_i>=0$, $w_1+w_2>0$, $H$ is horizontal and $b>=0$.
A translation and a common dilation allow any two
distinct horizontal centers at the same height. In the one-center
case omit the absent center altogether.

Write $Y=X+z e$ with horizontal $X$. Necessarily $z!=0$ at
a real zero since at $z=0$ the vertical component is strictly
negative. In the one-dipole model every zero is simple. Indeed for unit dipole weight the determinant of the derivative
at $Y$ relative to its center is
$
  -27 abs(Y)^(-12) s(1+s^2), quad s=z/abs(Y),
$
as follows in a frame with first axis $Y/abs(Y)$, second in
the plane of that vector and $e$, and third perpendicular.
This is nonzero.

Assume $w_1,w_2>0$. Locally set
$
 R_1=X dot X+z^2, quad R_2=(X-u) dot (X-u)+z^2, \
 A=w_1 R_1^(-5/2)+w_2 R_2^(-5/2), quad
 t=w_2 R_2^(-5/2)/A.
$
At a real zero $A>0$, $0<t<1$. We can discard the divisors
where any of $z,R_1,R_2,A,t,1-t$ vanishes. The horizontal
equations and the vertical equation become
$
  3A z(X-t u)=-H, \
  A(2z^2-(X-t u) dot (X-t u)-t(1-t))=b. quad quad (3)
$
We show that the complex solutions on this open set project
to a finite set of $Y$. We use just the fact that an infinite
constructible subset of the complex line is cofinite, applied
to projections of polynomial equations with inequations. All
the fractional powers can be encoded by auxiliary square roots.
Thus an infinite set of $t$ allows a sequence with $t -> 0$.

=== Nonzero horizontal background

Take $h=abs(H)>0$, $v=-H/h$, and $X=t u+lambda v$.
Then $3A z lambda=h$ and
$
   2z^2-lambda^2-t(1-t)=3 b z lambda/h, \
   (1-t)^2 R_1^5=(3w_1/h)^2 z^2 lambda^2, \
        t^2 R_2^5=(3w_2/h)^2 z^2 lambda^2. quad quad (4)
$
At fixed admissible $t$ or along $t -> 0$, the pair
$(z,lambda)$ stays bounded. Otherwise by the conic both
variables become unbounded on a subsequence and $z/lambda$
tends to a root of $2s^2-3(b/h)s-1=0$. Both roots are real
and nonzero. Thus $R_1/lambda^2$ has nonzero limit and the
second equation in (4) compares orders ten and four, which
is impossible. At fixed $t$ this boundedness already gives
finiteness by constructibility.

If $t -> 0$, the last equation in (4) now gives
$z lambda -> 0$. The conic forces both variables to zero,
so $R_2 -> 1$ and $abs(z lambda) asymp abs(t)$. Both squares
are $O(abs(t))$ by the conic and this product bound. In
particular $R_1=O(abs(t))$, contradicting the second equation
in (4) whose right side has magnitude comparable to $abs(t)^2$.

=== Vertical background

If $H=0$ then $X=t u$. We have
$
 frac(t^2,(1-t)^2)=(w_2/w_1)^2 (R_1/R_2)^5, \
 w_1^2(2z^2-t(1-t))^2=b^2(1-t)^2(t^2+z^2)^5.
$
The latter equation gives finite fibers for fixed $t$, also
when $b=0$. As $t -> 0$, the former would give $R_1/R_2 -> 0$.
Since $R_2-R_1=1-2t$, we would have $R_2 -> 1$ and
$abs(z^2) asymp abs(t)^(2/5)$. The latter equation compares
order $4/5$ with a term of order at least two, impossible.

This proves the needed isolation. It is important here to
exclude $z=0$ at the start. With an upward background one
vertical dipole already admits a full horizontal circle of
zeros. With a downward or horizontal background the argument
makes no regularity demand on a two-dipole zero.

== Uniform fields along a tree

We prove Theorem 1 by sequential contradiction. Allow arrays,
trees and selected nodes to vary while the candidate constant
$c$ tends to zero. Divide all strengths by the least absolute
nonzero node charge. In the signed estimates we have
$
            M^(3/2) delta -> 0. quad quad (5)
$
For one sign we require only $M^(1/2) delta -> 0$, and we
indicate separately the estimates that use this improvement.
Whenever we use the orientation hypotheses their errors tend
to zero too. Write $F_A$ for the field of the leaves below $A$,
and
$
           P_A=sum_(i in A) q_i (p_i-c_A)
$
for its dipole about its center.

We use $a ≪ b$ below to mean $a/b -> 0$. All approximations
on a length scale $s$ about $c_A$ below hold in the rescaled
variable $Y$ at $x=c_A+s Y$, on sufficiently small fixed complex
neighborhoods of the indicated finite real limits. For example,
if the source offsets divided by $s$ tend to zero and $Y$
tends to a nonzero real point, then the bilinear squares in
units of $s^2$ have positive real part bounded away from zero
there. Taylor estimates in the offsets are uniform on a slightly
smaller neighborhood. When the observation scale is small
compared to a source distance we instead divide by that
distance, giving the same assertion for bounded $Y$. These
estimates also give convergence of derivatives by Cauchy's
formula.

=== Charged nodes viewed from far away

If $r_A ≪ d$, then near any nonzero real $Y$,
$
 F_A (c_A+d Y) = frac(Q_A,d^2) K(Y) + frac(D_(P_A)(Y),d^3)
        + o(abs(Q_A)/d^2+abs(P_A)/d^3). quad quad (6)
$
For a leaf this is exact. For an internal charged node set
$v=(c_B-c_C)/(2r_A)$. Then
$
    P_A=(Q_B-Q_C)r_A v+O(M delta r_A).
$
Replace each child by its charge at its center, with error
$O(M delta r_A/d^3)$ in the field. The dipole correction to
recover the stated $P_A$ has the same error bound. Taylor
expansion of the two monopoles has further error
$
       O((abs(Q_B)+abs(Q_C)) r_A^2/d^4).
$
This suffices because
$
 abs(Q_B)+abs(Q_C) <= abs(Q_A)+abs(P_A)/r_A + O(M delta)
$
and $abs(Q_A)>=1$. For one sign the monopole alone gives
relative error $O(r_A/d)$ by summing absolute strengths inside
$A$, without any assumption on $M delta$.

=== Neutral nodes viewed from far away

Below a neutral $A$, stop each descent at its first cancelling
split $T$, including $A$ itself if applicable. Until then both
children are neutral. These $T$ partition the leaves of $A$.
Define
$
        mu_A=sum_T 2 abs(Q_(T_1)) r_T,
        quad 0<mu_A<=M r_A,
$
where $T_1$ denotes either child. We claim, using the orientations,
that for $r_A ≪ d$ and nonzero real limits of $Y$,
$
         F_A (c_A+d Y)=frac(mu_A,d^3)(D_e (Y)+o(1)). quad quad (7)
$
Indeed the two child centers of $T$ give a dipole of moment
$2 abs(Q_(T_1)) r_T (e+o(1))$. The Taylor error relative to
$2 abs(Q_(T_1)) r_T/d^3$ is $O(r_T/d)$, and the replacement of
the children by their center charges costs $O(M delta)$ in
these units. Moving the dipole center from $c_T$ to $c_A$
costs $O(r_A/d)$. These relative errors tend uniformly to
zero. The positive weights in $mu_A$ allow summation without
a loss for depth or number of descendants.

=== The exterior field

Let $R_A$ be the radius of the parent, taken as infinity for
the root. There is a single vector $B_A$ for the whole node
such that at every scale $d ≪ R_A$, on bounded $Y$,
$
    (F-F_A)(c_A+d Y)=B_A+o(abs(B_A)),
    quad abs(B_A)<= C M/R_A^2. quad quad (8)
$
Take $B_A=0$ and zero error at the root. Otherwise $B_A!=0$.
In the oriented case every limit of $B_A/abs(B_A)$ has
nonpositive vertical component.

To see this, partition the exterior into the sibling subtrees
$S$ encountered along the path to the root. Let $L_S$ be twice
the radius of the parent of $S$, and $nu_S$ the unit vector
from $c_S$ toward the center of its sibling on the path.
Then
$
    c_A-c_S=L_S (nu_S+O(delta)).
$
At the closest charged sibling, if present, the leading
contribution is $Q_S nu_S/L_S^2$, with error little-oh
relative to its magnitude. This follows by collapsing $S$
at cost $O(M delta/L_S^2)$, or $O(abs(Q_S) delta/L_S^2)$
for charges of one sign, and using $d ≪ L_S$. The combined
field of all siblings farther away has size
$O(M delta^2/L_S^2)$ since even the closest of their sites
is at distance at least a constant times $L_S/delta$.
This cost is negligible in both versions of the theorem.

All nearer siblings, or all siblings if none is charged,
are neutral. Each contributes
$
                  frac(mu_S,L_S^3)(-e+o(1))
$
by (7), since its parent's split has asymptotically horizontal
direction. At a charged sibling, in the oriented case,
$Q_S nu_S$ either has asymptotically horizontal direction or
points asymptotically down. Indeed at a cancelling split the
direction from the positive to the negative center is downward,
and the sign of a negative charge reverses the other direction.
Take $B_A$ to be the sum of the indicated leading vectors,
discarding all siblings farther than the nearest charged one.
Its norm is comparable to the sum of their magnitudes. This
proves (8), with the upper bound also following directly from
the absolute exterior mass and distance. In the unrestricted
charged case just one leading vector occurs.

== Where a zero can be counted

Assign a zero to the deepest node $A$ satisfying
$
                        abs(x-c_A)<=R_A/2 .
$
The balls nest and siblings are disjoint. For an internal $A$
the zero is at distance at least $r_A/2$ from each child
center. We examine sequences of assigned zeros, passing
freely to subsequences. Put $d=abs(x-c_A)$.

=== At a split

If $d=O(r_A)$ for an internal node, look at that split at
scale $r_A$. If $A$ has a parent and $d/R_A$ has a positive
limit, look at the parent split at scale $R_A$. In this
second case the distance to the other child center of the
parent is at least $3R_A/2$. In both cases the rescaled zero
has finite limit away from both child centers of the split
under consideration.

Write $T$ for that split, $s=r_T$, and $B,C$ for its children.
All directions can be assumed convergent. If at least one
child is charged, divide the field by
$
                   max(abs(Q_B),abs(Q_C))/s^2 .
$
Each child can be collapsed to its center with error
$O(M delta/s^2)$ before division, or relative error $O(delta)$
in the one-sign case. The exterior field of $T$ costs
$O(M delta^2/s^2)$. Thus the limit is one or two distinct-center
monopoles with at least one nonzero coefficient. One monopole
has no zero. Two have at most one real zero, simple whenever
present. Indeed the two vectors must be collinear and cancellation
fixes a distance ratio, with the signs selecting the intervening
interval or an exterior ray. In the exterior case the larger
charge has to be farther away. Equal opposite charges cannot
balance. The derivative is a nonzero multiple of
$I-3v v^top$ for the unit axial vector $v$, since cancellation
of both the field and the two inverse-cube coefficients would
force the centers to agree.

If both children are neutral, divide by
$
            max(mu_B/s^3,mu_C/s^3,abs(B_T)).
$
By (7) and (8) the limit is either a nonzero constant or
the model (2), up to a translation and change of scale.
The centers are at equal height in the limit. A vanishing
coefficient can simply be dropped since the selected limits
avoid both centers. Thus (1) bounds this case, even if the
two-dipole model has a multiple zero.

=== Between splits

We are left with $r_A ≪ d ≪ R_A$, taking $r_A=0$ for a
leaf. For a charged node under (5), suppose first that
$abs(P_A)/(abs(Q_A)d)$ is bounded below away from zero.
Then $d=O(M r_A)$, so (8) gives
$
    frac(abs(B_A) d^2,abs(Q_A))=O(M^3 delta^2)=o(1).
$
This is the step that uses the full signed cutoff. The ratio
of dipole to monopole scales must also be bounded above.
Otherwise (6) would give a single nonvanishing dipole at
the limiting unit direction. Therefore
$
                 d asymp s_1=abs(P_A)/abs(Q_A).
$
Rescale about $c_A$ by this common length $s_1$ and divide
by $abs(Q_A)/s_1^2$. The limit is
$
       sigma K(Y)+D_u (Y), quad sigma in {1,-1}, quad abs(u)=1.
$
It has the unique simple real zero $-2 sigma u$. Indeed the
tangential component forces an axial direction, the radial
equation is linear in the radius after multiplication by the
radius cubed, and the tangential projection of $u$ has
invertible angular derivative at each pole.

In the remaining charged case the dipole ratio tends to zero.
For the one-sign improvement start directly here. By (6)
or the direct monopole estimate and (8), cancellation requires
$B_A!=0$ and
$
               d asymp s_2=(abs(Q_A)/abs(B_A))^(1/2).
$
At this scale, dividing by $abs(B_A)$ gives a signed unit
monopole plus a unit constant, with a unique simple real zero.
Finally for a neutral node, (7) and (8) similarly require
$B_A!=0$ and
$
                   d asymp s_3=(mu_A/abs(B_A))^(1/3).
$
The model is one vertical dipole plus a unit constant with
nonpositive vertical component, already covered by (1).

=== Uniformity and the count

For the second part of Theorem 1 we claim that fewer than
$20 000$ distinct zeros can be assigned to any node for a
sufficiently small absolute $c$. If this fails, take $c -> 0$
and choose $20 000$ assigned zeros per offending node. Pass
to subsequences for this fixed finite list simultaneously.
Each of the two split scales above has one common limiting
model after extracting all normalized coefficients. Selected
limits at the parent scale can be arbitrarily close to a child
center across different counterexample sequences. For the
fixed list in the chosen subsequence they all avoid the centers,
which suffices for the local balls in (1).

At each split scale the list thus contributes at most $5488$.
Between splits there are at most two simple-limit contributions
for a charged node or at most $5488$ for a neutral one. Indeed
each $s_j$ depends only on the node and the array, and a
rescaled limit there stays off the origin. The resulting total
is at most $3 dot 5488 < 20 000$, a contradiction. This also
excludes infinite zero sets. The tree has $2n-1$ nodes, giving
the claimed bound.

For the first part every possible limiting model at an assigned
zero is simple. Even one singular zero along a sequence with
$c -> 0$ would contradict derivative convergence. Thus for
sufficiently small $c$ every equilibrium is regular, uniformly
in $n$ and the tree.

To get the exact count, collapse a pair of sibling leaves about
their fixed midpoint along their line. During the positive part
of this motion the centers of all internal nodes are unchanged
and the radius condition persists. Hence the count is locally
constant there. At any fixed positive parameter, poles stay
separated, each carrying nonzero strength, so there can be
no escape into a pole. Escape to infinity is impossible by the
nonzero total charge. Compactness and the inverse function
theorem now give finiteness and local constancy.

When the pair is replaced by its nonzero sum at the midpoint,
the remaining tree still satisfies the hypotheses. The sum of
absolute strengths cannot increase and the least absolute node
charge cannot decrease. The collapsed array is therefore regular.
The pair itself has exactly one simple zero since its total is
nonzero. Apply #glue at the midpoint to see that the count for
small positive scales is exactly one more than the collapsed
count. Equivalently one can pass to the limit away from the
midpoint and zoom at the pair, with the intervening region
excluded by its nonzero total. Induction from a single site
proves the first part.

For a neutral pair the collapse would install a zero strength,
and both this gluing argument and monopole dominance can fail.
The oriented proof used whole subtrees of coherent dipoles
instead. It charged their exterior background only at the
node where a zero was assigned, never once for each pair of
interacting leaves.

== Why the two powers of $M$ occur

The exponents in the charged part of Theorem 1 cannot be
decreased in general. Both obstructions use three leaves.

=== A residual charge and a circle

Let $d -> 0^+$, $a=d^3$. Use sites with first coordinates
$a,-a,1$ on the first axis. At $x=(d,d,0)$ put
$
   (l_1,l_2,l_3)=(-1-a,1-a,2a), quad
   q_i=l_i abs(x-p_i)^3.
$
Then $sum l_i=sum l_i p_i=0$. The entire circle obtained
by rotating $x$ about the first axis consists of zeros. Use
the first two sites as a sibling pair. Their total is
$
 (1-a)((d+a)^2+d^2)^(3/2) -(1+a)((d-a)^2+d^2)^(3/2)
                tilde.op 6 sqrt(2) d^5 .
$
Indeed the odd difference of the two powers starts with
$6 sqrt(2) a d^2$, and the extra factors cost $O(a d^3)$.
The three individual magnitudes are comparable to $d^3$
and the third charge is positive. All nodes are charged,
$M asymp d^(-2)$, and $delta=2d^3 asymp M^(-3/2)$.
Even finiteness can fail at this order of separation.

=== Four regular zeros with positive strengths

Instead put charges one at $plus.minus a e_1$ and
$beta/a^2$ at $e_2$, with $beta>0$ fixed and $a -> 0^+$.
Then $delta=2a asymp M^(-1/2)$. After rescaling by $a$ and
multiplying the field by $a^2$ the limit off the two centers is
$
            K(Y-e_1)+K(Y+e_1)-beta e_2 .
$
Write
$
 s=3^(2/3), quad y=sqrt(frac(9-s,4(s-1))), quad
 beta=frac(4y,3(y^2+1/4)^(3/2)).
$
At $Y=(1/2,y,0)$ the squared distance ratio is $s$, so the
normalized inverse-cube weights at the right and left sites
are $3/4$ and $1/4$. Thus the first component vanishes
and the choice of $beta$ gives a zero. Reflection gives
another. Both are regular. Indeed after division by the sum
of inverse-cube weights the derivative is $1$ in the third
direction. Its planar determinant equals
$
          -2 +9 dot (3/4) dot (1/4) sin^2 theta<0 ,
$
where $theta$ is the angle between the two unit directions.
This follows by taking the determinant of the planar identity
minus three times the weighted sum of their rank-one projections.

There are also two zeros $(0,t,0)$, where
$
                   2t/(1+t^2)^(3/2)=beta.
$
In fact $0.6<beta<0.7$ directly from $2.08<s<2.081$.
The left side rises from zero to $4/(3 sqrt(3))$ at
$1/sqrt(2)$ and falls to $2 sqrt(2)/(3 sqrt(3))$ at
$sqrt(2)$. Both roots are simple in $t$ and strictly below
$sqrt(2)$. The other diagonal derivatives have signs
$"sgn"(t^2-2)$ and $+1$, with no mixed terms by reflection.
All four zeros persist for small $a$ by local $C^1$
convergence. Here even counting only regular roots gives more
than $n-1$.

== A cubic count in one annulus

We prove Theorem 2. The consecutive harmonic models and
their cubic total are due to #kink, whose construction with
variable strengths gives the stronger coefficient $1/48$.
Here we realize those models by displacing opposite unit pairs
at successively remote distances. For other unit constructions
see the #link("../proofs/Max/Hypotheses/PolyMax/Realization/Unit.lean")[two-circle constructions in Lean].

Let $u,v$ be orthogonal unit vectors. With $P_j$ the Legendre
polynomial normalized by $P_j (1)=1$, put
$
    Z_(j,w)(X)=abs(X)^j P_j (frac(w dot X,abs(X))).
$
Choose $w_j$ alternating between $u,v$, and abbreviate
$Z_j=Z_(j,w_j)$. The local sum $Z_j+Z_(j+1)$ has at least
$
  g_j=\# {(alpha,beta) :
     P'_j (alpha)= P'_(j+1)(beta)=0, alpha^2+beta^2<1}
$
regular off-plane critical points, where $g_j=j^2/2+O(j)$
by the Legendre estimate in #kink. To recall the realization,
use the two direction cosines relative to $w_j,w_(j+1)$
and the radius $r$. Angular stationarity is exactly the two
derivative equations. The radial equation determines
$
       r=-frac(j P_j (alpha),(j+1) P_(j+1)(beta)).
$
The extrema are nonzero and simple. By parity exactly one of
each antipodal pair of angular choices gives a positive radius,
and it gives two points, one per hemisphere. The angular
second derivatives are nonzero, the mixed derivatives vanish,
and the radial critical point is simple. Hence these points
are regular.

For $0<tau<1$, consider the harmonic polynomial
$
   U=sum_(j=1)^D b_j Z_j, quad b_j=tau^((D-j)^2).
$
On the scale $r_j=tau^(2(D-j)-1)$ the two consecutive terms
$j,j+1$ have equal coefficients after dilation. Indeed the
ratio of the coefficient of degree $l$ to that of degree $j$
is $tau^((l-j)(l-j-1))$. For fixed $D$ and $tau$ sufficiently
small, disjoint annuli at these scales thus give at least
$
           sum_(j=1)^(D-1)g_j=D^3/6+O(D^2) quad quad (9)
$
regular critical points of $U$, by persistence under small
$C^2$ changes on compact neighborhoods of the model points.
Fix this $tau$.

=== Unit pairs at prescribed separated centers

Take $D$ distinct positive radii $rho_(w,l)$ on each ray $w$
in $ {u,v}$, $1<=l<=D$, with all $2D$ radii distinct and the
ratio of each to its predecessor in increasing order larger
than $100 max(1,1/eta)$. Keep the radii fixed during the next
two limits. For $s>0$ small solve independently on each ray
$
  sum_(l=1)^D -(j+1)rho_(w,l)^(-j-2) lambda_(w,l)(s)
   = cases(
     s^(D-j)b_j & "if" w=w_j,
     0 & "otherwise"
   ) quad (1<=j<=D).
$
These are Vandermonde systems up to invertible row and column
scalings. Their solutions are bounded as $s -> 0$, with no
claim of a uniform bound over the choice of radii.

For $V_(w,rho)(X)=1/abs(X-rho w)$ the coefficient of $Z_(j,w)$
is $rho^(-j-1)$ by the Legendre generating series. Consequently
$
   V_s^*(X)=sum_(w,l) lambda_(w,l)(s)
       (partial_rho V_(w,rho))(X) bar.v_(rho=rho_(w,l))
$
satisfies
$
      frac(V_s^*(s X)-V_s^*(0),s^D) -> U(X)
$
in $C^2$ on every fixed compact set. The Taylor remainder
after degree $D$ contributes $O(s)$ by analyticity at each
of the finitely many fixed radii and boundedness of the
coefficients. Fix $s$ small enough to retain (9) and locate
the selected points as close to zero as desired.

For each radius $rho=rho_(w,l)$ and coefficient
$lambda=lambda_(w,l)(s)$ put
$
   +1 " at " (rho+t lambda/2)w, quad
   -1 " at " (rho-t lambda/2)w .
$
For $lambda=0$, use $t$ in its place in this display. The resulting potential
divided by $t$ tends to $V_s^*$ in $C^2$ on the chosen
neighborhoods as $t -> 0^+$. Thus for all sufficiently small
positive $t$ the actual unit configuration gives (9). With
$n=4D$ this proves the claimed coefficient.

=== The tree and the location of the obstruction

Make each pair a sibling pair. Starting with the innermost
pair, successively join the union already constructed to the
next pair. At a new radius $rho$ the preceding center has
norm at most the preceding radius, by convexity. Hence the
new split has radius between $0.49 rho$ and $0.51 rho$.
Each pair has radius tending to zero with $t$. All the
child-to-parent ratios are strictly less than $eta$ for small
$t$, and they can also be made less than $1/10$.

In particular, writing $rho_1<rho_2$ for the two smallest
radii, we can keep every selected zero within $rho_1/10$ of
the origin. Its distance to the center of the first pair is
between $0.9 rho_1$ and $1.1 rho_1$, much smaller than
the parent radius and much larger than the pair radius.
With the assignment in Theorem 1 all these zeros belong to
the first pair. The ratios to both bounding scales can be
made as small as desired by prescribing a still larger spacing
factor and then choosing $t$.

All counted roots are regular. If global regularity is wanted,
the one-site perturbation in #attain can be made sufficiently
small that all selected roots persist in these open regions
and every strict tree inequality persists. This may lose the
two rays. One may also first append a distant positive unit
charge as a new sibling of the whole array. Its field tends
to zero in $C^1$ near the selected zeros, and the additional
child ratios tend to zero. The strict assignment inequalities
for the inner pair are unchanged.

Thus even with arbitrary scale separation and absolute
strengths one, a constant budget per node for the ambient
field is impossible without further hypotheses. Neither child
of the first pair contains another site and the pair on its
own has no zero. Higher Taylor coefficients of the remote
field can decide a cubic count in its annulus. This leaves
open a polynomial budget for the whole hierarchy, or a
recurrence that pays for such remote interactions collectively.
