#set document(title: "Effective separation of marked radical lifts")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = math.bb("P")
#let mu = math.op("mult")
#let quadric = math.cal("Q")
#let inc = link("maxwell-radical-incidence.typ")[the radical incidence theorem]
#let kvan = link("https://www.math.stonybrook.edu/~roblaz/Reprints/Lazarsfeld.PCMI.Short.Course.MI.pdf#page=10")[Lazarsfeld, Theorem 2.2]
#let surf = link("maxwell-contact-surface.typ")[the contact interpolation note]

= Effective separation of marked radical lifts

Use $n>=5$ real sites in three dimensions, no three collinear
and no five concyclic. On the projective distance cover mark
any set $E$ of $N>=1$ distinct points where at least three of the squared
distances vanish. Let $T$ be their projections to position space.
Suppose a nonzero ordinary polynomial of degree $b>=1$ in three
variables vanishes on $T$. Put
$
  B=8+b+ceil(log_2 (2+N)), quad R=ceil(sqrt(n B)).
$

*Separation theorem.* For each integer $j>=1$ there is a
linear system of degree $O(j R)$ in the hyperplane class
from the quadric of positions with the following properties.

+ Every section vanishes to order at least $j$ at the marks.
+ At any lift away from all $n$ distance divisors, at least one
  section is nonzero.
+ Only $O(R)$ of the radical coordinates are needed, besides
  the position coordinates. These labels can be chosen before
  $j$ and the targets are specified.

Vanishing to order $j$ means membership in the $j$th power
of the maximal ideal in a local trivialization. All constants
are absolute. The result uses #inc, with arbitrary choices
of the marked signs. It bounds the degree and the number of
radicals. It gives no lower bound on the value of a normalized
section at a target.

We give a proof on paper by two successive choices of labels,
followed by vanishing on a resolution.

#pagebreak()
= Covers and ranks

Use
$
  quadric = { [h:y:w] in pp^4 : h w=y dot y },
  quad g_i=w-2p_i dot y+h norm(p_i)^2 .
$
Put $H_i=quadric ∩ {g_i=0}$. For a set of labels $I$ containing
the first five let $X_I$ consist of $Z in quadric$ with radicals
in $pp^(abs(I)-1)$ satisfying
$
                    [r_i^2]_(i in I)=[g_(i)(Z)]_(i in I).
$
The finite projection is denoted by $pi$, and
$L=pi^* cal(O)_(quadric)(1)$ on any cover. These are integral
projective varieties, finite flat over the quadric. Restriction
of radical coordinates gives finite maps between nested covers
since no five $g_i$ vanish together. Let $X$ denote the full
cover, $E_I$ the set of distinct images of the marks on $X_I$.

For a positive-dimensional integral $S subset quadric$ choose
one of the first five labels $o$ with $g_o$ nonzero generically
on $S$. Write $r_(I)(S)$ for the rank modulo squares of the
nonzero $g_i/g_o$, $i in I$, in $CC(S)$. Write $r(S)$ for
the full rank, meaning the rank using all labels. Changing $o$
does not affect the rank. Each component of the preimage of
$S$ dominates it and has generic degree $2^(r_(I)(S))$, by
flatness and the generic multiquadratic construction.

We use the multiplicity rules of #inc, pages three and four.
A proper cut through a point has cycle multiplicity at least
the original multiplicity there. If $Y arrow.r S$ is any finite
surjection of integral varieties of degree $H$, we have
$
              sum_(P mapsto z) mu_P Y <= H mu_z S . quad (1)
$
All sums over point sets use distinct points.

#pagebreak()
= A rank test on projected curves

For an integral curve $C subset quadric$ of degree $d$, define
$
                m_(T)(C)=sum_(z in T) mu_z C .
$
We claim
$
              m_(T)(C) <= C_(0) (B+r(C)+log (2+d)) d quad (2)
$
for an absolute constant $C_0$. Take one component $Y$ of
the preimage in $X$, of degree $H=2^(r(C))$ over $C$.
Mark *all* its points over $T$. There are at most $H d N$
such points by (1) and $mu_z C<=d$. If none exist the claim
is immediate.

On this cover we also have
$
               sum_(P mapsto z) mu_P Y >= frac(H,2) mu_z C .
$
Indeed take all branches on the normalization of $Y$ above
$z$. On one branch let $a$ be the order of the maximal ideal
of $z$, pulled back along that branch. Their sum is $H mu_z C$
by the multiplicity calculation with the extended ideal in
#inc. In coordinates with $g_(l)(z)!=0$, each $r_i/r_l$ differs
from its value at the marked point by a quantity of order at
least $a/2$, since its square is the pullback of a regular
function near $z$. The position coordinates differ by quantities
of order at least $a$. The order of the maximal ideal upstairs is
therefore at least $a/2$. Summing these orders gives the left
hand side.

Apply the curve case of #inc to $Y$ with this new list,
using the same polynomial of degree $b$. The sum of
multiplicities is at most
$
         1000 (b+ceil(log_2 (2+H d N))) H d .
$
Together these bounds give (2). The logarithm of the degree
$d$ in this estimate will matter when we choose a projection.

#pagebreak()
= A sampling observation

We seek one set $I$ of $O(R)$ labels containing the first
five for which every integral curve $Y subset X_I$ satisfies
$
             sum_(P in E_I) mu_P Y <= C_1 R deg_L Y . quad (3)
$
If $B>=n$, use all the labels. Each mark on a curve lies over
at least one hyperplane $H_i$ not containing the projected
curve, since three such hyperplanes have finite intersection.
The proper cuts then cost at most $n deg_L Y$. If $N<=R$ just
use the first five labels. Each point costs at most $deg_L Y$
by (1). We may therefore assume
$
                      B<n, quad B<=R<N .
$

For any prescribed list of at most $2^(c B)$ integral varieties
$S$ of positive dimension in $quadric$, each with $r(S)>=R$,
one can choose $O_(c)(R)$ labels including the first five
so that $r_(I)(S)>=B$ throughout the list. Here $c>=1$ is fixed.
For each $S$ fix $R$ labels with independent ratios to a reference
label among the first five. Include every label independently
with probability
$
                 p=min(1, 32 (c+1) B/R) .
$
Add the first five if necessary. If $p<1$, the probability of
fewer than $B$ selected among the independent labels for one
$S$ is at most $exp(-p R/8)$. Indeed, for their selected
count $Z$, Markov's inequality applied to $2^(-Z)$ gives the
upper bound $2^B (1-p/2)^R$. Thus the probability of any
failure is below $1/4$. For $p=1$ there is no failure.
The expected size is $O_(c)(R)$ since $n B<=R^2$.
Markov's inequality on the total size proves the observation.

#pagebreak()
= A finite list of projected curves

Homogenize the polynomial of degree $b$ with $h$. Its zero
set on the quadric is a divisor of degree $2b$. List its
irreducible surface components $S$ with nonempty affine
part. Their degrees sum to at most $2b$. If a projected
curve $C$ is not contained in this divisor, the cost in (3)
is at most $b deg_L Y$ by one proper cut. Curves wholly at
infinity carry no marks.

Apply the sampling observation to the components with
$r(S)>=R$, choosing a first sample $I_1$ containing the
first five. We will construct a list of at most $2^(O(B))$
projected curves, each of degree at most $2^(O(B))$, such
that for *every* final choice $I$ containing $I_1$, either
(3) holds with an absolute constant or $C=pi Y$ is on this
list.

First take a component $S$ with $r(S)<R$. An irreducible
affine equation of $S$ has degree at most $b$. A nonzero
first derivative, homogenized, cuts properly through the
singular affine points on $S$. To cover its smooth marked
centers we use at most $2+2 r(S)$ further proper cuts.
Indeed choose at each such center a vanishing label with
nonzero differential on $S$. There is one since any three
vanishing labels are local coordinates on the quadric.
The chosen $g_i$ has order one on a prime divisor of $S$.
Along any such divisor at most two of the chosen labels
vanish identically, again by finiteness of triple intersections.

The matrix of these orders modulo two has no zero column
and at most two nonzero entries per row. Its rank is at
most $1+r(S)$ by replacing columns by the orders for ratios
to $g_o$. A basis of rows meets all columns, proving the
claimed count of chosen labels.

#pagebreak()
= The second type of surface

List the components of all the cuts just obtained. They have
total degree at most $deg S dot (b+2+2 R)$ per surface.
A curve in $S$ not among them has (3) by applying the same cuts
to $Y$. This deals with the surfaces of smaller rank.

For each remaining $S$ take just $B$ of the independent labels
available in $I_1$ over $S$, together with the first five,
as a set $J_S$. This choice can be different for every surface.
Use the preimage of $S$ on $X_(J_S)$. On each of its integral
components $V$ we can find a section of $B L$ nonzero on $V$
and vanishing on all marks of $E_(J_S)$ there.

In fact let $A$ be the $B$ independent labels and $o$ the
reference. The $2^B$ sections
$
     g_o^(B-abs(A')) product_(i in A') (r_i r_o) ,
                    quad A' subset.eq A ,
$
are independent on $V$, as one sees by dividing by $g_o^B$
and using the multiquadratic basis over $CC(S)$. Each
$r_i r_o$ is a section of $L$, using the common scaling
$r_l^2=g_l$. There are at most $N<2^B$ marked points. This
proves the assertion by linear algebra.

List the projected curves from the cuts of $V$ by such
sections, one cut per component. If $C subset S$ is not
among these curves, the image of $Y$ on $X_(J_S)$ lies in
some $V$ and is not contained in its cut. Pull back the
corresponding section to $Y$. This gives (3) with cost at
most $B deg_L Y$, since all the marks under consideration
map into the cut.

#pagebreak()
= Sampling again

On the latter surfaces the total degree of the curves added to
the list is at most $B dot 2^(B+4) deg S$ per surface. Indeed
$abs(J_S)<=B+5$, the cover has degree at most $2^(B+4)$,
and the component degrees upstairs, computed with $L$, sum
to at most $2^(B+4) deg S$. Projection does not increase
these degrees. Thus the sum of degrees over the entire list is
at most
$
                 2b (b+2+2R +B dot 2^(B+4)) .
$
This is $2^(O(B))$ since $R<N$. This explains why we used a
different small subcover for each surface.

Apply the sampling observation to the listed curves $C$
with $r(C)>=R$, obtaining a second sample $I_2$. Use
$I=I_1 union I_2$. This set has size $O(R)$. Consider $Y$
above any listed $C$, of degree $H$ over it.

+ If $r(C)<R$, then by (1) and (2) the cost in (3) is at most
  $H m_(T)(C)=O(R H deg C)$. This uses $log (2+deg C)=O(B)$.
+ If $r(C)>=R$, then $H=2^(r_(I)(C))>=2^B>16N$. The
  stabilizer argument on page four of #inc, applied on this
  partial cover, bounds each marked multiplicity by
  $16 deg C$. Their sum is at most $H deg C$.

Together with the cuts on the previous pages this proves (3)
for every curve. Enlarge $I$ by one label if convenient for
parity. Estimate (3) persists on any larger cover, since (1)
applied to the image curve scales the upper bound by at most
the degree of that finite map.

#pagebreak()
= The canonical class on the small cover

Write $s=abs(I)$ and $U=X_I$. For now take $s$ even.
The canonical bundle on $U$ is
$
                     K_U=(s/2-3)L . quad (4)
$
Here and below we use additive divisor notation. We give
the local justification, including the singularities.

Over a point where no $g_i$ vanishes the cover is étale.
Where one to three vanish with independent differentials,
taking square roots in local coordinates leaves the cover
smooth. Independence for a pair follows in the finite chart
from the nonzero squared distance between the sites, since
the two null differences have nonzero inner product.
At infinity a common zero has $y!=0$ and $y dot y=0$.
An ambient linear combination of the two distance forms
proportional to the normal of the quadric would have
coefficients summing to zero by the last coordinate. It
would then make the real site difference proportional to $y$,
which is impossible. A single $H_i$ is smooth except at the
site itself.

At that site the local equation is a square equal to a
nondegenerate quadratic form in three variables. At a
fourfold contact any three vanishing $g_i$ are local
coordinates after trivialization. The fourth is a linear
combination with all coefficients nonzero, from the affine
dependence of the four concyclic sites. The squared norms on
a circle are affine in the site coordinates there.
Thus the local equation after taking square roots is again
a nondegenerate quadric cone in four variables.

In particular $U$ is normal with at most ordinary double
points. Each ramification divisor $r_i=0$ has the class
from the radical coordinates, with twice this class equal
to $L$. The ramification formula in codimension one and
$K_quadric=-3 cal(O)_(quadric)(1)$ give (4).

#pagebreak()
= Interpolation on a resolution

Fix any target point $y$ on $U$ outside the distance
divisors. In particular it is smooth and distinct from every
point of $E_I$. The last assertion needs some care because
we may have forgotten the vanishing radicals. By a target
outside the distance divisors we mean over a position with
*all $n$* original squared distances nonzero. This excludes
all projected marks.

Blow up the nodes of $U$, the remaining smooth marks and $y$,
writing $rho:W arrow.r U$ and $F_z$ for the exceptional divisor
at a blown-up point $z$. The result is smooth and
$
             K_W=rho^* K_U + sum_z a_z F_z ,
$
where $a_z=2$ at a smooth point and $a_z=1$ at a node.
For a node the ordinary blowup resolves the cone, with
smooth projective quadric exceptional divisor. The discrepancy
is $3-2=1$ by adjunction in the blowup of the ambient
four-dimensional chart.

For each $j>=1$ and sufficiently large integer $l=O(j R)$
consider
$
  D = l rho^* L - sum_(z in E_I) (j+a_z) F_z - 3 F_y .
$
It is nef. Indeed on a curve mapping to a curve in $U$,
intersection with each $F_z$ is the multiplicity at $z$
of the image curve. This follows on the normalization by
taking the order of the maximal ideal on each branch.
Use (3) and the single-point bound $mu_y C<=deg_L C$.
On curves contracted by $rho$, the negative of their
exceptional divisor is relatively ample.

The same proof works with $l-1$ in place of $l$ if $l$
is chosen large enough. Therefore $D$ is big, since
$rho^* L$ is nef and big. By Kawamata–Viehweg vanishing
(#kvan),
$
                         H^1(W,K_W+D)=0 .
$

#pagebreak()
= Descent of the section

The vanishing gives surjectivity of restriction to $F_y$
for the line bundle
$
  K_W+D+F_y
   =rho^*(K_U+l L)
       - j sum_(z in E_I) F_z
       + sum_("unmarked nodes" z) F_z .
$
In this expression the coefficient of $F_y$ is zero. The restriction
is thus trivial on $F_y$. Choose a global section restricting
to a nonzero constant.

Away from the blown-up points this gives a section of
$K_U+l L$. It extends across those points by normality.
Its value at $y$ is nonzero by the restriction, and it vanishes
to order at least $j$ at the marks. Indeed the order along
$F_z$ equals the order in the maximal ideal at $z$, since
the associated graded ring is a domain. At a node it is the
ring of the integral tangent cone, so a nonzero initial form
is nonzero at the generic point of the exceptional quadric.

If $s$ is odd, use the same argument with the radical
hyperplane class added to $D$. This is nef.
The extra term combines with $K_U$ to give
$((s+1)/2-3)L$ by the ramification calculation. This also
covers an odd $n$ when every label is used.

The degree obtained is $O(j R)$ independently of the target.
Taking the whole system with those vanishing conditions and
pulling back to $X$ proves the separation theorem. Pullback
preserves membership in powers of the maximal ideals.
In particular one can arrange nonvanishing simultaneously
at any *finite* list of targets by avoiding finitely many
proper linear subspaces.

#pagebreak()
= Polynomial representatives and normalization

In the degree $d$ obtained above one may write sections of
$d L$ on $U$ as
$
         sum_A (product_(i in A) r_i) P_(A)(Z),
            quad deg P_A=d-abs(A)/2 ,
$
where $A$ ranges over even subsets of $I$, omitting negative
degrees. Indeed the even products give a local module basis of
the finite algebra over the quadric after trivializing by
suitable powers of $g_o$ on $g_o!=0$. There they are exactly
the square-free products of $r_i/r_o$, $i!=o$, inserting
$o$ in $A$ if necessary to obtain even cardinality. The
transitions give the indicated twists. Sections of the
nonnegative twists on the quadric are restrictions of homogeneous
polynomials, by the hypersurface sequence.

For the near-resonance lists of #surf, if
$N<=exp(O(n^gamma))$ with $gamma<1$, one can take
$b=O(n^(1-epsilon/3))$ as in #inc. Thus for fixed $j$ the
degree and the number of labels used are $O(n^(1-delta))$
with
$
           delta= min(epsilon/6, (1-gamma)/2)>0 .
$
This removes the possible common base locus away from the
distance divisors for the enlarged family using radical
coordinates. At a contact where the fourth squared distance is
tiny and nonzero, the marked radical coordinates are its
*actual* values.

A quantitative test would require more. For example, at every
target of interest one might seek a section with coefficients
of modulus at most one and absolute value $>= exp(-o(n))$
in a unit position frame, uniformly over the data. Neither
the choice of the labels in (3) nor the vanishing theorem
gives such an estimate. Also the argument applies to a
specified set of marked lifts. Replacing it by every possible
sheet of every contact can make $log N$ linear in $n$.
