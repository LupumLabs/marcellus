#set document(title: "Integer masks at resonant four-site Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.79in, y: 0.69in), numbering: "1")
#set text(size: 14.4pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.97em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let lg = link("maxwell-logarithmic-contacts.typ")[the logarithmic contact argument]
#let ann = link("maxwell-annulus.typ")[the annulus note]
#let low = "https://lipn.univ-paris13.fr/~mustafa/ANR-ADDS/Papers/SpanningTreeAlgo-SOCG21.pdf#page=1"
#let sign = "https://arxiv.org/abs/math/0603256"
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let av = math.op("Avg")
#let ii = math.upright("i")
#let out = math.upright("out")
#let inn = math.upright("in")

= Saving signs at resonant contacts

Take $n>=5$ distinct real sites $p_i in RR^3$ and nonzero real
strengths $q_i$. Count the isolated off-site zeros of
$
         F(x)=sum_i frac(q_i (x-p_i),norm(x-p_i)^3).
$
Near a circle through four sites, the complex distances of all
four can become arbitrarily small together. At some strengths
even an entire curve of zeros can run into this contact.
We can drop the local test of #lg on a family of such quartets
by using products and quotients of distances.

*Result.* Under the hypotheses on the next two pages, $m$ independent
integer masks of size at most $k$ give the upper bound
$
         2^(n-m) exp(O_(A,B,k)(m^(1-1/(3k)) log n)). quad (1)
$
In particular a linear number of bounded masks saves a fixed
exponential factor. A mask is a short integer row whose entries
specify the powers on the distances. The key is to give every
mask the *same total exponent* on each untested quartet.

Examples include a common pair in arbitrarily many quartets and
overlapping complete pairings with quadratically many possible
quartets. Conversely, even with unit strengths and polynomially
separated sites, the quartets with vanishing quadratic coefficient
can prevent any two distinct masks. We give such arrays at the end.

This is a paper proof. The arithmetical condition on the masks
is applied just once to the given site labels.

#pagebreak()
= Contact assumptions

Fix $A,B>=1$. Normalize by a similarity and a common strength
factor so that $norm(p_i)<=1$ and $n^(-A)<=abs(q_i)<=1$.
Assume pairwise separations and triangle areas at least $n^(-A)$.
Write $Q_(i)(x)=(x-p_i) dot (x-p_i)$ with the complex bilinear
dot product. At either common zero
$
                    x_0=b plus.minus ii R u
$
of the three $Q_i$ for a triangle, assume that *at most one*
additional label has $abs(Q_(i)(x_0))<n^(-A)$. Here $b,R$ are
the circumcenter and radius and $u$ is a real unit normal.

Specify any family $cal(B)$ of untested quartets. Order each
quartet by label, locally calling its entries $1,2,3,4$. Take
$x_0$ at either contact of the first three and set
$Delta=Q_(4)(x_0)$. For $I in.not cal(B)$ with
$abs(Delta)<exp(-n^B)$ require the following test. Solve
$
            x_0-p_4+sum_(i=1)^3 C_i (x_0-p_i)=0 .
$
Require $C_i!=0$ and for all 27 choices
$
 w_i^3=frac(q_i,q_4 C_i), quad
 abs(1+sum_(i=1)^3 C_i w_i^2)>=exp(-n^B). quad (2)
$
One can instead use the higher coefficient test (12) in #lg,
recalled below. Either test applies only to the initial strengths.
On $cal(B)$ we impose neither one.

It suffices to place quartets failing the chosen test in
$cal(B)$. In particular, the geometric assumptions impose no
lower bound on any positive $abs(Delta)$. An arbitrary number of
exact circles through four sites is allowed subject to the other
hypotheses.

#pagebreak()
= Integer masks

Take $1<=m<=n$, a fixed integer $k>=1$, and rows
$v_1,...,v_m in ZZ^n$ with the following properties.
+ Each $sum_i abs(v_(ell i))<=k$, and $sum_i v_(ell i)$ is
  independent of $ell$.
+ The reductions of the rows modulo two are linearly independent
  over the field of two elements.
+ For each $I in cal(B)$ the numbers
  $
          d_(ell)(I)=sum_(i in I) v_(ell i)
  $
  are independent of $ell$. The common value may depend on $I$.

For example, with no untested quartets take all coordinate rows.
This gives $k=1$, $m=n$ and the subexponential estimate of #lg.
If the labels admit $m$ disjoint pairs $i,j$ such that every
untested quartet contains both or neither member of each pair,
use $e_i-e_j$. This gives $k=2$ regardless of how many quartets
share the same pair.

The proof of (1) combines three facts about
$
                     f_(ell)(r)=product_i r_i^(v_(ell i)).
$
First, uniform independent sign flips of all $r_i$ give uniform
independent sign flips of the $f_ell$ by the rank condition.
Second, a cyclic product of their ratios detects physical
lifts at small cost in the sign average. Third, each ratio
$f_ell/f_j$ has order zero at an untested contact. Even if its
radial equation vanishes identically in the limiting array,
there is no logarithmic term to recover there.

There is no bound on the number of times an individual label
can appear in the masks. This matters when extracting the sign
saving from the labels outside a given quartet.

#pagebreak()
= What is used about the lifts

For now take no four sites coplanar and no right triangles,
allow $norm(p_i)<=2$ and use good real input strengths $q$.
Here are the precise facts from pages three through seven of #lg.
Write $P$ for any positive polynomial bound $n^(O_(A,k)(1))$,
increasing it between uses. A polynomial lower bound means
at least $1/P$. We take $n$ sufficiently large.

For $a_i=q_i zeta_i$ with $1/n<=abs(zeta_i)<=n$, consider all
complex solutions
$
 r_i^2=Q_(i)(x)!=0, quad
 sum_i frac(a_i (x-p_i),r_i^3)=0. quad (3)
$
On a nonempty sign-invariant Zariski open set of good $a$
there are exactly
$
        D=frac(2^n (n-1) (9(n-1)(n-2)+16),8)
$
simple lifts, locally holomorphic in $a$, and no others. See also
#link(pm+"ComplexDegree/Generic/Discriminant.lean")[the full-fiber theorem].
Use Hermitian norms over $CC$ and put
$
          g_i=frac(Q_(i)(x),norm((1,x,x dot x))), quad
          d=min_i abs(g_i).
$
All $abs(g_i)$ are bounded above by an absolute constant.

For sufficiently small $tau=n^(-C)$ with $C=C(A,k)$, every lift
with $d<=2tau$ has exactly one quartet $I$ and choice of contact
as above with
$
 norm(x-x_0)<=P d, quad abs(Delta)<=P d, quad
 d<=abs(Q_(i)(x))<=P d quad (i in I).
$
All outside distances squared at $x_0$ have modulus at least
$n^(-A)$ and at $x$ at least $n^(-A)/2$. The contact is locally
constant in this region, which contains no real position. These
estimates include control of positions approaching infinity.

#pagebreak()
= Disks and Taylor coefficients

List both contacts of every quartet with $abs(Delta)<=P_0 tau$,
taking $P_0$ twice the bound for $abs(Delta)/d$ on the preceding
page. All such $Delta$ are nonzero under the current generic
assumptions. The following estimates use powers of $n$ fixed
before shrinking $tau$.

At each listed contact take analytic square roots $R_(l)(x)$
of $Q_(l)(x)$ for outside labels, with polynomial upper and lower
bounds on a ball of inverse polynomial radius about $x_0$.
Fix any signs $sigma_l$ and put $r_l=sigma_l R_(l)(x)$ there.
For each of the 27 choices $(w_i^0)^3=a_i/(a_4 C_i)$, write
$
 t=r_4, quad r_i=t w_(i)(t) quad (i<=3), quad
 x=X(t^2 w_1^2,t^2 w_2^2,t^2 w_3^2),
$
where $X$ is the inverse chart for $(Q_1,Q_2,Q_3)$ at $x_0$.
Solving the force equation after multiplication by $t^3$
gives unique analytic $w_i=w_i^0+O(P abs(t)^2)$ locally through
these values, on a common closed disk $abs(t)<=r_0$ of inverse
polynomial radius. The $abs(w_i)$ have polynomial upper and
lower bounds and $norm(x-x_0)<=P abs(t)^2$.

The remaining equation is
$
 cal(R)(t)=Q_(4)(x)-t^2=Delta-
    t^2 (1+sum_(i=1)^3 C_i (w_i^0)^2)+O(P abs(t)^4)=0 .
$
All lifts with $d<=2tau$ occur uniquely on these disks. Disk
zeros give lifts and are simple at good inputs. In particular
the following alternative to (2) makes sense also on the
original array, where $Delta$ may vanish. At $a=q$, require
$C_i!=0$ and, for each exterior tuple and internal choice,
$
        max_(0<=j<=n^B) abs([t^j] cal(R)(t))>=exp(-n^B). quad (4)
$

#pagebreak()
= Ordering tuples of sites

Set $gamma=1-1/(3k)$ and $L=m^gamma log n$. There is a cyclic
ordering of the masks such that each of the following subsets
of masks has $O_(k)(m^gamma)$ crossings, meaning directed edges
with just one endpoint in the subset.
+ $abs(f_(ell)(r))<=s$ for any $s>=0$ and $abs(r_i)^2=abs(Q_(i)(x))$
  at any complex $x$. Allow arbitrary positive replacement moduli
  at up to four specified labels, requiring all resulting moduli
  positive.
+ $v_(ell i)=c$ for any label $i$ and integer $c$.

Indeed represent each row by at most $k$ site positions repeated
with signs, padding with empty slots. There are boundedly many
sign layouts for fixed $k$. In each layout this is a point of
$RR^(3k)$. A query of the first kind, raised to the fourth power
and with denominators cleared, compares a product of $abs(Q)^2$
at positive slots with $s^4$ times such a product at negative
slots. Replacements require testing equality to at most four
given positions. Queries of the second kind also use position
equalities, by distinctness. Each query uses a bounded number
of polynomial sign conditions of bounded degree, depending on $k$.

Thus $j>=1$ queries induce $O_(k)(j^(3k))$ membership patterns by
#link(sign)[Basu, Pollack and Roy]. Apply the low-crossing
matching theorem as in #ann, stated as
#link(low)[Theorem A by Csikós and Mustafa]. The system on
the masks has finitely many distinct subsets. On any even
subfamily of size $l$ the same pattern bound gives a perfect
matching with $O_(k)(l^gamma)$ crossings per query. Starting from
singletons match component representatives, leaving one aside
if necessary, and join matched components. The bounds sum
geometrically. Traverse the resulting tree twice and shortcut
to the cyclic order of first visits. No shortcut increases any
crossing count.

#pagebreak()
= A cyclic sign test

For $1-2/n<=beta<=1-1/n$ take the directed cycle just constructed
and set
$
 H=product_(ell arrow.r j) frac(1+beta f_ell/f_j,2),
 quad U_0=(3L+log abs(H))_+ ,
$
with value zero for $U_0$ at zeros of $H$. On physical lifts
$x$ is real and all $r_i>0$. By the arithmetic-geometric mean
inequality each factor is at least $sqrt(beta f_ell/f_j)$.
Thus $U_0>=3L+(m/2)log beta>=1$ there.

Write $H_E$ for the product over any subset $E$ of the directed
edges. Suppose that after a common rescaling the label moduli
are between $1/P$ and $P$ and the ordering applies. Common
rescaling multiplies all mask moduli by one common scalar. Then
$
    av_sigma abs(H_(E)(sigma r))^2
       <=2^(1-abs(E)) exp(O_(A,k)(L)), quad (5)
$
where $sigma$ gives independent fair flips. Indeed the $m$
mask signs are uniform independent. Their edge ratios have
the law of independent fair signs conditioned to have product
one, costing at most a factor two in the expectation. Each
independent factor averages in squared modulus to
$
   (1+beta^2 abs(f_ell/f_j)^2)/4
             <=max(1,abs(f_ell/f_j)^2)/2.
$
The logarithms of the rescaled mask moduli lie in an interval
of length $O_(A,k)(log n)$. Integrate the crossing bound for
their threshold sets across this interval to bound the sum
of absolute log differences on the cycle by $O_(A,k)(L)$.

In particular (5) holds for $d>=tau$, since one can rescale
to moduli $sqrt(abs(g_i))$. It applies at a listed center as
well if the four inside moduli are replaced by ones.

#pagebreak()
= Exterior ratios

Fix a listed contact with quartet $I$. Call an edge
$ell arrow.r j$ exterior if $v_(ell i)=v_(j i)$ for every $i in I$.
Thus $f_ell/f_j$ on this edge depends only on the outside labels.
There are at most $O_(k)(m^gamma)$ other edges by the second
crossing bound, summed over four labels and $2k+1$ values.
For the exterior product $H_out$ at the center, (5) applies
with only the outside signs averaged. Indeed the inside flips
and the four replacement values have no effect at all.

On a disk each ratio has expansion
$
 frac(f_ell,f_j)=t^(d_(ell)(I)-d_(j)(I))
         (c_(ell j)+O(P abs(t)^2)), quad 1/P<=abs(c_(ell j))<=P .
$
The coefficient uses $w_i^0$ on the first three inside labels,
one on label four and $sigma_l R_(l)(x_0)$ on the others.
For all zero-exponent edges choose one $beta$ in the stated
interval so that
$
                  abs(1+beta c_(ell j))>=n^(-12)
$
at $a=q$, for every listed center and every disk. There are
$O(n^5)$ tests because each coefficient involves the exterior
signs through just a single sign, and there are 27 inside
choices. Each forbidden interval has length at most $4n^(-12)$,
since a failure requires $abs(c_(ell j))>=1/2$.

For exterior edges the bias condition now holds at the center
for the *whole* strength family. In the region $d<=2tau$ the
change in the logarithm of the modulus of each exterior factor
from its center value is at most $P tau$, by the bounds on the
analytic exterior radicals and the bias. Take $tau$ sufficiently
small that their sum of absolute changes is at most one.
The bias can be chosen before this shrinkage by testing all
centers within the preliminary disk thresholds.

#pagebreak()
= Choosing which disks to keep

On the collar $tau/2<=d<=2tau$ each nonexterior factor
is at most $P$, using the rescaled moduli $sqrt(abs(g_i))$
with the final choice of $tau$. Consequently there is a
constant $C_0=C_(0)(A,k)$ with
$
       abs(H)<=exp(C_0 L) abs(H_(out)(x_0,sigma))
$
there. At the center enable exactly the exterior tuples with
$
               abs(H_(out)(x_0,sigma))>=exp(-(C_0+4)L).
$
This choice is independent of $a$. By (5) and Markov's inequality
the fraction enabled at each contact is at most
$
                      2^(-m) exp(O_(A,k)(L)). quad (6)
$
Let $N_"disk"$ count all enabled disks over the list. Using
$2^(n-4)$ tuples per center, 27 disks per tuple and at most
$2 binom(n,4)$ centers gives
$
                  N_"disk"<=2^(n-m) exp(O_(A,k)(L)).
$

Use $U=U_0$ except at lifts with $d<tau$ on disabled tuples,
where we set $U=0$. This agrees with $U_0$ on the collar.
The contact and exterior tuple are locally constant in the
inner region, so $U$ is still continuous and subharmonic along
local holomorphic branches. Each physical lift contributes at
least one.

Write $T$ for the sum of $U$ over all lifts and $T_out$ for
the part with $d>=tau$. Write $N_inn$ for the number of
enabled lifts with $d<tau$. Flipping $a$ and $r$ together
gives bijections of fibers preserving the position and $d$.
Using $U_0<=exp(6L)abs(H)^2$ outside and (6) inside gives
$
 av_sigma (T_(out)(sigma a)+N_(inn)(sigma a))
                <=D 2^(-m) exp(O_(A,k)(L)). quad (7)
$

#pagebreak()
= Contact orders and the trace

For a listed quartet let
$
 b_I=sum_(ell arrow.r j)(d_(j)(I)-d_(ell)(I))_+, quad
 J=sum_("enabled disks") b_I log frac(1,abs(Delta)).
$
The number $b_I$ is at most $2k m$ and vanishes on $cal(B)$.
The number $J$ is constant as $a$ varies because there are
always 27 disks per enabled tuple.

On any enabled inner lift the disk estimates, including
polynomial lower bounds on all $abs(r_i/t)$ for $i in I$, give
$
               U<=b_I log frac(r_0,abs(t))+P .
$
The loss absorbs $O_(A,k)(n log n)$. Jensen's formula, the
polynomial bound on $cal(R)$ and its constant term give
$
  sum_(cal(R)(t)=0, abs(t)<r_0) log frac(r_0,abs(t))
     <=log frac(1,abs(Delta))+O_(A,k)(log n).
$
The summands are nonnegative, so we can include the whole disk
in this upper estimate. The individual losses per lift are paid
only for the enabled inner lifts. Thus
$
      W=(T-J)_+ <= T_out+P(N_inn+N_"disk").
$
By (7) and $D<=2^n n^(O(1))$ we have, uniformly on good inputs,
$
       av_sigma W(sigma a)<=2^(n-m) exp(O_(A,k)(L)). quad (8)
$

The use of $N_inn$ and $N_"disk"$ separately avoids any estimate
for the number of zeros *per disk*. Even the untested disks
can contain many roots after perturbation. Their logarithmic
cost is zero and the enabled fraction controls their remaining
contribution in the sign average.

#pagebreak()
= Recovering the logarithms

At $a=q$ consider just the enabled disks with $b_I>0$ and
$abs(Delta)<exp(-n^B)$. All other disks together contribute
at most $2k m n^B N_"disk"$ to $J$. Put $rho=exp(-n^2)$.
All zeros with $abs(t)<rho$ on the selected disks represent
distinct inner lifts, including across disks. Indeed they have
$d<=abs(t)^2$ and $norm(x-x_0)<=P abs(t)^2$, so the contact,
analytic exterior signs and local implicit choice are unique.

By the zero-exponent bias bound, the factors of exponent zero
there have a polynomial lower bound. With positive exponent
they have modulus at least $1/4$. With exponent $-h<0$ their
modulus is at least $abs(t)^(-h)/P$. Thus each such zero gives
$
 U>=b_I log frac(1,abs(t))-O_(A,k)(n log n)
                >= b_I log frac(rho,abs(t)).
$
Now (4), implied also by (2), and Cauchy's inequality give
a point on $abs(t)=rho/2$ where
$log abs(cal(R)(t))>=-n^(O_(A,B,k)(1))$. With $P$ an upper
bound at least one, apply the Poisson inequality to the
nonpositive $log(abs(cal(R))/P)$. The density from that
point on the circle of radius $rho$ is at least $1/3$ relative
to uniform measure. Thus the circular mean is at least three
times the value at the point. Jensen's formula yields
$
  sum_(cal(R)(t)=0, abs(t)<rho) log frac(rho,abs(t))
       >=log frac(1,abs(Delta))-n^(O_(A,B,k)(1)).
$
These logarithmic formulas also hold with boundary zeros by
limits. Summing over disks and including the physical
contributions outside proves, for $M$ physical lifts,
$
            M<=W(q)+2^(n-m) exp(O_(A,B,k)(L)). quad (9)
$

#pagebreak()
= From the average to one signing

On good inputs $W$ is separately subharmonic as the positive
part of a sum of branch tests minus a constant. By (8) it is
bounded even near excluded inputs. The one-coordinate comparison
of #ann and page thirteen of #lg therefore removes each sign
average in (8) at cost $1+4/(n+1)$.

In detail, the current slice in $z=a_i/q_i$ has only finitely
many exceptions through any good input with $z=1$. All sign
translates are good together. If the pair average of a
nonnegative slice $f$ is at most $K$, on the right half of
$1/n<=abs(z)<=n$ majorize
$(f(z)+f(overline(z)))/2$ by
$
           K op("Re")(1+frac(2z,n+z)+frac(2,1+n z)).
$
This dominates by the pair bound on the imaginary axis
and by $f<=2K$ on the circular arcs. The maximum principle
allows finite punctures by boundedness, adding arbitrarily
small positive multiples of $log(abs(z-b)/(3n))$ to the
subharmonic side at each puncture $b$, including their
conjugates and negatives. Evaluate at one. The total cost
over all coordinates is at most $exp(4)$, proving (1) by (9).

For the original data use
#link(pm+"Challenge/Bound.lean")[one-site regularization] to
keep the isolated count as regular zeros at arbitrarily nearby
sites, followed by a small generic real perturbation of sites
and strengths. The selected zeros persist. The original mask
rows remain unchanged and $cal(B)$ stays fixed. Increase
$A,B$ by fixed amounts. All geometric margins then persist,
and each newly required test was required originally and
persists by continuity of the finite list of Taylor coefficients,
as in #lg. This gives (1) for all sufficiently large $n$.
The general degree bound with regularization absorbs smaller
$n$ into the constant.

#pagebreak()
= A shared pair

We now use the original array before any perturbation.
For these examples take $cal(B)$ to contain only quartets
with $abs(Delta)<exp(-n^B)$, since other quartets require
no test.

*Observation.* For large $n$ two distinct untested quartets
cannot share three labels. To see this, at a listed choice
of center for either quartet, all four squared distances have
modulus at most $exp(-n^B)$. For any three labels of this
quartet, subtract their distance equations. The projection
onto their plane is within $P exp(-n^B)$ of their circumcenter
by the area bound. The normal coordinate has square within
$P exp(-n^B)$ of the negative squared circumradius. The radius
is at least half the minimum separation, so some contact of
the new triple is within $P exp(-n^B)$ of the original center.
Thus the remaining fourth distance squared has modulus less
than $n^(-A)$ at the new contact, and also at its conjugate.
The five-site exclusion proves the observation.

Suppose all untested quartets contain a common pair. Their
remaining pairs must then be disjoint. Match the labels in these
pairs and match any unused labels outside the common pair
arbitrarily, leaving at most one unmatched. Include the common
pair itself. The difference masks on these pairs give
$
      k=2, quad m=floor(n/2), quad
      M<=2^ceil(n/2) exp(O_(A,B)(n^(5/6) log n)).
$
Here $M$ counts isolated physical equilibria on the original
array.

The observation also limits any one pair to at most
$floor((n-2)/2)$ such quartets. Even with exact circles and
vanishing quadratic coefficients this order of growth is
possible, as in the final example.

#pagebreak()
= Many pairings on the same labels

For this result put
$
 P_i=(1,p_i,norm(p_i)^2), quad X_i=P_i/q_i^2 .
$
Use a collection of partial matchings of the labels. Each
matching must cover at least $(1-delta)n$ labels, with
$0<=delta<1/32$. Within one matching all the differences
$X_j-X_i$ on matched pairs should be parallel to a single
line, allowing either orientation. It suffices that after
Euclidean unit normalization each is within $n^(-C_A)$ of
the line, for a sufficiently large $C_A$.

Assume every untested quartet is the union of two pairs
of *one* such matching, possibly different for different
quartets. Then for all large $n$ there are masks with
$
        k=16, quad m>=(1-32delta)n/16. quad (10)
$
Thus even quadratically many overlapping exceptions of this
form give a strict exponential saving for fixed $delta$.
Complete matchings give $m>=n/16$.

The directions here correspond to a particular cause of
resonance. For exact parallel differences on disjoint pairs,
write $X_i-X_j=lambda (X_l-X_h)$. This is a linear dependence
of the four $P$ columns after dividing each coefficient by
the corresponding $q_i^2$. Its first and middle entries give
an affine dependence and its last entry gives concyclicity,
using the area condition. Indeed a circle through the first
three in their plane then contains the fourth. Up to overall
normalization the coefficients of the affine dependence
multiplied by the strength squares are
$
                       1,-1,-lambda,lambda .
$
Their real cube roots cancel in pairs. At an exact circle
the coefficients in (2), with $C_4=1$, specify this affine
dependence. Thus one of the 27 expressions in (2) vanishes.

#pagebreak()
= The geometry of short paths

Use the real bilinear form of signature $(1,4)$
$
   B((h,y,b),(k,z,c))=h c+k b-2 y dot z.
$
Then $B(X_i,X_i)=0$ and
$B(X_i,X_j)=norm(p_i-p_j)^2/(q_i q_j)^2>=n^(-2A)$
for $i!=j$. Norms are at most $P$. Every triple of columns
has least singular value at least $1/P$ since its Gram
determinant for $B$ is twice the product of the three
off-diagonal entries. This also gives a polynomial lower
bound for the least singular value of any two differences
from one label to two distinct other labels.

Five columns cannot all be within a sufficiently small
inverse polynomial distance of any real subspace of dimension
at most three. Indeed, for distance $epsilon$ sufficiently
small, projection of the first three columns gives a conditioned
basis there. Each remaining column is a combination of the
first three up to error $P epsilon$. Pair with
$(1,x_0,x_0 dot x_0)$ at a contact of those three. This vector
has polynomial size by separation and area, and the pairings
are $frac(Q_(i)(x_0),q_i^2)$. We would have two additional labels
with squared distance modulus below $n^(-A)$.

Merge matchings that share an edge, taking transitive closure.
Throughout one class all edge lines differ by $O(n^2 n^(-C_A))$
in angle. Indeed in the graph on *pairs*, joining pairs
co-occurring in a matching, a shortest path has length at
most $binom(n,2)$. Two different pairs sharing a vertex cannot
have such close directions by the triple estimate. Thus each
merged class is still a partial matching. Distinct classes
share no edge. In what follows all errors from parallelism
are $O(P n^(-C_A))$ for powers fixed independently of $C_A$.

#pagebreak()
= Commuting squares

Represent each merged matching by an involution on the labels,
fixing its uncovered labels. Suppose two of these involutions
$alpha,beta$ both cover $i$ and each covers the other's neighbor
of $i$. We claim
$
                alpha beta i=beta alpha i .
$
Otherwise the path
$alpha beta i, beta i, i, alpha i, beta alpha i$ has five
distinct vertices. The two matchings use no common edge.
All five columns are within $P n^(-C_A)$ of the span of $X_i$
and the two directions, contrary to the preceding page.

Set $a=X_(alpha i)-X_i$, $b=X_(beta i)-X_i$ and
$d=X_(alpha beta i)-X_i$. Then $d-a$ is a multiple of $b$
and $d-b$ a multiple of $a$, each up to $P n^(-C_A)$.
Since the columns $a,b$ have polynomial least singular value,
comparison gives
$
     d=a+b+O(P n^(-C_A)), quad B(a,b)=O(P n^(-C_A)).
$
For the second estimate expand the null squares for the four
vertices and take the alternating sum. In particular the
displacement on one directed edge changes by at most
$P n^(-C_A)$ under the other move.

There can be at most four merged classes. Otherwise choose
five. For all but at most $(5+5 dot 4)delta n$ starting labels,
all five cover that label and each covers each of the other
four neighbors. This uses the union bound and the fact that
each involution permutes the full label set. At such a label
the five displacements have $B$-squares at most $-2 n^(-2A)$
and pairwise products of size at most $P n^(-C_A)$ by the
squares just proved. For sufficiently large $C_A$ this gives
a negative definite Gram matrix of size five, impossible.

#pagebreak()
= Extracting disjoint masks

Write $s<=4$ for the number of merged classes. Fix an order
on them and for each subset $S$ let $i_S$ be the label obtained
from $i$ by acting once by each member of $S$ in that order.
Call $i$ good if for every $S$ and every $alpha in.not S$,
the involution $alpha$ covers $i_S$. There are at most
$32 delta n$ bad labels by the union bound, since every fixed
word is a permutation and the number of tests is
$s 2^(s-1)<=32$ for $s>=1$. For $s=0$ no tests are needed.

At a good label every order of acting by the members of $S$
gives $i_S$. Induct on size. For two candidate last moves
$alpha,beta$, use the label for $S$ with these two removed.
At it, both moves and their two continuations are covered
by goodness and the induction hypothesis. The commuting
square equates the two results. This also shows that every
involution acts on these labels by toggling membership in $S$,
using involutivity for deletions.

The labels are distinct. With $a_alpha=X_(alpha i)-X_i$, the
square estimates give
$
            X_(i_S)=X_i+sum_(alpha in S) a_alpha
                              + O(P n^(-C_A)).
$
Indeed one can transport each displacement across at most
three earlier moves. The difference of two distinct subset
sums has strictly negative $B$-square, at most $-n^(-2A)$
by the diagonal and off-diagonal bounds. All errors are
absorbed by choosing $C_A$ sufficiently large once.

These orbits are equal or disjoint. On each orbit containing
a good label use one mask with value $(-1)^abs(S)$ at $i_S$
and zero elsewhere. It sums to zero on each matched pair and
hence on every untested quartet. All rows have the same total
sum, also when $s=0$, and disjoint nonempty supports give
independence modulo two. The orbit size is $2^s<=16$, proving (10).

#pagebreak()
= A full-rank family of resonances

Here is a limitation of using only the quadratic coefficient
to choose the untested quartets. For every sufficiently large
$n=3h$ choose $h$ equilateral triangles in parallel horizontal
planes, all with the same orientation. Before a common rescaling
take
$
          p_(l a)=(R_l u_a,z_l), quad
          1<=l<=h, quad a in {1,2,3},
$
where the $u_a$ are the vertices of a regular triangle on
the unit circle centered at zero. Use unit strengths. We
specify integer radii and heights with the required polynomial
geometric margins on the next page.

For each unordered pair $a,b$ and any two different levels
$l,j$, take the quartet $(l a,l b,j a,j b)$. The two edges
are parallel and their midpoint difference is perpendicular
to them, so these four sites lie on a circle. In lifted
coordinates the differences for these edges are proportional
to $(0,u_a-u_b,0,0)$, with the middle two horizontal coordinates
grouped. Thus (2) fails exactly by the cancellation on page
fourteen. These $3 binom(h,2)$ quartets use three matchings,
each covering $frac(2n,3)$ labels.

Suppose the mask loads agree on all these quartets for two
rows and let $x$ be their difference. For each $a,b$ write
$y_l=x_(l a)+x_(l b)$. Then $y_l+y_j=0$ whenever $l!=j$,
forcing every $y_l=0$ since $h>=3$. The three pair sums
within each triangle now vanish, forcing $x=0$. This is
full rank over the reals. Even removing the length limit on
the masks cannot give two distinct rows satisfying these
equalities.

#pagebreak()
= Polynomial separation in the example

Take all radii and heights independently uniform in
${1,...,n^8}$. With probability tending to one the radii
are distinct and the heights are distinct. There is also
positive probability of no collinear triple and no five
concyclic sites simultaneously, as follows.

After fixing distinct radii all horizontal positions are
different. A triple within one level is noncollinear. Any
other triple has a singleton level. Fixing the other heights,
the line through those two sites meets the singleton's vertical
line at most once. Thus the probability of any collinear
triple is $O(n^3/n^8)$.

Five sites with three on one level cannot be concyclic when
heights are distinct, since the circle there is horizontal.
Otherwise there is again a singleton level. Fix all other
heights and choose three of the remaining sites. Unless these
are collinear, their circle meets the singleton's vertical
line in at most two points. The union bound now costs
$O(n^5/n^8)$ in addition to the previous failures.

Normalize by dividing coordinates by $2n^8$. All squared
distances are rational with numerators and denominators
polynomially bounded in $n$. The same holds for squared areas
and every $abs(Q_(i)(x_0))^2$ at any triple contact. Indeed the
circumcenter displacement from a vertex is a linear combination
of the two edge vectors determined by a rational two-by-two
Gram system. The radius squared and the squared perpendicular
distance to the plane are rational of polynomial height by
the same calculation. Finally
$
 abs(Q_(i)(x_0))^2=(norm(p_i-b)^2-R^2)^2
                           +4R^2 ((p_i-b) dot u)^2.
$
All formulas have bounded size. Every nonzero value is
therefore at least an inverse power of $n$. A fixed $A$ suffices
for the geometric assumptions.

This example concerns only (2). It gives no obstruction to using
higher coefficients in (4) or to a stronger equilibrium bound.
