#set document(title: "A common low-degree surface for Coulomb equilibrium curves")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 12.7pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#set heading(numbering: none)
#let re = math.op("Re")
#let im = math.op("Im")
#let PP = math.bb("P")
#let ord = math.op("ord")
#let rank = math.op("rank")
#let adj = math.op("adj")
#let murphy = "https://arxiv.org/pdf/1907.13569#page=18"
#let tao = "https://arxiv.org/pdf/math/0601431#page=17"
#let bgt = "https://arxiv.org/pdf/1005.1881#page=5"
#let bertini = "https://stacks.math.columbia.edu/tag/0G4C"

= A surface for equilibrium curves

Let $p_1,...,p_n in RR^3$ be distinct sites, no three collinear and
no five concyclic. Take arbitrary real strengths $q_i != 0$. Write
$
   D_i=(x-p_i) dot (x-p_i), quad F(x)=sum_i q_i (x-p_i)/r_i^3,
   quad r_i^2=D_i != 0 . quad (1)
$
Use the bilinear dot product over $CC$. Physical roots use real $x$
and positive $r_i$. In the complex count allow all signs.

*Surface theorem.* The complex equilibria project to a set of
dimension at most one. All its curves together lie on the zero set
of a single nonzero polynomial in $x$ of degree at most $498n$.
The surface can be chosen real. No quantitative margin on the sites
or the strengths is required.

*Curve theorem.* Put $Q_i=frac((1,p_i,norm(p_i)^2),q_i^2)$.
Group unordered pairs $i,j$ by the direction of $Q_i-Q_j$, with
opposite directions identified. A class with more than $n/16$
pairs is called rich. There are $O_(epsilon)(n^epsilon)$ rich classes for each
$epsilon>0$. Except for curves on mirrors pairing *all* labels with
complete potential cancellation on the chosen lift, the
irreducible projected curves have total degree
$O(n^3)$. Here a mirror is given by
$
                 D_i/q_i^2=D_j/q_j^2
$
for any pair in the class. We bound degree after adding the coordinate
$x dot x$, which also bounds ordinary degree.

*Splitting theorem.* Fix *any*
one strength and vary it by $t$. Near any compact subset of the
physical equilibrium curves where $rank D F=2$, the number of
roots for sufficiently small $t != 0$ is at most
$
       O(n^6 + n^3 2^(n/2)).
$
Without complete mirror cancellation on the physical sheet the
bound is $O(n^6)$. We also treat generic motion of one site.
The constants are
absolute. The neighborhood and threshold for $t$ can depend on the
array and compact subset.

These are paper arguments. Pages 16–17 show why one should
expect a mirror exception. Pages 18–21 count the rich classes.

#pagebreak()
= Where a curve meets the distance divisors

Use the smooth quadric threefold
$
 Q = { [h:y:w] in PP^4 : h w=y dot y }, quad
 g_i=w-2p_i dot y + h norm(p_i)^2, quad H_i=Q ∩ {g_i=0}.
$
The affine chart $h=1$ has $y=x$, $g_i=D_i$. Take the Zariski
closure $Z$ in $Q$ of the projection of all solutions of (1).
The projection is closed on the open set $h product_i g_i != 0$
by finiteness of the distance cover. Every boundary point is also
a limit in complex topology, since a dense Zariski open subset of a
complex variety is dense in that topology.

Consider a limit at which one or more $g_i$ vanish, using a local
projective representative. Along a sequence of solutions, choose
$ell_i$ proportional to the coefficients $q_i/r_i^3$, with
$abs(ell_i)=abs(q_i) abs(g_i)^(-3/2)$. Thus
$
 y sum_i ell_i = h sum_i ell_i p_i .
$
Divide the coefficients by their largest modulus and pass to a
subsequence. The limit is nonzero and supported on the vanishing
labels.

*At infinity* $y!=0$, since otherwise every $g_i=w!=0$.
The real and imaginary parts of a nonzero null $y$ are independent.
Thus the common labels lie on a real line, so there are at most two.
The limiting coefficients sum to zero. Their combination of the $p_i$
is parallel to $y$, as it was on the sequence where $h!=0$.
A nonzero real site difference cannot be parallel to a null vector,
a contradiction.

*At a finite point* the common sites satisfy
$
 norm(p_i - re x)^2=norm(im x)^2, quad
 (p_i-re x) dot im x=0 .
$
At a site itself the single term diverges since
$norm(x-p_i)>=abs(D_i)^(1/2)$ in Hermitian norm. Otherwise the
common sites lie on a real circle, and $x$ lies outside the
complexification of its real plane. Projecting the limiting field
equation normal to that plane makes the coefficients sum to zero.
They give an affine dependence, so exactly four labels occur.

#pagebreak()
= Contacts and their tangent directions

Call such a point a contact. Each noncollinear triple permits just
two points, its circumcenter displaced in the two imaginary normal
directions by its circumradius. Therefore there are at most
$2 binom(n,3)/4 <= n^3/12$ contacts. Since each $H_i$ meets $Z$
only there, the projective dimension theorem gives $dim Z<=1$.

At a contact renumber the labels $1,...,4$. Let $c$ be their real
affine dependence, unique up to scale. Its four entries are nonzero
with alternating signs around the circle, by strict convexity.
The function $norm(p)^2$ is affine on that circle. Consequently
$sum c_i g_i=0$. The coordinates $(g_1,g_2,g_3)$ are regular local
parameters on $Q$, since the corresponding three $x-p_i$ are
linearly independent there.

Take any branch of a projected curve through the contact.
Use $h=1$ and a local parameter on the normalization. Write
$u=g_4$ and $a=ord u>0$. The relation just found gives
$sum c_(i)(x-p_i)=0$ identically. In the field equation all terms
from the other labels are bounded. Solving with the first three
columns gives
$
 frac(q_i,r_i^3) = c_i/c_4 frac(q_4,r_4^3) + O(1), quad i<=3 .
$
Square and invert. On the projected branch we obtain
$
  g_i/u = v_i+O(abs(u)^(3/2)), quad
  v_i^3=frac(q_i^2 c_4^2,q_4^2 c_i^2), quad v_4=1, quad
  sum_i c_i v_i=0 . quad (2)
$
Indeed each meromorphic ratio has a finite nonzero limit and the
cube has nonzero derivative there. We do not need a single-valued
choice of the radicals along a punctured branch.

Write $v$ for the point with these four entries in the projective
plane $sum c_i v_i=0$ of tangent directions. All entries are nonzero.
In the local coordinates above the branch is
$u (v + O(abs(u)^(3/2)))$, suppressing the fourth coordinate.
In particular every incident section has order $a$.

#pagebreak()
= At most five directions

The numbers $c_i v_i$ are signed real amplitudes times cube
roots of unity. Their absolute values are proportional to
$abs(c_i q_i^2)^(1/3)$. Group the signed amplitudes by phase.
Their three group sums must be equal, with an empty sum taken as
zero. Three nonempty groups would have two singleton groups of
the same sign and a remaining group of the opposite sign.
This is impossible.

Equal phases give at most one direction. With two phases there
must be two cancelling pairs. There are two ways to pair the two
positive entries with the two negative ones. Each allows two
nontrivial relative phases. Hence the number of candidates is at
most five. We keep all candidates from (2), whether realized or not.

== Geometry of a cancelling pair

For complementary pairs $i,j$ and $k,l$ the cancellation condition is
$
             c_i q_i^2+c_j q_j^2=c_k q_k^2+c_l q_l^2=0 . quad (3)
$
It says precisely that the two pairs belong to the same direction
class on page one. Indeed the unique linear relation on the
$Q_i$ has coefficients $c_i q_i^2$. In the tangent plane consider
the three lines
$
             c_i v_i+c_j v_j=0
$
indexed by the three partitions into pairs. The line of a partition
can contain a candidate only if (3) holds. In that case it contains
at most three, since the relative phase has just three choices.

For later use put
$
 B((h,y,w),(h',y',w'))=h w'+h'w-2y dot y' .
$
All $Q_i$ are null, and $B(Q_i,Q_j)>0$ for $i!=j$. The reflection
orthogonal for $B$ to $Q_i-Q_j$ exchanges those two vectors,
and exchanges every pair in the class. Pairs in one class are
disjoint. Its fixed hyperplane cuts $Q$ in the mirror of page one.
Any two pairs in the class give a contact pair of points. Indeed
the resulting linear dependence of the four site columns forces
coplanarity and the circle equation by the no-three assumption.

#pagebreak()
= Interpolating a common surface

We prescribe vanishing of order at least $m a$ on every branch
of (2), where $m=1000$. Expand a form in a local trivialization
at a contact. For its homogeneous term of order $j<m$, require
vanishing to multiplicity
$
                 b_j=ceil(2(m-j)/3)
$
at each candidate in the projective plane of directions.
Substitution from (2) gives order at least $a(j+3b_j/2)>=m a$.
This applies even to ramified branches. The number of linear
conditions at one contact is at most
$
 sum_(j=0)^(m-1) min {binom(j+2,2),5 binom(b_j+1,2)}
 <= (3m/5+2)^3/6+10/27 (2m/5+4)^3 < 0.061 m^3 .
$
Use the first bound for $j<3m/5$. For the rest sum
$10 (m-j+3)^2/9$ by comparison with the integral.

Forms of degree $e=249 n$ on $Q$ have dimension
$
        binom(e+4,4)-binom(e+2,4) >= e^3/3 .
$
This exceeds the total cost $0.061 n^3 m^3/12$. Hence a form
$H$ exists which is nonzero on $Q$ and satisfies the conditions.
The contacts and conditions are invariant under conjugation, so
we may take real coefficients.

Let $C$ be any irreducible curve of $Z$, of degree $d$. On its
normalization the zeros of each $g_i$ have total order $d$.
There are exactly four incident sections at each boundary point
where a distance vanishes. Thus the sum of $a$ over all the
corresponding branches is $n d/4$. If $H$ did not vanish on $C$,
its zeros there would have total order $e d$, less than $m n d/4$.
This proves containment. In affine coordinates $H(1,x,x dot x)$
has degree at most $498 n$ and is not the zero polynomial.

*Consequence.* If even one site occurs in no quadruple with a
candidate direction, all complex solutions of (1) are finite
in number. For fixed sites as above this holds for generic strengths.

#pagebreak()
= A second interpolation on a surface

Take an irreducible surface component $S$ of $Q ∩ {H=0}$, with
projective degree $s$. For now assume $S$ is not itself a rich
mirror. We next bound the cost of prescribing the same orders
on curves inside $S$, including at singular points of $S$.

The surface has one equation of degree $s/2$ on $Q$. For example
the affine cone ring of $Q$ is factorial by the prime element
criterion. The element $h$ is prime since $y dot y$ is irreducible,
and inverting $h$ leaves a Laurent polynomial ring. Thus the
homogeneous height-one prime of $S$ is principal, and the degree
follows by Bézout.

For a contact $z$ on $S$, write $r=r_z$ for its multiplicity and
$f_r$ for the first homogeneous term of its local equation in the
three distance coordinates. Let $R=R_z$ be the sum of the
multiplicities of $f_r$ at the candidate directions, with zero for
a candidate outside its zero set.

For each pair let $E_(i j)=H_i ∩ H_j$. This is a smooth conic,
since the span of the two real site columns is nondegenerate for
$B$. Let $m_(i j)$ be the order of the equation of $S$ along the
conic, zero if it does not contain it. At a contact of four labels
write $M$ for the sum of the six incident orders, and $A$ for the
sum over just those pairs satisfying (3) with the complementary pair.

*Local estimate.*
$
                       R+M-A<=3r . quad (4)
$
In the projective tangent plane let $tau_(i j)$ denote the direction
of $E_(i j)$, given by $v_i=v_j=0$. The multiplicity of $f_r$ there
is at least $m_(i j)$. Indeed in the distance coordinates the conic
is a coordinate line after a linear change, and the local equation
belongs to the indicated power of the ideal of the line.

#pagebreak()
= The three diagonal lines

The three lines on page four connect the three pairs of opposite
vertices $tau_(i j),tau_(k l)$. Each vertex belongs to exactly one
line. Charge each candidate lying on the lines to one containing it.
If no pairing satisfies (3), the possible single direction will
be handled separately.

If some pairing satisfies (3), *all* candidates are covered.
For each line either there are at most three candidates and
neither endpoint is charged, or there are no candidates and both
endpoints are charged. Intersect $f_r$ with the three lines. After
removing their own factors, the sum of charged multiplicities is
at most three times the remaining degree. A removed line itself
contains at most three charged points, counting all charged points
on it, regardless of assignment. This proves (4) in this case.

With no paired partition there is at most one candidate $v$. The
six vertex multiplicities sum to at most $3r$. In fact the four
lines $v_i=0$ each contain three vertices, with each vertex on two
of them. Removing their factors first, the residual contribution
is at most twice the residual degree. Those four lines miss the
candidate. Thus the residual contribution including its multiplicity
is at most three times the residual degree. This proves (4) in
all cases, including an empty candidate set.

== Summing over the contacts

For a fixed pair, the first nonzero transverse coefficient of the
equation of $S$ along $E_(i j)$ consists of sections of degree
$s-2m_(i j)$ on this conic, measured on $PP^1$. Indeed its two
normal variables are the two linear sections cutting out the
conic. Equivalently take the degree $m_(i j)$ piece in the ideal
generated by $g_i,g_j$, whose associated graded ring is polynomial
over the conic because the two equations form a regular sequence.
At each contact on that conic its coefficients vanish to order at
least $r_z-m_(i j)$. Use any nonzero coefficient to obtain
$
                  sum_z (6r_z-M_z)<=binom(n,2) s . quad (5)
$

#pagebreak()
= Allowing a few rich mirrors

We sum only over contacts on $S$. The conic orders satisfy
$
                       sum_(i<j) m_(i j) <= n s/4 .
$
Indeed on any $H_i$ the section by $S$ has degree $s$ and contains
each incident conic with multiplicity at least its order. If
$S=H_i$ there is no curve of interest on this surface, so omit
such components throughout.

A pair in a class of $k$ pairs contributes to $A_z$ at at most
$2(k-1)$ contacts, from pairing with each of the other pairs.
For a class that is not rich this is at most $n/8$. For a rich
class use $2(k-1)<=n$, and note that its conics all lie on the
same mirror. Their orders sum to at most $s/2$ by intersecting
$S$ with that hyperplane. This uses the exclusion of a component
equal to that rich mirror. Consequently whenever there are
at most $n/256$ rich classes, we have
$
               sum_z A_z <= n^2 s(1/32+1/512).
$
Combining (4) and (5) gives
$
          sum_z (3r_z+R_z)<= n^2 s(1/2+1/32+1/512). quad (6)
$

*The role of the weights.* The geometric multiplicities in (5)
pay for most of the constraints even when $S$ contains pair
conics. The missing terms in (4) come only from the exact
reflection classes of the rescaled columns. In particular the
curve theorem applies to arbitrary fixed sites with the stated
exclusions and any strengths breaking those coincidences, allowing
arbitrarily small nonzero differences.

We will need $R<=3r$, immediate from (4). The next interpolation
works with a different cut between low and high Taylor orders
at each contact.

#pagebreak()
= Jet cost on a possibly singular surface

Take $m=10000s$, and at one contact put
$L=floor(m R/(3r/2+R))$. First impose vanishing on $S$ to
ordinary order $L$. This costs at most $r L(L+1)/2$ conditions.
Indeed in degree $j$ the associated graded local ring has dimension
at most $r(j+1)$, by quotienting by the initial form $f_r$.

At each candidate $v$ use the chart
$g=u(v+w)$ with $v_4=1$ and $w_4=0$, writing the four entries
with their one linear relation. In the two coordinates of $w$
the branch has order at least $3a/2$, and $u$ has order $a$.
The strict transform of $S$ has equation
$
           f_(r)(v+w)+u f_(r+1)(v+w)+dots=0 .
$
To ensure order $m a$, set the pulled-back section equal to zero
modulo this equation and the monomials of weight at least $m$,
giving $u$ weight one and each $w$ coordinate weight $3/2$.
The previous vanishing places the pullback in the image of $(u^L)$
in this quotient. At $u$-order $j>=L$ its successive quotient
has dimension at most
$
        dim (CC[[w]] \/ (f_(r)(v+w),(w)^(b_j))) <= r_v b_j ,
$
where $r_v$ is the multiplicity at $v$. This uses the same
initial-form argument in two variables. The constant term of the
strict transform supplies the displayed relation in each successive
quotient. No surjectivity onto the chart jets is needed.

The total cost at this contact is at most
$
 r L(L+1)/2 + R sum_(j=L)^(m-1) b_j
 &<= frac(m^2,2) frac(r R,3r/2+R)+6r m \
 &<= (3r+R) m^2 (1/17.4+0.0002).
$
For the first inequality use
$sum b_j <= (m-L)^2/3+4(m-L)/3$ over this range and round $L$
down from the minimizer of the quadratic part. For the second,
$(3+t)(3/2+t)/t >= 9/2 + 3 sqrt(2)$ for $t>0$.

#pagebreak()
= Finishing the degree estimate

Take $e=2490s n=0.249m n$. Forms of degree $e$ on $S$ have
dimension at least $s(e-s)^2/2$. Indeed the equation on $Q$
has degree $s/2$. Subtract the dimension on $Q$ in degree
$e-s/2$ from that in degree $e$, using the formula on page five.
The total number of conditions by (6) is at most
$
 (1/17.4+0.0002)(1/2+1/32+1/512) s n^2 m^2
 < 0.0308 s n^2 m^2,
$
whereas the available dimension exceeds $0.0309 s n^2 m^2$.
Thus a form nonzero on $S$ satisfies every required condition.

It vanishes on each projected equilibrium curve in $S$, by the
same orders argument as on page five. All such curves together
have degree at most $e s$. The sum of $s$ over the components
of the first surface is at most $498 n$. Therefore the total degree
of the irreducible curves not contained in a rich mirror is at most
$
                       2490 dot 498^2 n^3 .
$
This proves the estimate outside rich mirrors for at most $n/256$ rich classes.
By the reflection estimate starting on page 18 this covers all
sufficiently large $n$. For the bounded exceptions a bound depending
only on $n$ suffices. Use ordinary Bézout on the open set (1),
clearing denominators, then project to $Q$ by adding $x dot x$ as
one more variable before linear projection. The sum of degrees is
bounded, for example, by $2^(n+1)(3n+1)^3$ by successive hypersurface
cuts. Components contained in a cutting hypersurface are kept just
once. Removing the forbidden divisors cannot increase this bound.

== A variant for individual surfaces

The actual numerical input for this last step is (6).
For example, whenever $S$ contains no pair conic, (6) follows
from (4) and (5) alone, even with arbitrarily many rich classes.
The proof only charges paired incidences at conics contained
in $S$.

The proof controls degrees of projected curves without counting
their lifts. Different choices of radical signs can project to the
same curve. Conversely, the irreducible complex closure of a
single physical real arc can have large degree, as in the final
example.

#pagebreak()
= A mirror with unpaired sites

Take one of the rich mirrors $S=Q ∩ U^perp$, where $U$ is the
direction of the class and orthogonality is for $B$. This is a smooth
quadric surface. Now pair two labels whenever their *rays* through
$Q_i,Q_j$ are exchanged by the reflection. Thus we allow further
pairs irrespective of strength ratios. Call the other labels
single, including all fixed rays, and let $u$ be their number.

The sections $g_i,g_j$ are proportional on this surface exactly
for a geometric pair, with positive proportionality. Indeed this
means $U$ belongs to the plane of their two null vectors. The
reflection preserves that plane and exchanges its two null lines.
Conversely the exchange gives the linear dependence. Positivity
also follows from positive squared distances on the real mirror.
The sections of any two singles meet at most twice on $S$, by
cutting the smooth conic $E_(i j)$ with the mirror hyperplane.

A four-site contact in $S$ involving singles has $k=2$ or $4$
singles, since pairs always occur together. There is at most *one*
candidate direction tangent to $S$ there. To see this, the two
conjugate contact vectors span the common orthogonal two-space
of the four site columns. The real vector $U$ is orthogonal to
both, hence a real linear combination of the four columns.
Thus the tangent line of $S$ in distance coordinates has a real
linear equation. A nonreal candidate has its conjugate on this
line. The two belong to the same cancelling partition on page
four, so the line would be the diagonal of that partition.
This would put $U$ in the span of each of the two pairs, giving
two geometric pairs. The real candidate is unique if it exists.

Assume $u>0$. Over all these contacts
$
                   sum_z binom(k_z,2)<=2 binom(u,2).
$
We interpolate only at them. At each use the local cost on page
nine with $r=1$, $R<=1$ and with $m$ replaced by $k_z m$,
where $m=10000$. The local argument did not require a particular
value of $m$ before its last numerical estimate.

#pagebreak()
= Only complete cancellation can remain

The total number of conditions is at most
$
    sum_z ((k_z m)^2/5+6k_z m) <= (4/5+12/m)u^2 m^2 ,
$
since $k^2<=4 binom(k,2)$ and $k<=2 binom(k,2)$ for $k>=2$.
Sections of degree $e=0.95u m$ on $S$ have dimension $(e+1)^2$.
A nonzero one therefore meets the conditions.

On any projected curve of degree $d$ in $S$, the singles contribute
$u d$ zeros of their distance sections, with multiplicity.
The prescribed orders sum to at least $m u d>e d$.
Hence the section contains all these curves. Their total degree
is at most $2e$. Even summing over $O(n)$ mirrors, by disjointness
of the classes of pairs, this costs only $O(n^2)$.

== When every label is paired

Suppose $u=0$ and a projected curve lies in $S$. Pass to an
irreducible lift of that curve. For each geometric pair $i,j$,
$s_(i j)=r_j/r_i$ is constant there because its square is constant.
The potential restricted to the mirror on this local sheet uses
one term
$
                    (q_i + q_j/s_(i j))/r_i
$
per pair. Its tangential differential vanishes on the curve
by (1). At a contact involving this pair there is exactly one
other pair. Their two distance sections give independent local
coordinates on $S$. Indeed the four sections are coordinates
subject to their one linear relation on $Q$, and on $S$ the
two pairwise proportionalities leave two independent coordinates.
Thus the two leading singular differential terms cannot cancel.
In the coordinate $g_i$, the corresponding coefficient is
$-(q_i+q_j/s_(i j))/(2r_i^3)$ plus a bounded remainder.
It follows that $q_i+q_j/s_(i j)=0$.

Every pair meets some contact. This proves cancellation throughout,
and forces all pairs into the same original weighted class.
On physical arcs $s_(i j)>0$. This proves the asserted exception
for the degree theorem.

#pagebreak()
= Births under one strength perturbation

Fix an index $i$ and add $t$ to $q_i$. Work near a physical
equilibrium on a real arc with $rank D F=2$. Here and below this
means the point is nonisolated in the physical locus. Use the
potential
$
                V_t = sum_j q_j D_j^(-1/2) + t D_i^(-1/2)
$
with the local holomorphic branches positive at the real point.
Choose linear coordinates $(u,w)$ with $u$ scalar and $w$ a pair
such that the Hessian block in $w$ is invertible. This is possible
by real symmetry. The equations $partial_w V_t=0$ give a unique
analytic graph $w=w(u,t)$ nearby. At $t=0$ the remaining equation
holds identically on this graph by the identity theorem. In
particular the graph selects one smooth complex branch of a
projected equilibrium curve.

The reduced potential $V_(t)(u,w(u,t))$ has $u$ derivative divisible
by $t$. At $t=0$ the quotient is
$
                 frac(d,d u) D_(i)(u,w(u,0))^(-1/2), quad (7)
$
since the transverse gradient is zero. The rational function
$g_i/h$ on *every* projected curve is nonconstant. Indeed $g_i$
has a zero on the curve, and all its zeros there are finite
contacts, while generically it is nonzero. Thus (7) is not
identically zero. At a point where its order is $b$, at most $b$
roots remain in a sufficiently small neighborhood for small
$t != 0$, by Rouché on a small circle.

On a degree $d$ projective curve the map $g_i/h$ has degree $d$
on the normalization, with no base point. At a physical root (7)
has order equal to the ramification order. The sum is at most
$2g-2+2d<=d(d-1)$ by Riemann–Hurwitz and the plane genus bound
after generic projection. Summing over the curves of polynomial
total degree proves the $O(n^6)$ term.

#pagebreak()
= Using fewer radicals on a mirror

Take a completely cancelling class with $k=n/2$ pairs. The mirror on the affine chart
is a plane or a sphere, smooth at real points. Along it each pair
of squared distances is in a fixed positive ratio. In (1) and
the formula
$
   J=D F=sum_j q_j (I/r_j^3-3(x-p_j)(x-p_j)^top/r_j^5)
$
use just one radical per pair on the positive sheet, leaving
$N=n-k$ radicals. Here $J$ is the *ambient* derivative evaluated
on the mirror. Write these new variables as $s_l$. Use the
mirror equation and the $N$ equations $s_l^2=D_l$ for the chosen
representatives and singletons.

On the rank-two arcs lying in the mirror, a nonzero column of
$adj(J)$ is tangent. The vanishing order in (7) equals that of
$
                w dot adj(J)(x-p_i)
$
for a suitable constant $w$. Indeed $adj(J)$ is symmetric of rank
one with image the tangent line. Locally it is a nonvanishing
analytic scalar times the tangent vector times its transpose.
Also some scalar equation $v dot F=0$ cuts out the arc smoothly
on the mirror, since the restriction of $J$ to a two-plane has
rank at least one.

For any finite selection of these ramification points choose $v,w$
working at all, avoiding finitely many proper linear subspaces.
Clear the two displayed tests by powers three and ten respectively
of $product_l s_l$. Their total degrees are at most $3N+1$ and
$10N+1$. Locally the radical equations define a smooth graph,
and the scalar field equation cuts a smooth curve on it inside
the mirror. Thus each selected point is isolated in the resulting
square system and its local multiplicity equals the order in (7).
Bézout bounds the sum by
$
                2^(N+1) (3N+1)(10N+1).
$
Sum over $O(n)$ such classes and use $N=n/2$. Finally the possible
ramification points are finite. Use their local Rouché bounds
once each and cover the rest of the compact set by finitely many
neighborhoods where the reduced equation has no zero for small
nonzero $t$. This proves the splitting theorem.

#pagebreak()
= Moving one site

The same estimate holds when a single site $p_i$ moves with
initial velocity $v$ in a real analytic perturbation, for every
$v$ outside finitely many proper linear subspaces. Take the
subspaces where $v dot (x-p_i)$ vanishes identically on one
of the projected curves. No exclusions on the higher derivatives
of the motion are needed.

Indeed the first variation of the potential on the old curve is
$
             q_i v dot (x-p_i) D_i^(-3/2) .
$
It replaces $D_i^(-1/2)$ inside the derivative in (7).
Its square is the rational function
$
         q_i^2 h (v dot (y-h p_i))^2 / g_i^3
$
on the normalization. This is nonconstant, since it vanishes at
infinity where $g_i!=0$ and it is not identically zero by the
choice of direction. Its degree is at most $3d$. At every physical
point the order of the derivative of the first variation is at
most the order of the derivative of this square. Riemann–Hurwitz
again gives $O(d^2)$ per curve.

For a fully paired mirror use the same local Bézout argument on
page 14. With $w$ as there, replace the derivative test by
$
     w dot adj(J) (D_i v-3(v dot (x-p_i))(x-p_i)).
$
The omitted scalar $q_i D_i^(-5/2)$ never vanishes locally.
The second cleared degree increases by at most one.
This proves the same bound, including the polynomial version
when there is no complete cancellation.

*Scope.* These estimates use a fixed limiting array and a compact
subset of its nonisolated rank-two locus. They concern every
sufficiently small perturbation of the indicated type. They do
not control the neighborhood size, the threshold of applicability,
isolated zeros of the limiting array, or births near points where
the entire derivative vanishes. An estimate on arbitrary arrays
would require further input.

#pagebreak()
= Exponential degree on a reflection plane

For every $m>=3$ one can take $2m$ sites satisfying the exclusions
on page one so that even one smooth physical equilibrium arc has
irreducible affine plane closure of degree
$
                        3(m-1)2^(m-1) .
$
In particular the degree of its projective curve on $Q$ is at
least this large. This concerns the algebraic complexity of an
arc and does not assert a large number of isolated roots.

Use generic pairs $(a_j,plus.minus b_j)$, where $a_j in RR^2$
and $b_j>0$, with opposite real strengths. No three sites are
collinear and no five are concyclic. Indeed any three involve
at least one freely varying singleton, and the same holds for five.
Fixing the other sites first shows that each forbidden incidence
is a proper condition. On the reflection plane the only equation is
$
   sum_j c_j/r_j^3=0, quad r_j^2=D_j=norm(x-a_j)^2+b_j^2, quad (8)
$
with arbitrary nonzero real $c_j$ after absorbing the height
and a factor of two. Here $x$ is planar and squares are bilinear
after complexification.

Let $X$ be the surface over the complement of $product D_j=0$
obtained by adjoining all these roots. It is smooth and irreducible.
The quadratics are distinct irreducible polynomials, so orders at
their divisors give independent square classes. The distance
extension is therefore a field of degree $2^m$ at the generic
point, and the defining algebra is free over the open plane.
The map
$
             X -> PP^(m-1), quad (x,r) mapsto [r_j^(-3)]_j
$
has image of dimension two. Indeed the ratios $D_1/D_2,D_1/D_3$
are algebraically independent for generic sites. For example at
$x=a_1$ their gradients are independent when $a_1,a_2,a_3$ are
noncollinear. Taking powers preserves the dimension.

#pagebreak()
= Irreducibility and the physical arc

Work over a countable algebraically closed subfield of $CC$
containing the site data. Choose the real $c_j$ algebraically
independent over it. The section (8) on $X$ is geometrically
irreducible by Bertini for a morphism. Here is the precise generic
argument. Solve for $c_1$ on the incidence with $X$. Its function
field is $K(c_2,...,c_m)$ for $K$ the function field of $X$.
Apply #link(bertini)[Stacks Project, Lemma 37.32.1] to
$g_j=-(r_1/r_j)^3$ for $j>=2$. Over the field of the free
coefficients, $sum_(j>=2) c_j g_j$ and $g_2$ are algebraically
independent since $g_2,g_3$ are. For example the wedge of their
differentials has nonzero coefficient at $c_3$. Thus the incidence
field is geometrically irreducible over the field of all
coefficients. The generic fiber is integral by localization and
remains integral after extension to $CC$ in characteristic zero.

Clear denominators and form
$
     product_(epsilon_1=1) (sum_j epsilon_j c_j product_(l!=j) r_l^3)
$
over all signs with first sign fixed. This is invariant under each
radical flip and is a polynomial in $x$. Its degree is the claimed
one, since at infinity the leading coefficients involve only
nonzero signed sums of the $c_j$. No $D_j$ divides it, as only
one summand survives generically there. Off the divisors its
zero set is the projection of (8), hence irreducible.

The coefficients can also be chosen so that (8) vanishes on a
smooth real arc of the positive sheet. Two nonproportional terms
give a simple crossing with opposite coefficients, which persists
on an open set of coefficients. At the generic point of (8) no
other sign factor vanishes, since after solving for $c_1$ each
other relation remains nonzero. Thus on the arc we can avoid
those finitely many intersections. The product then has a simple
zero and is irreducible up to a scalar. On the arc the spatial
Hessian has rank two by reflection and the nonzero planar
derivative of the normal field.

#pagebreak()
= How many mirrors can be rich?

Put $Y={Q_i:1<=i<=n}$ and let $G$ be the real orthogonal group of
$B$, acting on the five-dimensional space. For $0<alpha<1$ call
a group element popular if $abs(Y ∩ g Y)>=alpha n$. We count the
reflections that *move* at least $alpha n$ members of $Y$ to others.
Taking $alpha=1/8$ covers the rich classes.

*Claim.* For fixed $alpha$ and any $epsilon>0$ the number of these
reflections is $O_(alpha,epsilon)(n^epsilon)$. We use the iteration
behind #link(murphy)[Murphy, Group Action Combinatorics, Theorem 24],
including the logarithmic losses below for clarity.

For every fixed $delta>0$ the number of group elements popular at
level $delta$ is $O_(delta)(n^4)$ once $n$ is sufficiently large.
Indeed any three columns are independent. Their span contains at
most four columns, by the circle test on page four. Thus any set
of $delta n$ or more matched columns has at least $c_delta n^4$
ordered independent quadruples. Each such quadruple spans a
nondegenerate subspace, since a pair of columns already spans a
plane containing the unique positive direction in the signature.
Given a quadruple and its image, there are at most two choices for
the isometry. Counting the pairs of quadruples proves the assertion.

The second fact we need, proved on pages 20–21, is that any left
coset of a group of nilpotency class at most four contains at most
$O_(alpha)(1)$ of the reflections being counted. We allow subgroups
of $op("GL")_5(CC)$ here. The pair products themselves will be real
isometries.

Fix a large integer $J$, independent of $n$. Let $A_0$ be the set
of reflections in the claim and assume it is nonempty. Starting at
$alpha_0=alpha$, put $alpha_(j+1)=alpha_j^2/2$. Construct successive
finite nonempty $A_j$ of elements popular at level $alpha_j$,
up to $j=J$. All estimates below are for sufficiently large $n$
depending on $alpha,J$.

#pagebreak()
= Passing to a nilpotent coset

Given $A_j$ of size $N$, Cauchy–Schwarz applied to the sets
$Y ∩ a Y$ shows that at least $alpha_(j+1) N^2$ ordered pairs
$a,b in A_j$ have $abs(Y ∩ a Y ∩ b Y)>=alpha_(j+1)n$.
Their quotients $a^(-1)b$ are popular at the next level.
Group the quotients by their multiplicities in these pairs, in
dyadic ranges. Retain a range accounting for at least
$c N^2/(log n)$ pairs, possible since $N<=C n^4$.
Take $A_(j+1)$ to be the distinct retained quotients. Here $c,C$
can depend on $alpha,J$.

A fraction $rho$ of $A_(j+1)$ in a left coset of a subgroup gives
a fraction at least $c rho/(2 log n)$ of $A_j$ in a left coset
of the same subgroup. Indeed use the comparable multiplicities and
fix the first factor $a$ by averaging.

Some step has $abs(A_(j+1))<=C n^(4/J) abs(A_j)$ by telescoping.
Use $K=C' n^(4/J) log n$ with a sufficiently large constant. The
retained pairs from $A_j^(-1) times A_j$ have density at least
$1/K$ and at most $K N$ products. By
#link(tao)[Tao, Product set estimates for non-commutative groups,
Theorem 5.4, (ii) to (iv)], used with the discrete group and
counting measure, a translate of a $K^(O(1))$-approximate group
contains a fraction at least $K^(-O(1))$ of $A_j$. A right
translate works equally by conjugating the approximate group.

By #link(bgt)[Breuillard, Green and Tao, Approximate subgroups of
linear groups, Theorem 2.5], this approximate group is covered by
$K^(O(1))$ cosets of a nilpotent subgroup of class at most four.
Here the field has characteristic zero and the matrix size is five.
The powers of $K$ are absolute. Pass one such coset back through
the previous steps. The coset bound then implies
$
           abs(A_0) <= C_(alpha,J) n^(C_0/J) (log n)^(J+C_0)
$
with absolute $C_0$. Taking $J$ sufficiently large proves the claim.

#pagebreak()
= Reflections in a nilpotent coset

Normalize each reflection normal $u$ by $B(u,u)=-1$, possible
since it is proportional to a difference of two matched columns.
Write $T_u$ for its reflection. If the normals lie in a subspace
of dimension at most two, each $Q_i$ has at most three possible
distinct images among the other labels. Indeed these images lie
in the span of that subspace and $Q_i$. The image determines the
normal line. Counting the moved labels gives at most $3/alpha$
reflections.

Otherwise take any pair of distinct normals and a third making an
independent triple $u,v,w$. Because reflections are involutions,
$X=T_u T_v$ and $Y'=T_w T_v$ lie in the given nilpotent subgroup.
They preserve the three-space $W$ spanned by the normals. We
show that their orders are at most 16.

*Nondegenerate case.* On $W$ work over $CC$. The two restrictions
have determinant one and generate a nilpotent group of class at
most four. The images of $X-I$ and $Y'-I$ are the distinct planes
spanned by the respective pairs. Indeed the two reflection
functionals are independent, and both operators fix $W^perp$
pointwise in the ambient space.

Any nonidentity central element in this group must be an
involution. Otherwise, if it has three distinct eigenvalues,
all commuting elements of the special orthogonal group fix
its eigenline for one pointwise. Indeed they preserve the two
other lines with reciprocal eigenvalues. This would give the
same image plane for both differences. The only other
noninvolutory possibility is a nonidentity unipotent. Its
logarithm is nonzero skew for the form and has rank two.
Hence the unipotent has a single Jordan block. Its commuting
operators are polynomials in that block, so again both differences
of rank two have the same image. These cases exhaust the options.
In particular the spectrum $1,-1,-1$ gives an involution since
the determinant-one orthogonal group on the nondegenerate
two-dimensional generalized minus space is diagonal in a null
basis.

#pagebreak()
= The remaining reflection cases

A nontrivial nilpotent group has nontrivial center. A central
involution splits $W$ into a line and a nondegenerate plane.
The group acts faithfully on the plane, since the action on the
line is fixed by the determinant. The plane group consists of
rotations, diagonal in a null basis, and involutions interchanging
the two null lines. If there is no interchange, the two image
planes coincide. Otherwise an interchange inverts each rotation.
Iterating its commutator with a rotation four times gives the
rotation to power $16$ or $-16$, and gives the identity by
nilpotency. This proves the required order bound.

*Degenerate case.* The radical $L$ of the real $W$ is a line,
fixed pointwise. The quotient is negative definite of dimension
two. The two products act there by rotations, at least one of
them nonidentity since the normals span $W$. Say it is $X$,
interchanging $u,w$ if needed. The commutator on $W$ is of the
form $I+D$, with $D$ a map from $W/L$ into $L$. Commutation with
$X$ replaces $D$ by $D(overline(X)^(-1)-I)$ where $overline(X)$
acts on the quotient. The latter difference is invertible there,
so nilpotency forces $D=0$.

Thus $Y'$ preserves the image of $X-I$ on $W$, the complement
of $L$ spanned by $u,v$. It fixes $L$ pointwise. If $w,v$ are
independent modulo $L$, the image of $Y'-I$ is the different
plane spanned by $w,v$, impossible. If they are dependent modulo
$L$, $Y'$ must be the identity on $W$ by the preserved splitting.
But the two reflections there are distinct, since their minus
lines differ. This excludes degeneracy.

Finally the ambient trace of $T_u T_v$ is $1+4B(u,v)^2$.
Bounded orders leave an absolute finite list of possible pairings.
Pairing with a basis selected from the normals separates them.
Otherwise two normals have pairing $-1$ with each other, so the
product has trace five and finite order, hence is the identity.
This bounds their number and completes the proof.
