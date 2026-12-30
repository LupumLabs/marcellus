#set document(title: "Angular area on a complex curve in one packet")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pc = link("maxwell-packet-curves.typ")[packet curve estimate]
#let arg = math.op("arg")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let ii = math.upright("i")
#let DD = math.bb("D")
#let TT = math.bb("T")

= Angular area without a depth range

Take a single equation in two complex variables
given by a sum of products of radicals. Select one
half-plane for each root. On the resulting curve
take two rational functions $U,V$. We bound
$
                  integral abs(dif arg U and dif arg V)
$
by a polynomial in the sizes and degrees of the
data. All arguments are taken locally. The integrand
is an absolute density, so overlapping images with
opposite orientations both count.

On a complex curve one gets the same integral
using $log abs(U)$ and $log abs(V)$. Thus the
estimate controls area in the whole logarithmic
plane, counted with multiplicity. Individual
Dirichlet integrals for the two logarithms can
both be infinite. Using Cauchy–Schwarz together
with valence bounds on individual levels would
usually cost the widths of the logarithmic ranges.
We impose no such bounds.

== Two parts of the proof

+ Where the roots and the other branches are
  available on full tori, we use the convex torus
  average of the logarithm, the Ronkin function.
  We give the needed Hessian argument directly.
+ Near the remaining straight strips we use a
  product of an arbitrarily long annulus and a
  disk. Valence bounds give concentration of circle
  means on the disk. A zero creates a jump in
  radial slope and forces concentration to fail
  unless it is near a short list of levels.

We use the #pc for both parts. These are
deterministic estimates on paper.

#pagebreak()
= The estimate

Let $Y$ be an irreducible complex affine algebraic
surface of degree $E$, in any affine space. On it take
rational functions
$
                    Q_1,...,Q_n, quad h_1,...,h_M, quad U,V
$
with numerator and denominator degrees at most
$b$ in the ambient coordinates. Take $b,n,M>=1$.
Use the smooth part of $Y$ off all denominators
and off zeros of $U,V$ and all $Q_i$. For fixed unit
complex numbers $alpha_i$ use the open packet
$
        r_i^2=Q_i, quad Re(alpha_i r_i)>0,         F=sum_(j=1)^M h_j product_(i=1)^n r_i^(gamma_(j i)),
                quad gamma_(j i) in {0,1}.
$
The roots are unique and holomorphic where this
test succeeds. Work on this open set.

Let $S$ be the smooth part of the reduced zero
curve of $F$, omitting open components on which
$F$ vanishes identically. In integrals count each
branch with the order of vanishing of $F$ along it.
Omitting singular points does not affect integration
on the normalized branches.

*Theorem.* With an absolute constant $C$ and
$B=2+n+M+b+E$,
$
       integral_S abs(dif arg U and dif arg V)<=B^C .            quad (1)
$
The estimate is independent of all coefficients.
The complex structure on a curve rotates the
differentials of log modulus to those of argument
by the same right angle. In particular their two
exterior products coincide. The mixed product with
only one argument replaced by log modulus need
not have finite integral. On the punctured line
even $U=V=z$ gives infinite mixed area.

#pagebreak()
= Conventions and use of valence

In the proof, *polynomial* means bounded by $B^C$
with absolute $C$ which can increase at each use.
We only iterate estimates a fixed number of times.
For a holomorphic function $f$ on a curve put
$
     abs(dif f)^2=frac(ii,2) dif f and overline(dif f),
$
the area form pulled back from its plane. For a
map on a complex curve we use valence bounds for
isolated preimages, including multiplicity. A
constant branch has zero area. For instance if
the valence of $f$ is at most $K$, then
$
  integral_(a<log abs(f)<b') abs(dif log f)^2<=2pi K(b'-a).
                                                               quad (2)
$
Indeed apply the area formula with density
$abs(w)^(-2)$ on that annulus.

If the curve is the zero set of one holomorphic
function on a product and $f$ a coordinate, we
can use the number of zeros of the function on
the other coordinate slice. Where the projection
from the reduced zero curve is regular, each
intersection order on the slice is exactly the
order of the component. Exceptional constant
branches have zero projected area. These assertions
follow in local holomorphic coordinates by factoring
out the power of a defining function for the smooth
branch. One can omit the discrete singular points
and use change of variables on countably many
injective patches.

We first give two estimates for a single holomorphic
function on a product. The required uniform winding
and valence bounds for such functions will be
checked later.

#pagebreak()
= Full tori

Let $D subset RR^2$ be open and convex, possibly
unbounded. Use the domain
$
       (z,w) in (CC^*)^2, quad (log abs(z), log abs(w)) in D.
$
Let $f$ be holomorphic there, not identically zero.
Suppose each coordinate winding of $f$ around a
circle, with the other coordinate fixed, has absolute
value at most $K$ for almost every circle where it
is defined. Here one integrates over the logarithmic
radius and the other complex coordinate. Then,
on the zero curve with its orders,
$
    integral_(f=0) abs(dif arg z and dif arg w)<=16pi^2 K^2 .   quad (3)
$

Use logarithmic coordinates $Z=x+ii theta$,
$W=y+ii phi$ with angles modulo $2pi$, and write
$
 N(x,y)=frac(1,(2pi)^2)
      integral_(TT^2) log abs(f(e^Z,e^W)) dif theta dif phi .
$
We may at first use this locally integrable
function as a distribution. For a real direction
$v=(a,b')$, add the second derivative in the
corresponding angular direction to the second
derivative in the real direction. The angular
term averages to zero by periodicity. The sum is
a complex line Laplacian of the logarithm, hence
a positive measure by subharmonicity. This gives
convexity of $N$, with the usual convex representative.
For instance local smoothings have positive
semidefinite Hessians and converge locally in
integral to $N$, giving a convex limit on the
interior.

#pagebreak()
= The gradient and the Hessian

Call $(x,y)$ regular if the torus avoids singular
points of the reduced curve and all its intersections
with the curve are transverse. Almost every value
is regular by Sard's theorem for the logarithmic
projection and discreteness of the singular set.
At such a value there are finitely many preimages
by compactness, and in a neighborhood just the
corresponding smooth branches. The gradient of
$N$ has both entries bounded in absolute value by
$K$ at almost every regular value.

Indeed $partial_x log abs(f)$ equals the derivative
of the argument in $theta$ away from the zeros.
Near a regular torus a local factorization at
a zero is a unit times a power of one smooth
defining function. The first derivatives of the
logarithm are locally integrable weak derivatives
there, with at most an inverse transverse distance
singularity. Hence the first entry of the gradient
is the average over $phi$ of the circle winding
in $theta$, by Fubini. The other entry is similar.

For a regular preimage we may use a graph
$W=h(Z)$ with $h'=p+ii q$ and $q!=0$. In fact
both complex coordinate projections are submersions
and $q!=0$ is just real rank two of the logarithmic
projection. If the branch has order $m$, its
contribution to the directional second derivative
of $N$ is
$
                  frac(m,2pi) frac(abs(b'-a h')^2,abs(q)).
                                                               quad (4)
$
Away from the zero set there is no contribution,
by pluriharmonicity.

#pagebreak()
= Area from convexity

To verify (4), apply the line Laplacian of page
four to $m log abs(W-h(Z))$. It gives
$
 2pi m abs(b'-a h')^2 delta_0 (W-h(Z)),
$
using the planar point mass in the variable
$W-h(Z)$. This follows from $Delta log abs(w)=
2pi delta_0$ by a holomorphic coordinate change,
or by smoothing that one logarithm before the
chain rule. The real Jacobian in $(theta,phi)$
of $W-h(Z)$ has absolute determinant $abs(q)$.
Angular integration gives (4). The density is
smooth near each regular value, so $N$ is smooth
there as well. In particular the gradient bound
holds throughout this open set.

Each quadratic form in (4) has matrix
$
           frac(m,2pi abs(q))
                mat(p^2+q^2,-p; -p,1) .
$
Its determinant is $m^2/(2pi)^2$. For positive
definite two by two matrices the square root of
the determinant is superadditive, as one sees by
reducing one matrix to the identity and using the
arithmetic-geometric mean for the two eigenvalues
of the other. Thus at a regular value with total
multiplicity $l>0$,
$
                     det nabla^2 N>=frac(l^2,4 pi^2).
$
The gradient is injective on these values. Equal
gradients of a convex function force affinity on
the joining segment, impossible with a positive
definite Hessian at an endpoint. Its image lies in
$[-K,K]^2$. Change of variables bounds the integral
of $l$ by $4pi^2$ times the area of this square.
The area formula for the logarithmic projection
now proves (3), also on unbounded $D$.

#pagebreak()
= A long annulus and a disk

Let $I$ be any open real interval, bounded or
unbounded, and use the domain
$
             log abs(z) in I, quad w in DD={abs(w)<1} .
$
Let $f$ be holomorphic there and a little beyond
the closed disk in $w$, not identically zero.
Suppose each nonconstant one-coordinate slice
has valence at most $K>=1$ for every value.
Then on the zero curve, counted as on page three,
$
         integral_(f=0) abs(dif arg z and dif Re w)
          + integral_(f=0) abs(dif arg z and dif Im w)
                            <= C K^3 .                         quad (5)
$
The estimate holds as well with just one term on
the left and any real function of $w$ with gradient
norm at most one in place of the real or imaginary
part. In particular if $w'=w_0+rho w$ with
$abs(w')>=1/2$, the estimate for $dif arg w'$
in the second slot is $C rho K^3$.

For the proof, almost every $w$ gives a function
of $z$ not identically zero. Its circle mean
$
    h_(w)(t)=frac(1,2pi) integral_0^(2pi)
                log abs(f(e^(t+ii theta),w)) dif theta
$
is convex in $t in I$, with integer slopes off
the logarithmic radii of its zeros. Its second
derivative is the sum of the point masses at those
radii with the orders of the zeros. This is Jensen's
formula on an annulus, or follows by averaging the
planar Laplacian of the logarithm as on page four.
The total mass is at most $K$, also if the slice
is a nonzero constant.

#pagebreak()
= Concentration on the disk

Use normalized area $mu$ on $DD$. If $g$ is
holomorphic and nonconstant on the disk with
valence at most $K$, set $u=log abs(g)$.
For its mean $overline(u)$ we claim
$
   integral_DD exp(c abs(u-overline(u))/K) dif mu <= C               quad (6)
$
with absolute $c>0,C$. A nonzero constant satisfies
the same inequality. We give the estimate since
we need independence from the minimum value of
a slice.

Use a median $m$ of $u$. By (2), each unit strip
in $u$ has Dirichlet integral at most $2pi K$.
For each integer $l>=0$ take the truncation
$
             v=min(1,max(0,u-m-l)), quad A_l=mu{u>m+l}.
$
The Sobolev–Poincaré inequality on the planar disk
gives $norm(v)_2<=C norm(nabla v)_1$ since $v$
vanishes on at least half the disk. Equivalently
use the relative isoperimetric inequality for its
superlevel sets, integrate the square roots of their areas by
coarea and apply the integral triangle inequality
in $L^2$. The truncation has weak gradient supported
on its transition strip. Cauchy–Schwarz and the
Dirichlet bound give
$
                A_(l+1)<=C K(A_l-A_(l+1)).
$
The same proof works with $-u$. Thus the tails
about $m$ are at most $C exp(-c l/K)$. This gives
integrability, $abs(overline(u)-m)<=C K$, and (6) with
a possibly smaller absolute $c$.

#pagebreak()
= Concentration of circle means

Put
$
                    H(t)=integral_DD h_(w)(t) dif mu(w).
$
For every $t in I$, (6) and Jensen's inequality
for the exponential give
$
         mu{abs(h_(w)(t)-H(t))>R}<= C exp(-c R/K).            quad (7)
$
Indeed apply (6) to the slices $f(z,dot)$ and
average over the circle of radius $e^t$. The
slices identically zero are exceptional, since
they occur only at a discrete set of $z$.

Here all log integrals at fixed $t$ exist. For an
explicit justification, there are only finitely
many $w$ in the closed disk for which $f(dot,w)$
vanishes identically, by compactness and the
identity theorem. Remove the corresponding common
powers of $w-w_*$, whose logarithms are integrable.
Use the maximal orders of these factors so that
every remaining slice is nontrivial. Near any one $w$, enclose its
finitely many zeros on the circle in disjoint small
disks with boundaries off the zeros. On slightly
smaller disks for nearby $w$ factor out the zeros
with multiplicity by one-variable factorization.
The remaining factors and their reciprocals are
uniformly bounded by the boundary bounds and the
maximum principle. The integral over a fixed circle
of the absolute logarithm of the distance to a
point stays bounded as the point approaches the
circle. Compactness gives the required integrability.

The function $H$ is convex with total second
derivative mass at most $K$ by the same bound on
each $h_w$, using averaging of positive measures.

#pagebreak()
= Few occupied strips

For each integer $j$ with $[j,j+1)$ meeting $I$
let $P_j$ be the fraction of the disk where
$f(dot,w)$ has a zero of logarithmic radius in
this strip. These are measurable projections, for
example by exhaustion with compact sets. We claim
$
                         sum_j sqrt(P_j)<= C K^2 .             quad (8)
$
Fix $R>=1$ and let $t=j+1/2$. Exclude indices
for which $[t-2R,t+2R]$ is not inside $I$, and
also those for which the $H''$ mass of that
interval is at least $1/4$. The number excluded
is at most $C K R$ by the total mass and the
overlap of the intervals.

For any other index the second difference
$
             H(t-2R)+H(t+2R)-2H(t)
$
is at most $R/2$, by integrating the triangular
kernel of height $2R$ against $H''$. But when
there is a zero in the unit strip, the second
difference for $h_w$ is at least $2R-1/2$ by
the unit jump or larger there. Thus at one of
the three radii $abs(h_w-H)>=R/4$. Applying (7)
at these radii gives
$
                     P_j<= C exp(-c R/K)
$
outside the excluded indices, changing constants.

For clarity take $R=l K$ for integers $l>=1$.
Outside a list of at most $C l K^2$ indices we
have $sqrt(P_j)<=C exp(-c l)$. Summing the
resulting geometric tail, with $P_j<=1$ on the
first list, proves (8).

#pagebreak()
= Integrating on the cylinder

For a function of $w$ of gradient norm at most
one, the absolute product in (5) on any piece
$S'$ of the zero curve is bounded in integral by
$
      (integral_(S') abs(dif log z)^2)^(1/2)
      (integral_(S') abs(dif w)^2)^(1/2).
$
This follows in any conformal parameter by the
ordinary area estimate on two covectors and
Cauchy–Schwarz. Multiplicity is used in both
integrals.

For the part in the unit strip numbered $j$ the
first integral is at most $2pi K$ by valence over
$z$. The second is at most $pi K P_j$ by valence
over $w$ and the definition of the occupied set.
In particular a component on which either map
is constant needs no special estimate. Summing
over the strips by (8) proves (5).

== Why a disk is used

A circle of fixed radius in $w$ need not have
a good angular variation bound from this proof.
The disk lets us use the Dirichlet integral on
each unit strip of the *value* of the logarithm.
In the other coordinate we used circles of every
radius in an annulus of the *variable*, to force
a jump of at least one at a zero. A short annulus could
instead be estimated directly using (2). The
summability in (8) is what permits arbitrarily
long ones.

We turn to the algebraic and packet conditions
that let us use these two estimates. In particular,
both estimates concerned a single continued
function on each of their domains, with no
internal cuts.

#pagebreak()
= Reductions on the surface

Assume the open set of page two is nonempty.
We may first suppose $(U,V)$ dominant onto the
plane. Indeed adding small multiples of two
affine linear functions makes the differentials
independent at a fixed smooth point for generic
small parameters. This increases degrees by at
most one. On the original $S$ the two differentials
of argument converge pointwise wherever the
original tests are defined. One may use Fatou's
lemma there with the integrand extended by zero
wherever a perturbed test is undefined. The
packet and the equation have not changed.

For a dominant map we may delete any fixed proper
algebraic subset of $Y$ chosen in the construction
below, provided we first take a generic small
constant shift $F-c$. This adds at most one term.
Indeed the subset has only finitely many curve
components, and above their open parts the algebraic
choices of roots form a finite cover. A generic $c$
avoids constant values on all its components. Thus
the shifted curve loses at most a discrete subset
when we delete the exceptional set.

The uniform bound then passes to the original $S$
with its orders. Locally at a smooth point of the
reduced curve where the order is $m$ we can take a
coordinate $t$ with $F=t^m$, by absorbing a local
root of the unit. The $m$ nearby slices of $F=c$
converge smoothly. Hence the desired inequality
holds on any finite union of disjoint compact
subsets in such charts, using disjoint neighborhoods
and taking $c$ to zero. Exhaustion and inner
regularity give the integral. Open components
with identically zero equation are omitted, as
in the statement.

#pagebreak()
= An algebraic cover of the plane

Use coordinates $(u,v)=(U,V)$ in the target.
The function field of $Y$ has finite degree
$d<=E b^2$ over $CC(u,v)$ by slicing with two
generic levels and Bézout. A generic linear
coordinate $l$ in the original affine space
generates this extension, by separability or by
separating the finitely many points of a generic
fiber. Write
$
                            H(u,v,l)=0
$
for the irreducible polynomial relation. Thus
$Y$ is birational to this hypersurface. For each
nonzero $P$ among the $Q_i,h_j$ use also an
irreducible relation
$
                           H_(P)(u,v,P)=0 .
$
All these polynomials have degrees at most
$E(b+1)^3$. Indeed the simultaneous graph of
$U,V$ and one further function is a component of
the intersection obtained by clearing these three
denominators on the product of $Y$ with affine
three-space. Bézout gives this bound for its degree.
Linear projection does not increase the degree of
the image. Here one can slice the image generically
and lift the intersections since the map to the
image is generically finite.

In $(CC^*)^2$ exclude the zeros of a nonzero
polynomial $T$ consisting of the product of the
leading coefficients and discriminants of the
relations in their last variable, and the constant
terms in that variable of all the $H_P$. These
constant terms are nonzero polynomials since
$P$ is nonzero. The degree of $T$ is polynomial
by the determinant formula for resultants.
Above the complement of this zero set the first
relation gives a finite unramified cover of
degree $d$, by its simple roots.

#pagebreak()
= Working on the cover

All $P$ on page thirteen are single-valued
holomorphic units on this cover. Indeed they are
rational functions there by birationality, and
their equations give locally bounded simple
roots away from zero. The functions extend across
any remaining indeterminacy by removability, or
by choosing the corresponding local simple roots.
Identically zero coefficients are left zero.

Shrink the original surface to a dense open set
on which the birational map is an isomorphism
onto an open subset of this cover. This is the
deletion allowed on page twelve. It suffices to
bound the integral on the whole cover in the
packet. We take the shift on page twelve generic
also to avoid constant values on all branches of
the radical cover here. These exclusions are
finite. Thus a continued sum is not identically
zero on any open set. Continue to write $F$.

== Real cuts in the plane

For each nonconstant $Q_i$ all points where a
packet cut could occur on any sheet project into
a real polynomial zero set in the plane of two
complex coordinates, of polynomial degree. To
see this put $l'=alpha_i^2 Q_i$. Use its irreducible
equation $A(u,v,l')=0$ and take the resultant in
$l'$ with the conjugate equation
$overline(A)(overline(u),overline(v),l')=0$, conjugating
the coefficients. Reality of $l'$ implies vanishing
of this resultant.

The resultant is not identically zero. In independent
variables $(u,v)$ and $(u',v')$ the two primitive
irreducible polynomials cannot share a factor of
positive degree in $l'$ unless they depend only
on $l'$, which would make $Q_i$ constant. Passing
to the real and imaginary coordinates is an
invertible complex linear substitution. One may
use the squared modulus of the resultant as the
real polynomial.

#pagebreak()
= How many continuations to use

Our domains below in two complex parameters have
descriptions by polynomially many strict real
polynomial inequalities of polynomial degree.
There will be a map from each domain to the
$(u,v)$ plane by Laurent monomials with nonzero
constant factors and polynomially bounded integer
exponents, with open image off $T=0$. We will
work after powers making the algebraic branches
and the radicals single-valued. In one parameter
we also use annuli and disks with the same kind
of degree bounds.

In two parameters there are at most polynomially
many continued sums on a domain that attain the
packet anywhere there. Indeed the cuts of page
fourteen pull back to nonzero polynomial tests of
polynomial degrees after clearing denominators.
Off their union there are at most polynomially
many connected regions. We use here the elementary
fixed-dimensional real algebraic bound on
complementary regions. For example take the
product of all tests and domain boundaries.
The sign conditions selecting the domain are
constant on each component of its complement.
The bound on the number of components of the
complement of one hypersurface in fixed dimension
is polynomial in its degree, by the
Oleinik–Petrovskii–Thom–Milnor bound.

On each such region and for each of the at most
$d$ branches of $H$, the selected sign for every
radical is fixed relative to its chosen continuation.
Constant radicands either impose one fixed choice
or make the packet impossible. Since the packet
is open, any continuation attaining it somewhere
attains it off the cuts as well. This proves the
claim. In particular, we need not charge all
$2^n$ signs when extending a packet choice to a
domain containing complete circles.

#pagebreak()
= Algebraic curves for the slices

We will fix one parameter at a time. Consider
any substitution
$
      u=c_1 lambda^a, quad v=c_2 lambda^(a'),
          quad c_1 c_2!=0
$
with polynomially bounded integer exponents, not
both zero. Require the substituted $T$ not to be
identically zero. In the $lambda$ plane use the
parts away from zero and the zeros of this $T$.

Substitute in $H$ and clear powers of $lambda$.
Over these open parts we have a simple cover.
Its compactified normalizations have polynomial
total degree as plane curves, and each genus is
polynomial by the plane genus formula. Only
components covering the parameter are used.
The continued $Q_i,h_j$ are meromorphic on
these compact curves, of polynomial degrees.
Indeed the substituted equations for nonzero $P$
also have polynomial degrees and are nontrivial
in the last variable on the open parts. At a
missing point the ratios of their coefficients
to the leading one have at most poles, so root
bounds give meromorphic extension. For degree,
take a generic value of a nonconstant $P$.
The substituted equation gives polynomially many
possible parameters, each with at most $d$ lifts.
Avoid the finitely many exceptional points and
critical values in this count.

Consequently the #pc, formula (1) there, bounds
the isolated zeros of the sum on these curves
in any one packet by a polynomial. This works
for every constant shift, with the same convention
for identically vanishing branches.

#pagebreak()
= Two uses of the curve estimate

First consider a *single continued branch* on
a disk or annulus of the parameter of page sixteen,
where all the functions and radicals are holomorphic
and every radical is a unit. Its valence for every
level, if nonconstant, is polynomial, even without
an angular restriction. Indeed each nonconstant
$Q_i$ there satisfies an irreducible plane equation
of polynomial degree, taking a factor after
substitution. The resultant argument gives a
polynomial number of regions in the parameter
off the cuts. The sign choices on each region
give one packet, allowing either half-plane for
each root. For a finite sample of isolated zeros
choose the actual angular cuts to miss the sample.
Even a sample point on an extra resultant wall
has its signs realized on an adjacent open set
by strictness. Apply page sixteen to all the
indicated packets. This
argument does not require the level to be generic.

Second, for such a branch on an annulus the
absolute winding of the continued sum on almost
every full circle is polynomial, unless it is
identically zero. Here we use the contour proof
of the #pc on the compact normalization of page
sixteen, with meromorphic coordinate $lambda$.
The circle lifts to one continued arc, cut at one
point, avoiding the zeros and poles of the
meromorphic Wronskian factors at generic radii.
Use (7) and (8) there before the last inequalities,
retaining $delta=deg lambda$. This still gives
polynomial bounds by page sixteen. Iterating
the ratio identity (9) there bounds the variation
of the sum on the arc by
$
           p pi+p L(lambda')+5 sum_(k=1)^p L(W_k)
$
in the notation there, with $p<=M$ after including
any shift in the list. Use constant angular speed,
so $L(lambda')=2pi$. This argument allows any
continuation along the circle and requires no
packet test on its interior.

#pagebreak()
= Separating the logarithmic plane

Write the nonzero polynomial from page thirteen as
$
                   T=sum_(j=1)^L c_j u^(a_j) v^(b_j)
$
with distinct monomials and nonzero coefficients.
Both $L$ and the exponents are polynomial. On
$(x,y)=(log abs(u),log abs(v))$ consider the affine
functions
$
                   l_j=log abs(c_j)+a_j x+b_j y .
$
For every pair remove the closed strip
$
              abs(l_j-l_k)<=log(4L), quad j!=k .              quad (9)
$
The complement has polynomially many open convex
cells by the elementary line arrangement bound.
On each the largest monomial dominates the sum
of the others absolutely. Thus the entire domain
over that cell, with all angles present, avoids
$T=0$. If $L=1$ use the whole plane as one cell.
These domains and their monomial pullbacks have
the required real descriptions on page fifteen.
An affine comparison of logs with integer slopes
becomes a comparison between moduli of monomials,
which we can square and clear.

Over each cell the corresponding domain of
$(u,v)$ has fundamental group $ZZ^2$. For each
connected component of its finite cover of page
thirteen let $m<=d$ be the number of sheets in
that component. The monodromy is abelian and
transitive, so every loop acts with order dividing
$m$. Indeed the quotient by a point stabilizer is
a group of order $m$ acting by its translations.
Thus the substitution
$
                       u=z^(2m), quad v=w^(2m)
$
makes all these branches and radicals single-valued.
The first power $m$ kills the algebraic monodromy
and the remaining square kills all radical signs
since the radicands are units.

#pagebreak()
= Cost of the full tori

For each of the polynomially many branches needed
by page fifteen, the shifted sum on the rescaled
cell is holomorphic. We have the winding bounds
of page seventeen on the two coordinate circles.
Indeed the substitutions there apply with one
coordinate fixed. The fixed parameters giving an
identically zero slice are negligible since the
sum is not identically zero. Locally this follows
by taking a nontrivial Taylor coefficient in the
sliced variable, then using countably many patches.

Hence (3) gives polynomial area on the whole
rescaled cell. Returning to $u,v$ multiplies the
angular density by $(2m)^2$. Restriction to the
packet only decreases the absolute integral. Over
all these domains the counts may overlap, which
is harmless since each local sheet satisfying
the packet is covered at least once. This proves
the required estimate on the complementary cells.

== Coordinates for one strip

Fix one strip (9). Divide the difference of the
exponent vectors by its positive greatest common
divisor to get a primitive pair $(p,q)$. Complete
it to an integral basis $(p,q),(p',q')$ with
polynomially bounded entries, by the Euclidean
algorithm. Take
$
                    w=u^p v^q, quad z=u^(p') v^(q') .
$
This is a monomial isomorphism of the two tori.
The absolute angular density is unchanged since
the determinant is a unit. The strip restricts
$log abs(w)$ to an interval of length at most
$2log(4L)$. Rescaling $w$ by constants on
$O(1+log L)$ pieces, it suffices to cover
$
                          1<=abs(w)<=2
$
with arbitrary $z!=0$. Importantly this cost
is independent of the location of the strip.

#pagebreak()
= Disks on the strip

Write $T$ in these coordinates as
$
                       sum_j p_(j)(w) z^j
$
with nonzero Laurent polynomials $p_j$ and
polynomial degrees and numbers of terms, allowing
negative powers. Let $Z$ consist of zero and all
finite nonzero zeros of the $p_j$. There is a
cover of the indicated closed annulus off $Z$ by
open disks of centers $w_0$ on that annulus and
radii $rho$ satisfying
$
  sum_"disks" rho <= B^C, quad
  abs(w)>1/2, quad
  abs(log abs(p_j (w))-log abs(p_j (w_0)))<=1                 quad (10)
$
for every $j$ on the doubled disks. The finitely
many excluded $w$ values need no treatment. Their
inverse images are discrete on a curve unless
$w$ is constant there, in which case the angular
product vanishes.

To see (10), take a polynomial $K_0>=100$ at least
one hundred times every number of linear factors
and absolute order at zero in the $p_j$ combined
for a given $j$. On a shell
$
          2^(-l-1)<"dist"(w,Z)<=2^(-l)
$
use disks of radius $2^(-l)/K_0$ centered on the
shell in the annulus. One can take
$O(abs(Z) K_0^2)$ of them per shell by taking
separated centers and comparing areas in the
union of disks of radius $2 dot 2^(-l)$ about $Z$.
Use center separation half the chosen radius.
Since $0 in Z$ only $l>=-1$ are needed. This
gives the radius sum. On a doubled disk each
linear factor changes in log modulus by at most
$10/K_0$, as does $w$ itself. This proves (10).

#pagebreak()
= Short exceptional bands

Work on one disk of (10) and put $t=log abs(z)$.
Remove the closed bands in this real variable
given by pairs $j!=k$ satisfying
$
 abs(log abs(p_j (w_0))+j t-log abs(p_k (w_0))-k t)
                        <= 3+log(4L) .
$
There are polynomially many bands of polynomial
width, since the slopes differ by at least one
and there are at most $L$ terms in the expansion
on page twenty.

For the packet curve on the cover over the
disk and any band, still off $T=0$, we have
$
       integral abs(dif log z)^2<=B^C, quad
       integral abs(dif w)^2<=B^C rho^2 .                     quad (11)
$
Indeed each coordinate slice meeting this set has
the substitution on page sixteen, using the inverse
monomial change. On each slice the packet count
for isolated zeros there is polynomial. Thus (2)
bounds the first integral by a polynomial times
the band width, and the second uses just the area
of the disk and the valence bound. As on page
three, a curve projecting to a single value
does not contribute to area in that coordinate.

Since $abs(w)>1/2$, Cauchy–Schwarz now bounds
the absolute angular area on this band by
$B^C rho$. This bound sums over the bands and the
disks by (10). This part of the proof never requires
the branches to be single-valued throughout a
band. The packet on each algebraic slice is enough.

#pagebreak()
= Long remaining cylinders

On each complementary open interval of $t$, the
largest of the terms $p_j (w) z^j$ is larger in
modulus than the sum of the others throughout the
product with the doubled disk. Indeed the two
log coefficient errors in a comparison total
at most two. Thus $T$ never vanishes there. This
also holds for a single term and the whole real
interval when there are no bands.

Over this product the fundamental group is cyclic.
As for page eighteen, each connected component
of the algebraic cover with $m$ sheets becomes
trivial, including the radical choices, after
$
                  z=zeta^(2m), quad w=w_0+rho eta,
                       quad abs(eta)<2 .
$
The affine disk change here can equivalently be
made after selecting the branches using page
fifteen with the original $w$ disk. Use the
polynomial number of continued sums that can
meet the packet.

On this cylinder the one-variable valences
required for (5) are polynomial by page seventeen,
using $zeta$ or the original disk coordinate $w$.
In particular that argument applies to slices
of a continued branch whose points do not all
lie in the packet. The analytic continuation
through the disk of radius two supplies the
closed disk condition there. Apply (5) on the
unit disk of $eta$. On returning to the original
coordinates the factor from the first angle is
$2m$, and the estimate in the second slot gains
the factor $2rho$ since $abs(w)>1/2$. Thus the
angular area on the cylinder in the original
disk is at most $B^C rho$.

There are polynomially many intervals per disk.
Summation by (10), then over the strips, proves
(1), using the reductions of page twelve.

#pagebreak()
= Variation of a second row on a cut

Take $Y=CC^2$ with $F,Q_i$ as on page two.
Consider another sum
$
                 G=sum_j a_j r^(beta_j)
$
of at most $M$ terms with binary exponents and
rational coefficients of degrees at most $b$.
Use the joint open set and the same packet.
If the differences $beta_j-beta_1$ have rank
$s$ over $bb(F)_2$, then for any rational $V$ of
degree at most $b$,
$
       integral_S abs(dif arg G and dif arg V)
                  <= 2^(C s) (2+n+M+b)^C .                    quad (12)
$
Omit zeros and poles of $G,V$. This bounds the
integral over angles $theta$ of the total angular
variation of $G$ on the cuts $arg V=theta$ modulo
$2pi$ on $S$, with the same orders. Indeed that
is the area formula or ordinary coarea in local
coordinates with the angle as one coordinate.
Use regular levels, omitting branches with constant
$V$. In particular a cut may be selected in an
angle interval of length $0<l<=2pi$ at the displayed
cost divided by $l$.

To prove (12), first factor out $r^(beta_1)$ from
$G$. The variation contributed by this factor is
bounded by the sum of the estimates (1) with
$U=Q_i$, using $dif arg r_i=1/2 dif arg Q_i$.
For the quotient take a binary basis $w_1,...,w_s$
of the differences and adjoin the $s$ variables
$
           v_l=r^(w_l), quad v_l^2=product_i Q_i^(w_(l i)).
$
On this auxiliary cover the quotient is rational,
as we detail next.

#pagebreak()
= Degree of the auxiliary cover

Write $beta_j-beta_1=sum_l epsilon_l w_l+2 m$
as an integer vector, with $epsilon_l in {0,1}$.
Then $abs(m_i)<=s+1$, so the quotient in (12)
uses terms
$
              a_j product_l v_l^(epsilon_l) product_i Q_i^(m_i).
$
It has numerator and denominator degrees polynomial
in $n,M,b$ by clearing these products. The covers
are used where the base denominators and all
radicands are nonzero. Over that open set they are
smooth and locally graphs above the plane. Each
packet point determines a unique lift, and orders
of the first row are unchanged there.

The sum of the ordinary degrees of the surface
components needed is at most
$
                         3^s (n b)^2 .
$
Indeed slice them by two generic affine hyperplanes
in all variables. The intersection points are in
the open set and simple. Put $K=n b$ and substitute
$v_l=t_l^K$, giving $K^s$ distinct lifts per point.
Each product $N/D$ has both degrees at most $K$,
so $D t_l^(2K)-N$ has degree at most $3K$. The slices
have degrees at most $K$ after substitution. Bézout
for these isolated points gives the assertion after
division by $K^s$. This works also for the empty
basis. Apply (1) with the quotient and $V$ on
each component and sum to prove (12).

This allows every label to enter the row being
tested. A row using the individual radicals
separately can still have $s=n-1$. In that case
(12) does not give a subexponential bound. In
particular applying (1) to logarithms of individual
terms gives no direct estimate for the argument
of their sum near cancellation. The unrestricted
second row remains open.
