#set document(title: "A sharp count for full inverse-power moments")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 15.4pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let re = math.op("Re")
#let im = math.op("Im")
#let sgn = math.op("sgn")
#let ii = math.upright("i")
#let pm = "../proofs/Max/Hypotheses/PolyMax/"

= A sharp count for full inverse-power moments

Fix real nodes $t_1 < dots < t_n$, $n>=1$, and nonzero
real coefficients $c_1,...,c_n$. Let $V$ count changes
of sign between consecutive coefficients, and put
$w=floor(V/2)$. Fix $a>=1$ integral and $alpha>=1$ real.

*Theorem.* Among real monic polynomials $Q$ of degree
$2a$ strictly positive on the entire real line, the system
$
     sum_(j=1)^n frac(c_j t_j^k,Q(t_j)^alpha)=0,
                   quad 0<=k<2a,                         quad (1)
$
has at most $binom(w,a)$ solutions. All solutions are
isolated. The bound holds with positive integer weights
given below. For *every* fixed set of nodes, ordered
sign pattern and $alpha$, some magnitudes attain the
bound. Equality holds on a nonempty open set of
magnitudes.

When $alpha=3/2$ and $a=1$ this counts equilibrium
circles for signed charges on a line. For general $a$
the number of radicals in (1) can still grow with $n$,
but the solution count for fixed $a$ is polynomial.
The proof
uses real degree on products of projective lines,
including loci where two coordinates coincide. It
does not require a genericity assumption on the data.

For the Lean results see page sixteen. On a spatial polynomial
carrier the physical field usually imposes only three
linear combinations of moments. The distinction from
the full system (1) is essential.

#pagebreak()
= The weight and method

Write $Q=A overline(A)$ with $A$ monic of degree $a$
and all its roots in the open upper half-plane. The bar
on a polynomial conjugates its coefficients. Define
$
  lambda=2alpha-2, quad
  R_(A)(z)=sum_j frac(c_j,abs(A(t_j))^lambda (t_j-z)).
$
For each distinct root $u$ of $A$ let $m_u$ be its
multiplicity. At a solution $R_A$ vanishes at $u$ to
some finite order $l_u>=m_u$. Our bound is
$
             sum_Q product_u binom(l_u,m_u)
                  <=binom(w,a).                           quad (2)
$
For the order assertion take partial fractions.
The functions $P/Q$ with $deg P<2a$ have a basis of
all $(t-u)^(-k)$ and $(t-overline(u))^(-k)$ for
$1<=k<=m_u$. Testing them against the weights
$c_j abs(A(t_j))^(-lambda)$ gives (1), since
$Q(t_j)=abs(A(t_j))^2$. Moreover $R_A$ has a genuine
pole at each node.

The argument first counts ordered tuples of linear
factors with exponents allowed to vary separately.
We impose one equation per factor even on repetitions,
where these equations coincide in value. The full
multiplicity conditions at a repeated factor will only
be needed at the end. A mixed real and complex degree
counts the tuples with a nonnegative weight that removes
the cost of forced real zeros. Identifying conjugate or
equal coordinates then turns a power bound into a
binomial one.

#pagebreak()
= The ordered equations

Use $b>=1$ slots with exponents $lambda_h>=0$. Give
each slot a nonzero complex affine form on the line,
up to multiplication by a complex scalar. A constant
form is permitted. Require all evaluations at the nodes
to be nonzero. In the chart normalized at $t_1$ write
$
 d_j=t_j-t_1, quad L_(i)(t)=1+(t-t_1)y_i, quad
 L_(i j)=1+d_j y_i, quad y_i in CC .
$
All permitted points fit in this single chart. The
constant form is $y_i=0$. Use equations
$
 W_j=c_j product_(h=1)^b abs(L_(h j))^(-lambda_h),
       quad g_i=sum_j W_j / L_(i j)=0.                    quad (3)
$
Scaling the forms changes each equation only by a
nonzero scalar. A root of $L_i$ at $u_i$ corresponds to
$y_i=1/(t_1-u_i)$.

With $b=a$, all exponents equal to $lambda$, and $a$
distinct upper half-plane roots $u_i$, these are exactly
(1) by the preceding basis argument, using conjugation.
For the degree argument also allow a slot $y_i$ to be
restricted to a particular real arc. These arcs are the
$n$ intervals obtained by deleting the points $-1/d_j$,
$j>=2$, from the real line. In that case $g_i$ is real
and we use one real equation in that slot. All other
slots use two real equations with the complex orientation.

#pagebreak()
= Compactness including infinity

In any such mixed domain the zeros of (3) stay in a
compact subset throughout a compact family of nonzero
real coefficients and nonnegative exponents, for fixed
nodes and slot count.

Indeed, normalize the two coefficients of each $L_i$
in the variable $t-t_1$ to have joint Euclidean norm
one. Keep writing $L_i,W_j,g_i$ for the rescaled
quantities. Along any sequence take a subsequence with
all forms convergent. Each limiting form vanishes at
at most one node. A slot escaping the original chart
would in particular give a vanishing value at node one.

Suppose there is a vanishing evaluation in the limit.
If $max_j abs(W_j)$ is unbounded, pass to a subsequence
on which it diverges at a fixed maximizing label $j$.
Some $L_(i j)$ must tend to zero. In equation $i$ the
term at $j$ then dominates the sum of all others, since
the other entries of this row stay bounded away from
zero. If the weights stay bounded, use any vanishing
evaluation and the same equation. Its numerator is
bounded below by a positive constant, since the forms
are bounded, the exponents are nonnegative and the
coefficients stay away from zero. This is again impossible.

All forms thus stay in the original chart with no pole,
and prescribed real arcs are preserved under limits.
Consequently we can use ordinary Brouwer degree in
Euclidean coordinates. Enclose the compact zero set of
any homotopy in a bounded open subset with closure in
the domain. There is no boundary term in the homotopy.

#pagebreak()
= The diagonal calculation

At a zero put
$
       T_i=-sum_j frac(W_j d_j,L_(i j)^2).
$
Differentiate (3), giving
$
 dif g_i = T_i (dif y_i
        + 1/2 sum_(h:y_h=y_i) lambda_h dif y_h
        + 1/2 sum_(h:overline(y_h)=y_i) lambda_h dif overline(y_h)).
                                                               quad (4)
$
Indeed a term with $y_h!=y_i$ has coefficient proportional
to
$
 sum_j frac(W_j d_j,L_(i j)L_(h j))
                =frac(g_i-g_h,y_h-y_i)=0,
$
and the other identity follows by conjugating slot $h$.
Both sums in (4) include all matching slots, including
$i$ when applicable.

The real-linear map inside parentheses, over all rows,
has strictly positive determinant. In a real group of
equal values the real changes receive a common increment
$sum_h lambda_h dif re y_h$ and the imaginary changes
in unrestricted slots are unchanged. This gives
$1+sum_h lambda_h$ for that group. In a nonreal group
of values equal up to conjugation, conjugate the input
and output of every slot in the lower half-plane.
All changes then receive a common complex increment
$sum_h lambda_h dif y_h/2$ in the new variables. Its
addition to the identity has positive real determinant.

Thus if no $T_i$ vanishes the zero is regular, and its
orientation sign is
$
                  product_(i " restricted") sgn T_i .       quad (5)
$
Unrestricted slots contribute positively even when the
slot value happens to be real.

#pagebreak()
= Regularity at fixed exponents

For each fixed list of exponents almost every real
coefficient vector has no zero with any $T_i=0$.
We may also require that no slot has value $0$, the
constant form. Only finitely many lists will be needed
at a time.

Stratify tuples by equality and conjugation, specifying
real slots and which other slots are above or below the
real line. Suppose the list $U$ of distinct values and
their conjugates has length $r$. The stratum has $r$
real parameters, with one fewer if zero is prescribed.
The equations on the real $W_j$ use the row functions
$
               1/(1+d u), quad u in U .
$
Take one real row per real value, and real and imaginary
parts for one value in each nonreal pair. Their rank at
$d_1,...,d_n$ is $min(n,r)$. Indeed over the complex
numbers multiply by $D(d)=product_(u in U)(1+d u)$.
This gives a basis of the polynomials of degree at most
$r-1$, by evaluation at the distinct poles and then the
constant row if present. This proof also covers $0 in U$.

For $r>=n$ there is no solution. Otherwise the extra
condition $T_i=0$ adds at least one real rank. Over the
complex numbers the row $d/(1+d y_i)^2$ is independent
by its double pole, or by its growth at infinity when
$y_i=0$. After clearing $D(d)(1+d y_i)$ all degrees
are at most $r$, so independence persists on the nodes.
The nonzero column factors relating $W$ to $c$ do not
change these ranks. Solving the independent linear rows
for that many coefficients gives smooth local charts
of dimension at most $n-1$ in either exceptional case.
Their projections are null by Sard, using a countable cover.

#pagebreak()
= A solvable endpoint

At zero exponents all slots solve the same equation
$
              R(y)=c_1+sum_(j=2)^n frac(c_j,1+d_j y)=0.
$
We may choose the coefficients freely in their open
orthant. Across $(-infinity,-1/d_2)$ an odd number
of simple real zeros is forced when $c_1,c_2$ agree
in sign. Between successive poles the criterion is
again agreement of successive signs. The final interval
forces a zero when $c_n,c_1$ have opposite signs.
Thus $n-1-V+(V mod 2)=n-1-2w$ arcs force real zeros.
For $n=1$ none is forced and $R$ is constant.

Choose the numerator over $product_(j>=2)(1+d_j y)$
to have exactly one simple real zero on each forced arc,
and $w$ distinct conjugate pairs off the real axis, all
roots distinct. This has degree $n-1$. Take the leading
sign to give the desired sign of $c_1$ at infinity. The
one-sided signs at each pole now agree with those for the
specified orthant, by following the real line from the
left. Partial fractions therefore give coefficients with
exactly the desired signs.

On each forced arc $I$ set $sigma_I$ equal to the sign
of $R'$ at its one zero. Set $sigma_I=1$ on the remaining
arcs. At this endpoint each restricted slot contributes
precisely its signed one-variable count to the degree.
Every unrestricted slot contributes $n-1$, by holomorphy
and simplicity. The total degree of a mixed system is
the product of these counts, since the equations separate.

#pagebreak()
= A nonnegative count

For generic coefficients at the desired exponents
assign each slot the weight
$
 p_i=cases(
     1-sigma_I sgn T_i & "if" y_i in I subset RR,
     1 & "if" y_i in CC without RR .
 )
$
The first value is zero or two. All zeros of the
unrestricted equations are regular and form a finite
set by compactness. We have
$
                sum_(g=0) product_(i=1)^b p_i=(2w)^b.      quad (6)
$
Indeed expand the product. For a subset of slots taking
the second term $-sigma_I sgn T_i$, specify an arc for
each. Summing the products of the signs of $T_i$ over
these zeros is exactly the degree of that mixed system
by (5). The weights $sigma_I$ are fixed. Interpolate
the exponents and coefficients to the solvable endpoint
inside the permitted sets. Each of those degrees stays
unchanged. At the endpoint all real choices have zero
weight, leaving the $2w$ nonreal choices for each slot.

One cannot in general replace degree invariance by a
claim of regularity all along the homotopy. For example
in one slot use forms $t-u$ on a finite chart. At
$(t_j)=(1,4,9)$ and $c=(5,-256,729)$ the axial equation
$sum_j c_j (t_j-u)^(-1-lambda)=0$ near $u=0$ has a
double root there at $lambda=1/2$. Indeed the three
terms are $5,-32,27$ and the derivative vanishes.
The second derivative is nonzero and the exponent
derivative is $32 log 4-27 log 9!=0$. By the implicit
function theorem a singular event persists at some
interior exponent for nearby coefficients.

#pagebreak()
= Removing collisions

Call a tuple distinct up to conjugation when different
slots never have equal or conjugate values. The total
weight of such tuples is exactly
$
                 2^b (w)_b, quad
       (w)_b=w(w-1) dots (w-b+1).                         quad (7)
$
We include the factor zero when $b>w$.

Use (6) also for every list of exponents obtained by
partitioning the slots and adding the exponents in each
block. Impose the genericity conditions simultaneously.
Partition each solution according to equality up to
conjugation. For a given partition into $r$ blocks
keep the first slot in each block and sum its block's
exponents. This gives a solution for $r$ slots distinct
up to conjugation. Conversely every such solution
recovers all tuples for that partition by allowing
either choice of conjugation for the other nonreal
slots of each block. All $W_j$ stay unchanged.

For a nonreal block of size $l$ this gives the factor
$2^(l-1)$ in the sum of weights. For a real block there
is just one choice. Since $sigma_I$ has modulus one even
on arcs with no forced zero, all its slots have the same
weight $p$ equal to zero or two. Thus $p^l=2^(l-1)p$,
giving the very same factor.

Thus a given partition contributes $2^(b-r)$ times
the distinct count for the compressed list. Induction
on $b$ proves (7), by the identity
$w^b=sum_pi (w)_(abs(pi))$ over partitions $pi$.
It simply counts words in $w$ letters by equal letters.

#pagebreak()
= The generic moment bound

Take $b=a$ and all exponents $lambda$. For generic
coefficients, (1) has no solution with a repeated
root. Indeed at a repeated upper half-plane root
$u$ take all the linear factors of $A$, including
copies. The rows (3) vanish by partial fractions,
and the vanishing to order at least two of $R_A$ at
$u$ also forces $T_i=0$ in that slot. In the chosen
chart $d/(1+d y_i)^2$ is a linear combination of the
simple and double pole functions at $u$. This same
argument gives $l_u=1$ for every root at a generic
solution.

A squarefree solution of (1) gives $2^a a!$ tuples
distinct up to conjugation, all nonreal. Choose either
member of each conjugate pair, and order the resulting
$a$ values arbitrarily. The tuple weight is one. Distinct
$Q$ give disjoint sets of tuples. Dividing (7) by
$2^a a!$ proves the claimed bound in this case.

These solutions are also regular for (1). The roots in
the upper half-plane in a fixed local ordering supply
real coordinates for $Q$, by simplicity. Near a zero,
equations (3) in those coordinates are an invertible
real-linear recombination of (1), depending smoothly
on the roots. Indeed use the partial fraction basis on
page two, with conjugate rows redundant over the reals.
Thus (4) gives invertibility.

Next we treat arbitrary coefficients. In particular
we must not lose isolated real zeros under generic
perturbation. We compute their local degree directly,
without assuming they are isolated in advance.

#pagebreak()
= Local coordinates at arbitrary multiplicities

Fix any solution. Use $u_i$ for the distinct upper
half-plane roots, $m_i=m_(u_i)$ and $l_i=l_(u_i)$.
Nearby monic positive polynomials are written uniquely
$
   Q'=A' overline(A'), quad A'=product_i A'_i,    A'_(i)(t)=(t-u_i)^(m_i)
              +sum_(h=1)^(m_i) b_(i h)(t-u_i)^(m_i-h).
$
Here $b$ ranges in a neighborhood of zero in $CC^a$.
Indeed the unperturbed factors and their conjugates
are pairwise coprime. The multiplication map has
invertible derivative by reduction modulo each factor,
which recovers the variation in that factor. Thus these
are smooth real coordinates, with each cluster staying
in its own upper or lower half-plane disk.

For $1<=k<=m_i$ impose the complex equations
$
 H_(i k)(b)=sum_j frac(c_j,abs(A'(t_j))^lambda)
                frac((t_j-u_i)^(m_i-k),A'_(i)(t_j))=0.      quad (8)
$
Together with their conjugates the rational test functions
here are a basis of proper fractions with denominator
$Q'$, by coprimality again. This statement uses only the
separation of the clusters, even for repeated roots inside
one cluster. Thus (8) is equivalent to (1) by an invertible
smooth real-linear recombination of its rows.

We use weighted scaling
$
          b_(i h)=r^(h/(l_i+1)) v_(i h), quad r>0.
$
The row $(i,k)$ will be divided by $r^((l_i+1-k)/(l_i+1))$.
All scalings are positive real and preserve orientation.

#pagebreak()
= Leading terms in each cluster

Write $C_(i d)(v)$ for the coefficient of $z^d$ in
$
     (1+sum_(h=1)^(m_i) v_(i h) z^h)^(-alpha).
$
After the scaling on the preceding page the rows in (8)
converge, uniformly on bounded $v$, to
$
       H_(i k)^0 (v)=C_(i,l_i+1-k)(v)
                 sum_j frac(c_j,abs(A(t_j))^lambda
                                  (t_j-u_i)^(l_i+1)).      quad (9)
$
The last factor is nonzero by definition of $l_i$.

Indeed expand at each node in the variables $b,overline(b)$.
The starting rational factor is $(t-u_i)^(-k)$. Each
occurrence of $b_(p h)$ adds a denominator $(t-u_p)^h$,
and its conjugate does the same at $overline(u_p)$. The
remaining common weight is $c_j abs(A(t_j))^(-lambda)$.
The expansions are convergent near zero, using binomial
series at one. The exponent in the factor with pole
at $u_i$ is $-1-lambda/2=-alpha$.

Every resulting fraction is proper. By partial fractions
its sum vanishes unless the order at some pole exceeds
the corresponding $l_p$. At any pole other than $u_i$
this requires weight at least one in $r$, whereas
the row weight $(l_i+1-k)/(l_i+1)$ is strictly below
one. At $u_i$ we must add order at least $l_i+1-k$,
and equality in weight permits only variables from
that very pole. This proves (9). Uniform convergence
also follows by taking a common integer denominator
for the finitely many rational scaling weights and
using a convergent series in the corresponding root
of $r$.

#pagebreak()
= No loss at a multiple zero

For one cluster let $m=m_i$, $l=l_i$ and
$P=1+sum_(h=1)^m v_h z^h$. The coefficients $C_d$ of
$C=P^(-alpha)$ satisfy
$
  d C_d=-sum_(h=1)^(min(d,m))
      (d-h+alpha h)v_h C_(d-h),
$
by $P C'=-alpha P' C$. If all $m$ consecutive
coefficients $C_(l+1-m),...,C_l$ vanish then every
subsequent coefficient vanishes. The differential
identity forbids polynomial $C$ for nonconstant $P$,
by comparing leading coefficients and using $alpha>0$.
Thus the only common zero in (9) is zero.

Its local degree per cluster is $binom(l,m)$. To see
this, precede the coefficient map by $v_h=y_h^h$.
The resulting components are ordinary homogeneous
complex polynomials of degrees $l+1-m,...,l$. Their
only common zero is still the origin. The local real
degree is the product of these degrees. Indeed the map
is proper by the positive minimum norm on the unit
sphere and homogeneity in each row. For a small regular
value, projective Bézout gives that many preimages
since the homogenized equations have no common zero
at infinity. A positive-dimensional projective component
would meet infinity. All preimages count positively
by holomorphy and tend to zero with the target. Finally
the preceding power map has degree $m!$, so division
gives the assertion by multiplicativity of degree.

Consequently the zero of (8) is isolated. Otherwise a
sequence of nearby nonzero solutions could be rescaled
to $norm(v)=1$ with $r$ tending to zero, contradicting
(9). By uniform convergence and boundary homotopy on
that sphere its degree is $product_i binom(l_i,m_i)$.

#pagebreak()
= Perturbation and sharpness

Choose disjoint isolating neighborhoods for any finite
selection of solutions. Small generic perturbations of
$c$ within its orthant give at least the sum of their
local degrees in regular solutions, by (8) and degree
invariance. The generic bound therefore proves (2),
including finiteness.

For sharpness when $w>=a$, take $w$ disjoint triples,
one around each of $w$ distinct real centers $x_h$.
Their offsets and coefficients are respectively
$
              (-epsilon,0,epsilon), quad (1,-1,1).
$
This gives $V=2w$. For any selection of $a$ centers
place one upper root $u_i=x_i+epsilon z_i$ near each
selected center. In equations (3) take the forms
$t-u_i$, and multiply row $i$ by $epsilon^(1+lambda)$.
In the limit $epsilon arrow.r 0^+$ the rows separate.
In each row only the triple at its own center remains,
up to a positive constant, giving
$
       sum_(d=-1)^1 frac(c(d),(d-z_i)abs(d-z_i)^lambda)=0,
               quad c(0)=-1, quad c(plus.minus 1)=1 .
$
Indeed another selected triple costs $O(epsilon)$ after
scaling, and an unselected one $O(epsilon^(1+lambda))$.
These estimates also hold for the first derivatives in
the variables $z_i$ near fixed upper half-plane values.

The displayed equation has a simple zero at
$z_i=ii / sqrt(2^(1/alpha)-1)$. On the imaginary axis
at height $h>0$ its value is
$ii h (2(1+h^2)^(-alpha)-h^(-2alpha))$, with nonzero
derivative there. The conjugate derivative vanishes
at the zero by (4) in this chart.

#pagebreak()
= Relation to the physical equations

Thus every selection gives a regular solution for small
$epsilon$, by regular-zero stability. Different selections
give distinct $Q$. For $V=2w+1$ append one more node on
the right with a sufficiently small negative coefficient.
The regular solutions persist. Extra nodes of the same
sign as an endpoint may also be added beyond it at small
cost. This gives sharpness in the stated parameters,
without prescribing the smallest possible number of
nodes. For $w<a$ the bound is already zero.

For the Coulomb exponent $alpha=3/2$ take
$Q(t)=(t-Z)^2+R^2$ with $R>0$. Then the two rows of
(1) are equivalent to the two meridional field equations
at axial coordinate $Z$ and radius $R$. This agrees
with the
#link(pm+"Meridian/Signs.lean")[sign-change budget]
and #link(pm+"Meridian/Weighted.lean")[weighted count]
in the Lean development. Here $l_u$ is the vanishing
order in the meridian by (9) with $m_i=1$.

For a nonconstant spatial polynomial $p(t)$ of degree
$a$, the squared distance to $x$ is a positive multiple
of a monic polynomial of degree $2a$, strictly positive
if $x$ is off the whole real curve. With sites $p(t_j)$
the three field equations test the coordinates of
$x-p(t)$, of degree at most $a$. Thus the full system
suffices, but the field need not imply it. For example
positive charges admit no full solutions since the
constant moment is positive. Two equal charges at
distinct points of a parabola have an equilibrium at
their midpoint off the parabola.

#pagebreak()
= Scope of the degree argument

The projective count therefore applies to the full
moment condition, including when squared distances
come from lower dimensional parameter sets. It counts
the *polynomials* $Q$. Recovering $x$ from all squared
distances is unique if the carrier spans space, by
subtracting distances squared to four affinely
independent positions. With planar noncollinear
positions there can be two choices related by reflection.

There is no polynomial bound here for general Coulomb
equilibria. Even on a polynomial carrier the missing
moment rows present a difficulty. In (4) all cross
terms between unrelated slots vanish by a difference
of *two* equations. This is where the full list enters.
Nor does a decomposition of the sites into several
carriers supply separate moment equations for each.
The forces from different groups can cancel.

The #link(pm+"Bidegree.lean")[bidegree framework]
instead counts solutions of complex polynomial systems
after adjoining auxiliary variables. The present proof
uses the real absolute values directly, homotopes the
exponents, and subtracts the orientation contributions
on real arcs before taking an upper bound. It uses no
choice among the complex sheets of the inverse powers.
The degree in (6) is a sum over actual zeros with the
fixed data at that endpoint. The other endpoint only
serves to evaluate the degrees.

#link(pm+"Projective/Moments/Bound.lean")[Lean checks the binomial bound]
for *every* allowed coefficient vector and its
weighted form for every finite sample. It uses
#link(pm+"LocalDegree.lean")[signed count invariance]
and #link(pm+"Projective/Distinct/Merge.lean")[identification of slots].
Pages thirty and thirty-one describe how the formal
proof treats multiplicities and sharpness. The triple
construction and the appendix on pages seventeen
to twenty-nine are on paper apart from (11) and
the parabola reduction. Pages thirty-two and
thirty-three treat shared roots.

#pagebreak()
= Appendix · Omitting moment rows

Write $d=2a$ and let $1<=r<=d$. Keep the same hypotheses
and denote the monic positive polynomials satisfying
the first $d-r$ rows of (1) by $Gamma_r$. In this
appendix write
$
 M_k=sum_j c_j t_j^k Q(t_j)^(-alpha), quad
 D(T)=product_j (T-t_j).
$
Define a polynomial $N$ by
$
         N(T)/D(T)=sum_j frac(c_j,Q(t_j)^alpha (T-t_j)).
$
Thus $N(t_j)=D'(t_j)c_j Q(t_j)^(-alpha)$, and the expansion
at infinity of this fraction is $sum_(k>=0) M_k T^(-k-1)$.
In particular $Gamma_r$ is defined by
$
                        deg N <= n-d+r-1 .                 quad (10)
$
It is empty if this upper bound is negative.

Here are two controls despite the missing rows.

+ Certain scalar functions of $Q$ still give finite
  projections, with polynomial valence for fixed $a$.
  For one missing row all these functions increase in
  the very same direction along the regular curves.
+ For $r=2b$, projection to any $b$ of the upper roots
  gives a bound on the actual $2b$-dimensional area
  in root coordinates. There is a logarithmic loss near
  the real axis. The argument uses a comparison of
  Vandermonde determinants at several scales.

We end with the first missing-row example arising from
an actual Coulomb system, and a limitation of monotonicity.

#pagebreak()
= Exact phase projections

For any real nonnode $v$ put
$
               Phi_(Q)(v)=Q(v)^alpha N(v)/D(v) .
$
Prescribe these values at any $r$ distinct real nonnodes
$v_1,...,v_r$. The number of solutions on $Gamma_r$ is
at most
$
                 binom(floor((n+r-1)/2),a).              quad (11)
$
#link(pm+"Projective/Phase.lean")[Lean checks (11)] by inserting one node at a time.
In $n+r$ one can count just nonzero coefficients and
nonzero targets. The augmented signs can refine this.

Indeed write $B(T)=product_l (T-v_l)$ and use the full
$d$ rows on the $n+r$ nodes, with coefficients
$
                  frac(c_j,B(t_j)), quad frac(b_l,B'(v_l))
$
on old and new nodes respectively. The prescribed values
are $b_l$. The numerator over $D B$ is required to have
degree at most $n+r-d-1$. At the old nodes its values
are those of $N$. Since $r<=d$, interpolation makes it
exactly $N$, and the remaining values are precisely
$Phi_(Q)(v_l)=b_l$. Conversely $N$ works in this identity
for every solution of the prescribed problem. A zero
new coefficient causes no problem. Use the formal
common denominator $D B$ in the identity, then simply
drop that node when counting by (2).

Thus no genericity of the values is needed. For a smooth
$r$-dimensional part of $Gamma_r$ this bounds the integral
of the absolute volume Jacobian of the $r$ evaluations,
over the inverse image of a measurable box, by (11)
times the box volume. This follows from the usual area
formula, regardless of injectivity or orientation.

#pagebreak()
= Differential of the phase

For a tangent variation through the residual equations
let a dot denote the derivative. Then
$
      alpha N dot(Q)+Q dot(N)=D P, quad deg P < r.         quad (12)
$
Indeed the left side vanishes at the nodes and has
degree at most $n+r-1$. Consequently
$
   dot(Phi)_Q (v)= Q(v)^(alpha-1) P(v), quad
   dot(z)_i= C_i P(z_i), quad
   C_i=-frac(D(z_i),alpha N(z_i) Q'(z_i)),                quad (13)
$
where $z_i$ in the root formula is any simple upper
root of $Q$ not shared with $N$. The second formula
uses $dot(Q)(z_i)=-Q'(z_i) dot(z)_i$.

Call $Q$ good when it is squarefree and coprime to $N$.
There the linearized residual equations have kernel of
dimension exactly $r$. Indeed they give (12) by the
same differentiation, and evaluation at all $d$ roots
shows that $P=0$ implies $dot(Q)=0$. There are only
$d-r$ equations, so equality holds and the tangent
space identifies with all real $P$ of degree below $r$.
This proves regularity and shows that the real phase
projections are local diffeomorphisms there.

For $r=1$ take $s=M_(d-1)$. The leading term in (12)
gives $P=dot(s)$, so along the good locus
$
                       frac(d Phi_Q (v),d s)=Q(v)^(alpha-1).
                                                               quad (14)
$
Thus $s$ gives a global increasing parameter on each
connected good curve, since its differential never
vanishes. No such global assertion is needed at singularities.

#pagebreak()
= The volume bound

Take $r=2b$ with $1<=b<=a$. Measure area $dif A$ of
dimension $2b$ using the unordered list of all $a$
upper roots, with Euclidean metric in any local ordering.
Equivalently take Hausdorff measure in the quotient
metric, minimizing Euclidean distance over permutations,
with the usual Euclidean normalization. Write
$
    y_i=im z_i, quad y_*=min_i y_i, quad
                B_b=binom(w,a-b).
$
For $0<epsilon<R$, restrict to $max_i abs(z_i)<=R$.
On the good part of $Gamma_(2b)$ in this region we have
$
  integral_(y_*>=epsilon) dif A
      &<= C_b B_b R^(2b) log^b (R/epsilon), \
  integral (y_* /R)^(b delta) dif A
      &<= C_b B_b R^(2b) delta^(-b) quad (delta>0),        quad (15)
$
with $C_b<=(C b)^(C b^2)$ for an absolute $C$.
For rational $alpha$, including the Coulomb exponent,
these hold on the entire set. The constants require
no separation between roots or nodes. On bounded
regions one can also estimate area in coefficient
coordinates, at the additional cost of the $2b$-th
power of the Lipschitz constant of polynomial
multiplication there.

First, fixing *any* $b$ distinct upper roots leaves
at most $B_b$ choices for the polynomial. Divide out
those factors and their conjugates. The lower $d-2b$
moments give exactly (1) for the remaining polynomial
with coefficients divided by positive factors. For
$b=a$ there is just one possible completion.

#pagebreak()
= Why singularities do not add area

For rational $alpha$ our sets are semialgebraic. For
example powers at positive arguments are specified by
a polynomial equation with a sign, and one can use
ordered variables for the roots of both $Q$ and $N$.
Partition into smooth strata with the degrees, root
multiplicities and coincidences fixed. Use the standard
smooth cell decomposition for semialgebraic sets,
also on the root coordinates. One can label the roots
smoothly locally on each such stratum, by coprime
factorization with multiplicity groups and then taking
the average of each group.

For any smooth tangent variation the map to $P$ in
(12) is injective. Indeed if $P=0$ then
$
              alpha frac(dot(Q),Q)+frac(dot(N),N)=0 .
$
At a root of $Q$ of multiplicity $m$, possibly also
a root of $N$ with multiplicity $h$, the residue is
$-(alpha m+h)$ times its velocity. All roots are
therefore stationary. Since $Q$ is monic its derivative
vanishes. The same argument works directly in root
coordinates. The polynomial $N$ was nonzero because of
its node values.

At a repeated root of $Q$, or a root shared by $Q$
and $N$, equation (12) forces $P$ to vanish there.
This follows for repeated roots by differentiating a
moving repeated factor on the stratum. These roots
are nonreal, so two real conditions are imposed on $P$.
In particular nongood strata have dimension at most
$2b-2$. They cost no $2b$-area, and are finite for
$b=1$. This argument also shows that for $r=1$
the nongood set is finite, since then $P$ is constant.

#pagebreak()
= Comparing the Jacobians

At a good point take the coefficients of $P$ in (12)
as linear tangent coordinates. Let $J$ be the volume
Jacobian into all upper roots, and $J_I$ the absolute
Jacobian into the roots labeled by $I$, $abs(I)=b$.
We claim
$
           J <= C_b R^b sum_(abs(I)=b)
                     frac(J_I,product_(i in I)y_i).       quad (16)
$
For $b=1$ this follows directly. By (13) the tangent
columns are $(C_i)_i$ and $(z_i C_i)_i$, so their area
is at most $R sum_i abs(C_i)^2$, while
$J_(i)=y_i abs(C_i)^2$ for a singleton.

For the general case use the complex rows
$
        C_i (1,z_i,...,z_i^(2b-1))
$
and their conjugates. Dividing all rows by $sqrt(2)$
gives a unitary change from the real and imaginary
coordinate rows. For a list $X$ let $V(X)$ denote the
absolute Vandermonde product of all pair distances in
that list. Write $I^+$ for the upper roots with indices
in $I$, and $I^-$ for their conjugates. Then
$
 J_I=2^(-b) V(I^+,I^-) product_(i in I) abs(C_i)^2.
$
By Cauchy–Binet, $J^2$ is the sum of the squares of
$
             2^(-b) V(X) product_(i in U) abs(C_i)         quad (17)
$
for all choices $X$ of $2b$ rows. Here $U$ is the
underlying multiset of labels, with two copies when
both signs are taken.

#pagebreak()
= Balancing at every scale

For each such $X$ split $U$ into two sets $I,J'$ of
size $b$ each, possibly overlapping. We will arrange
$
 V(X) <= C_b R^b
    sqrt(frac(V(I^+,I^-) V(J'^+,J'^-),product_(i in U) y_i)).
                                                               quad (18)
$
Work on the at most $4b$ points obtained by taking
both signs at all underlying labels. Replace distance
by the smallest threshold at which the two points
connect by a chain of steps at most that threshold.
This only decreases distances, and by at most a factor
$4b$, by using a simple chain. In the square root on
the right first cancel the within-label factors $2y_i$,
leaving a harmless constant. Replace all remaining
distances on both sides by chain distances, at cost
at most $(4b)^(C b^2)$.

The threshold clusters of the upper points form a
nested family. A chain using lower points is no better
for joining two upper points, by reflecting all lower
points upwards. At each threshold a full cluster either
lies in one half-plane or consists of an upper cluster
and its reflection. Indeed a step from $z$ to $overline(v)$
for upper $z,v$ has length at least
$2 min(im z,im v)$. At least one endpoint is thus
joined to its reflection and the whole cluster is
reflection invariant.

Order the upper labels so each upper cluster is an
interval, recursively ordering the children of each
cluster. Put any two copies of a label consecutively.
Color the resulting list alternately, giving $I,J'$.
In every upper cluster the numbers of copies of the
two colors differ by at most one. In particular no
color uses a label twice.

#pagebreak()
= Counting close pairs

For one upper cluster at a given threshold let $m$
be its number of copies in $U$, with color counts
$p,q$. If the cluster and its reflection are separate,
the corresponding points of $X$ split into two groups
of sizes $h,m-h$. The number of close pairs on the
left of (18) coming from them is
$
       binom(h,2)+binom(m-h,2)>=binom(p,2)+binom(q,2).
$
The right side here counts exactly the pairs in
the right side of (18), remembering the square root
and the cancellation of within-label pairs.

If the cluster and its reflection are joined, then
the corresponding comparison is
$
           binom(m,2)>=2 (binom(p,2)+binom(q,2)),
$
again by balance. These two cases suffice for every
threshold. For a distance $l$ the integral of its
close-pair indicator against $dif t/t$ up to $2R$
is $log(2R/l)$. Integrating proves (18) with the stated
cost. The factor $(2R)^b$ comes from the difference
between $binom(2b,2)$ and $2b(b-1)$ in the numbers
of factors.

Put $D_I=J_I/(product_(i in I) y_i)$. By (18) each
square in (17) costs at most $C_b R^(2b) D_I D_(J')$.
A fixed pair of sets occurs at most $2^(2b)$ times,
since their multiset union determines the labels and
only the signs can vary. Summing the resulting squares
and taking a square root proves (16).

#pagebreak()
= Integrating the projection estimate

The ratio $J_I/J$ is the ordinary absolute Jacobian of
the projection on the root manifold. We can order the
roots locally and use a countable measurable partition
to make the labels unambiguous. For any nonnegative
symmetric weight $f$ of $b$ upper half-plane points,
the area formula and the completion bound give
$
  integral sum_(abs(I)=b) frac(J_I,J) f(I^+) dif A
                 <= frac(B_b,b!) integral f dif V.
$
On the right $dif V$ denotes ordinary volume in
$b$ complex coordinates. Indeed for any ordered
target of distinct upper half-plane points at most
$B_b$ polynomials occur, and each uses exactly one
subset with that image if all orderings are allowed.
Averaging the $b!$ orderings gives the displayed
factor.

Apply (16), dividing by $J$. For the first bound
in (15), integrate with
$f=product_(i in I) y_i^(-1)$ on the target region.
Each coordinate costs at most
$
                    2R log(R/epsilon).
$
For the second bound note that
$
       (y_* /R)^(b delta) <= product_(i in I) (y_i/R)^delta.
$
The corresponding integral costs at most $2R/delta$
per coordinate. This proves both estimates in (15).

For instance the two-dimensional case loses only
one logarithm down to arbitrary positive height above
the real axis, even when other pairs of roots approach
each other. There is no sensitivity to a small
Jacobian in the phase coordinates.

#pagebreak()
= Complex evaluations for the Coulomb exponent

For $alpha=3/2$, allow the added evaluation nodes in
(11) to include $m$ nonreal conjugate pairs, with
conjugate values prescribed. Require $Q$ nonzero at
these nodes and allow either square root there, paired
by conjugation. The following weaker bound suffices.
$
                 (n+r+2m)^(2a) (2a)^(2m).               quad (19)
$
It counts polynomials, allowing any choices of the signs.
The same interpolation identity reduces this to full
moments with real nodes and conjugate pairs, conjugate
coefficients, and conjugate choices of square roots.
Discard any zero coefficients. The real nodes still
include the original $t_1$.

Use the ordered system on $a$ complex slots, unrestricted.
For each nonreal pair $v,overline(v)$ adjoin one variable $Z_v$
satisfying
$
 Z_v^2=product_i L_(i)(v) overline(L_(i)(overline(v))) !=0 .
$
This smooth finite cover is oriented by the base.
Use weights $W_v=c_v/Z_v$ and $W_(overline(v))=overline(W_v)$
in (3), with exponent one at all real nodes. Here the
$c$'s denote the augmented coefficients.
This gives precisely the required weights at a positive
solution with simple roots, up to a common positive
scalar. In fact the product polynomial in the displayed
equation is $Q$ divided by $Q(t_1)$ when the slots
supply the upper roots.

Differentiating the square-root equations gives (4)
again, since conjugation permutes the nodes and their
weights. The proof uses both $g_i=0$ and its conjugate.

#pagebreak()
= Bounding the degree with the extra radicals

The generic regularity proof on page six still works.
Use real and imaginary parts of each extra coefficient.
The complexification of this real coefficient space
allows independent columns at conjugate nodes, since
the coordinate change from real and imaginary parts
is invertible. The row argument is unchanged. Thus all
ordered zeros have positive orientation generically.

Homotope only the exponents at the real nodes to zero.
The compactness argument on page four still applies.
Indeed divide each form by $rho_i=sqrt(1+abs(y_i)^2)$.
In terms of the resulting normalized forms, after
harmless row scalings, the weights at real nodes have
the current exponent $lambda in [0,1]$ and the extra
weights using normalized square roots acquire a factor
$(product_i rho_i)^(lambda-1)<=1$. An unbounded
maximal weight still gives a dominant term at some
vanishing evaluation, using its conjugate if necessary.
If all weights stay bounded, no real evaluation can
vanish. This excludes infinity by the evaluation at
$t_1$. Thus all $rho_i$ stay bounded, excluding vanishing
complex evaluations as well.

At the endpoint take a small regular target for the
ordered map on this cover to compute its degree inside
the chosen compact neighborhood. Clear the denominators
in row $i$ by all its linear evaluations and all $Z_v$
and $overline(Z_v)$. This gives $2a$ real polynomial
equations of degree at most $n+r+2m$, together with
$2m$ graph equations of degree at most $2a$. The counted
solutions remain simple since all denominators and the
vertical graph Jacobian are nonzero. Bézout, after
complexifying the real coordinates, gives (19).

#pagebreak()
= Persistence and the one-row constraint

The generic bound just proved suffices for arbitrary
data. The partial fractions on pages two and ten are
valid with the new nodes as well. A repeated upper root
would again force $T_i=0$. For the local argument on
pages eleven through fourteen replace the positive
$abs(A'(t_j))$ at a nonreal node by the chosen local
square root of $A'(v) overline(A'(overline(v)))$. In particular
the binomial expansions use the same factors at $v$,
with the second polynomial conjugated in coefficients.
The leading terms and the proof of positive local degree
are unchanged, using conjugate weights at paired nodes.
Hence any finite selection persists under perturbations
of the augmented coefficients in this real parameter
space, which proves (19). No transversality at the
original coefficients is required.

Return now to $Gamma_1$ and $alpha>1$. Write
$A_1=[T^(d-1)] Q$ and $s=M_(d-1)$. Expanding (14) at
positive infinity gives
$
 frac(d Phi_Q (T),d s)=T^(d(alpha-1))
       (1+frac((alpha-1)A_1,T)+O(T^(-2))).
$
Thus $A_1$ can be extracted from a *derivative* of
the phase. This need not be a monotone observable.

Indeed use sites $(t_j,t_j^2,0)$ on the parabola and
$alpha=3/2$. At $x_3>0$ the field vanishes exactly for
$
  Q=T^4+(1-2x_2)T^2-2x_1 T +norm(x)^2
                                quad "in" Gamma_1 .
$
The third field component forces $M_0=0$ and the
other two then force $M_1=M_2=0$. Thus one must
intersect the quartic residual with $A_1=0$, and
require the recovered $x_3^2$ to be positive. See
page thirty-three for the formal reduction.

#pagebreak()
= A turn at an actual physical solution

Take $d=4$ and
$
  (t_j)=(-2,-1,1/5,1,3), quad Q_0=T^4+T^2+1, \
              c_j=frac(t_j Q_0 (t_j)^alpha,D'(t_j)).
$
At $Q_0$ one has $N=T$, hence a good point on $Gamma_1$
at $s=1$, giving $x=(0,0,1)$ for the physical exponent.
Locally write $N=s(T-z)$, $U=D/Q$, $D_4=[T^4]D$.
Use primes on $z,A_1$ for derivatives along $s$ and
$U_T$ for the ordinary argument derivative. Evaluating
(12) at $z$ and comparing the terms of degree four gives
$
       s z'=-U(z), quad
       alpha s A_1'=D_4-A_1+z-U(z).
$
Here $D_4=D(0)=-6/5$. At our point $z=0$ and
$A_1'=0$. Dividing (12) by $T-z$ after substituting
$s z'=-U(z)$ gives
$
           alpha s dot(Q)(z)=Q(z)(U_(T)(z)-1)
$
for variation at unit speed in $s$. Differentiating
the equation for $A_1'$ therefore gives at $s=1$
$
 A_1''=frac(1+1/alpha,alpha) D_4 (U_(T)(0)-1)<0 ,
$
since $U_(T)(0)=D'(0)=29/5$.

Thus a strict turn occurs on a single good arc, even
though all real phases increase there. No fixed positive
combination of them, or integral against a fixed positive
measure with finite values, equals this coefficient
on the arc. The area control does not bound how often
the tangent condition occurs at a particular level.


#pagebreak()
= How the Lean proof counts a split root

Fix a solution $y$ of (3). Freeze its weights $W_j$.
Let $l_i$ be the order at $y_i$ of the rational function
$u mapsto sum_j W_j/(1+d_j u)$. At upper slots these
are exactly the orders in (2), since the coordinate
change is locally invertible and changes the row
by a nonvanishing factor.

#link(pm+"Projective/Isolation.lean")[Uniform isolation]
applies while shrinking the exponents to zero and
adjusting the coefficients to keep $W$ fixed at $y$.
At zero exponents the rows separate. Factoring out
each power and deforming the remaining nonvanishing
factors to constants yields a product of power maps.
By #link(pm+"Projective/Split.lean")[local degree],
every sufficiently small ball about $y$ contains exactly
$product_i l_i$ regular solutions for all sufficiently
close regular data. First fix the ball, then perturb.

That product counts *all* ordered solutions in the
ball. To count just the injective ones, prescribe any
partition of the slots into blocks of equal values.
A block crossing different original values is impossible
in a small ball. Within each group of identical original
values, identify slots and add their exponents. The
weights stay unchanged and the local count now has
one factor per block. These are the same counts as
for #link(pm+"Projective/Perturb/Words.lean")[labelled slots]
$(y_i,k_i)$ with $1<=k_i<=l_i$ subject to the prescribed
equalities. Subtracting coarser patterns gives equality
also for distinct letters.

Take all orderings for each polynomial in a finite
sample. A single regular perturbation works in disjoint
balls for all these orderings and all identifications.
#link(pm+"Projective/Allocation.lean")[Choosing the labels]
for each distinct value and ordering the resulting
distinct letters costs exactly $a! product_u binom(l_u,m_u)$.
Dividing the global falling factorial by $a!$ gives (2).


#pagebreak()
= Sharpness with the nodes fixed

#link(pm+"Projective/Sharp/Prescribe.lean")[Prescribing a polynomial.]
Put a simple zero of $P$ in each gap across which
the signs agree, and no others. Set $D=product_j (T-t_j)$.
Since the signs of $D'(t_j)$ alternate,
$v_j=frac(P(t_j),D'(t_j))$ has exactly the prescribed signs
after choosing the sign of $P$. For $0<=k<V$,
$
             sum_j v_j t_j^k = 0
$
by the coefficient of $T^(n-1)$ in Lagrange interpolation,
as $deg P=n-1-V$. Thus for any positive monic $Q$ of
degree $2a<=V$, taking $c_j=v_j Q(t_j)^alpha$ realizes
$Q$. Conversely, if $V<2a$ even a single solution is
impossible. This equivalence holds for all real $alpha$,
by reweighting a putative solution to exponent one.

#link(pm+"Projective/Sharp/Center.lean")[Concentrating the orders.]
For $w>=a$, use $w$ copies of a chosen upper slot $z$
at exponent one. The preceding construction gives frozen weights
whose row has order at least $w$ at $z$. Pass to $a$
copies and exponent $alpha>=1$, adjusting each coefficient
so these same weights occur there. This preserves signs.

#link(pm+"Projective/Sharp.lean")[Splitting.]
Page thirty gives at least $a! binom(w,a)$ injective
upper tuples for nearby generic coefficients, in any
prescribed neighborhood of $(z,...,z)$. These give genuine
solutions of (1). Indeed for a product of $m$ distinct
forms including the conjugates, write $S_k$ for the sum
of $W_j d_j^k$ divided termwise by that product. Removing
one factor of slope $y_i$ gives $S_k+y_i S_(k+1)$.
Two distinct slopes and induction on $m$ force all rows
through $m-1$ to vanish. The base case is (3).
Translation recovers (1). Each polynomial costs at most
$a!$ orderings. The count is exact and persists under small
changes to nodes, strengths and exponent within range.

#pagebreak()
= How many shared upper roots are possible?

Let $d=2a$. On $Gamma_2$ mark an upper root $u$ common
to $Q$ and $N$ of page seventeen. Count pairs $(Q,u)$,
even when several marks belong to the same polynomial.
#link(pm+"Projective/Marked/Bound.lean")[The bound in Lean] is
$
         sum_((Q,u)) m_u product_v binom(l_v,m_v)
                           <= a binom(w,a).
$
Here $v$ ranges over the distinct upper roots of $Q$ and
$m_v$ is its multiplicity. Compute the orders $l_v$ as
on page two, with the coefficients replaced by
$
          c'_j=c_j frac(abs(t_1-u)^2,abs(t_j-u)^2).
$
Indeed $N(u)=0$ makes the first two adjusted moments
vanish by taking real and imaginary parts. Multiplying
by the quadratic $abs(T-u)^2$ on the real line recovers
the remaining rows recursively. The adjusted data solve
(1), so every factor in the sum is positive.

The coefficients change with $u$. To apply a single
count, choose a slot for the mark and increase that
exponent in (3) by two. Its weights agree exactly with
the adjusted ones. Apply the ordered bound once per
slot. Adding over slots and dividing by $a!$ gives the
factor $m_u$, since the mark can occupy any occurrence.
In particular this also bounds the marked pairs on
$Gamma_1 subset Gamma_2$.

#link(pm+"Projective/Marked.lean")[Sharpness on $Gamma_2$.]
Page thirty-one works for unequal nonnegative slot
exponents, in particular for this distinguished slot.
For distinct upper tuples the adjusted equations hold.
Undoing the quadratic division gives $N(u)=0$ and all
$d-2$ required rows. At most $(a-1)!$ tuples give the
same pair. Thus the bound on the *number* of pairs is
attained for every prescribed sign pattern and node set.
This does not settle the number of ordinary turns on
the good part of $Gamma_1$.

#pagebreak()
= The physical quartic in Lean

For the sites on page twenty-eight take $alpha=3/2$.
Write $A_k=[T^k]Q$ on this page. A monic quartic on
$Gamma_1$ gives an off-plane equilibrium precisely when
$
    A_3=0, quad H=A_0-(-A_1/2)^2-((1-A_2)/2)^2>0.
$
The two points are $(-A_1/2,(1-A_2)/2,plus.minus sqrt(H))$.
#link(pm+"Parabola/Fiber.lean")[Lean checks the exact factor of two]
for every further restriction on $Q$, including on
infinite sets. Thus prescribing a single real phase at
any nonnode gives
#link(pm+"Parabola/Count.lean")[at most $2 binom(floor(n/2),2)$ points].
There are also at most $4 binom(w,2)$ points at which
$Q$ and $N$ have a common upper root.

*Every such common root forces degeneracy.*
Write $Q(T)=abs(T-u)^2 abs(T-z)^2$ on the real line
with $u$ the shared upper root. The adjusted weights
$nu_j / abs(t_j-u)^2$ for $nu_j=c_j Q(t_j)^(-3/2)$
annihilate all three spatial equations by page
thirty-two. Take a direction $v$ with
$
     (x-(T,T^2,0)) dot v=abs(T-z)^2 .
$
Indeed $v_1=2 re z$, $v_2=-1$, and $x_3!=0$ determines
$v_3$ by comparing constants. Differentiating the force in
this direction gives a mass term $(sum_j nu_j)v=0$
and $-3$ times the adjusted force. The latter also
vanishes. #link(pm+"Parabola/Hessian.lean")[The Hessian therefore has a kernel],
including for a repeated factor $z=u$.

Thus for nondegenerate off-plane points the remaining
issue is the number of ordinary crossings of $A_3=0$.
See #link("maxwell-projective-turns.typ")[the coefficient and turn bounds] for
conditional results on paper.

#pagebreak()
= A real root on the boundary of positivity

Allow $Q>=0$ on the real line while keeping $Q(t_j)>0$
at every node and requiring $M_0=...=M_(2a-2)=0$.
Mark any real zero $u$ of $Q$.
#link(pm+"Projective/Boundary.lean")[Lean counts these pairs] with
$
               #math.op("card") {(Q,u)} <= n(n-1)^a .
$
We need no spacing or size assumptions on the input data.
The polynomial can have other real roots.

By nonnegativity real roots occur with even multiplicity.
Use $a$ conjugate pairs, putting the mark in the first
slot. Define
$
    nu_j=frac(c_j,Q(t_j)^alpha), quad
    W_j=frac(nu_j Q(t_j),t_j-u) .
$
For every slot $z$ we have $sum_j W_j / (t_j-z)=0$.
Indeed $Q(T) / ((T-u)(T-z))$ is a polynomial of degree
$2a-2$. At $z=u$ use both copies of the mark.

Raise the exponent of the first slot by one in (3).
This inserts the inverse *absolute* distance to $u$.
To recover $W$ up to a common scalar, reverse the signs
after one cut in the ordered list. There are $n$ such
possibilities, since the two outside cuts agree up to
simultaneous reversal. All exponents remain nonnegative.

Use #link(pm+"Projective/Total.lean")[the full ordered degree] for each cut.
Without the real-arc subtraction the total of the
products of row orders is $(n-1)^a$. Indeed a regular
fiber counts each tuple once, and the local count from
page thirty remains valid at real roots, including
collisions. Compactness ensures all nearby zeros are
accounted for. A tuple recovers both $Q$ and the mark.
This proves the bound even charging one full product
of row orders per pair. It counts boundary points,
leaving the oscillation inside the positive region open.
