#set document(title: "An inverse-distance chart for planar Coulomb arrays")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.0pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[annulus averaging]
#let av = math.op("Avg")
#let ord = math.op("ord")
#let re = math.op("Re")

= An inverse-distance chart

Take $n>=5$ sites $p_i in RR^2$ with $norm(p_i)<=2$.
Let $H>=log(n+2)$ and assume
$
       e^(-H)<=abs(q_i)<=1, quad
       abs(det(p_i-p_k,p_l-p_k))>=e^(-H)
$
for all distinct $i,k,l$, using the double area of
each triangle. Write $P$ for a bound $exp(C H)$,
increasing the absolute constant when needed.
Vary one strength $b_j=q_j z$. Allow all other
strengths to be complex, with
$
            1/(2 n)<=abs(b_i/q_i)<=2n quad (i!=j).
$
For complex positions $(x,Z)$ with $x in CC^2$ put
$
 D=x dot x+Z^2, quad
 Q_i=norm(p_i)^2-2 p_i dot x + D
$
using bilinear products. Take all signed radicals
with $r_i^2=Q_i!=0$. Use the three equations
$
      sum_i b_i (1,p_i)/r_i^3=0.                             quad (1)
$
These are equivalent to the field equations for
$Z!=0$ by the normal component and then the two
tangential components. At $Z=0$ we retain all three
equations, so we are studying the continuation of the
off-plane problem. For general in-plane roots see
#link("maxwell-plane-chart.typ")[the planar estimate].

We construct a finite cover in the variable $v=1/r_j$
on a disk about zero of radius $1/P$.
The strength parameter $z$ is holomorphic and bounded
by $P$ on this cover. We also bound a weighted
degree for signs, including at zero. There is no
restriction on cocircularities.

#pagebreak()
= The projection and estimates

Fix a cyclic order with at most $kappa>=1$ crossings
of every set
$
 {i:abs(a norm(p_i)^2-2p_i dot x+D)<=R}
$
for complex $a,x,D$ and real $R>=0$. Remove both
edges incident to $j$. The remaining edges form a
path on the $m=n-1$ labels $I$ other than $j$. Put
$
       Y_j=product_(i arrow.r l) frac(1+r_i/r_l,2).
$
One can also close this path into a cycle on $I$.
Use projected data
$
         (v,x,D,(rho_i)_(i in I),z), quad rho_i=r_i/r_j .
$
The projection forgets only the square root $Z$ of
$D-x dot x$. That last cover has degree two and
introduces at most a factor two in the counts.

*Estimate.* There is $delta=exp(-C H)>0$ such that
the chart below is proper and finite over $abs(v)<2 delta$,
including $v=0$. It gives all the projected solutions
with $v!=0$ and contains a possible extra boundary
at infinity. This boundary is absent for generic
fixed $(b_i)_(i in I)$. On the chart,
$
 abs(1/rho_i),abs(z)<=P, quad abs(Y_j)<=exp(C kappa H).      quad (2)
$
Inverse ratios and path ratios extend through
the boundary. For every fixed $v$ in the disk,
$
             sum_"fiber" abs(Y_j)^2<=exp(C kappa H)          quad (3)
$
including the local multiplicities of the fiber
equations. Thus the count at $abs(Y_j)>=epsilon$
is at most $epsilon^(-2) exp(C kappa H)$.
The same chart and bound work over $lambda=v^2$,
before taking the square root. On normalized curves
one can count with local degrees, as explained on
page seven. The estimates are uniform in all the
stated complex strengths.

#pagebreak()
= Eliminating one strength

Since $v^2 Q_j=1$, write $y=v^2 x$ and
$
     d_i=norm(p_i)^2-norm(p_j)^2, quad e_i=p_i-p_j, \
     g_i=v^2 Q_i=1+v^2 d_i-2 e_i dot y .
$
For $v!=0$ the two coordinates of $y$ determine
$x,D$ by these identities. With $rho_i^2=g_i$,
(1) becomes
$
    sum_(i in I) frac(b_i e_i,rho_i^3)=0, quad
    z=-sum_(i in I) frac(b_i,q_j rho_i^3) .                   quad (4)
$
Indeed subtract $p_j$ times the first scalar row from
the last two rows.

Use homogeneous coordinates $[h:u]$ for $[1:y]$
and put
$
 G_i=h(1+v^2 d_i)-2 e_i dot u, quad S=norm((h,u)).
$
Choose any $k in I$. In the chart $G_k=1$ take $w$
with $h=w^2$, and take $sigma_k=1$, $sigma_i^2=G_i$
with all $G_i!=0$. Impose
$
 sum_(i in I) frac(b_i e_i,sigma_i^3)=0, quad
                 z=-w^3 sum_(i in I) frac(b_i,q_j sigma_i^3).
                                                                  quad (5)
$
For $w!=0$ we have $w=1/rho_k$, $sigma_i=rho_i/rho_k$
and conversely. Thus there is no extra choice of sign
in passing from (4) to (5). At $w=0$ the second
equation gives $z=0$.

Only the first two scalar equations in (5) cut out
the cover. Keep as coordinates $w$ and one component
$l$ of $u$, with the local signs. The other component
is determined by $G_k=1$ using any nonzero coordinate
of $e_k$.

#pagebreak()
= Three entries cannot be small

The homogeneous distance values satisfy on the cover
$
              S/P<=abs(G_i)<=P S quad (i in I).              quad (6)
$
Here is a proof that works even if the strength annuli
on page one are enlarged by another factor $n$ in
both directions. At any three indices in $I$ the map
from $(h,u)$ to their $G_i$ at $v=0$ has inverse norm
at most $P$. Its determinant has modulus four times
the double area at those sites by subtracting the
first row. For $abs(v)<2delta$ with $C$ sufficiently
large, the change in the map has norm at most
$C' abs(v)^2$ with an absolute $C'$. Thus the inverse
bound persists with a factor two.

Consequently the third smallest modulus among the
$G_i$ is at least $S/P$. Solve the two scalar rows of
(5) for the coefficients
$b_i/sigma_i^3$ on the two smallest labels.
The inverse two by two matrix with columns $e_i$
has norm at most $P$ by the area using those two
labels and $j$. The contributions of all other
labels are bounded by $P S^(-3/2)$. The two coefficients
are therefore at most $P S^(-3/2)$ too. Their numerators
are bounded below by $1/P$. This proves (6), the upper
bound being immediate.

In particular $1/P<=S<=P$ in the chosen chart.
The chart includes every possible limiting projective
position, because $G_k/S$ stays away from zero. All
of $w,u,sigma_i,1/sigma_i$ are bounded by $P$.
Thus $1/rho_i=w/sigma_i$ extends holomorphically
and the same holds for $z$. The ratios in $Y_j$
are $sigma_i/sigma_l$. We check the size of their
product on page six.

#pagebreak()
= Properness and multiplicities

By (6) the inverse images of compact parameter sets
are compact, also when the other strengths vary in
the enlarged range. The equations are closed within
the bounds just proved. Every fiber at fixed strengths
and fixed $v$ is a compact analytic set in affine
space, hence finite by the maximum principle on
positive-dimensional components.

Locally over the two coordinates $w,l$ the radical
equations defining the $sigma_i$ are nonsingular.
The two rows now have isolated zeros with their
ordinary holomorphic intersection multiplicities.
These multiplicities are conserved under small
changes of parameters. Equivalently, take disjoint
small neighborhoods of the zeros with no boundary
zeros and use the local degree on each neighborhood.
Properness excludes additional zeros outside them.
In particular sums of any continuous weight over
the points with these multiplicities vary continuously.
Any weight with subharmonic restriction to local
holomorphic branches gives a subharmonic sum in one
parameter, as detailed next.

On a one-parameter disk the total solution space is
locally cut out by two equations in a smooth space
of dimension three. Each component has dimension
at least one and the projection is finite. Each is
therefore a curve, with no component mapping to a
point. Take its reduced normalization. Locally the
maps are power maps, so away from a discrete set the
solutions follow holomorphic branches. The local
multiplicity in a moving fiber is constant along
each such separate branch by conservation of number.
Hence the sum is subharmonic away from the discrete
set. At those points use continuity and removable
singularities. This argument allows persistent multiple
zeros. It applies also on a line varying one strength
with $v$ fixed.

For a crude count at fixed $v$, use coordinates
$w,l$ and $m-1$ radical variables. There are $m-1$
quadratic equations and two rows of degrees at most
$3m$ after multiplying by the product of the radical
cubes. Bézout bounds the sum of isolated multiplicities
by $2^(m-1)(3m)^2$. Clearing does not change the
local equations where the radicals are nonzero.

#pagebreak()
= A path on the remaining labels

The path crosses each threshold of $abs(G_i)$ at
most $kappa$ times by page two. Closing the path
does not increase this bound, since a crossing of
the new edge requires a crossing of one of the two
original edges it replaced. Integrating the crossing
bound and using (6) gives
$
 sum_(i arrow.r l) abs(log abs(G_i)-log abs(G_l))
                                               <= C kappa H .
$
Each factor in $Y_j$ has modulus at most
$max(1,abs(sigma_i/sigma_l))$, proving (2).

Average over independent uniform signs $s_i$ for
$i in I$. Changing $b_i$ to $s_i b_i$ gives a
multiplicity-preserving bijection by
$
           sigma_i mapsto s_i s_k sigma_i, quad
                   w mapsto s_k w .
$
The edge signs $s_i s_l$ are independent for the
path, and for the cycle are conditioned on product
one, costing at most a factor two for a nonnegative
average. Thus on each lift
$
  av_s abs(Y_j (s sigma))^2
      <= 2 product_(i arrow.r l) frac(1+abs(G_i/G_l),4)
      <= 2^(2-m) exp(C kappa H) .
$
The crude count from page five gives a bound $exp(C kappa H)$
for the strength-sign average of the full weighted
sum in (3) throughout the enlarged annuli.

By page five the weighted sum is separately
subharmonic since $Y_j$ is holomorphic on each branch.
Apply the pair comparison on pages eight and nine
of #ann, on the annuli of relative radii $1/n,n$
about the original $b_i$. More explicitly remove
the strength-sign averages one at a time by bounding
the value at the central multiplier one by
$1+4/(n+1)$ times the upper bound for the two-sign
mean on that annulus. The whole loss is at most
$e^4$. This proves (3) at every allowed input.

#pagebreak()
= The normalized cover

With the $b_i$, $i in I$, fixed, take the normalization
of the reduced curves of page five over the $v$ disk.
Equivalently restrict the algebraic normalizations to
that disk. There is a proper finite cover, branched
at most at finitely many values by algebraicity.
A component with generic fiber multiplicity $e$
contributes $e$ times its local mapping degrees to
the fiber multiplicities. Indeed on a nearby generic
fiber the local power maps account for these degrees
and conservation of number gives the claim at a
branch value or intersection. Thus (3) also applies
if one just uses the local degrees without $e$.
Nothing in the proof changes over the disk
$abs(lambda)<4 delta^2$ with $v^2$ replaced by
$lambda$.

For generic fixed other strengths no point with
$w=0$ occurs at any $v$. In fact the chart equations
at $w=0$ are independent of $v$. Before imposing
the two force rows they have just one free coordinate
$l$ with finitely many signs. At any such point the
two rows have rank two in $(b_i)_(i in I)$ by the
columns on any two distinct nodes. The incidence
therefore projects into a proper algebraic subset
of the strength space by dimension. At $v=0$ and
$w!=0$ imposing $z=0$ adds a third independent
row in these strengths since any three sites of
$I$ are noncollinear.
Since there are two free coordinates, this too is
excluded for generic fixed other strengths.

For $v w!=0$ the formulas of page three identify the
cover with the projected problem. The omitted square
root $Z$ can be adjoined on each normalization. The
quantity $D-x dot x$ is meromorphic there, so this
requires at most a double cover, with the usual
possible branching at zeros and poles. If it vanishes
identically on a component, that component contributes
no off-plane points. One may restrict throughout
to any collection of branches obtained by continuation
from off-plane solutions.

#pagebreak()
= Two primitives

On these curves use the potential
$
      V=v(q_j z + w sum_(i in I) b_i/sigma_i), quad
      U=V-q_j v(z-1).
$
These are holomorphic even at $v=0$ or $w=0$, with
$
       abs(V),abs(U)<=P abs(v), quad U(0)=V(0)=0 .
$
On the normalization,
$
       dif V=q_j v dif z, quad dif U=-q_j (z-1) dif v .        quad (7)
$
For $v w!=0$, differentiate the sum of charges
divided by their radii. The position terms are
$
           -1/2 sum_i frac(b_i,r_i^3) dif Q_i=0
$
by (1), since $dif Q_i=dif D-2 p_i dot dif x$. This proves (7) there and thus
on all branches by continuation. On a component
with $w=0$ identically one has $z=V=0$ and
$U=q_j v$, which verifies the identities directly.

The chart gives a uniform detector comparison as
well. For each $l!=j$ the function $1/g_l=w^2/G_l$
is holomorphic and bounded by $P$. This holds also
with $g_j=1$. Thus $v^2/g_l$ extends through the
whole chart. Whenever $abs(z)>=1/(2 n)$, (5) gives
$abs(w)>=1/P$. In particular all $abs(rho_l)$ are
between $1/P$ and $P$.
Restoring the two deleted edges in the path of
page two therefore gives a full cycle product of
modulus at most $P abs(Y_j)$.

One may also record a comparison at any point of
a branch. Join that point to the fiber of zero by
lifting the radial segment in the base disk. Properness
and local power maps give a continuous piecewise
analytic lift, using local power parameters at branch
values. Then
$
          abs(U)<=abs(q_j) abs(v) sup_"lift" abs(z-1).
$
This follows by integrating the second identity
from zero. It is a bound on a path, with no lower
bound on $abs(z-1)$ at a single point. In particular
the degree estimate (3) alone does not control
logarithms of the reciprocal of that difference.
#pagebreak()
= Entering from a different inverse distance

Suppose now that $1/(2n)<=abs(z)<=2n$ as well.
For actual lifts of (1) write $v_l=1/r_l$. If
$abs(v_k)<=2 delta$ for any label $k$, then
$
       1/P <= abs(v_l/v_k)<=P quad "for every "l .             quad (8)
$
Thus for a sufficiently small threshold $1/P$
on $abs(v_k)$ the whole lift lies in the $j$ chart.
This observation uses the full annulus bounds.

Indeed use the chart with the role of $j$ assigned
to $k$. No coefficient is outside the required annuli.
Page eight applies since $abs(b_k/q_k)>=1/(2n)$,
so all radical ratios relative to $k$ have modulus
between $1/P$ and $P$. This proves (8), uniformly
in the choice of either label.

At any such lift in the $j$ chart the identity
$v_k^2=v^2/g_k$ holds with the conventions on page
eight. In particular a neighborhood of infinity
defined using one fixed label works throughout
the changes of the varied strength.

== Size of the bounds

The crossing bound can be taken $O(sqrt(n))$ for
arbitrary planar sites and bounded on a fixed number
of bounded-degree rational carriers. The argument
on page five of
#link("maxwell-plane-chart.typ")[the planar estimate]
applies unchanged, since the threshold tests on page
two are real polynomial tests of degree at most four
in two coordinates. In particular (3) is polynomial
for sites $(t_i,t_i^2)$, $abs(t_i)<=1$, with inverse
polynomial parameter gaps and strength margins.
Indeed the double triangle areas are the moduli of
the products of the three parameter differences.
