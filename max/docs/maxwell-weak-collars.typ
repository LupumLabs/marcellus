#set document(title: "Coulomb sphere collars without a strength margin")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.66em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let cw = link("maxwell-critical-windings.typ")[winding estimate]
#let sc = link("maxwell-sphere-collars.typ")[sphere estimate]
#let pv = link("maxwell-packet-curves.typ")[packet count]
#let mt = link("maxwell-majority-transfer.typ")[majority argument]
#let ps = link("maxwell-packet-surface.typ")[packet surface]
#let pd = link("maxwell-projection-disks.typ")[projection disks]
#let gl = link("maxwell-green-levels.typ")[Green levels]
#let cap = link("maxwell-cone-capacity.typ")[capacity argument]
#let ii = math.upright("i")
#let dc = $dif dif^c$
#let card = math.op("card")
#let grad = math.nabla
#let dist = math.op("dist")
#let osc = math.op("osc")
#let poly = math.op("poly")
#let dbar = math.overline(math.partial)

= Coulomb sphere collars without a strength margin

Fix real sites in three dimensions and restrict their
Coulomb potential to a sphere. Consider its two angular
stationarity equations, continued to complex points
with a choice of distance signs. We estimate the number
of zeros and the size of the sets where both equations
are very small, away from complex poles. We allow arbitrary ratios of nonzero
strengths, including for the latter estimate.

The sphere radius needs separation from a finite list
of exceptional values. With inverse polynomial gaps in
the hypotheses below we obtain a subexponential count
in any packet of signs. This includes the positive
packet on the real sphere.

A difficulty with using the #cw directly is that even
a small cost in terms of the logarithm of the weakest
charge need not give a useful bound. Deleting these
charges also poses a problem. They can be large near
their own poles. Where they are small, simply ignoring
their signs in an integral can still cost a factor two
per charge.

We give a paper proof. It uses one group of charges
for a field equation on the sphere and a possibly
smaller group for a test on the signs. The near poles
of charges outside the first group require a different
treatment from those inside it.

#pagebreak()
= Data and conclusion

Use the data on pages two and three of the #cw.
Thus $p_1,...,p_n$ have norms at most two, $n>=1$,
and all site gaps and triangle double areas including
the origin are at least $e^(-L)$. Write
$
         N=n+2, quad H>=L>=log N, quad J=L+H.
$
Let $e^(-H)<=abs(s)<=e^H$ and require the radius
separations on page two there. For real positive $s$
these mean distance at least $e^(-H)$ from

+ each $norm(p_j)^2$,
+ every $(a plus.minus ii r v) dot (a plus.minus ii r v)$
  from the circumcenter $a$, radius $r$ and real unit
  normal $v$ of a triangle among the $p_j$.

Use bilinear products and Hermitian norms. Take
$0<abs(q_j)<=1$ and $abs(q_m)>=e^(-L)$ for one label
$m$. Put $Y=(X,tau)$ and work on the smooth surface
$
 X dot X=s tau^2, quad G_j=(s+norm(p_j)^2)tau-2 p_j dot X,
 quad w_j^2=G_j!=0, quad w_m=1.
$
Here $G_m=1$ fixes homogeneous scale. Set
$
        F=sum_j q_j (X times p_j)/w_j^3, quad
                d_j=-log abs(G_j).
$
A packet gives one half-plane through zero for each
root, open or with the half-open convention of the
#cw.

*Theorem.* For any one packet, count the zeros
of $F$ with $max_j d_j<=100 J$. Their number
is at most
$
                 E=exp(C N^(5/6) J^C) .                      quad (1)
$
Here and below $C$ denotes a sufficiently large
absolute constant which can increase. On the
real sphere with $s>0$ this counts all physical
zeros since $abs(s-norm(p_j)^2)>=e^(-H)$ gives
$norm(x-p_j)>=e^(-H)/(sqrt(s)+2)$, and the
radical ratios are normalized at $m$. We prove a uniform
integral estimate that also gives the projection
bound of the #sc with the dependence below.

#pagebreak()
= Integral and localization

Use $dif^c=ii (overline(partial)-partial)/(2 pi)$
and exterior products of forms. For $P>=1$ let
$
 f=frac(1,2)log lr(( norm(Y)
            ( norm(F)^2+e^(-2P) sum_j abs(w_j)^(-2)))) ,
             quad T=dc f .
$
Given an invertible linear map $A$ on $CC^4$ with
$norm(A)<=1$, $norm(A^(-1))<=e^U$, $U>=1$, write
$
 beta=dc log norm(Y)+dc log norm(A Y), quad S=T+beta .
$
We will prove on each packet $cal(P)$ that
$
  integral_(cal(P) inter {f<=0, max_j d_j<=100 J})
        ((1-f) beta+T) S <=U E .                              quad (2)
$
For the projection statement take the data of page
three of the #sc with our strengths and geometry.
On the chart there, $norm(w)<=r/10$, $r=e^(-D)$,
any interval in the real or imaginary projection of
$norm(h(x(w)))<=e^(-P)$ has length at most
$
                 r exp(-P/(E D)) quad "if" P>= E D .         quad (3)
$
Here $w$ in (3) is the pair of tangent coordinates,
and $D>=C_0 (L+abs(log s))$ as in that result.

By pages four and six to eight of the #cw, for
$norm(F) norm(Y)^(1/2)<=4$ we have
$
 norm(Y)+sum_j (abs(G_j)+abs(q_j)/abs(w_j)^3)<=e^(C J),
    quad card{j:d_j>C J}<=2 .                                quad (4)
$
The same estimates hold for any subarray containing
$m$, including for the geometry of the omitted forms.
The harmless change of threshold follows by the
same proof. Thus each $f<=1$ is compact, but the
upper bounds for individual $d_j$ here could be huge.

#pagebreak()
= Strategy of proof

We build a single test on the region of very small
field. The test is plurisubharmonic, meaning that it
satisfies the submean inequality on holomorphic disks.
It is at least one on the input packet with
$max_j d_j<=100 J$, bounded by $E$, and supported
in only $E$ packets. The field
precision needed is itself at most $E$, independently
of the $q_j$. The last step will be integration by
parts. We will use the convexity of
$
               (a,b) mapsto a^2/b quad (a>=0,b>0)             quad (5)
$
several times. This function increases in $a$ and
decreases in $b$.

Here are the main steps.

+ On the part with polynomial bounds on the $d_j$,
  the winding test gives a plurisubharmonic weight
  for the visible signs. We use controlled motions on
  the whole surface and a small power of a cyclic
  product.
+ Model the near zeros by one scalar equation with
  a polynomial number of roots locally in each ruling.
  For the remaining signs apply the #mt to groups
  of these roots. The visible weight enters the
  priority through (5). This requires a version of
  the #gl for polynomially small probabilities.
+ We can make the test vanish when the pole of a
  charge omitted from the model gets too close.
  For a pole used by the model we need to continue
  the test further. At that depth one equation on
  the exact pole conic confines motion to small disks.
  All but two signs are then fixed on each piece.

Write $M=N+J$, and use $poly(M)$ for varying
polynomials with absolute constants. This notation
will only bound sizes or logarithmic precisions,
never numbers of individually chosen signs in a
product. We spell out the order of choices below.

#pagebreak()
= Two facts about one variable

We use the following consequences of the #pv and
pages ten and eleven of the #cw. Suppose a function
is a sum of $O(n)$ rational terms of bounded degree,
each multiplied by the inverse cube of a root of a
bounded degree rational function on the sphere.
We also allow a bounded common rational factor of
bounded degree, or an extra constant. On a disk
avoiding the poles where each chosen root is in a
fixed half-plane, every nonconstant branch takes
any value at most $N^C$ times, with multiplicity.
Indeed reduction to square-free parities leaves
total degree and common polar degree $O(N)$ in
the packet count. A bounded degree change of
parameter is allowed with another absolute constant.

We recall two details for quantitative use. First,
on such a disk the log supremum on the half disk
exceeds that on the inner eighth by at most $N^C$.
This is the Jensen and Poisson argument on page ten
of the #cw. It works for a nonzero constant too.
Second, on a unit disk with upper bound $e^b$, a
value at least $e^(-b)$ in the inner eighth and
at most $k$ zeros, one has on the half disk
$
            abs(g)>= e^(-C b)
                   product_(l=1)^(k') frac(abs(z-z_l),2)      quad (6)
$
where we use the $k'<=k$ zeros
in radius $3/4$. Divide out their unit disk Blaschke
factors and apply Harnack to the negative log
modulus of the normalized quotient.

To propagate lower bounds between ordinary disks
we will use paths with disks of radii a small fixed
fraction of the nearest pole or branch distance.
Include any additional finitely many prescribed
holes and bound the radius by a fixed chart scale.
When the initial and final points are at least
$e^(-b)$ from the holes, and the initial and final
radii are at least $e^(-b)$, $b>=log N$, $O(N b)$ disks suffice
for $O(N)$ excluded points.

#pagebreak()
= Paths and the ruling

For this assertion use spherical distance. Take
a shortest arc with detours around the union of
disks of radius $e^(-b)/(100N^2)$ at the excluded
points. One may follow the outer boundary of
each component, at total length in the detours
at most the sum of the circumferences. To avoid
any issue with holes in a component, both ends
lie in the common exterior by their distances
and the diameter bound on components. Along the
rest integrate each reciprocal distance separately
at cost $O(b+log N)$ per point, by the elementary
length bound $O(r)$ for the part of the shortest
arc in a ball of radius $r$. For $b>=log N$ this
proves the stated disk count by taking steps a
small fraction of the radius, with concentric
changes at the ends if needed. We use this range
of $b$. Small disks about zeros and poles of
fixed degree functions are understood through
their linear factors. On the disks used for
propagation, variation of arguments can thus
be kept less than a tenth by a common constant
in the step size.

Use the rank-one matrix and its column line
$t in CC PP^1$ from (8) of the #cw. For a unit
column $z$ write the matrix as $z l$ with a row
$l$ of two coordinates. Each $G_j=g_j (z)l^top$.
The map from row variables to $Y$, its inverse
on the ruling, and the row coefficients and
their reciprocal norms cost $e^(C J)$. We call
such costs geometric. In particular the normalized
projective row coordinate on a ruling identifies
its $G_j=0$ with one point $a_j$ each.
Two such points can coincide. Three cannot even
be within $e^(-C J)$, by the separation on page
seven of the #cw. As functions of $t$ the two
collision parameters for each pair are simple
and separated, with the quantitative estimates
there. These facts use all labels regardless of
the strengths.


#pagebreak()
= A scalar equation on every ruling

There is a unit vector $c in CC^3$ for which the
following holds for *every* retained list $S_0$
containing $m$. Put
$
   g=c dot F_(S_0), quad
        F_(S_0)=sum_(j in S_0) q_j (X times p_j)/w_j^3 .
$
Take $a>=C J$. On $G_m=1$, $norm(Y)<=e^(C J)$,
$d_j<=a$ for retained labels, a small disk in the
affine ruling of radius $e^(-C' a)$ has
$
     sup abs(g)>=exp(-N^C a), quad sup abs(g)<=exp(C a).
                                                               quad (7)
$
Use Euclidean ruling length in $Y$. Both the
geometric bound on $Y$ and the sufficiently large
constant $C'$ are fixed in advance. The exponent
in (7) can depend on them.

Here is the choice of $c$. The plane of vectors
$X$ on a homogeneous ruling is $u^perp$, for the
nonzero null vector $u$ at $tau=0$. Indeed polarize
the quadric on the ruling. The map from $l$ to
$X$ has least singular value at least $e^(-C J)$,
since the equation gives
$abs(tau)<=norm(X)/sqrt(abs(s))$.
Require $c$ to have Hermitian distance at least
$e^(-C J)$ from

+ the planes spanned by $p_m,p_j$ for $j!=m$,
  and the line of $p_m$,
+ the planes $u^perp$ at the two parameters where
  $p_m dot u=0$, and at every collision parameter
  of $m$ with another site.

These are $O(N)$ proper subspaces by the geometry
of the #cw, including its extra label for $tau$.
The choice exists by the area bound for tubes
around proper complex linear subspaces on the
unit sphere, or by integrating one coordinate.

#pagebreak()
= Separating the anchor

Write $L_v (l)=det(c,X,v)$ on the ruling. For every
$t$, $norm(L_(p_m))>=e^(-C J)$. In detail, for
unit $u$ the norm controls the distance of
$c times p_m$ to the line of $u$, up to geometric
costs, by the ruling bound. The cross product
has a geometric lower bound. If this distance
is less than $epsilon$, both $abs(c dot u)$ and
$abs(p_m dot u)$ are at most $e^(C J) epsilon$.
The latter forces $t$ close to one of the two
parameters in the second bullet by the separated
quadratic factors. There $abs(c dot u)$ is bounded
below by the choice of $c$. Taking $epsilon=e^(-C' J)$
proves the claim. The unit $u$ here can be chosen
locally with geometric derivative bounds by using
the row annihilating $tau$.

If $a_i$ is very close to $a_m$, then $t$ is
close to a collision parameter. Thus
$abs(c dot u)>=e^(-C J)$. The map
$
         (b_1,b_2) mapsto L_(b_1 p_m+b_2 p_i)
$
then has least singular value at least $e^(-C J)$.
Indeed the vector $v=b_1 p_m+b_2 p_i$ has norm
bounded below by the triangle condition for unit
coefficients. Its cross product with $c$ has the
same type of bound. This time that product cannot
be close to the line of $u$ since it is orthogonal
to $c$ in the bilinear product. We can fix these
constants before the threshold for the closeness
of $a_i,a_m$.

On a geometric annulus around $a_m$ we now isolate
a term or a pair of terms by one circuit. Use a
unitary projective row chart with center $a_m$
and representatives $l$ of the form $(1,z')$ in
the new frame. Compute $g$ first in that section.

#pagebreak()
= One circuit

When all other row zeros are at least $e^(-C_1 J)$
away, take a circle of radius $e^(-C_2 J)$, $C_2$
sufficiently larger. A circuit reverses just the
anchor term. Its modulus somewhere on this circle
is at least $e^(-C J)$ by the linear polynomial
bound, $abs(q_m)>=e^(-L)$ and the row estimates.
Consequently at one of the two evaluations over
that point the whole sum has at least this size.

Otherwise include the single close partner $i$ if
retained. Every other zero is at least $e^(-C_3 J)$
away with $C_3$ fixed independently of $C_1$.
Take a circle of radius $e^(-C_4 J)$ with $C_4$
large after $C_3$ but before $C_1$. On that circle
$
             G_i/G_m=c_i+O(exp(C J-C_1 J))
$
with $abs(c_i)$ and its reciprocal geometric and
the error constant independent of $C_1$. Indeed
$G_m$ is a multiple of $z'$ and the zero of $G_i$
lies very near zero. Up to the common power of
$G_m$, the terms reversed by the circuit now give
$
    q_m L_(p_m) plus.minus q_i c_i^(-3/2) L_(p_i)
$
within that type of error. Its modulus somewhere
is at least $e^(-C J)$ by the two-column bound,
uniformly in the signs. The sign of the ratio
root is fixed on this circle relative to the
near-constant choice. Choose $C_1$ last. If the
partner is omitted, use only the anchor.

Changing to $G_m=1$ costs geometric factors on
the circle. Under continuation the common change
of sign due to normalizing the section is immaterial
to the norm. Thus from *any* initial branch we
can reach the stated lower bound by continuing
to the circle and going around it at most twice.

#pagebreak()
= Quantitative transverse disks

To apply the disk propagation of page five use the
normalized function on the projective row line.
It has rational coefficients times inverse cubes
of square roots of linear ratios. The initial
point has distances at least $e^(-C a)$ from the
excluded row zeros by normalization and the
hypotheses. Its disk contains a concentric
projective disk of that type by the affine and
projective formulas. The path to the circle costs
$O(N a)$ disks by page six, and the circle itself
costs a bounded number. Thus the polynomial valence
and growth estimates give (7). Even a constant
branch is covered by this argument.

In particular the following estimates hold at
these centers when $a=poly(M)$, with polynomial
bounds depending on the chosen power. Write
$k_0=N^C$ for a common bound on transverse root
counts, increasing it when needed. On a disk of
radius $r_0=e^(-poly(M))$ with fixed enlargements
we have a count at most $k_0$ and the bounds
(7), also on an inner eighth. Apply (6) and
choose a radius between $r_0/4$ and $r_0/2$
separated from the moduli of the zeros by at least
$r_0/(100(k_0+1))$. This gives a circle with
$
               abs(g)>=e^(-poly(M)).
$
Its interior is a transverse disk. In a smaller
central part,
$
   abs(g(Y))>=e^(-poly(M)) min(1,dist(Y,"fiber"))^(k_0) .     quad (8)
$
Use only the zeros in that transverse disk for
the fiber. Any other factors in (6) have distances
bounded below on the smaller part.

The same selected boundary and estimates work
with slack on varying $t$ by $e^(-poly(M))$, by
Cauchy and the common branch charts. Use local
affine coordinates $(y,t)$, choosing $y$ one
component of $Y$ transverse to the projection,
so the ruling is parametrized by $y$.

#pagebreak()
= Local coordinates and matching

The coordinate choice means that on the unit
direction of the affine ruling the chosen
component has modulus at least $1/2$. A bounded
number of charts for the projective column line
suffice. Solving $G_m=1$ and the equation for
$y$ by two linear equations gives charts with
geometric bounds on fixed order derivatives,
after taking radii $e^(-C J)$. Use smaller radii
$e^(-C a)$ for the roots. Their branches persist
there, and different choices have distance at
least $e^(-C a)$ in the graph coordinates
$
                Z=(Y,(w_j)_(j in S_0)).
$
We always use the same branches in a local disk.

By (8), on moving $t$ by $delta$ each new root
in the transverse disk lies within
$(e^A delta)^(1/k_0)$ of a central root for
$A=poly(M)$. For this use (6) up to the selected
circle, where the outer factors are bounded
below by the choice of radius, and the Lipschitz
bound for $g$. Enlarge $A$ for the graph
coordinates. A matching follows with a factor
$C k_0$ by taking connected components of disks
of twice that radius about the central roots.
The number of roots within each stays constant
along the displacement by the argument principle.
No labeling on a whole disk is required.

The algebraic model used below is the reduced curve
$g=0$ with the retained roots adjoined, but the
local root counts and matching use the full
multiplicities of $g$. Its degree and the degree
needed for its fiber square over $t$ are at most
$exp(N^C)$ by clearing the radical denominators
and imposing the rank-one matrix condition for
the column line. One can also introduce inverse
roots by quadratic equations. No component is
vertical, by the circuit proof on every ruling.
The latter proof allows arbitrary initial distance
from the excluded points, by taking a large $a$.


#pagebreak()
= Beyond a deep pole

We prove a second consequence of ruling coordinates,
this time on the full array. Choose $a_0=M^C$
sufficiently large. In
$
             norm(F)<=e^(-2a_0), quad d_i>a_0/2                quad (9)
$
every connected subset has very small projected
diameter, and all but at most two signs have fixed
local references throughout it. More precisely
we also impose (4), which holds in the applications
below. We may require diameter at most $e^(-C' J)$
in $Y$ for any fixed $C'$ by increasing the power
in $a_0$. On each such set all but two forms have
geometric reciprocal bounds and vary by a relative
factor within $1/100$ of one. The constants in
the reciprocal bounds are fixed before $C'$.

The label $i$ differs from $m$. Use (9) on page
eight of the #cw, writing
$
    u=G_i, quad G_j=a_j (t)+b_j (t)u, quad X=X_0 (t)+u X_1 (t).
$
Here the coordinate $t$ can be taken after a
unitary change depending on $i$, and $a_j (t)$
is a ratio of binary quadratics. The positions
are bounded, the roots of the common denominator
are avoided by geometric margins and the rational
coefficients and derivatives are bounded at geometric
cost. The marked zeros of $a_j$ for $j!=i,m$
are simple and mutually separated at this scale.

Taking the dot product of $F$ with $p_i$ eliminates
the $i$ term. The restriction of the remaining
expression to $u=0$ is the scalar
$
      R_i (t)=sum_(j!=i) frac(q_j det(p_i,X_0 (t),p_j),
                                        a_j (t)^(3/2)).
$
Every branch has a quantitative lower bound in
the sense of (7) on ordinary geometric disks.

#pagebreak()
= The excluded points on the conic

For detail, near one zero of the common denominator
take a regular projective row representative of
the conic $G_i=0$ with norm and inverse norm
geometrically bounded. All forms other than $G_i$
and $G_m$ have geometric lower bounds. The coefficient
$det(p_i,X,p_m)$ has a geometric lower bound there
by transversality of the two angular columns, as
in the #cw. Thus at distance $e^(-C J)$ from that
zero with $C$ large, the anchor term dominates.
Converting back to $G_m=1$ costs geometric factors.
This works on every branch. Use the conic parametrization
of page seven there for the bounded representative.

Choose disjoint geometric disks about the marked
points with fixed larger disks still separated.
Outside inner subdisks the test range can be
covered by $e^(C J)$ ordinary disks with enlargements
avoiding all singularities. On their inner eighths
the supremum is at least $e^(-N^C J)$ by the
growth and path argument of pages five and six.
At a marked point for $j$, use the local coordinate
$z$ whose square is the displacement in $t$.
Then $z^3 R_i$ extends holomorphically, with a
geometric upper bound on a disk of geometric
radius. On an annulus inside its inner eighth
we have the same lower supremum bound as before.
There are at most $N^C$ zeros with multiplicity
in that disk. Indeed the root of $a_j$ can be
written as $z$ times a unit with small variation
of argument. Apply the packet count with this
factor extracted, allowing a rational coefficient.
All other roots have fixed half-planes after
shrinking the disks. This covers the missing
inner subdisks, choosing the ordinary disks last.

It follows from (6) that if $abs(R_i)<=e^(-a_0/4)$
the point is within $e^(-sqrt(a_0))$ of one of
at most $exp(C(N+J))$ fixed points in $t$, including
the choices of sheets. Increase the power in $a_0$
for this conclusion.

#pagebreak()
= A list for the deep components

Take a point of (9). If some $abs(a_j)$ for
$j!=i,m$ is below $e^(-2 sqrt(a_0))$, the point
already lies in one such disk about a marked point,
allowing these extra centers. Otherwise replacement
of $u$ by zero with the close branches costs at
most $exp(-a_0/2+C sqrt(a_0)+C J)$ in the dot
product. Thus the preceding conclusion holds.
Each component of the union of disks has diameter
at most $exp(-sqrt(a_0)/2)$, by the number of disks.
The formulas for $X,tau$ and the bound on $u$
prove (9)'s diameter assertion. At a single point
exclude $i$ and up to one other label by (4).
Taking $C'$ sufficiently large, on the whole set
the other roots remain within relative distance
$1/50$ of their initial choices by continuity.

In particular, consider all connected components
of an open subset of (9) meeting a given packet.
Their union is covered by $N^C$ packets with this
bound independent of their number. Subdivide
the input half-planes into sectors of width at
most $pi/8$. There are only $N^C$ lists on them
by the linear ray tests for the $G_j$ as on page
twenty-six of the #cw. The other roots remain
within $pi/5$ of the corresponding midpoints.
Allow arbitrary signs at the excluded labels,
specifying their indices. Limits can be included
with a slightly larger tolerance below $pi/2$.
We will use this observation only at poles
whose charges are retained. It required no
margin for any unmarked charge.

== A convention on lists

More generally, any previously specified list
of packets can be enlarged by a factor $N^C$
to handle rotations of individual roots by at
most $1/50$ simultaneously, or a bounded number
of arbitrary changes. Use the same sector
subdivision and ray tests. We will count the
size of the list before integrating.

#pagebreak()
= Choice of depths

Put
$
             B_0=N^(2/3) J^3 .
$
Changing absolute factors are permitted in bounds
$exp(C B_0)$. We describe a choice of $R$ and
three groups of charges. For any required fixed
power $c$ as large as needed we can take
$
 M^c <= R, quad log R <= C_c N^(1/3) log M ,
$
and split the charges by their depths
$D_j=-log abs(q_j)$ as follows.
$
     S_0 = {j: D_j<=M^c R}, quad
     I = {j: D_j<=W}, quad U_0={1,...,n} without S_0, \
     R<=W<=2R, quad D_j>=W+R/(2N) quad (j in.not I), \
             card(S_0 without I)<=C N^(2/3).                  quad (10)
$
Use $ceil(N^(1/3))$ consecutive intervals
$(R,M^c R]$ starting with $R=M^c$ and choose
one of smallest occupancy. Then split $[R,2R]$
into $2N$ equal intervals and take the left
endpoint of an empty one, allowing endpoint
ties in the displayed conventions. One can use
half-open intervals $(a,b]$. The visible labels
are $I$, the model uses $S_0$, and the omitted
labels are $U_0$. Always $m in I$.

For now assume the power $c$ is large compared
with all previously needed powers and the
polynomial pole cutoffs below. Increasing this
power by a fixed amount also permits any required
inequality of the form
$
                    M^c R>=M^(c') R
$
for a fixed $c'$ independent of $c$. We check
linearity in $R$ of the required precision.
All polynomial exponents used to choose $c$
will be independent of it.

#pagebreak()
= The visible region

Use the graph of the retained radicals $w_j$ for
$j in S_0$, including the coordinate $Y$, and
write $F_0=F_(S_0)$. Let
$
        a_1=M^(C_1), quad a_1>100 a_0 ,
$
where $C_1$ is chosen below, independently of $c$.
We will use the region
$
 norm(Y)<e^(C J), quad norm(F_0)<e^(-3R), \
 d_j<2a_0 quad (j in S_0), quad d_j<2a_1 quad (j in U_0).
                                                               quad (11)
$
Take the first constant larger than in (4).
Here and on slightly larger regions we have
$
      norm(F_I)<=exp(-W-R/(3N)) .                             quad (12)
$
Indeed the difference from $F_0$ costs this much
with slack by (10) and $R/N$ much larger than
$J+a_0$. In the same range the actual field and
$F_0$ differ by at most $exp(-M^c R/2)$ when
the missing roots are restored, by the last
bounds of (11). We only change thresholds with
slack. In particular $e^(-3R)$ can be replaced
by $e^(-5R/2)$ for (12).

We need a continuous plurisubharmonic test on (11)
with the following properties for any prescribed
packet of visible signs.

+ It is nonnegative, bounded by $poly(M)$, and at
  least one on the packet. Its positive set is
  covered by $exp(C B_0)$ visible packets, with
  angular slack.
+ In local charts its Lipschitz cost is at most
  $exp(poly(M) R)$.

The polynomial in the first bound will be independent
of $a_1$, so that we can use a much larger pole
cutoff on the omitted labels.


#pagebreak()
= Winding estimates for disk chains

Put
$
         k=C_2 (sqrt(N)+log^8 N) J
$
with $C_2$ sufficiently large for (5) of the #cw.
Use (11) with the slight enlargements just indicated.
Fix $i in I$ other than $m$, and impose $d_i>k$.

The following variant of the exit lemma on page
five of the #cw will be useful. Start in any one
visible packet and move by a finite sequence of
analytic disks with closure in this region. At each
step take the image of planar Brownian motion from
the center until it exits the disk. The next disk,
centered at this exit, can depend measurably on the
past. One can also stop at any step. For each fixed
$C_3$ the endpoint belongs except for probability
at most $M^(-C_3)$ to a list of
$
                exp(C J^2 log M)                              quad (13)
$
visible packets, within angular radius $pi/8$.
The list is uniform in the disk choices and number
of steps. It uses the geometry, initial packet and
$C_3$. We only need this assertion for fixed finite
upper bounds on the number of steps, however large.

Here are the details for applying the earlier proof.
Use just the visible labels, retaining $N$ as an
upper bound for their number plus two. In the
typical point and critical value tests on pages
nine to seventeen there use tolerance
$
                         exp(-W-R/(8N))
$
in (11) there. Every differing modulus $delta$ in
the splitting proof is at least $e^(-W)$. The
tolerance is less than $delta e^(-2k)$, as required
in the derivative comparison and the separation
of values. The moment lower bound in the ruling
uses the marked charge alone. These are all the
uses in that test of the height of the strengths.

#pagebreak()
= Adaptive motion and the exit probability

Use (18) of the #cw along each disk with the
visible field (12). At a zero of $tau$ use the
normalized cover for its square root on the disk
and carry the choice into the next step. Harmonic
measure projects to the original disk law by
uniqueness. If $tau$ is identically zero use zero
for its root. Brownian motion on the lifted disk
projects with a change of clock, and likewise in
the ruling parameter $t$ of that proof. Constant
segments in $t$ use zero planar time.

Thus $t$ over the whole sequence is a stopped
time change of a planar Brownian motion, allowing
independent continuation after stopping. Indeed
the real coordinates are continuous local
martingales with equal quadratic variations and
zero cross variation also across the joins. Apply
the continuous martingale time change, or concatenate
the stopped planar motions by the strong Markov
property. The expected squared variations of
$X,sqrt(tau)$ still cost $e^(C J)$ by telescoping
the martingale square identity. The potential
therefore stays within half the new tolerance of
its initial value except for probability
$exp(-c' R/N)$ by (12) and the maximal inequality.
The same statement applies from any stopping
point in the sequence. At a typical point the
potential derivative in (11) there is also within
half this tolerance by (12) and (18) there.

The parity trials and their bounds on pages
nineteen to twenty-four of the #cw use the free
continued planar motion and necessary conditions
for survival. They now apply with this potential
test. Restart at a batch completion using the
remaining stopped motions. With $C log M$ distinct
trials as the total allowance and constants depending
on $C_3$, the failure probability is at most
$M^(-C_3)/2$. The subdivision argument on pages
twenty-four to twenty-six there uses only this
allowance and the planar motion. Taking its
constants large gives (13). This explains why
the height in (13) need only be $log M$.

#pagebreak()
= From motion to a plurisubharmonic function

For a given visible packet choose a continuous
payoff in $[0,1]$, one on the inner sectors of
(13) and zero outside slightly larger sectors of
angular radius $pi/6$. Let $H_0$ be this function
and define $H_(j+1)$ as the infimum of circle
averages of $H_j$ over all analytic disks centered
at the point, holomorphic on a neighborhood of
the closed disk and contained there in the stated
open region. Include the constant disk.

These functions are upper semicontinuous. Locally
a disk can be moved with its center by holomorphic
motions of the sphere close to the identity, lifting
the roots by the choices close to their initial
values. Indeed in the matrix representation use
left and right actions of invertible two by two
matrices followed by renormalization at $G_m$.
The induced action on the two projective lines
has surjective differential at the identity and
admits local sections in the target. Openness on
the compact disk permits the small motions, and
upper semicontinuity follows by reverse Fatou
and the infimum.

For clarity, these infima can be achieved to any
positive error by measurable choices. For each
rational threshold the points admitting an
average strictly below it are covered by open sets
on each of which one moving disk gives such an
average. Take a countable subcover. Use the first
available rule under the next strictly larger
threshold on a finite rational mesh. This gives
Borel choices, and backward iteration with error
divided among the steps realizes the infimum up
to the desired total error. Circle law is the exit
law from the center. Thus (13) gives
$
 H=lim_j H_j >=1-M^(-C_3)
$
on the input packet. The limit exists by monotonicity.
It is upper semicontinuous and plurisubharmonic by
the disk submean inequalities in the recursion.
Also $0<=H<=H_0$.

#pagebreak()
= The cyclic product and its support

Use any of the $N^C$ choices of $W_0$ from pages
thirty-four to thirty-six of the #cw, on the
visible signs with cutoff $2k$. Use the order
there with crossing bound $C N^(2/3)$, deleting
up to two labels as in that construction. In our
notation
$
  W_0=product_(j arrow.r l)
           abs((alpha_j w_j+alpha_l w_l)/2)^2
              exp lr((sum_j m_0 (d_j))) ,
$
where the last exponential occurs once. On (11)
the same argument, using (4) and the grid of
normalized edge coefficients, gives
$
      sum_"packets" sup W_0 <= exp(C X_0),
           quad X_0=N^(2/3) J+k .                            quad (14)
$
The packets in this sum are one half-open partition
by opposite half-planes for each visible sign.
At each point of the prescribed input packet at
least one of the choices of $W_0$ has value at
least an absolute constant $c_0>0$. We may assume
$c_0<=1$. These arguments require only geometry,
including that at most two labels have $d_j>C J$.

For each chosen product put $W=W_0^(1/X_0)$.
It is bounded by an absolute constant. On
$W>c_0/4$,
$
 dc W >= -C sum_(i in I)
   bold(1)_(2k<=d_i<=2k+1) dc(d_i^2) .                      quad (15)
$
Indeed this follows by differentiating the log,
using the bounded second derivative of the
concave truncation. At $m$ the depth is zero.

Keep in (14) just those packets with supremum
of $W$ at least $c_0/4$. They number
$exp(C X_0)$. Apply the disk-chain test
separately at every such packet and every visible
$i!=m$, with $C_3$ chosen next.

#pagebreak()
= Correcting the curvature

For each $i$ use $D_*=10a_0$ and the corresponding
functions $H$. Take $C_3$ sufficiently large that
$D_* M^(-C_3)<1/100$. Smooth each $H$ by the
averaging on the next page, calling it $H'$.
On $d_i>k'=3k/2$ put
$
 B_i=max_(H') sum_(l in {1,1/2})
           (D_* (H'-1)+l(d_i-k'))_+^2 .
$
Use zero for an empty maximum or for $d_i<=k'$.
These functions are plurisubharmonic by composition
and pasting, since they approach zero at the
interface. Their sizes are at most $C a_0^2$.
They vanish outside the lists from (13) with
slightly wider sectors, since $d_i<2a_0$.

For $W>c_0/4$ and $2k<=d_i<=2k+1$, one choice
of $H'$ gives a value greater than $1.1(d_i-k')^2$
in the maximum. For every maximizing term *both*
positive parts are therefore active. Locally
one can discard all the others by continuity.
The sum of squared differentials dominates a
fixed positive multiple of $dc(d_i^2)$ by taking
their difference. Thus the same bound holds for
the maximum, by subtracting a small fixed multiple
of $d_i^2$ before maximizing.

Now take
$
     (W-c_0/2)_+ + C sum_(i in I without {m}) B_i .
$
This is plurisubharmonic by (15), taking $C$
large enough, since near the clipping threshold
both competing expressions are plurisubharmonic.
Its positive set is in $exp(C B_0)$ visible packets
by (13) and (14). Sum over the $N^C$ product
choices and multiply by $2/c_0$. This gives the
required visible test $V$, with
$
                           0<=V<=V_* = poly(M).
$
Here the polynomial depends on $a_0$ but is
independent of $a_1,R$.

#pagebreak()
= Smoothing and the pole penalty

For $d_i>k'$ on (11) average $H$ over the matrix
motions of page nineteen, with a smooth radial
probability density in matrix entries centered
at the identity pair of matrices. Use radius
$exp(-poly(M) R)$, small enough that (11) stays
in the enlarged region, $d_i>k$ persists and
each root changes by less than one hundredth
in relative terms. The coordinate and branch
bounds of page eleven and the slack before (12)
permit this. The average is plurisubharmonic
and no smaller than $H$, by the submean property
in the matrix parameters. Its positive support
lies in sectors of angular radius below $pi/5$
around the same output directions.

In local coordinates the average is smooth with
Lipschitz cost at most $exp(poly(M) R)$. Indeed
moving the center by left and right actions moves
the integration variables by matrix multiplication.
The density and Jacobian can be differentiated
there. Local sections on the two projective lines
have geometric derivative costs, by choosing the
larger component in each homogeneous pair as
pivot. Passing between the matrix and $Y$ costs
only geometric factors. All branch lifts agree
for these small compositions by continuity.
This proves the asserted regularity for $V$ too
in the Lipschitz sense. The power of $W_0$ is
only used above a fixed positive threshold for
$W$, with inverse cost $exp(C X_0)$ for $W_0$.

Choose a small $delta=1/poly(M)$ and put
$
         h=V-delta sum_(j in U_0) (d_j+C_4 J) .              quad (16)
$
Take $C_4$ large so each summand is nonnegative,
and $delta$ so that $h>=1/2$ on the input packet
in (11) with all $d_j<=100 J$. This is still
plurisubharmonic. Take $a_1$ large enough that
$h<0$ if any omitted depth is at least $a_1/4$.
This fixes the order of choices in (11).

#pagebreak()
= The region for transverse comparison

On the graph of $S_0$ use the open region (11).
Inside it take a continuous size $A_0$, the maximum
of the following quantities.
$
       e^(4R) norm(F_0), quad
       max_(j in S_0) e^(d_j-a_0), quad
       max_(j in U_0) e^(d_j-a_1), quad e^(-C_5 J) norm(Y) .
$
Omit an empty maximum. Take $C_5$ large compared
with (4), enlarging the first bound in (11) before
constructing $V$ if needed. For $A_0<=3$ we are in
a compact part of (11). This follows from the
explicit margins, the branch graph equations
and the strict outer bounds. The Lipschitz
costs of $h,A_0$ are at most $e^(poly(M) R)$
on chart radii at least $e^(-poly(M) R)$ there.

Consider the actual points
$
 f< -8R, quad d_j<3 a_0/4 quad (j in S_0),
                quad d_j<a_1/2 quad (j in U_0).               quad (17)
$
Projection to the retained graph gives $A_0<=1/100$,
using (4), (10) and the bound on omitted terms.
The fixed model $g=c dot F_0$ of page seven has
$
              abs(g)<=e^(-7R)
$
there. We will need finer proximity in the same
fiber. For this reason in the rest of the argument
on actual points we strengthen (17) to
$
                           f< -T_0,                          quad (18)
$
keeping both depth bounds and choosing
$T_0=poly(M) R>=10 R$ below. Then the bound
for $abs(g)$ becomes $2 e^(-T_0+C J)$ provided
$M^c R>=4 T_0$. We use (17) only with this
strengthening.

#pagebreak()
= A mass in one transverse dimension

Use the local data of pages ten and eleven on
$A_0<=3$ with log costs at most
$A_2=poly(M) R$. Increase $A_2$ for the Lipschitz
and chart estimates, and so that $A_2>=N^C+10$
for the algebraic degrees in logarithms and the
transverse count $k_0>=2$. Additional fixed powers
of $M$ are allowed here.

Here is an explicit scalar replacement for the
mass on page three of the #mt. Take precision
$P'>=M^C A_2$ large enough. At $Y$ use the roots
of $g$ in its local transverse disk and put
$
      m_(P')=sum_v min(1,log(1/norm(Y-v))/P') .
$
Use multiplicities, assigning one to coincidences.
The norm is that in the $Y$ coordinates. There is
one continuous positive plurisuperharmonic function
$M_(P')$ on the region with
$
           abs(M_(P')-m_(P'))<=10^(-6).                      quad (19)
$
This works with every permitted disk from page ten
and also if we keep only the roots within
$e^(-2A_2)$, with error $10^(-5)$ in the latter
case. Enlarge $A_2$ so that such close roots are
always in the disk on the specified local sheet.

To see this take each column $z$ of the rank-one
matrix representing $Y$ and use the matrix
$z l$ with $l$ the perpendicular row to $g_m (z)$
in the bilinear convention. Transform it back
to the $Y$ coordinates, getting two holomorphic
ruling directions $V_a (Y)$, $a=1,2$. They preserve
$G_m=1$ in the displacement, and at least one
has norm at least $e^(-C J)$ by page six and
the lower bound on $norm(Y)$. Both are bounded
at geometric cost.

#pagebreak()
= A formula with holomorphic coefficients

Take the maximum $B'$ of
$
     e^(-l P') abs([z^l] g(Y+z V_a (Y))) quad
                    (0<=l<=k_0, a=1,2)
$
using the local sheets. Then
$
                 M_(P')=10^(-7)-log(B')/P'
$
has the required properties. Indeed in a transverse
disk factor $g$ into the product of its linear
factors in Euclidean ruling coordinate and a unit.
On the boundary the unit and its inverse have
bounds $exp(C k_0 A_2)$, by the separation of the
circle on page ten, and these bounds persist
inside by the maximum principle.

The maximum of $abs(g)$ on a disk of radius
$rho=e^(-P') norm(V_a)$ for a direction of geometric
lower bound is within factors $exp(C k_0 A_2)$
of the product of the larger of $e^(-P')$ and
the individual root distances. For the lower
bound integrate the log on the circle, using
the mean value of the log of a linear factor.
The upper bound follows directly and holds for
both directions. By Cauchy the Taylor tail after
$k_0$ on either disk costs at most
$
                e^(-(k_0+1) P'+C k_0 A_2),
$
negligible compared with the lower bound. A
largest coefficient and the supremum through
order $k_0$ differ by at most a factor $k_0+1$
in the needed direction. This proves (19) and
positivity. The log of the maximum is
plurisubharmonic since the coefficients are
holomorphic.

For variation within one fiber use the full
root list on the same transverse disk, extending
the comparison to both centers. The truncated
logs are Lipschitz with cost $e^(P')$, so at
displacements below $e^(-5P')$ their change is
negligible. In the surface construction we need
an exponentially accurate estimate for the formula
itself. We give it next.


#pagebreak()
= Comparing nearby centers

For a displacement at most $e^(-5P')$ on the
same fiber the value of the mass formula changes
by at most $e^(-2P')$. To check this use one
unit affine coordinate for both centers. By the
product comparison of page twenty-five the
supremum of $abs(g)$ in radius $2e^(-P')$ is at
most $e^(C k_0 A_2) B'$ at the first center.
Cauchy bounds the change of each Taylor coefficient
of order $l<=k_0$, after multiplication by
$e^(-l P')$, by
$
              e^(-4P'+C k_0 A_2) B' .
$
Indeed differentiation with respect to the center
uses the coefficient of order $l+1$ times $l+1$.
Including the changing scalar directions $V_a$
costs at most the same type of factor since they
and their first derivatives are geometrically
bounded. Thus the maximum changes by a relative
error below $e^(-3P')$ and the assertion follows.

== The scales

Use $q=1+log k_0$, $c_*=1.005$ and
$
   j_*=ceil(log(10k_0)/log(c_*)), quad
                  P_s=1000^s P_0 quad (0<=s<=j_*).
$
The scale index $s$ here and in the transfer
argument does not denote the squared sphere
radius. Choose $P_0=M^C A_2$ to satisfy all the
preceding comparisons with slack, and take
$
                    T_0=100 k_0 P_(j_*) .
$
Increase $A_2$ and the powers first for any fixed
polynomial lower requirements in $M$. Because
$j_*=O(log N)$, this uses $T_0=poly(M) R$ as
promised. We can now take $c$ in (10) large
enough. At each actual point of (18) there is
a retained model root at the same $t$ within
$e^(-40 P_(j_*))$ on the same sheet, by (8).
This is the proximity input of the #mt.

#pagebreak()
= Priority using the visible weight

On the retained graph where $h>0$ put
$
 S_s=log(c_*^s M_(P_s)/h^2), quad S_* = min_s S_s .
$
Use priority $+infinity$ for nonpositive $h$.
On (18) every mass is between $0.99$ and $k_0+1$.
Thus
$
  -b_*<=S_* , quad
    S_*<= b_* - 1 quad "when" h>=1/2, quad
    b_*=10(1+log(k_0+V_*+2)).
$
In particular $b_*=O(log M)$. All comparisons
below where priority is bounded above are in
compact parts with $h>=1/poly(M)$ at retained
points with a model root very close.

Use bands $b<=S_*<b+0.01$, $b in 0.01 ZZ$,
$-b_*-1<=b<=b_*$. An actual point in the band
is a launch at a minimizing scale $s$. This
scale is below $j_*$ by the mass bounds. Fix
the band and scale, and put
$
      P'=P_s, quad d=e^b c_*^(-s) h^2 .
$
At the launch
$
      d<=M_(P')<=1.011d, quad M_(P_(s+1))>=d/c_* .
$
The counting argument on pages five and six
of the #mt gives at least $0.92d$ roots in
distance $e^(-20P')$. More generally this holds
at an actual point with $S_*>=b-0.04$,
$M_(P')<=1.41d$, since then $d>=0.70$ and
$M_(P_(s+1))>=e^(-0.04)d/c_*$. Indeed subtract
$0.02m_(P')$ from $m_(P_(s+1))$ to suppress
all more distant roots. Each remaining term
is at most one. The comparison errors in (19)
are within the slack.

#pagebreak()
= Surfaces and attachment

Use the witness construction on pages seven to
ten of the #mt, with the same numerical tests
on $A_0,S_s$ and the counts, replacing the
cutoff condition throughout by $h>0$.
In detail the open witnesses have
$
 A_0<2, quad h>0, quad S_s<b+0.30, \
      card{"roots at distance" <e^(-8P')}>0.75 d .
$
Count with multiplicity. For the compact parts
$K_0,K_1$ use respectively
$
 A_0<=1.5, quad S_s<=b+0.25, quad
       card{"within" e^(-10P')}>=0.80d , \
 A_0<=1, quad S_s<=b+0.20, quad
       card{"within" e^(-12P')}>=0.85d ,
$
retaining $h>0$. The last tests always give one
root. Thus $M_(P')>=0.99$ and the lower bound
on $h$ follows from $S_s$. In particular the
compact tests are closed on $A_0<=3$.

Two witnesses are equivalent if they are over
the same $t$ and within $e^(-2P')$ on the same
sheet. The projection is now to the column line.
Use the Euclidean $Y$ distances in that fiber.
All local arguments on the indicated pages of
the #mt are unchanged. Indeed a distance below
$5e^(-2P')$ preserves $d$ to relative error
$0.001$ by page twenty-three. The two lists of
roots intersect since otherwise over $1.49d$
would contribute to $m_(P')$ instead of at most
$1.36d$. Thus the witnesses have distance less
than $2e^(-8P')$. This gives transitivity and
the open Hausdorff quotient with local coordinates
in $t$ as on page eight there. The compact parts
are the images of the corresponding witness sets.
We have $K_1 subset op("int") K_0$ by the strict
slack.

#pagebreak()
= Pulling back a test on the surface

Take a relatively compact domain $Omega$ of the
witness surface, with
$
     K_1 subset Omega, quad overline(Omega)
                              subset op("int") K_0 .
$
Use a smooth boundary obtained by a regular
value of a smooth cutoff. The function of positive
Laplacian on page thirty-five, constructed on the
whole interior of $K_0$, precludes a compact
component. Smooth boundary suffices for harmonic
measure, Green functions and the boundary flux
calculation below. On the compact parts
a uniform buffer radius $e^(-poly(P'))$ for
the local coordinates follows as on page nine
of the #mt by matching on page eleven, (19)
and the Lipschitz estimates.

For actual points with $S_*>=b-0.04$ attach
a point of $overline(Omega)$ if the $t$ coordinate
is the same and some witness is within
$e^(-3P')$ on the same retained sheet. The
attachment is unique if present. Indeed even
twice this distance implies $M_(P')<=1.41d$
at the actual point and the root count on page
twenty-seven applies. Its close roots intersect
the witness list. Thus the distance is below
$2e^(-8P')$ and to any corresponding compact
$K_0$ witness at most $2e^(-10P')$.
Here we used (19), the variation of $d$ and the
comparisons exactly as on page ten of the #mt.
In particular $h>0$ with polynomial inverse.
Attachment persists in limits by compactness,
and an interior attachment is locally a holomorphic
function of $t$. All launches at this band and
scale have an attachment in $K_1$.

We next construct on the surface a positive
subharmonic approximation to
$
           e^(-S_s)=c_*^(-s) h^2 /M_(P')
$
and a smooth approximation of the weak squared
ratios. In the first formula the sign of curvature
follows from (5) on any holomorphic representative.
No claim about the log of $h$ is needed.

#pagebreak()
= The area budget for representatives

Every retained point with $A_0<=3$, $h>0$
is in one of $exp(C B_0)$ packets of retained
signs. Apply page twenty-one to the visible
labels, then allow both half-planes at every
label of $S_0 without I$ by (10). On this part
of the model we claim
$
                    integral norm(grad Y)^2<=exp(C B_0).
                                                               quad (20)
$
This is conformally invariant area on the
normalization of the reduced model curve, with
the squared norm of real gradients. Singular
points need no separate contribution.

Project to each of the four complex coordinates
of $Y$. Almost every fiber counts isolated
solutions, disregarding components on which
that coordinate is constant. The plane section
of the affine sphere $G_m=1$ is of degree at
most two. Use its components on their
normalizations. The restricted $G_j$ and the
coefficients in $g$ have bounded degree, and
$g$ is precisely a sum of the type on page
five. For each packet there are at most $N^C$
isolated zeros by the #pv. A branch with identical
vanishing contributes no isolated point on its
component. It would in any event give a vertical
component for this coordinate, excluded for
almost all levels. The argument is also valid
for a line component or an affine coordinate
constant on the whole curve. Use the area formula
in the bounded range $norm(Y)<=e^(C J)$ to
obtain (20).

This estimate uses no inverse derivative of $g$.
We need it on selected branches of the model,
whereas the following disk subdivision can charge
the full algebraic degree. The distinction will
also enter when we average the derivatives of
the auxiliary sign coordinates.


#pagebreak()
= Disks for the column line

We give details of the changes to the #pd and the
#ps on the compact parameter line. Use ordinary
unitary charts of the line and spherical lengths.
Take $A_3=C A_2$ with $C$ large. At precision
$P'=P_s$ there is a disk family with

+ the concentric thirds covering the column line,
  doubles of bounded overlap, and comparable radii
  at overlaps,
+ radii between $e^(-(P')^C)$ and $e^(-A_3)$,
  with at most $e^(P'/10)$ disks,
+ the regular and terminal conclusions on page five
  of the #pd with $A_3,P'$ for $A_1,P$, in $Z$,
  testing points with $A_0<=5/2$.

Here is a verification. Use the normalized projective
closures of the reduced model and its fiber square.
The coordinates of $Z$ are rational on the models,
and all parameter degrees, genera and coordinate
degrees are at most $exp(N^C)$ by page eleven,
the genus bound by plane projection and Bézout.
The finite maps to the column line are nonconstant
on every component. For the fiber square use the
closures of the pairs of actual points with the
same parameter, on one-dimensional components.
Add to the marks all images of poles, missing points,
singular points and branch points on the model.
Missing points and singular points cost at most
$exp(N^C)$ by the same degrees, using plane
projection for the latter and the defining
nonzero coordinates for the former.

Use the further marks of pages eleven to thirteen
of the #pd for every nonconstant coordinate and
coordinate difference of a pair. Constants satisfy
the oscillation conclusions directly. The grid for
the individual coordinates needs only the geometric
bound on $Z$ where tested. The circles for testing
differences use a fixed finite number of values
at each of the fixed exponential scales.

#pagebreak()
= Regular and terminal disks

The total number of marks is at most $exp(C A_3)$.
The ordinary omitted-value estimates on page twelve
of the #pd apply in any unitary chart. With a fixed
large enlargement factor, disks missing the marks
on that enlargement give the regular conclusions.
For terminal disks the matching on page eleven
works at radius $e^(-(P')^C)$ for a sufficiently
large fixed $C$. Take groups by small balls about
the roots at a test point as on page fifteen of
the #pd. They have diameter at most $e^(-40P')$
in $Z$ and constant count with multiplicities.

For clarity, choose a local radius at each parameter
to be a small fixed constant times the distance to
the nearest mark clamped between the terminal scale
and $e^(-A_3)$. With no marks use the upper scale.
Take a maximal disjoint collection of balls of
one tenth these radii, and the balls of full radii
at those centers. The small Lipschitz constant of
the radius function ensures comparability within
a factor two at overlaps of doubles and the cover
by thirds. Spherical and unitary chart radii
are interchangeable with fixed small slack at
these sizes. At each dyadic scale other than
the largest, the balls lie within a fixed multiple
of their scale of a mark. Packing gives at most
$exp(C A_3)(P')^C$ balls in all, which proves the
stated count by the choice of $P_0$. In this
construction one chooses the absolute factor small
enough for the regular tests and for the terminal
matching on doubles. One may enlarge the fixed
lower-radius exponent after this choice.

Over each disk center partition the model fiber
into blocks, joining roots within $e^(-7P')$ in
$Z$ and taking connected components. The entire
fiber has at most $exp(N^C)<=e^(P'/10)$ points,
so the diameters are at most $e^(-6.9P')$.

#pagebreak()
= Representatives

On $op("int") K_0$ above a disk $I'$ assign a
block by the rule on pages four and five of the
#ps. A witness has a root within $e^(-8P')$
in $Y$. Follow it to the center on a regular
disk or use the corresponding terminal group.
Use its block. This rule is locally constant
above the open disk. Indeed the close roots for
different witnesses over the same point are
within $e^(-7.9P')$ in $Z$, by the chart costs
and page twenty-eight. The regular difference
test or the terminal matching puts them in
the same block over the center. A strict witness
continues locally, and a close root still works
by continuity of the root family.

On a regular disk take as representative the
branch from one fixed member of its block at
the center. On a terminal disk continue such a
member by varying $t$ with one local affine
ruling coordinate $y$ fixed as on page eleven.
These sections are holomorphic on the doubles.
For the terminal sections this follows from the
chart sizes and the terminal radius, since the
block member is close to a witness. We have,
writing the representative as $Z_(I')$,
$
           norm(Z_(I')-Z)<=e^(-6P')                          quad (21)
$
for every witness $Z$ of that point. In fact on
a regular disk (6) of the #pd propagates the
block diameter with exponent $6.8$ in place of
$6.9$. For a terminal disk the variation of the
chosen section and the matching cost at most
$e^(-40P')$ each.

Different surface points over one $t$ cannot
use the same block by (21) and equivalence.
Thus each fiber over the part used has at most
$e^(P'/10)$ points. At these representatives
$A_0<=2$, and $h$ has a polynomial lower bound
by (21), using a compact witness. In particular
the regular representatives contribute to (20).

#pagebreak()
= Smoothing the coordinates

Work in the metric of the unit projective line,
also pulled back to the surface. Let $r_D$ be
the radius of a disk $D$. Take smooth bumps
$zeta_D$ as on page six of the #ps, one on $D/3$,
zero outside $2D/3$, and let $psi_D$ denote their
normalization by the sum. Define
$
       Y_*=sum_D psi_D Y_D, quad
       R_*=sum_D xi_D / r_D^2 ,
$
where $0<=xi_D<=1$ is smooth, one on $2D/3$,
zero off $D$. We write $Y_D$ for the $Y$ part of
a representative. The first two derivatives of
the bumps and normalized bumps cost $C/r_D$
and $C/r_D^2$.

On overlaps of bump supports the derivatives of
two $Y_D$ differ by at most $e^(-5P')/r_D$. Use
page eight of the #ps. For two regular disks use
the difference test on the smaller double by
continuing the other representative to it. On
the common small disk about the point, of radius
a fixed fraction of the smaller radius, the same
branches are used by uniqueness. Cauchy applies
to their difference using the estimate propagated
from (21). If one disk is terminal, any regular
representative stays in a single terminal group
on the common small disk by the gap on the
transverse boundary and separations of groups.
The variation of the terminal section is also
below $e^(-40P')$, sufficient for the same
Cauchy estimate.

It follows as on page ten of the #ps that for
$eta=e^(-4P') R_*$,
$
    abs(dbar Y_*)^2+norm(Delta Y_*) &<= eta , \
    norm(grad Y_*)^2 &<= C sum_(D:t in D) norm(grad Y_D)^2+eta.
                                                               quad (22)
$
Subtract one common value or derivative when
differentiating the partition. Constants from
unitary chart metrics are absorbed by the slack
in the powers.

#pagebreak()
= An auxiliary potential on the surface

We also have
$
  integral_Omega R_*<=C e^(P'/5), quad
    integral_Omega norm(grad Y_*)^2<= exp(C B_0) .            quad (23)
$
The first bound uses the counts of disks and sheets
with scaling on each disk. For the second use (20)
and bounded overlap. The same regular branch is
used at most once for each parameter on each disk.
Terminal sections have derivative at most $e^(C J)$
by the ruling charts. Their integral is negligible
by the counts and terminal radii. These arguments
apply to the whole part under consideration with
the compact bounds.

On this part
$
                     Delta norm(Y_*)^2>=e^(-C J)-e^(-3P') R_* .
$
Indeed an individual representative has derivative
at least $e^(-C J)$ in norm because the column line
can be recovered from the matrix with geometric
derivative cost. Use a nonzero column of largest
norm locally. In the derivative of $Y_*$ we differ
from that representative on a bump support by at
most $C e^(-5P')/r_D$ using the overlap estimate.
Use (22) for the Laplacian term and $norm(Y_*)<=e^(C J)$.

For each center $t_D$ put
$
             Lambda_D=log(r_D^2+dist_"ch" (t,t_D)^2)
$
using chordal distance on the projective line.
Its Laplacian is at least $c'/r_D^2$ in $D$ and
at least $-C$ everywhere, by the formula for
the squared distance $abs(z)^2/(1+abs(z)^2)$
in unitary coordinates. Its size is at most
$(P')^C$. It follows that
$
    Lambda=sum_D Lambda_D+e^(P'/4) norm(Y_*)^2, quad
        Delta Lambda>=c'(1+R_*), quad
        abs(Lambda)<=e^(P'/3) .                              quad (24)
$
This uses (22) and the disk count, enlarging
$P_0$ as necessary. In particular there is no
compact component in this open region.

#pagebreak()
= The two inputs on the quotient

At each representative use
$
              B_D=c_*^(-s) frac(h(Y_D)^2,M_(P') (Y_D))
$
where $Y_D$ here includes its retained sheet.
By (5) this is subharmonic. At every corresponding
$K_0$ witness it differs from $e^(-S_s)$ by at
most $e^(-1.8P')$ by (21) and page twenty-six.
Take
$
      hat(B)=max_(D:t in D)(B_D+e^(-P') zeta_D)
                                  +C e^(-P') Lambda .
$
This is continuous subharmonic by (24), choosing
$C$ large. The maximum discards any disk with
zero bump by the concentric thirds and the
comparison error. It therefore has no interface
at disk boundaries. On $overline(Omega)$,
$
            abs(hat(B)-e^(-S_s))<=e^(-P'/2)
$
using any compact witness as above.

Write $hat(S)=-log hat(B)$, well-defined with
$abs(hat(S)-S_s)<=0.005$ there by $S_s<=b+0.25$.
Use continuous boundary payoff $0<=a<=1$, one
for $hat(S)<=b+0.15$, zero for $hat(S)>=b+0.18$.
At a launch in this band and scale $hat(S)<=b+0.02$.
By the submean inequality for $hat(B)$,
$
       integral a dif omega>=p=1/poly(M)                     quad (25)
$
for harmonic measure from the launch. Indeed the
boundary supremum of $hat(B)$ is at most $poly(M)$,
and the part with $a<1$ contributes at most
$e^(-b-0.15)$, whereas $hat(B)>=e^(-b-0.02)$ at
the launch. The polynomial lower bound is uniform
over bands.

For the remaining signs use
$
           hat(G)_j=(s_"rad"+norm(p_j)^2)(Y_*)_4
                    -2 p_j dot (Y_*)_(1:3), quad j in U_0
$
where $s_"rad"$ is the squared sphere radius.
We analyze this second input next.


#pagebreak()
= The squared ratios

In the remainder of the transfer fix a component
of $Omega$ and a pole $x$ satisfying (25). Write
$g_x$ for the ordinary positive Green function
with local pole $-log abs(z)$, so
$-Delta g_x=2pi delta_x$ with area understood.
Green's formula and (24) give
$
             integral g_x (1+R_*) <= C e^(P'/3).             quad (26)
$
Use $G=hat(G)_j$ for an omitted label. From
(21) through (23), with $eta'=e^(-3P') R_*$,
$
 abs(dbar G)^2+abs(Delta G) &<= eta', \
 sum_j integral norm(grad hat(G)_j)^2 &<=exp(C B_0), \
      e^(-2a_1)<=abs(G)&<=e^l, quad l=C J .
$
Indeed the squares approximate actual values at
the compact witnesses with error below $e^(-5P')$.
At most two moduli can be below $e^(-l)$ by (4).
Words of sectors of these squares in any fixed
partition by rays of bounded cardinality have
only $N^C$ possibilities by the linear tests in
the common vector $Y_*$. Use half-open sectors.

Put $r=e^(-l)$, $v_j^2=hat(G)_j$ on the sign
cover and choose the smooth cutoff
$Z'_j=phi(e^(l/2) v_j)$ on page six of the #gl,
bounded by one, equal to the direction when
$abs(v_j)>=sqrt(r)$ and zero below half that
radius. For all constants $abs(c_j)<=1$ take
$
                  K_c=sum_j abs(Z'_j-c_j)^2 .
$
As on pages eleven and twelve of the #ps we have
$
   abs(Delta K_c)<=F_*, quad
             norm(grad K_c)<=C sqrt(N F_*)                    quad (27)
$
for a smooth density on the base, described next.
The roots themselves need only be smooth. The cover
has the complex structure of a local homeomorphism
to the Riemann surface.

#pagebreak()
= A harmonic change of measure

For (27) take
$
 F_*=C sum_G frac(chi(abs(G)/r) norm(grad G)^2,(abs(G)+r)^2)
                     + C N eta'/r
$
with a smooth cutoff between zero and one, zero
below $1/5$ and one above $1/4$. This follows by
differentiating and using Cauchy–Schwarz for the
gradient sum. We have $integral F_*<=exp(C B_0)$.

Let $u$ be the positive harmonic function with
boundary values $a+p/100$, using (25). Thus
$p/100<=u<=2$, $u(x)>=p$. Use the operator
$
    cal(L)v=frac(Delta(u v),u)
          = Delta v + 2 grad log u dot grad v .
$
It is symmetric in measure $dif mu=u^2 dif A$
with ordinary area $dif A$. In particular it is in
divergence form after multiplication by $u^2$.
Its Green function for $-cal(L)$ with source
$2pi$ at $x$ in this measure is
$
                       G_x=frac(g_x,u(x)u).
$
This follows either by testing against a smooth
function or by harmonic multiplication. Its exit
law is ordinary harmonic measure times the density
$u/u(x)$. We may take smooth $a$ between the given
thresholds by the closed-set separation in (25).
Thus Dirichlet solutions have ordinary smooth
interior regularity, with the continuous boundary
values used below.

The new exit law gives probability at least
$0.9$ to $a>=p/100$. Also
$
     integral G_x norm(grad log u)^2 dif mu
                            <= C log(4/p).                   quad (28)
$
Use $Delta(u log u)=u norm(grad log u)^2$
in ordinary Green's formula and
$u log u<=u log 2$. No estimate on any derivatives
of the boundary values is required.

#pagebreak()
= Energy under the new law

We claim
$
       integral G_x F_* dif mu
                       <= C N l^2 log(4/p).                  quad (29)
$
For one $G$ put $y=log abs(G)$ and take $Phi(y)$
a symmetric smooth convolution of $(y+l+3)_+^2$
at radius $1/4$. Where it can vary we have
$abs(G)>=e^(-4)r$. For $y<=l$,
$
  0<=Phi<=C l^2, quad 0<=Phi''<=2, quad
             abs(Phi')^2<= C l^2 Phi'' .
$
The log derivative calculation on page eleven
of the #ps yields
$
   Delta Phi(y)>= frac(1,2) Phi''(y) norm(grad y)^2
                                         - e^(C l) eta'.
$
Indeed the Laplacian of $y$ costs at most
$C (eta'/abs(G)+norm(grad G) sqrt(eta')/abs(G)^2)$
and $norm(grad G)/abs(G)$ is bounded by
$C(norm(grad y)+sqrt(eta')/abs(G))$.
Use the estimate on $Phi'$ and absorb the
mixed term. Thus
$
 cal(L) Phi(y) >= frac(1,4) Phi''(y) norm(grad y)^2
       - e^(C l) eta'-C l^2 norm(grad log u)^2 .
$
The Green integral of the left side is at most
$C l^2$. On $abs(G)>=r/5$ we have $Phi''=2$.
The error involving $eta'$ is negligible by
(26) and $u/u(x)<=2/p$. Now (28) proves (29).

By (27) the lifted change cost has
$abs(cal(L) K_c)<=F'$ with
$
         F'=F_*+C sqrt(N) sqrt(F_*) norm(grad log u).
$
In particular $integral G_x F' dif mu<= C N l^2 log(4/p)$
by Cauchy–Schwarz. We can use a continuous
density for Dirichlet penalties, or smooth
majorants with arbitrarily small added constant.

#pagebreak()
= The top and bottom levels

For the first jump we need very little variation
of the signs in the upper region. In ordinary
Green function coordinates the following
comparison holds for any $x$:
$
    g_x <= - log dist_"ch" (t,t(x)) + e^(C J).                quad (30)
$
The log pole cancels at $x$ since $t$ is a local
coordinate. Away from all preimages of $t(x)$,
the negative log on the right has Laplacian
bounded above by an absolute constant. The
function
$
                 e^(C J) norm(Y_*)^2+ e^(-2P') Lambda
$
has Laplacian greater than that constant by
pages thirty-four and thirty-five. Subtract
this function and add its supremum to the negative
log. The result is a nonnegative superharmonic
majorant with the stated bounded correction.
Use the maximum principle, allowing additional
positive poles.

Choose a regular initial level $S'$ for $G_x$
of size at most $(P')^C e^(C J)/p^2$, large
enough that $G_x>=S'$ stays over the disk of
radius $e^(-poly(P'))$ in the uniform buffer
on page twenty-nine. Indeed use $g_x>=p^2 G_x/100$
and (30). The upper set is connected by the
maximum principle for $cal(L)$, so it stays
on the local section through $x$ by the open
and closed agreement argument on page thirteen
of the #ps. Take the buffer exponent large enough
that moving the witness at fixed local $y$ changes
its $Y$ coordinates by at most $e^(-6P')$.
Then (21), also for this open witness, keeps the
squares within $e^(-4P')$ of their initial values.
All lifted root angles stay within $1/100$ of
their initial choices there.

For the last jump take levels down to a height
$s_*<=e^(-C B_0)$. Choose $C$ large so that
$
          integral_(G_x<=2s_*) G_x F' dif mu<=1 .
$
Indeed for $F_*$ use its ordinary area estimate
and $u<=2$. For the mixed term use the same
small bound under a square root and (28).

#pagebreak()
= Band identities

We specify the adaptation of the #gl so as
to track the small probability in (25).
On each regular level $G_x=s'$ take the exit
measure
$
       dif nu_(s')=frac(u^2 norm(grad G_x),2pi) dif l' ,
$
with arc length $dif l'$. By Green's identity this
is probability measure and is the exit law for
$cal(L)$ from the upper region with pole $x$.
At zero it is the new boundary law. For a band
$s'-d<G_x<s'+d$ with regular bounding levels let
$
      k'=min(G_x-s'+d,s'+d-G_x).
$
Splitting at the middle and applying Green's
formula in divergence form gives for smooth $v$
$
  frac(nu_(s'-d) (v)+nu_(s'+d) (v),2)-nu_(s') (v)
                 = frac(1,4pi) integral_"band" k' cal(L)v dif mu .
                                                               quad (31)
$
The derivative jump is twice the flux at the
middle. Interior critical points require no
boundary terms. The same formula for harmonic
extensions with continuous data follows by
uniform approximation after multiplying by $u$.
In particular either end has probability $1/2$
from any middle point, and the lower transfer
from the whole middle measure, conditioned on
the lower end, gives $nu_(s'-d)$.

Take $b'=max(2,ceil(N^(1/6)))$ and use levels
$S'(1-1/b')^i$ until the first at most
$e^(-C B_0)$ as above. Use half-width $d=s'/b'$
at each level except the last, where $d=s'$.
There are $O(b' B_0)$ jumps since $log P'<=C B_0$.
Choose $S'$ in a factor-two range high enough
for page forty to make all the needed levels
regular by Sard's theorem. Use the boundary as
the last lower level. No regularity of interior
critical levels is needed.


#pagebreak()
= The penalty and the signs

On each band solve $-cal(L) P_D=F'$ with zero
boundary values. These are nonnegative solutions,
and applying (31) gives
$
 sum_"bands" nu_(s') (P_D)
             <= C (1+N l^2 log(4/p)/b') .                   quad (32)
$
Indeed $k'<=2G_x/b'$ before the last jump, with
bounded overlap. Use page thirty-nine and the
last jump estimate of page forty. Hypotheses on
Dirichlet regularity can also be met by smooth
majorants as on page thirty-nine.

We now have the precise inputs for the recursion
on pages eight to thirteen of the #gl, with
$cal(L)$ in place of the Laplacian. Use the
terminal data
$
                    a'=a/(a+p/100),
$
whose new boundary mean is at least a fixed
positive constant. Use a budget
$C(1+N l^2 log(4/p)/b')$ with a sufficiently
large $C$. We recall the steps to make the
boundary comparison explicit.

Starting with $a'$ at the bottom, on each band
extend the next lower data harmonically for
$cal(L)$ with zero data on the upper side.
Call this extension $A_D$ and put
$l_D=(s'+d-G_x)/(2d)$. If the budget is $B'$,
use $(2A_D-2P_D/B')_+$ at the middle as data
for the preceding band. These data are at most
one by $A_D<=l_D$. By (31) the mean drops by at
most $2 frac(nu_(s') (P_D), B')$ in each step. Thus the
first middle mean is bounded below by an absolute
positive constant.

On the lifted bands use the cost
$
              K_X (Y)=sum_j abs(Z'_j (Y)-Z'_j (X))^2 .
$
Here $X,Y$ denote lifted endpoints. The function
$K_X+P_D$ is superharmonic for $cal(L)$ in $Y$.
Take histories of successive middle points
starting on the chosen upper lift.

#pagebreak()
= The resulting test

For a history of total preceding cost $r'$ ending
at $X$, use on its band
$
  2^(-m') (A_D-l_D r'/B'-(K_X+P_D)/B')_+ ,
$
where $m'$ is the number of subsequent bands.
Take the maximum over histories. On the upper
edge the value is zero. On the lower edge it is
bounded by the next band's middle value after
appending the endpoint and its cost. This is
the algebra of (12) and (14) of the #gl, using
$l_D=1/2$ at the middle. Use the maximum on
overlaps and paste the harmonic extension on
the upper piece with the first middle data
scaled by $2^(-m'-1)$ for the initial $m'$.
The resulting function is continuous, bounded
by one, subharmonic for $cal(L)$ in the interior
and at most $a'$ on the boundary. The maxima
are over compact sets of histories. In each
upper lift relevant for a specified start the
lower bound there at the start is $exp(-C b' B_0)$.

Positive values require at most $C b' B_0$ jumps
with total cost at most $B'$. For initial
directions within $pi/4$ of an input packet, the
upper region has directions within $pi/3$.
Record at each step one of 64 equal sectors per
root. Given the preceding record and the new
32-sector list of squares, use the nearer of the
two possible midpoint directions as prediction,
with consistent tie breaking. Apart from at most
four small labels at the two ends, each error
requires squared change at least $1/4$, by the
angles of the sectors. Thus the total number of
errors is at most $C b' B_0+4B'$. A wrong bit
propagates as a single bit. The possible final
records cost at most $exp(E_1)$, where
$
 E_1=C (b' B_0+1+N l^2 log(4/p)/b') log M
                                   <= C N^(5/6) J^C .        quad (33)
$
Indeed use the polynomial sector lists downstairs
and specify the final wrong bits, as on pages
nine and ten of the #gl.

#pagebreak()
= Pullback and priority gluing

Multiply the test by $u$. This gives an ordinary
subharmonic function with boundary bound $a$,
pointwise bound two and value at least $e^(-E_1)$
at its designated start by (25). The output
list, at angular tolerance $pi/8$, is common
over starts since it uses only the recorded
words and budgets. For each scale take the set of actual launches
projected to the cover, with its closure there.
We impose the angular condition at these launches
with tolerance $pi/5$ on the actual omitted
directions. Such points are over $K_1$ by
page twenty-nine and thus stay in the interior.
The harmonic measure and angular conditions persist
on the closure. Each start test works on a
neighborhood of its start with half its lower
bound. A finite maximum suffices, at no change
to the list or boundary bound. We henceforth
need the tests only on this compact set.

For $S_*>b-0.04$ pull the test back to the actual
points (18) with an interior attachment. Identify
the omitted roots by the near-one square root of
the ratio of the squares, using (21), the depth
bounds and page twenty-nine. The angular cost is
less than $1/100$. Since $t$ is holomorphic and
the lifts are continuous, the pullback is
plurisubharmonic there. Extend by zero when
there is no interior attachment.

To check this extension, an attachment on the
boundary with $a>0$ would have $S_s<b+0.20$
at the actual point by page thirty-six and
the comparisons on pages twenty-six to
twenty-nine. This contradicts the definition
of $Omega$.

#pagebreak()
= A global test up to the depth limits

Indeed the actual point itself meets all tests
for $K_1$ then, by the $0.92d$ estimate on
page twenty-seven. Its attachment would be
interior. The boundary bound and compactness
of the attachment relation therefore prove that
the extension is continuous and plurisubharmonic,
as on page thirteen of the #mt.

Scale by $2e^(E_1)$ and sum over scales in the
band. This test on $S_*>b-0.04$ is at least one
at every launch matching the chosen omitted
directions within $pi/5$. Its supremum and its
number of omitted output packets, now at tolerance
$pi/5$, are bounded by $M'=exp(C E_1)$. Its
support is contained in $h>=1/poly(M)$, by the
attachment estimates. Thus the visible and other
retained signs there cost at most $exp(C B_0)$
packets in all.

Process the bands in increasing order as on page
fourteen of the #mt. Given global tests for points
with $S_*<b$, take the preceding test for the
input packet plus $M'$ times the sum of preceding
tests for the band's output packets. Use zero
before the first band. Take the maximum of this
background with the new band test on
$S_*>b-0.04$, keeping the background elsewhere.
On $b-0.04<S_*<b$ the background dominates
where the band test is positive, so the gluing
is continuous and plurisubharmonic. Both costs
of the global test grow by at most a factor
$1+2(M')^2$ per step, allowing a running bound
at least one. We used $O(log M)$ bands.

The resulting test on (18) has supremum and
packet cost bounded by (1), enlarging its absolute
constants. For an initial packet subdivide the
omitted half-planes as on page fourteen at
cost $N^C$. Sum the tests for these choices.
It is at least one in the initial packet with
all $d_j<=100 J$, by (16) and page twenty-seven.
If there are no omitted labels the same argument
uses a trivial sign cover.

#pagebreak()
= Continuing past retained contacts

Write $V_0$ for this continuous nonnegative
plurisubharmonic test. On the open set
$
          f< -T_0, quad max_(j in S_0) d_j<3a_0/4
$
extend it by zero where the omitted depth bound
of (17) fails. This is valid by (16) and the
support condition. All its positive points
belong to a single common list of at most $E$
packets, and $V_0<=E$.

For each retained label $i$ other than $m$
consider on $f< -T_0$ the open set $d_i>a_0/2$.
Use all its connected components that meet
any of those output packets. On these components
put
$
                  B'_i= E (d_i-a_0/2),
$
and use zero elsewhere on $f< -T_0$. It is a
continuous nonnegative plurisubharmonic function.
Inside the open set the choice of component is
locally constant, and at its boundary the
submean inequality for the extension follows
from nonnegativity. By (4) we have
$d_i<=C(J+M^c R)$ there, since this label
was retained. Thus the supremum is at most
$E$ with enlarged constants by (10).
By (9) and page fourteen, the union of the
selected components uses at most $E$ packets
with the same convention. This is where the
bounded depth of a retained strength, even an
intermediate one, enters the final estimate.

Use the maximum of these functions and $V_0$
where $V_0$ is defined, keeping the maximum
with zero elsewhere. If a retained depth
exceeds $2a_0/3$ and $V_0>0$, its $B'_i$ already
dominates $V_0$. Thus this is valid pasting.
We have proved the test assertion of page four
on $f< -T_0$ with the stated depth restriction
on starts, and with both costs at most $E$.
Denote the final function by $V_1$.


#pagebreak()
= Local integration, including omitted poles

It remains to price the region of moderate field
precision. In every packet we claim
$
   integral_(-4T_0<=f<=1)
             (S+dif f dif^c f) S <= e^(C J) T_0^C .          quad (34)
$
No depth bound on any distance is used here.
We modify the local mass argument on pages
twenty-seven to twenty-nine of the #cw.

By (4) cover the test range by $e^(C J)$ balls
of radius $e^(-C_6 J)$ in $Y$, each with a
center in the range. There are at most two
small labels at the center, using a threshold
$e^(-C_7 J)$ fixed before $C_6$. Use $I'$ for
this set. Choose $C_6$ large enough that all
other roots continue to four times the ball
with small relative variation. In each ball
there are only $N^C$ choices of those continued
roots meeting the packet. For example fix root
choices in half-planes about the central values.
Comparing these with the prescribed packet tests
uses a bounded number of real polynomial sign tests
of bounded degree per label, by eliminating one
root. Use the sign count in fixed dimension on
$Y$ as in the #cw, including boundary signs.

For each of these choices keep the following
additional holomorphic coordinates for $j in I'$:
$
          w_j, quad y_j=q_j/w_j^3, quad z_j=e^(-P)/w_j .
$
They are bounded by $e^(C J)$ on the range, by
(4) and the regularizer in $f$. Work on the
algebraic graph
$
         w_j^2=G_j, quad y_j w_j^3=q_j,
                         quad z_j w_j=e^(-P)
$
over the affine quadric. Its degree is bounded
absolutely and $w_j!=0$ on it. No arithmetic
lower bound on $q_j$ enters these assertions.

#pagebreak()
= Area on the small graph

Use nested smooth cutoffs in $Y$ and the added
coordinates, supported within the enlarged
balls in $Y$ and fixed enlargements of the
geometric bounds on those coordinates. They have
compact support on the graph in the chosen
branch region. Their first and second ambient
derivative costs are geometric. Write $omega_0$
for the Euclidean form in the graph coordinates.
On these regions $f<=C J$ by the formulas with
$y_j,z_j$ kept jointly with $Y$.

All mixed masses of two of $omega_0$ and the
projective forms making up $beta$ are at most
$e^(C J)$. For two Euclidean factors use the
area formula on coordinate projections and the
bounded degree of the graph. For a projective
factor average hyperplane sections by the
Fubini–Study formula as on page twenty-nine
of the #cw. Each such section is linear in
$Y$, even with the matrix $A$ in that formula.
Two sections or one section and a coordinate
fiber therefore have bounded isolated degree.
The projection argument costs no power of the
condition number of $A$.

Replace $f$ by a smooth convex nondecreasing
truncation $f_*$ equal to $f$ above $-4T_0$
and constant below $-5T_0$. Its modulus is
at most $C T_0$. The derivative term costs
at most $dc(f_*+C' T_0)^2$ on the tested range,
with $C'$ large. Integrate by parts with the
cutoffs one factor at a time. Each replacement
of $dc f_*$ or this last form costs at most
$e^(C J) T_0^2$ and one Euclidean factor, since
the other factor is closed and positive.
Summing the balls and branch choices proves
(34). In particular we never subdivide a
distance into a number of shells involving
the depth of an omitted charge.

#pagebreak()
= The integral

On $f< -T_0$ put
$
       B=C_8 (U+J)-log norm(Y)-log norm(A Y),
                     quad V_2=(U+J)V_1^2/B .
$
By (4), $B$ is between two absolute positive
multiples of $U+J$ for large enough $C_8$.
Also $dc B=-beta$. By (5)
$
                  dc V_2 >= c' V_1^2 beta/(U+J) .
$
This follows first for a smooth plurisubharmonic
numerator variable $V_1$ by differentiation,
then for our continuous $V_1$ by local smoothing
in charts and passage to currents. In particular
$V_2$ is bounded by $E$ with increased constants
and has the same packet support.

Take a smooth probability density $l_0$ supported
in $(-3 T_0,-2 T_0)$, bounded by $C/T_0$, and put
$
           lambda= integral (v-f)_+ l_0 (v) dif v .
$
This is compactly supported inside $f< -T_0$.
Since $S$ is smooth, positive and closed, Stokes
gives
$
  & integral lambda (dc V_2) S
                 + integral V_2 (-lambda'(f)) T S \
  & quad = integral V_2 l_0 (f) dif f dif^c f S <= E ,
$
where the derivative is that of the scalar
function of $f$. We used (34), the support and
size costs, $log T_0<=C B_0$, and an enlargement
of $C$ in (1). On the input packet with
$max_j d_j<=100J$ and $f<=-4T_0$ we have
$V_1>=1$, $lambda>=c'(1-f)$, $-lambda'(f)=1$.
Thus the left side proves (2) there, since
$U+J<=U(1+J)$. On the rest use (34) directly.
This proves the integral estimate.

#pagebreak()
= Zeros and projections

For finiteness of the zero set, on the full
nonvanishing radical graph (4) makes it compact.
It is analytic in an affine manifold and thus
finite by the maximum principle. To bound any
finite list of zeros in the packet with the depth
test, we can allow $101J$ instead of $100J$ in
(2) by the same proof. Cover small neighborhoods
of these points by $N^C$ packets as on page
fourteen, also at half-plane boundaries. There
$f<=0$ on smaller neighborhoods for all large
$P$. The local logarithmic pole comparison in
the #cw gives at least a fixed positive mass
of $T^2$ at each zero in the limit. We include
the argument for clarity.

In coordinates centered at an isolated zero take
a closed ball on whose boundary the field has no
zero. For $0<epsilon<1$ the function
$
               b_epsilon=frac(1,4) log(norm(z)^2+epsilon)-C'
$
is plurisubharmonic. Take $C'$ large so that
$b_epsilon<f$ near the boundary uniformly in
$P$. At the center $f$ has the upper bound
$log(norm(z)+e^(-P))+C''$ on this ball by
holomorphy and nonvanishing of all roots. Thus
for a fixed small inner ball, $f<b_epsilon$
on it when $e^(-P)<=epsilon$. Choose the inner
radius small after the constants. Integrating
the square of $dc max(f,b_epsilon)$ costs exactly
the mass of $T^2$ on the ball by Stokes, using
a smooth convex maximum equal to each entry
where the gap exceeds a small constant. The
inner contribution is bounded below uniformly
as $epsilon$ decreases by rescaling
$z=sqrt(epsilon) z'$. Use disjoint balls and
(2) with $U=1$, $A$ the identity, to obtain (1).

#pagebreak()
= The angular chart

Take the chart of (3), with the real sphere
and the tangent coordinates on page three of
the #sc. On that chart write $Y'=(x,1)$,
$G'_j=Q_j (x)$. The normalization $Y=Y'/G'_m$
gives $G_j=G'_j/G'_m$. The test center
has $Q_j>=e^(-L)max(1,s)$ for every $j$.
Across the rescaled unit ball in the tangent
variables the relative changes are less than
$1/(100 N)$ by the choice of $D$ there.
Thus $d_j<=100 J$ throughout, and every chosen
local branch belongs to one packet.

Use the metric construction on page sixteen
of the #sc, pulling it back by the linear scaling
from $Y'$ to the representative $(x,1/a)$
there, $a=1/max(1,s)$. Normalize the operator
norm by a scalar. This gives $U=C D$, and
$beta>=c' omega_0$ in the rescaled chart for
the ordinary Euclidean form $omega_0$, since
multiplying the argument by a nonzero
holomorphic scalar does not change the form.
If the tested set is nonempty we have $f<=0$
on this chart and $f<=-P/2$ on the tested set
by the explicit formulas and the derivative
bounds of the #sc. In detail the field on $Y'$
is $h(x)$ up to sign, and the costs before
rescaling are at most $e^(C (L+abs(log s)))$,
including the norm and regularizer contributions.
Also $norm(grad f)<=exp(P+C D)$ by the lower
bound from the regularizer. Take the constants
in $D$ and the lower bound $P>=E D$ sufficiently
large.

Consequently (2) gives
$
          integral ((1-f) omega_0+T)(omega_0+T)<= E D .
$
Apply pages five to eight of the #cap exactly
as on the last page of the #sc to get (3).
This finishes the proof. The radius separations
remain in force. The sign test on a fixed sphere
does not by itself count spatial equilibria at
a prescribed probe strength.
