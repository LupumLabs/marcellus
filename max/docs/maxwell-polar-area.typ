#set document(title: "Area and escape on an unperturbed Coulomb curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pc = link("maxwell-packet-curves.typ")[packet theorem on a curve]
#let cp = link("maxwell-complex-planes.typ")[complex plane estimate]
#let hp = link("maxwell-harmonic-planes.typ")[harmonic plane estimate]
#let tp = link("maxwell-transverse-pair.typ")[uniform pair theorem]
#let pr = link("maxwell-profile.typ")[profile argument]
#let gl = link("maxwell-green-levels.typ")[Green level argument]
#let Re = math.op("Re")
#let Im = math.op("Im")
#let vol = math.op("vol")
#let ord = math.op("ord")
#let grad = math.nabla

= Area on an unperturbed Coulomb curve

Take $n>=4$ real sites $p_i$ in the unit ball of
three-space. Assume the least singular value of
any four distinct columns among
$
         (1,p_i,norm(p_i)^2), quad (0,0,1)
$
is at least $e^(-L)$, where $L>=log(n+2)$.
Use nonzero complex strengths with
$abs(q_1)=max_i abs(q_i)=1$.

We choose two linear combinations of field equations.
Their common zeros on the distance graph give a
curve through *all* equilibria, with the original
strengths. For each square root prescribe an open
half-plane through zero, calling the list a packet.

*Result.* In a bounded field range, both the area
of the curve and the outward flux of the logarithm
of the field norm are at most $exp(C L)$ in each
packet. The same two rows work for every packet.
There is no cost for ratios of strengths. With
polynomial site margins the bound is polynomial.

On the boundary of this range, the flux dominates
the sum of harmonic measures from the equilibria.
Consequently a large number of real equilibria
forces the exit distribution to spread over many
different sign choices. The estimate by itself
still permits such spreading.

This is a paper proof. We pass from a scalar equation
to two equations by estimating an integral of the
negative logarithm on the first surface. Near very
weak poles we keep the individual field contributions
as coordinates. At most three are needed at a time.

#pagebreak()
= The curve

Use the bilinear dot and cross products and Hermitian
norms. Take $z in CC^3$ and put
$
 b_i=p_i-p_1, quad u=z dot z, quad G_i=1-2 b_i dot z+norm(b_i)^2 u, \
 d_i=z-u b_i, quad C_i=(d_i,z times b_i).
$
On the smooth threefold $X$ given by
$v_i^2=G_i!=0$, $v_1=1$, define
$
 W_i=frac(q_i C_i,v_i^3), quad H=(f,g)=sum_i W_i in CC^6.
$
These functions include the values on $u=0$.
For real $x$ off the sites set
$
 r_i=norm(x-p_i), quad z=frac(x-p_1,r_1^2), quad v_i=r_i/r_1 .
$
Then $f=r_1 sum_i q_i (x-p_i)/r_i^3$ and
$z times f=-u g$. Every physical equilibrium
gives a distinct point of $H=0$ in the packet
$Re v_i>0$. There may be other zeros.

*Theorem.* The set $norm(H)<=3$ is compact in $X$,
and $H=0$ is finite. There are unit complex linear
forms $a,b$ on $CC^6$ for which
$
                 Y={a H=b H=0} subset X
$
is a curve smooth off $H=0$, with the following
properties. Use its reduced structure and work
on its normalization. For every packet $cal(P)$,
$
 integral_(cal(P) inter {norm(H)<=2}) norm(grad Phi)^2 dif A <= e^(C L), quad (1) \
      Phi=(z,H,(v_i,G_i,W_i)_(i=1)^n) .
$
These are Dirichlet integrals, using any smooth
conformal metric on the normalization. For a
vector we sum the component energies. All constants
$C$ are absolute and can change with the estimate.

#pagebreak()
= Boundary and counting consequence

Let $1<r<2$ be any regular value of $norm(H)$ on
the curve. Write $Omega={norm(H)<r}$ there.
Its closure is compact with smooth boundary.
Use $dif s$ for arc length and put
$
     dif mu_r=frac(1,2pi) norm(grad log norm(H)) dif s
                                     quad "on" partial Omega .
$
The same choice in the theorem gives
$
             mu_r (cal(P))<=e^(C L)                            quad (2)
$
for every packet. Moreover, as measures on this
boundary,
$
   sum_(P:H(P)=0) m_P omega_P <= mu_r, quad
       m_P=min_j ord_P H_j>=1,                               quad (3)
$
where the orders are taken on the normalization
and $omega_P$ is harmonic measure in the component
containing $P$. An identically zero entry has
infinite order. These weights count zeros on
branches. We need no comparison with the full
local intersection multiplicity in three variables.

For example, mark one branch for each physical
equilibrium. For *any* list of $N$ packets, at
most $N e^(C L)/p$ of the marked starts can have
probability at least $p>0$ of exiting in their union.
The list can depend on the entire configuration
and on the chosen rows.

At polynomial site margins, a population of size
$exp(epsilon n)$, $epsilon>0$ fixed, would have
exponentially small *mean* probability of exiting
in any common list of $exp(o(n))$ packets. This
concerns the actual curve $Y$. No movement of the
strengths or regularity at the starts is required.

#pagebreak()
= A compact range for the field

We first show throughout $norm(H)<=3$ that
$
   norm(z)+max_i norm(W_i)<=e^(C L), quad
                       abs(G_i)>=abs(q_i)e^(-C L).            quad (4)
$
Translate the site columns by $-p_1$, changing
the singular value bound by a bounded factor.
In particular the site distances are at least
$e^(-C L)$ and every three sites are noncollinear,
using also the column at infinity.

Write $N=max(1,abs(u),norm(z))$ and put
$
       (U,Z,w)=frac((u,z,1),N), quad
       gamma_i=G_i/N=w-2 b_i dot Z+norm(b_i)^2 U .
$
At most three of the $abs(gamma_i)$ are below
$e^(-C_0 L)$ for a sufficiently large absolute
$C_0$. Indeed this is the null projection estimate
on page five of the #cp. The same proof applies
to any four sites. For the form with quadratic
part $2(U w-Z dot Z)$ the sum of any two distinct
site columns has positive square equal to twice
their squared distance. The orthogonal line to
the four columns therefore has negative square
on real unit vectors, bounded away from zero by
$e^(-C L)$. Complex multiples of these vectors
have the same bound in modulus at unit norm.
Four small pairings would put our normalized
null vector within $e^(-(C_0-C)L)$ of that line.

Consider the limit equations $w=0$, $Z dot Z=0$
with $max(abs(U),norm(Z))=1$. Suppose the contact
list $gamma_i=0$ includes label one and one or
two other labels. Then $Z!=0$ and the columns
$
                  (Z-U b_i,Z times b_i)
$
on this list are independent, as we verify next.

#pagebreak()
= Excluding escape at infinity

If $Z$ were in the complex span of the one or two
nonzero $b_i$ on the list, the equations
$2 b_i dot Z=U norm(b_i)^2$ would give $Z=U c$
with $c$ real and nonzero, by the invertible real
Gram matrix. This contradicts nullity and $Z!=0$,
the latter following from a nonzero $b_i$ and
normalization. In a column relation the combination
of the $b_i$ is parallel to $Z$ by the cross product.
It must then vanish. The nonzero $b_i$ are independent
and the remaining anchor column is nonzero.

Consequently for a sufficiently large absolute
$C_1>=C_0$, if $w<=e^(-C_1 L)$ and the list of
$abs(gamma_i)<=e^(-C_1 L)$ includes at least two
labels, these normalized columns have least
singular value at least $e^(-C_1 L)$. Here and
below a fixed-dimensional compactness argument can
be made quantitative as follows. For the specified
two or three sites keep the original margin with
infinity, using sublists if necessary. Minimize the
maximum of $w$, the indicated $abs(gamma_i)$ and
the least singular value on the compact normalized
null data with $0<=w<=1$. The minimum is positive
by the exact argument and semialgebraic in
$t=e^(-L)$ by real quantifier elimination. It is
at least $t^C$. Indeed near zero its graph lies on
a nonzero polynomial by a semialgebraic description
and empty interior. Remove factors of the value
variable and use a root bound on its reciprocal.
Away from zero use compactness. Only finitely
many formats occur. Increase $C_1$ for strict slack.

If $N>e^(C_1 L)$ the list contains the anchor.
Outside it all terms are at most $e^(C L)/sqrt(N)$.
If alone, the anchor has norm $norm(z)$, hence is
bounded by $e^(C L)$ by subtraction. Otherwise the
column bound gives $N abs(q_1)<=e^(C L)$, using
$v_1=1$. This bounds $norm(z)$ in either case.

#pagebreak()
= Finite contacts

Now use $norm(z)<=e^(C L)$. For a sufficiently
large fixed $c$, at most three labels have
$abs(G_i)<=e^(-c L)$. Whenever at least two do,
their columns $C_i$ have least singular value
at least $e^(-C L)$. This is the independence
argument on pages thirty-seven and thirty-eight
of the #pr. For clarity, at exact contacts with
$u!=0$ the bilinear Gram matrix of the $d_i$
has diagonal zero and entries
$-u^2 norm(b_i-b_j)^2/2$ off the diagonal, hence
is invertible in sizes two and three. At $u=0$
three contacts are impossible by including
infinity in the four-column test. For a pair,
$z!=0$, and a relation would require opposite
coefficients and $z$ parallel to a nonzero real
difference vector, impossible for a null vector.
One can quantify by the same minimum argument
as above on the bounded boxes in $z$ (enlarge
the exponent to an integer).

All other $W_i$ are bounded by $e^(C L)$.
Independence, or subtraction for a single term,
therefore bounds every $W_i$. To bound $G_i$ at
a contact put $w'=z-b_i/norm(b_i)^2$. Then
$
     G_i=norm(b_i)^2 (w' dot w'), quad
     d_i=S_i w'-b_i (w' dot w')
$
where $S_i$ is real orthogonal reflection across
$b_i^perp$. The last term has norm at most
$sqrt(abs(G_i)) norm(w')$, so
$norm(d_i)>=sqrt(abs(G_i))/(2 norm(b_i))$ for
$abs(G_i)<=1/4$. This proves (4).

It follows that $norm(H)<=3$ is compact for
each fixed array. The zero set of $H$ is a compact
analytic subset of an affine space, hence finite
by the maximum principle. This includes zeros
on $u=0$.

#pagebreak()
= Charts for measuring area

Cover $norm(z)<=e^(C L)$ from (4) by $e^(O(L))$
balls of radius $e^(-c' L)$ with a sufficiently
large fixed $c'$. On the concentric balls of
four times the radius take as exceptional the
set $I$ of at most three labels with
$abs(G_i)<=e^(-c L)$ at the center. The other
$G_i$ vary by at most a hundredth of their
central moduli. Fix one holomorphic square root
for each of these ordinary labels on the enlarged
ball. Their contribution $H^0$ to $H$, and each
ordinary $W_i$ and its first derivatives, are
bounded there by $e^(C L)$.

Include all sign choices at $I$ and use the
following *ambient* coordinates.
$
                 xi=(z,(v_i,W_i)_(i in I)).
$
The local threefold in these coordinates is an
open part of an algebraic set of absolutely bounded
degree. Indeed its equations are
$v_i^2=G_i$, $v_i^3 W_i=q_i C_i$ on $v_i!=0$
for $i in I$, in bounded dimension. On it
$
                 H=H^0 (z)+sum_(i in I) W_i .
$
This formula extends holomorphically in the
ambient coordinates. Its derivatives are bounded
by $e^(C L)$.

For each such chart restrict the extra coordinates
to a ball of radius $e^(C' L)$ large enough to
include (4) with room to spare, also allowing
twice and three times this radius. Smooth cutoffs
equal to one on the smaller boxes and supported
inside the larger ones have first two derivatives
at most $e^(C L)$ in $xi$. They have compact
support on the threefold. At any omitted divisor
$G_i=0$ with $i in I$, $norm(W_i)$ tends to
infinity by the preceding estimate. Here we use
$q_i!=0$ but no uniform lower bound.

#pagebreak()
= A scalar surface

Choose $a$ generically on the complex unit sphere of
rows and write $V={a H=0}$. Off $H=0$ it is smooth
with nonvanishing defining differential, by Sard's
theorem with the row as parameter. Indeed the
incidence equation is submersive in the row
there, also on the unit sphere at a zero. On
the finite base set $H=0$ the hypersurface has
pure dimension two. Use the induced volume on
the smooth part in each chart.

For any ambient ball of radius $rho$, in any
one enlarged chart with fixed ordinary signs,
$
                  vol_4 (V inter B_rho)<=n^C rho^4.            quad (5)
$
Project to each pair of complex coordinates of
$xi$. At a regular point of the projection on
$V$ the two coordinate equations have independent
differentials on the local threefold as well.
Their fiber there is a smooth complex curve and
$a H$ has a simple zero on it.

The algebraic curve components through such points
have absolutely bounded total degree by Bézout,
using only the threefold equations in $xi$ and the
two linear constraints. On each projective
normalization the genus is bounded by an absolute
constant, for example by generic plane projection.
Coordinate functions and all $G_i$ have bounded
polar degree there. Ignore components missing the
open graph. The equation $a H=0$ on this curve
uses the ordinary radicals in one packet, since
each chosen root varies little relative to its
central value. The remaining terms are rational
in $xi$. In the #pc there are $O(n)$ terms, and
the sums of the degrees and of the coefficient
pole orders after taking parity are $O(n)$. Thus
there are at most $n^C$ regular preimages in
the chart. The area formula and the sum of squared
two-row minors of an orthonormal tangent frame
give (5). Null sets at the finitely many base
points do not enter.

#pagebreak()
= A small-field tail on the surface

We will prove, in each enlarged chart,
$
 vol_4 (V inter {norm(H)<=e^(-T)})
                 <=exp(-T/n^C) quad (T>=n^(C') L),             quad (6)
$
for absolute constants. In particular by (5) and
integration of the tail,
$
             integral_V abs(log norm(H)) dif vol_4<=e^(C L)     quad (7)
$
there. The positive part is bounded pointwise by
$C L$ on our boxes. All bounds are uniform in
the first row chosen above.

Here is the plan for (6). At a suitable scale,
points of small field are close in $z$ to
polynomial curves of polynomial degree. Cover those
curves by balls. Two real dimensions of packing
cost leave room in (5), provided the extra graph
coordinates can also be recovered to nearly the
same precision. This recovery uses the *vector*
field bound. A scalar equation alone would allow
large cancellations.

Let $M$ be a sufficiently large fixed power of $n$,
chosen after the other powers in the proof. Use
$
      h_0=T/(2 M^4), quad h_(j+1)=M h_j
                  quad (0<=j<4) .
$
Choose $C'$ large enough that $h_0$ exceeds a
sufficiently large constant times $L$. At a point
of (6), some interval $(h_j,h_(j+1))$ is empty of
depths $-log abs(G_i)$, since at most three exceed
$h_0$. Put $h=h_j$. Call the labels with depth
at least $M h$ deep, and write $J$ for their set.
Then $J subset I$ and the other depths are at
most $h$. In particular the anchor is outside $J$.

We treat each choice of $j,J$ separately. In estimates
on these scales, $P(n)$ denotes varying absolute
polynomial upper bounds independent of $M,T,L$.

#pagebreak()
= The transverse tests

Use one of the following lists $U$ in $z$, on
the chosen signs outside $J$.
$
  U=cases(
      H & "if" J=emptyset,
      (G_i,d_i times f^i) & "if" J={i},
      (G_i,G_k) & "if" i!=k " in " J,
  )
$
Here $f^i$ is the first block of $H$ omitting
label $i$. Choose one pair if there are three
deep labels. At the tested point
$
                           norm(U)<=e^(-M h/2).                quad (8)
$
Indeed $d_i times f^i=d_i times f$, and
$T>=2 M h$. The lists are holomorphic with size
at most $e^(C h)$ in a ball of radius $e^(-C h)$,
using only the nondeep denominators.

In each case use integers $K,Q<=P(n)$,
$Q=K(K+6)$. With $N_Q=binom(Q+2,2)$ some real
orthonormal two-frame gives a minor of size
$N_Q-K$ and modulus at least $e^(-P(n) h)$
in the matrix of Taylor coefficients through
degree $Q$ of
$
     w^alpha U_l (z+E w), quad abs(alpha)<=Q .
$
For $J=emptyset$ use page two of the #cp with
scale $C h$. For one or two selected contacts use
the appendix beginning on page nineteen of the
#hp at scale $C h$, retaining as original sites
those outside $J$. Take the respective $K$ in
each statement. The smallness required of the
one or two contacts holds by the choice of $M$.
The maximum strength on the retained set is one.

A common list of $exp(P(n)h)$ frames suffices,
with a change of polynomial in the lower bound.
Indeed the minor is polynomial in frame entries
with degree at most $Q N_Q$ and norm of its first
derivative at most $e^(P(n) h)$ on the unit
frames by Cauchy estimates and expansion. Use a
net with that enlarged logarithmic precision.

#pagebreak()
= Polynomial curves near the tested points

Put $A=n^d h$ for a sufficiently large absolute
$d$. Choose it after all preceding polynomial
losses and before $M$. Use the #tp, pages two
and three, with this $A$ and $p$ a fixed polynomial
upper bound for $n,Q$ and the list size.
Complete each frame to coordinates $(y_1,y_2,t)$.
Group the tested centers into balls of radius
$e^(-A/1000)$ in $z$, fixing a frame and the signs
of the nondeep roots on each ball. A lattice cover,
even allowing $2^n$ signs and the entire frame net,
costs at most $e^(A/10)$ groups. Each occupied ball
continues the nondeep roots on its enlargement
to radius $e^(-C h)$ about its center, increasing
the absolute $C$ if necessary. The chart assumptions
of that theorem follow from the bounds on $U$ and
the minors.

Thus with $delta=exp(-p^C A)$ there are two
polynomial combinations $g_1,g_2$ of the entries of
$U$, with multiplier degrees at most $P(n)$ and
coefficients bounded by one. At each tested point
there is a transverse bidisk centered there at
fixed $t$, of radii at most $e^(-A)/4$, with
$norm(g)_infinity>=10 delta$ on its boundary.
For $M$ sufficiently large, (8) gives
$norm(g)_infinity<=delta$ at the center. Subtracting
the value there shows that the transverse count
is positive. The same holds if both equations are
perturbed by at most $delta$ on the bidisk.

On twice each grouping ball, approximate both
functions by Taylor polynomials to error $delta/4$.
Degree $P(n)$ suffices by Cauchy on the enlarged
chart, where the norm is at most $e^(P(n)h)$.
Indeed each additional degree gains $e^(-A/2000)$
on the smaller ball up to a fixed prefactor,
using $A/h$ large.

#pagebreak()
= Lifting the covering

Add generic constants of modulus less than
$delta/4$ to the two polynomials. Their common
zeros form a smooth algebraic curve of degree at
most $P(n)$ by Sard and Bézout. It is nonempty
for an occupied group by the transverse count,
and comes within $e^(-A)$ of every tested center.

In $norm(z)<=2 e^(C L)$ a curve of this degree
has area at most $P(n)e^(C L)$ by projection to
the three axes. A ball of radius $e^(-A)$ about
any of its points contains area at least
$pi e^(-2A)$ by monotonicity for complex curves.
Using disjoint balls with centers close to our
tested points, then enlarging, covers those points
by at most $P(n) exp(2 A+C L)$ balls of radius
$5e^(-A)$ in each group.

For centers of the same group in such a ball,
the nondeep $v_i,W_i$ differ by at most
$e^(-A+C h)$ by the derivative bounds on the
larger chart. The deep $v_i$ have size at most
$e^(-M h/2)$ and
$
             sum_(i in J) W_i=H-sum_(i in.not J) W_i .
$
This controls the differences of the deep $W_i$
for a singleton. For a larger $J$ use the left
inverse of the columns $C_i$ at one center. Its
norm is at most $e^(C L)$ by page six. The
coefficients $q_i/v_i^3$ at the other center are
also at most $e^(C L)$ by (4) and independence.
The change of the columns costs $e^(-A+C L)$.
Thus every lifted cluster has diameter at most
$e^(-0.95 A)$ in $xi$.

Including the groups, at most $e^(2.2 A)$ balls
of this last radius suffice for the fixed scale
and deep set. By (5) their total volume on $V$
is at most $n^C e^(-1.6 A)$. Summing over the
four scales and $J$ proves (6), since
$A>=T/(2 M^4)$.

#pagebreak()
= The second row

Choose $b$ uniformly on the complex unit sphere
of rows. With probability one the restriction
of $b H$ to $V$ is transverse to zero off $H=0$,
by the same incidence argument as for $a$.
No component of $V$ can be contained in $Y$.
Thus $Y$ has pure dimension one also at its
base points, by the dimension theorem for two
equations on a smooth threefold. Its normalization
is finite over $Y$ and is an isomorphism off
the base points.

In a fixed enlarged chart put
$
                R_b=log frac(norm(H),abs(b H))>=0
$
away from $H=0$. At every such point the expectation
of $exp(R_b)$ is bounded by an absolute constant,
since a coordinate of a uniform complex unit vector
in dimension six has bounded planar density.
For a chart of positive volume on $V$ use that
volume normalized to probability. Jensen and Fubini
give
$
    "E"_b exp( integral_V R_b frac(dif vol_4,vol_4 (V)))<=C .
$
The number of charts including all ordinary signs is
at most $exp(C L+n log 2)$. Markov's inequality and
a union bound give a single transverse $b$ for which
the mean of $R_b$ on every such chart is at most
$C'(L+n)$. Empty charts need no estimate.

Combining (5), (7) and $L>=log(n+2)$ now gives
simultaneously
$
              integral_V abs(log abs(b H)) dif vol_4<=e^(C L).     quad (9)
$
It matters that we pay for the logarithm of the
number of ordinary sign choices in this step.

#pagebreak()
= Slicing and the Laplacian

Take a nonnegative ambient cutoff $chi$ as on page
seven, equal to one on the middle box and supported
in the largest. On the smooth part of $V$ slice
by one ambient coordinate $xi_j=lambda$. For almost
every complex $lambda$ the slice is smooth, misses
the finite base set and meets the smooth part of
$Y$ transversely when it meets it at all. These
claims follow by Sard on $V$ and $Y$ away from
the base, omitting also the base values.

On this Riemann surface the Laplacian of
$log abs(b H)$ counts its zeros with mass $2pi$
per simple zero. Test with $chi$. The absolute
value of the intrinsic Laplacian of $chi$ is at
most $e^(C L)$ since the ambient coordinates are
harmonic on the slice and their squared gradients
sum to two in its induced metric. Hence
$
  2pi sum_(Y inter {xi_j=lambda}) chi
        <=e^(C L) integral_(V inter {xi_j=lambda})
                              abs(log abs(b H)) dif A .
$
Both sides are restricted to the chart. The cutoff
has compact support there, so integration by parts
needs no terms at missing points of the slice.

Integrate over $lambda$ with planar area and sum
over $j$. The left gives $2pi integral_Y chi dif A$
by the area formula. On the right the coarea
Jacobian of each coordinate on the complex surface
is at most one. By (9) we obtain
$
             "area of " Y " on the middle box" <= e^(C L) .    quad (10)
$
This uses only scalar Laplacians on smooth curves.
In particular we have made no uniform smoothness
assumption near a base point. The preimage of those
finitely many points on the normalization contributes
zero area.

#pagebreak()
= Flux in a chart

Use another nonnegative cutoff supported in the
middle box, equal to one on the smallest box.
On the smooth part of the curve take
$
               phi=max(0,log(norm(H)/r)).
$
It vanishes near the base points. The function
$log norm(H)$ is subharmonic, so the distributional
Laplacian of $phi$ dominates the positive measure
$
                 norm(grad log norm(H)) dif s
$
on the regular level $norm(H)=r$. This is the jump
of normal derivatives, by integration by parts
on the two sides. Since $0<=phi<=C L$ on the
middle box, testing with the cutoff and applying
(10) bounds the mass on the smallest box by
$e^(C L)$. The estimate holds for every regular
$r$ simultaneously.

Likewise the integrals in (1) are bounded by
$e^(C L)$ on each smallest box by (10). Indeed
$z$ and the exceptional $v_i,W_i$ are ambient
coordinates. The other $v_i,W_i$, the $G_i$ and
$H$ extend with bounded first derivatives as on
page seven, with cost $e^(C L)$.

== From charts to packets

Fix any packet $Re(alpha_i v_i)>0$, with unit
$alpha_i$. On a given base ball the number of
ordinary branch choices that can meet the packet
is at most $n^C$. To see this let $s_i$ be a
reference root for each ordinary label. Its
direction varies by less than $pi/16$. If
$Re(alpha_i s_i)$ can change sign, then
$Im(alpha_i s_i)$ has constant nonzero sign.
Thus the required choice between $s_i$ and
$-s_i$ is determined, where admissible, by the
sign of $Im(alpha_i^2 G_i)$.

#pagebreak()
= Escape from the starts

The last signs are signs of real affine forms
of $(z,u) in CC^4$. There are at most $n^C$
patterns by the hyperplane arrangement bound in
fixed dimension, including faces. The remaining
ordinary labels each allow at most one choice
throughout the ball. The exceptional signs were
already included in (10). Summing over these
choices and the $e^(C L)$ balls proves (1), (2)
by the coverage in (4).

Finally, $overline(Omega)$ is compact on the
normalization by (4) and finiteness of normalization.
There are no compact components without boundary,
since they would map to points in affine space.
On each component test the Laplacian of
$log(norm(H)/r)$ against the harmonic extension
of nonnegative smooth boundary data. At $P$ the
function is $m_P log abs(t)$ plus a smooth term
in a local parameter $t$, and its Laplacian
elsewhere is nonnegative. The function vanishes
on the boundary with outward derivative
$norm(grad log norm(H))$. Green's identity gives
(3), extending to continuous data by approximation.

== The remaining issue

The #gl needs an area bound on a domain through
which signs are transported. Here a union of $N$
packets costs at most $N e^(C L)$ for area, but
taking all packets can cost an exponential. One
cannot assume that the relevant paths stay in
the input packet. A bound on the number of packets
needed to capture sufficient exit probability,
even when the paths themselves are unrestricted,
would suffice by (2) and (3).
