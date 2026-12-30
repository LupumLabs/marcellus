#set document(title: "Nested scales in the twisted cubic count")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.98em)
#show heading: set text(fill: rgb("#18494a"))
#let shrink = link("maxwell-shrinking-cubic.typ")[the shrinking arc argument]
#let cad = link("https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf")[Coste, #emph[An Introduction to Semialgebraic Geometry], chapters 2 and 4]
#let len = math.op("len")
#let diam = math.op("diam")
#let dist = math.op("dist")
#let wind = math.op("wind")
#let sgn = math.op("sgn")

= A cubic count with no spacing hypothesis

For $p(t)=(t,t^2,t^3)$, take $n>=2$ real parameters
$-K<=t_1<dots<t_n<=K$ and nonzero real strengths $q_i$.
Write $d$ for the number of changes of sign in their order and
$Q=max_i abs(q_i)$. Fix $eta,kappa>0$. Impose the following condition
on every nonempty proper consecutive block $I$ of labels, writing
$t_I={t_i:i in I}$.
$
  diam(t_I)<=kappa dist(t_I,t_(I^c))
        quad ==> quad abs(sum_(i in I) q_i)>= eta Q . quad (1)
$

*Theorem.* For $t_n-t_1$ sufficiently small in terms of
$n,K,eta,kappa$ alone, the number of distinct equilibria of
$
         sum_i q_i frac(x-p(t_i),norm(x-p(t_i))^3)=0,
             quad x != p(t_i) " for every " i
$
is at most
$
          (2d+1)^3+2(d+4)(d+1)(n-1) . quad (2)
$
If $abs(sum_i q_i)>=eta Q$, omit the first term after decreasing
the threshold if necessary. This is linear for bounded $d$ and
cubic for arbitrary signs. There is no assumption on the derivatives
at the zeros.

Condition (1) includes singletons. It allows arbitrary ratios of
successive parameter gaps and places no restriction on the sum
over the entire array. In particular with $eta=1$ one may take equal absolute
strengths and arbitrary signs provided every block tested in (1)
has unequal numbers of positive and negative labels.

#pagebreak()
= The change at a smaller scale

The same degree of growth was obtained in #shrink with a lower
bound on normalized gaps and with no charge restriction. Here
the parameters can approach one another on arbitrarily many
different scales. In the proof we let the whole arc shrink with
$n$ fixed. All constants used in taking limits may depend on
$n$. Our count will only involve $n$ and $d$ as in (2).

Fix one cluster of half-width $rho$ much smaller than the
half-width $delta$ of the whole arc. In local units the other
sites go to infinity. They disappear from the limiting force.
But the limiting sites are collinear, and the resulting
equilibrium circles still need to be resolved into points.

The angular coordinates used to count the points can only be
complexified on a disk small enough to keep *all* the distant
radicals under control. That disk now has radius of order
$epsilon=rho/delta$. Most of the angular information from the
nearby sites can be lost there.

We exploit the same distant sites that constrained the radius.
On an annulus in the rescaled angular coordinate $Z$, the
equation left over on each relevant branch has the form
$
     C+b Z + sum_a frac(Q_a,abs(a)) (1+a Z)^(-3/2)+o(1).
$
Here $C$ can vary between branches and can even be unbounded.
The $a$ are the nonzero limits of parameter offsets divided
by $delta$. The net charge at each is nonzero by (1).
A coefficient between orders two and $d+2$ cannot vanish.

We will justify this expansion including at multiple roots.
The essential device is to differentiate the potential along a
branch on which two derivatives are already small. We only
need a qualitative bound on the lengths of the paths of integration.

#pagebreak()
= Organizing the scales

Suppose (2) fails along a sequence with $delta=(t_n-t_1)/2 ->0$,
normalizing $Q=1$. Use the same contradiction setup for the
version omitting the first term. Take subsequences throughout.
Fix all signs, and take limits of all strengths and centers.

Start with the full block. For a block of at least two labels
let $a$ be the midpoint of its extreme parameters and $rho$ half
their separation. Form
$
                    w_i=(t_i-a)/rho
$
for all labels. Pass to limits of $w_i$ inside the block.
The children of the block are the classes with equal limits.
There are at least two and they are consecutive blocks. Repeat
down to singletons. This needs only finitely many subsequences.

At every split the distance between children is comparable
to the half-width of the parent and each child has diameter
of smaller order. Thus every child satisfies the premise of
(1) eventually. All limiting child strengths, formed by summing
within a child, have magnitude at least $eta$. The sites outside
a block have $abs(w_i)->infinity$. Every proper block with at
least two members has $epsilon=rho/delta ->0$.

At a split with $m$ children, their limits and summed strengths
give a real collinear configuration at $m$ distinct nodes in
$[-1,1]$. Its number of changes of sign is at most $d$. Indeed
the sign of each child is attained by at least one of its members.
Also
$
                sum_"splits" (m-1)=n-1 . quad (3)
$
The constants of comparability in this argument are allowed
to depend on the sequence of arrays.

#pagebreak()
= Covering the equilibria

At the top scale the limiting child moments through degree $d$
cannot all vanish, by testing against a polynomial with a simple
root at each change of sign and no other roots. The exterior
argument on pages three and four of #shrink therefore gives,
after subselection, a fixed $C$ and at most $(2d+1)^3$ roots
with
$
                   norm(x-p(a))>=C delta .
$
That argument uses only the upper bound on the normalized
parameters, the bounded strengths and the nonvanishing of a
limiting moment. For its normalization divide all strengths by
$sum_i abs(q_i) in [1,n]$. If the full net charge has magnitude at least
$eta$, there are no roots here for $C$ large. Indeed at distance
$R$ the monopole has magnitude at least $eta/R^2$, while the
remainder is $O_(n,K)(delta/R^3)$.

Suppose a sequence of remaining roots is bounded in the units
of a block, meaning $(x-p(a))/rho$ is bounded. Take a limit.
Off the child sites the scaled field tends to the collinear
field of the children, with the common tangent length supplying
a constant scale factor. This follows by multiplying the field
by $rho^2$. Thus we obtain a meridian equilibrium of that split.

If instead the limit is a child site, the distance to that
child's midpoint in space is $o(rho)$. It must be bounded
in units of the child's half-width. Otherwise the child would
act as a monopole at this distance, with lower bound given by
(1), while the rest of the field is $O(rho^(-2))$, with the constant allowed to depend on the
limiting child gaps of this split. For a
singleton the monopole is exact and such an approach is impossible.
Descending the tree therefore ends at a meridian equilibrium
away from the child sites at some split.

It suffices to cover a neighborhood in the scaled variables
of each such limiting position, including all angles of an
equilibrium circle. Otherwise a sequence outside those
neighborhoods would contradict this descent.

#pagebreak()
= The local budget

Use longitudinal coordinate $T$ and radial coordinate $R>=0$
on the limiting line, with the common tangent length divided
out. At a meridian equilibrium let $j$ be the order of its
two-component field and put
$
 N=cases(j^2 &"on the axis",2 j^2 &"off the axis").
$
By pages thirteen and fourteen of #shrink,
$
               sum_"one split" N <= (d+1)(m-1). quad (4)
$
Indeed the axial orders plus twice the off-axis orders sum
to at most $m-1$, and each order is at most $d+1$.
For the limiting moments
$
  m_l=sum_h frac(Q_h b_h^l,(v+u b_h+b_h^2)^(3/2)),
$
where the $b_h,Q_h$ are the distinct child nodes and net
strengths, let
$
            B=m_1+u m_0/2, quad Delta=4v-u^2.
$
In the two variables $u,v$ at $u=-2T,v=T^2+R^2$ we have
$
                   len(B,Delta m_0^2)=N . quad (5)
$
Here length means the dimension of the local formal quotient
over the complex numbers. The meridian equations are the two
inside (5). In particular the meridian point is isolated even
over the complex numbers.

At the top split, all normalized parameters remain bounded.
Near each meridian point off the children, the limiting moments
combine exactly by summing within children. Thus the ordinary
case of #shrink on page fifteen applies verbatim, giving a
bound $2 max(1,d-1)N$. We prove the bound $2(d+4)N$ at each
remaining split.

#pagebreak()
= Angular coordinates for a proper block

Fix a proper block and a meridian point in (5). Translate the
origin to $p(a)$, using $x$ for the translated variable. Put
$
  P(t)=p(a+t)-p(a)=D(t,t^2,t^3)^top, quad
  G=D^top D, quad H=G^(-1).
$
The real matrices and their inverses stay bounded. Use the
four coordinates $u,v,L,b$ defined by
$
  xi=D^top x, quad A=G_(11)-2xi_2, quad k=rho^2/A, \
  u=frac(-2 xi_1,rho A), quad v=frac(x dot x,rho^2 A), \
  L=frac(G_(11) k-rho^2,epsilon rho), quad
  b=frac(-2 rho xi_3,epsilon A).
$
At real roots bounded in block units, $A$ stays positive,
$u,v$ stay bounded and $L,b=O(rho^2/epsilon)=o(1)$.
The chart determines the position injectively, since
$
 k=frac(epsilon rho (delta+L),G_(11)), quad
 Y=(-rho^2 u/epsilon,L,-b)^top, quad
 xi=frac(epsilon rho,2k)Y .
$
In these coordinates, now complex, the cone equation is
$
        F_1=Y^top H Y-4 rho^2 k v/epsilon^2=0. quad (6)
$
Here and below dot products and transposes are bilinear in
the complex coordinates. At the limit (6) becomes
$
             (0,L,-b) H (0,L,-b)^top=0 .
$
Use the limiting matrices when taking limits. This is the union
of two planes $b=beta L$ with conjugate nonreal slopes, since
$H$ is positive definite over the reals. We keep $L$ as base
coordinate throughout the argument.

#pagebreak()
= Holomorphic radicals on the chart

Write
$
 Z=b+frac(2G_(12),G_(11))(delta+L), quad
 g(t)=2 G_(13)+G_(22)+2 t G_(23)+t^2 G_(33).
$
The squared distance divided by $rho^2 A$ at the site with
parameter offset $rho w$ is
$
           h(w)=v+u w+w^2+epsilon Z w^3+k w^4 g(rho w).
$
For near labels, those of this block, its limit at $w_i$ is
$v+u b_h+b_h^2$ for the corresponding child. This is positive
at the meridian point. For a far label put $a_i=epsilon w_i$.
Then $abs(a_i)<=2$ and
$
 frac(h(w_i),w_i^2)=1+frac(u,w_i)+frac(v,w_i^2)+a_i Z
          +frac(delta(delta+L),G_(11)) a_i^2 g(delta a_i).
$
Thus on a fixed complex neighborhood of the point
$
                      (u,v,L,b)=(-2T,T^2+R^2,0,0)
$
both the near and the divided far expressions have real part
bounded away from zero, uniformly for late arrays. Use the
square roots with positive real part, restoring a factor
$abs(w_i)$ for far labels. With all labels included put
$
       U=sum_i frac(q_i,sqrt(h(w_i))), quad
       M_j=sum_i frac(q_i w_i^j,h(w_i)^(3/2)).
$
We have $M_j -> m_j$ for $0<=j<=2$, while $M_3$ stays bounded.
All convergence here is uniform on smaller compact subsets.
In particular far labels do disappear from the first three
moments, at every point of this neighborhood.

#pagebreak()
= Three necessary rows on the cone

Define
$
    V=(M_1,rho M_2,rho^2 M_3)^top, quad
    S=G_(11) M_0-2 rho (G V)_2, quad
    t=(H Y)_3.
$
The following rows all vanish at physical roots.
$
 B_* &= frac((G V)_1+u S/2,G_(11)), \
 W_* &= frac(4,G_(11))(v S M_0-V^top G V), \
 K_* &= t M_0-frac(2k rho^2,epsilon) M_3, \
 J_* &= t M_2-rho (H Y)_2 M_3 .
$
Indeed $x M_0=rho D V$ gives $A M_0=S$ and
$epsilon M_0 H Y=2k V$. Its first coordinate after multiplying
by $D^top$ gives the first row, and its bilinear square gives
the second. The second and third entries of $H Y$ and $V$
give the last two rows. No division by $M_0$ is used.

We take as the three equations in the fiber variables $(u,v,b)$
at fixed $L$
$
      F_1=0, quad F_2=B_*=0, quad F_3=W_*+K_*^2=0 . quad (7)
$
As a fourth equation we shall use
$
               P_*=K_*+lambda J_*=0 quad (lambda!=0). quad (8)
$
The constant $lambda$ can be chosen after the radius for $L$
has been fixed. The choice of $F_3$ moves one set of solutions
of (7) off the stationary set of the limiting potential on
each small punctured disk. This allows us to estimate the
winding of (8) on the two sets separately.

#pagebreak()
= The two parts of a limiting fiber

On a limiting plane write
$
               t=tau L, quad Z=gamma L .
$
Both constants are nonzero since these are nonzero real linear
forms in $L,b$ restricted to a nonreal slope. Equations $F_2,F_3$
in the limit generate
$
                   B, quad (Delta+tau^2 L^2) m_0^2 . quad (9)
$
Indeed $B_*$ tends to $B$ and $W_*$ tends to
$4(v m_0^2-m_1^2)$.

At $L=0$ the two planes coincide in the fiber with multiplicity
two. Equations (7) have finite length $2N$ there by (5),
since the other two limiting equations modulo $b^2$ are the
two in (5) up to row operations. Work in a small ball of the
three fiber variables about the meridian point. For all small
$abs(L)$, the limiting equations have no zeros on the sphere.
The same holds eventually in our sequence on a closed disk
$abs(L)<=r_0$ with $r_0>0$ sufficiently small.

Over $0<abs(L)<=r_0$ on each limiting plane there are two parts.

- The *stationary part* has $B=m_0=0$. It is absent if $m_0!=0$
  at the point. Otherwise it stays at the fixed meridian
  coordinates. Its multiplicity is at most $N$.
- The *extra part* has $B=Delta+tau^2 L^2=0$. It can occur
  only at an axial base point. It is disjoint from $m_0=0$,
  since (5) isolates $B=m_0=0$ and the factor $Delta+tau^2 L^2$
  is nonzero at that point for these small nonzero $L$.

All statements persist as a separation into neighborhoods on
each *closed* annulus there. We detail the multiplicity and
winding conventions next.

#pagebreak()
= A winding rule for uncertain branches

Let $F$ be a square holomorphic system in fiber coordinates $y$
depending holomorphically on $L$, on a neighborhood of a closed
ball times $abs(L)<=r$. Assume there are no zeros on the sphere
in $y$. Each fiber zero set inside is compact and hence finite
by the maximum principle. Count each zero with positive local
complex degree. The total degree is constant by homotopy. At a
point of finite formal length, the local degree is bounded by
that length. Indeed a small generic constant perturbation gives
simple zeros, and the perturbation principle on pages eight and
nine of #shrink bounds their number.

Given a holomorphic function $P$ nonzero on the fiber zeros
over $abs(L)=r$, take the product of its values over those
zeros, including repetitions. The product is continuous on the
circle by local persistence with multiplicity. Its winding about
zero is the total local degree of the augmented system $F=P=0$
in the cylinder. This system also has compact, hence finite,
zero set there.

To see the rule, perturb $F$ by a small constant vector regular
for the system both over the disk and on the circular boundary,
using Sard's theorem. The side remains free of zeros. The
boundary product changes continuously without crossing zero,
and the augmented degree is unchanged. The perturbed zero set
of $F$ is now a compact smooth complex curve with boundary.
Its projection has no critical points over the circle, since
a rank loss in the complex fiber derivative costs two real
dimensions and the boundary parameter supplies only one.
The boundary covers the circle with its positive orientation.
Apply the argument principle to $P$ on the curve, which counts
the augmented degree by local coordinates. Summing the turns
over all boundary sheets gives exactly the winding of the
product, proving the rule.

#pagebreak()
= Cost of the extra part

On a fixed annulus $r<=abs(L)<=r_0$, the fiber multisets of (7)
converge to the limiting ones with multiplicities. This follows
by isolating each limiting fiber over any base point of the
annulus and using local degree in those neighborhoods. It holds
uniformly by compactness. The limiting parts on page nine are
compact and separated there. Thus the sheets for late systems
split into the same groups on this annulus, with constant total
multiplicity for each group.

On either limiting plane the factor defining the other plane is
a unit when $L!=0$. At a stationary solution the multiplicity
is therefore bounded by $len(B,m_0^2)<=N$ by (5), as claimed.
At an extra solution we can use the two fiber equations
$
                  B=0, quad Delta+tau^2 L^2=0
$
with their local multiplicities, since $m_0$ is a unit.

On the extra part over $abs(L)=r$, the limiting value of $K_*$
is $tau L m_0!=0$. Its winding in the product is at most
$
  len(B,Delta+tau^2 L^2,L m_0)
      <= len(B,Delta)+2 len(B,m_0)=N . quad (10)
$
Indeed apply the winding rule to the two fiber equations with
$P=tau L m_0$ in a fixed small ball in $u,v$. The augmented
system has just the central zero for small $r_0$. To obtain
the inequality split the factor $L m_0$ and then use freeness
of rank two for the monic quadratic in $L$. For the last equality
in (10), $Delta$ and $m_0$ are nonzero divisors modulo $B$
by (5) and unique factorization. Thus splitting products in
that quotient adds lengths exactly.

On this circle choose $lambda!=0$ sufficiently small so that
adding $lambda J_*$ preserves nonvanishing and winding on the
limiting extra parts. The same estimate then holds on the
extra parts of late systems by convergence.

#pagebreak()
= Estimates on the stationary part

For a fixed annulus as on page eleven consider the perturbed
fiber zeros in the stationary group for one plane, when present.
Uniformly there
$
          M_0=O(rho), quad M_1=O(rho). quad (11)
$
Indeed $B_*=0$ gives
$
              M_1=-u M_0/2+O(rho)
$
and $S=G_(11) M_0+O(rho)$, since the moments through order
three are bounded. More precisely the error in $S$ is
$O(rho abs(M_0)+rho^2)$. Hence
$
       0=F_3=(Delta+t^2) M_0^2
                         +O(rho abs(M_0)+rho^2).
$
The first coefficient is bounded away from zero on this group.
This proves (11). In particular $M_0,M_1=o(epsilon)$.

Let $a_i^0$ denote the limiting $a_i$ from page seven for a far
label. The distinct nonzero values $c$ of $a_i^0$ index the
children of the *top* block other than the one containing the
present block. There is at least one. Their limiting net
strengths $Q_c$ are nonzero. Along the stationary group,
$
        M_3 = D_0+ sum_c frac(Q_c sgn(c),(1+c Z)^(3/2)) +o(1)
              = D_(*)(Z)+o(1). quad (12)
$
Here $D_0$ is constant. It combines $m_3$ at the meridian
point with the limiting sum of $q_i sgn(w_i)$ over far labels
having $a_i^0=0$. Formula (12) follows directly from the divided
expression on page seven, since the near meridian coordinates
tend uniformly to the fixed point. There is no need to bound
the number of distinct intermediate scales.

#pagebreak()
= Following roots over an annulus

We give the qualitative length observation used to integrate
along this group. Fix the annulus. On a real radial segment
$r<=L<=r_0$ or over one circuit of a circle, the fiber multisets
can be followed continuously with repetitions, with a uniform
bound along our sequence on the total variations of $u,v,b$.
The paths may be taken piecewise continuously differentiable
on open pieces. No estimate on this bound as a function of $n$
will be used.

Indeed with $n$ fixed this is a semialgebraic family. Real and
imaginary parts are real variables, all coefficients are parameters
and the square roots have positive real part. Use a piecewise
rational parametrization of the circle with finitely many pieces.
Cylindrical algebraic decomposition with parameters first gives
a uniformly bounded partition of each parameter interval on
which the distinct solutions form finitely many disjoint graphs.
See #cad. Each graph has bounded coordinate variation uniformly
in the parameters. For example the inverse images of real
levels of each coordinate have uniformly bounded numbers of
components by the same decomposition. For a partition of a
graph interval the sum of coordinate increments in absolute
value is at most this bound times the bounded coordinate range,
by integrating crossing counts over levels. Each graph is
piecewise smooth by semialgebraicity.

Multiplicities are constant on disjoint graphs by local degree.
At partition endpoints the graphs have limits by bounded
variation. Within a neighborhood of any limiting fiber point
the incoming and outgoing multiplicities agree by the same
degree argument. Thus we can concatenate paths in the multiset,
permitting permutations at the end of the circuit. The separation
on page eleven keeps any such continuation within its group.

#pagebreak()
= Differentiating the potential

We now allow $L$ to travel along either path on page thirteen.
All estimates hold uniformly on the fixed annulus for roots in
the stationary group. From $h$ we get the exact differential
$
  frac(d U,epsilon)
    = - frac(1,2) (frac(M_0,epsilon) d v
                          + frac(M_1,epsilon) d u
                          + M_3 d Z + E d L),
$
$
       E=frac(rho,G_(11)) sum_i q_i w_i^4 g(rho w_i) h(w_i)^(-3/2).
$
Here $d$ within a differential acts on chart coordinates with
all array parameters fixed. We have $E=O(delta)$, since
$abs(w_i)<=2/epsilon$ and the inverse cubed distances for far
labels are $O(abs(w_i)^(-3))$. Thus (11), (12) and bounded
variation give
$
     frac(U,epsilon) = C_*+Theta(Z)+o(1), quad
     Theta(Z)=-frac(D_0,2) Z
              +sum_c frac(Q_c,abs(c)) ((1+c Z)^(-1/2)-1).
$
Indeed $Theta'=-frac(D_*,2)$. The constant $C_*$ is the initial
value of $U/epsilon-Theta(Z)$ on the path. The integrated
error tends uniformly to zero even on partial paths, by the
same total variation bound. Integration up to piece endpoints
is valid by continuity and finite variation.

The important feature is the smallness of the coefficients of
$d u,d v$ on these paths. A bound on the higher moments alone
would give no control on the derivatives of the moving meridian
coordinates near a multiple root.

#pagebreak()
= The nonconstant angular function

Expanding $h$ in the identity $U=sum_i q_i h(w_i) h(w_i)^(-3/2)$
gives
$
      U=v M_0+u M_1+M_2+epsilon Z M_3+O(epsilon delta).
$
For the last term use the estimate on $E$ from page fourteen
and $k=epsilon rho(delta+L)/G_(11)$. Consequently
$
           M_2/epsilon=C_*+Phi(Z)+o(1), quad (13)
$
$
     Phi(Z) &= Theta(Z)-Z D_(*)(Z) \
            &= -frac(3,2) D_0 Z+
                sum_c frac(Q_c,abs(c)) ((1+c Z)^(-3/2)-1).
$
We have $Phi(0)=0$. Some coefficient of $Phi$ in degrees
two through $d+2$ is nonzero. Indeed at order $j>=2$ the
coefficient is a nonzero binomial factor times
$
                   sum_c Q_c abs(c)c^(j-2).
$
The strengths $Q_c$ have at most $d$ changes in increasing
order of $c$, being a sublist of the top children in order.
The sign test on page four applies.

In particular the function in (13) is nonconstant even if the
near moments would not have detected any angular dependence at
this scale. The nonzero nets of the other top children are
essential to this step.

Over each annulus the limiting angular coordinates are
$t=tau L$ and $Z=gamma L$ on the group under consideration.
These approximations have uniform absolute errors tending
to zero. We will keep the *actual* factor $t$ when dividing
(8), since $C_*$ need not be bounded.

#pagebreak()
= Choosing the circle and counting the turns

At $L=r_0$ take the list of initial constants $C_*$ from page
fourteen in each stationary group. Pass to limits in the extended
complex plane with repetitions. There are at most $N$ entries
per plane. For every finite limit $C$ the function
$
                      C+Phi(gamma L)
$
has order at most $d+2$ at zero, counting order zero when
$C!=0$. Choose $0<r<r_0$ so small that none of these functions
has any other zero on $abs(L)<=r$. Fix $lambda$ as on page
eleven for this circle.

Follow the multisets down the real segment to $r$ and then
around the circle. On that path the normalized fourth row satisfies
$
          frac(P_*,lambda epsilon t)
                      = C_*+Phi(gamma L)+o(1) .
$
This follows from (11), (13) and page eight, since $t$ stays
away from zero, $rho/epsilon=delta$ and $k/epsilon=O(rho)$.
Use the initial constant at $r_0$ for the concatenated path.

For each entry tending to infinity divide also by its initial
constant. The product of the resulting factors over the multiset
is a continuous closed loop. Indeed the extra normalization is
by a single constant product and the entries are merely permuted.
This loop converges uniformly to the product of $C+Phi(gamma L)$
over the finite entries, with no zeros on the circle. Restoring
$t$ contributes one turn per entry, since the product of these
factors converges to the same power of $tau L$. The other
constant factors cost nothing. Thus the winding on the stationary
part is at most $(d+3) N$ per plane, and (8) does not vanish
there over the circle for late arrays.

#pagebreak()
= The total and the restrictions

By pages eleven and sixteen the boundary product for (7), (8)
is nonzero and its winding is at most $2(d+4)N$. The winding
rule bounds the number of solutions throughout the cylinder.
Every sequence of physical zeros converging in block units to
the indicated meridian point eventually lies inside this cylinder,
since its $L,b$ tend to zero. The coordinates on page six are
injective, including on the axis.

There are finitely many splits and limiting meridian points, so
we may make all subsequence choices for all of them. Use page
four to cover the original roots, then sum using (3), (4)
and include the exterior estimate. This proves (2), contradicting
any sequence of counterexamples. It proves the uniformity of
the threshold as stated but gives no effective size for it.

The case $n=1$ is empty. No bound for a long parameter grid
follows. A set of sites similar by a Euclidean dilation to the
short arc has the same count. Scaling the parameters alone
changes the shape of the configuration, so this observation
does not transfer the result to a general cubic array.

Two difficulties arise on dropping (1). A block with small net
can balance an outer field between scales where the monopole
argument on page four was used. Also an entire group of distant
labels can cancel in (12), eliminating the nonconstant function
on page fifteen. These are failures of the proof. Neither gives
a counterexample to a polynomial bound.

This paper argument uses the earlier meridian and exterior
estimates. The nested extension has not been formalized in Lean.
#pagebreak()
= What fails already with one sign change

When $d<=2$, the stationary groups can be handled without (12).
At a stationary meridian point $m_0=m_1=0$, so $m_2!=0$ by
the sign test. On each fixed small circle the limiting fourth row
on that part is just $lambda tau L m_2$. It costs one turn per
entry. Thus loss of the distant angular term by itself is harmless
there. The difficulty with dropping the net hypothesis occurs
earlier.

For a genuine intermediate scale take parameters $0,h^4,h$
with strengths $-1,1,1$ for $h>0$ tending to zero. There is
only one change of sign and the total charge is one. Put
$f(X)=X/norm(X)^3$, $e=(1,0,0)$ and denote the field by $F$.
Away from $X=0$, uniformly with first derivatives on compact
sets,
$
  h^2 F(h^2 X) &=
   frac(f(X-frac(p(h^4),h^2))-f(X),h^2) + f(h X-frac(p(h),h)) \
   &-> -D f(X)e-e .
$
The limit vanishes at both $X=plus.minus 2^(1/3)e$. Its
derivative at $X=r e$ has diagonal entries
$
               frac(sgn(r),abs(r)^4)(-6,3,3).
$
Both roots therefore persist as regular equilibria for small
$h$, by the implicit function theorem. The difference quotient
has a smooth extension by integrating the derivative of $f$.

These roots approach the cancelling pair in units of $h$ but
escape its chart in units of $h^4$. They would be missed by a
descent using just the geometric scales in this proof. Thus even
for $d=1$ a proof without (1) needs to account for additional
balances.
