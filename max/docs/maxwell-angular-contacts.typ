#set document(title: "Large negative angular traces from complete contact packets")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.7in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.72em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.4pt)
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let ap = pm+"ComplexDegree/Angular/"
#let an = link("maxwell-angular.typ")[the angular argument]
#let lc = link("maxwell-logarithmic-contacts.typ")[the logarithmic contact analysis]
#let dg = link("maxwell-trace-obstruction.typ")[the degree theorem]
#let av = math.op("Avg")
#let re = math.op("Re")
#let ii = math.upright("i")

= Large negative angular traces from complete contact packets

For real sites $p_i in RR^3$ and strengths $q_i$, use all complex
lifts $(x,r)$ with
$
 r_i^2=Q_(i)(x)=(x-p_i) dot (x-p_i)!=0, quad
 sum_i q_i (x-p_i)/r_i^3=0 .
$
Use the bilinear dot product and Hermitian norms over $CC$.
The physical lifts have real positions and all $r_i>0$.
For a spanning path $E$ and real off-site center $y$, let $K_y$
be the kernel of #an, recalled on the next page.

*Theorem.* There are fixed $A>K>0$, $c>0$ and, for every sufficiently
large multiple of three $n$, full simple arrays with
$norm(p_i)<=2$, $c<=q_i<=1$ and at least one physical lift, for which
$
 sum_(min_i abs(Q_(i)(x))<=n^(-K)) re K_(y)(x,r) <= -n^n . quad (1)
$
This holds *for every spanning path and every physical equilibrium
center*, simultaneously on one array. The sum takes all lifts
passing the cutoff. Every one has nonreal position. Sites can be
rational with $O(log n)$ bits per coordinate. Separation, triangle
areas, tetrahedron volumes and absolute right-angle dot products
are all at least $n^(-A)$.

The cutoff includes six whole packets of roots at three almost
concyclic quartets. Each packet includes every cube phase, every
exterior sign and both small radial roots per choice. Large terms
cancel within each such sum. The remaining trace in (1) still
grows faster in magnitude than any fixed exponential.

#pagebreak()
= Where cancellation is needed

Write $Q_(y)(x)=(x-y) dot (x-y)$, $d_i=norm(y-p_i)$ and
$d_(i j)=norm(p_i-p_j)$. For an edge $e={i,j}$ set
$
 N_(e)(x)=frac(Q_(i)(x)d_j^2+Q_(j)(x)d_i^2-Q_(y)(x)d_(i j)^2,
                         2 d_i d_j), \
 K_(y)(x,r)=2^(1-n) product_(e={i,j} in E)
             (1+N_(e)(x)/(r_i r_j)).
$
At full simple data in general position the sum over all lifts is
$
      T_n=(n-1)(9(n-1)(n-2)+16)/4 .
$
Indeed #link(ap+"Kernel.lean")[the trace identity] gives the
full degree divided by $2^(n-1)$. Each real-position lift has
weight in $[0,1]$. Write $U_y$ for the sum of the real parts at
nonreal positions. For some physical center, the physical count
is at most $8^3 (4n+1)^3 (T_n-U_y)$ by
#link(ap+"Split.lean")[the coverage estimate], when the count is
positive. A polynomial lower bound on $U_y$ uniform in physical
centers for a suitable order would thus suffice for a polynomial
Maxwell bound.

On our arrays the absolute value of $U_y$ is at most the full
degree plus $T_n$, hence $2^n n^(O(1))$. By (1) the remaining
nonreal lifts contribute at least $n^n-2^n n^(O(1))$. A proof by
estimating the two groups separately from below at this scale
cannot give the desired conclusion. The example leaves open
groupings that join the two regions.

The finite phase cancellation below is checked in Lean.
The analytic residue argument and (1) are paper proofs.

#pagebreak()
= A chart with independent phases

Take three distinct noncollinear sites in a quartet locally
numbered $1,...,4$. Fix one contact $x_0=b plus.minus ii R v$
of the triple, where $b,R$ are its circumcenter and radius,
$v$ a unit normal. Write $Delta=Q_(4)(x_0)$ and solve
$
 x_0-p_4+sum_(i=1)^3 C_(i)(x_0-p_i)=0 .
$
The three columns are independent by the triangle area and
nonreal normal component. Assume the $C_i$ and strengths are
nonzero and $Q_(l)(x_0)!=0$ for all exterior labels $l$.
Let $X$ invert $(Q_1,Q_2,Q_3)$ near $x_0$, with $X(0)=x_0$.
Choose holomorphic $R_(l)(x)$ with $R_l^2=Q_l$ there.

Choose any of the $27$ words $w^0$ with
$(w_i^0)^3=q_i/(q_4 C_i)$ for $i<=3$. Put $w_4^0=1$.
For *independent* $s_1,...,s_4$ and $z_l$, solve near $B_i=1$
$
 x=X((s_i B_i^2)_(i<=3)), \
 sum_(i=1)^3 q_4 C_i (x-p_i)/B_i^3 + q_4 (x-p_4)
       +sum_l z_l q_l (x-p_l)/(R_(l)(x)^3)=0 .
$
The implicit derivative in $B$ at zero parameters has columns
$-3 q_4 C_(i)(x_0-p_i)$. Thus $B_i,x$ are holomorphic in $(s,z)$,
*the same functions for every word*. Write $B_4=1$.
Now specialize, for exterior signs $sigma_l=plus.minus 1$, to
$
 s_i=t^2 (w_i^0)^2, quad z_l=t^3 sigma_l, quad
 r_i=t w_i^0 B_i, quad r_l=sigma_l R_(l)(x).
$
Then $t=r_4$. The multiplied force equation holds identically.
The remaining equation is $cal(R)=Q_(4)(x)-s_4=0$.

#pagebreak()
= The contour and its pole

Choose $rho$ small enough for all the charts on a neighborhood
of $abs(t)<=rho$, with the indicated denominators nonzero except
possibly at $t=0$, and $cal(R)!=0$ on the boundary for every
choice. In this section $Delta!=0$. Use the holomorphic positions
and signed radii above in $K_y$, including away from roots.
The radial residue formula gives
$
 sum_(cal(R)(t)=0, abs(t)<rho) K_y
 = frac(1,2pi ii) integral_(abs(t)=rho) K_y G(t) frac(dif t,t)
                  - [t^0](K_y G), \
 G(t)=frac(t cal(R)'(t),cal(R)(t)). quad (2)
$
Count zeros with multiplicity. This follows by factoring out the
powers of $t-t_*$ at every nonzero root $t_*$ and applying the
residue theorem. The only other possible pole is at zero.
The charts are disjoint on lifts if chosen small enough, by
separation of the exterior roots and of the limiting $w^0$.
No ordering or matching of the radial roots is used.

The weighted Euler derivative
$
 cal(D)=2 sum_(i=1)^4 s_i partial_(s_i)
                   +3 sum_l z_l partial_(z_l)
$
gives $G=(cal(D) cal(R))/cal(R)$ under the specialization.
It is holomorphic in the independent variables near their origin,
with zero constant there, since $cal(R)(0)=Delta!=0$.
The neighborhood for this Taylor expansion may shrink to zero
with $abs(Delta)$. Only the coefficient at zero in (2) uses it.
Convergence out to $rho$ is unnecessary.

*Cancellation.* The sum of the last terms in (2) over all words
and signs vanishes exactly. This remains true on every subpath
or union of retained edges, using one factor $1/2$ per edge.

#pagebreak()
= Why the coefficient vanishes

Expand the path product and choose the set $T$ of edges using
the quotient. Write $m_i$ for the degree at vertex $i$ in $T$.
Thus $0<=m_i<=2$. This term of $K_y G$ has the form
$
 t^(-sum_(i<=4)m_i)
 product_(i<=3) (w_i^0)^(-m_i)
 product_l sigma_l^(m_l) times F(s,z)
$
for a holomorphic function independent of all choices, including
the common factor $G$ just described. A Taylor monomial $s^a z^b$
can contribute after summation only if
$
 2 sum_(i<=4) a_i+3 sum_l b_l = sum_(i<=4)m_i , \
 2a_i equiv m_i mod 3 quad (i<=3), quad
 b_l equiv m_l mod 2 quad (l "exterior"). quad (3)
$
Indeed the words independently multiply each $w_i^0$ by the
three cube roots of unity. The signs give the last congruence.

The equality forces $2a_4 equiv m_4 mod 3$ as well. Now
$2a_i>=m_i$ for every internal label, since the difference
is divisible by three and at least $-2$. Hence $2a_i=m_i$
throughout and $b_l=0$ for every exterior label. Every vertex
degree is even. A nonempty subgraph of a path has an endpoint,
so $T$ is empty. This leaves only the zero constant of $G$.

See #link(ap+"Residue.lean")[the formal proof].
#raw("kernel_expansion") identifies the actual path indexing,
#raw("Index.pivot") and #raw("Index.rigid") handle (3), and
#raw("no_residue") proves cancellation with the two finite sums
over all phase words. Its coefficient hypothesis corresponds
to the vanishing constant in this argument.

#pagebreak()
= What happens as the defect closes

Keep $n$ fixed. By the chain rule,
$
 cal(R)=Delta-H t^2+O(t^4), quad H=1+sum_(i<=3) C_(i)(w_i^0)^2,
$
because $D(Q_4 compose X)(0)=-(C_1,C_2,C_3)$.
Assume at a limiting circle $Delta=0$ that every $H!=0$.
Fix a sufficiently small common $rho$. Then each limiting disk
has exactly a double zero at zero and no others. Under small
perturbations with $Delta!=0$, Rouché's theorem gives two zeros
in each disk, both nonzero, tending to zero. They are simple at
full simple data by the invertible eliminations in the chart.
All these positions are nonreal, being close to $x_0$.

Define a *packet* by taking every lift in these disks at the
chosen contact. By (2) and (3) the sum of its weights equals the
sum of the outer contour integrals. This extends continuously
to the limiting circle. There, the contour sum becomes
$
         sum_(w^0,sigma) [t^0] (K_y G) quad "at" quad Delta=0 .
                                                         quad (4)
$
This computes a limit of weights at nearby data. The points
$t=0$ are excluded from the Coulomb system. Also $G(0)=2$
on the limiting radial disks, so the cancellation proof at
$Delta!=0$ cannot simply be applied to (4).

When a word has $H=0$ at the limit the contour still gives a
continuous extension provided the limiting radial functions
have no boundary zeros. More radial roots may then enter the
packet. A two-root calculation alone would miss them. In (1)
we keep $abs(H)$ above an inverse power of $n$, choose disks of
inverse-power radius with exactly two roots, and show that they
exhaust the entire region in (1).

#pagebreak()
= Computing at planar data

We compute (4) on an auxiliary array in a real plane. Here
the four sites are exactly concyclic. Use $C_4=1$, so
$sum_(i<=4) C_i=0$, $sum_(i<=4) C_i p_i=0$. For every planar
point $p$ let $d_(i)(p)$, $i<=3$, be its affine coordinates in
the first three sites. In particular $d_(i)(p_4)=-C_i$.
In this section $y$ is also planar. Write
$
 D(p)=Q_(p)(x_0)=norm(p-b)^2-R^2, quad D_l=D(p_l).
$
Assume $D_l>0$ for all exterior labels, and take
$R_(l)(x_0)=sqrt(D_l)$. For arbitrary $x$ one has
$
 Q_(p)(x)=D(p)+sum_(i<=3)d_(i)(p) Q_(i)(x).
$
This is affine interpolation of $Q_(p)(x)-Q_(p)(x_0)$ in $p$.

Set $w_i=w_i^0 B_i$ and define an affine function on the plane by
$
 L(p)=sum_(i<=3) d_(i)(p) (w_i^0)^2, quad L_l=L(p_l).
$
Near the contact all columns $x-p_l$ have the same affine
coordinates in $x-p_i$, $i<=3$, as the points do. Solving the
three force rows gives the identities
$
 frac(q_i,w_i^3) = q_4 C_i-t^3 sum_l
    frac(sigma_l q_l d_(i)(p_l),R_(l)(x)^3) , quad i<=3, \
 cal(R)=-t^2 (1+sum_(i<=3) C_i w_i^2). quad (5)
$
In particular $w_i=w_i^0+O(t^3)$ and
$Q_(p)(x(t))=D(p)+t^2 L(p)+O(t^5)$. The second equality in (5)
uses $Q_(4)(x_0)=0$.

#pagebreak()
= The terms with two inverse powers of $H$

Write $cal(R)=-t^2 W(t)$. By (5)
$
 W=H+A t^3+B t^5+O(t^6), \
 A=sum_l a_l sigma_l, quad B=sum_l b_l sigma_l, \
 a_l=frac(2q_l L_l,3q_4 D_l^(3/2)), quad
 b_l=-frac(3L_l,2D_l)a_l . quad (6)
$
Indeed the first correction in raising the right side of
(5) to power $-2/3$ gives $2/3$ times the subtracted fraction
relative to $q_4 C_i$. In that correction expand
$
 R_(l)(x)^(-3)=D_l^(-3/2)(1-3 L_l t^2/(2D_l)+O(t^4)).
$

For $T subset.eq E$ let $m=sum_(i<=4)m_i$. Define
$
 P_(T)(t)=frac(product_(e in T) N_(e)(x(t)),
      (product_(i<=4) w_i^(m_i)) (product_l R_(l)(x(t))^(m_l))),
 quad alpha_T=P_(T)(0), \
 J_T=frac([t^2] P_T,alpha_T), quad chi_T=product_l sigma_l^(m_l).
$
We will have every $alpha_T!=0$. Also $[t]P_T=0$.
With the common factor $2^(1-n)$ suppressed, the term for $T$
in (4) is $chi_T [t^m](P_T G)$. Write
$
 G=2+frac(t W',H)-frac(t W' (W-H),H^2)+O(t^9).
$
As $m<=8$, the entire $H^(-2)$ term after multiplication,
coefficient extraction and restoration of $chi_T$ is
$
 -frac(chi_T alpha_T,H^2)
 cases(3 A^2 quad & "if " m=6, 8 A B+3 J_T A^2 quad & "if " m=8, 0 quad & "otherwise").
                                                         quad (7)
$
In particular $m=7$ gives no such term. All remaining terms
use at most one inverse power.

#pagebreak()
= Three translated circles

We now construct the family for (1). In a reference plane
choose three unit directions $U_g$, $g=1,2,3$, related by
rotation through $120 degree$. Set
$
 delta=n^(-40), quad b_g=delta U_g .
$
On each unit circle centered at $b_g$ place four sites
$p=b_g+u$, $u$ a unit vector in a small open arc about $U_g$.
Choose four distinct fixed directions in circular order in
the first arc and their rotations for the others. These are
the three *groups*. Put $(n-12)/3$ additional sites on each of
three small arcs of radius $1+3delta$ about the origin, in
directions midway between consecutive $U_g$. Choose them evenly
spaced in each arc and in rotated triples. Call these labels
the *additional sites*.

At first we use this rotationally invariant configuration.
We will allow independent $O(n^(-100))$ changes in the centers
and directions, preserving all four incidences per group.
All constants below can be chosen uniformly under those changes.
The arcs are fixed sufficiently small. At either contact of group
$g$, all exterior labels satisfy
$
              c_1 delta <= D_l <= c_1^(-1) delta . quad (8)
$
Indeed a site $b_h+u$ on another circle gives
$D_l=2delta u dot (U_h-U_g)+O(delta^2+n^(-100))$.
For the additional sites this follows from their larger radii.

The separation is at least $c_2/n$ and all triangle areas are
at least $c_2/n^3$. For the latter first replace all sites by
the reference unit directions, where the area is one quarter
of the product of the three chord lengths. The perturbation
costs $O(delta)$.

#pagebreak()
= No extra exact quartets

We fix the planar data after making the small independent
changes just described. We require the three groups to be
the only concyclic quartets. In particular the additional
sites must be allowed independent radial changes as well,
of size $O(n^(-100))$.

Choose rational circle centers close to the reference centers.
Choose the sites one at a time, using rational unit directions
for group labels. At a new group site we exclude its intersection
with the circle of any previously chosen triple, except the
three other members of its group. Each excluded circle gives
at most two forbidden points. It differs from the prescribed
circle by (8) unless the earlier triple belongs to that group.
For additional sites one may vary a horizontal coordinate to
avoid all such intersections.

All these choices use $O(log n)$ bits per coordinate. For example
the rational unit-circle parametrization
$
             r arrow.r ((1-r^2)/(1+r^2),2r/(1+r^2))
$
and its negative suffice on bounded parameter intervals.
A grid of mesh $n^(-110)$ in a parameter interval of length
comparable to $n^(-100)$ provides more than the $O(n^3)$
forbidden choices. Use the same mesh for ordinary coordinates.
Consequently at the contact of any triple the squared distance
of a fourth site is either zero at one of our groups or bounded
below in modulus by a fixed inverse power. Indeed the planar
circumcenter and squared radius are rational expressions of
bounded degree in a fixed number of coordinates.

Write $P$ in estimates for a quantity at most $n^C$ for a fixed
constant $C$, allowed to increase between uses. We keep track
of which exponents may depend on a later detuning parameter.

#pagebreak()
= Choosing positive strengths

At each group choose a real affine function $L_*$ positive on its
own four sites, with $L_(*)(p_4)=1$, and strictly negative on all
exterior sites. Both inequalities have fixed gaps. For instance
use a plane coordinate along $U_g$ minus a threshold between the
group and the rest, then normalize. At the reference directions
with $delta=0$ we can choose this function so that
$
        sum_(i<=4) C_i xi_i^2 L_(*)(p_i)!=0
$
for every nonconstant cube word $xi$ with $xi_4=1$. Indeed if the
functional vanished for all affine functions, the vector
$(C_i xi_i^2)$ would be a multiple of $C$ by uniqueness of the
affine dependence. Each forbidden kernel is proper. Avoid them
before normalization, using rotated choices. At the perturbed
planar sites renormalize the same functions. The gaps persist,
including the lower bounds for the nonconstant words.

Fix $h=n^(-B_0)$ with the constant $B_0>=1$ to be chosen.
Take
$
 u_1^2=L_(*)(p_1)+h/C_1, quad
 u_i^2=L_(*)(p_i) quad (i=2,3,4), \
 q_i=abs(C_i)u_i^3 quad (i<=4), quad u_i>0.
$
All group strengths are bounded above and below by fixed positive
constants. The real word is $w_i^0="sgn"(C_i)u_i$.
It gives $H=h$ and $L=L_*+O(h)$ on the bounded plane region,
by interpolation. All other words have $abs(H)$ bounded below by
a fixed constant. The three choices involve disjoint labels.
Every additional site gets the same small fixed strength
$epsilon in (0,1)$, chosen later. We may rescale all strengths
together at the end.

#pagebreak()
= Physical centers

In the reference configuration with rotated sites and rotated
strength choices the origin is a regular physical root. Indeed
the field vanishes there by rotation and planarity. Divide the
field by
$
                  S_0=sum_i q_i/norm(p_i)^3 .
$
Its derivative at the origin is $-1/2$ times the identity in
the plane and $1$ in the normal direction. This follows by
averaging the rank-one projections onto the three rotated
directions in each orbit. Second derivatives of the normalized
field are uniformly bounded in a fixed small ball, since the
site norms are close to one. The rational changes in the planar
array alter the group strengths by $O(n^(-100))$, using bounded
derivatives on fixed nondegenerate group triangles. Thus the
root near the origin persists under those changes and all
sufficiently small further perturbations, uniformly in $n$.
For example apply contraction to the Newton map with frozen
derivative at zero on a small fixed ball.

At *any* physical root $y$, let $d=min_i d_i$. The nearest-site
field has norm at least $c/d^2$ for fixed $c>0$. If $d$ is
below half the separation the other fields sum in norm to
$O(n^3)$, giving $d>=c' n^(-3/2)$. Otherwise the same lower
bound follows from separation. With positive weights
$lambda_i$ proportional to $q_i/d_i^3$ and summing to one,
$
 y=sum_i lambda_i p_i, quad
 norm(y)^2=sum_i lambda_i norm(p_i)^2-sum_i lambda_i d_i^2 .
$
Since the sites have norm at most $1+O(delta)$ we obtain
$norm(y)^2<=1-n^(-4)$ for all sufficiently large $n$. Here and
below $epsilon$ is fixed before taking $n$ sufficiently large.
For planar data $y$ is planar. If the sites leave that plane by
at most $v$, the normal component of $y$ is at most $v$.

#pagebreak()
= A common product scale

Work on the rational planar array with *any* planar $y$ satisfying
$norm(y)^2<=1-n^(-4)$. Constants in the next estimates are uniform
over this disk and over all paths. Write $x_g$ for one contact of
group $g$, and $D_(g l)=Q_(l)(x_g)$ for $l$ exterior to that group.
Then $Q_(y)(x_g)=norm(y-b_g)^2-1<=-n^(-4)/2$. At each edge,
$
 N_(e)(x_g)=frac((1-norm(y)^2)d_(i j)^2,2 d_i d_j)
                         (1+O(delta n^6)) >= c_3 n^(-6).
                                                         quad (9)
$
Indeed $Q_(i)(x_g),Q_(j)(x_g)$ are $O(delta)$, $d_i,d_j<=3$
and $d_(i j)>=c_2/n$. The estimate also holds if the signs
of the imaginary normals are changed.

Define
$
 Z_g=frac(product_(e in E) N_(e)(x_g),product_(l "exterior") D_(g l)),
 quad Z=Z_1 .
$
All three are positive and $Z_g/Z$ is bounded above and below
by absolute positive constants. For the numerators multiply (9)
over the path. For the denominators use that the corresponding
products were identical under rotation before the rational
changes. Each factor there changes by a relative
$O(n^(-100)/delta)$ by (8).

Since $delta=n^(-40)$, the estimate on each factor gives
$
                 Z>= n^(30 n)
$
for sufficiently large $n$. This large product will occur
after the average over exterior signs. Its size is unrelated
to how small a nonzero defect we later impose on the quartet.

#pagebreak()
= Accounting for omitted edges

At a group let $k in {0,1,2}$ be the number of full path
endpoints in that group. For $T subset.eq E$ let $e_j$ be the
number of omitted edges with $j$ internal ends, $j=0,1,2$.
The pole order in (7) satisfies
$
                   m=8-k-e_1-2e_2 .
$
At any word, with constants independent of $epsilon$,
$
 abs(alpha_E) asymp Z delta^(1-k/2) , \
 frac(abs(alpha_T),abs(alpha_E))
 <= (C n^6 delta)^(e_0) (C n^6 sqrt(delta))^(e_1)
                         (C n^6)^(e_2). quad (10)
$
For the first line the full path has degree two everywhere
except at its ends. Each exterior endpoint contributes a missing
inverse square root of $D_l$, hence a factor comparable to
$sqrt(delta)$ relative to $Z$. Each internal $abs(w_i^0)$ is
comparable to one. For the second line omitting an edge divides
by its angular numerator and restores its two endpoint factors.

Sum (10) over $T$. The omitted edges with $j=0$ cost a total
factor at most $(1+C n^6 delta)^n<=1+O(n^7 delta)$, and those
with $j=1$ at most $1+O(n^7 sqrt(delta))$. There are at most
three edges with $j=2$. In particular $sum_T abs(alpha_T)<=P Z$
with exponent independent of $B_0$.

For $k=0,m=8$ only exterior-exterior omissions occur, so
$
 sum_(T!=E,m=8) abs(alpha_T)<=C Z n^7 delta^2 .
$
For $k=0,m=6$ we omit one internal edge or two boundary edges,
in addition to any exterior-exterior omissions. For $k=1,m=6$
we omit one boundary edge. In both cases
$sum_(m=6) abs(alpha_T)<=C Z n^7 delta$.

#pagebreak()
= Uniform control of the Taylor coefficients

For the planar data, all coefficients of $W$ and of $P_T/alpha_T$
through order eight are bounded by $P$ with exponent independent
of $B_0$. To see this, solve (5) on an inverse-power disk.
In the box $abs(w_i-w_i^0)<=c_4$ with small fixed $c_4$,
$
 R_l^2=D_l+t^2 sum_(i<=3) d_(i)(p_l) w_i^2 .
$
The affine coordinates are bounded. Take the branch near
$sqrt(D_l)$ with (8), restricting the disk so that
$abs(R_l^2-D_l)<=D_l/2$. The perturbation of the three right
sides in (5), and its derivatives in $w$, have size at most
$P abs(t)^3$. After taking the inverse cube roots near $w_i^0$
this is a contraction of the box into itself on a smaller
inverse-power disk. No division by $H$ occurs in this step.

The normalized analytic factors in $P_T/alpha_T$ equal one
at zero and have derivatives bounded by $P$ on a smaller disk
by (8), (9) and Cauchy's estimate. Shrink again so each factor
differs from one by at most $1/n$. There are $O(n)$ factors,
giving an absolute upper bound for the product. Cauchy's
estimate now proves the claim. In particular by (7), after
summing over all $T$, the contribution for the real word except
its displayed $H^(-2)$ term is bounded by $P Z/h$. For the
other words the entire bound is $P Z$.

The exterior signs are *averaged* here and below. In (4) the
number $2^(n-4)$ of sign tuples combines with $2^(1-n)$ from
the path, giving a factor $1/8$ times the sum over the 27 words.
All error bounds still have exponents independent of $B_0$.

#pagebreak()
= The favorable term

Use the real word and $k=0$. Every $L_l$ is bounded above by
a negative constant. Thus all $a_l,b_l$ in (6) are negative,
and
$
 abs(a_l) asymp q_l delta^(-3/2), quad
 abs(b_l) asymp q_l delta^(-5/2) .
$
Differentiating the factors to second order in $t$ gives
$
 J_T=sum_(e in T) frac([t^2] N_(e)(x(t)),N_(e)(x_g))
                          -sum_l frac(m_l L_l,2 D_l).
$
The first sum is $O(n^7)$, since the *raw* numerator
$2d_i d_j N_e$ has bounded second coefficient and its value
at zero is at least $c n^(-6)$. The second sum with its minus
sign is nonnegative, of size $O(n/delta)$. For $T=E$ this
proves $J_E>=c_5 n/delta$. Also $alpha_E>0$, since every
internal exponent is two.

Let $a,b$ now denote the two exterior endpoint labels.
Then $chi_E=sigma_a sigma_b$, so the sign average of the
quantity in (7) for $T=E$ is
$
 -frac(alpha_E,h^2)
  (6a_a a_b J_E+8(a_a b_b+a_b b_a))
 <= -c_6 frac(Z,h^2) n q_a q_b delta^(-3) . quad (11)
$
All comparison constants in (11) are independent of $epsilon$.
This is a nonzero *mixed* coefficient. The odd signs at the two
ends of the path are both used.

For arbitrary $T$ the bounds
$abs(A)<=C n delta^(-3/2)$, $abs(B)<=C n delta^(-5/2)$
and $abs(J_T)<=C n/delta$ suffice for the remaining estimates
when at most one endpoint is internal.

#pagebreak()
= Summing the three groups

Measure (7) in units of $Z delta^(-3)/h^2$. For $k=0$ all the
$m=8$ terms other than $E$ cost in absolute value at most
$
 C (n^7 delta^2)(n^3 delta^(-4)) delta^3=C n^10 delta .
$
For $k=0,1$ the $m=6$ terms cost at most
$C(n^7 delta)(n^2 delta^(-3)) delta^3=C n^9 delta$.
Both bounds tend to zero. When $k=1$ no $m=8$ term is possible.

When $k=2$ we can have $m=6$ only with all edges meeting the
group retained. Formula (10) gives $sum_(m=6) abs(alpha_T)<=C Z$.
Instead of a pointwise bound use
$
 av_sigma abs(A)^2=sum_l a_l^2<=C(1+n epsilon^2) delta^(-3).
$
Thus (7) costs at most $C'(1+n epsilon^2)$ in our units here,
with $C'$ independent of $epsilon$. In this case both endpoints
are group labels, so (11) at each of the other groups contributes
at most $-c_7 n$, independently of $epsilon$. Choose $epsilon>0$
small enough to absorb the possible positive term. If no group
has $k=2$, at least one has $k=0$ and (11) contributes at most
$-c_8 n epsilon^2$.

Include the factor $1/8$ and both conjugate contacts, whose
real parts agree. Finally choose $B_0$ so large that $P Z/h$
on page fifteen is $o(Z delta^(-3)/h^2)$. We conclude that
the sum of the real parts of all six limiting contour sums
is at most
$
                  -c_9 n Z delta^(-3)/h^2. quad (12)
$
The constants are now fixed once for all $n$.

#pagebreak()
= Contours of inverse-power radius

We explain the stability needed to obtain actual arrays from
(12). From here on exponents in $P$ may depend on $B_0$.
Every assertion is uniform over the six charts, all choices of
words and signs, the planar disk of centers on page thirteen,
and the paths. Parameter distances use the largest coordinate
change.

The general chart on page three exists for $abs(t)<=1/P$
and for changes of all site coordinates and strengths of size
$1/P$, allowing complex changes. For the contact of the first
three sites use its implicit definition by $Q_1=Q_2=Q_3=0$.
The inverse derivative has bounded norm by the fixed group
triangles and unit radii. This also gives $X$. The $C_i$ and
$w_i^0$ vary holomorphically with fixed lower and upper bounds
on their moduli. For the exterior square roots use (8) and
require variations of $Q_l$ smaller than $D_l/2$.

For clarity, the implicit equations for $x,B$ consist of
$Q_(i)(x)=s_i B_i^2$ for $i<=3$ and the three multiplied force
rows on page three. The derivative in $x,B$ at the chart
origin is block triangular with bounded inverse. All second
derivatives have polynomial bounds on inverse-power balls by
the preceding denominator estimates, also for parameters on
any complex line in a direction of maximum norm at most one.
After normalizing by the inverse derivative, use a ball where
the nonlinear remainder has Lipschitz constant $1/2$, then parameters
small enough that the displacement of its center is at most
half its radius. This proves the claimed polynomial scales.

At the planar data choose $rho=n^(-J)$ with $J$ fixed large
enough that the charts exist out to $2rho$ and
$abs(W(t)-H)<=h/4$ there, using the estimates on page fifteen.
Then $abs(cal(R))>=h rho^2/2$ on the contours. Shrinking the
allowed parameter changes to an inverse power retains a bound
$h rho^2/4$ there by Cauchy's estimate.

#pagebreak()
= Stability of the summed contour

On each contour the number of enclosed roots stays two. We
also allow the center to move in a complex direction of maximum
norm at most one over an inverse-power disk. Continue the
square roots defining $d_i$ using their positive initial values,
at least an inverse power by page thirteen. Throughout these
changes $G$ has polynomial size on the contours by the lower
bound there and Cauchy's estimate for $cal(R)'$.

For each edge the nonvanishing numerator at the planar chart
origin has modulus at least $c n^(-6)$. Increase $J$ if necessary
and restrict the allowed variations further so that all angular
numerators and regular denominator factors ($w_i$ and $R_l$)
are within relative $1/n$ of their planar values at $t=0$.
This is possible by the same analytic estimates, using (8)
and (9). Thus on the contour the absolute value of a term for
$T$ before multiplying by $G$ and $2^(1-n)$ is at most
$
                  C abs(alpha_T) rho^(-8),
$
with $alpha_T$ evaluated at the planar origin of that chart.
There are at most eight internal incidences. The $O(n)$
relative distortions together have bounded product. By (10)
the sum of these bounds over $T$ is at most $P Z$.
Use the factor $2^(1-n)$ and sum over signs and words as on
page fifteen.

The sum of the six contour integrals therefore has modulus
at most $P Z$ in a complex parameter disk of radius $1/P$ in
each of the stated directions. Cauchy's estimate permits a
fixed inverse-power radius of *real* perturbations over which
the sum changes by at most $Z$. At general-position sites
$Delta!=0$, so this estimates the actual packet sum by (2).
For a physical root use its planar projection as initial $y$.
Page twelve keeps this in the disk and bounds the normal
variation by the size of the site perturbation.

#pagebreak()
= Exhausting the distance cutoff

Here is why the six charts capture *all* lifts in a sufficiently
small inverse-power region. Use the planar separation and area
bounds, and preserve them under the permitted perturbations.
Write $d=min_i abs(Q_(i)(x))$. If $d$ is sufficiently small,
four squared distances have modulus at most $P d$. We recall
the argument of #lc in these affine coordinates.

Put $V=(1,x)$ and $W_i=(1,p_i)$. With $l_i=q_i/r_i^3$,
$
                    sum_i l_i W_i in CC V .
$
Consider the labels with $abs(Q_(i)(x))$ below a fixed small
inverse power. Any two or three of the corresponding $W_i$,
projected to the Hermitian orthogonal complement of $V$, have
least singular value at least $1/P$.

Indeed, for $norm(x)$ polynomially bounded, subtract the first
coordinate times $V$. This sends the columns to $(0,p_i-x)$
and kills $V$, at polynomial operator cost. The bilinear Gram
matrix has entries $(Q_i+Q_j-d_(i j)^2)/2$, and at zero gaps the
absolute determinant is $d_(1 2)^4/4$ for two columns or
$d_(1 2)^2 d_(1 3)^2 d_(2 3)^2/4$ for three, using local labels.
This gives the stated bound by matrix inversion. For one label
use also that a solution stays at least $1/P$ from $p_i$.
Nearer the site the other forces have polynomial norm while
the norm of its force is at least $q_i/norm(x-p_i)^2$.

For large $norm(x)$, set $X=x/norm(x)$. One small gap implies
$X dot X=O(1/norm(x))$. Two imply
$X dot (p_i-p_j)=O(1/norm(x))$ by subtraction. All constants
in these estimates can be taken absolute.

#pagebreak()
= From small distances to the selected groups

Three small gaps at sufficiently large polynomial radius would
force $X$ within $P/norm(x)$ of the complex line normal to a real
triangle, by the area bound. This contradicts the small bilinear
square of a unit vector, since the line has a real unit generator.
For one or two columns use $V/norm(x)=(1/norm(x),X)$.
The directions $(1,p_i),(0,p_j-p_i),(0,X)$ are quantitatively
independent by the previous orthogonality estimate and separation.
Indeed the last two are nearly Hermitian orthogonal since the
difference is real, and the first has first component one.
This proves the projected estimates also at large radii.
Choose this large-radius threshold first, then the small gaps.

Project the force relation and apply the bound to the first
three labels in increasing modulus, or all labels below threshold
if fewer. The maximum coefficient is at least $c d^(-3/2)$.
If fewer than four are small the remaining sum has polynomial
norm, impossible for sufficiently small $d$. Otherwise the bound
by $P$ times the inverse three-halves power of the fourth modulus
gives the claimed comparison.

Take the first four labels as a set. Subtracting three of the
distance equations in pairs places the projection of $x$ onto
their triangle plane within $P d$ of its circumcenter. The
normal coordinate $z$ then has $abs(z^2+R^2)<=P d$, where
$R>=1/P$ is the circumradius. Thus $x$ is within $P d$ of one
contact and the fourth gap there is at most $P d$ in modulus.
Every quartet other than the three selected has an inverse-power
lower bound on that gap by page ten, retained for sufficiently
small inverse-power perturbations by the triangle bounds.
This identifies a unique group by (8), and a unique choice of
normal sign.

#pagebreak()
= Selecting an actual full fiber

For this group take its original numbering. Then
$abs(t)^2=abs(Q_(4)(x))<=P d$ and the ratios $w_i=r_i/t$ and their
reciprocals have polynomial size. Solving the multiplied force
equation using the invertible first three columns gives
$
          q_i/w_i^3=q_4 C_i+O(P abs(t)^2).
$
Consequently each $w_i$ lies within $P abs(t)^2$ of one of its
three separated limiting values. The implicit uniqueness in the
chart now applies. Fix $K$ large enough that $d<=n^(-K)$ ensures
all the preceding conclusions, including $abs(t)<rho$.

Conversely, throughout the charts we can keep
$
          abs(cal(R)(t)-Delta+H t^2)<=P abs(t)^4
$
by Cauchy's estimates and the expansion on page six. Increase
$J$ before fixing $K$ if needed, so that $P rho^2<h/4$ here.
We have $abs(H)>=h/2$ at nearby data. At every root in the disks
$abs(t)^2<=4 abs(Delta)/h$. By taking a sufficiently small
inverse-power site perturbation we may require this last bound
to be strictly below $n^(-K)$. Thus (1) includes precisely the
six packets, of $2 dot 27 dot 2^(n-4)$ lifts each.

Finally choose general sites in the allowed box from a rational
grid with $O(log n)$ bits. Avoid the $O(n^4)$ nonzero polynomial
conditions for repeated sites, collinear triples, right angles
and coplanar quadruples. Their product cannot vanish throughout
a grid with more points per coordinate than its degree, by
univariate interpolation in succession. Rationality gives the
asserted inverse-power lower margins, with $A$ chosen last. Choose nearby positive
strengths giving a full simple fiber by #dg, also in
#link(pm+"ComplexDegree/Generic.lean")[Lean].
Normalize by a common positive factor. By (12), page nineteen
and $Z>=n^(30n)$, the resulting sums satisfy (1).
