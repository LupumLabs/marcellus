#set document(title: "Fractional covers for arbitrarily close Coulomb contacts")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.72in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#let pp = math.bb("P")
#let quadric = math.cal("Q")
#let ii = math.upright("i")
#let av = math.op("Avg")
#let conf = link("maxwell-conformal.typ")[the contact span argument]
#let ann = link("maxwell-annulus.typ")[the annulus comparison]
#let masks = link("maxwell-contact-masks.typ")[integer masks]
#let lg = link("maxwell-logarithmic-contacts.typ")[the logarithmic test]
#let PM = "../proofs/Max/Hypotheses/PolyMax/"

= Moving a circle by an arbitrary amount

For distinct $p_i in RR^3$ and nonzero real $q_i$, consider
$
               sum_i frac(q_i (x-p_i),norm(x-p_i)^3)=0
               quad (x!=p_i " for all " i).
$
We give a subexponential bound allowing *arbitrarily small
nonzero* errors in circle incidences, subject to conditions on
the associated linear relations. Exact contacts are allowed as
well. There is no bound on how many nearly vanishing squared
distances can occur together in the complexification.

One application starts with $m$ horizontal equilateral triangles
whose radii and heights are spread over a square. Perturb the
vertices independently in their horizontal planes by amounts
below a fixed inverse power of $m$. On each level give the
three charges the same magnitude between $m^(-A)$ and one for
fixed $A$, choosing all signs freely. For suitable initial
stacks specified below and $n=3m$, the number of *all*
equilibria satisfies
$
                  exp(O_(A)(n (log log n)^2/(log n))). quad (1)
$
Even a growing minority of suitably distributed levels can
suffice. We exhibit hierarchies of quadratically many approximate
circle incidences where the errors vary over arbitrarily many
scales and the equal-load equations of #masks have full rank.

The argument is on paper. It extends the quantitative use of
inverse cubes in #conf. An imperfect linear relation incurs a
cost on the four labels involved. Powers assigned once to
individual labels pay for all incidences simultaneously.

#pagebreak()
= The geometry of the test

Fix $A,C,k>=1$, $0<c,alpha<=1$. Take sites of norm at most
$C$ affinely spanning $RR^3$, with separations and triangle
areas at least $n^(-A)$. Normalize the strengths by
$0<abs(q_i)<=1$. Write
$
       D_(i)(x)=(x-p_i) dot (x-p_i)
$
using the complex bilinear dot product. Vector norms are
Hermitian. For *each ordered* quartet, numbered locally
$1,2,3,4$, use *both* common zeros of the first three $D_i$,
$
          x_0=b plus.minus ii d u, quad Delta=D_(4)(x_0).
$
Here $b,d,u$ are the real circumcenter, circumradius and unit
normal of the first triangle. Define $C_4=1$ and solve
$
             sum_(i=1)^4 C_i (x_0-p_i)=0 .
$
The first three columns are independent by the triangle area
and the imaginary normal component. At an exact incidence,
$Delta=0$, these are the coefficients of an affine relation.

A row consists of $v in CC^n$ and $e in [0,infinity)^n$ with
combined support of size at most $k$. Require
$
 b_e=3-sum_i e_i >= c, quad abs(v_i)<=n^A, quad abs(v_i q_i)<=1 .
$
For $v_i!=0$ require either $abs(q_i)>=n^(-A)$ or $e_i>=1$.
At each such contact of $I$ with $abs(Delta)<n^(-A)$ require
$
     abs(sum_(i in I) v_i C_i)
       <= n^A abs(Delta)^((3-E_I)/2),
       quad E_I=sum_(i in I)e_i . quad (2)
$
Thus better vanishing of the relation requires less coverage.
The exponent is always positive. In particular the row
annihilates every exact four-site circuit.

#pagebreak()
= Two spread conditions

Use
$
 quadric &= { [h:y:w] in pp^4 : h w=y dot y }, \
 g_i &= w-2p_i dot y+h norm(p_i)^2 .
$
Take $M$ rows $(v_l,e_l)$ satisfying (2), and write $J_l$ for
their combined supports, omitting empty rows. Assume the two
bounds below, uniformly for $0<t<=1$.

+ At any real position $x$,
  $
   op("card"){i:norm(x-p_i)<t}
              <= C(n t^alpha+n^(1-alpha)).
  $
+ At every unit representative $Z=(h,y,w)$ of $quadric$,
  $
   op("card"){l:min_(i in J_l)abs(g_i)<t}
              <= C(M t^alpha+M^(1-alpha)). quad (3)
  $

Use $Z=(1,x,x dot x)/norm((1,x,x dot x))$ at a real
equilibrium and $R_i=sqrt(g_i)>0$. Count the points where at
least $c M$ rows have
$
           abs(sum_i v_(l i) q_i/R_i^3)>=c. quad (4)
$
*Theorem.* For $n,M$ sufficiently large, put
$
         B=min{(log n)/(log log n),M^alpha}.
$
The number of counted points is at most
$
               exp(O(n (log B)/B)). quad (5)
$
Constants in this theorem depend only on $A,C,k,c,alpha$.
The bound is subexponential whenever $M$ tends to infinity
and implies (1) with these constants for $M^alpha>=log n$.
Only the labels used by the rows enter the complex spread test.
The other charges may be arbitrarily small with independent signs.

#pagebreak()
= A uniform estimate over complex strengths

In the complex system allow
$
  1/(2 log n)<=abs(a_i/q_i)<=2 log n, quad
  r_i^2=D_(i)(x)!=0, quad sum_i a_i (x-p_i)/r_i^3=0 .
$
Set $h=1/norm((1,x,x dot x))$, $Z=h(1,x,x dot x)$ and
$R_i=sqrt(h) r_i$, so $R_i^2=g_i$. For a row write
$
  lambda_i=a_i/R_i^3, quad
  chi=sum_i v_i lambda_i, quad
  L=(abs(chi) product_i abs(R_i)^(e_i))^(1/b_e) .
$
Use $P$ for a positive polynomial bound $n^(O(1))$ depending
only on the fixed constants. It can increase at successive uses.

*Claim.* All rows satisfy $L<=P$ uniformly on these lifts.
We include the proof to handle very small charges and
arbitrarily many simultaneous small distances.

Put $J={i:abs(g_i)<tau}$ for $tau=n^(-D)$, taking $D$
sufficiently large. The terms outside $J$ are polynomially
bounded. If $J$ is nonempty, $V=(h,y)$ has norm bounded
below by a constant, since otherwise $abs(w)$ is close to
one and the $g_i$ stay away from zero. With $W_i=(1,p_i)$
we have
$
                 sum_i lambda_i W_i in CC V . quad (6)
$
When $h$ is sufficiently small, $norm(y)$ has a constant
lower bound. For $i,j in J$,
$
             abs((p_i-p_j) dot y)<=P(tau+h).
$
If $J$ contained a triple, $y$ would be within $P(tau+h)$
of a complex multiple of a real unit normal, by the triangle
area bound. This contradicts $abs(y dot y)<=h$. Choose the
small threshold on $h$ as an inverse power using just the
site bounds, then choose $tau$ sufficiently small.

#pagebreak()
= Small sets and weak poles

Still at small $h$, the one or two columns $W_i$ in $J$,
together with $V$, have least singular value at least $1/P$.
Indeed subtract $h W_i$ from $V$ and, in a pair, $W_i$ from
$W_j$. The real difference has norm at least $n^(-A)$, and
the inner product bound keeps $y$ a constant distance from its
complex span. Thus (6) gives polynomial bounds for all the
$lambda_i$.

In the remaining region $h>=1/P$ and $norm(x)<=P$. Suppose
first $J={i}$. The equation implies
$
                abs(lambda_i) norm(x-p_i)<=P .
$
Since $norm(x-p_i)>=abs(R_i)$, this suffices if $e_i>=1$
or $v_i=0$. Otherwise $abs(a_i)>=1/P$. Using
$abs(D_(i)(x))<=norm(x-p_i)^2$ gives $norm(x-p_i)>=1/P$,
and hence $abs(lambda_i)<=P$. This is the only use of
the lower bound on an individual strength.

For a pair or triple of labels in $J$, the columns $x-p_i$
have least singular value at least $1/P$. Indeed their
bilinear Gram matrix has entries
$
             (D_(i)(x)+D_(j)(x)-norm(p_i-p_j)^2)/2 .
$
After setting the distances squared $D_i$ to zero its
determinant has modulus bounded below by $1/P$, by separation.
The same holds for sufficiently small $tau$ since
$abs(D_i)<=tau/h$. Inverting the Gram matrix gives a left
inverse of polynomial norm. Thus the claim follows at once
for $abs(J)<=3$.

All conditioning estimates for finite positions so far can
be fixed before choosing $D$. The bound on the sum outside
$J$, which does depend on $D$, is used only on the right
side of the linear equations.

#pagebreak()
= One triangle for all the remaining labels

For $abs(J)>=4$, number the labels in $J$ by nonincreasing
$abs(lambda_i)$. Keep the first three columns. For each other
label $j$ let $I={1,2,3,j}$, and define $C^(j)(x)$ on $I$ by
$
       C^j_j (x)=1, quad sum_(i in I) C^j_i (x) (x-p_i)=0 ,
$
extending by zero elsewhere. All coefficients are bounded
by $P$. Removing $sum_j lambda_j C^(j)(x)$ from $lambda$
leaves bounded first three entries, by the field equation,
the bounded outside sum and the left inverse. Thus
$
 chi=sum_(j in J, j>=4) lambda_j (v dot C^(j)(x))+O(P) . quad (7)
$
The pairing is bilinear. For real $v$ the two tests agree by
conjugation. For complex $v$ both bounds are needed.

For this one summand put $H=abs(lambda_j)$. We may take $H$
larger than any needed fixed polynomial threshold. Otherwise
the summand already satisfies the required bound. For all
four labels,
$
               abs(D_(i)(x))<=P H^(-2/3) ,
$
because $abs(a_i)<=2 log n$ and $abs(lambda_i)>=H$.
Subtracting the first three distance equations gives the
complexified projection of $x$ on the triangle plane to
within $P H^(-2/3)$ of its circumcenter. The square of the
normal coordinate differs from $-d^2$ by at most $P H^(-2/3)$.
As $d>=1/P$, for one of the two contacts we have
$
     norm(x-x_0)<=P H^(-2/3), quad abs(Delta)<=P H^(-2/3) .
$
The second inequality follows by evaluating $D_j$ at $x_0$.
This choice of $H$ threshold ensures $abs(Delta)<n^(-A)$.
The argument needs no lower bound on the distances of labels
outside this particular quartet.

#pagebreak()
= The cost on a quartet

Set $C=C^(j)(x_0)$ in this calculation and $s=sum_(i in I) C_i$.
Taking the component normal to the real triangle in
$sum C_i (x_0-p_i)=0$ gives
$
            s (plus.minus ii d)=(p_j-b) dot u .
$
The imaginary part of $Delta$ is
$minus.plus 2d (p_j-b) dot u$, so
$
                         abs(s)<=P abs(Delta). quad (8)
$
In particular $C$ is an affine relation when $Delta=0$.
This extra small factor is useful even when a row assigns no
power to any label in $I$. Since
$
           sum_(i in I) C_i (x-p_i)=s (x-x_0),
$
inverting the first three columns at $x$ gives
$
            norm(C^(j)(x)-C)<=P H^(-4/3).
$
Apply (2) at the contact selected on page six. Thus
$
 H abs(v dot C^(j)(x))
    <= P ( H abs(Delta)^((3-E_I)/2)+H^(-1/3))
    <= P H^(E_I/3).
$
But $abs(R_i)<=P H^(-1/3)$ for $i in I$, and every other
$abs(R_i)$ is bounded by a constant. Therefore
$
      H abs(v dot C^(j)(x)) product_i abs(R_i)^(e_i)<=P .
$
Apply this separately to each summand in (7), then add.
This proves the claim since $b_e>=c$.

The cover is paid *once*. In particular even if many
quartets share the three largest coefficients, no incidence
multiplicity enters the degree $b_e$. The number of summands
in the estimate contributes only a polynomial factor.

#pagebreak()
= Paying logarithmically on a small set of rows

For each nonempty row let $m_l=min_(i in J_l) abs(g_i)$.
For any fixed large $D'$ we have
$
 sum_l log^+ frac(1,max(m_l,n^(-D')))
 &<= integral_0^(D' log n) C(M exp(-alpha t)+M^(1-alpha)) dif t \
 &= O(M+M^(1-alpha) log n).
$
Here $log^+ z=max(0,log z)$ for $z>0$. The estimate uses
(3). The polynomial claim gives
$
             sum_l log^+ L_l
       <= O(M log log n + M^(1-alpha) log n), quad (9)
$
where $log^+ 0=0$. Indeed for $m_l>=n^(-D')$ use
$abs(chi_l)<=2k (log n) m_l^(-3/2)$, and otherwise use
$L_l<=P$. All positive powers in $L_l$ have bounded total
exponent. The uniform pointwise estimate at very small
distances is what allows the truncation.

On each counted physical lift at $a=q$, at least $c M$ rows have
$abs(chi_l)>=c$. By (3) at least $c M/2$ of them also have
$m_l>=c'$ for some fixed sufficiently small $c'>0$ and all
large $M$. Hence $L_l>=c''>0$ for these rows.

Order the sites by grouping them into cubes of side $n^(-1/4)$
in a bounded box and form a cycle in that order. Write
$p=32(log B)/(log n)$, $b_*=ceil(c M/2)$ and set
$
 U= product_(i arrow.r j) abs(frac(R_i+R_j,2))^p
       max_(abs(T)=b_*) product_(l in T) L_l^((n p)/b_*). quad (10)
$
Here $T$ ranges over sets of rows. The cost of the second
factor in an upper bound is at most $exp(O(n (log B)/B))$
by (9), and its physical lower bound is $exp(-O(n p))$.

#pagebreak()
= The cycle and the real lower bound

For real $x$, $R_i=norm(x-p_i)/sqrt(norm((1,x,x dot x)))$.
At large $norm(x)$ all these numbers are bounded below by a
constant. In a bounded ball the first spread condition gives
$
       sum_i log^+ frac(1,max(R_i,n^(-D')))=O(n)
$
by the same integral as on the preceding page. For large fixed
$D'$, separation ensures that each edge has
$R_i+R_j>=n^(-D')$ even if one of the charges is arbitrarily
small. Thus at a counted equilibrium,
$
                           U>=exp(-O(n p)). quad (11)
$

For a complex lift, simultaneously flip
$(a_i,r_i)$ to $(sigma_i a_i,sigma_i r_i)$ with independent
uniform $sigma_i in {1,-1}$. All $L_l$ are unchanged. Within
one cube
$
       abs((R_i-R_j)(R_i+R_j))=abs(g_i-g_j)<=C' n^(-1/4).
$
Thus one relative sign gives a factor before the power $p$
at most $C'' n^(-1/8)$, while either sign always gives at
most $C''$. Only $r=O(n^(3/4))$ edges can go between cubes.
The relative signs are uniform conditional on product one.
So the mean of the first factor in (10) is at most
$
        2 (C'')^(n p) ((1+B^(-4))/2)^(n-r) .
$
Together with (9) this proves
$
             av_sigma U <=2^(-n) exp(O(n (log B)/B)). quad (12)
$
This step uses signs of *every* label, even when there are
very few rows. There is no assumption that the row signs are
independent, or that the supports are disjoint.

#pagebreak()
= Comparing the trace

We detail the passage to a count to clarify the role of
the fractional exponents. Common rescaling of the radicals
multiplies each $L_l$ by the inverse modulus of the scale,
so (10) can be evaluated directly on the affine $r_i$.
There it is a finite maximum of products of nonnegative powers
of absolute values of holomorphic functions on local branches.
Its restriction to any complex parameter disk on a branch is
continuous and subharmonic, including at zeros by continuity
and nonnegativity. No holomorphic fractional power around a
loop is needed.

As in #conf, take a sign-invariant nonempty Zariski open
set of strengths on which all the lifts form a finite covering
by simple solutions, possibly empty. Indeed the distance cover
off the divisors is smooth of dimension three, and the
strength columns $(x-p_i)/r_i^3$ span $CC^3$ by affine span.
Thus the incidence is smooth of dimension $n$. Discard the
closures of the nondominant images. On each dominant component
the projection is generically finite and separable, hence
finite étale on a nonempty open after clearing denominators
for integral equations of affine generators and removing
critical values. Intersect all sign translates.

The number of simple solutions is at most $2^n n^(O(1))$.
For example with $u_i=1/r_i$ take the coefficient of $X^3 Y^n$
in $(2X+2Y)^n (X+3Y)^3$ by multihomogeneous Bézout for the
distance and field equations. See also
#link(PM+"Annulus/Degree.lean")[the complex upper bound].
The trace, the sum of $U$ over the lifts, is continuous and
separately subharmonic on this open set. Sign flips match
whole fibers bijectively. Its mean under all independent
flips is therefore at most the right side of (5), by (12),
in the entire indicated range of complex strengths.

#pagebreak()
= Recovery at the given strengths

For completeness, #ann on $1/R<=abs(z)<=R$ gives
$f(1)<=(1+4/(R+1))H$ for a nonnegative continuous subharmonic
$f$ with $(f(z)+f(-z))/2<=H$, allowing finitely many
punctures away from $1,-1$. On the right half-annulus
majorize the mean of $f(z)$ and $f(overline(z))$ by
$
         H op("Re") (1+frac(2z,R+z)+frac(2,1+R z)).
$
On the circular edges the majorant is at least $2H$ and on
the imaginary edges at least $H$. Include the conjugates and
negatives of the punctures. Add arbitrarily small positive
multiples of $log(abs(z-z_0)/(3R))$ to the subharmonic side
at the punctures and apply the maximum principle, then let
the multiples decrease to zero.

Start at any good array within relative error $1/2$ of $q$.
Vary one coordinate multiplicatively on this annulus with
$R=log n$. The line through the good input has only finitely
many punctures by Zariski openness. Applying the comparison
to the remaining sign averages, successively removing one sign
at a time, costs at most $exp(4n/(log n))$. Equivalently induct on
the number of signs already removed, allowing those coordinates
anywhere within relative error $1/2$ and the remaining ones
throughout the original complex range.

Finally every row annihilates every circle relation. On any
such circle, using three independent affine columns as pivots
expresses all relations as sums of four-label ones. The area
assumption excludes collinear triples. Thus by the span theorem
of #conf, (4) makes the positive physical lift complex isolated.
Under small complex strength perturbations at least one zero
persists nearby by conservation of local holomorphic
multiplicity. Apply this to disjoint neighborhoods of any finite
list of counted lifts, with good strengths tending to $q$.
Continuity and (11) prove (5).

#pagebreak()
= Slicing a contact

Here is a criterion requiring no computation of the four
coefficients. Partition some labels into disjoint groups $G$
of bounded size. Use a row constant on its group, zero elsewhere,
satisfying $abs(v_i q_i)<=1$. Assume polynomial lower
bounds on the strengths in the group. Suppose that every quartet
with $abs(Delta)$ sufficiently small meeting $G$ satisfies either
$I subset.eq G$ or the following property.

There is a real function of the form
$
                    f(p)=a+b dot p+d norm(p)^2
$
with polynomially bounded coefficients taking two constant
values on $I$, one on $I inter G$ and the other on
$I without G$, separated by an inverse polynomial. This function
may depend on the quartet. In particular parallel planes or
concentric spheres with polynomial separation will do. All
polynomial bounds here are uniform in $n$, and the threshold
on $abs(Delta)$ can be any fixed inverse power.

Indeed $sum C_i p_i=s x_0$ and
$
              sum C_i norm(p_i)^2=s x_0 dot x_0 + Delta .
$
Thus $sum C_i f(p_i)=O(P abs(Delta))$ by (8).
Subtracting the second value times $s$ gives
$
                        abs(sum_(i in I inter G) C_i)
                                <=P abs(Delta). quad (13)
$
For $I subset.eq G$ this is just (8). Consequently it suffices
to assign weights $e_i>=0$ on $G$ with
$
       sum_(i in G) e_i <=3-c,
       quad sum_(i in I inter G)e_i>=1
$
on every such quartet meeting $G$. These are fractional
vertex-cover inequalities on the intersections. Taking $A$
large enough gives (2). The same argument allows errors
$O(P abs(Delta))$ in the two values.

#pagebreak()
= What the cover permits

For intersections of size at least two one can use the
constant $e_i=1/2$ on any group of at most five labels.
If all the relevant quartets are internal, one can use
$e_i=1/4$ up to size eleven. These bounds concern only the cost
of compensating (13). They have no dependence on the number
of quartets or on the ratio of their largest and smallest
nonzero errors.

For a triangle and its three pairs the constant weights
$1/2$ have minimum sum $3/2$, by adding the three constraints.
If one only has
$
          abs(sum_(i in I inter G) C_i)<= P abs(Delta)^rho
$
for a fixed $1/2<rho<1$, then $e_i=(3-2rho)/2$ on the
triangle suffices, still with sum below three. Thus even the
linear order in (13) can be weakened. At $rho=1/2$ this
particular fractional cover has minimum sum three and no
degree left for the test.

Likewise, allowing all four-element subsets of a group of
size $k>=4$ as internal constraints costs $k/4$, by adding the
inequalities. For $k>=12$ the rule that pays one per quartet
cannot handle the whole group. This is a limitation of that
sufficient rule. Exact relations may cost zero by (2), and
other choices of rows can give other constraints.

We next give a family where the same label belongs to
linearly many relevant quartets, the three possible
intersections with its triangle all occur, and one can choose
their scales from a hierarchy of arbitrary depth up to the
number of levels. The example uses (13) exactly in the two
values of the height coordinate.

#pagebreak()
= Perturbing a stack of triangles

Use the spread stacks constructed on pp. 14–18 of #conf.
For clarity, $n=3m$, and the starting positions are
$
          p_(l a)^0=(s_l u_a,z_l),
          quad 1<=l<=m, quad a in {1,2,3},
$
where the $u_a$ are the three vertices of a fixed equilateral
triangle centered at zero on the horizontal unit circle.
The parameters $(s_l,z_l)$ lie in $[1,2]^2$ with mutual
separation at least $c_0 / sqrt(m)$. The heights are distinct
with polynomial separation. The only circles through four
points have labels
$
        (l a,l b,j a,j b), quad l!=j, quad a!=b . quad (14)
$
All pair distances, triangle areas and nonzero moduli
$abs(Delta)$ have inverse polynomial lower bounds. For such
examples take the separated squares and common rational mesh
of step $m^(-8)$ from that construction. Its exclusions work
in any order of insertion of the squares.

Now move each vertex independently in its own horizontal
plane by at most $n^(-D)$ with $D$ a sufficiently large *fixed*
constant. All pair, area and nonzero defect bounds just listed
persist up to a factor of two, the last assertion applying
only to quartets outside (14). Indeed the circumcenter is
obtained by a two-by-two Gram solve, and the radius and normal
by taking norms and dividing by a norm with an inverse
polynomial lower bound. The resulting perturbations are
$O(P n^(-D))$, where $P$ depends only on the starting margins.
Affine spanning persists by taking a whole level and one
point at a different height.

Each quartet in (14) lies on two of the horizontal planes with
two vertices in each. Thus (13) applies, with no additional
restriction on *any* of the new defects. Take $e=1/2$ on
each of the three vertices in a row's level.

#pagebreak()
= Only some levels need substantial strengths

Choose $M$ levels, called selected, whose parameters have
mutual separation at least $c_1/sqrt(M)$ with fixed $c_1>0$.
Require only on these levels that
$
       abs(q_(l a))=Q_l " for the three vertices",
          quad n^(-A_0)<=Q_l<=1
$
with fixed $A_0$. All other strengths can be arbitrary
nonzero reals of modulus at most one. Use one row on each
selected level, with constant $1/Q_l$. We verify the spread
and physical lower bounds for (5), after increasing $A$.
Selecting all levels gives (1). For a smaller selection one can
for instance take $m=d^2$ squares in the regular grid and a
subgrid of $M=b^2$ of them for any $b$ dividing $d$.

For unit $Z$, in the unperturbed positions write
$
    G_(a)(s,z)=w-2s u_a dot y_"hor"-2z y_3+h(s^2+z^2).
$
Each of these quadratic polynomials has its largest coefficient
bounded below by a positive constant uniformly on $quadric$.
Otherwise by compactness one would have $h=w=y_3=0$, and
$y$ a complex multiple of a real normal to the vertical
plane in question. Nullity then gives $y=0$, impossible.

Recall the elementary grid estimate (14) of #conf. For a
polynomial in two real variables of degree at most $d>=1$
with coefficients bounded above and maximum bounded below in
modulus, the number of selected parameters where its modulus is
below $t$ is
$
                O(M t^(1/(2d))+M^(1-1/(4d))) .
$
This follows by one-dimensional Lagrange interpolation first
on a coefficient polynomial and then in the other variable,
enlarging the sublevel by $O(1/sqrt(M))$ on disjoint disks
about the parameters. It applies also with $m$ in place of $M$.

#pagebreak()
= The physical test on every level selection

The small movements change the values of the $G_a$ by
$O(n^(-D))$, absorbed by that enlargement. Taking the union
for three choices of $a$ gives (3) with $alpha=1/8$.
Applying the same estimate on all levels to a real unit frame
gives the first spread bound since
$g_i<=norm(x-p_i)^2$. No lower bound on strengths outside
the selection enters.

For real positive unit frames introduce formal $t_a^2=G_a$
and take
$
 E(s,z)= product_(sigma in {1,-1}^3)
            ( sum_(a=1)^3 sigma_a product_(b!=a)t_b^3 ).
$
This is a polynomial in the $G_a$, by invariance under each
radical flip. At $s=0$ all three $G_a$ are the same nonzero
polynomial in $z$, since for a real null vector $h=w=0$ would
give $y=0$. Three unit signs cannot sum to zero. Hence $E$
is a nonzero polynomial of bounded degree with its largest
coefficient bounded below uniformly by compactness.

Use the grid estimate with a sufficiently small constant
threshold. At least half the selected levels have $abs(E)$
above the threshold for large $M$. The analogous product in the
perturbed squared distances differs by $O(n^(-D))$, uniformly
over all real frames, since it too is the same fixed polynomial
in its three arguments. Each factor in that product is bounded
above in modulus. Thus each is bounded below on those levels.
The value in (4) is the absolute value of the factor with
the given signs, divided by the bounded product of the three
positive cubed radicals. This proves (4) on a fixed fraction
of the rows at every physical equilibrium.

Consequently (5) holds for the whole real equilibrium set.
For example $M>=(log n)^8$ suffices for the rate in (1).
If $M$ merely tends to infinity the logarithm of the count,
when nonempty, is still $o(n)$.

#pagebreak()
= Incidences at every branch of a tree

Here is an explicit way to prescribe widely separated scales.
Take a rooted binary tree with the $m$ levels as leaves.
Give each internal vertex $v$ any number $epsilon_v>0$ with
$epsilon_v<=epsilon_"parent"/8$ below the root, and
$epsilon_"root"<=n^(-D)/4$. Set
$
 theta_l=sum_(v " above " l) sigma_(v l) epsilon_v,
$
using opposite signs for the two child subtrees of $v$.
Rotate the whole $l$th triangle around the vertical axis by
$theta_l$. The displacement is at most $n^(-D)$, and for a
pair of leaves separating at $v$,
$
         epsilon_v <= abs(theta_l-theta_j) <=3 epsilon_v
$
by geometric summation.

For *every* ordering of each corresponding quartet (14),
$
             epsilon_v/P <=abs(Delta)<=P epsilon_v . quad (15)
$
For the upper bound compare with the arrangement in which both
triangles have the same rotation. The defects there vanish,
and the perturbation estimate on page 14 applies. For the
lower bound the modulus of the scalar triple product of three
edges based at one vertex is
$
       3 s_l s_j abs(z_l-z_j) abs(sin(theta_l-theta_j)) .
$
Indeed the two horizontal edges have lengths $sqrt(3)s_l$
and $sqrt(3)s_j$, with angle difference given by the two
rotations. Dividing the volume factor by twice the area of
the first triangle gives the distance of the fourth point to
its plane. The modulus of the imaginary part of $Delta$ is
twice the circumradius times that distance. This proves (15).

At any cut into subtrees all pairs inside each subtree have
errors controlled by that subtree's scale. The estimate for
the count does not depend on the depth, or on a positive lower
bound on the ratios of successive scales.

#pagebreak()
= Failure of two earlier tests

For this comparison take all strengths of modulus one and
$epsilon_"root"<=exp(-exp(n))$. Then (15) gives positive
defects below every inverse polynomial on all of (14). Thus the
uniform nonzero defect margin used in #conf fails. The same
quartets defeat the quadratic version of #lg for every fixed
choice of its exponent, as follows.

With both rotations equal, the four entries of the affine
dependence are proportional, in the order (14), to
$
                         s_j,-s_j,-s_l,s_l .
$
Normalize the fourth to one, in any ordering. For real
cube roots the sum of the cube roots of $C_i q_i^2$ vanishes.
Equivalently take $w_i^3=q_i/(q_4 C_i)$ for $i<=3$
with real values of $w_i$. Then
$
                         1+sum_(i=1)^3 C_i w_i^2=0 .
$
All $abs(C_i)$ are bounded above and below by positive
constants. At the newly rotated quartet all coefficients
differ from the common-rotation ones by $O(P epsilon_v)$
by the same Gram and column inversions used above.
Continuing those cube roots locally keeps the last display
within $O(P epsilon_v)$ of zero. Both this error and
$abs(Delta)$ are smaller than $exp(-n^B)$ for every fixed
$B$ and large $n$.

Consequently if one uses only that quadratic test when
forming the untested list for #masks, every quartet (14)
must be included. Any difference $d$ of two equal-load masks
must then satisfy
$
              d_(l a)+d_(l b)+d_(j a)+d_(j b)=0 .
$
For three or more levels, fixing a pair of vertices shows
that its pair sum is zero on every level. Using all three pairs
forces all entries zero. No two distinct masks are available.

#pagebreak()
= Scope

The comparison on the previous page concerns the quadratic
coefficient test and the resulting mask system. Higher Taylor
coefficients may still give separation. We have made no claim
about their sizes or about the best attainable bound on these
examples by other methods. The triangular stack argument here
needs neither a quantitative radial equation nor a perturbation
argument preserving exact circle incidences.

There are two separate restrictions in the general theorem.

+ Condition (2) concerns all small quartets, *including* those
  that never occur on a branch with the given strengths. It
  requires enough negative degree after multiplying by the
  covering factors. A dense set of unrelated near-circles may
  prevent this on every useful small support. The tree example
  exploits repeated pair intersections inside each support.
+ The logarithmic cost (9) is an upper bound using the geometry
  of the supports. For arbitrary concentration of the selected
  labels near a complex circle or line it can lose order
  $M log n$. The real lower bound has a separate loss if a
  macroscopic number of sites cluster at the physical position
  at inverse polynomial scales.

In particular (5) is a restricted upper bound for a single
physical signing. It neither bounds a general real array by a
subexponential function nor gives polynomial control of the
count under its own hypotheses.
