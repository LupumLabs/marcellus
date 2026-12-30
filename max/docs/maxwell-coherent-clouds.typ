#set document(title: "One radical per tight Coulomb cloud")
#set page(paper: "us-letter", margin: (x: 0.80in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let ann = link("maxwell-annulus.typ")[the annulus argument]
#let ab = link("maxwell-axis-obstruction.typ")[the axis obstruction]
#let bt = link("maxwell-branching.typ")[the precision splitting example]
#let hy = link("maxwell-hierarchies.typ")[the binary hierarchy bounds]
#let logs = link("maxwell-logarithmic-contacts.typ")[the contact estimates]
#let qw = link("maxwell-quartic-crossings.typ")[the crossing estimates]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let av = math.op("Avg")
#let re = math.op("Re")
#let im = math.op("Im")
#let dist = math.op("dist")
#let sign = math.op("sgn")

= One radical per tight cloud

Take finitely many distinct sites in $RR^3$, with arbitrary
nonzero real signed charges. Group them at $m$ distinct
centers $c_i$. At center $i$ write the positions and
strengths as $c_i+d_(i j),q_(i j)$, using a nonempty
list indexed by $j$. Count the off-site zeros of
$
       F(x)=sum_(i,j) q_(i j)
             frac(x-c_i-d_(i j),norm(x-c_i-d_(i j))^3).
$
The first two terms of a cloud are its net charge and
its dipole moment about the chosen center,
$
     s_i=sum_j q_(i j), quad P_i=sum_j q_(i j)d_(i j).
$
We show that sufficiently far from these small clouds the
degree cost is just one sign per *center*. The bound there
has no further dependence on the number of actual sites.
It also admits a second reduction by averaging the signs
of whole clouds. For pairs we control the interiors too.

The theorem allows exact cancellation of the net charge,
arbitrarily small nonzero net charges and arbitrarily
large individual charges. The required scale uses the
larger of the first two terms at each center, geometry
of the centers, and certain directions in case of strong
dipoles. There is no conditioning hypothesis on any
equilibrium, even for the limiting system. We make no
assumption of a prescribed hierarchy within a cloud.

The arguments are on paper. The scale and direction
conditions are important. They leave the unrestricted
problem open.

#pagebreak()
= Data and margins

Use a similarity so $norm(c_i)<=1$. Normalize all strengths
by a common factor so
$
    M_i=max(abs(s_i),norm(P_i)), quad max_i M_i=1.
$
Take $L>=log(2m)$ with $M_i>=exp(-L)$ for all $i$.
Require the least singular value of any list of at most
four distinct columns among
$
           W_i^+=(1,c_i,norm(c_i)^2), quad (0,0,1)
$
to be at least $exp(-L)$. Thus three centers cannot
be collinear or four concyclic. No full affine span is
required. For distinct $i,j$ write
$
 a_(i j)=c_j-c_i, quad b_(i j)=frac(a_(i j),norm(a_(i j))^2),
 quad S_(i j) v=v-2 (b_(i j) dot v) a_(i j).
$
The last map is reflection in the plane perpendicular
to the chord.

There will be absolute large constants $D$ and $B$, chosen
in that order. Put $R=exp(D L)$. Call center $i$ active if
$p_i=norm(P_i)>R^(-1)$ and then put $u_i=P_i/p_i$. For
an inactive center we can take any real unit $u_i$ if
$p_i=0$, and otherwise use the same formula. Require
the following margins for distinct indices,
$
 norm(u_i times a_(i j)) &>=exp(-L) &&"if" i "active", \
 norm(u_i times (b_(i j)-b_(i k))) &>=exp(-L)
                       &&"if" i "active", \
 norm(u_i times S_(i j)u_j) &>=exp(-L)
                       &&"if" i,j "active".                 quad (1)
$
These tests concern only directions with substantial
dipole moments. They impose no gap across the threshold.
For the displacements and second moments require
$
 max_(i,j) norm(d_(i j))<=exp(-B L), quad
 max_i sum_j abs(q_(i j)) norm(d_(i j))^2<=exp(-B L).          quad (2)
$

#pagebreak()
= The count

Set
$
 tau_i=cases(R^(-3) & i "active", R^(-1/2) & "otherwise"),
 quad d_(i)(x)=frac(norm(x-c_i)^2,norm((1,x,norm(x)^2))).
$
*Theorem.* For suitable absolute $D,B$ the number of
equilibria with $d_(i)(x)>=tau_i$ for every $i$, counting
complex local multiplicities on the positive lifts, is
at most
$
        min(2^m (m+1)^C, exp(C m^(2/3) L))                  quad (3)
$
for an absolute $C$. There are no equilibria on the
boundary of this region.

If every cloud consists of one or two sites, take one
of its sites as its center. For the count in all of
space add exactly one for each inactive pair. These
additional roots are regular. In particular with $n=2m$
sites arranged in pairs the first bound gives a factor
$sqrt(2)^n$ up to a polynomial, regardless of the size of
$L$. The second gives a subexponential bound if
$L=o(m^(1/3))$. Both statements require (2) at that
same $L$ and the indicated center and direction conditions.

For example let the centers be a polynomially bounded
rational grid after normalization, with no collinear
triple and no concyclic quartet, and use inverse polynomial
lower bounds on $M_i$. One can take $L=O(log m)$ if all
active direction tests also have inverse polynomial
margins. A sufficiently high inverse power of $m$ in
(2) then suffices. Unlike the local construction in #bt
there is no dependence on a clearance from the old
zeros. We do not assert that the outer count equals
the physical count of the system at zero displacement.

We give the proof first, then two tests of its scope.

#pagebreak()
= Continuing whole groups

Use the bilinear dot product over $CC$, with Hermitian
norms. At a finite complex position take
$
 Z=(h,y,w)=frac((1,x,x dot x),norm((1,x,x dot x))), quad
 V=(h,y), quad W_i=(1,c_i), quad U_i=(0,u_i), \
 v_i=y-h c_i, quad
 g_i=w-2y dot c_i+h norm(c_i)^2 .
$
Then $v_i dot v_i=h g_i$. Allow also projective limits
with $h=0$ and unit representatives satisfying $h w=y dot y$.
The outer region is $abs(g_i)>=tau_i$ for all $i$.
For holomorphic calculations use a local projective frame
instead of unit norm. Take one radical $r_i^2=g_i$
per center. At original real positions use positive
roots in the positive frame.

Move the offsets to $t d_(i j)$, $abs(t)<=1$. The new
normalized distance square divided by the center square
has the form
$
     1+frac(-2 t v_i dot d_(i j)+t^2 h norm(d_(i j))^2,g_i).
$
By (2) this is within $1/4$ of one throughout the outer
region for $B$ large. Write $z_(i j)$ for its square root
near one. The choice $r_i z_(i j)$ at all sites of that
cloud will be called coherent. It includes every positive
lift and is single-valued over the center radicals.
At the boundary of the region there is still room in this
choice.

To keep the dipoles at their full size, for $t!=0$
use charges $q_(i j)/t$ at the moving sites and add
$(1-1/t)s_i$ at $c_i$. This includes arbitrary clouds
whose center was never an actual site. At $t=1$ the
extra charge is zero.

#pagebreak()
= A homogeneous field equation

In four coordinates put
$
 A_(i)(t)=r_i^(-3) (s_i W_i+
   sum_j q_(i j) frac(z_(i j)^(-3)(W_i+t(0,d_(i j)))-W_i,t)).
$
At a finite position the continued field equation is
$
                        sum_i A_(i)(t) in CC V .               quad (4)
$
Indeed the first coordinate is the sum of inverse cubes
with their charges and the last three are their first
moments in the sites, up to a common nonzero scalar.

Each quotient has a removable value at zero. With
$e_i=u_i dot v_i$ the limit of $A_i$ is
$
     A_(i)(0)=r_i^(-3)(a_i W_i+p_i U_i), quad
     a_i=s_i+3 p_i e_i/g_i .                                 quad (5)
$
The scalar $a_i$ has just one subscript, unlike the chord
$a_(i j)$. Uniformly in the region, using the unit frame,
$
      norm(A_(i)(t)-A_(i)(0)) <= C_1 abs(g_i)^(-7/2)
                              sum_j abs(q_(i j)) norm(d_(i j))^2 .
$
This follows by Taylor expansion of $(1+z)^(-3/2)$ for
$abs(z)<=1/4$ with bounded quadratic remainder, since
$abs(g_i)$ is bounded above. In particular the cost
depends on the absolute second moment even if the
absolute zeroth moment is arbitrarily large.

We will prove an exclusion on the boundary, uniformly
for the stronger equation
$
    sum_i lambda_i A_(i)(t)+lambda_1 r_1^(-3) b in CC V,
 quad b in CC^4,                                              quad (6)
$
where $1/(2m)<=abs(lambda_i)<=2m$ and
$norm(b)<=exp(-B L)$. The free four-vector permits
generic comparison even at nonspanning centers. The
total perturbation from (5) after summing, including
$b$, can be made smaller than one by choosing $B$ last.

#pagebreak()
= Columns at small distances

Write $P$ for bounds $exp(O(L))$ whose absolute
exponents are independent of $D,B$. Such a bound may
increase between uses. For a sufficiently small threshold
$rho=exp(-C_2 L)$ set
$
                     I={i:abs(g_i)<=rho}.
$
At most three labels belong to $I$. If $2<=abs(I)<=3$,
the columns $V$ and $W_i$ for $i in I$ are independent
with least singular value at least $1/P$. In addition,
for a sufficiently small $gamma=exp(-C_3 L)$, among
active members of $I$ there can be at most one with
$abs(e_i)<=gamma$. Such a member requires $abs(I)=2$
in the present case. For this member we may include
$U_i$ too and still have least singular value at least
$1/P$. Choose $gamma$ first, then $rho$.

Here are the exact statements behind these quantitative
claims. At a common zero of the specified squares in a
finite chart, the involved real centers lie on a circle
with center $re x$ and radius $norm(im x)$ in the
plane normal to $im x$. With at least two labels the
radius is nonzero. Four centers there would make their
lifted columns dependent, since squared norm is affine
on the circle. For up to three the force columns
$x-c_i$ are independent. Indeed the site differences
are independent in the real plane and $x$ lies off its
complexification. This is exactly independence after
adjoining $V$ to the $W_i$.

At infinity $y$ is a nonzero null vector if any $g_i=0$.
Its real and imaginary parts are independent, so the
centers lie on a real line and there are at most two.
The same independence follows since $y$ cannot be a
complex multiple of a nonzero real vector.

#pagebreak()
= When the extra column is needed

At a contact of two or three labels the vector $v_i$ is
nonzero and null. Its real orthogonal complement, meaning
the real vectors annihilating it, is one-dimensional.
For any other incident label $j$,
$
                  v_i dot b_(i j)=h/2 .
$
Thus at a triple, $e_i=0$ would force $u_i$ parallel
to $b_(i j)-b_(i k)$, excluded by (1). At a pair,
$v_j=S_(i j) v_i$. Simultaneous $e_i=e_j=0$ would
force $u_i$ parallel to $S_(i j)u_j$, again excluded.

If $e_i=0$ at a finite pair and $U_i$ were in the
span of $V,W_i,W_j$, then $u_i$ would be in the span
of $v_i,v_j$. Since
$
             v_i dot v_j=-h^2 norm(a_(i j))^2/2 != 0,
$
orthogonality forces $u_i$ proportional to the nonzero
null $v_i$, impossible. At infinity $e_i=0$ at the pair
is itself impossible by the first test of (1).

For the quantitative version all these arguments use
at most four centers and a bounded number of directions.
Treat activity as a choice of a subset of these labels.
The norms, margins, unit null equations and singular
values are semialgebraic in fixed dimension. On the
compact data with margins $r=exp(-L)$, each forbidden
simultaneous vanishing has a positive lower bound on
the maximum of the indicated nonnegative quantities,
such as the moduli of the incident $g$'s, $abs(e_i)$
and the least singular value of the enlarged matrix.
Minimize and truncate at one, taking one on empty sets.
The resulting positive semialgebraic function of $r$ is
bounded below by a power of $r$ up to a constant by
one-variable semialgebraic growth, using also nesting
as $r$ decreases. This proves the assertions with absolute
powers, without margins on the orientations of inactive
moments.

#pagebreak()
= Two or three small distances

On the boundary of the outer region some index $i$ has
$abs(g_i)=tau_i$. Take $D$ large enough that it belongs
to $I$. Terms from outside $I$ in (5) cost in total at
most $P$, since $m<=exp(L)$.

Suppose first that $abs(I)>=2$. In each term of
$sum_(j in I) lambda_j A_(j)(0)$ call the coefficients on
$W_j$ and $U_j$ the radial and transverse coefficients.
Retain all the radial coefficients. If the additional
column of page six occurs, retain its coefficient too.
Write $M$ for the largest modulus retained. By the
independence there, the retained sum has distance at
least $M/P$ from $CC V$.

We bound every omitted transverse coefficient.

+ At an inactive center $p_j<=R^(-1)$ and
  $abs(g_j)>=R^(-1/2)$. Hence its modulus is at most
  $P R^(-1/4)$. Also $abs(s_j)>=exp(-L)$ and
  $abs(a_j)>=exp(-L)/2$ by (5), for large $D$.
+ For an omitted active direction, $abs(e_j)>gamma$.
  When $abs(g_j)>R^(-1/3)$ use the direct bound
  $P abs(g_j)^(-3/2)<=P R^(1/2)$.
+ If $abs(g_j)<=R^(-1/3)$ and
  $3 p_j abs(e_j)>=2 abs(g_j)$, then
  $abs(a_j)>=3 p_j abs(e_j)/(2 abs(g_j))$.
  The transverse coefficient is at most
  $P R^(-1/3) M$.
+ Finally, if $3 p_j abs(e_j)<2 abs(g_j)$ then
  $abs(g_j)>=p_j/P$. The transverse coefficient
  costs at most $P p_j^(-1/2)<=P R^(1/2)$, including
  where the radial coefficient vanishes.

These estimates compare the transverse error with the
retained part or with a fixed power of $R$. At no
point do we divide by a potentially vanishing radial
coefficient.

#pagebreak()
= Comparing the cutoffs

Adding over the small labels, the omitted error is
bounded by
$
                 P R^(-1/3) M + P R^(1/2) .                 quad (7)
$
No comparison between different active dipole magnitudes
has been used.

At the index on the boundary the following lower bounds
hold.

+ If inactive, the radial coefficient gives
  $M>=R^(3/4)/P$ by the first bullet on page eight.
+ At an active index whose extra column is retained,
  $M>=R^(9/2) p_i/P >= R^(7/2)/P$.
+ At any remaining active boundary index
  $abs(g_i)=R^(-3)$ and $p_i>R^(-1)$, so
  $3 p_i abs(e_i)>=2 abs(g_i)$ and the radial
  coefficient alone is at least $R^(9/2)/P$.

In particular $M/P$ dominates (7), all the exterior
terms and the error from perturbation for sufficiently
large absolute $D$, then $B$. This contradicts (6).
The comparison is the reason for using two different
boundary distances. At the smaller distance a near
cancellation in a different center's radial term can
leave a large transverse error. The active threshold
and both boundary distances were chosen together to
pay for that error.

#pagebreak()
= One small distance

Suppose $I={i}$. If $h$ is sufficiently small in modulus
then $V,W_i,U_i$ are independent with a fixed lower
singular value bound. At $h=g_i=0$ this holds by nullity
of $y$ and reality of $u_i$, and compactness gives the
claim by reducing $rho$ initially if necessary. Thus at
an active index we use the transverse coefficient alone,
and at an inactive one the radial coefficient as above.

Otherwise $abs(h)$ is bounded below by a constant. Write
$v=x-c_i$, so $g_i=h v dot v$. Apply the bounded map
$(a,z) mapsto a y-h z$ killing $V$ to the numerator
$a_i W_i+p_i U_i$ of (5). The result is
$
       h (s_i v +p_i(3 frac((u_i dot v) v,v dot v)-u_i)).
$
At an inactive index $abs(a_i)>=exp(-L)/2$ and
$norm(v)>=abs(v dot v)^(1/2)>=R^(-1/4)$.
The result has norm at least $R^(-1/4)/P$ by subtracting
the term in $p_i u_i$. After division by $abs(g_i)^(3/2)$
the lower bound becomes $R^(1/2)/P$.

At an active index, if $dist(u_i,CC v)>=1/4$ the norm
before division is at least $p_i/P$. Otherwise
$abs(v dot v)>=norm(v)^2/2$, by resolving along the real
unit $u_i$. Thus $norm(v)<=C R^(-3/2)$, and the expression
in parentheses multiplying $p_i$ has norm at least
$1/2$. Indeed its bilinear pairing with $v$ is
$2 u_i dot v$, and $abs(u_i dot v)>=norm(v)/2$.
Again the norm before division is at least $p_i/P$.
This gives $R^(7/2)/P$ after division. These estimates
absorb the exterior terms, the scalar $lambda_i$ and the
perturbation error. This finishes exclusion of the boundary.

#pagebreak()
= Isolation before perturbation

Use the frame $h=1$ on the affine chart. For fixed $t$,
$lambda$ and $b$ in the prescribed ranges, consider a
coherent outer solution. In addition to being algebraic
in the radicals and $x$, the incidence is locally just
three holomorphic equations in $x$. The radicals are
nonzero and hence holomorphic on local sheets.

Every such solution is complex isolated. Otherwise
there is an irreducible algebraic curve through the
point on this incidence, including the equations of the
center radicals and all the ratios $z_(i j)$. For $t=0$
use (5) and $z_(i j)=1$. Take a compact normalization
and delete finitely many points so as to stay in the
affine incidence with the required nonvanishings.
It is connected. Starting at the given point, we have
strict outer inequalities and the near-one choices of
all the ratios. These conditions stay true. Indeed at
any first exit along a path the near-one choices are
still separated from the other choices, and equality
in a distance cutoff is impossible by the exclusion.

But the map to projective $[Z]$ extends to the compact
curve and is nonconstant, since there are only finitely
many radical choices over any fixed $x$. Its image
must meet the hyperplane $g_1=0$, since the complement
is affine. Approaching such a point in the punctured
curve contradicts $abs(g_1)>=tau_1$ in unit norm.

In particular the physical lifts are complex isolated
at $t=1,lambda_i=1,b=0$. Their local multiplicities
are those of the actual field with positive local
radicals, since all extra square roots are holomorphic
graphs there. Each finite collection persists with
these multiplicities in disjoint neighborhoods under
small perturbations, by conservation of the number
of zeros for a holomorphic system of three equations
in three variables. These neighborhoods can be chosen
strictly outer and coherent.

#pagebreak()
= Compactness at infinity

To control escape take the projective closure of
$
       x mapsto ([1:x:x dot x],[1:x])
                    in PP^4 times PP^3 .
$
It has dimension three and the complement of the
affine chart has dimension at most two. Use the second
coordinate as the line in (6), so the equation continues
even when $h=0,y=0$. Work in the finitely many standard
frames of the first coordinate, away from $g_i=0$ for
every $i$. A change of frame rescales the center radicals
by a common square root of the frame factor and leaves
the ratios $z_(i j)$ unchanged. With that choice all terms
in (6) rescale together.

For the algebraic incidence now allow arbitrary $t$ and
$b$, with $lambda_i!=0$. Use all choices of the radicals
with $r_i!=0$ and $z_(i j) != 0,-1$. In each frame, writing
$z^2=1+t alpha+t^2 beta$ for a ratio equation, use
$
            (z-1)/t=(alpha+t beta)/(z+1)
$
to remove the division by $t$ algebraically in (6).
At $t=0$ only $z=1$ is left. Thus the allowed incidence
there is exactly the one in (5) with the same perturbations.

Over each point at infinity and fixed $t,lambda$ there
are only finitely many choices of radicals. Then (6)
imposes three independent affine conditions on $b$ by
$lambda_1 r_1^(-3)!=0$. Hence the parameters admitting
a root at infinity lie in a proper algebraic subset,
by dimension and constructibility. This holds also with
$t$ fixed in advance. We need only this assertion on the
charts with the stated nonvanishings. The boundary
exclusion already handles approach to the deleted
loci from coherent outer branches.

#pagebreak()
= Transport of the count

On the affine chart the radical space before (6) is
smooth, locally a graph over $x$ and the parameters.
The same three free derivatives in $b$ give a smooth
incidence of dimension equal to the parameter dimension.
Outside a proper algebraic subset every solution is
simple in the spatial variables with radicals on their
local sheets, by Sard's theorem and constructibility
of the critical values. These fibers are finite. Again
this applies with $t$ fixed, including $0,1$.

Consequently there is a dense Zariski open set of
$(lambda,b)$ giving simple finite fibers with no roots
at infinity at both endpoints, and the same holds
for all but finitely many intermediate complex $t$.
Indeed for each such input the bad parameters on its
$t$-line form a constructible set. To ensure finiteness
also discard lines entirely contained in the proper
closed exceptional set from the joint parameter argument.
Intersect the resulting open set with all its images by
sign changes of $lambda$.

Take an input in this open set and within the size
limits of (6). Join $0$ to $1$ inside $abs(t)<=1$
avoiding the finitely many bad points. The number of
coherent outer affine lifts is constant along this path.
Simple branches persist locally. Conversely any sequence
of these lifts over parameters approaching a point of
the path has a convergent subsequence in the projective
closure with radicals in a local frame. Indeed all
squares in that frame stay bounded and away from zero
after passing to a converging subsequence in the base.
The ratio choices stay near one. The limit cannot be at
infinity, and is strictly outer by the exclusion. Thus
all nearby lifts are accounted for by the simple branches.
The same reasoning applies at $t=1$ under local variations
of $(lambda,b)$ through good inputs within the size limits.
No continuation of incoherent lifts is required.


#pagebreak()
= Degree and signs

At $t=0$ take $h=1$ and $l_i=1/r_i$. The radical equations
$
       l_i^2 ((x-c_i) dot (x-c_i))=1
$
have bidegree $(2,2)$ in $x,l$. Apply $(a,z) mapsto a x-z$
to (6). Each term from (5) yields
$
 lambda_i (s_i l_i^3 (x-c_i) +
   3 p_i l_i^5 e_i (x-c_i)-p_i l_i^3 u_i).
$
The perturbation has at most the same bidegree $(2,5)$.
By multiprojective Bézout as in #ann, the number of
simple solutions is bounded by
$
 H_m=[X^3 Y^m] (2X+2Y)^m (2X+5Y)^3
                         <=2^m (m+1)^(C_4).
$
By transport this bounds the good coherent outer count
at $t=1$ as well. Passing to the physical input as on
page eleven proves the first bound.

For the second, fix a cyclic ordering of the centers with
at most $C_5 m^(2/3)$ edges crossing each subset
$
                     {i: abs(g_i)<=w}, quad w>=0,
$
uniformly for all $Z$. Page four of #ann supplies this
ordering, adding a closing edge. Indeed the membership
tests are inequalities of degree at most four in three
real center coordinates. The low-crossing matching
argument there uses the resulting $O(k^3)$ bound on
membership patterns of any $k$ tests. Integrating the
crossing count against $d w \/ w$ between $R^(-3)$ and
the absolute upper bound for $abs(g_i)$ gives
$
 sum_(i arrow.r j) abs(log abs(g_i)-log abs(g_j))
                          <= C_6 m^(2/3) L                 quad (8)
$
on the coherent outer lifts.

#pagebreak()
= Averaging over whole clouds

For $m>=2$, write
$
       Y(r)=product_(i arrow.r j) frac(1+r_i/r_j,2) .
$
At any positive lift $Y(r)>=1$ by the arithmetic-geometric
mean inequality around the cycle. With independent
uniform signs $sigma_i$, the edge signs are uniform
conditioned on product one, including for $m=2$. Thus
$
  av_sigma abs(Y(sigma r))^2
     &<=2 product_(i arrow.r j) frac(1+abs(g_i/g_j),4) \
     &<=2^(1-m) exp(C_6 m^(2/3) L)
$
by (8). Changing $lambda_i$ to $sigma_i lambda_i$ in
(6) bijects the coherent outer lifts by $r_i mapsto
sigma_i r_i$, leaving the ratios $z_(i j)$ fixed. The
factor $lambda_1$ on the perturbation makes this true
even for the sign of the first cloud.

For good $(lambda,b)$ within the size limits put $T$
equal to the sum of $abs(Y)^2$ over the coherent outer
lifts at $t=1$. Local continuation gives continuity
and separate subharmonicity in the interior. The sign
average of $T$ in $lambda$ is bounded by
$
               H_m 2^(1-m) exp(C_6 m^(2/3) L).
$
Start at a good $(lambda^0,b)$ arbitrarily near the
physical input. Keep $b$ fixed and vary
$lambda_i=lambda_i^0 zeta_i$ over $1/m<=abs(zeta_i)<=m$.
All lie within the size limits. Any coordinate line
through a good input encounters only finitely many
exceptional values and the good set is sign invariant.
Consequently we can remove the sign averages one at a
time by pages eight and nine of #ann. The next page
recalls the comparison and the limit.

#pagebreak()
= Returning to physical inputs

Let $T_j$ denote the average over the first $j$ signs,
with the last $m-j$ entries fixed to $lambda_i^0$.
Given a uniform bound $K$ for $T_j$, hold the first
$j-1$ entries fixed at any allowed values giving a good
input with $zeta_j=1$. Vary just $w=zeta_j$, keeping
the averaging over those $j-1$ signs. The resulting
nonnegative function $f(w)$ has
$
                   (f(w)+f(-w))/2<=K
$
off finitely many punctures. In the closed right half
of the annulus compare the mean of $f(w)$ and
$f(overline(w))$ to
$
       K re (1+frac(2w,m+w)+frac(2,1+m w)).
$
On the imaginary axis the mean is at most $K$, and on
the two semicircles it is at most $2K$. These are lower
bounds there for the harmonic comparison function.
The subharmonic maximum principle applies after adding
small positive multiples of $log(abs(w-z)/(3m))$ to
the mean at the punctures $z$, including their reflections.
Indeed the mean is bounded above by $2K$ everywhere
it is defined. Let the multiples decrease to zero.

At $w=1$ this gives $T_(j-1)<=(1+4/(m+1))K$. Repeating
costs at most $exp(4)$. Hence $T(lambda^0,b)$ is bounded
by $exp(C m^(2/3) L)$, absorbing the polynomial factor.
As $(lambda^0,b)$ tends to the physical input through
good points, each selected physical lift contributes at
least its complex multiplicity in the limit by page
eleven and continuity of $Y$. This proves (3), with
$m=1$ already covered by the degree bound.


#pagebreak()
= The real interiors

Return to real $x$ and put $K(v)=v/norm(v)^3$.
The region $d_(i)(x)<tau_i$ lies in the ball about
$c_i$ of radius $C sqrt(tau_i)$, since for $norm(x)>=2$
the normalized distance is bounded below by a constant.
It contains the ball of radius $sqrt(tau_i)/2$. The
larger balls are disjoint by the center margins for
large $D$.

On the larger ball at $i$ the field of all other
clouds has $C^1$ norm at most $P$ in the notation
of page six. Indeed the other centers are separated
by at least $1/P$ from $c_i$, by their lifted column
condition, and the offsets are much smaller. Expand
$K$ and its first derivatives to first order in each
other cloud's offsets. The terms are controlled by
$s_j,P_j$ and the absolute second moment since derivatives
through order three there are bounded by $P$.

A singleton at its center excludes a root in this
ball by $abs(s_i)>=exp(-L)$. For a pair use local
coordinates $y=x-c_i$ with sites $0,delta u$, charges
$s-q,q$, $s=s_i$, $norm(u)=1$, $delta>0$. Then
$p_i=abs(q) delta$. Its field is
$
         s K(y)+q(K(y-delta u)-K(y)).                         quad (9)
$
Here $u$ is the displacement direction and may be
opposite to $u_i$. For real nonzero $v,w$ and
$a=max(norm(v),norm(w))$ we have
$
 norm(K(v)-K(w))>=c frac(norm(v-w),a)
                       max(norm(v)^(-2),norm(w)^(-2)).        quad (10)
$
Indeed for a length ratio above two use the difference
of inverse squares. For comparable lengths split both
squared distances into the squared difference of lengths
and the product of lengths times the squared distance
of unit directions. Apply the mean value theorem to the
inverse squares in the first part.

#pagebreak()
= Which pairs can contribute

For an active pair and $norm(y)<=C R^(-3/2)$, the
second term in (9) is at least
$
    frac(c p_i,norm(y)+delta)
                  max(norm(y)^(-2),norm(y-delta u)^(-2))
$
in norm. Since $p_i>R^(-1)$ its prefactor is large
compared with $abs(s)<=1$, and the whole bound is
large compared with $P$. There are no interior roots.

For an inactive pair $abs(s)>=exp(-L)$. Put
$
 r=max(delta,p_i/abs(s))<=P R^(-1).
$
If $C_7 r<=norm(y)<=C R^(-1/4)$, for a sufficiently large
absolute $C_7$, the norm of the second term in (9) is
at most
$
    C p_i norm(y)^(-3)<=abs(s) norm(y)^(-2)/2
$
by differentiation, and the remaining half of the
first term dominates the exterior field. The ball of
radius $C_7 r$ is entirely in the interior.

Put $y=r z$ and multiply the total field by $r^2/s$.
On the fixed ball $norm(z)<=C_7$ this gives
$
 G_(beta)(z)+E(z), quad
 G_(beta)(z)=(1-beta) K(z)+beta K(z-h u), \
 beta=q/s in RR without {0,1}, quad
 h=delta/r=min(1,1/abs(beta)), quad
 norm(E)_(C^1)<=P r^2 .
$
We show on the next two pages that for all these
$beta$ there is exactly one root on this ball, regular
and in its interior, for sufficiently small absolute
$C^1$ perturbations. The scale bound on $r$ therefore
suffices even for extreme charge ratios.

#pagebreak()
= A uniform two-site argument

Increase $C_7$ by a fixed factor if necessary. First
consider $E=0$. A zero lies on the axis since the
coefficients of both vectors are nonzero. For like
signs it lies strictly between the sites, for opposite
signs beyond the site of smaller charge magnitude.
In each case the ratio of distances equals the ratio
of square roots of absolute charges, giving one point.
It is regular. In each transverse direction the
derivative has eigenvalue
$
       A=(1-beta) norm(z)^(-3)+beta norm(z-h u)^(-3),
$
which cannot vanish there since $G_(beta)(z)=
A z-beta h u norm(z-h u)^(-3)$. The axial eigenvalue
is $-2A$. The root stays within $C_7/2$ by the same
large-distance estimate as on page eighteen, taking
into account $abs(beta) h<=1$.

To obtain uniformity argue by contradiction along
a sequence of perturbations tending to zero in $C^1$.
Rotate $u$ to a fixed vector and pass to a limit of
$beta$ in the extended real line. For a finite limit
other than zero or one, roots cannot approach either
pole by dominance there. The fields converge in $C^1$
off the limiting poles on compact sets. Thus every
root lies near the unique limiting root and this root
persists uniquely and regularly.

Here and below this stability follows by taking a
small closed ball about a simple limiting zero with
derivative matrix $J$ there. For the perturbed field
$H$ the map $z mapsto z-J^(-1) H(z)$ is a strict
contraction of the ball into itself by $C^1$ convergence,
and all derivatives of $H$ there are invertible. One
can use the same argument after a further change of
scale at a weak pole.

#pagebreak()
= Weak poles and large opposite charges

If $beta$ tends to zero or one, the strong pole has
charge tending to one and the separation tends to
one. Roots cannot approach the strong pole. Everywhere
else away from the weak pole the limiting single field
has no zeros. Thus any roots approach the weak pole
$z_0$, whose signed charge we denote by $a$. Write
$
                     z=z_0+sqrt(abs(a)) v .
$
The weak term is now $sign(a) K(v)$. Pass to a fixed
sign. The other term plus the perturbation tends to
a nonzero constant vector, uniformly in value along
any sequence approaching the weak pole and in $C^1$
on fixed compact sets in $v$. Thus at roots $norm(v)$
is bounded above and below. The new limit has exactly
one simple root since $K$ is a diffeomorphism off zero.
This again gives existence, uniqueness and regularity.

Finally let $beta$ tend to either infinity and put
$sigma=sign(beta)$. Then $h=1/abs(beta)$. A root cannot
have $z -> 0$, since (10) gives
$
 abs(beta) norm(K(z-h u)-K(z))
           >= frac(c norm(z)^(-2),norm(z)+h),
$
which would dominate both $K(z)$ and the perturbation.
Away from zero on compact sets the limit in $C^1$ is
$
 K(z)-sigma D K(z) u
       =frac((1+3sigma (u dot z)/norm(z)^2)z-sigma u,norm(z)^3).
$
A zero lies on the axis and is exactly $z=-2sigma u$.
Its transverse eigenvalues are $-1/(2 norm(z)^3)$ and
its axial eigenvalue is minus twice this value, by
differentiation. This gives the same stability and
exhausts the limits. The contradiction proves the uniform
claim and completes the pair count.


#pagebreak()
= A stress test with parallel displacements

Take $t_i=i/m$ for $1<=i<=m$, and put
$
      c_i=(t_i,t_i^2,t_i^3)/2, quad u=(1,0,0).
$
The center columns pass the tests of page two for
$L=C_8 log(2m)$ with an absolute $C_8$, by Vandermonde
minors on the first four rows, adjoining the last row
when infinity is present. Use direction $u$ for every
dipole. No chord is parallel or perpendicular to $u$,
which proves nonvanishing in the first and third
tests of (1). For the second, the ratio of third to
second coordinate in $b_(i j)$ is
$
            t_j+ t_i^2/(t_i+t_j).
$
This is strictly increasing in $t_j>0$. Thus no difference
in that test is parallel to $u$. All entries involved are
rational of polynomially bounded height, so the same
choice of $L$, increasing $C_8$ initially, works for (1).

Give center $i$ a second site at $c_i+delta_i u$, where
$0<delta_i<=exp(-B L)$ can be arbitrarily small and
independently chosen. For $p_i>0$ assign the charges
$s_i-p_i/delta_i, p_i/delta_i$ in this order. We can take
$s_i=0,p_i=1$ at every center. Alternatively take such
pairs together with pairs having $s_i=1$ and
$
             R^(-1)/2 <= p_i <=2 R^(-1).
$
The absolute second moment is $p_i delta_i$. Condition
(2) holds, and the count is at most $exp(O(m^(2/3) log(2m)))$,
even when the displacements differ by arbitrarily large
factors. The second group can approach either side of the
activity threshold with no uniform clearance. An annulus
estimate requiring inverse polynomial separation of the
individual sites can fail at every label here.

#pagebreak()
= What is left inside a larger cloud

The outer proof has no bound on how many sites are
assigned to one center. It uses just (2) and the
normalized data on page two. The coherence condition
for complex lifts does real work in the proof. Changing
the sign of only one member of a pair of large opposite
charges, for example, can replace an exactly vanishing
net charge by an arbitrarily large one. Every physical
outer solution has the required coherence automatically.

In contrast, a single interior can carry the entire
unrestricted maximum for its number of sites. Indeed,
for any $k>=2$ take a regular maximizer of the isolated
count on $k$ sites with nonzero total charge, as in #bt.
Divide all strengths by that total and scale the sites
about zero by a sufficiently small positive factor.
Use one center at zero, with $L$ fixed and large enough.
The net charge is one. The dipole tends to zero and (2)
holds eventually. Every original zero scales with the
sites and lies in the inactive interior for small enough
scale. This proves the assertion with no added sites.
With other fixed separated singleton centers of charge
one in general position, choose $L$ first for all the
centers. The same group of roots persists by regularity
since in the scaled coordinates the other fields tend
to zero in $C^1$ on compact sets after multiplying by
the square of the scale.

Thus the reduction in signs for the full count on
pairs uses both the outer comparison and a separate
local fact. For unbounded cloud sizes the same local
conclusion would require new information about general
arrays. Even for pairs, the smallness assumption depends
on center and direction margins. We have no unconditional
improvement in the exponential base for unrestricted
arrays.
