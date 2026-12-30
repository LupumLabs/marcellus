#set document(title: "Dispersion from positive harmonic moments on many scales")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.5pt, lang: "en")
#set par(leading: 0.73em, spacing: 0.98em)
#show heading: set text(fill: rgb("#18494a"))
#let df = link("maxwell-diffuse.typ")[averaged denominators]
#let pp = link("maxwell-positive-packing.typ")[positive packing argument]
#let re = math.op("Re")
#let ii = math.upright("i")
#let card = math.op("card")

= Dispersion from positive moments

Take positive masses at real points of
three-space. Suppose each fixed harmonic
moment of positive even degree is small
compared to the absolute radial moment of
that degree. Must the support be spread out?
We give a form of dispersion useful for
choosing the weights in #df.

For a Coulomb potential at a point $x$, the
positions and masses of interest are
$
 a_i=frac(p_i-x,r_i^2), quad m_i=frac(q_i,r_i),
               quad r_i=norm(p_i-x).
$
These are the variables of the #pp before
normalization. Small moments arise from small
derivatives at $x$. We permit arbitrary ratios
of the positive strengths $q_i$.

The conclusion concerns approximate circles
and lines, at scales which can vary with the
test. We may choose new probability weights
giving little mass to each test while limiting
the cost of using any one very small charge.
This still works if for higher moments the
mass is carried by points escaping to infinity.

There are two obstructions to check. A single
scale may keep carrying mass through arbitrarily
high orders. Or the relevant scale may change
again and again. For the former we use uniqueness
of a Newton potential, including a step to
control unbounded lines. For the latter we
use a Wronskian on a complex conic and count
intervals of orders. This is a paper proof.

#pagebreak()
= The estimate

Let $n$ tend to infinity, also allowing a
subsequence. Put $ell=log(n+2)$. Use at most
$n$ nonzero points $a_i in RR^3$, with
$
 R_i=norm(a_i) in [1/2,n^A], quad
    0<q_i<=1, quad max_i q_i=1, quad
                         m_i=q_i R_i
$
for fixed $A>=1$. A repeated point is allowed.
Use the bilinear dot product and Hermitian norms.
For each fixed sufficiently large even $d$ suppose
$
  M_d=sum_i m_i (R_i)^d, quad
  frac(1,M_d) sum_i m_i (v dot a_i)^d -> 0
                   quad (v in CC^3, v dot v=0).              quad (1)
$
The lower cutoff on $d$ is fixed. The test
polynomials in (1) are harmonic.

On real $a$ use the forms
$
   Q(a)=s-2 b dot a+c norm(a)^2, \
     (s,b,c) in CC^5, quad b dot b=s c, quad norm((s,b,c))=1.
$
Set $D_i=-log q_i$ and $B_i=1+D_i/ell$.

*Theorem.* There are probability weights $w_i$
such that
$
 max_i B_i w_i ->0, quad
 sup_Q sum_(i: abs(Q(a_i))<=n^(-epsilon)) w_i ->0              quad (2)
$
for every fixed $epsilon>0$. Both conclusions
use the same choice of weights. We do not
assume a lower bound for any spacing or the
smallest $q_i$. The polynomial bound on $R_i$
matters in the first conclusion.

#pagebreak()
= What failure would imply

It suffices to obtain both quantities in (2)
at most $epsilon$ eventually for each fixed
$0<epsilon<1$. One can then take $epsilon$
tending to zero sufficiently slowly.

Suppose this fails along a subsequence.
For each $n$ take rows on the labels of the
following kinds,
$
        bold(1)_(abs(Q(a_i))<=n^(-epsilon)), quad
                     B_j bold(1)_(i=j).
$
Only finitely many distinct rows occur.
By finite minimax a probability mixture
of them exceeds $epsilon$ at every label.
If $p_i$ is the probability of the individual
test at $i$, set
$
       E={i:p_i B_i>=epsilon/2}, quad
                     sum_(i in E) frac(1,B_i)<=2/epsilon .    quad (3)
$
Every remaining label is covered by a random
form test with probability at least $epsilon/2$,
using the conditional distribution on form
tests. If there is no remaining label, use
no forms.

In fact there is a *bounded* list of forms,
of length depending only on $epsilon$,
covering all the remaining labels. We
include the sampling proof next. Thus we
will have to rule out
$
    {a_i:i in.not E} subset.eq
             union_(j=1)^p {a:abs(Q_j (a))<=n^(-epsilon)} .   quad (4)
$
After passage to a subsequence take $p$ fixed.
The forms can vary throughout the sequence.
The labels in $E$ can be anywhere.

#pagebreak()
= A bounded cover

With the form distribution just obtained,
take two independent samples of size $m$.
If some required label is missed by the first,
choose the first such label. Conditionally
the second sample covers it at least
$epsilon m/4$ times with probability at least
$1/2$ for large $m$, by the binomial variance
bound.

One may instead draw $2m$ forms and choose
a uniform half to be the first sample. For
each realized list there are only $O(m^C)$
possible patterns of which forms cover a
given point in $RR^3$. Indeed the squared
modulus tests are polynomial inequalities
of degree at most four in three real variables.
Use the monomials through degree four and
the fixed dimensional hyperplane arrangement
bound, counting faces as well as open cells.

For a pattern with at least $epsilon m/4$
hits the probability that all are in the
second sample is at most $2^(-epsilon m/4)$.
Thus the probability that the first sample
misses a label is at most
$O(m^C) 2^(-epsilon m/4)$, less than one for
large enough fixed $m$. This proves (4).

== Passage to scales

In the rest of the proof a scale is a positive number
$R=R(n)$ depending on the array. Call two
scales equivalent if their ratio is bounded
above and below by positive constants.
We use subsequences on which all ratios under
consideration have limits in $[0,infinity]$.

#pagebreak()
= Which exceptional labels matter?

Order $E$ by increasing $B_i$, breaking
ties in any way. Refer to its labels by their
rank $h$, using $B_h=infinity$ at a missing
rank. Pass to a diagonal subsequence with
$B_h->b_h$ for each fixed $h$, allowing
infinity. By (3),
$
            sum_(h:b_h<infinity) frac(1,b_h)<=2/epsilon .
$
Consequently
$
         card{h:b_h<=K}=o(K) quad (K->infinity).               quad (5)
$
Indeed after removing a finite initial segment
the remaining count is at most $K$ times an
arbitrarily small tail of the sum.

For every fixed order $d$, $M_d>=2^(-d-1)$
by a label with $q_i=1$. Labels with
$B_i>2 A(d+2)+3$ have total contribution
$o(1)$ to $M_d$, since there are at most $n$
and $R_i<=n^A$. Thus up to a negligible
fraction the only exceptional labels needed
for order $d$ are in the *fixed finite* list
$
             cal(E)_d={h:b_h<=2 A(d+2)+4} .                  quad (6)
$
Indeed (3) bounds the rank of any label below
the preceding cutoff uniformly in $n$.

Take as scales the radii at all ranks with
$b_h<infinity$, the constant one, and a
finite list from the forms that we give next.
They are all eventually defined, which
suffices for our subsequences.

#pagebreak()
= What the forms can see

For each $Q_j$ with coefficients $s,b,c$
include the two scales
$
       max(1,abs(s)/norm(b)), quad max(1,norm(b)/abs(c)),
$
using one for an undefined ratio. Make zero
and nonzero status constant along the
subsequence, and for $b!=0$ take a limit of
$b/norm(b)$.

Suppose points $a$ passing this test have
radii $R'=norm(a)$ whose ratios to every
form scale and to one tend to zero or infinity.
Then $R'->infinity$. On dividing the equation
by
$
                 max(abs(s),norm(b) R',abs(c)(R')^2)
$
the constant and quadratic terms must both
tend to zero. In fact the divisor is bounded
below. If $b=0$, nullity allows just one of
the other terms and the test is impossible.
Otherwise $abs(s c)<=norm(b)^2$, so the
middle size is at least the geometric mean
of the others. Away from the listed scales
there is only one largest term up to ratios
tending to zero. Only the middle one can
give small values.

It follows that the limiting unit vector
$b_0$ from $b$ satisfies $b_0 dot b_0=0$,
and any limiting direction $u$ of the points
satisfies $b_0 dot u=0$. The real and imaginary
parts of $b_0$ are orthogonal and of equal
nonzero length. This leaves just one real
line of directions per such test. Use $cal(D)$
for the finite list of unoriented lines so
obtained, keeping each only once.

#pagebreak()
= At one of the scales

At any listed scale $R$, bounded below by
$1/2$, write $a=R y$. Divide $Q_j (R y)$
by the largest coefficient size as on the
last page, with $R$ for $R'$. This retains
the null relation. Take limits of the normalized
coefficients for all these choices. The
limiting form is nonzero. On every compact
annulus in $y$, limit points from the test
are in the real zeros of this form.

This zero set is empty, a point, a circle
or a line. Indeed if the quadratic coefficient
is nonzero, divide by it to obtain
$
                 (y-h-ii v) dot (y-h-ii v)
$
with $h,v$ real. Thus $norm(y-h)=norm(v)$
and $v dot (y-h)=0$. With no quadratic term,
use the two independent linear parts on
page six or the nonzero constant. At a scale
inequivalent to all form scales and to one,
the limit points away from zero lie just
on the lines through zero of $cal(D)$.

Use simultaneous subsequences also for
directions at all ranks of finite $b_h$ and
for the following fractions, for every listed
$R$, integer $j>=2$ and positive even $d$,
$
      frac(1,M_d) sum_(R/j<=R_i<=j R) m_i R_i^d, quad
                        frac(m_h R_h^d,M_d) .                quad (7)
$
For the second expression use all ranks
of finite $b_h$. In particular we can say
a scale carries order $d$ if the first
fraction has positive limit for some $j$.
This is invariant under equivalence.

#pagebreak()
= Accounting for every order

For each sufficiently large even $d$, either

+ a form scale or the scale one carries $d$, or
+ some exceptional rank in (6) has positive
  limiting fraction in (7).

Suppose neither holds. The probability measure
with masses $m_i R_i^d/M_d$ then concentrates
in direction on the finite set of lines
$cal(D)$. Indeed the exceptional fraction
tends to zero. Off any neighborhood of the
lines, the tested points must have radii
within some bounded factor of one of the
finitely many form scales or one. Otherwise
take a sequence with unbounded factors
simultaneously, then a subsequence as on
page six. This also handles $cal(D)$ empty.

For each line choose a unit direction $u$
and a real unit vector $e_u$ perpendicular
to it such that
$
   v_u=u+ii e_u, quad abs(v_u dot u')<1
$
at the directions of all the other lines.
This avoids only finitely many choices of
$e_u$. These vectors are null and
$abs(v_u dot y)<=norm(y)$ for real $y$. Thus
for every sufficiently large even $d$ the
harmonic polynomial
$
                   P_d (y)=re sum_u (v_u dot y)^d
$
is at least $1/2$ at all the chosen directions
and their negatives. Concentration there
contradicts (1) for each such $d$. This proves
the assertion.

We next rule out any *one* listed scale
carrying infinitely many even orders.

#pagebreak()
= A limit at a recurring scale

Suppose $R$ is such a scale. Take a carried
even order $d_0$ above the cutoff of (1).
At $y_i=a_i/R$ form the probability measure
$
           nu_n=sum_i frac(m_i R_i^(d_0),M_(d_0)) delta_(y_i) .
$
For every fixed even $d>d_0$ it has bounded
moment of order $d-d_0$. Indeed if $d$ is
carried then
$
   integral norm(y)^(d-d_0) dif nu_n
            =frac(M_d,M_(d_0) R^(d-d_0))<=C_d                quad (8)
$
by (7) and comparison on the indicated annulus.
For any other fixed order use a larger
carried order.

Pass to a weak limit $nu$ by tightness.
This probability has positive mass off zero
by the fixed closed annulus for $d_0$.
Use (8) at a higher order for uniform
integrability. The positive measure
$
                   dif mu=norm(y)^(-d_0) dif nu
                         quad "off zero"
$
satisfies, for every even $d>d_0$,
$
     integral (v dot y)^d dif mu(y)=0 quad (v dot v=0).       quad (9)
$
Indeed the integrand against $nu$ extends
continuously by zero, and (1) applies with
the bounded multiplier (8). All its absolute
radial moments from $d_0$ on are finite.

There is no difficulty with an atom of
$nu$ at zero. Replace $mu$ by the mean
with its reflection, retaining (9) and
positive mass away from zero.

#pagebreak()
= Support of the limit

The support of $mu$ off zero lies in a
finite union of points, circles and lines.
For the tests this follows on each compact
annulus by page seven, including the reflected
sets. For the exceptional labels, (6) at
$d_0$ leaves only finitely many points,
since we took limits of directions and of
the ratios to $R$.

Here is why (9) rules out this support.
We first prove boundedness of the support.
Only the affine lines could cause a problem.
We may assume there is at least one such
line. Use the polynomial $P_d$ on page eight,
now for the directions of the lines of this
support, retaining only distinct directions
up to sign.

For some fixed $C$ and all sufficiently large
even $d$,
$
             P_d (y)>=norm(y)^d/4
              quad "on the support for" quad norm(y)>=C d .
$
Indeed the normalized direction on any
one line is within $C'/norm(y)$ of its
chosen direction or the negative. On the
unit ball the Lipschitz constant of $P_d$
is at most the number of terms times $d$.
All the compact parts are inside that radius.
Apply (9) to $P_d$ and bound the integral
inside by the absolute moments there. Thus
$
                integral norm(y)^d dif mu(y)<=(C'')^d d^d .  quad (10)
$
This uses finiteness at $d_0$ and
$abs(P_d (y))<=C' norm(y)^d$. By the
exponential series and the factorial bound,
(10) gives a finite exponential moment
outside the unit ball, for some positive
exponent. Use the series of the hyperbolic
cosine to need only even orders.

#pagebreak()
= Exponentials on the lines

Split off a bounded part, retaining on each
of the distinct affine lines just its tails
outside one large ball. Choose the ball to
contain all pairwise intersection points.
Use a preferred unit vector $u$ per parallel
class. Write the tails on a given line as
$
                       y=b_j+t u, quad b_j dot u=0,
$
and denote the corresponding measure in
$t$ by $mu_j$. The tail measures are finite.
Index them over all classes. Let
$
                  M_j (z)=integral exp(z t) dif mu_j (t).
$
By (10) these are holomorphic in a strip
about the imaginary axis.

Let $r$ be the common radius in the sense
of the supremum of $s$ with all the moments
$integral exp(s abs(t)) dif mu_j$ finite.
Then $r>0$. For unit $e$ perpendicular to
one of the directions $u$, use $v=u+ii e$.
For real $abs(z)<r$ we have
$
       sum_j integral exp(z v dot y) dif mu_j = B_v (z),
                    quad abs(B_v (z))<=C exp(C abs(z)).       quad (11)
$
In the sum, use each line's own parametrization.

Indeed sum the power series near zero using
(9) and the reflected measure. Subtract the
Taylor terms through $d_0$ from the exponential
before integrating. The result integrates
to zero since the higher odd terms vanish
as well. On the bounded part this remainder
integrates to an entire function with the
displayed bound, by the moment at $d_0$.
The subtractions on the tails cost just
polynomials. All bounds are uniform in $e$.
Continue along $(-r,r)$, where all the terms
are holomorphic in a neighborhood.

#pagebreak()
= Separating parallel lines

For a fixed class with direction $u$ its part
on the left of (11) is
$
             sum_(j " in class") exp(ii z e dot b_j) M_j (z).
$
At any real $z!=0$ the functions of $e$
appearing as multipliers are linearly
independent on the unit circle in the plane.
To see this write
$
             e=((w+1/w)/2,(w-1/w)/(2 ii))
$
in an orthonormal basis. For $abs(w)=1$
these are precisely the unit vectors.
A relation would thus hold on $CC without {0}$
among exponentials of $a_j w+c_j/w$, by
analyticity. The $a_j$ are all distinct
since the $b_j$ are distinct and real.
On a ray to infinity with all real growth
rates distinct the fastest nonzero term
cannot cancel.

Suppose $r<infinity$. At $z=r$ choose as
many directions $e$ as lines in the class
with invertible evaluation matrix by this
independence. All terms from other classes
in (11) are holomorphic near $r$, since
$abs(u dot u')<1$ and
$abs(re(z v dot u'))<r$ there. Thus we
can solve for each $M_j$ holomorphically
across $r$. The same works at $-r$ for
every class.

This is impossible for finite $r$.
We give details next, followed by a growth
bound on the whole real axis.

#pagebreak()
= Growth on the real axis

In the continuation just obtained, at $r$
subtract the integral on $t<0$, already
analytic near $r$. At a real point $s<r$
sufficiently close to $r$, the Taylor disk
for the remaining positive tail extends
beyond $r$. The coefficients are the integrals
of $exp(s t)t^k/k!$ on $t>=0$. They are
nonnegative. At some real $s'>r$ in the disk,
monotone convergence gives a finite integral
of $exp(s' t)$ there. Apply the same argument
with $-t$ and take the minimum improvement
over the finitely many tails. This contradicts
the choice of $r$, so $r=infinity$.

For real $z$ of large modulus the multipliers
on page twelve have Gram matrix on the circle
tending to the identity, for normalized arc
length. Indeed every off-diagonal entry
integrates $exp(ii z e dot b)$ with $b!=0$.
Remove arbitrarily small arcs about the
two stationary points and integrate by parts
on the rest.

Set $M(s)=1+max_j integral exp(s abs(t)) dif mu_j$
for $s>=0$. Choose $0<theta<1$ bounding
$abs(u dot u')$ across distinct classes.
The other classes in (11) have absolute
contribution at most $C exp(C s) M(theta s)$
at $z=plus.minus s$. The Gram bound for the
chosen class gives the same bound for
each $M_j (plus.minus s)$ there. Since
$exp(s abs(t))<=exp(s t)+exp(-s t)$,
$
                  M(s)<=C exp(C s) M(theta s)
$
for large $s$. Iteration yields $M(s)<=C' exp(C' s)$.
Positivity gives bounded support on every line.

#pagebreak()
= Uniqueness for the bounded part

Now $mu$ has bounded support. For $x!=0$
subtract from $1/norm(x-y)$ its Taylor
polynomial in $y$ at zero through degree
$d_0$. Integrate this difference against
$mu(y)$ to get a function $U(x)$, interpreted
locally in $L^1$ away from zero.

Indeed on each compact set of such $x$ the
contribution from sufficiently small $y$
is smooth by Taylor's theorem and integrability
of $norm(y)^(d_0)$. Elsewhere use local
integrability of the Newton kernel and
finiteness of the remaining measure. The
subtractions are harmonic in $x$ off zero.
Thus in distributions off zero
$
                            Delta U=-4pi mu .
$
The function is harmonic off the closed
support and zero point, and vanishes for
sufficiently large $norm(x)$ by (9).

For the last assertion the homogeneous
terms in $y$ of each positive degree $d$
are multiples of the averages of
$((u+ii e) dot y)^d$ with $u=x/norm(x)$
and $e$ perpendicular to $u$ as on page
eleven. Indeed the average polynomial is
harmonic and invariant under rotations fixing
$u$, and equals one at $u$. Such homogeneous
harmonics have dimension one by the Laplace
recurrence on powers of $u dot y$ and
$norm(y-(u dot y)u)^2$. The Taylor series
after subtraction is absolutely integrable
termwise for $x$ sufficiently far away,
by bounded support and the $d_0$ moment.

#pagebreak()
= Leaving the recurring case

A finite union of circles, lines and points
in three dimensions has measure zero and
connected complement. For example join two
outside points by two straight segments.
For each endpoint the bad intermediate points
are contained in the cones over that union,
of measure zero. Hence by unique continuation
$U$ vanishes off the union including the
origin. Its local $L^1$ class away from zero
is zero. Applying the distributional identity
on page fourteen contradicts positive mass
of $mu$ off zero.

This proves that no listed scale carries
infinitely many even orders. In particular
beyond a fixed even order *all* form scales
and the scale one have zero limiting fractions
in (7), for every fixed annulus factor $j$.

== The orders that remain

For every sufficiently large integer $k$ some
exceptional rank $h$ now has positive limit
$
                   lim frac(m_h R_h^(2k),M_(2k))>0             quad (12)
$
by page eight. For any fixed $h$ these
integers form an interval, possibly empty.
Indeed the logarithm of the fraction is
concave in $k$ by Hölder's inequality,
so positivity of the limit at two integers
implies it between them.

Group these ranks by equivalent radii. Two
ranks giving (12) at the same $k$ need not
have equivalent radii. This is why we count
intervals *within* each class before adding
the estimates. We next bound the number of
orders accounted for by one class.

#pagebreak()
= One class up to a cutoff

Fix a sufficiently large integer $k_0$,
independent of the cutoff $K>=k_0$. For
$k_0<=k<=K$ all ranks in (12) belong to
$cal(E)_(2K)$ by (6). Group that finite
list by equivalent radii. For a class
accounting for at least one order let
$
    a=min k, quad b=max k
$
over the orders it accounts for, and let
$r$ be the size of the class within the list.
We prove
$
                     b-a+1<=C (r+1),                         quad (13)
$
where $C$ is independent of $K$ and the class.
In particular we can suppose $b>=a+2$.

Take as $R$ the radius of a rank giving
(12) at $a$. The same rank has positive
limiting fraction at $b$. Indeed at $b$
compare with a rank of the class giving
(12) there. The ratio of the two terms
at $a$ is bounded below in favor of the
first, and passing to $b$ changes this ratio
by a factor bounded above and below for
these fixed orders. Thus (12) holds for
the first rank throughout $[a,b]$.

Rescale by $R$ and take the probability
measures of page nine with $d_0=2a$.
The moment of order $2b-2a$ is bounded,
as in (8). Take any weak limit $nu$, with
positive mass away from zero by the first
rank. Define $mu$ as on page nine, here
without reflection.

#pagebreak()
= A finite interval of moment identities

By the same argument using (8) we have
$
      integral (v dot y)^(2k) dif mu(y)=0
                   quad (a<k<b, v dot v=0).                  quad (14)
$
The strict upper inequality gives uniform
integrability from the one higher moment
bound. The lower one removes the origin.

The support off zero now lies on the lines
of $cal(D)$ through zero and at most $r$
additional points. Indeed $R$ cannot be
equivalent to a form scale or one, by the
choice of $k_0$ on page fifteen. Thus page
seven applies with just these lines. Of
the exceptional labels only the finite list
in (6) at $2K$ matters at order $2a$, and
only its members of this class can give mass
on compact annuli.

Write $u_1,...,u_p$ for the distinct directions
of $cal(D)$ up to sign, using $p$ now for
their number. Combine coincident or opposite
additional points off these lines, retaining
$y_1,...,y_s$ with their positive masses
$w_1,...,w_s$, $s<=r$. If $s=0$, the
polynomial $P_(2k)$ from page eight gives
a contradiction in (14) since the measure
has positive mass off zero. Here take $k_0$
large enough for those polynomials. With
no directions and no additional points
there is already a contradiction.

We thus have for each $a<k<b$ and every
null $v$ a relation
$
 sum_(j=1)^s w_j (v dot y_j)^(2k)
             +sum_(l=1)^p c_(l k) (v dot u_l)^(2k)=0 .       quad (15)
$
The coefficients $c_(l k)$ are the radial
moments on the lines and may depend on $k$.

#pagebreak()
= Eliminating the lines

Use
$
 v(t)=(1-t^2,ii (1+t^2),2t), quad
   L_l (t)=v(t) dot u_l, quad A_j (t)=v(t) dot y_j .
$
The vector is null. Nonparallel real vectors
give nonproportional polynomials, since the
three coordinates of $v(t)$ are linearly
independent. Apply the Wronskian with the
first $p$ columns $L_l^(2k)$ and the last
column (15), using derivatives of orders
zero through $p$. The lines disappear by
repeated columns.

At any fixed $t$ avoiding the zeros, the
$m$th derivative of $B(t)^(2k)$ divided by
$B(t)^(2k)$ is polynomial in $k$ of degree
at most $m$, with leading coefficient at
degree $m$ given by $(2B'(t)/B(t))^m$.
Use the product rule inductively. Thus after
dividing by $product_l L_l (t)^(2k)$ we get
$
            sum_(j=1)^s w_j (A_j (t)^2)^k P_j (k)=0,          quad (16)
$
where $P_j$ has degree at most $D=p(p+1)/2$.
At degree $D$ its coefficient is a Vandermonde
determinant on twice the logarithmic derivatives
of $L_1,...,L_p,A_j$ at $t$.

Choose $t$ making every such determinant
nonzero and all $A_j (t)^2$ distinct and
nonzero. This excludes only finitely many
values, by nonproportionality within each
determinant and removal of opposite or equal
points. For $p=0$ take $P_j=1$.

#pagebreak()
= Closing the count

For distinct nonzero $z_j$ a sum
$
                         sum_j z_j^k Q_j (k)
$
with polynomials of degree at most $D$,
at least one nonzero, cannot vanish at
$s(D+1)$ consecutive integers, where $s$
is the number of terms. To see this let
$T$ be the forward shift. For a nonzero
term $j$ apply
$
                 product_(l!=j) (T-z_l)^(D+1) .
$
This annihilates the other terms and
leaves $z_j^k$ times a nonzero polynomial
of degree at most $D$, since the leading
coefficient is multiplied by a nonzero
number. The assumed interval would still
leave $D+1$ consecutive zeros, impossible.

Consequently (16) gives $b-a-1<s(D+1)$.
Together with the shorter intervals this
proves (13) with a constant depending only
on the number of test directions.

Sum (13) over the classes accounting for
orders. By (5) and (6) the total of their
sizes and their number are both $o(K)$
as $K$ tends to infinity. They cannot
account for every $k_0<=k<=K$, as required
on page fifteen. This contradiction proves
(2).

The argument gives no rate in (2). In
particular the order cutoff, the number
of tests in (4) and the constants implicit
in fixed-order moment comparisons have
not been optimized. Positivity was used
both for compactness at the recurring scale
and for detecting the mass on the remaining
directions.
