#set document(title: "A linear precision estimate independent of the geometry")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let ar = link("maxwell-arithmetic.typ")[the arithmetic argument]
#let cp = link("maxwell-complex-planes.typ")[the complex plane estimates]
#let sr = link("maxwell-square-root.typ")[the square-root argument]
#let cd = link("maxwell-conditioning.typ")[the conditioning estimate]
#let hp = link("maxwell-harmonic-packing.typ")[the harmonic packing argument]
#let ii = math.upright("i")
#let grad = math.nabla
#let av = math.bb("E")
#let pp = math.cal("P")
#let vv = math.cal("V")
#let oo = math.cal("O")
#let zz = math.cal("Z")

= A linear precision estimate without margins

Let $p_1,...,p_n$ be distinct sites in $RR^3$, $n>=1$, with
real strengths $q_i$ of either sign, at least one nonzero.
On the complement of *all* the sites put
$
 d_i=norm(x-p_i), quad d=min_i d_i, \
 F(x)=sum_i q_i frac(x-p_i,d_i^3), quad
 S(x)=sum_i frac(abs(q_i),d_i^3), quad
 f=frac(norm(F),d S).
$
Let $m(tau)$ count the connected components of the open set
${f<tau}$ containing a zero of $F$. A component is counted
once, whether it contains one point of the zero set, several,
or even a curve.

*Theorem.* For $0<tau<=1$,
$
         m(tau)<=C n^C (1+log(1/tau)).                     quad (1)
$
The constants are absolute. In particular there is no
restriction on the dynamic range of the positions or
strengths, the total charge or the regularity of the zeros.

The appendix proves the same bound even for components
meeting ${f<=tau/16}$.

Two consequences are
+ The same upper bound for zeros admitting disjoint
  open neighborhoods on whose relative boundaries
  $f>=tau$.
+ At most $C n^C (1+log(1/kappa))$ zeros with
  $sigma_"min" (D F)>=kappa S$, $0<kappa<=1$.
  Use $tau=kappa^2/2048$ as on the last page of
  #cd, which also works with inactive sites.

This paper proof removes the geometry and strength factors
in equation (2) of #sr. Separating all the isolated zeros
by a threshold of polynomial logarithm is a different
problem. Even two regular zeros can belong to one
component at a prescribed threshold.

#pagebreak()
= Arithmetic consequence and plan

Suppose all the coordinates and strengths belong to a
number field of degree $D$, with joint absolute logarithmic
affine height $h$ as in #ar. For the number $M$ of
isolated zeros, including singular ones, we obtain
$
      M<=C n^C 2^(n/2) sqrt(D (1+h)).                      quad (2)
$
Delete zero charges for this claim. At the remaining
off-site points isolation is unchanged, and deleting a
puncture may add another zero. For at least two active
sites, pages five to nine of #ar, as used in equation (3)
of #sr, give
$
     M<=m(2^(-L)/n)+C 2^n n^C D (1+h)/L
$
for positive integers $L$. Here use the reduced array
throughout, including its site count. Take
$L=ceil(2^(n/2) sqrt(D (1+h)))$. Thus the base in (2) stays
below two even for $D (1+h)<=2^(beta n+o(n))$ with any
fixed $0<=beta<1$.

We use the surface and curve construction of #sr.
The difficulty is to avoid paying for exceptionally weak
sites, near coincidences or arbitrarily long empty
ranges of radii.

+ On a small ordinary box we normalize by the *actual*
  field. We prove a tail estimate on complex surfaces
  that works through arbitrary cancellation. Obstructions
  along complex null lines lie near a controlled list
  of characteristic surfaces.
+ Across a long shell one angular harmonic dominates
  except on a polynomial number of ordinary boxes.
  We prove a replacement tail estimate by finite
  projection, using the two radial coordinates of #ar.
+ Finally we control the stationary equations for
  representing the components on a common curve,
  including the possible poles of the radial barrier.

#pagebreak()
= Conventions and tools

Write $N=n+2$. A polynomial cost, denoted also by $pp$,
is at most $N^C$ for some absolute $C$, adjustable
from line to line. Bounds $exp(pp)$ thus allow quite
large factors. All complex norms are Hermitian and
the dot product in polynomial identities is bilinear.
All branches near a real chart start with positive
square roots. A null vector $w$ satisfies
$w dot w=0$ and $w!=0$.

We use the following results of the cited notes.

+ A nonzero holomorphic function in a disk or round
  annulus, which is a sum of $m$ holomorphic terms with
  rational squares of bounded degree, has at most
  $C m^4$ zeros with multiplicities. See pages eleven
  and twelve of #ar. In particular the statement applies
  on complex lines when all parametrizations have
  bounded rational degree and the radicals have no
  branch points on the domain.
+ For a real homogeneous harmonic polynomial of degree
  $j+1>=2$ in three variables with gradient normalized on
  the real sphere, one can restrict two real linear
  combinations of its derivatives to a real two-plane
  through zero with binary resultant at least
  $exp(-C(j+1)^5)$ in modulus. Use bounded parameters
  as on page eight of #hp. We recall the needed frame
  choice later.
+ We use the analytic local packing argument of #cp
  with the simpler separated-root calculation on
  page twelve of #sr. We specify all the needed
  analytic inputs when we apply it.

We repeatedly use interpolation of degree $j$ polynomials
in fixed dimension from a fixed real box to a bounded
complex box with loss $exp(C(j+1))$. Ordinary Lagrange
interpolation on equally spaced nodes gives this from
the factorial denominators, also on a translated or
rotated box in a fixed bounded region.

#pagebreak()
= The ordinary chart

Use real coordinates in which every site has norm
at least a sufficiently large absolute constant $R$.
Increasing $R$ below only costs a fixed refinement of
the ordinary boxes. Write
$
 G_b (x)=1-2 b dot x+norm(b)^2 x dot x, quad
 Phi(x)=sum_i frac(a_i,sqrt(G_(b_i)(x))),                  quad (3)
$
where $b_i=p_i/norm(p_i)^2$, $a_i=q_i/norm(p_i)$.
Here and below $b$ is real. Thus $F=-grad Phi$ and
$norm(b_i)<=1/R$. Normalize the strengths so that
$
                    max_(B_1 inter RR^3) norm(F)=1 ,
$
using the closed ball in this maximum. The field is
nonzero as a function by analyticity and the singularity
at any active site. In all local estimates $B_r$ denotes
a ball of radius $r$ about zero.

*Ordinary tail.* Suppose a positive measure $nu$ satisfies
$
           nu(B(z,r))<=A_0 r^4                            quad (4)
$
on every complex ball. With the normalization above,
$F$ extends to $B_(100)$ in $CC^3$ with norm at most
$exp(pp)$ and
$
 nu {x in B_1 : norm(F(x))<=exp(-T)}
             <= A_0 exp(-T/N^C) quad (T>=N^C).            quad (5)
$
We may take $A_0>=1$.

In deriving (5) we will allow a list of $exp(pp)$
exceptional surfaces. Only their logarithmic count
will matter. We work well within the holomorphy domains,
increasing the absolute extension radius by fixed factors
where needed.

#pagebreak()
= Harmonic coefficients

For a real or complex harmonic homogeneous polynomial
$H_j$ of degree $j$, its maximum on the real sphere
is at most $2^(j/2)$ times its maximum on the unit
null vectors. Indeed for real unit $e$ average
$H_j (e+ii v)$ over unit $v$ in the perpendicular plane.
The result equals
$
       H_j (e) sum_(0<=2l<=j) binom(j,2l) binom(2l,l) 4^(-l).
$
The even directional derivatives average to powers
of the planar Laplacian with weights $binom(2l,l)4^(-l)$,
by averaging a monomial on the circle and polarization.
Harmonicity converts each such Laplacian to minus the
second derivative along $e$. This proves the bound.

For unit null $w$ the degree-$j$ coefficient in (3)
on $x=t w$ is
$
    2^j binom(2j,j)4^(-j) sum_i a_i (w dot b_i)^j .
$
The homogeneous coefficients are harmonic. The moments
for $1<=j<=n$ are bounded by $exp(C n)$ by the real
normalization. Indeed $Phi-Phi(0)$ has norm at most
one on the real unit ball. The Poisson formula extends
it with bounded norm to a fixed smaller complex ball,
as on page six of #hp. Apply Cauchy's estimate.

For $j>n$ the moments have bounds
$exp(C n) (2/R)^(j-n)$. Scale $w dot b_i$ by $R$.
The moments of these scaled numbers beginning with
index one have generating series with denominator
$product_i (1-t R w dot b_i)$. Multiply out to obtain
the numerator of degree at most $n-1$ from the first
$n$ terms, then use Cauchy on the radius-$1/2$ circle.

#pagebreak()
= The exceptional list

By harmonic recovery and interpolation on each
homogeneous layer we get the asserted extension
bound in (5) for $R$ sufficiently large. The same
reasoning works for any subset of the sites, after
normalizing by the actual maximum for that subset.

For $norm(b)<=1/R$ introduce the transformation
$
   T_b (x)=frac(x-b (x dot x),G_b (x)).
$
It is uniformly close to the identity on our fixed
balls, with inverse $T_(-b)$. Direct substitution gives
$
      G_(b+d)(x)=G_b (x) G_d (T_b (x)).
$
It maps a null line locally into a null line, with
fractional linear parameter. In fact
$
 (T_b (x)-T_b (y)) dot (T_b (x)-T_b (y))
       =frac((x-y) dot (x-y),G_b (x) G_b (y)).
$
On a null line numerator and denominator of $T_b$
are affine. The derivative changes lengths by bounded
factors in our Hermitian norm.

*Null-line assertion.* For each $h>=1$ there is a list
of at most $exp(pp)$ triples $(b,w,c)$ with $norm(b)<=1/R$,
$w$ unit null, $abs(c)<=4$, such that for $x in B_2$,
unless
$
               abs(w dot T_b (x)-c)<=exp(-h)               quad (6)
$
for some triple on the list, every unit null $v$ satisfies
$
     max_(0<=j<2n) norm([s^j]F(x+s v))>= exp(-N^C h).        quad (7)
$
These triples can depend on the array and $h$, but
are chosen simultaneously for all $x,v$.

#pagebreak()
= A convention for comparing losses

In the proof of (7) take $D=N^A$ for a sufficiently
large absolute integer $A$ and put
$
                         d_j=D^j h .
$
A quantity has *cost* $j$ if its modulus is at most
$exp(N^C d_j)$, and *error* $j$ if it is at most
$exp(-d_j/N^C)$, with $C$ independent of $A$. A visible
quantity at cost $j$ means one bounded below in modulus
by $exp(-N^C d_j)$. For vectors and polynomials we use
the maximum norm of their entries or coefficients.

Only fixed finite chains of these comparisons are used.
Cost $j$ is preserved by products and sums of polynomial
length and polynomial powers, and by division by visible
quantities at cost $j$. An error $j$ stays an error $j$
under summation, taking roots of polynomial order and
multiplication by cost $j-1$ bounds, for $A$ sufficiently
large. In particular error one is less than $exp(-h)$.
The same rules apply to polynomial translations, rotations,
and extraction of coefficients on fixed disks in a fixed
number of variables, for degrees at most $pp$. For instance
a shift of cost $j-1$ multiplies the coefficient bounds by
at most another cost $j-1$ factor, by the binomial theorem.
All uses have constants independent of $A$ before taking
it large.

Use $D^100$ in place of $N^C$ in (7). Suppose the
inequality fails at $x,v$. We first isolate a subset of
the sites whose field is small on a line compared with
its own real maximum. No bound on the coefficients
$a_i$ in (3) is available.

#pagebreak()
= Contour extraction with unbounded charges

Along $x+s v$ put
$
    c_i=frac(partial_v G_(b_i)(x),G_(b_i)(x)).
$
Group the labels by connected components with edges
at distance at most $sigma=exp(-d_80)$ between the $c_i$.
We have
$
 F(x+s v)=sum_i frac(U_i+s V_i,(1+c_i s)^(3/2))
$
with constant vectors depending on the data and start.
They may be arbitrarily large. Divide the degree-$j$
coefficient by $binom(-1/2,j)$ and call the result $m_j$.
Then
$
 sum_(j>=0) frac(m_j,w^(j+1))
   =sum_i (frac(U_i,w-c_i)+frac(2(c_i U_i-V_i),(w-c_i)^2)).
$
As on page five of #sr, after clearing
$product_i (w-c_i)^2$ the numerator is obtained from
the first $2n$ terms alone. Its coefficients are error
100. Indeed $abs(c_i)<1/20$ and the binomial divisors
have modulus at least $2^(-j)$.

For each group $I$ integrate on the boundary of the union
of disks of radius $sigma/3$ about its slopes. Include
inner boundaries with their orientations. The distance
to every slope is at least $sigma/3$, so the integrand
is still error 100, and the contour length is bounded.
The integral after multiplication by $w^j$, divided by
$2 pi ii$, gives the part of $m_j$ for this group alone.
It is an error 100 times $10^(-j)$ for every $j>=0$.
This follows by residues, including when slopes coincide.
Hence the field of each group has norm of error 100 on
the whole line disk $abs(s)<=2$.

#pagebreak()
= Three separated centers

By the triangle inequality some group has real maximum
on $B_1$ at least $1/n$. Fix such a group and divide its
field and coefficients by that maximum. Thus (3) and
the bounds on pages four to six apply afresh. The field
is still of error 100 on our line. In forming lists we
can enumerate all subsets and use only those meeting
the real maximum test.

First suppose three $b_i$ in this group have pairwise
distances at least $exp(-d_60)$. Take $b$ to be the first
and write $t=T_b (x)$, with $w$ a unit null direction of
the image line. Write the two other centers as $b+d$,
and for each put $P=d/norm(d)^2$. By the change of
variables on page six,
$
         w dot (t-P) quad "is of error 80".
$
Indeed the logarithmic derivative of $G_d$ is of error
80 since the slopes differ by at most $n sigma$ and
the parameter speed is bounded below. Its numerator
is $2norm(d)^2 w dot (t-P)$ and the loss from division
has cost 60.

Call these real points $P_1,P_2$. Their norms have cost
60 and their difference is visible at cost 60 by the real
inversion distance identity. Thus $w$ is within error
80, up to phase, of one of the two unit null directions
perpendicular to $P_1-P_2$. Indeed along that real
axis the component of $w$ is of error 80. In the
other two coordinates the product of the combinations
$w_1 plus.minus ii w_2$ is the negative square of this
component and one factor is bounded below.

For each such fixed direction $w_0$ list
$(b,w_0,w_0 dot P_1)$, discarding constants of modulus
greater than four. The estimates above give (6).

#pagebreak()
= The two remaining configurations

If the diameter of the $b_i$ in the group is at most
$exp(-d_20)$, use a single cluster. Choose one of its
points $b$, replacing it by zero if $norm(b)<=exp(-d_8)$.
Otherwise choose a pair of centers more than
$exp(-d_20)$ apart. The failure of the preceding triple
test puts every center within $exp(-d_60)$ of one of
these two. Use the two clusters so obtained. If either
of the pair has norm at most $exp(-d_40)$, take it first
and replace it by zero. Call the first $b$ and the
second $b+d$.

For reference let the cost level $r$ be
+ zero for a single cluster with $b=0$,
+ eight for a single cluster with $b!=0$,
+ twenty for two clusters with $b=0$,
+ forty for two clusters with $b!=0$.

In all cases distinct points among the chosen centers
and zero are separated visibly at cost $r$. For each
cluster, deviations of its labels from the chosen center
are of error $r+8$ or better. The position of an anchor
moved to zero is used only through this deviation
bound.

We give the uniform arguments below using only these
last cost and deviation bounds. The levels are spaced
to avoid any dependence of the estimates on a ratio
between successive actual site separations.


#pagebreak()
= Bounds on each cluster after normalization

If $b=0$, adjoin a formal label at zero with coefficient
minus the sum of all the normalized coefficients $a_i$.
This only subtracts a constant from (3). Include it in
the first cluster. If $b!=0$, use such a formal label
in the following moment calculation alone, treating
it as a separate cluster and then discarding it.

For a cluster with center $a$ consider the moments
$
        sum_(i " in cluster") a_i (w dot (b_i-a))^k           quad (8)
$
for unit null $w$. They have cost $r$ for
$0<=k<=n+1$, uniformly in $w$. To see this use the
rational function
$
                      sum_i frac(a_i,z-w dot b_i)
$
over the whole group including the formal label. Its
zeroth moment vanishes. Its first $n+1$ moments have
cost zero by page five. Hence on clearing all linear
denominators its numerator has cost zero, even with
repetitions. Take $w$ in an open patch where the
differences of distinct cluster centers including the
formal one project to lengths at least an absolute
multiple of their real lengths. Such a patch of fixed
size exists. Avoid small caps about at most three
unoriented directions for the real axis orthogonal to
the real and imaginary parts of $w$.

A circle about $w dot a$ of radius one third the least
projected separation, or radius one if there is only
one center, encloses precisely the cluster. Integration
after multiplying by $(z-w dot a)^k$ gives the bound on
(8). This circle is separated from every projected site
by a visible distance at cost $r$.

#pagebreak()
= Uniform multipole truncation

To extend the last bound to every direction use
$
            W(u)=((1-u^2)/2,ii (1+u^2)/2,u).
$
In a suitable real frame the patch contains all the
projective directions $W(u)$ for a fixed small disk at
zero. Indeed the ratios near $W(0)$ are parametrized by
$u=w_3/(w_1-ii w_2)$. Scaling to $W(u)$ costs only
$exp(C n)$ in (8) on this disk since phase is irrelevant.
This gives a polynomial in $u$ of degree at most $2k$.
Cauchy bounds its coefficients, which control (8) on
all unit null directions. Explicitly,
use $W(u)$ for $abs(u)<=1$ and $u^(-2) W(u)$ for
$abs(u)>=1$, including the limit at infinity, normalizing
their lengths.

Let $rho$ be an upper bound of error $r+8$ for the
deviations, positive and less than one. The recurrence
of page five with roots bounded by $rho$, now starting
at degree zero with at most $n+1$ labels, bounds (8)
for $k>n+1$ by
$
              exp(pp d_r) (2rho)^(k-n-1) .
$
Therefore in the variables $y=T_a (x)$ the cluster sum
is
$
  G_a (x)^(-1/2) sum_(k=0)^(n+1) H_k (y)
              + "error of level " r+8,                     quad (9)
$
where the $H_k$ are real homogeneous harmonic of degree
$k$ and cost $r$. Indeed use the identity on page six,
the moment formula, harmonic recovery and polynomial
interpolation. The geometric tail has the claimed bound
on fixed complex balls, including first derivatives by
Cauchy. We need only balls of radius at most ten.

#pagebreak()
= Changing the center

Put $t=T_b (x)$ and $D(t)=G_(-b)(t)$, writing $D(t)$
to distinguish the polynomial from the scale parameter
$D$. The combined potential of our normalized group,
adjusted by the constant when $b=0$, becomes up to
error $r+8$
$
                  sqrt(D(t)) K(t) ,
$
where $K$ is a harmonic polynomial $H(t)$ for a single
cluster. For two clusters it has the form
$
             K(t)=H(t)+sum_(j=0)^(n+1)
                      frac(P_j (t-A),((t-A) dot (t-A))^(j+1/2)),
            quad A=frac(d,norm(d)^2).                       quad (10)
$
Here $H$ is real harmonic of degree at most $n+1$,
the $P_j$ are real homogeneous harmonic of degrees $j$,
and all coefficients have cost $r$. Indeed the second
cluster in $K$ is $G_d (t)^(-1/2)$ times the harmonic
polynomial from (9) at $T_d (t)$. With $R_d$ reflection
in the plane perpendicular to $d$, one has
$
 T_d (t)=-A+frac(R_d (t-A),norm(d)^2 (t-A) dot (t-A)).
$
Expand the polynomial about $-A$. This proves (10)
and the bounds since $norm(A)$ has cost $r$. In all
uses $norm(A)$ is large since $norm(d)<=2/R$.

At least one of the homogeneous pieces $H_j$ of $H$,
or one $P_j$, has coefficient norm visible at cost $r$.
When $b=0$ exclude $H_0$ in this assertion. Otherwise
the derivatives of the displayed potential throughout
the transformed real unit ball could not give the
normalized maximum one, by (9) and the chain rule.
The bound uses only costs $r$ in evaluating the factors.

#pagebreak()
= The transformed null line

Use $t_0=T_b (x)$ at our start. The derivative bound on
the original null line and the change of parameter give
$
                grad (sqrt(D)K) quad "of error " r+8
$
on $t=t_0+s w$ for $abs(s)<=1/2$, where $w$ is a unit
null direction. Here and below gradients of functions
of $t$ use the $t$ variables. In the two-cluster case
we have
$
                 w dot (t_0-A) quad "of error " r+8.         quad (11)
$
Indeed the slopes at the two chosen centers differ by
at most error $r+8$, allowing the movement to zero.
Apply the same computation as on page nine.

Take a real unit vector $e$ perpendicular to $w$, and
write
$
             t=z overline(w)+s w+u e, quad z=w dot t.
$
These are unitary coordinates, with $t dot t=2 z s+u^2$.
Our line varies $s$ on a radius-$1/2$ disk about a
bounded center. In the two-cluster case move $z$ to
$w dot A$ by (11). This preserves the error bound by
the cost-$r$ derivative bounds on (10). Then writing
$a=e dot A$,
$
   t-A=(s-overline(z)) w+(u-a)e, quad
   (t-A) dot (t-A)=(u-a)^2 .
$
Here $abs(a)$ is large since $A$ is real of large norm and
$abs(z)<=4$. On this plane (10) is polynomial in $s$,
Laurent polynomial in $u-a$, with a common choice of sign
for the singular terms. The choices introduced by square
roots are constant on the disk. Partial derivatives in
$s,u$ use this same formula.

#pagebreak()
= Extracting the polynomial conditions

When $b!=0$ put $C=-b/norm(b)^2$. Then
$
    D(t)=norm(b)^2 (2 (z-w dot C)(s-overline(w) dot C)
                          +(u-e dot C)^2).
$
Write $z'=z-w dot C$. First consider
$abs(z')>=exp(-d_(r+1))$. In this case both
$
                    K, quad partial_u K                     quad (12)
$
are of error $r+8$ on the line. In fact the $s$ derivative
equation gives the polynomial
$
     z' K+ (2 z'(s-overline(w) dot C)+(u-e dot C)^2)
                             partial_s K
$
of this error on the disk. Its coefficients have the same
error. On a degree-$j$ term of $K$ the diagonal multiplier
is $(2j+1)z'$ and the remaining term is of degree $j-1$.
Back substitution loses only a cost $r+1$ factor, using
a product of at most $n+2$ losses. This proves the first
bound and then the $u$ equation gives the second.

If $b=0$ then $D(t)=1$ and we use instead
$
                  partial_s K, quad partial_u K             quad (13)
$
of error $r+8$. If $b!=0$ and
$abs(z')<exp(-d_(r+1))$ there are two alternatives.

+ For two clusters $w dot (A-C)$ is of error $r+1$.
  Here $norm(A-C)$ is visible at cost $r$ since
  $A-C$ is the difference of the inversions of $d,-b$
  and the second center $b+d$ is visibly nonzero.
  Thus $w$ is fixed within error $r+1$ up to two choices
  and phase, as on page nine. This gives (6) with
  $c=w_0 dot A$.
+ For one cluster we must still fix the direction. We
  give the separate short argument next.


#pagebreak()
= A finite list of directions

Suppose first that $b!=0$ and there is just one cluster.
Then
$
             L=H+(t-C) dot grad H
$
has error $r+8$ on the line, by differentiating
$sqrt(D) H$ along $t-C$. This is a real harmonic
polynomial of cost $r$. Its norm is visible at cost $r$
as well. In coordinates centered at $C$ it multiplies
degree $j$ of $H$ by $j+1$.

Here is the elementary rule used to select a degree.
For a list of polynomial length, with an entry visible
at cost $r$, choose the index of a largest entry.
As long as some higher entry is at least
$exp(-d_(r+5))$ times the current one, replace the
index by such a higher index. At termination the selected
entry is visible at cost $r+5$, and the sum of higher
entries divided by it is of error $r+5$. For a coefficient
comparison, errors of level $r+8$ divided by the selected
size are still errors of level $r+8$.

Apply this rule to the norms of the homogeneous layers
of $L$ about the origin. In the coefficient of $s^j$ on
the line, the selected layer of degree $j$ contributes
$L_j (w)$ and the higher layers give only error $r+5$
after division by the selected norm. The normalized
$L_j (w)$ is thus of error $r+5$. In particular $j!=0$.

For $b=0$ and one cluster, apply the same selection to
the positive-degree layers of $H$ and use (13) in
degree $j-1$ to conclude the same for $H_j (w)$.
In either case this determines $w$ within error $r+5$,
up to phase and a polynomial list, by the next page.

#pagebreak()
= Direction recovery with two clusters

In the remaining two-cluster cases use the rule on
$
                    max(norm(H_j),norm(P_j)),
$
using zero instead of $H_0$ if $b=0$. At the selected
index $j$ the coefficient of $s^j$ in $K$, up to higher
layers, is
$
          H_j (w) plus.minus P_j (w) (u-a)^(-2j-1) .
$
The $u$ derivative of that coefficient isolates $P_j (w)$,
since $w,z,a$ stay fixed. Therefore (12) or (13) shows,
after dividing by the selected size, that $P_j (w)$ is
of error $r+5$. All losses from the powers of $u-a$ have
cost $r$. In (12), or in (13) with $j>=1$, the first
equation also gives this estimate for $H_j (w)$.
The constant excluded in (13) is immaterial. Thus one
fixed homogeneous harmonic polynomial of norm one has
this small value, and degree zero is impossible.

In all these arguments a homogeneous harmonic polynomial
of norm one has maximum at least $exp(-pp)$ on the
unit null vectors by page five and interpolation.
Its composition with $W(u)$ on page twelve is a polynomial
of degree at most $2j$. It has maximum at least
$exp(-pp)$ on the unit disk by the same parametrization
and coefficient estimate as there. Also use the chart
with reversed second coordinate, so only $abs(u)<=1$
is needed. A value of error $r+5$ therefore puts $u$
within error $r+5$ of one of the roots. Indeed if the
distance to the nearest complex root is $d>0$, the
ratio of the maximum on the unit disk to the value in
modulus at $u$ is at most $(1+2/d)^(2j)$ by factoring. Normalizing gives the asserted finite
list of directions $w_0$.

For two clusters take $c=w_0 dot A$ after fixing phase.
Since $norm(A)$ has cost $r$, this gives (6).

#pagebreak()
= A finite list of offsets

For one cluster we still need $z$. Adjust phase so
$w$ is within error $r+5$ of $w_0$. In the case of small
$z'$ on page fifteen use $c=w_0 dot C$. Otherwise we
have (12) or (13) with $K=H$. Move to the coordinates
for $w_0$, with the real vector $e$ adjusted accordingly.
On the new line through $t_0$, both bounds still hold
with errors of level $r+5$, by polynomial evaluation and
the cost-$r$ bounds. Now $z=w_0 dot t_0$.

Write
$
             H=sum_j s^j h_j (z,u), quad
         partial_u^2 h_j=-2(j+1)partial_z h_(j+1).
$
Use the selection rule with level $r+2$ in place of
$r+5$, on the coefficient norms of the $h_j$.
For (13) first remove the constant term of $H$.
There is still a visible entry at cost $r$ since this
change of frame is unitary. Divide by the selected size
for index $j$. The recurrence gives
$
       h_j (z,u)=A(z)+u B(z)+"error of level " r+2
$
in coefficients after this normalization. At least one
of $A,B$ then has coefficient norm at least $1/2$.

By the second bound of (12) or (13), $B(z)$ at the
specified $z$ has error $r+2$. The first bound gives
this also for $A(z)$, except in (13) with $j=0$.
In that exception $A$ itself has coefficient norm of
error $r+2$. In fact the coefficients of every positive
power of $z$ in $A$ are conjugates of pure positive
$s$ coefficients by reality, hence are small. The
constant term has been removed.

#pagebreak()
= Closing the null-line argument

Thus a fixed nontrivial polynomial in $z$ has a value
of error $r+2$ at the specified point. As on page
seventeen, $z$ is within error $r+2$ of one of its
roots. Include these roots as the offsets $c$ in (6),
discarding offsets of modulus greater than four since
$norm(t_0)<3$.

Every step used a finite list independent of $x,v$.
Indeed we enumerate the groups and anchors, and the
choices when making coefficient comparisons may all be
made using the array, $h$ and those indices. One could
equally enumerate all indices and components meeting
the stated norm tests. The degree and coefficient
operations in any individual step use only polynomially
many entries. The only iterations of nonconstant
length were linear recurrences, triangular solution,
and degree selection with polynomially many factors.
All constants in the cost and error rules can therefore
be fixed before choosing the absolute $A$. The total
list length is at most $exp(pp)$. This proves the
null-line assertion.

Several features of the proof are useful here. The
slope partition in (7) was performed on the original
terms, before any use of an approximation. We needed
the normalized signal of only one group. For that
group either a triple fixed the direction and offset
at once, or there were at most two tight clusters.
This is why the number of different levels $d_j$
could be bounded independently of $n$, even if the
site separations and charge ratios have arbitrarily
many different orders of magnitude.

We next bound the part of (5) near the listed surfaces.
They are highly special. A real harmonic function of
controlled growth cannot be uniformly too small on
any one of them.


#pagebreak()
= A disk estimate used twice

Suppose $g$ is holomorphic of norm at most $exp(pp)$
on a ball in $CC^2$ and has modulus at least $exp(-pp)$
at a point $a$ of that ball. On every complex line
through $a$ suppose there are at most $pp$ zeros
with multiplicity in the disk of some fixed radius
$R_0$ about $a$, these disks lying inside the ball.
Then
$
  "vol"_4 {abs(g)<=exp(-T), norm(z-a)<=R_0/2}
                          <=exp(-T/N^C)
$
for $T>=N^C$, adjusting $C$ also for the fixed radii.

Indeed factor on each disk by Blaschke factors on
a radius between $3R_0/4$ and $R_0$ with zero-free
boundary. The zero-free quotient has the same upper
bound by the maximum principle and the same lower
bound at the center. Apply Harnack to the logarithm
of the upper bound divided by its modulus. This gives a
lower bound $exp(-pp)$ for the modulus on the half disk.
Every Blaschke factor there bounds the distance to its
zero times a positive constant from below in modulus.
Thus one distance is at most $exp(-T/N^C)$ with an
adjusted $C$. The asserted estimate follows by plane
area and averaging over complex directions. The extra
squared radial factor for four-volume is bounded.

For a corresponding covering estimate, take points with
$abs(g)<=exp(-T)$ inside a smaller concentric ball.
A maximal disjoint family of balls at these points of
radius $s=exp(-T)$ has cardinality at most
$
                         s^(-4) exp(-T/N^C) ,
$
since the balls lie in the half disk range with $T/2$
as threshold by the derivative bound. The doubled balls
cover the original points.

#pagebreak()
= Recovery from a characteristic plane

Take any triple of (6) and transform to $t=T_b (x)$.
Choose one scalar component $g$ of $F$ with real maximum
at least $1/2$ on the unit ball. Put
$
             U(t)=frac(g(T_(-b)(t)),sqrt(G_(-b)(t))).
$
This is real harmonic, since the displayed transformation
is the Kelvin transform up to a similarity when $b!=0$,
and is the identity otherwise. It extends holomorphically
with norm at most $exp(pp)$ to $B_(500)$, by taking $R$
sufficiently large at the outset. It has a value of modulus
at least $1/3$ on the real ball of radius two.

In the unitary coordinates of page fourteen the plane
$w dot t=c$ contains the real point
$t_*=c overline(w)+overline(c)w$, of norm at most six.
In the expansion
$
           U(t_*+z overline(w)+s w+u e)
                     =sum_(j,k,l) a_(j k l) z^j s^k u^l
$
we have
$
  a_(k j l)&=overline(a_(j k l)), \
   2 j k a_(j k l)&=-(l+2)(l+1) a_(j-1,k-1,l+2)
                                    quad(j,k>=1).
$
These follow from reality and the Laplacian. Some
coefficient of degree at most $pp$ is at least $exp(-pp)$
in modulus, since the Taylor tail on the radius-eight
ball can be made smaller than $1/6$ by the extension
bound. The relations recover it from the coefficients
with $j=0$ with loss at most $exp(pp)$. Thus
$
        (s,u) mapsto U(t_*+s w+u e)
$
has modulus at least $exp(-pp)$ somewhere on the closed
unit bidisk by Cauchy's estimate.

#pagebreak()
= The two parts of the ordinary tail

Fix $h=T/N^B$ with $B$ sufficiently large, to be chosen.
Take $T>=N^C$ with $C$ sufficiently larger. Near any
surface in (6) project to its plane in the $t$ variables by
changing the first coordinate to $c$. By the derivative
bound the function on page twenty-one there has modulus
at most $exp(-h/2)$ at projected points of the sublevel
of (5). The parameters satisfy $abs(s),abs(u)<=10$.

On any complex line in the plane the function is a sum
of $O(n)$ terms with rational squares of bounded degree.
This follows by substituting the rational transformation
in (3) and its derivative. Use page twenty with radius
sixty and the univariate bound on lines through its
lower point. A family of at most
$
                     r^(-4) exp(-h/N^C), quad r=exp(-h/2),
$
balls of radius $C r$ covers these sublevel points back
in the original variables, since the inverse is Lipschitz.
By (4), summing over the list costs at most
$A_0 exp(-h/N^C)$ after increasing the power in the
exponent denominator.

For the other points use page twelve of #sr with the
analytic local packing proof of #cp. Here are the details
of this use. On the ball of radius $exp(-C_0 L)$ about
each remaining point take
$
                        L=N^a h
$
for an absolute $a$ sufficiently large independent of
$B$. Use the triple list constructed for $2h$ throughout,
including in the preceding estimates with tube width
$exp(-h)$. Then a point outside these wider tubes stays
outside the $exp(-2h)$ tubes on twice this small ball
by the derivative bounds for the transformations.
Thus (7) holds there with $2h$ in place of $h$.

#pagebreak()
= Local packing away from the list

The analytic inputs for pages nine to twenty-five of
#cp are now available with site number $n$ and list
$(F,0)$ of six outputs. The field and its first derivatives
are bounded by $exp(C L)$, and even on the required
neighborhood (7) gives a null-line coefficient of order
less than $2n$ at least $exp(-L)$. The outputs are harmonic
and the derivative of $F$ is symmetric of trace zero.
Thus the separated-root argument of page twelve of #sr
gives the small normal square directly. No other
geometric assumption of #cp is used after its equation
(7). In particular the additional three zero outputs
cause no loss.

Consequently, for $R_1=exp(-C_0 L)$ and $M=C_1 N$ with
the fixed sufficiently large constants from that proof,
disjoint balls of radius $r<=R_1/8$ centered in the
concentric quarter ball where
$
                  norm(F)<=(r exp(-C_2 L))^(M^200)
$
have cardinality at most $M^900 R_1^2/r^2$.

Take $r=exp(-T/N^b)$ for a sufficiently large fixed
$b>200$ and then choose $B$ so large that
$T/N^b=N^(B-a-b) L$ dominates all fixed multiples of $L$.
The stated condition holds on our sublevel. Cover the
remaining points by at most $exp(C L)$ quarter balls
by packing. On each take a maximal disjoint family
at radius $r$ and double its radii. By (4) their total
measure, summed over the quarter balls, is at most
$
                     C A_0 exp(C L) M^900 r^2 .
$
This proves (5) together with the estimate near the
list. No covering of the whole chart by a polynomial
number of local packing neighborhoods was required.


#pagebreak()
= From the physical domain to long shells

Fix one zero from each of a finite list of the components
in (1). All covers below are for this arbitrary selection.
We need only a polynomial number of pieces.

Use the boxes and shells of pages two and three of #cd.
Alternatively, for each possible nearest site and each
other site at distance $r$ from it, assign the witnesses
with $r/20<=d<=20r$ to ordinary boxes. For fixed $r$
and nearest site they lie in a ball of radius $20r$
and have clearance at least $r/20$, so a fixed number
of boxes suffices by subdivision. For the remaining
witnesses all sites about a nearest site are at radii
below $d/20$ or above $20d$. There are at most $n$
such radial partitions per center.

In ordinary boxes rescale about each center so that
every site is outside $B_R$ and the witnesses have
coordinates of length at most $1/100$. We can take
the centers themselves among the witnesses by ordinary
packing. Use page four to normalize the field and then
rescale the coordinates by $100$, so the witnesses have
norm at most one. Call the new field $P$. It satisfies
(5) on $B_(20)$ in these coordinates, allowing constant
factors for the coordinate change. On the real cube
of coordinate bound four,
$
                         f<=C norm(P).                    quad (14)
$
Indeed before the strength normalization the derivative
has size at most $C S(0)$ on the old unit ball by
distance comparison, and the center is a zero.
Thus the old maximum is at most $C S(0)$ while $d S$
stays at least a constant times $S(0)$. This proves
(14) even with inactive labels.

#pagebreak()
= The two groups of angular harmonics

Translate the center of a shell to zero. Write
$r=norm(x)$ and use the inner and outer partition
$norm(p_i)<r/20$ and $norm(p_i)>20 r$. On the shell
$
   d S asymp Q/r^2+r O, quad Q=sum_("in") abs(q_i), quad
      O=sum_("out") frac(abs(q_i),norm(p_i)^3).
$
Either sum can be zero.

For $R_i=norm(p_i)$ the outer potential is the sum of
$q_i/R_i$ times $G_(p_i/R_i^2)^(-1/2)(x)$, in the notation
of (3). Denote its harmonic homogeneous layers by
$H_j^+$. For the inner potential use
$
   frac(1,r) sum_("in") frac(q_i,sqrt(G_(p_i)(x/r^2))) .
$
Write $H_j^-$ for the harmonic homogeneous layers of the
sum as a function of $x/r^2$. All these expansions converge
in the ranges used below by the power series for the
radicals.

Use coordinates $x=t omega$ with $t>0$ and $omega$
real of size between one and three. On complex patches
near such $omega$, set $W=omega dot omega$. The terms
of $F(t omega)$ are, with gradients evaluated at $omega$,
$
   -t^(j-1) grad H_j^+                                     quad(j>=1), \
    t^(-j-2) frac((2j+1)omega H_j^- -W grad H_j^-,
                            W^(j+3/2))                     quad(j>=0).
                                                               quad (15)
$
For the second formula differentiate
$H_j^-(x) (x dot x)^(-j-1/2)$ on the real shell first.
After the substitution, (15) uses integer powers of $t$
of either sign. In particular no square root of $t^2$
has to be selected on a complex annulus.

#pagebreak()
= An envelope of polynomial size

Let $a_j^+$ and $a_j^-$ be the suprema of the absolute
values of the layers on the real unit sphere. Use the
following finite list of scalar sizes at radius $r$,
omitting identically zero entries,
$
       a_j^+ r^(j-1) quad (1<=j<=n), quad
       a_j^- r^(-j-2) quad (0<=j<n).
$
At least one size is positive. Indeed in each nonempty
active group choose a unit null direction separating its
parameters $p_i/R_i^2$ or $p_i$ by projection, avoiding
also zero projections in the outer group. By page five
the moments through the indicated orders recover the
strengths by Vandermonde interpolation.

Fix a large power $B=N^b$ to be specified. Use ordinary
boxes also near either radial end where
$
       max_("in") R_i/r >= exp(-B^2) quad "or" quad
       max_("out") r/R_i >= exp(-B^2).
$
Here and below take the maximum over an empty list as
zero. In each such range there are $O(B^2)$ dyadic
scales. Each costs a fixed number of ordinary boxes by
packing and the clearance $d asymp r$.
For each pair of sizes also remove the interval where
their logarithms differ by at most $B$. Since the integer
slopes are distinct these are intervals of log length
at most $2B$, with the same polynomial cost. Endpoints
may be included in the removed sets.

There remain polynomially many intervals of log radius,
possibly unbounded. On each the maximizing term
$a r^l$ is fixed. We will use the full exponential
dominance over its competitors. No lower bound on $a$
itself is needed.

#pagebreak()
= Bounding every discarded layer

On a remaining interval the sum of the other terms of
(15), divided by the dominant size, is at most
$exp(-B/2)$, even on the complex patches specified
below. We detail the uniformity. Take $r$ in the interval,
$1/500<=abs(t)/r<=500$, and $norm(omega)<=4$ with
$abs(W)>=1/2$, using a local branch of $W^(1/2)$.
Use $a abs(t)^l$ for the dominant size.
Homogeneity and polynomial interpolation bound the
angular factors in (15) by $exp(C(j+1)) a_j^plus.minus$.
Thus the finite list of competitors costs at most
$exp(C n-B)$ in total.

For the higher inner terms, in moments on unit null
directions at radius $r$ the bases are $w dot p_i/r$,
of modulus at most $eta=exp(-B^2)$. The first $n$ moments
from order zero, divided by $r^2$, are at most
$exp(C n) a r^l$ by the moment formula on page five,
bounding values on null directions by real interpolation.
Scale the bases by $1/eta$ and use the same recurrence
as on that page. After harmonic recovery this gives
$
   a_j^- r^(-j-2)<=exp(C(n+j)) a r^l eta^(j-n+1)
                                    quad(j>=n).
$
For the outer terms use $w dot p_i r/R_i^2$, coefficients
$q_i/R_i$ and begin at degree one. In this case divide
the moments by $r$. This gives
$
   a_j^+ r^(j-1)<=exp(C(n+j)) a r^l eta^(j-n)
                                    quad(j>=n+1).
$
Both bounds are summable with the extra $exp(C(n+j))$
losses. They prove the claim even for the sum of
individual suprema at comparable radii in the indicated
complex ranges. These estimates avoid any need to
separate angular nodes.

#pagebreak()
= Normalization on a long interval

If the leading layer is outer of degree one, or inner
of degree zero, its angular vector is bounded below
by $c a$ on the real unit sphere. Thus such an interval
has no zeros. In the other cases $a r^l<=C (Q/r^2+r O)$.
Indeed each inner coefficient is bounded by
$exp(C(j+1))sum_("in") abs(q_i) R_i^j$, directly from
the expansion. The outer coefficients have the bound
$exp(C(j+1))sum_("out") abs(q_i)/R_i^(j+1)$. Use
$r/R_i<=exp(-B^2)$ in the outer group and the reverse
ratio in the inner one. For the outer estimate here
$j>=2$, with no need to control a distant constant force.

Write $H$ for the dominant harmonic polynomial divided
by $a$, of degree $j>=1$. For the inner layer, Euler's
identity puts its angular vector divided by $a$ in
the form
$
   frac(1,W^(j+3/2))
       (frac(2j+1,j) omega omega^top - W I) grad H .
$
The matrix including the scalar factor is invertible
on the indicated patches. On the direction $omega$
the matrix in parentheses has eigenvalue $(1+1/j) W$,
and on its bilinear perpendicular it has eigenvalue
$-W$. Its inverse, including the scalar factor, costs at
most $exp(C n)$, by the explicit projections.
Apply that inverse, or minus identity in the outer
case, to $F(t omega)/(a t^l)$ and denote the result by
$P$. It is
$
                       P=grad H(omega)+E,                 quad (16)
$
with error bounded by $exp(-B/3)$ on the comparable
complex ranges of page twenty-seven. If $j=1$ the
nonzero constant gradient again excludes zeros.
We henceforth have $k=j-1>=1$.

#pagebreak()
= Pinched coordinates

For a real orthonormal frame $e_0,e_1,e_2$ use
$
   omega=e_0+sum_(j=1)^2 (b_j+10^(-5) z_j) e_j, quad
          y=(z_1,z_2,u,v).
$
Here $b_j$ are real of modulus at most two, taken so
$norm(omega(0))<=3$. A fixed finite collection of frames
and offsets suffices to assign every witness in the
interval with $norm(z)<=1$ and $t>0$. One may start
with signed coordinate axes as first vectors, taking
the largest signed coordinate of $x$. Small rotations
of those frames leave both slopes below $3/2$ in modulus,
and a fixed mesh suffices. We choose the rotations
below. The patches for $norm(z)<=100$ obey page
twenty-seven and have $W$ close to its positive central
value.

For each occupied piece take the extreme witness
parameters $t_-, t_+$, both positive. Put
$
       u=t/t_+, quad v=t_-/t, quad delta=t_-/t_+ .
$
Then $u v=delta$ on the real chart and the witnesses
have $norm(y)<=2$. Extend $P$ holomorphically to the
ambient complex region $norm(z)<=100$, $abs(u),abs(v)<=100$.
Indeed in the normalized series (15) use $t=t_+ u$
for nonnegative radial powers and $1/t=v/t_-$ for
negative powers. For the first series compare with
the actual radius of the witness giving $t_+$ and for
the second with that giving $t_-$. Thus (16) still holds,
say with error $exp(-B/4)$.

On the real chart of coordinate bound four and
$u v=delta$, $u,v>0$, we have
$
                        f<=exp(C n) norm(P).               quad (17)
$
Here $r$ and $t$ differ by a bounded factor. The end
ratio bounds of page twenty-eight still hold up to
fixed factors, so the same direct comparison of the
leading size with $d S$ applies.


#pagebreak()
= A proper angular map

We choose the small rotations on page twenty-nine and
a bounded real matrix $U$ with two rows and three
columns so the angular polynomial
$
                A(z)=U grad H(omega(z))
$
has a pair of degree-$k$ leading forms with binary
resultant of modulus at least $exp(-pp)$. Here and
in the next estimates on angular maps the polynomial
costs are independent of the power $b$ used to set $B$.

In fact use the harmonic resultant estimate on page
three. The gradient maximum on the real unit sphere
is between one and $exp(C n)$ by Euler and interpolation.
The resultant of the two projected forms on an arbitrary
linear plane parametrization is a polynomial of degree
$O(n^2)$ in the matrix and the frame vectors.
Real interpolation gives the same type of lower bound
for some bounded $U$ and some pair of vectors in any
fixed small boxes about the desired pair. Change to an
orthonormal basis there and scale each vector by $10^(-5)$.
The resultant changes by the determinant of the variable
substitution to power $k^2$, still an acceptable loss.
This transformation rule follows also by factoring the
binary forms and taking the product of all pair
determinants. Complete the frame with the desired
choice of first direction.

Thus the leading vector is bounded below by $exp(-pp)$
on the complex unit sphere in $CC^2$. For example solve
the Sylvester system to express each degree-$2k-1$
pure power by the leading forms with multipliers of
coefficient norm at most $exp(pp)$. The coefficients of
$A$ itself have bounds $exp(pp)$ by interpolation.
In particular all fibers of $A$ over the unit ball are
in the ball of radius $exp(pp)$, by comparison of the
highest degree and the rest. They are finite by properness
and have degree at most $k^2$ by Bézout.

#pagebreak()
= A fiber estimate

We detail a fact for a holomorphic map $A$ of two
variables proper and finite above a ball of radius
$eta<=1$ about zero. Suppose its preimages there have
norm at most $R_1>=1$, and the degree is at most $m$.
For $A(z)$ and $q$ of norm at most $eta/4$, one has
$
   "dist"(z,A^(-1)(q))
    <= C (m+1) R_1 (norm(A(z)-q)/eta)^(1/m),                quad (18)
$
where $m>=1$. It suffices here to use algebraic
holomorphic functions on the given open sets.

Indeed over regular $y$ take the product of $l(w-z)$ over
$A(w)=y$, for a unit complex linear form $l$. The product
is holomorphic, bounded by $(2R_1)^d$ for the degree
$d<=m$. It extends holomorphically. For clarity, in our
applications the maps are polynomials or regular on an
open finite cover with nonvanishing denominators, then
restricted to the indicated chart. Critical values on the
cover lie in a proper algebraic set by Sard and Chevalley,
as on page twenty of #sr. Thus one can use removable
singularities for bounded holomorphic functions.
At a singular fiber the product takes each factor with
its local degree, by properness and continuity. Here
we use the usual positive local degree at an isolated
holomorphic preimage. This also shows $d>=1$ in (18).
A compact analytic fiber in a complex Euclidean domain
is finite by the maximum principle.

The product vanishes at $y=A(z)$, so Cauchy gives a
bound $C(2R_1)^d norm(A(z)-q)/eta$ at $q$. Choose $l$
so $abs(l(w-z))>=c norm(w-z)/(m+1)$ for all $w$ there,
by sampling a unit row and using a union bound.
This proves (18).

#pagebreak()
= Stability on an angular boundary

Take a radius $30<R_*<40$ avoiding the moduli of
the zeros of $A$ by at least $1/(k^2+1)$. Such a
choice exists by the degree bound. Formula (18) with
$q=0$ gives
$
                norm(A(z))>=exp(-pp) quad (norm(z)=R_*).
$
Indeed the powers and $log R_1$ in that argument are
polynomial. Choose $b$ so large that the error in
(16) is smaller than a hundredth of this bound even
after projection. We can fix $eta>=exp(-pp)$
so that the maps
$
                    z mapsto U P(z,u,v)
$
on the angular ball of radius $R_*$ are proper finite
of degree at most $k^2$ above $B_eta$, for every
$u v=delta$ with $abs(u),abs(v)<=60$. Properness comes
from the angular boundary. The degree bound follows
by homotopy from $A$. On this constraint the maps are
algebraic with the required regular cover, since $u$
never vanishes and (15) is the original finite field
formula with rational transformations, nonvanishing
radicals and nonzero chart denominators.

For $T>=N^C$, fix a generic target $q$ of norm below
$exp(-T)$ so that
$
  Y={U P=q, u v=delta, norm(z)<R_*,
                               abs(u),abs(v)<60}
$
is a smooth complex curve, possibly empty. This follows
by Sard on the chart. At each point of $B_(15)$ on the
constraint with $norm(P)<=exp(-T)$ the curve comes
within distance $exp(-T/N^C)$, by applying (18) on that
very radial fiber. This estimate uses the perturbed
angular map at the precise radius. A fixed approximation
by an angular polynomial would not suffice at this step.

#pagebreak()
= Area through the pinch

The area of $Y$ with $abs(u),abs(v)<=30$ is at most
$C k^2$, independent of $delta$. Both maps to $u,v$
have finite fibers of size at most $k^2$. Hence
$
       integral_Y (Delta_Y abs(u)^2+Delta_Y abs(v)^2)
                     <= C k^2
$
by the area formula. On a complex curve the Laplacian
of the squared modulus of a holomorphic coordinate
is four times the area Jacobian of that coordinate.
Use a smooth cutoff in $(u,v)$ equal to one on the
indicated region and supported on $abs(u),abs(v)<50$.
Its restriction to $Y$ has compact support by angular
properness. The absolute value of its Laplacian is
bounded by a constant times the displayed integrand,
since the coordinate functions are harmonic.
Transfer the Laplacian from $norm(z)^2$ to this cutoff
by integration by parts. We obtain the claim since
$Delta_Y norm(y)^2=4$ and $z$ stays bounded.

For every measure as in (4), now on $CC^4$, it follows
that
$
 nu {y in B_(15): u v=delta, norm(P)<=exp(-T)}
               <= A_0 exp(-T/N^C) quad (T>=N^C).            quad (19)
$
Indeed write $r=exp(-T/N^C)$ for the distance bound
on page thirty-two. Choose disjoint radius-$r$ balls
centered on $Y$ within $r$ of this sublevel. Each has
area on the curve at least $pi r^2$ by the ordinary
monotonicity on page twenty-five of #sr. The fourfold
balls of a maximal family cover the sublevel, so its
measure is at most $C k^2 A_0 r^2$. Adjust the powers.
This estimate is unchanged if the annulus has extremely
large modulus.


#pagebreak()
= Selecting representatives

In both kinds of charts write $y$ for the three or four
variables. On the real cube of coordinate bound four
impose additionally $u v=delta$, $u,v>0$ in the shell.
This gives a compact domain. The coordinate map to
physical space is continuous there. Write $X$ for the
complex ambient space in a box or the smooth complex
hypersurface $u v=delta$ in a shell.

We have, for a single $J_0<=pp$ chosen sufficiently
large for the following bounds,
+ $f<=exp(J_0) norm(P)$ on the real domain,
+ $norm(P)<=exp(J_0)$ including the first two derivatives
  on the complex ball $B_(19)$, using Cauchy, and
+ the tail (5) or (19) on $X inter B_(15)$.

Let $lambda=exp(-J) tau$ with $J<=pp$ sufficiently large
compared to $J_0$. In a shell take
$
 exp(-J_1) lambda<=mu<=2 exp(-J_1) lambda, quad
                       mu^2!=4 delta
$
with $J_1<=pp$ sufficiently large compared to $J_0$.
These choices involve no logarithm of the ratio
$t_+/t_-$. If a witness has $u+v<8mu$, keep $z$ fixed
and increase $u$ to $8mu$, retaining $u v=delta$.
The displacement along the path is at most $16mu$.
It follows that $norm(P)<=lambda/2$ throughout, so
the path stays in the same component. The new coordinates
still have $norm(z)<=1$ and $0<u,v<=1$.

Thus in each chart we have representatives with
$norm(y)<=2$, $norm(P)<=lambda/2$ and, for shells,
$u+v>=8mu$. We use a modified version of the minimum
problem on page nineteen of #ar.

#pagebreak()
= A random energy

Take three real affine functions $b_j (y)$ with values
between $1/2$ and two on the real cube, and a vector
$a$ with $abs(a_j)<=lambda^2/16$. Minimize
$
 E=sum_j b_j P_j^2+lambda^2 y dot y+a dot y
                   +16 lambda^2 (frac(mu,mu+u+v))^2
$
on the relative closure in the domain of the preimage
of each assigned component. Omit the last term in boxes.
At its representative the value is less than
$6 lambda^2$. The tilt anywhere has absolute value at
most $lambda^2$. Thus at every minimum $norm(y)<3$,
$norm(P)<4lambda$, and $u+v>=c mu$ if applicable.
In particular $f<tau$ and each minimum belongs to its
assigned component since that component is relatively
closed in the open sublevel. The minima are distinct,
interior relative to the constraint, and stationary.

In boxes write $G=grad E$. In shells put
$
  D=mu+u+v, quad Z=u partial_u -v partial_v, \
             G=(partial_(z_1) E, partial_(z_2) E, D^3 Z E).
$
The three stationary equations $G=0$ are holomorphic on
the complex ball $B_(18)$ after clearing as displayed.
The barrier makes no contribution to the first two.
In the third it contributes $-32 lambda^2 mu^2 (u-v)$.
In particular on $X$ the zeros never meet $D=0$ by
the choice of $mu$. All these equations and their first
derivatives have bounds $exp(pp)$ independent of the
precision. In a shell append the equation $u v-delta=0$
to give the square system $cal(G)$, writing
$cal(G)=G$ in boxes.

#pagebreak()
= Two genericity requirements

Choose $a$ uniformly in its cube, independently of the
affine functions. With probability at least $3/4$ we
have at every selected minimum
$
              abs(det D_y cal(G))>=exp(-pp) lambda^11.
                                                               quad (20)
$
In a box the area formula applied to the map prescribing
the tilt from a stationary point gives this already with
$c lambda^6$, as on page twenty of #sr.

In a shell use the argument on page twenty of #ar.
On $u>=c mu/2$ fix the fourth tilt and solve the three
rows for the first three. Their derivative in these
parameters is diagonal with entries $1,1,D^3 u$.
The three-volume on the real constraint within the cube
is absolutely bounded since the hyperbola is monotone.
By the area formula the exceptional tilts with tangential
Jacobian of the prescribing map below $c_1 lambda^6$ have
probability at most $C c_1$. Likewise use the fourth
instead of the third when $v>=c mu/2$. Differentiating
the prescribing identities along the constraint and
appending the normal equation gives the bound, since
$D>=mu$ there and the normal has length at least $c_2 mu$.

We can also assume that every complex zero of $G$ on
$X inter B_(16)$ is simple, and the first row $G_1$
defines a smooth complex surface $V$ there. Indeed on
$X$ the functions are algebraic, regular on an open
finite cover as on page thirty-two. For $G_1$ vary
the first tilt. For $G$ work off $D=0$ in shells and
solve for three tilts, fixing the fourth. Apply Sard
and Chevalley as on page twenty of #sr. Exceptional
complex values lie in a proper algebraic set, hence
their real members are null. These conditions hold
almost surely for fixed affine functions.


#pagebreak()
= Bounding surface volume

The four-volume on $V$ satisfies (4) with $A_0<=pp$.
To see this use the area formula on the projections to
pairs of complex coordinates. Their real Jacobians sum
to one by Cauchy–Binet on a complex tangent frame. In a
box those fibers are cut by one equation in a disk.
In a shell the projection to $u,v$ has rank too small
to contribute. Fixing one angular and one radial
coordinate again gives one equation on a disk. Fixing
both angular coordinates gives one equation on the
round annulus
$
                abs(u)^2+delta^2/abs(u)^2<16^2-norm(z)^2 ,
                        quad v=delta/u ,
$
when nonempty.

Each scalar equation in these coordinates is a sum of
at most $pp$ terms with rational squares of degree at most
$pp$. Indeed the first row is one derivative of a sum of
weighted squares, with a linear polynomial added. In
a shell use $t=t_+ u$. Each component of $P$ is the
original sum of $n$ radical terms with the monomial
factor $t^(-l)/a$ of page twenty-eight and the angular
matrix, whose entries are rational functions times
a power of $sqrt(W)$ of order $O(n)$. This representation
holds on $X$ by (15), with holomorphic terms on these
domains. Products and one angular derivative retain
the required form, independently of the coefficients.
The same holds on angular lines for fixed radial
coordinates.

At each regular value of a projection no nonempty
fiber can contain an identical-zero disk or annulus.
The univariate estimate on page three, with the linear
degree factor of page eleven of #ar, therefore gives
a polynomial bound per fiber. Each projected ball has
volume $O(r^4)$ for its radius $r$, as required.

#pagebreak()
= Making the first row visible on every radius

We specify the distribution of the $b_j$.
Take an angular point $z_*$ in the real unit ball in
a shell with
$
             norm(grad H(omega(z_*)))>=exp(-pp).
$
Indeed restriction of a homogeneous polynomial of
degree $k$ to $omega(z)$ controls all its coefficients
by ordinary interpolation and homogenization with
loss $exp(C(k+1))$. Use the normalization of $H$.
In boxes use center zero. Center the affine
parametrizations at $(z_*,0,0)$ or at zero respectively.
Take independent uniform parameters in intervals of
radius $10^(-3)$ about one for the values, and about
zero for the slopes. In a shell reduce the two radial
slope radii to $exp(-J_2)$ with $J_2<=pp$ sufficiently
large. The bounds on the real cube on page thirty-five
hold.

First set the radial slopes to zero and $P=grad H(omega)$
in the shell formula for $G_1$, omitting the tilt and
the $lambda^2$ term. At $z_*$ the coefficient of some
first angular slope in this expression is the square
of a component of the displayed gradient, at least
$exp(-pp)$ in modulus. Thus with probability at least
$7/8$ the value is bounded below in modulus by $exp(-pp)$,
uniformly in the radial coordinates. Call this the
good event. In a box take the whole sample space.

By taking $b$ in $B=N^b$, then $J_2,J$ sufficiently
large, the bound persists, with a factor two, on
restoring all the terms. The estimates determining
the initial lower bound use only $H$ and the frame
ranges, independently of $b$. Thus on the good event
$
       abs(G_1 (z_*,u,v))>=exp(-pp)
                    quad (u v=delta, abs(u),abs(v)<=17).
                                                               quad (21)
$
Here we use the extension of the angular coefficients
of $P$ to large fixed disks.

#pagebreak()
= Radial exceptions

On the good event the surface in a shell satisfies,
for all $T>=N^C$,
$
  "vol"_4 {y in V inter B_(13):
       min(abs(D),max(abs(u),abs(v)))<=exp(-T)}
           <= exp(-T/N^C).                   quad (22)
$
To check this, consider the radial coordinates in $B_(13)$
on the constraint. Those with both small are in a disk of
radius $C exp(-T)$ in $CC^2$. For the other case
$
       abs(u^2+mu u+delta)<=13 exp(-T).
$
Thus $u$ is within $4exp(-T/2)$ of one of two roots,
and $v$ is then fixed to the same accuracy by the small
sum condition. We get a fixed number of radial sets
of diameter $C exp(-T/2)$. Use a point of each
nonempty set on the constraint as reference.

At each such reference, $G_1$ as a function of $z$ is
of size at most $exp(pp)$ even on $norm(z)<=80$.
This uses the angular formula and (16), without the
radial barrier. It has the lower bound (21) and the
line valence from page thirty-seven on these larger
disks. Apply the disk estimate on page twenty with
radius forty. The surface points above the radial set
have first row at its reference of modulus at most
$exp(-T/3)$, by the derivative bounds.
Thus for $r=exp(-T/3)$ their angular coordinates are
covered by at most
$
                        r^(-4) exp(-T/N^C)
$
balls of radius $C r$. Since the radial diameter is
smaller still, the surface volume bound proves (22).
In particular the estimate is uniform even when the
two roots of the quadratic are arbitrarily close.

#pagebreak()
= The remaining small-ball estimate

At a fixed complex point on $X inter B_(14)$ vary
the affine coefficients of $b_j$ for the largest
$abs(P_j)$ there. Let $v_0$ be the column of their
affine map to $G$ for the constant coefficient.
In a shell subtract the respective centered coordinates
times $v_0$ from the other columns. The resulting
vectors are $P_j^2$ times
$
   e_1, quad e_2, quad D^3 u e_3, quad -D^3 v e_3.
$
In a box one obtains just the coordinate frame, times
$P_j^2$. Thus some triple of the original columns has
complex determinant of modulus at least
$
                  c norm(P)^6 abs(D)^3 max(abs(u),abs(v))
$
in a shell, dropping the radial factors in boxes.
Its real three-volume is at least this large by successive
orthogonal projections. Comparing the volume in these
three real parameters with an image ball gives
$
  "Prob"(norm(G)<=epsilon)
     <=frac(exp(pp) epsilon^3,norm(P)^6 abs(D)^3 max(abs(u),abs(v)))
                                                               quad (23)
$
with the same convention. The prefactor includes all
slope radii. We apply this under the original law, even
when bounding the probability of an event intersected
with the good event.

It follows that
$
 av [1_("good") integral_(V inter B_(13)) log^+ frac(1,norm(G)) dif V]
                 <=pp.                                     quad (24)
$
This is independent of the chosen $tau$. We verify
the summation on the next page. In particular no
probability that a representative lies at a specific
angle or radius will be needed.


#pagebreak()
= Summing the surface logarithm

Let $T>=N^C$ with sufficiently large $C$. On the
good event we bound the part of $V inter B_(13)$ where
$norm(G)<=exp(-T)$. Discard points with
$
                      norm(P)<=exp(-T/20)
$
and, in a shell, points with
$
             min(abs(D),max(abs(u),abs(v)))<=exp(-T/20).
$
Their combined four-volume is at most $exp(-T/N^C)$
deterministically by (5), (19), (22) and the volume
bound on $V$, with adjusted powers. In (5) use the
fixed rescaling on page twenty-four.

Take a net on $X inter B_(13)$ of spacing
$r=exp(-T-J_3)$ where $J_3<=pp$ is sufficiently large
for the derivative bounds. At most $C r^(-6)$ points
suffice even in shells. Indeed the parts with $abs(u)>=abs(v)$
and the reverse are bounded Lipschitz graphs in three
complex variables. For the first use $v=delta/u$ with
$abs(u)>=sqrt(delta)$ and subtract the two fractions
directly, and for the other exchange coordinates.

If a net ball meets the remaining part, all lower bounds
in the two displays persist up to a factor two at its
fixed center, and $norm(G)<=2exp(-T)$ there. By (23)
the probability of this is at most
$exp(pp-3T+10T/20)$. The cost per ball in four-volume
is at most $pp r^4$, so the total expected cost is
at most $exp(-T/3)$ with the power in the threshold
chosen sufficiently large. Integrating the combined
tail bound, with the total volume estimate for smaller
$T$, proves (24).

#pagebreak()
= A curve through the representatives

The last two steps follow pages twenty-three to twenty-five
of #sr. We give the details that matter in the charts
considered here. Choose an independent uniform complex
unit row $l$ and cut the surface $V$ by $l G=0$.
This gives a smooth curve $Y$ almost surely. At $G=0$
use simplicity and independence from the first row,
else use Sard with the row parameters. As usual one can
sample unrestricted Gaussian rows and then normalize.

In distributions on $V$ we have
$
                     Delta_V log abs(l G)=2pi [Y] .
$
Here the right side uses induced area. This follows
by integration by parts around the simple divisor, as
in #sr, or by the local holomorphic coordinate formula
for the logarithm. Test against an ambient nonnegative
smooth cutoff equal to one on $B_(10)$ and supported
in $B_(13)$. Its intrinsic Laplacian is absolutely bounded
because ambient coordinates are harmonic on the complex
surface. For each fixed nonzero $G$,
$
          av_l abs(log abs(l G))<= C+abs(log norm(G))
$
by unitary invariance and the bounded density of the
first coordinate. The zeros of $G$ have zero surface
volume. Thus (24), the surface volume bound and
$norm(G)<=exp(pp)$ give
$
                 av [1_("good") "area"(Y inter B_(10))]<=pp .
$
Measurability throughout follows from local implicit
charts in smooth families, using a countable partition.
The good event has probability at least $7/8$ and (20)
holds with probability at least $3/4$. Hence Markov's
inequality gives a single good choice with both (20)
and area at most $pp$.

#pagebreak()
= The linear count

Every selected minimum $y_i$ lies on this curve inside
$B_3$. Here we are counting one minimum per *assigned*
component, using the actual stationary equations in
all variables. On the ambient ball $B_(10)$ set
$
      M_i (y)=integral_0^1 D cal(G)(y_i+t(y-y_i)) dif t.
$
The square system on page thirty-five is holomorphic
in the ambient variables with derivative bounded by
$exp(pp)$. In particular in shells we use the Laurent
splitting on page twenty-nine, and integrate along
ambient segments even when they leave $X$.
The functions
$
           frac(det M_i (y),det D cal(G)(y_i))
$
interpolate the point masses on the selected set since
$M_i (y_j)$ kills $y_j-y_i$. By (20) their moduli are
bounded on the ball by
$
                    exp(pp+11log(1/tau)).
$
Apply the curve interpolation bound on pages twenty-four
and twenty-five of #sr to their restrictions. The same
bound holds with points in $B_3$ instead of $B_2$.
Indeed in the determinant comparison there use
$9S$ in place of $4S$ in the lower bound, still smaller
than $18S$ in the upper bound. Thus these functions on
a curve of area at most $pp$ give at most
$
                   pp (1+log(1/tau))
$
assigned points. The number of pieces was polynomial.
The original finite selection was arbitrary, proving (1).

The analytic bound makes no isolation assumption. It
controls how many different components can contain zeros,
while the arithmetic argument pays separately for mergers
at very small field values. This remaining cost in (2)
is where both the exponential degree and the height of
the input still enter.


#pagebreak()
= Appendix · Components reaching a lower threshold

There is a strengthening matching the threshold convention
in #cd. With the same hypotheses as (1), even the number
of connected components of ${f<tau}$ meeting
${f<=tau/16}$ is at most
$
                        C n^C (1+log(1/tau)).              quad (25)
$
We prove this separately, to keep the argument for (1)
independent of relative errors between two nonzero
thresholds. We use the same chart decomposition on
a finite set of witnesses with $f<=tau/16$, including
the intervals with a nonvanishing leading harmonic.
The stationary selection needs a variable tolerance.

In ordinary charts take the centers among the witnesses.
In the coordinates of page twenty-four before strength
normalization put $K=d(0) S(0)$, $M$ the real unit-ball
maximum of $norm(F)$, and
$
                   P=F/M, quad c=tau K/M .
$
Use the same fixed rescaling for $P$ as before.
Then $M<=C K$ by the witness at zero and the derivative
bound of page twenty-four. Increasing the absolute
clearance in units of the box size, $d S$ throughout
the real domain differs from $K$ by at most one percent.
If $c>=2$ this whole domain is accepted, meaning
$f<tau$, so at most one component is represented.
Otherwise $c$ is bounded above, bounded below by an
absolute multiple of $tau$, and
$
          0.9 norm(P)/c <= f/tau <= 1.1 norm(P)/c.         quad (26)
$
In particular every witness has $norm(P)<0.07 c$.
The ordinary tail estimate stays the same.

#pagebreak()
= The radial tolerance

For a shell interval and angular patch as on pages
twenty-seven to twenty-nine put $rho=norm(omega(0))$,
and use
$
   P=frac(F(t omega),a t^l), quad
   c(t)=frac(tau,a t^l) (frac(Q,(t rho)^2)+t rho O).
$
We now omit the angular change of outputs of page
twenty-eight. For real $t$ comparable to a radius in
this interval, say by a factor of twenty, (26) holds
with $c=c(t)$ on the real angular square of coordinate
bound four. Indeed $norm(omega)$ differs from $rho$ by
less than a thousandth in relative terms. The inner
distances divided by $t norm(omega)$ and the outer
ones divided by $R_i$ differ from one by at most
$100 exp(-B^2)$, with $B$ sufficiently large. The same
inner estimate applies to the nearest distance.
This proves (26), including when either group has only
zero strengths.

For an outer leading layer of degree one $P$ is a
constant unit vector up to the error of page twenty-seven.
For an inner leading layer of degree zero or one, put
$k_0=rho^(-2)$ or $rho^(-3)$, respectively. Then
$
                     0.9 k_0<=norm(P)<=2.1 k_0.
$
Indeed for degree zero use the radial vector over
$norm(omega)^3$. For degree one the matrix is a scalar
$norm(omega)^(-3)$ times a real matrix with singular
values $2,1,1$ on a unit gradient. Take $k_0=1$
in the constant outer case. A witness forces
$c(t)>=10 k_0$. All such radii in the comparable range
are accepted throughout the angular patch by (26).
They form at most two intervals, since $c$ is a sum
of two nonnegative monomials, convex in log radius.
Thus these cases cost just a bounded number of components
per patch.

#pagebreak()
= Bounds for both radial variables

For the other layers, (26) still holds, and throughout
the comparable range on the real domain
$
                  c(t)>=exp(-pp) tau .
$
This follows from the direct leading-size comparison
of page twenty-eight. Moreover $P$ has an upper bound
$exp(pp)$ by (15) and dominance. Thus above a threshold
$c(t)>=exp(pp)$ chosen sufficiently high, all angles
in this patch are accepted. Again these radii form at
most two intervals. We may discard all components with
such assigned witnesses, paying at most two per patch.

Use the extremes $t_-,t_+$ of the remaining witnesses
in the patch for the pinched coordinates. All radii
between those extremes, extended by a factor of four
in each direction, are in the comparable range by the
interval property. The two terms of $c(t)$ are separately
bounded by $exp(pp)$ at both endpoints, by nonnegativity.
Thus they extend to an ambient polynomial $c(y)$ in
$u,v$, using $t=t_+ u$ for nonnegative powers and
$1/t=v/t_-$ for negative powers. All exponents have
magnitude $O(n)$ and we have bounds $exp(pp)$ also on
the fixed complex extension domains.

Extend $P$ itself as on page twenty-nine. Estimate (19)
still holds, since the omitted angular matrix has norm
at most $exp(C n)$, and the proof uses the constraint
only. Similarly the lower point on page thirty-eight
can be chosen with $norm(z_*)<=1/10$ for the leading
angular vector before the change. Use interpolation
on this smaller fixed ball and invertibility of the
angular matrix. We have obtained a common setup
(26) on the real domains with
$
              100 lambda<=c(y)<=exp(pp), quad
                      lambda=exp(-J) tau ,
$
for sufficiently large $J<=pp$. For boxes take $c(y)$
constant.

#pagebreak()
= A relative minimum problem

Use $mu$ in a shell as on page thirty-four. In addition
exclude the finitely many choices for which the complex
radial constraint contains a point with
$
                      c(y)=0, quad mu+u+v=0 .
$
Indeed $c$ on that constraint is a nonzero Laurent
polynomial of one variable, by its positive values.
The pinch adjustment of page thirty-four now preserves
$norm(P)<=0.08 c(y)$ along the path. Both $P$ and $c$
change by at most $lambda/10$ by choosing $J_1$ sufficiently
large for their derivative bounds.

Use $y_0=0$ in boxes and $y_0=(z_*,0,0)$ in shells.
Replace the energy of page thirty-five with
$
 sum_j b_j P_j^2+a dot y+
 frac(c(y)^2,50) (norm(y-y_0)^2-8+16 (frac(mu,mu+u+v))^2).
$
The barrier is again omitted in boxes and the norm
squared uses polynomial continuation. Use the same
tilt cube and coefficient distributions. At a witness
after adjustment, $norm(y-y_0)^2<=4$ and the positive
barrier in parentheses is at most $16/81$. Thus the
energy is strictly negative, using
$2(0.08)^2+10^(-4)<(4-16/81)/50$.

At any minimum on the corresponding closure the energy
is then negative. Since $abs(a dot y)<=lambda^2$, this
gives
$
 norm(y-y_0)^2+16 (frac(mu,mu+u+v))^2<=8.005, \
                frac(norm(P)^2,c(y)^2)<=2(8/50+10^(-4)).
$
Hence $norm(y)<3$, $f<tau$ by (26), and in shells
$u+v$ is at least an absolute multiple of $mu$.
The minima are interior, stationary and distinct
as before.

#pagebreak()
= The same precision loss

Take the same three stationary rows and square system.
Only the following details need to be checked to apply
pages thirty-six to forty-three.

+ Since $c$ is independent of the angular coordinates,
  the angular equations have no barrier denominator.
  At $z_*$ the derivative of the new penalty with
  respect to the first angular coordinate is exactly
  zero. Thus (21) and the radial exceptional estimate
  apply without any change to the random slope argument.
+ With $D=mu+u+v$, the contribution of the barrier to
  the third stationary row on a shell is
  $
    frac(16mu^2,50)
       (D Z(c^2)-2c^2(u-v)).
  $
  It does not vanish on $D=0$ on the constraint by
  our exclusions. All extended stationary equations
  still have bounds $exp(pp)$ including their first
  derivatives. On the constraint the additional terms
  have polynomial rational degree. Thus the regularity
  and univariate arguments apply as stated.
+ The tilt columns and affine-coefficient columns are
  unchanged for the new $P$. Consequently (20) and
  (23) hold with the same powers. Estimate (24) follows
  from the same tails and integration, and the
  determinant interpolation uses the same $lambda$.

This proves (25), including the cases in which no exact
zeros are selected. In particular all these bounds are
independent of the number of radial scales between the
smallest and the largest site separations. The
dependence on precision is still linear. The proof
does not estimate the number of components containing
zeros uniformly as $tau$ tends to zero.
