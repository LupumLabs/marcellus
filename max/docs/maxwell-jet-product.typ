#set document(title: "Transverse jet minors under products and changes of coordinates")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let pair = link("maxwell-transverse-pair.typ")[transverse pair]
#let inv = link("maxwell-jet-invariant.typ")[single contact test]
#let deg = math.op("deg")

= Products of transverse tests

Suppose several lists of analytic functions can each
be tested in two transverse variables. We want one
list small wherever *any* of the original lists is
small. A natural choice is the list of all products
of one function from each list. We show that it
still admits a transverse test, with polynomial
loss in the jet order and logarithmic precision.
The input planes may differ. Even the coordinates
in which we chose the planes may differ by
nonlinear analytic changes.

The tests are large minors of the matrices used
in the #pair and the #inv. The proof needs only
finite jets. It uses no assumptions about the number
of equations beyond the input minor tests.

Two steps are useful separately.

+ Given tests on different planes, find a single
  frame and make relations for each of its two
  coordinates. At a suitable scale the relations
  are very close to monomials. Their products give
  the required minors.
+ After a change of coordinates the old plane can
  become curved. Use a finite map over a small disk
  in a third variable. Cut its fibers by a generic
  linear form in the new coordinates. A product
  over the fiber detects a transverse plane without
  any separation between sheets.

This is a local statement. It does not give one
frame with a uniform lower bound over a whole set
of moving centers.

#pagebreak()
= A test on a plane

Write $N_j=binom(j+2,2)$. Center all coordinate
systems at zero in $CC^3$. Use ordinary monomial
coefficients. For a list $u$ of holomorphic germs
and a matrix $E$ with three rows and two columns,
take the matrix with columns the coefficients in
two variables $y$, through degree $q$, of
$
            y^beta u_l (E y), quad abs(beta)<=q .            quad (1)
$
Rows run through all monomials in this degree range.
A frame is such an $E$ with orthonormal columns
in the Hermitian metric. We specify when a real
frame is required.

Fix integers
$
       K>=1, quad Q>= K(K+6), quad 1<=s<=10, quad 1<=a<=100 .
$
Take $s$ lists $u_i$ in common coordinates $z$.
For each list choose any invertible holomorphic
change of coordinates
$
              z=Z_i (x), quad x=X_i (z)
$
fixing zero, including the identity. Assume that for
some frame, possibly complex and different for every
list, (1) for $u_i compose Z_i$ through degree $Q$ has
a minor of size $N_Q-K$ and modulus at least
$exp(-H)$, $H>=1$.

The output list consists of
$
            (product_(i=1)^s u_(i,l_i) (z))^a                quad (2)
$
over all choices of one entry per list. In particular
a test on this list applies if we instead allow $a$
independent choices of each entry in the product.
The bound is for the stated generators. A change
of generators could affect their coefficient sizes.

#pagebreak()
= Product theorem

Set
$
 d=2K^2, quad K_0=binom(2d,2), quad b=1+(a-1) N_Q, \
 M=s b K_0, quad K'=binom(2M,2), quad
           Q'=10^6 (K'+2)^2 .
$
Use $q_*=max(Q,Q')$. Assume coefficients of the
lists and both directions of the coordinate changes
through degree $q_*$ have modulus at most $exp(H)$.
The assumption on the lists can be in either of
their coordinate systems.

*Theorem.* In a real frame, (1) for (2) through
degree $Q'$ has a minor of size $N_(Q')-K'$ and
modulus at least
$
                     exp(-(Q+2)^C H)                         quad (3)
$
for an absolute $C$. Its rows are all those of
degrees $2M-1,...,Q'$. One can use a fixed grid of
polynomially many frames, independent of all the
germs. Nonvanishing holds on an open dense set
of real frames.

The same conclusion holds with $b=a$ if independent
choices are allowed. With identity changes we can
also take $K_0=K$. For these improvements, if
$Q>Q'$ the lists need only be bounded through
degree $Q$ as in the definition of $q_*$.

For example, for independent choices with coordinate
changes $K'=O(K^8)$. The constants in these powers
are deliberately loose. The precision cost is linear
in $H$ even when the changes have coefficients or
inverse linear parts as large as $exp(H)$.

#pagebreak()
= Conventions for the proof

Write $P$ for upper bounds of the form $(Q+2)^C H$
with variable absolute $C$. A visible lower bound
means $exp(-P)$. At a fixed number of stages we
can enlarge $C$. In particular, multiplying a
polynomial number of quantities between $exp(-P)$
and $exp(P)$ retains bounds of that form. Every
degree, matrix dimension and jet order below is
bounded by an absolute polynomial in $Q+2$.

Retain just the entries used by the witness columns
of each list. There are at most $N_Q$ retained entries
per list. An output minor for this smaller family
is also one for the original family. All lists
below use the retained entries.

The coefficients of a product of polynomially many
jets with coefficient sums at most $exp(P)$ have
sum at most $exp(P)$ after increasing the exponent.
The same estimate holds for a composition of jets
of these degrees, with the inner map centered at zero.
This justifies either choice of input coordinates
for the bounds. In particular the lists expressed
in the old coordinates $x$ have coefficients at
most $exp(P)$.

All statements about Taylor polynomials can use
polynomial representatives. For instance, replacing
a coordinate change by its jet of degree $q_*$ gives
an invertible germ with the same inverse jet in
that range, by composition. There is no need for a
uniform bound on the unknown remainders of the
original germs.

#pagebreak()
= Simultaneous frames

Consider any bounded number of lists of the above
sizes and precisions, each with a minor of (1) of
visible modulus at some complex frame. Allow any
of our polynomial orders. We claim that one real
frame works for all of them, possibly with different
minors of the same sizes.

For one witness minor, its determinant is polynomial
in the six entries of $E$, of degree at most $q N_q$.
Its coefficients and first derivatives on bounded
cubes have size at most $exp(P)$, by substitution
and determinant expansion. Since the entries of
the complex frame have modulus at most one, some
coefficient has visible modulus. On every real
cube of visible side length in a fixed bounded box,
the maximum modulus is then visible. Indeed
interpolate on tensor grids of degree plus one
equally spaced nodes in each variable. The one
variable Lagrange factors have coefficient sums
at most $(C(D+1)/rho)^D$ in degree $D>=1$ and
side length $rho<=1$.

Start in a fixed small cube about the first two
coordinate vectors, so the two columns remain
well conditioned. For the first polynomial choose
a point of visible modulus, then a smaller cube of
visible side where this persists by the derivative
bounds. Repeat for the remaining polynomials.
There are at most ten repetitions, so the lower
bounds remain visible. We obtain a real pair of
columns $E A$ with $E$ a real frame and $A$ a real
two by two matrix of bounded norm and bounded inverse.

#pagebreak()
= Orthonormalization and a grid

Substituting $y mapsto A y$ on polynomials through
degree $q$ gives an invertible matrix with it and
its inverse bounded by $exp(P)$. The coefficient
matrix (1) at $E A$ is obtained from that at $E$ by
this substitution on the output and inverse
substitution on each block of monomial multipliers.
This follows by substitution in the product and
truncation at degree $q$. Cauchy–Binet, with
at most $exp(P)$ summands of multipliers bounded
by $exp(P)$, passes the visible minor bounds to
$E$. These operations preserve each degree on
the rows. In particular, if all rows of prescribed
degrees were used, the new minor can use those
same rows.

A single nonzero witness at a real frame suffices
for an open dense nonvanishing statement, by real
analyticity on the connected rotation group.
For a quantitative finite choice apply Fourier
inversion to the minor in Euler angles, as in
the #pair. The trigonometric degree in each of
the three angles is at most $q N_q$. On a product
grid with $2q N_q+1$ equally spaced angles per
coordinate the maximum modulus is at least the
continuous maximum divided by the grid size.
One can likewise use the product of simultaneous
witness minors, adding the degree bounds.
Only the output grid is needed for (3).

We next describe the two linear algebra steps
linking minors and relations.

#pagebreak()
= From a minor to relations

Suppose at order $q$ a list $v$ on a plane has an
$(N_q-L)$-rowed minor of visible modulus, $1<=L<=q$.
For each of the two coordinates there is a relation
$
        p_j (y_j)=sum_l B_(j l) (y) v_l (y)
                          mod (y_1,y_2)^(q+1),               quad (4)
$
where $p_j$ has degree at most $L$ and maximum
coefficient modulus one. The polynomials $B_(j l)$
can have degree at most $q$ with coefficient sums
at most $exp(P)$.

Indeed the span of the chosen columns in the
truncated ring meets the space of polynomials in
$y_j$ of degree at most $L$ in positive dimension,
by adding dimensions. Normalize a nonzero element.
On the chosen rows solve for its coefficients in
the column basis. The inverse is bounded by $exp(P)$
by cofactors and the given minor.

For use in the other direction, take relations
at order $q$ of the form
$
        p_j (y_j)=sum_l B_(j l) (y) v_l (y)
                          mod (y_1,y_2)^(q+1),               quad (5)
$
understood as follows. We now need $q_1>=q$,
$1<=L<=q$, and only require the displayed equality
through $q$. The polynomials $p_j$ have degree at
most $L$ with maximum coefficient between $exp(-P)$
and $exp(P)$. Coefficients of the list and the
multipliers through $q_1$ are bounded by $exp(P)$.
All these orders are polynomial in $Q+2$.

#pagebreak()
= A scale with one dominant term

Choose $rho=exp(-t)$ with $t$ large of size at most
$P$ so that after the substitution $y mapsto rho y$
and separate scalar multiplications, both right
sides of (5) become arbitrarily close to pure
monomials $y_j^(d_j)$, $0<=d_j<=L$, through degree
$q_1$. More precisely the error in coefficient sum
can be made at most $exp(-P_0)$ for any prescribed
$P_0$ of the allowed scale. The normalizing scalars
have absolute logarithms of their moduli at most $P$.

To see this take the largest weighted coefficient
$abs(c_h) rho^h$ for each $p_j$. The logarithms of
the nonzero weighted coefficients are lines in $t$
of distinct integer slopes within each polynomial.
For each pair avoid the interval of length at most
$2B$ where the logarithms are within $B$, for
$B$ large compared with $P_0$ and all earlier bounds
on logarithms of coefficient sums. There are at most
$2(L+1)^2$ intervals, so one can take
$
                  B<=t<=10(L+1)^2 B .
$
Divide by the selected coefficient including its
power of $rho$. Its modulus is at least
$exp(-P) rho^L$ using the earlier coefficient bound.
Errors in degrees above $q$ gain at least
$rho^(q+1-L)$, enough since $q>=L$.
This proves the claim.

If $q_1>=2L-1$, use all rows of degrees $2L-1,...,q_1$.
Every such monomial is divisible by one of the two
pure powers. Multiply the corresponding normalized
right side by the required monomial. This gives
a matrix on the selected rows differing from the
identity by at most $exp(-P_0)$ in column sum norm.

#pagebreak()
= Recovering the minor

For $P_0$ sufficiently large this matrix has an
inverse of norm at most two. Each column is obtained
from (1) for $v$ at scale $rho$ by linear combinations
whose coefficient sums are at most $exp(P)$, using
the scaled multipliers and the normalizations.
Hence the indicated rows of (1) have a right inverse
of norm at most $exp(P)$. Expanding the determinant
of the identity by columns gives a minor of visible
modulus on those rows. The passage from $v_l (y)$
to $v_l (rho y)$ multiplied the entries in row
$alpha$ and column $(l,beta)$ by
$rho^abs(alpha) rho^(-abs(beta))$. Undoing these
row and column factors preserves visibility. The
number of omitted rows is $binom(2L,2)$.

= Why change coordinates before multiplying

We will first prove that after one analytic coordinate
change each input list admits a visible minor at
order $q_*$ with exactly $K_0$ omitted rows. The
frame is allowed to be complex. This step can be
skipped for identity changes by using the original
minors at order $Q$ with $K_0=K$.

There is a reason to keep freedom in the new plane.
In old coordinates $(y_1,y_2,t)$ the list
$(y_1,t-y_2^2)$ cuts out a double point on $t=0$.
After replacing the last coordinate by $t-y_2^2$
the corresponding tangent plane gives a line of
zeros. The following argument chooses a new plane
through a product over a finite family.

#pagebreak()
= A finite family over a disk

Fix one input list and write $Z$ for its coordinate
change from $x$ to $z$. Use polynomial representatives
through $q_*$ of $Z$ and the list in $x$. Complete
the old complex frame to a unitary basis $(E,e)$.
Apply (4) at $q=Q,L=K$ on $x=E y$. Extend the two
right sides to the three variables $x=E y+e t$,
using the same multipliers in $y$ and the full list.
Use the previous scaling argument on $t=0$,
to an order covering the full degrees of these
polynomial products. This order can be taken as
$q_*+Q$. We obtain a pair $f,g$ of polynomial
combinations of the old list in coordinates
$
                  x=rho E y+e t .
$
On the closed unit bidisk at $t=0$ they differ
from $y_1^i,y_2^j$, respectively, by at most
$1/100$, with $0<=i,j<=K$. All coefficients and
multipliers are bounded by $exp(P)$.

If one exponent is zero, the constant coefficient
of a combination has visible modulus. Some input
entry then has visible constant coefficient.
Such an entry is a unit with inverse coefficients
through $q_*$ bounded by $exp(P)$, by a finite
geometric series. This works also in new coordinates
and supplies all the required rows. Thus assume
$i,j>=1$.

The choice of $rho$ can be made small compared
with a visible neighborhood of invertibility of
$Z$. Indeed on a sufficiently small ball of visible
radius the derivative of $Z$ differs from its value
at zero by at most half the least singular value
there. This follows from the polynomial bounds
and the inverse linear part.

#pagebreak()
= Target values

Shrink the disk in $t$ to a visible radius $delta$
so the above bidisk times this disk lies in the
neighborhood just chosen in $x$. There
$
                  norm(Z(x)) >= exp(-P) norm(x),             quad (6)
$
by integrating the derivative error. We can also
arrange, on the closed product, that $f,g$ still
differ from the two pure powers by at most $1/10$.
Indeed the polynomial coefficients and degrees
give derivative bounds $exp(P)$.

For $lambda=(lambda_1,lambda_2)$ of maximum norm
below $1/4$, consider
$
                       (f,g)=lambda .                       quad (7)
$
For every $abs(t)<delta$ there are precisely
$D=i j<=K^2$ solutions in the unit bidisk counted
with multiplicities. The straight homotopy from
the pure powers to $(f,g)-lambda$ has no zero on
the bidisk boundary. Each zero set is compact in
the open bidisk, hence finite by the maximum
principle on analytic sets. Conservation of local
holomorphic degree gives the count.

Consequently $(y,t) mapsto (f,g,t)$ is proper and
finite over these parameter disks in the indicated
domain. A product over the solutions of (7) of
the values of any holomorphic function of $y,t$
is holomorphic in $(lambda,t)$, using multiplicities.
Indeed off the critical values it is a symmetric
function on a finite covering. The critical values
are a proper analytic subset by proper mapping
and Sard's theorem. Local boundedness and removability
give the extension. Conservation of number in small
disjoint neighborhoods of a fiber gives the stated
values there. This argument works also with
additional holomorphic parameters in the function.

#pagebreak()
= Cutting by a new plane

Take a linear form
$
               L(z)=z_3+alpha z_1+beta z_2,
             quad abs(alpha),abs(beta)<=1 .
$
Write $W(y,t)=Z(rho E y+e t)$. For $abs(mu)<1$ put
$
 R(t,lambda,mu)=
     product_((f,g)=lambda) (L(W(y,t))-mu) .                  quad (8)
$
The product is over the bidisk at that $t$. It
is holomorphic and bounded by $exp(P)$ uniformly
in the choices of $L$.

Choose a positive $t_0<delta/4$ of visible size,
to be specified below. At $t=t_0,lambda=0$ every
$W$ in the product has norm at least
$exp(-P) t_0$ by (6) and unitarity. There is a
choice of $alpha,beta$ such that
$
           abs(L(W)) >= norm(W)/(100(D+1))
$
at all these points. Indeed if both first coordinates
are smaller than $norm(W)/4$, the last coordinate
already suffices by the triangle inequality.
Otherwise choose the parameters independently
uniform in the unit disk and condition on all
but one with coefficient at least $norm(W)/4$.
The excluded disks have total probability below
one by summing over the $D$ points. Thus
$
              abs(R(t_0,0,0)) >= exp(-P) t_0^D .            quad (9)
$
The exponent here is independent of $t_0$.
By Cauchy the terms above degree $2D$ in
$R(t,0,0)$ at $t_0$ have sum at most
$2 exp(P)(2t_0/delta)^(2D+1)$. We can take $t_0$
so small, still visible, that this is below half
the right side of (9).

#pagebreak()
= Degree of the cut

It follows that some coefficient through degree
$2D$ of $R(t,0,0)$ has visible modulus. On a
circle of visible radius $sigma<delta/4$ one of
these terms dominates the sum of all others by
a factor at least two. Indeed use the separation
of logarithmic lines on page eight for the first
$2D+1$ coefficients. For the tail use Cauchy
on radius $delta/2$ and start the logarithmic
scale large compared with
$(2D+1) log(2/delta)$ and the earlier logarithmic
bounds. Then $abs(R(t,0,0))$ has a visible lower
bound on that circle. Its number of zeros inside
is at most $2D$.

By Cauchy in the last three parameters the boundary
gap and count persist for $norm(lambda),abs(mu)<eta$
with $eta$ of visible size. On this parameter domain
the map
$
                (y,t) mapsto (f,g,L(W))                      quad (10)
$
in the unit bidisk times $abs(t)<sigma$ is proper
and finite. The $y$ boundary is excluded by (7)
and the $t$ boundary by (8). Every fiber has at
most $2D$ distinct points. To see the last bound,
at each fixed $t$ giving a zero of (8), separate
the finitely many points of (7) by neighborhoods.
The local products in these neighborhoods are
holomorphic in $t$ near that value, by the argument
on page eleven. Each point also satisfying $L(W)=mu$
therefore contributes at least one to the order
of the zero of (8).

The total multiplicity is also at most $2D$. Move
to a nearby regular value by Sard's theorem and
use conservation of local holomorphic degree.

#pagebreak()
= Relations on the new plane

Use a complex orthonormal frame $E'$ for $ker L$
and linear forms $l_j$ giving the two coordinates
there, $l_j (E' v)=v_j$, with norms one.
For $mu=0$ form
$
    p_j (Y,lambda)=
           product_((y,t)) (Y-l_j (W(y,t))) .      quad (11)
$
These are monic of degree at most $2D$, with
coefficients holomorphic in $lambda$ of size at
most $exp(P)$. Here the product is over solutions
of (10) with target $(lambda,0)$. Use the same
proper map argument as on page eleven, extending
from regular values in all three target variables
before setting $mu=0$. The number of sheets is
constant by properness and conservation of number.

If $norm((f,g)(0,0))>=eta/4$, some entry of the
input list has visible constant coefficient.
This is the unit case already treated. Otherwise
write $z=E' v$ and $x=Z^(-1)(z)$ near zero, and
express $y,t$ using $x=rho E y+e t$. The map
$v mapsto lambda(v)=(f,g)(y,t)$ has norm below
$eta/2$ near zero. In (11) we then have
$
                  p_j (v_j,lambda(v))=0 .
$
By integration on the segment from zero to
$lambda(v)$ it follows that
$
           p_j (v_j,0)=sum_(l=1)^2 B_(j l) (v) lambda_l (v) . quad (12)
$
The multipliers here can be taken as the negatives
of the integrals of the two parameter derivatives
of $p_j$ along this segment with fixed first argument.

#pagebreak()
= Precision after restriction

In (12) the coefficients of the $B_(j l)$ through
degree $q_*$ are bounded by $exp(P)$. Indeed
$lambda(v)$ has coefficients bounded by $exp(P)$
through this degree by the jet composition bounds,
including division by the visible $rho$. For the
derivative integrals expand at the segment of
constant terms. Cauchy on parameter disks of
radius $eta/8$ there costs at most
$exp(P)(8/eta)^(q_*+1)$ for derivatives in the
integrand and their Taylor coefficients, increasing
$P$ to absorb polynomial factors. Substitution of
the remaining centered series preserves the bound.

Substituting back for $f,g$ expresses (12) as
relations for the original list in the new plane
through order $q_*$. These substitutions use only
the jets already bounded. In particular they are
valid for the actual coordinate germs. The pure
polynomials are monic, of degrees at most
$2D<=d=2K^2$. The bounds from pages eight and nine
with $L=d$, $q=q_1=q_*$ now give on the new plane
a minor at order $q_*$ with $K_0$ omitted rows.
Here $q_*>=2d-1$ by the choice of $Q'$ in the
coordinate change case.

This proves the single-list transfer. The new
plane was chosen only after the map (7) had
been made finite. Its distance from the tangent
plane to the old slice need not be small.

#pagebreak()
= Multiplication of the lists

Apply simultaneous frame selection to all these
minors. Thus on one real plane, for each list,
we have (4) with $L=K_0$ at order $q=q_*$.
For the identity shortcut use instead $K_0=K$
and $q=Q$. Denote the pure polynomials of (4)
by $p_(i j)$ for the different lists $i$ and
coordinates $j$.

For each coordinate $j$, use the product of
the *right* sides of (4), raising each to the
power $b$. Through degree $q$ the result agrees
with
$
                         product_(i=1)^s p_(i j) (y_j)^b .   quad (13)
$
After expanding, every term is a multiple of
an output entry (2). Indeed among $b$ choices
from the same list some entry occurs at least
$a$ times, by the definition of $b$. For independent
choices use $b=a$ directly. The remaining factors
can all be incorporated in the multipliers.
These multipliers have coefficient sums bounded
by $exp(P)$ through order $q_*$ by the product
estimates, even counting all terms separately.

The polynomials (13) have degree at most $M$.
The individual relations have enough precision
for page eight, but the product degree $M$ might
exceed $q$ in the identity shortcut. We therefore
apply the scaling argument before taking products.

#pagebreak()
= Orders in the product step

Apply page eight to the individual relations at
order $q$, with $L=K_0<=q$ and $q_1=q_*$.
Choose the *same* scale for every list by avoiding
the union of all their forbidden intervals,
multiplying the upper endpoint by $s$.
Take the tolerance $1/(100 s b)$ in place of
$1/100$. The normalized product of the right
sides, through degree $q_*$, then differs from
the product monomial by at most
$
                    (1+1/(100 s b))^(s b)-1 < 1/20
$
in coefficient sum. Thus we need no exact relation
at the higher order. The normalizations are constants with moduli
between $exp(-P)$ and $exp(P)$ even after taking
the product. The monomial multipliers are scaled
as on page nine.

Each of the two resulting normalized products
approximates a pure power of exponent at most $M$.
Use all rows of degrees $2M-1,...,Q'$, truncating
at $Q'$ if necessary. The proof on pages eight
and nine gives (3). The same argument with error
$1/20$ still gives inverse norm at most two.
Page six supplies the finite grid and the generic
nonvanishing statement. This completes the proof.
