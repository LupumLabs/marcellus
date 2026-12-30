#set document(title: "Quantitative transverse planes for real harmonic forms")
#set page(paper: "us-letter", margin: (x: 0.81in, y: 0.70in), numbering: "1")
#set text(size: 14.0pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let disc = math.op("disc")
#let ii = math.upright("i")
#let ker = math.op("ker")
#let diag = math.op("diag")
#let grad = math.nabla
#let PP = math.cal("P")
#let sf = link("../proofs/Max/Hypotheses/PolyMax/Squarefree.lean")[squarefreeness]
#let sl = link("maxwell-slices.typ")[local slices]
#let green = link("maxwell-green-corridor.typ")[Green corridor]

= Quantitative transverse planes

Let $P$ be a real homogeneous harmonic polynomial in three
variables, of degree $d>=1$, with maximum absolute value one
on the real unit sphere. Extend it to complex vectors, using
the bilinear dot product for polynomials and the Hermitian
norm for estimates.

*Plane theorem.* There are real orthonormal vectors $e,f$
with $abs(P(e))=1$ such that the polynomial
$
                p(t)=P(t e+f)
$
satisfies
$
  abs(disc p)>=exp(-C d^5), quad
  abs(p(plus.minus ii))>=exp(-C d^5) . quad (1)
$
The constant is absolute. Use discriminant one in degree one.
The direction $e$ can be any maximizer.

This is a quantitative form of the plane selection behind
#sl. Its proof below starts from an ordinary orthogonality
argument. If all planes through an axis gave nearly repeated
roots, a group of very close roots would have to follow a
characteristic of the Laplacian. The two possible shapes
lead to quantitative contradictions with that orthogonality.

*Application.* On the real normalized Coulomb graph we obtain
a lower bound for a large minor of a matrix of transverse
Taylor coefficients. Its logarithmic cost is polynomial in
the number of strong sites and the truncation order, and
linear in the logarithmic input scale. This includes the
inversion point and a variant near a very weak pole.
Here we state and prove both estimates on paper.

#pagebreak()
= The transverse matrix estimate

Let $m>=1$, $L>=1$, $p_1,...,p_m in RR^3$ with norms at most
two and mutual distances at least $exp(-L)$. Take real
strengths $exp(-L)<=abs(q_i)<=exp(L)$. Put
$
 b_i=p_i-p_1, quad G_(i)(z)=1-2 b_i dot z+norm(b_i)^2 (z dot z), \
 F(z)=sum_(i=1)^m q_i frac(z-b_(i)(z dot z),G_(i)(z)^(3/2)) .
$
Start at any real $z_0$ with $norm(z_0)<=exp(L)$ and all
$G_(i)(z_0)>=exp(-L)$. Powers use the positive branch there.
In these formulas $b_(i)(z dot z)$ denotes scalar multiplication.

For a list $H$ of analytic functions and a real linear
isometry $E:RR^2 arrow.r RR^3$, form the matrix of Taylor
coefficients of
$
                   y^beta H_(j)(z_0+E y).
$
Columns run through all $j$ and all $abs(beta)<=Q$. Rows are
the coefficients of $y^alpha$ for $abs(alpha)<=Q$, including
the constant term. These are coefficients, without factorial
multipliers.

*Theorem.* Set $K=binom(2m+6,2)$. There is an absolute
polynomial $PP(m,Q)$ such that for every integer $Q>=K$ some
$E$ gives a minor of size $binom(Q+2,2)-K$ of modulus at least
$exp(-PP(m,Q)L)$, for $H=F$.

Allow also one extra site $p_(*)$ satisfying the same position
and separation hypotheses, with $b_(*),G_(*)$ defined likewise.
If $G_(*)(z_0)<=exp(-PP(m,Q)L)$, the same conclusion holds,
possibly with a different plane, for the six components
$
                H=(G_(*)^2 F, (z-b_(*)(z dot z)) times F) . quad (2)
$
The cross denotes the ordinary vector product. No strength
at the extra site occurs in this result.

#pagebreak()
= Two factors ruled out by orthogonality

We begin with (1). Use orthonormal coordinates with first
axis $e$ and change sign so $P(1,0,0)=1$. Write
$
                        Q(t,z)=P(t,z,1) .
$
Here $Q$ denotes a polynomial until we return to the matrix
estimate. It is monic of degree $d$ in $t$. Constants $C,c$
are positive and absolute, and can change. Polynomial sizes
in coefficient estimates are maxima of coefficient moduli.

The coefficients of $P$ are at most $exp(C d)$. For example
bound on the real unit cube by $3^(d/2)$ and interpolate on
equally spaced grids in each coordinate. On $[-1,1]$ the sum
of coefficient norms of the degree-$d$ Lagrange basis is
at most $frac(d^d 2^d,d!)$ by the product denominators. This bound
also gives a derivative bound $exp(C d)$ on the sphere.
Thus $integral P^2>=exp(-C d)$ on the sphere with probability
area, by using a small cap at the maximum.

On this sphere $P$ is orthogonal to every polynomial of
degree below $d$, by the spherical harmonic decomposition.
In particular $P=A^2 B$ with real homogeneous factors and
$deg A>0$ is impossible, by integrating $P B$. A repeated
complex irreducible factor would give a repeated real one by
using its conjugate, or by scaling if they are associates.
This also recalls the qualitative #sf. Thus $disc_t Q$ is
not identically zero. A repeated factor over $CC(z)$ would
give one after clearing denominators and homogenizing.

The same orthogonality rules out approximate factors. We
give the needed estimates next. We use normalized sphere
measure in all integrals of forms.

#pagebreak()
= Quantitative exclusions

Divide by the squared norm in the affine chart,
$
 Q(t,z)=(t^2+z^2+1) T(t,z)+A(z)t+B(z), \
                R(z)=B(z)^2+(1+z^2) A(z)^2 .
$
Here $A,B$ are real and all coefficients are at most
$exp(C d)$ by substitution of $t^2=-1-z^2$. The quotient
homogenizes to degree $d-2$ when nonzero. Its product
with the squared norm has zero pairing with $P$ on the
sphere. Thus the remainder has coefficient size at least
$exp(-C d)$. On $[-1,1]$ both $abs(A)$ and $abs(B)$ are
bounded by $sqrt(R)$, so interpolation gives
$
                  "coefficient size of" R>=exp(-C d) . quad (3)
$

We will also use the following exclusion. If $a,b in CC$,
$abs(a)+abs(b)<=exp(C_1 d)$ and $abs(1+a^2+b^2)<=1/2$,
then
$
     "coefficient size of" Q(a z+b,z)>=exp(-C_2 d^2), quad (4)
$
where $C_2$ depends only on $C_1$. Indeed put $ell=t-a z-b$,
and suppose the size on the left is $epsilon$. The size
after conjugating $a,b$ is the same. Divide $Q=ell T_1+E$
with $E=Q(a z+b,z)$. At $t=overline(a) z+overline(b)$
the product $ell T_1$ has coefficient size at most $2epsilon$.

The imaginary parts of $a,b$ have squared sum at least $1/2$
by the real part of the hypothesis. On some real subinterval
of $[-1,1]$ of absolute positive length, $abs(ell)$ at this
substitution is bounded below by an absolute positive constant.
Consequently $T_(1)(overline(a) z+overline(b),z)$ has coefficient
size at most $epsilon exp(C d)$ by interpolation there.

#pagebreak()
= A disk with separated branches

Dividing once more and homogenizing gives, on the real sphere,
$
        P=abs(ell)^2 W+E', quad
        norm(E')_infinity <= epsilon exp(C d^2) .
$
Here $ell$ now denotes its homogenization and we take real
parts so $W$ is real. It is zero or homogeneous of degree
$d-2$, with norm at most $exp(C d^2)$ by the two ordinary
monic divisions. Every coefficient is obtained by sums of
products using at most $2d$ affine coefficients of the two
divisors. Constants here may depend on $C_1$.
Orthogonality gives
$
 integral abs(ell)^2 W^2 = -integral E' W <= epsilon exp(C d^2).
$
Combined with $norm(P)_2>=exp(-C d)$ and the upper bound
on $norm(ell)_infinity$, this proves (4).

Both $R$ and $disc_t Q$ are nonzero polynomials of total
combined degree $O(d^2)$ in $z$, by the resultant formula.
There is a disk of radius $r=c/d$ in $abs(z)<1$ missing
all their zeros, by the area of the excluded disks. Call
its center $z_0$. By (3),
$
                     abs(R(z_0))>=exp(-C d log(2d)) .
$
Indeed a polynomial of degree at most $2d$ whose roots have
distance at least $r$ from $z_0$ has coefficient size at most
$(1+2/r)^(2d)$ times its absolute value there, by factoring.

The roots $lambda_(i)(z)$ of $Q$ are distinct holomorphic
functions on this disk. They have size at most $exp(C d)$
by the monic equation. Fix $M=exp(C d)$ larger than twice
this bound. We show that no pair at $z_0$ can have distance
below $exp(-D)$ for
$
                    D=C_(*) d^3
$
with a sufficiently large absolute $C_(*)$.

#pagebreak()
= A group of very close roots

Suppose such a pair exists. Write $lambda$ for its first
member. The positive harmonic functions
$
                  log(M/abs(lambda-lambda_j))
$
for the other roots include one with value above $D$ at
$z_0$. In $[D/2,D]$ choose an open interval of length at
least $D/(2d)$ missing all these values at the center.
Separate the roots at the midpoint of this interval,
grouping $lambda$ with all those above the midpoint.

On the concentric disk of radius $r/(100d)$ the group still
has the following separation, with $k>=2$ its size. Every
member differs from $lambda$ by at most $delta$, every
other root by at least $r_1$, where
$
  delta<=exp(-D/3), quad 0<r_1<=1, quad
  delta/r_1<=exp(-c D/d) . quad (5)
$
Indeed Harnack changes each logarithm by a relative factor
between $1-1/(20d)$ and $1+1/(20d)$. Use the two endpoints
of the empty interval, and cap the exterior lower distance
at one. With no outside roots use $r_1=1$.

Set $s=t-lambda(z)$ and write
$
 Q(s+lambda,z)=G(s,z)
          (s^k+sum_(j=1)^k E_(j)(z) s^(k-j)).
$
Here $G$ is the monic product from the outside roots.
On a concentric disk of half the radius, for $0<=v<=2$,
$
 abs(E_j^((v))) &<= exp(C d) delta^j, \
 abs(partial_z^v [s^u]G) &<= abs(G(0,z)) exp(C d^2) r_1^(-u-v).
$
The first estimate is Cauchy's inequality applied to elementary
symmetric functions. For the second, extracting $u$ factors
of $s$ and differentiating can replace at most $u+v$ constant
factors. Divide by the original product, using (5) and the
Cauchy bounds $exp(C d)$ for root derivatives.

#pagebreak()
= The characteristic equation

Harmonicity and homogeneity give
$
 (1+t^2) Q_(t t) + 2 t z Q_(t z)+(1+z^2) Q_(z z) \
 -2(d-1)(t Q_t + z Q_z)+d(d-1)Q=0 .
$
Indeed the second derivative in the third variable at one
acts as $(d-t partial_t-z partial_z)(d-1-t partial_t-z partial_z)$.
After changing to $s$ the derivatives become
$partial_s$ and $partial_z-lambda' partial_s$.
At $s=0$ the coefficient of $partial_s^2$ is
$
                a=1+(lambda')^2+(lambda-z lambda')^2 .
$

In the coefficient of $s^(k-2)$ the term $G s^k$ contributes
exactly $k(k-1)G(0,z)a$. The other terms together contribute
at most
$
                abs(G(0,z)) exp(C d^2) delta/r_1 .
$
Indeed a term with $E_j$ using $p$ derivatives in $s$ and at
most $2-p$ in $z$ draws a coefficient $[s^u]G$ with
$u<=j-2+p$. If $v$ derivatives land on this coefficient,
$u+v<=j$. Apply page six. The transformed differential
coefficients use at most two root derivatives and are bounded
by $exp(C d)$, absorbing all combinatorial factors into the
displayed bound.

By (5) and the choice of $D$ we get $abs(a)<=exp(-c D/d)$.
Cauchy on a smaller concentric disk now gives
$
   abs(a')=2 abs(((1+z^2)lambda'-z lambda) lambda'')
                                      <=exp(-c D/d).
$
On a further disk of half the radius *one* of these two
factors is uniformly at most $exp(-c' D/d)$. To see this,
take mean logarithms on a circle. At least one mean is at
most $-c D/(2d)$. Use the Poisson upper bound for that
logarithm, whose positive part is at most $C d$, and the
positive lower bound on the Poisson kernel on the half disk.
An identically zero factor needs no estimate.

#pagebreak()
= The two possible shapes

All disks used here have radius bounded below by $c/d^2$.

+ If $lambda''$ is small, integrate twice. On the disk,
  $lambda$ and $lambda'$ agree with $a_0 z+b_0$ and $a_0$
  up to $exp(-c D/d)$, using the affine Taylor polynomial
  at the center. The coefficients are bounded by $exp(C d)$.
  The characteristic equation gives
  $abs(1+a_0^2+b_0^2)<=1/2$.
  The derivative bound for $Q$ on the relevant range of
  $t$ is $exp(C d^2)$. Thus $Q(a_0 z+b_0,z)$ is at most
  $exp(C d^2-c D/d)$ there. Interpolation on the small disk
  costs $exp(C d log(2d))$ in coefficient size, by Cauchy
  and translation. This contradicts (4).
+ Otherwise $b=(1+z^2)lambda'-z lambda$ is small.
  Since
  $
        (1+z^2)a=1+z^2+lambda^2+b^2 ,
  $
  we have $abs(1+z^2+lambda^2)<=exp(-c D/d)$ there.
  Substituting $t=lambda$ in the division on page four
  gives $abs(A lambda+B)<=exp(C d^2-c D/d)$.
  Now $R=(B+A lambda)(B-A lambda)+A^2(1+z^2+lambda^2)$.
  This contradicts the lower bound at $z_0$ on page five.

Here and above $C_(*)$ is taken large compared with the absolute
constants in the estimates. This proves the separation claim.

At $z_0$ the product of $R$ and the discriminant has modulus
at least $exp(-C d^5)$ by the squared root differences.
Interpolation of this product of degree $O(d^2)$ gives the
same lower bound, adjusting $C$, at some real $z in [-1,1]$.
Both factors are bounded above by $exp(C d^2)$ there by their
determinant formulas, so both satisfy this lower bound.

#pagebreak()
= Bounds on the binary gradient

Use $f=(0,z,1)/sqrt(1+z^2)$ for the real $z$ just obtained.
The binary polynomial is
$
       p(t)=(1+z^2)^(-d/2) Q(t sqrt(1+z^2),z) .
$
The root differences rescale by $(1+z^2)^(-1/2)$, and
$abs(p(ii))^2=(1+z^2)^(-d) R(z)$. This proves (1).

Hereafter $h$ denotes a complex unit vector in the plane
spanned by $e,f$. We have uniformly
$
                      norm(grad P(h))>=exp(-C d^5) . quad (6)
$
For $d=1$ this is immediate. Otherwise put
$B(u,v)=P(u e+v f)$. The binary resultant of its two
partial derivatives has absolute value $d^(d-2) abs(disc p)$.
Indeed at $v=1$ the two forms give $p'$ and $d p-t p'$,
and $p'$ has leading coefficient of modulus $d$. The product
formula for the resultant gives the identity, including
zeros at infinity by the homogeneous convention.

To be explicit, the resultant is the determinant up to sign
of the map multiplying the two forms of degree $d-1$ by
binary forms of degree $d-2$ and adding, with output degree
$2d-3$. Its inverse has entries bounded by $exp(C d^5)$
by cofactors. Thus every monomial of degree $2d-3$ is a
combination of the two derivatives with such coefficient bounds.
At least one of the two pure powers has modulus at least
$2^(-(2d-3)/2)$ at a complex unit vector. This gives (6).

Also, on the null directions $h dot h=0$ in this plane,
$
                      abs(P(h))>=exp(-C d^5) . quad (7)
$
Indeed these are the unit multiples of $(plus.minus ii e+f)/sqrt(2)$.

#pagebreak()
= Three homogeneous lists

We prove the matrix theorem. In the plane of (1) consider
the following lists of forms in $h$, using the *full*
three-variable gradient. The vector $h$ lies in the plane,
identified with two variables using an orthonormal basis.
$
 & grad P(h), \
 & (h dot h)^2 grad P(h), quad h times grad P(h), \
 & (2d+1) h P(h) - (h dot h) grad P(h) .
$
The lines are separate lists. In the middle list multiply
each of the last three components by each cubic monomial in
the plane variables, keeping every resulting form. Thus the
common degrees within the lists are respectively $d-1,d+3,d+1$.
The last list also permits $d=0$, $P=plus.minus 1$, in any plane.

For each list the largest modulus at any complex unit vector
is at least $exp(-C (d+1)^5)$. For the first this is (6).
For the second use the first block away from the null rays.
On a null ray $h times grad P(h)$ is bounded below in norm by
$abs(h dot grad P(h))=d abs(P(h))$, by (7). Indeed the component
of $grad P$ parallel to $h$ in the Hermitian metric has zero
bilinear pairing with $h$, and the size of the perpendicular
part is the norm of the cross product. One cubic monomial
always has modulus at least $2^(-3/2)$.

For the last list $J$, on the null rays use (7) directly.
Off them start from
$
         h dot J=(d+1)(h dot h)P(h).
$
Solving for $P(h)$ and then its gradient gives a lower bound
for $norm(J)$ by (6) times a constant times $abs(h dot h)^2$.
These bounds overlap quantitatively. A unit vector with
$abs(h dot h)<=eta$ is within $C eta$ of a unit null vector,
by factoring $u^2+v^2$ in plane coordinates. Use
$eta=exp(-C' (d+1)^5)$ with $C'$ large and the derivative
bounds $exp(C(d+1))$ for the forms.

#pagebreak()
= From forms to a minor

Take one of these homogeneous lists of common degree $D$.
Every monomial of degree $s>=2D-1$, $s>=0$, can be written
as a sum of monomial multiples of entries of the list with
sum of absolute coefficients at most
$
                         exp(C (d+1)^6) . quad (8)
$
If $D=0$ divide by a nonzero constant of the indicated size.
Otherwise choose a form $A$ in the list with
$abs(A(1,0))>=exp(-C (d+1)^5)$. At the $D$ projective roots
of $A$, represented by unit vectors, choose one common real
linear combination $B$ with coefficients in $[-1,1]$ and
modulus at least $exp(-C' (d+1)^5)$ at each. Indeed independent
uniform coefficients work with positive probability. At one
root fix all coefficients except that of a largest entry.
A disk of radius $1/(4D)$ times this entry's modulus cuts
out a fraction at most $1/(4D)$ of that coefficient interval.

The absolute resultant is at least $exp(-C (d+1)^6)$ by the
product formula applied at the affine representatives,
which can only increase the evaluations from those at unit
vectors. As on page nine, invert the Sylvester matrix. This
gives (8) for degree $2D-1$ and multiplication by a further
monomial gives every higher degree.

In particular for $d<=m$ and $K$ of page two, the rows of
degrees $2m+5,...,Q$ have a right inverse of this size in
column sum norm for the monomial multiplication matrix.
Indeed $2D-1<=2m+5$. For the middle list simply include the
cubic factors in the monomial multipliers of the original
entries. The multipliers have degree at most $Q$. There are
exactly
$
                      r=binom(Q+2,2)-K
$
rows in this range.

#pagebreak()
= Stability and scaling

Suppose analytic functions of the two plane variables on a
neighborhood of the closed polydisk of radius two differ from
the homogeneous entries by at most
$
                      exp(-C_0 (m+3)^6)
$
there, with $C_0$ large enough. Use the original middle
list before the cubic multiples. Each coefficient error is
at most this tolerance times $2^(-abs(alpha))$, by Cauchy.
Hence even after multiplying by a monomial, the sum of the
coefficient errors is at most four times the tolerance.
On the $r$ rows of page eleven, multiplying this perturbed
matrix by the old right inverse gives the identity with
error at most $1/2$ in column sum norm. By geometric series
there is a right inverse with norm at most $exp(C (m+3)^6)$.

Some $r$-rowed square minor therefore has modulus at least
$exp(-C r (m+3)^6)$. Indeed express the identity as a product
with the right inverse, expand its determinant by columns and
bound the sum of absolute coefficient products by the product
of the column sums. Columns with repeated indices give zero.

If the analytic functions considered were $c_j H_(j)(z_0+tau E y)$,
then the scaled matrix entry is the original one multiplied by
$
                           tau^abs(alpha) c_j tau^(-abs(beta)).
$
These are row and column factors. Thus if
$
 abs(log abs(tau)), quad abs(log abs(c_j)) <= B ,
$
going back to the original variables loses at most
$exp((2Q+1)r B)$ as a factor in the minor. This argument
does not require a lower bound on a specific derivative of
order one, or even that the initial point be a zero.

It remains to find the scalar normalizations and a common
scale $tau$ for which the approximation holds. We give the
details because selecting the first nonzero Taylor term
without a size condition would not give a uniform bound.

#pagebreak()
= A nonnegligible term

First consider the ordinary potential
$
                U(x)=sum_i q_i / norm(x-p_i)
$
at a real $x_0$ with distances between $exp(-A)$ and
$exp(A)$, where $A>=L$. Use its analytic continuation from
positive distances. Also consider the inverted potential
$
                V(z)=sum_i q_i / sqrt(G_(i)(z))
$
at zero. Both are harmonic where defined. Indeed for
$b_i!=0$, $G_i$ is the squared distance to $b_i/norm(b_i)^2$
times $norm(b_i)^2$, and $G_1=1$.

Write $P_j$ for homogeneous Taylor terms and $a_j$ for their
maximum absolute values on the real unit sphere. In either
case the terms are harmonic and
$
 a_j<=exp(C(j+1) A), quad
 max_(j in I) a_j >=exp(-C m^2 A) . quad (9)
$
Use $I={1,...,m}$ for $U$ and $I={0,...,m-1}$ for $V$.
We use $A=L$ at zero for $V$. The upper bound follows by
Cauchy on a complex ball of radius $exp(-C A)$ where all
the continued roots remain comparable in modulus to their
original values. Here $m<=exp(C L)$ by packing disjoint
balls of radius $exp(-L)/2$ about the sites.

For the lower bound restrict to $x=x_0+t v$ or $z=t v$,
where $v$ has orthogonal real and imaginary parts of norm
one, so $v dot v=0$. Each potential then has form
$
    sum_i w_(i)(1+t h_i)^(-1/2), quad
                     exp(-C A)<=abs(w_i)<=exp(C A).
$
In the first case $h_i$ is $2v$ paired with
$(x_0-p_i)/norm(x_0-p_i)^2$. In the second case pair
$-2v$ with $b_i$.

#pagebreak()
= Separating the projected sites

The real vectors being paired are at mutual distances at
least $exp(-C A)$ by the inversion distance formula or the
ordinary separation. In the first case their norms are at
least $exp(-A)$. We may arrange
$
 abs(h_i-h_j)>=exp(-C m A) quad (i!=j)
$
and the same bound on $abs(h_i)$ in the first case. Indeed
choose the plane of $v$ so that projection of each nonzero
vector in the indicated list of differences and single
vectors retains at least a fraction $c/(m+1)$ of its norm.
For a uniform normal, failure on one vector requires lying
in two caps of total probability $O(c^2/(m+1)^2)$.
Choose $c$ small and sum. More precisely this gives the
lower bound $exp(-C A)/(m+1)$ for the desired moduli.

The degree-$j$ coefficients on this line are
$
         binom(-1/2,j) sum_i w_i h_i^j .
$
For $j in I$ one recovers $w_i$ or $w_i h_i$ by inverting
the ordinary Vandermonde matrix, by Lagrange polynomials.
Its inverse entries are at most $exp(C m^2 A)$ by the
separation and $abs(h_i)<=exp(C A)$. The binomial factors
have modulus at least $2^(-j)$. Finally
$abs(P_(j)(v))<=exp(C(j+1)) a_j$ by the coefficient bound on
page three. This proves (9), also for $m=1$.

We will use the same coefficient bound to pass from
estimates on the real sphere to the complex ball of radius
ten. Values and first two derivatives of any homogeneous
term there have size at most $exp(C(j+1)) a_j$. This follows
by differentiating each of its monomials.

#pagebreak()
= Selecting a scale

Choose $B=C_1 (m+3)^6 A$ with a sufficiently large absolute
constant. There is a real $t$ with
$
         4 B <= t <= C (m+3)^2 B, quad rho=exp(-t),
$
and an index $d in I$ such that for $W=a_d rho^d$,
$
      a_j rho^j <= exp(-B) W quad (j in I, j!=d) .
$
Indeed the logarithms of the nonzero terms are lines of
distinct integral slopes. For every pair remove an interval
of length at most $2B$ where their values are within $B$.
A sufficiently large absolute $C$ leaves room.

For $j$ above the chosen range, (9) and
$W>=exp(-C m^2 A) rho^(max I)$ bound the tail, including
first two derivatives on the complex ball of radius ten,
by $W exp(-2B)$. Explicitly, after division by $W$ each
bound is
$
            exp(C(j+1) A + C m^2 A - t(j-max I)).
$
The sum is a geometric tail. Within $I$, page fourteen
absorbs the cost of complex evaluation. Thus, with
$P=P_d/a_d$, the function
$
     (U(x_0+rho h)-U(x_0))/W quad "or" quad V(rho h)/W
$
on that ball differs from $P(h)$ by at most $exp(-B/2)$,
also in its first two derivatives. The scalar has
$
                  abs(log W)<=C (m+3)^9 A .
$
The constant term was subtracted only for the ordinary
potential. The inverted potential will be multiplied by the
position vector, so we keep its constant term.

#pagebreak()
= The point representing infinity

In real coordinates the inversion and the normalized field
are related by
$
           x=p_1+z/(z dot z), quad
           F(z)=norm(z)^(-1) sum_i q_i frac(x-p_i,norm(x-p_i)^3)
$
when $z!=0$. Another identity extends across zero,
$
           F(z)=z(V(z)+2z dot grad V(z))-(z dot z) grad V(z).
$
It follows directly from differentiating $V$. Consequently
$
      F(rho h)/(rho W)
$
is within $exp(-B/3)$ of the last list on page ten.
Indeed the leading term is
$(2d+1)h P(h)-(h dot h)grad P(h)$ by Euler's identity.
Use the plane from (1) or any plane when $d=0$.
These estimates on the ball of radius ten suffice for
the radius-two polydisk after restriction to the plane.
Choosing $C_1$ sufficiently large makes them stronger than
the tolerance on page twelve.

The same argument works for a center moved a sufficiently
small amount from zero. More generally, at either zero or
an inverted extra site we shall have
$
          norm(z_0)<=exp(C L), quad min_(i<=m) G_(i)(z_0)>=exp(-C L).
$
All the original list entries $H_j$ for strong fields and
the extra-site combinations have first derivatives bounded
by $exp(C L)$ on a ball of radius $exp(-C L)$ there, by
the elementary distance bounds. The scales $tau$ and column
normalizations obtained at these two types of points have
absolute logarithms at most $C(m+3)^9 L$. Hence the same
approximation on the polydisk persists, with the stated
tolerance, for a displacement of size
$
                         exp(-C_2 (m+3)^9 L) . quad (10)
$
Here $C_2$ is chosen after all constants at the original
centers. This observation avoids controlling very high
derivatives by moving individual entries of a minor.

#pagebreak()
= Finite ordinary points

For $z_0!=0$ put $r=norm(z_0)$ and $x_0=p_1+z_0/r^2$.
Assume $r$ and its reciprocal and the distances from $x_0$
to the strong sites are at most $exp(A)$ and the distances
at least $exp(-A)$, where $A>=L$. Let $O$ be reflection
perpendicular to $z_0$. It is an orthogonal involution and
the differential of the inversion here is $O/r^2$.
For
$
                  z=z_0+rho r^2 O h
$
we have on the complex ball of radius four in $h$
$
   (x-x_0)/rho=h+O_(0)(rho exp(C A)), quad
            sqrt(z dot z)/r=1+O_(0)(rho exp(C A)).
$
In this display $O_0$ denotes an error bounded by a constant
times its argument. These estimates follow by expanding the
rational inversion and continuing the square root from $r$.
Use the scale for $U$ from page fifteen. Then
$
                -frac(rho r,W) F(z)
$
differs from $grad P(h)$ by at most $exp(-B/3)$. Indeed the
ordinary field is $-grad U$. Use the scaled derivative estimate
and the second derivative bound there to absorb the change
of argument. In these comparisons the analytic continuations
agree since they agree on an open real set.

Choose $h$ in the plane of (1), and take its image by $O$
as the plane in the theorem. This gives the first list of
page ten with $tau=rho r^2$, and
$
             abs(log tau), quad abs(log(rho r/W))
                         <= C (m+3)^9 A.
$
For a point outside (10) about zero satisfying the hypotheses
on page two we can take $A=C(m+3)^9 L$. Indeed
$norm(x_0-p_i)=sqrt(G_(i)(z_0))/r$, using also
$G_(i)(z_0)<=exp(C L)$. This finishes the ordinary case.

#pagebreak()
= A weak site and the final cost

Take $z_(*)=b_(*)/norm(b_(*))^2$, where $x_0=p_(*)$.
The estimates of page seventeen hold here with $A=C L$ by
separation. In its notation
$
 G_(*)(z)=(z dot z)((x-p_(*)) dot (x-p_(*))), quad
                 z-b_(*)(z dot z)=(z dot z)(x-p_(*)).
$
Thus the two factors, divided respectively by $r^2 rho^2$
and $r^2 rho$, are within $O(rho exp(C L))$ of $h dot h$
and $h$. In addition to the common normalization of $F$
on page seventeen divide the first block in (2) by
$r^4 rho^4$ and the second by $r^2 rho$. We get the middle
list on page ten, before multiplying by cubics, with the
required accuracy. All absolute logarithms are bounded by
$C(m+3)^9 L$. This proves the claim at the extra site itself,
and page sixteen gives it throughout (10) about $z_(*)$.
Since
$
                 G_(*)(z_0)=norm(b_(*))^2 norm(z_0-z_(*))^2 ,
$
the smallness condition on page two suffices after increasing
the constant. Only one separated extra site can meet this
condition at a time, by the inversion distance formula.

By page twelve we may use, for example,
$
                    PP(m,Q)=C (Q+1)^3 (m+3)^18
$
with an absolute sufficiently large $C$ for both conclusions.
This includes $m=1$. The power is only a convenient common
budget.

The extra rows (2) remove the singular term of a weak charge
in the cross product. In the first block multiplying that
term by $G_(*)^2$ leaves a factor $sqrt(G_(*))$. Thus a tiny
charge gives a small residual even near its own distance
divisor. The transverse matrix bound supplies local data
for methods such as the #green. It does not itself count
roots or control continuation of the plane.

#pagebreak()
= Appendix. Complex contacts

We give two further estimates in the frame of page two.
Here $z_0$ may be complex, but $E$ is still real orthonormal.
Keep the position and separation assumptions for the $m$
sites and whichever extra sites we use. Write
$
 d_(j)(z)=z-b_j (z dot z), quad
 X_j=(1,p_j,norm(p_j)^2), quad X_infinity=(0,0,1).
$
Use the same $K,Q$ and the same convention for the matrix.
Suppose $norm(z_0)<=exp(L)$ and set
$
              delta=exp(-C (Q+1)^10 L).
$
A sufficiently large absolute $C$ works in both statements.

+ *One contact.* Suppose $abs(G_(i)(z_0))<=delta$ at an
  extra site $i$. Require least singular value at least
  $exp(-L)$ for every four distinct columns containing $X_i$
  among the $m+1$ site columns and $X_infinity$.
  Take $abs(G_(s)(z_0))>=exp(-L)$ on the original sites
  $s=1,...,m$. Choose arbitrary local square roots there,
  and even complex strengths with
  $exp(-L)<=max_s abs(q_s)<=exp(L)$. There is a plane
  giving a minor of size $binom(Q+2,2)-K$ and modulus
  at least $delta$ for
  $
                        H=(G_i,d_i times F).
  $
+ *Two contacts.* Assume $abs(G_(i)(z_0)),abs(G_(j)(z_0))<=delta$
  at distinct extra sites $i,j$. Then the same conclusion
  holds for $H=(G_i,G_j)$ without any column, strength or
  strong denominator conditions.

In particular the first assertion needs no lower bound on
the value of $F$, even at the vertex of the contact cone.
It concerns a different list from (2), with $G_i$ itself
among the equations.

#pagebreak()
= A null generator

First treat one exact contact. Write
$
 D=norm(b_i)^2, quad z_i=b_i/D, quad
 G_(i)(z)=D ((z-z_i) dot (z-z_i)).
$
Write $z_0=z_i+t_0 v$, with $norm(v)=1$ and $v dot v=0$.
At the vertex any such $v$ works. Put
$
 N=v-2(b_i dot v)b_i/D, quad nu=2 b_i dot v, \
 B_s=b_i-b_s, quad C_s=B_s/norm(B_s)^2, quad
 c_s=nu+2D (N dot C_s).
$
Thus $N$ too is null of norm one. On $z=z_i+t v$ we have
$
 d_i=t N, quad d_s=t N+(1+nu t) B_s/D, quad G_s=frac(norm(B_s)^2,D)(1+c_s t).
$
The first two identities use $z dot z=(1+nu t)/D$.
For the last, expand the definition of $G_s$ and use
$B_s=b_i-b_s$.

It follows that on writing $t=t_0+u$ the cross product is
$
 d_i times F = t(1+nu t) S(u), \
 S(u)=sum_(s=1)^m a_s (N times C_s) (1+beta_s u)^(-3/2), \
 a_s=frac(q_s norm(B_s)^2,D G_(s)(z_0)^(3/2)), quad
 beta_s=frac(c_s,1+c_s t_0).
$
Use the initial branch in $a_s$ and the unit branch in the
last power of the sum. The moduli of the parameters here
are at most $exp(C L)$ and $max_s abs(a_s)>=exp(-C L)$,
by the distance and input bounds.

We prove that some vector coefficient of $S$ through degree
$m-1$ has norm at least $exp(-C m L)$, uniformly in $v$.
Cancellation from a nearly coincident pair of $beta_s$
must be handled before applying interpolation.

#pagebreak()
= A projected class has at most two sites

Every difference of distinct $C_s$ has norm at least
$exp(-C L)$ by inversion. Each pair of $C_s$ is linearly
independent and each triple affinely independent, with
the cross products of the two vectors or the two difference
vectors respectively bounded below by $exp(-C L)$.
Indeed, apply the invertible linear map
$
 (a,p,b) mapsto (b-2 p_i dot p+a norm(p_i)^2,a p_i-p,a)
$
to the site columns and $X_infinity$. Its norm and inverse
norm are bounded absolutely. It sends $X_i$ to $X_infinity$,
$X_infinity$ to $(1,0,0)$, and $X_s$ to
$norm(B_s)^2(1,C_s,norm(C_s)^2)$. Use the four-column
assumption and the volume with last column $X_infinity$,
subtracting columns in the triple case.

Choose an index $s$ maximizing $abs(a_s)$. Put
$
       I={j: abs(beta_j-beta_s)<=exp(-C_1 L)}
$
for $C_1$ sufficiently large. For $j in I$,
$
 abs(N dot (C_j-C_s))<=exp(-(C_1-C)L)
$
by subtraction of the fractions on page twenty.
The real and imaginary parts of $N$ are orthogonal of length
$1/sqrt(2)$. Hence the listed differences are very close to
a single real line. Two nonzero such differences contradict
the preceding cross product estimate. Thus $abs(I)<=2$.

The columns $N times C_j$ on $I$ have least singular value
at least $exp(-C L)$. This is immediate for one column,
since $C_j$ is real of norm bounded below. For a pair choose
a real orthonormal frame starting with the direction of
$C_j-C_s$ and ending with the normal to their span. The
first component of $N$ is very small, so the last one has
modulus at least $1/2$ by nullity. Now use
$
  (N times C_s) times (N times C_j)
                     = (N dot (C_s times C_j)) N .
$

#pagebreak()
= A lower coefficient and a triangular matrix

Use $A(X)=product_(j in.not I)(X-beta_j)$. Its coefficient
sum is at most $exp(C m L)$, and $abs(A(beta_s))>=exp(-C m L)$.
The sum
$
       sum_j a_j (N times C_j) A(beta_j)
$
has norm at least $exp(-C m L)$ by the preceding singular
value bound. Therefore some moment through degree $m-1$
has that lower bound, changing $C$. The multipliers
$binom(-3/2,j)$ in the Taylor series have modulus at least
one. This proves the assertion on page twenty.

For some scalar component $H_l$ of $d_i times F$ and some
$j<=m+1$ we can choose $0<r<1$ so that, writing
$H_(l)(z_0+u v)=sum_(k>=0) h_k u^k$,
$
 abs(h_j) r^j >= exp(-C (m+1)^4 L), quad
       sum_(k!=j) abs(h_k) r^k <= abs(h_j) r^j/2 . quad (11)
$
To verify this take a scalar component of $S$ with the lower
coefficient just found. Consider its first $m$ coefficients
and, separately, those of $(t_0+u)(1+nu(t_0+u))$.
The latter polynomial has a coefficient of modulus at least
$exp(-C L)$ since translation back gives linear coefficient
one. As on page fifteen, take
$
 C_2 (m+1)L <= -log r <= C_3 (m+1)^3 L
$
so in each list the dominant weighted coefficient exceeds
each other one by a factor at least $100(m+1)$. Each pair
excludes an interval of length $O(log(2m))$. Choose $C_2$
large and then $C_3$ large. The remaining terms of $S$
have coefficients at most $exp(C(k+1)L)$ at degree $k$,
so their weighted sum is less than a hundredth of its
dominant term, by the geometric tail. Multiplying the two
series proves (11) with $j$ the sum of the dominant degrees.

#pagebreak()
= High rows on the cone

Write $s_0=2m+5$. In one variable use the rows $s_0<=k<=Q$
and columns $u^(a-j) H_l$ for $s_0<=a<=Q$ with (11).
Their determinant has modulus at least
$exp(-C Q (m+1)^4 L)$. Indeed weight the entries by
$r^(k-a)$. This preserves the determinant and gives diagonal
$h_j$, with off-diagonal column sums at most $abs(h_j)/2$.
Every eigenvalue has modulus at least $abs(h_j)/2$.

Use the real plane generated by the real and imaginary parts
of $v$, writing displacements in the complex basis
$
                      u v+w overline(v).
$
This is a unitary change of the two plane variables. In them
$
                     G_i=2D(t_0+u)w .
$
Use all rows of degrees $s_0$ through $Q$, exactly the desired
number.

At the vertex, take columns given by multiplying $G_i$ by
the mixed row monomials divided by $u w$. This gives diagonal
$2D$ on those rows and zero on pure rows. On the pure rows
use the preceding one-variable construction on both axes,
with (11) applied also to $overline(v)$. The multipliers
have positive degree, so the two sets of columns do not
interfere on the pure rows. Thus the full minor has modulus
at least $exp(-C (Q+1)^5 L)$.

Away from the vertex, use only the first axis for the pure
$u$ rows. For every row monomial containing $w$, use the
column given by multiplying $G_i$ by that monomial divided
by $w$. This gives a triangular block with diagonal $2D t_0$
and no contribution on the pure $u$ rows. Thus the same
lower estimate holds times
$
                  min(1,abs(t_0))^binom(Q+2,2).
$
The small factor disappears near the vertex by continuity,
as quantified next.

#pagebreak()
= Returning to approximate contacts

The unitary change on page twenty-three costs at most
$exp(C (Q+1)^3)$ on returning to the original plane
coordinates. Indeed the high rows transform among themselves,
and the monomial multipliers transform within the column
list. Each monomial of degree at most $Q$ expands with
absolute coefficient sum at most $2^Q$ in either direction.
Expand the determinant by rows and columns as on page twelve.

In a ball of radius $exp(-C L)$ about the center the strong
denominators remain bounded away from zero by $exp(-C L)$.
All Taylor entries and their first derivatives in the center
are bounded by $exp(C (Q+1)L)$ by Cauchy, and the minors and
their derivatives by $exp(C(Q+1)^3 L)$ by expansion.
In these estimates one may replace $L$ by an absolute
constant times $L$ for the data at nearby points.

Consequently for $abs(t_0)<=exp(-C_(4)(Q+1)^5 L)$ with $C_4$
sufficiently large, the vertex argument transfers, by
continuation of the strong roots to the vertex and back.
For larger $abs(t_0)$ the other bound on page twenty-three
gives a minor of modulus at least $exp(-C (Q+1)^7 L)$.
Thus all exact contacts have this last estimate.

If $abs(G_(i)(z_0))<=delta$, we can move to an exact contact
by changing one coordinate by at most $sqrt(delta/D)$.
Indeed the quadratic in the change has this bound on
the geometric mean of its root moduli. The derivative
estimate just proved now transfers the minor back to $z_0$
after the choice of the absolute constant on page nineteen.

This proves the first assertion of the appendix, including
the vertex and arbitrary local strong signs. A column
assumption only on the lists used on page twenty-one is
sufficient.

#pagebreak()
= Two distance equations

It remains to check the last assertion of page nineteen.
Write $D_i=norm(b_i)^2$ and $z_i=b_i/D_i$, and likewise
for $j$. The row vectors of the two derivatives are
$
          U=2 D_(i)(z_0-z_i), quad V=2 D_(j)(z_0-z_j).
$
The bilinear squares $U dot U$ and $V dot V$ have modulus
at most $C delta$, whereas
$
 U dot V = 2 D_i D_j
          (frac(G_(i)(z_0),D_i)+frac(G_(j)(z_0),D_j)-norm(z_i-z_j)^2).
$
Hence $abs(U dot V)>=exp(-C L)$ by separation and inversion.
The bilinear Gram determinant has modulus at least $exp(-C L)$.
It is the sum of the squares of the three two-column minors,
so one such minor has modulus at least $exp(-C L)$.
Take the plane spanned by the corresponding two real
coordinate vectors.

First subtract the constant terms from $G_i,G_j$. By the
two-column minor, two linear combinations of the resulting
functions with coefficient sizes at most $exp(C L)$ have
linear parts the two plane variables. For every monomial
of degree $s_0$ through $Q$, use one such combination
multiplied by the monomial divided by a variable occurring
in it, choosing the corresponding linear part. This gives
a triangular matrix with diagonal one. Expansion in the
original columns with the constants removed thus produces
a minor of modulus at least $exp(-C (Q+1)^2 L)$.
Restoring the two constants changes it by at most
$delta exp(C (Q+1)^3 L)$ by determinant expansion. This
proves the two-contact assertion.

The appendix gives local estimates on the complex graph.
It does not require a real start, and it does not impose
any relation between the two possible signs at separate
points of a continuation.
