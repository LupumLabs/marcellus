#set document(title: "A regular polygon with arbitrarily many axial charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.4pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let pn = link("maxwell-pencil.typ")[distance parameter argument]
#let pc = link("maxwell-packet-curves.typ")[packet curve estimate]
#let ii = math.upright("i")

= A polygon with axial charges

Take equal nonzero real charges at the vertices
of a regular $k$-gon, $k>=3$, in the unit circle
at height zero. Optionally add the regular $k$-gon
rotated by $pi/k$, with its own common charge of
opposite sign. Add $m>=0$ nonzero real charges of
either sign at arbitrary distinct heights on the
axis. Use the spatial Coulomb field
$
                 F(X)=sum_j q_j frac(X-p_j,norm(X-p_j)^3)
$
away from all sites.

*Theorem.* The number of connected components of
the real zero set, hence also the number of isolated
equilibria, is at most
$
       (k+m)^C min(2^(C m), 2^(m+L)), quad
       L=cases(floor(k/2)+1 & quad "one polygon", k+1 & quad "two polygons").
                                                               quad (1)
$
Here and below $C$ denotes an absolute constant
which may increase. The same bound holds for
the sum of the local complex multiplicities at
real zeros that are isolated on their local complex
branches.

In particular the count is polynomial for
$m=O(log k)$ and subexponential for $m=o(k)$.
When $k$ is a positive fraction of the total
number of sites the second bound saves an
exponential factor over counting all radical
choices. The #pn gives a polynomial estimate for
fixed $m$. We make the dependence on this number
explicit. Neither a lower bound on the separations
nor a comparison of the strengths is needed.

#pagebreak()
= Two ring sums

We first give a one-variable estimate of independent
interest. Take
$
       lambda_j=cos(j pi/k), quad 0<=j<=k .
$
Use real or complex coefficients $c_j$ of modulus
at most two, permitting zeros. Require that on
*one* parity of indices the coefficients are the
multiplicities of those cosine values among the
$k$ equally spaced angles of that parity modulo
$2pi$. Thus on this parity the internal values
have coefficient two and the endpoints, if present,
have coefficient one. In fact in the proof we just
need the indicated internal coefficients in the
middle of the list to be two.

Omit terms of weight zero. For $t>1$ use positive roots and put
$
  u(t)=sum_j frac(c_j,sqrt(t-lambda_j)), quad
  v(t)=sum_j frac(c_j,(t-lambda_j)^(3/2))=-2u'(t).               quad (2)
$
Let $P(t,U,V)$ be a nonzero complex polynomial of
total degree at most $D>=1$. Write
$
                W(t)=P(t,u(t),v(t)), quad K=k+D+2 .
$
Take $C_0=100$ and natural logarithms. If
$
                         k>=C_0 log(D+2),                       quad (3)
$
then $W$ is not identically zero and the total
order of its zeros on $(1,infinity)$ is at most
$K^C$. We can also include the orders at zero
of the two holomorphic expressions
$
     s^(3D) W(1+s^2), quad w^(2D) W(w^(-2)),                   quad (4)
$
using continuation from positive parameters.
The proof will bound zeros in complex disks
covering the stated intervals. There is no
arithmetic hypothesis on $P$.

#pagebreak()
= Why a short list of signs suffices

Put
$
       r_1=ceil(log_2 (D^2+1)), quad r_2=ceil(log_2 (2D+1)),
                          quad r=r_1+r_2 .
$
Thus $2^r<=C(D+1)^3$. Choose $r$ consecutive
indices of the prescribed parity with
$abs(lambda_j)<=1/2$. Indeed $r<=7log(D+2)$, and the interval of
angles of length $pi/3$ supplies at least $k/6-1$
indices of that parity under (3). Denote
the selected list by $J$, split in order into
$J_1,J_2$ of sizes $r_1,r_2$.

For $t in [2,3]$ form the vectors
$
      a_(j)(t)=(2(t-lambda_j)^(-1/2),2(t-lambda_j)^(-3/2)),
                    quad j in J .
$
Let $S,T$ consist of the sums with arbitrary signs
from $J_1,J_2$ respectively. For generic $t$ in
this interval all $2^r$ sums from the whole list
are distinct and no three are collinear, as will
be proved on the next page.

We claim that for such $t$ the set $S+T$ tests
all polynomials in two variables of degree at
most $D$. In other words only the zero polynomial
of that degree vanishes on the entire set. This
is the reason to use two blocks of signs. We
get enough tests without using a number of
independent sign changes linear in $D$.

The remaining terms of the two ring sums merely
translate this set by a vector depending on $t$.
The translation can be arbitrary for the qualitative
claim, and will be bounded in the quantitative one.

#pagebreak()
= Generic positions of the sums

Changing signs of the individual square roots
can be done independently over $CC(t)$. A small
loop around $lambda_j$ flips just that label,
and the other branch points are distinct. Thus
terms transforming by distinct sign characters
are linearly independent over the rational
functions, if each is nonzero. Indeed average
all changes of signs with the desired character.

Two different sign sums have first-coordinate
difference a nontrivial linear combination of the
inverse roots. This is nonzero as a germ. For
three distinct sign lists their two difference
vectors from the first are linearly independent
as vectors of coefficients. Binary vertices
cannot form a collinear triple, by looking at
any coordinate in which two of them differ.
Their planar determinant is a sum of terms
$
   b_(i j) frac(lambda_j-lambda_i,
             (t-lambda_i)^(3/2) (t-lambda_j)^(3/2)), quad i<j ,
$
where the $b_(i j)$ are four times the corresponding
two by two minors of the difference vectors.
At least one is nonzero. The pair characters
are distinct, so this determinant is also nonzero
as a germ.

There are at most $K^C$ exceptional $t$ for all
these statements together. For each difference
or determinant, clear the factors using
$product_(j in J) (t-lambda_j)^2$. The result is
polynomial in $t$ and the selected roots of degree
$O(r)$. Its product over the $2^r$ sign changes
is a nonzero polynomial in $t$ of degree at most
$C r 2^r$, by reducing squares. There are at most
$2^(3r)+2^(2r)$ tests. This proves the assertion.

#pagebreak()
= An interpolation set

Suppose a nonzero polynomial $H$ of degree at
most $D$ vanishes on $S+T$. Then the polynomials
$
                            H(X+t'), quad t' in T
$
in two coordinates $X$ vanish on more than $D^2$
distinct points of $S$. They must share an
irreducible curve component. Otherwise fix one
of them and combine the others linearly to
avoid all its finitely many irreducible factors.
This gives two polynomials without a common
component, contradicting Bézout. A nonzero
constant could not vanish on $S$ in the first
place.

Let $C'$ be such a component. Then all $C'+t'$
are components of the zero set of $H$. If $C'$
is not a line these translates are distinct.
Indeed invariance under any nonzero translation
makes the curve contain a line, by taking the
integer translates of one point and restricting
a defining polynomial to that line. An irreducible
curve containing a line is the line.

If $C'$ is a line, at most two $t'$ give any
one translate because $T$ has no collinear
triple. In either case there are more than $D$
components, impossible. This proves the claim.

Thus for each good $t$ the matrix evaluating
the $h=binom(D+2,2)$ monomials in two variables
of total degree at most $D$ at all these sums
has a nonsingular square submatrix of size $h$.
For use with arbitrary complex coefficients we
next check quantitative invertibility.

#pagebreak()
= A lower bound independent of the coefficients

Take $D+1$ different good $t$ on the grid
$2+j/L_0$, $0<=j<=L_0$, for an integer $L_0<=K^C$.
We can do this by page four, taking the grid
larger than the number of exceptions plus $D$.

At one such $t$ the selected vectors lie in the
field generated by a primitive $2k$-th root of
unity and $r$ square roots. The degree is at most
$2k dot 2^r<=K^C$. Put
$
     b_j=2L_0 (t-lambda_j), quad B_0=product_(j in J) b_j^2 .
$
These are algebraic integers since $2lambda_j$
is a sum of two roots of unity. If $a=(t-lambda_j)^(-1/2)$
then $b_j a$ is integral by squaring, and
$b_j^2 a^3=2L_0 b_j a$. Consequently multiplying
the monomial matrix on page five by $B_0^D$
makes its entries integral.

All conjugates of $lambda_j$ lie in $[-1,1]$,
so the conjugate sums have entries bounded by
$2r$. All conjugates of $B_0$ are bounded by
$(8L_0)^(2r)$. Hence the scaled nonsingular
determinant has all conjugates of modulus at most
$
                       h! (2r)^(D h) (8L_0)^(2r D h) .
$
Its norm is a nonzero integer. Taking the product
over the other embeddings and removing the scale
gives a lower bound $exp(-K^C)$ for the absolute
value of the original determinant. The cofactor
formula now bounds every entry of the inverse
by $exp(K^C)$.

#pagebreak()
= Starting a continuation estimate

Normalize the largest absolute coefficient of $P$
to one. For each of the grid points consider
$
          P(t,u_sigma (t),v_sigma (t)), quad sigma in {1,-1}^J,
$
changing the signs of just the selected terms.
Let $M_0$ be the largest modulus of these values
over the signs and the $D+1$ grid points. Then
$
                             M_0>=exp(-K^C).                    quad (5)
$
Indeed page six bounds by $exp(K^C) M_0$ all the
coefficients of the polynomial in the last two
variables translated by the unselected part of
the sums. Each such translation is bounded by
$2(k+1)$ per coordinate, whatever the allowed
complex coefficients in (2). Undoing the
translation costs at most another $exp(K^C)$ by
the binomial formula. Now interpolate the remaining
polynomials in $t$ of degree at most $D$. The
Lagrange formula with nodes in $[2,3]$ and gaps
at least $1/L_0$ again costs at most $exp(K^C)$.
The normalization proves (5).

It is important here that the determinant was
formed *before* translating the vectors. We need
no field degree estimate for all the unselected
roots, even those having nonzero coefficients.

We will pass (5) back to the original branches.
A separate trip from the grid to each selected
branch point would have a cost growing with the
product of two logarithms. Instead we make one
trip to the selected group and visit its members
in their order.

#pagebreak()
= Disk propagation

Use disks $B(c,R)$ with holomorphic continuation
to a neighborhood of $B(c,4R)$ and a common
upper bound $M>=1$ on the enlarged disks. If
successive disks have
$
                      B(c',R') subset B(c,2R)
$
and the analytic choices are continued along
them, their suprema $A$ and $A'$ satisfy
$
                             A'<=sqrt(A M).
$
This follows by the three-circles theorem. Thus
along $l$ steps a lower bound $exp(-K^C)$ at
the end gives such a lower bound for the initial
supremum, with a possibly larger exponent, provided
$log M<=K^C$ and $l<=C log K$.

We want this conclusion on disks centered at any
real
$
              1+c_0/k^2<=c<=200, quad R=(c-1)/100 ,
$
with $c_0>0$ a sufficiently small absolute constant.
Use the choices of (2) there. Along this interval
one can reach any point of $[2,3]$ in $O(log k)$
steps by varying $c-1$ in ratios close to one.
For example consecutive radii and their reciprocals
can have ratios bounded by $1+1/400$ while the
center moves by at most half the radius. The
enlarged disks stay off all branch points.

All the disks in this argument and on the next
page have bounded centers and enlarged disks at
distance at least $c_1/k^2$ from all branch points,
with fixed $c_1>0$. Hence (2) there has values
bounded by $C k^4$ on all choices. The normalized
polynomial gives $log M<=K^C$ as required.

#pagebreak()
= Visiting the branch points

Go to the grid point giving (5), then take a path
in the upper half-plane to the point at height
$1/(10 k)$ above the first selected cosine.
This takes $O(log k)$ further disks. Explicitly
go vertically to height one, horizontally and
then vertically down, using on the descent radii
equal to one hundredth of the height. Use bounded
steps in units of the radius as on page eight.
At the starting vertical piece the distance to the
branch points is already at least one, so fixed
radii suffice. At transitions one can insert a
bounded number of disks about the same center
with radii changing by factors less than two.

At the final height visit all the selected cosines
in their order. Successive distances are $O(1/k)$.
For each desired sign change traverse a full loop
of radius $1/(10 k)$ about the corresponding
cosine, starting at the point vertically above it.
The gaps to *all* other cosines there are at least
$1/k$ for large $k$, by the mean value theorem in
the middle of the list. Each loop thus changes
exactly the desired sign. Use radii $1/(1000 k)$
on this stage. The horizontal traversals and loops
take $O(r)$ steps altogether. Return along the
same path omitting all loops. The lengths here
count disks with the inclusion of page eight,
using center displacements at most half a radius.

The total number of steps is $O(log k+r)=O(log K)$.
The end value is the one giving (5). This proves
the claimed lower bound for the initial supremum
at every center on page eight.

#pagebreak()
= Zeros and the two ends

On each initial disk $B(c,R)$ the number of zeros
with order is at most $K^C$ by Jensen's formula.
Indeed use a point of the closed disk attaining
the lower bound, an outer radius $3R$ and count
zeros within $2R$ of that point. There are
$O(log k)$ such disks covering the real middle
interval, using the geometric spacing of page eight.

For the lower end put $s=sqrt(t-1)$ and use the
first expression of (4). It is holomorphic on
$abs(s)<=4R_s$, $R_s=1/(10 k)$, since
$1-cos(pi/k)>=2/k^2$. The only possible singular
term in $v$ comes from $lambda_0=1$ and has pole
order three. The enlarged disk has log supremum
at most $K^C$ by the same direct bounds after
clearing this pole. Use the disk of page eight
centered at $1+(R_s/2)^2$, with $c_0=1/400$.
Its positive square-root lift lies in
$R_s/4<abs(s)<R_s$. Thus the multiplier $s^(3D)$
still leaves supremum at least $exp(-K^C)$
on the disk of radius $R_s$. Jensen bounds the
zeros there including the center.

At infinity use $w=t^(-1/2)$, $R_w=1/6$. The
second expression of (4) is holomorphic for
$abs(w)<=4R_w$, since the inverse roots become
$w(1-lambda_j w^2)^(-1/2)$. Again the log supremum
is at most $K^C$. Use the disk of page eight at
$c=100$ for the lower bound on $abs(w)<=R_w$,
where its lift stays away from zero. This gives
the last Jensen estimate and proves the assertion
on page two.

#pagebreak()
= The spatial reduction

Use cylindrical coordinates $(rho,theta,z)$.
Rescale all strengths together, rotating the
angles if needed, to give the polygon with larger
absolute charge per vertex unit charge at angles
$2pi j/k$. The other polygon when present has
charge $-b$ with $0<b<=1$ at the intermediate
angles. Use $b=0$ if absent. Denote the axial
heights and rescaled strengths by $h_j,q_j$,
$1<=j<=m$.

For $rho>0$ take
$
                 t=frac(1+rho^2+z^2,2rho)>=1 .
$
The angular force vanishes exactly at
$theta=j pi/k$. It has a simple angular zero
there off the sites. We recall the calculation
from the #pn. Put $T=t+s$ for $s>0$, and take
$0<a<1$ with $a+1/a=2T$. Then
$
 sum_(j=0)^(k-1) frac(1,T-cos(theta-2pi j/k))
     =frac(2k a,1-a^2)
          frac(1-a^(2k),1-2a^k cos(k theta)+a^(2k)).
$
Indeed expand the Poisson kernel and sum the
Fourier series over the vertices. Integrate
against $s^(-1/2) dif s/pi$ to get the sum of
inverse square roots. Multiplication by
$(2rho)^(-1/2)$ gives the potential.

The angular derivative has the sign of
$-sin(k theta)$, with the quotient by that factor
strictly positive also at its zeros. Rotation
by $pi/k$ and negation preserve this property.
All differentiations through second order are
justified locally off the sites by the positive
distance bounds in the denominators and decay
at infinity. The axial terms are independent
of angle, proving the assertions.

#pagebreak()
= The meridian equations

Fix one of the $2k$ indicated angles. The cosines
of its differences from the polygon angles lie
in the list of page two. Take $c_j$ there to be
the total charge at the corresponding cosine,
zero for absent values. The unit polygon gives
exactly the required parity. On this meridian
set
$
 d_j^2=rho^2+(z-h_j)^2, quad l^2=2rho,         A=sum_(j=1)^m frac(q_j rho,d_j^3), quad
        B=sum_(j=1)^m frac(q_j (z-h_j),d_j^3)
$
with positive roots. The radial and vertical
field equations, multiplied by $l^3$, are
$
       u+(rho-t)v+l^3 A=0, quad z v+l^3 B=0 .                 quad (6)
$
In fact the radial component from a vertex has
numerator $rho-lambda_j$, so split it as
$(rho-t)+(t-lambda_j)$ in the sum.

The case $t=1$ means $rho=1$, $z=0$ and is
allowed only on a meridian without a vertex in
that direction. When allowed, the functions
$u,v$ are analytic there.

By choosing local analytic square roots of the
nonzero squared distances we have the same
equations holomorphically near each admissible
real point. The angular equation can be removed
with no change of local intersection multiplicity
since its angular derivative is nonzero and its
local zero is the fixed meridian. For the axis
we will use separate coordinates.

#pagebreak()
= Eliminating the axial radicals

Treat $t,U,V$ as coordinates, replacing $u,v$
in (6) by $U,V$. Use the algebraic equations
$
 2rho t=1+rho^2+z^2, quad l^2=2rho, quad
               d_j^2=rho^2+(z-h_j)^2
$
and the two equations (6) with denominators
cleared by $product_j d_j^3$. Use the open set
where $rho,z$ and all $d_j$ are nonzero. The
result is a surface, possibly disconnected.
Indeed $rho,z$ are free and the choices of roots
are finite and unramified. Then $t,V,U$ are
determined in order by the equations.

There is a nonzero polynomial $P(t,U,V)$ of
degree at most
$
                          D=2^(m+2)(3m+4)^2                    quad (7)
$
vanishing on this surface. The sum of the degrees
of the relevant surface closures is at most $D$
by Bézout. There are $m+2$ quadratics and two
rows of degree at most $3m+4$. Their linear
projections to $(t,U,V)$ have closures of
dimension at most two, with degree no larger
than that of the original component. Here we use
the standard degree inequality under projection
as in the #pn. For an image curve take a plane
projection to get one equation of degree at most
its degree. For an image point take a linear
form vanishing there. Multiplication over the
components gives the claim.

In particular every equilibrium with $rho>0$ and
$z!=0$ gives a zero of $W(t)=P(t,u(t),v(t))$.
In the range (3) with $D$ as in (7) we know this
is a genuine restriction, regardless of the
axial positions and charges.

#pagebreak()
= No simultaneous loss of the ring sums

We show that at every allowed real $t$ we have
$(u,v)!=(0,0)$. This is immediate with one
polygon. With both present, let $U_+,U_-$ be
the positive inverse-root sums for unit weights
at the two lists of cosines, indexed by
$cos(k theta)=1,-1$ respectively in page eleven's
formula. It suffices to show
$
                          (U_+/U_-)'<0
$
on $t>1$, since $v=-2u'$ and our combination
uses one nonzero constant weight for each list.

Write $K_+(T),K_-(T)$ for the corresponding
positive reciprocal sums in the same formula,
before integration. Their ratio
$
                      R(T)=frac((1+a^k)^2,(1-a^k)^2)
$
is strictly decreasing with negative derivative.
Also $H(T)=(log K_-)'(T)$ is increasing. Indeed
$K_-$ is a sum of positive log-convex functions
$1/(T-lambda_j)$, hence log-convex by Hölder's
inequality.

Use the probability measure on $s>0$ proportional
to $s^(-1/2) K_- (t+s) dif s$. The ratio
$U_+/U_-$ equals the expectation of $R(t+s)$.
Differentiation gives
$
            (U_+/U_-)' = bb(E) R' + bb(E)(R H)
                                    -(bb(E) R)(bb(E) H).
$
All integrals and differentiated integrals
converge locally uniformly for $t>1$. The first
term is strictly negative. The covariance is
nonpositive by integrating the product of the
two differences at independent samples, since
the functions are oppositely monotone. This
proves the claim.

#pagebreak()
= Counting at a fixed parameter

For fixed $t>1$ the meridian lies on the conic
$
                         (rho-t)^2+z^2=t^2-1 .
$
It is smooth and its real circle has $rho>0$.
The square roots in (6) are now those of
$2rho$ and $rho^2+(z-h_j)^2$, with $u,v$ constant.
There are at most $(m+2)^C$ common zeros on
the physical branches, counting the minimum
order of the entries restricted to the conic.

Indeed continue toward either point
$rho=0,z=plus.minus ii$ of this complex conic.
All the axial squared distances are nonzero there
because the $h_j$ are real. Thus the last terms
in (6) tend to zero, and the first parts tend to
$
                            u-t v, quad plus.minus ii v .
$
By page fourteen they cannot both be zero.
In fact the second entry if $v!=0$, or the first
if $v=0$, is not identically zero on *any* branch.
The continuation is possible from any ordinary
point because just finitely many points are
excluded.

Apply the #pc on this conic to that scalar.
Its radicands have bounded degree and its
coefficients after reducing squares and clearing
negative powers have bounded degree per term.
The common polar divisor has degree $O(m+1)$,
and there are $O(m+1)$ terms. The positive roots
give one packet. This proves the indicated
polynomial bound.

If $t=1$ is allowed, the conic becomes the two
complex lines $rho=1 plus.minus ii z$. Each line
still contains one of the two test points above.
The same argument bounds the restricted orders
on each line at the point $(1,0)$.

#pagebreak()
= The equatorial line and the axis

In a fixed meridian on $z=0$ the radial field
is not identically zero on any physical open
interval of positive radii. When a vertex is on
that ray, its singularity at $rho=1$ proves this
on both sides. If none is there we have only one
polygon and the nearest vertex pair has cosine
$lambda=cos(pi/k)$. The corresponding radial
term is a nonzero constant times
$
                   frac(rho-lambda,(rho^2-2rho lambda+1)^(3/2)).
$
Its denominator has simple radical contacts at
$rho=e^(plus.minus ii pi/k)$ and its numerator
does not vanish there. Other cosine values have
different contacts, and the axial sites have
only imaginary or zero contacts. Continuation
from the positive ray toward one of these two
points proves nonvanishing as a germ. Consequently
the #pc on a line bounds the number of equatorial
zeros per ray with restricted orders by $(k+m)^C$.
The same order estimate applies at $rho=0$ if
that point is off all sites.

On the axis the transverse components vanish
by symmetry. The axial component is
$
     frac(k(1-b) z,(1+z^2)^(3/2))
                      + sum_(j=1)^m frac(q_j (z-h_j),abs(z-h_j)^3).
$
When $m>0$ this is nontrivial on every axial
interval by divergence at a finite endpoint.
When $m=0$ it is nontrivial unless $b=1$. Its
isolated physical zeros with their axial orders
are bounded by $(m+2)^C$, again by the #pc.
For $m=0,b=1$ the entire axis is an equilibrium
component if there are only finitely many
off-axis equilibria. In general the axis in
that case is one connected subset.

#pagebreak()
= Local multiplicity off the axis

With (3) and (7), pages thirteen through sixteen
already give the bound $2^(C m) k^C$ for distinct
off-axis points. Indeed sum the fixed-parameter
bound over the polynomially many zeros of $W$,
then include the equatorial count and all meridians.
We record why high local multiplicities cost no
more than a change in $C$.

Let $I$ be the analytic ideal generated by the two
meridian field components near an off-axis zero.
Then
$
                            z^D W(t) in I .                    quad (8)
$
To see this, write
$
  V_*=-l^3 B/z, quad U_*=-(rho-t)V_*-l^3 A .
$
The polynomial of page thirteen gives
$P(t,U_*,V_*)=0$ as a meromorphic identity.
The two differences $z(v-V_*)$ and $z(u-U_*)$
belong to $I$ by (6). The two starred expressions
have denominators at worst $z$. Subtracting the
two polynomial evaluations one factor at a time
proves (8) even at $z=0$.

Use the following elementary length estimate.
In the quotient of a local ring by $I$, if
$a_1 dots.c a_j=0$ then the length is bounded
by the sum of the lengths after dividing out
each $a_i$ separately, when these lengths are
finite. Filter by the successive product ideals.
Each subquotient is an image of the quotient
by the next factor. Units contribute zero.

Apply this to (8). The factor $z$ is used $D$
times and contributes at most the corresponding
equatorial orders. For $t=t_0$ the factor $t-t_0$
occurs with the order of $W$ at $t_0$. At $t_0=1$
when allowed use (4) as an upper bound on this
order.

#pagebreak()
= The conic factors

For $t_0>1$ the quotient by $t-t_0$ is the local
ring on the smooth conic modulo the restricted
equations. Its length is the minimum order of
those equations. For $t_0=1$, up to a unit the
factor is the product of the two linear equations
on page fifteen, so use the sum of their individual
bounds. These lengths are finite. This proves
local complex isolation of the off-axis equilibria
under (3). The total contributions of all such
factors are bounded on each meridian by
$
                  (m+2)^C K^C+D (k+m)^C ,
$
by pages two, fifteen and sixteen. Here and in
what follows, complex multiplicity at an isolated
zero means the length of its local analytic
quotient.

== A meridian at the axis

Suppose now that an axial equilibrium is isolated
on the real axis. Use the signed meridian coordinate
$rho$ near that point along one of the indicated
directions. All meridian field components are
analytic there. Pass to the local cover
$rho=xi^2$ and set
$
       L=1+rho^2+z^2, quad w=xi sqrt(2/L),
                      quad t=w^(-2), quad l=sqrt(2) xi .
$
Here $L$ is a unit since the point is real and
$rho=0$. Use its positive square root. Along
positive $xi$ the two equalities in (6) still
represent $l^3$ times the field components,
and the identities extend as germs. The second
expression of (4) is holomorphic in $w$ at zero
and is not identically zero by page two.

#pagebreak()
= A length estimate at the axis

In this local cover, with $I$ pulled back, we have
$
                  z^D w^(2D) W(w^(-2)) in I .                  quad (9)
$
Indeed $t$ has a pole of order two in $w$.
The products $z w^2 V_*$ and $z w^2 U_*$ are
holomorphic, as are $u,v$. Equation (6) expresses
$z(v-V_*)$ and $z w^2(u-U_*)$ as combinations
of the field components with holomorphic multipliers.
For the second this uses $w^2(rho-t)$ holomorphic.
In the subtraction proving (8), clear each factor
by $z w^2$, including powers of $t$. Each monomial
has at most $D$ factors, proving (9).

Now $w$ is $xi$ times a unit. By (4) the left side
of (9) is a unit times
$
                              z^D xi^j, quad j<=K^C .
$
The quotient at $xi=0$ has length the order of
the axial field at this point. For $z=0$, if
present, the radial order on the equatorial line
is multiplied by two by the cover. Thus the lengths
on page sixteen and the product estimate give a
total meridian bound $2^(C m) k^C$ at all isolated
axial points. This implies the same bound downstairs,
since $rho=xi^2$ makes a free local extension
of rank two with basis $1,xi$.

It remains to pass from the meridian bounds to
the three-dimensional local quotient at the axis.
One cannot simply use cylindrical coordinates
there.

#pagebreak()
= The angular factor at the axis

Write $X,Y$ for the horizontal coordinates near
an axial point and take the angular derivative of
the potential
$
           (X partial_Y -Y partial_X) sum_j frac(q_j,norm(X_"sp"-p_j)),
                         quad X_"sp"=(X,Y,z).
$
This belongs to the full field ideal. It vanishes
on each of the $k$ meridian planes at angles
$j pi/k$ modulo $pi$. Their distinct linear
equations therefore divide it jointly in the
local analytic ring. Their product is a nonzero
multiple of the real polynomial whose polar
expression is $rho^k sin(k theta)$.

The remaining factor is a unit. Indeed set
$C_*=1+z^2$ and expand the unit polygon terms as
$
             (C_*+rho^2-2rho cos(theta-theta_j))^(-1/2).
$
Every angular harmonic of frequency $l$ before
summing is of degree at least $l$ in $rho$, by
the binomial formula. Summation kills all
frequencies except multiples of $k$. The first
angular term at degree $k$ comes from the
$k$-th power of $2rho cos(theta-theta_j)$,
with a positive coefficient at the real axial
height. Its frequency $k$ gives a nonzero
multiple of $rho^k cos(k theta)$. Rotation
by $pi/k$ and the negative sign of the second
polygon reinforce this coefficient. Axial terms
have zero angular derivative. After angular
differentiation we obtain a nonzero coefficient
of the indicated product of lines, proving the
unit claim.

Use the product length estimate on page seventeen
with the full field ideal. On each meridian plane
the transverse component vanishes and the other
two are exactly the meridian components. Thus
the sum of the bounds of page nineteen over $k$
planes suffices. This finishes both small-$m$
claims under (3).

#pagebreak()
= A complementary estimate

We prove the second bound of (1) for all $k,m$.
Again use the $2k$ open meridians and the axis.
On one meridian there are at most $L$ distinct
ring distance polynomials
$
                   rho^2-2lambda_j rho+1+z^2 .
$
For one polygon the indices of one parity give
at most $floor(k/2)+1$ values. For two polygons
the whole list has size $k+1$. Add the $m$ axial
squared distances. Call the resulting list
$Q_i$, $1<=i<=p$ with $p<=m+L$, and use variables
$r_i^2=Q_i$. Repetitions can be kept.

Near a physical point all the $r_i$ are nonzero.
Each meridian field component has a numerator
of degree $O(p+1)$ in these coordinates after
clearing the common denominator $product_i r_i^3$.
Thus by the isolated-intersection Bézout bound
the total local complex multiplicity at isolated
complex zeros on this open sheet is at most
$
                         2^p C(p+1)^2 .                         quad (10)
$
Indeed the $p$ lift equations are quadratic, and
the two cleared equations have the stated degrees.
The covering is locally an isomorphism at each
such lift. The estimate for any finite sample
also follows by perturbing the lifted polynomials
generically and using conservation of local
intersection number before ordinary Bézout.

This bound applies also to the meridian
restrictions at an axial equilibrium that is
isolated as a complex zero of the full system.
In fact the restricted quotient is then finite.
Use the angular factor on page twenty to sum
the meridian estimates at those points.

#pagebreak()
= Real components without complex isolation

The same exponential factor suffices for real
connected components. On an open meridian use
$rho>0$, $Q_i>0$, the positive roots, and write
$F_1,F_2$ for the two unscaled meridian components.
Take any finite list of points from distinct
connected components of their common zero set
on this domain. Put
$
     H=rho^2+z^2+rho^(-2)+sum_i 1/Q_i, quad
     G_e=F_1^2+F_2^2+e H, quad e>0 .
$
Take $C_1$ larger than the values of $H$ at
the sample. Its closed sublevels are compact
in the domain.

For small $e$ the sampled points belong to
different components of $G_e<=e(C_1+1)$.
Indeed these sets are nested as $e$ decreases,
and compact inside $H<=C_1+1$. Two points
remaining in the same component along a sequence
decreasing to zero would belong to the nested
intersection of those compact connected components.
This is connected and contained in the common
zero set, a contradiction.

Choose a regular value of $G_e$ strictly between
$e C_1$ and $e(C_1+1)$ by Sard's theorem. In the
corresponding closed sublevel each sampled point
is interior and still in a separate component.
A nonconstant linear function attains a maximum
on each of these compact components at a boundary
point. It cannot have an interior maximum.
The regular level there is a smooth curve and
the restriction of the linear function has zero
derivative. Choose its direction generic so these
critical points are nondegenerate, using regular
values of the normal map on the level.

#pagebreak()
= Paying for the tangencies

Each of the selected maxima is a simple solution
of two equations in the meridian. One fixes the
regular value. The other takes the derivative of
$G_e$ in the fixed direction parallel to the
linear function's level lines. The two derivatives
are independent by nondegeneracy of the constrained
maximum. In local coordinates with the tangent
horizontal, this just uses the nonzero vertical
derivative and the nonzero second horizontal
derivative of $G_e$ there.

After adjoining the same $p$ radicals both equations
clear to degrees $O(p+1)$. For example
$
                    partial_r r_i=frac(partial_r Q_i,2r_i)
$
for a base derivative in direction $r$. The
terms in either equation have denominators cleared
by $rho^4 product_i r_i^(10)$, which is nonzero.
Thus ordinary Bézout as on page twenty-one bounds
the number of samples by $2^p C(p+1)^2$.

Summing over meridians and adding the axial
components of page sixteen bounds the number of
connected components in space. Indeed the
connected pieces of these sets cover the full
equilibrium set. This proves the second bound
of (1) without any assumption about complex
isolation at a real point.

Finally, if (3) fails with (7), then
$k<=C(m+1)$. In this range the second bound
already gives $(k+m)^C 2^(C m)$ after increasing
$C$. This proves (1) throughout.

#pagebreak()
= Scope of the estimates

The moment estimate on page two is useful when a
polynomial elimination produces a relation of
degree exponential in the number of additional
sites. Expanding that relation directly in the
ring radicals could introduce all their signs.
The short visits of page nine instead require
only logarithmically many sign changes. The
interpolation cost is controlled because the
selected cosines lie in a number field of degree
at most $2k$ and are well spaced in the middle
of the list.

Neither the axial heights nor the strengths
enter the number field calculation. In particular
there is no discretization of the axial parameters
and no cost for tiny perturbations of them. The
case of opposite polygons of exactly the same
absolute charge is included.

When $m$ is much larger than $k$, the exponent
$m+L$ in the second estimate still charges all
the axial signs. The meridian equations depend
on the axial distances through two variables.
The argument does not produce a comparable
one-variable continuation estimate for those
distances. Thus (1) gives no fixed improvement
in base as $m/k$ tends to infinity. It also does
not treat arbitrary perturbations of the polygon
positions or of the equal weights within a
polygon.

The counts above are on paper. The ingredients
taken from the other notes are the angular
calculation of the #pn and its projection degree
inequality, and the one-variable and conic
bounds from the #pc.
