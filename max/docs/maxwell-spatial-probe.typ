#set document(title: "One probe at spatial arrays with multiple circle contacts")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let sph = link("maxwell-sphere-collars.typ")[sphere estimate]
#let cap = link("maxwell-cone-capacity.typ")[local projection lemma]
#let cp = link("maxwell-complex-planes.typ")[jet construction]
#let jp = link("maxwell-jet-product.typ")[change of coordinates theorem]
#let rp = link("maxwell-robust-probe.typ")[robust count]
#let detc = link("maxwell-spatial-collars.typ")[fixed strength estimate]
#let ii = math.upright("i")
#let dc = $dif dif^c$
#let Re = math.op("Re")
#let dist = math.op("dist")
#let pr = math.op("Pr")

= One probe with several sites near a circle

Take distinct sites $p_0=0,p_1,...,p_n$ in the
ball of radius two in real three-space. Give
$p_0$ a variable charge $t$, and take fixed real
charges $abs(q_i)<=1$ for $i>=1$. Put $N=n+2$,
$n>=1$. Use $L>=log N$ with all gaps at least
$e^(-L)$ and assume the following.

+ At active fixed sites $abs(q_i)>=e^(-L)$.
  Inactive sites have zero charge.
+ Every triangle of active fixed sites, also
  allowing the probe as a vertex, has double
  area at least $e^(-L)$.

For the active fixed sites use the parameters
$kappa,b$ of page two of the #sph. Thus $kappa$
bounds the number of edges in a cyclic ordering
crossing any threshold of
$
             abs(a+c dot p_i+d norm(p_i)^2)
$
with complex coefficients. We can take
$kappa=O(n^(2/3))$. At each triangle of active
fixed sites use its circumcenter $c_*$, radius
$R$ and a unit normal $w$. Put $z=c_* plus.minus ii R w$,
and $Q_i (x)=(x-p_i) dot (x-p_i)$ with bilinear dot
product. Take $b$ the largest number of active
fixed sites with
$
                           abs(Q_i (z))<=e^(-L)
$
at any such $z$. Use $b=1$ without triangles on
the fixed list, and $kappa=1$ for at most one
active fixed site.

We allow exact circles and arbitrarily small
defects from circles. The #detc has a different
test on four sites and no variable charge. Here
we can also control a full neighborhood of the
sampled array.

#pagebreak()
= A robust bound

Write $A=kappa L+b$, $B=L+H+s$, with $H,s>=0$.
Sample $t$ uniformly in any interval of length
$e^(-H)$ in $[-1,1]$.

*Theorem.* Except with probability at most $e^(-s)$
the following holds simultaneously for all
changes to the sites and strengths satisfying
$
 abs(t'-t)&<=exp(-C(A+B)), \
 max_(0<=i<=n) norm(p'_i-p_i)+max_(1<=i<=n) abs(q'_i-q_i)
                                    &<=exp(-e^(C A) B).
$
With $q'_0=t'$, the number of distinct real zeros
of $sum_(i=0)^n q'_i frac(x-p'_i,norm(x-p'_i)^3)$
off the new sites is at most
$
                          e^(C A) B .                         quad (1)
$
The count is finite and includes all singular
equilibria. Before any changes its expectation is
at most $e^(C A)(L+H)$, by integration of the tail.
All constants $C$ are absolute and may increase.

For example with $L=O(log n)$, $b=o(n)$ and $H,s$
polynomial the bound is subexponential. With a
bounded number of rational curves of bounded
degree we have $kappa=O(1)$, so $b=O(log n)$ gives
a polynomial count. In that case even rounding
the sampled charge to inverse polynomial precision
is allowed for $H,s=O(log n)$, with sufficiently
large powers.

For a spatial example use the origin and the
points $(a,a^2,a^3)$ for $a=i/n$, $1<=i<=n$.
Use any signs with inverse polynomial strength
margins. Projection to the first two coordinates
gives the triangle bound by Vandermonde. Every
four lifted affine columns $(1,p_i)$ have determinant
bounded below in modulus by an inverse power
of $n$. The imaginary part of $Q_i (z)$ is the
plane equation times $2R$ up to sign. Thus for
$L=C_0 log N$ large enough we have $b<=3$.

#pagebreak()
= The angular jet test

Use Hermitian norms on complex space. Write
$
        h(x)=sum_(i " active") frac(q_i x times p_i,Q_i (x)^(3/2)).
$
This is the negative of the angular field in the
#rp. A minor test is unchanged by the sign. Near
a real center take *any* local choices of roots.

For any three-component germ $g$ at $x_0$ and
orthonormal two-frame $U$, use the coefficient
matrix in two complex variables $w$ for
$
         w^beta g_j (x_0+U w), quad abs(beta)<=Q,
                     quad j=1,2,3 .
$
Keep the $M_Q=binom(Q+2,2)$ rows through total
order $Q$, using ordinary Taylor coefficients.

*Jet theorem.* Assume at least one active fixed
site. For $J>=L$ take any real center satisfying
$
   norm(x_0)<=e^J, quad
       Q_i (x_0)>=e^(-L) max(1,norm(x_0)^2)
                             quad (i " active").             quad (2)
$
There are integers
$
             1<=K, quad K(K+6)<=Q<=e^(C A)
$
and a real frame giving a minor for $h$ of size
$M_Q-K$ and modulus at least
$
                          exp(-e^(C A) J) .                   quad (3)
$
In particular the order bound is independent of
$J$. Even the center at the probe is allowed.

We prove the test on paper and apply pages five
to thirteen of the #rp. The dependence on $J$
is needed for the *linear* dependence on $B$ in
(1). A power of $J$ in the jet order would also
enter the count.

#pagebreak()
= How we find a plane

Throughout the jet proof write $E$ for changing
bounds $exp(C A)$. These bounds absorb $N,L$,
products and any fixed powers. In particular a
fixed number of successive choices polynomial in
earlier bounds still costs $E$. A visible size
means at least $exp(-E)$. For now $J$ does not
enter.

We will start with a direction in which a scalar
component of $h$ has a visible coefficient of
order at most $E$. A contour in this direction
gives a monic polynomial whose roots detect that
scalar. We then need a slice over which the *whole*
vector is never very small at those roots. To find
it we vary the sphere through the chart. The #sph
excludes small values on an entire interval in a
projection. Moving to a suitable sphere can cost
a log separation as large as $E$, which is why
linear dependence on that separation there is useful.

There are two constructions of slices.

+ On ordinary spheres we will use a real tangent
  coordinate and the squared radius. The first
  direction is obtained with a null line on one
  sphere, possibly displaced from the center.
+ Near the probe or infinity the limiting sphere
  degenerates to the null cone. Instead we first
  work at its vertex and start with a null line
  through that point. On nearby spheres we vary
  one null coordinate on a much shorter scale than
  the other. This requires the freedom to change
  the metric in (12) of the #sph.

We give a common extraction of a minor first.
This is a local use of pages nine and seventeen
to twenty of the #cp. We include details to
specify the precision and the allowed changes
of coordinates.

#pagebreak()
= Choosing a contour

Use a three-component holomorphic germ $g$
in three variables centered at zero. Consider
coordinates $(t,v,d)$ in which the axis
$(t,0,0)$ has some scalar component $a$ of $g$
with a visible coefficient through order $m<=E$.
We allow a family of coordinate changes with the
*same* parametrized axis. Assume $g$ in each
coordinate system, the maps and their inverses
are holomorphic with bounds $exp(E)$ on polydisks
of visible radii, uniformly. Coordinates may be
complex.

There is a visible $r>0$ as small as needed
below any prescribed visible upper bound,
such that $a(t,0,0)$ is dominated by one term
of order $k<=m$ on
$
                    r/8<=abs(t)<=2r .
$
Here the sum of the remaining absolute values
is less than one tenth of the indicated term in
modulus, and that term is visible there. Indeed
the coefficients are bounded by $exp(E(j+1))$
at order $j$, by Cauchy. For the terms through
$m$ choose $-log r$ avoiding gaps of less than
$100(m+1)$ between the finite log moduli at $r$.
Each pair excludes length at most $200(m+1)$.
Enlarging the starting log scale by a polynomial
in $E,m$ suffices. This allows the indicated
change in radius, and the largest term at $r$
is at least $exp(-E)r^m$ for $r<=1$. The geometric
tail is negligible by taking the starting scale
large enough after the coefficient bounds.

For $d=0$, $abs(v)<=beta$ with $beta>0$ visible
and sufficiently small, keep a visible lower
bound on the annulus by the derivative bound.
Choose $beta$ uniformly over the family, allowing
any further prescribed visible upper bound. Each
fiber over $v$ has exactly $k$ zeros of $a$ in
$abs(t)<r$, all in $abs(t)<r/8$, by Rouché.

#pagebreak()
= The extra slice we need

Suppose some member of the family has a parameter
$v_*$ with $abs(v_*)<=beta/4$ such that on $d=0$
$
        norm(g(t,v_*,0))>=exp(-E) quad (abs(t)<=r).           quad (4)
$
We claim that in the *original* variables the
matrix of page three for $g$ in some real frame
has a minor of size $M_Q-K$ of visible modulus,
$1<=K$, $K(K+6)<=Q<=E$.

On this plane write $W(t,v)$ for the monic polynomial
in $t$ with the $k$ zeros of $a$ including multiplicity.
Its coefficients are holomorphic by contour integration
of the logarithmic derivative and Newton's identities.
The quotient $W/a$ is holomorphic and bounded by
$exp(E)$ on the closed cylinder by the contour
lower bound. Use the Cauchy integral of the quotient
on the boundary to see joint holomorphy.

If $k>=1$ choose a constant row of norm at most
one giving a scalar $l$ from $g$ with visible
modulus at all $k$ zeros over $v_*$. For instance
try a real row uniform in the cube $[-1/2,1/2]^3$.
At each zero fix the other two coordinates and
use a component of modulus at least
$exp(-E)/sqrt(3)$ by (4). The excluded length
for the remaining coordinate is at most
$2sqrt(3)epsilon$ at threshold $epsilon exp(-E)$.
Take $epsilon=1/(10(k+1))$ and use the union bound.

The product
$
                 Phi(v)=product_(W(t,v)=0) l(t,v)
$
then has visible modulus at $v_*$ and is bounded
by $exp(E)$ on the whole $v$ disk. Take the empty
product for $k=0$.

#pagebreak()
= Two relations

For $k>=1$ the product is holomorphic and has an
identity
$
                       Phi=B a+D l
$
with holomorphic multipliers bounded by $exp(E)$
on $abs(t)<=r/2$, $abs(v)<=beta$. Indeed divide $l$
by $W$ in $t$ using the contour $abs(t)=r$ as on
page eighteen of the #cp. The denominator $W$
there has modulus at least $(7r/8)^k$. The quotient
on the smaller cylinder and the coefficients of
the polynomial remainder cost at most $exp(E)$.
The determinant of multiplication by the remainder
modulo $W$ equals $Phi$, including at repeated
roots by triangularizing multiplication by $t$.
Apply the adjugate to the constant one, then
divide by $W$ and use $W/a$. The monic divisions
take $O(k)$ steps per column, each with growth at
most $exp(E)$, and determinant expansion costs
at most $k!$ products per entry. This proves the
identity with the stated bounds.

Some coefficient of $Phi$ through order $m'<=E$
has visible modulus. In fact if the upper bound
is $exp(M)$ and the value at $v_*$ is at least
$exp(-M)$, $M>=1$, use Cauchy and $abs(v_*)<=beta/4$
to discard all terms beyond $ceil(10M)$. Here
$beta<=1$. Apply page five to choose a visible
$sigma>0$ and $j<=m'$ with
$
 abs(Phi_j) sigma^j>=exp(-E), quad
 sum_(p!=j) abs(Phi_p) sigma^p<=frac(1,2) abs(Phi_j) sigma^j ,
$
where $Phi_p$ is the coefficient of order $p$.
Use $j=0$ if $k=0$.

We will use the monic leading term of $W$ and
this large term of $Phi$ for different rows of
the same matrix.

#pagebreak()
= Recovering a real frame

Put $D_0=k+j+1$, $K=binom(D_0+1,2)$, $Q=K(K+6)$.
In the coordinates $t,v$ keep all rows $t^a v^b$
with $D_0<=a+b<=Q$. For the column indexed by
that row use the coefficients of
$
      cases(t^(a-k) v^b W(t,v) & a>=k,
            t^a v^(b-j) Phi(v) & a<k).
$
Here the letter $a$ in the indices is an exponent.
The square matrix is triangular in blocks by
$t$-degree. The diagonal blocks for $a>=k$
are identities. For $a<k$ conjugate the block by
the diagonal with entries $sigma^b$. The row
sums off the diagonal are at most half the
modulus of the common diagonal $Phi_j$, by
page seven. Hence every eigenvalue has visible
modulus. This proves a visible determinant bound,
since the matrix size is at most $E$.

The columns are combinations of the shifted Taylor
columns of $g$ by the two relations, using $W/a$
with the original scalar on page five. Coefficient
sums cost $exp(E)$ by Cauchy on the smaller
cylinder, truncating through degree $Q$. Expand
by multilinearity to get a visible original minor
in these coordinates.

Finally use pages two and three of the #jp for
one list and first power, with the chosen change
of coordinates. Its new orders are polynomial in
$Q$ and still satisfy the required lower relation.
The needed coefficients of the list and both
directions of the coordinate change are bounded
by $exp(E)$ through these orders by Cauchy.
The log precision increases by at most a polynomial
factor in $Q+2$. This proves the claim of page six
in a real frame in the original variables.

#pagebreak()
= At the two ends

First work at $y=0$ with either of the germs
$
 g(y)&=sum_(i " active")
       frac(q_i y times p_i,(a_i-2y dot p_i+c_i y dot y)^(3/2)), \
  (a_i,c_i)&=(norm(p_i)^2,1)
                       quad "or" quad (1,norm(p_i)^2) .
$
In the first case $g=h$. In the second case take
$x=y/(y dot y)$, so with compatible choices
$
                        h(x)=sqrt(y dot y) g(y) .             quad (5)
$
Both germs are bounded by $e^(C L)$ on a complex
ball of radius $e^(-C_0 L)$ for large $C_0$.

Choose a real orthonormal basis with
$nu=(e_1+ii e_2)/sqrt(2)$ such that
$
               b_i=-2nu dot p_i/a_i
$
have pairwise gaps at least $e^(-C L)$.
Indeed the points $p_i/a_i$ are separated at
this precision, using the distance formula
for inversion in the first case. Choose $e_3$
outside small caps about all signed difference
directions. Caps of radius $1/(10 N^2)$ suffice
by the sum of their areas. The modulus of the
dot product with $nu$ is the length projected
perpendicular to $e_3$, divided by $sqrt(2)$.

At $y=t nu$ divide the vector by $t$. Up to
binomial factors of modulus at least one its
Taylor coefficients are
$
          sum_i frac(q_i nu times p_i,a_i^(3/2)) b_i^j .
$
Each vector coefficient of $b_i^j$ has norm
at least $e^(-C L)$, since
$norm(nu times p_i)>=norm(p_i)/sqrt(2)$.
The inverse Vandermonde matrix costs $exp(N^C L)$
by the gap and size bounds. Hence one component
of $g(t nu)$ has a visible coefficient through
order $n$.

#pagebreak()
= Spheres degenerating to a null cone

For real $abs(c)<=1/100$ take the coordinate maps
$
 y=t nu+(c v^2+d) overline(nu)+v sqrt(1-2c t) e_3 ,
$
with the square root near one. They have the same
$t$ axis and bounded analytic inverses on fixed
small balls. On $d=0$ we have $y dot y=v^2$.
Choose $r,beta$ on page five, with both smaller
than $e^(-C_0 L)$ for a sufficiently large fixed
$C_0$ and $beta<=r/100$.

Take $v_*$ real in $[beta/8,beta/4]$. The relevant
squared radius for the #sph is
$
                 s=v_*^2 quad "or" quad s=v_*^(-2)
$
respectively. Choose $v_*$ so $e^(-H_*)<=s<=e^(H_*)$
and its separation from the exceptional numbers
of page three there is at least $e^(-H_*)$, for
some $L<=H_*<=E$. Indeed there are at most $C N^3$
numbers and the possible real interval of radii
squared has visible length.

In either case take the local representative
$Y=(y,1)$ of page four there. Then $y dot y=s a^2=v_*^2$
with $a=1/max(1,s)$ and
$
              G_i=a_i-2p_i dot y+c_i v_*^2, quad K=g(y).
$
Thus it suffices to work with the same homogeneous
field in a chart near a small sphere, even for
the inverted case. No triangle tests involving
the *inverted* sites have been used.

We claim that for some $c$ the entire disk
$abs(t)<=r$ at $v_*,d=0$ satisfies (4). The test
scale $r$ may be much larger than $v_*$. We use
a separate scale for each null coordinate.

#pagebreak()
= A metric for the two scales

On the unit ball of $(xi,eta) in CC^2$ use
$
 y=R xi nu+v_*^2 eta overline(nu)
                       +v_* sqrt(1-2 R xi eta) e_3 ,
                    quad R=20 r .
$
This parametrizes part of the sphere and contains
the desired disks at $eta=c$ in the ball of
radius $1/10$. Put $m=v_*^2$. On the orthonormal
directions $nu,overline(nu),e_3$ and the last
coordinate of the representative take the
diagonal map $A_*$ with entries
$
                   m/R, quad 1, quad m/v_*, quad m .
$
It has norm one and inverse norm $e^U$ with
$1<=U<=E$. In these coordinates
$
        A_* Y/m=(xi,eta,sqrt(1-2R xi eta),1).
$
Hence $omega_(A_*)=dc log norm(A_* Y)$ dominates
a constant times $omega_0=dc(abs(xi)^2+abs(eta)^2)$.
Use the ordinary projective metric in the chart
of last coordinate one, on a bounded set containing
this graph. The first two coordinates give the
required lower bound for its derivative.

Let $f,T,V$ be as on pages eight and nine of the
#sph with this map and parameter $P>=1$ to be
chosen sufficiently large. The distances in the
chart have moduli and inverse moduli bounded by
$e^(C L)$, with relative variation at most $1/(100N)$
by the choices of $r,beta$. All truncations vanish.
Rotate the roots by fixed phases to be positive
at the center. As on page fifteen there, $V>=c_1>0$
on the chart for an absolute $c_1$, also for the
metric factor since the exponent is $1/U$.
This holds with the original signs in $K$.

#pagebreak()
= A slice at either end

Here $norm(K)<=e^(C L)(R+v_*)$ by page nine and
the field vanishes at the vertex $y=0$. Thus
for $C_0$ sufficiently large and $P>=C L$,
$f<=0$ on the chart. Also $f<=-P/2$ wherever
$norm(g)<=e^(-P)$, and
$norm(nabla f)<=e^(P+C L)$ by differentiation
in $(xi,eta)$. Indeed all terms before taking
the logarithm are given by a vector of size at
least $e^(-P-C L)$ with first derivatives bounded
by $e^(C L)$, and the smooth projective factor.

From (12) of the #sph and the metric bound,
$
             integral ((1-f)omega_0+T)(omega_0+T)
                     <=e^(C A) H_* U <= E .
$
The bound is independent of $P$. As on its page
sixteen apply the #cap to the projection onto
$Re eta$. More explicitly, if $norm(g)<=e^(-P)$
somewhere on every such disk, take the resulting
points in the ball of radius $1/10$ with
$eta=c$ for every $abs(c)<=1/100$. The logarithmic
potential of uniform measure on this real interval
is bounded by an absolute constant on the unit disk.
The slice estimate and one-point lower bound on
pages seven and eight of that lemma, with depth
$P/2$, imply $P<=C E$.

Take $P$ larger, still at most a new $E$. This
contradiction supplies (4) for one $c$. By page
eight we have a real frame with visible minor
and orders bounded by $E$ at the origin for each
germ on page nine. The proof worked for each
choice of signs.

We next move these tests slightly and return from
the inverse chart. Only this return will need
the upper bound $e^J$ from (2).

#pagebreak()
= Moving away from the vertices

The same minor for $g$ persists at every center
$norm(y)<=exp(-E_1)$ with $E_1=e^(C_1 A)$ for
an absolute $C_1$ sufficiently large. Indeed
the coefficients in that matrix and their first
derivatives cost at most $exp(E)$ by Cauchy
on the balls of page nine. The minor size is at
most $E$, so the same bound holds for the
derivatives of the determinant. Choose $E_1$
large after these bounds and (3) at the vertex,
using its visible version of page twelve. The
estimates are uniform in the signs. This proves
the jet theorem for $norm(x_0)<=exp(-E_1)$.

Now suppose $exp(E_1)<=norm(x_0)<=e^J$. Put
$y_0=x_0/norm(x_0)^2$. We have the minor at $y_0$
for the second germ $g$. The coordinates in (5)
and their inverses, centered at the corresponding
points, have bounds $e^(C J)$ on balls of radii
$e^(-C J)$. This includes the factor $sqrt(y dot y)$
and its reciprocal, using $norm(y_0)>=e^(-J)$.
Every Taylor coefficient we need through orders
at most $E$ costs at most $exp(E J)$, also for
$h$ by (2).

In the $y$ coordinates pass to $h$ using (5).
The minor lower bound becomes $exp(-E J)$.
Indeed each old column is a combination of new
columns by multiplying by the reciprocal factor
and truncating. Expand by multilinearity, with
coefficient sums at most $exp(E J)$. Use the #jp
once more for the inversion, with one list, first
power, orders bounded by $E$ and log precision
$E J$. Its loss is polynomial in the orders and
linear in log precision. This gives (3).

We fixed $E_1$ using the vertex estimates alone.
Thus $E$ in the next steps can absorb any fixed
power of $E_1$ without circular choices.

#pagebreak()
= Ordinary radii

Suppose
$
          exp(-E_1)<=rho=norm(x_0)<=exp(E_1) .
$
Take a real orthonormal frame with $x_0=rho e_3$.
Use $s_0=rho^2$ and the chart
$
  X(w,z)=w_1 e_1+w_2 e_2+sqrt(s_0+z-w_1^2-w_2^2) e_3
$
at $(0,0)$, taking the positive axial root.
Its inverse uses the two coordinates and
$z=x dot x-s_0$. All functions $h,X$ and the
inverse chart have bounds $exp(E)$ on balls of
visible radii by (2) and the radius bounds.
We seek a visible coefficient on the sphere
$z=0$.

In a small real cap there choose a point $y$
satisfying
$
 abs(det(y,p_i,p_j))>=exp(-E) quad (i!=j), \
                    norm(y times p_i)>=exp(-E)
$
for active labels. We may prescribe any sufficiently
small visible cap radius. Indeed in normalized
directions the area of a great circle band of
width $delta$ is $O(delta)$, and the same bound
suffices for caps at the signed site directions.
Use the area lower bound for the cap of available
directions, the union bound and
$norm(p_i times p_j)>=e^(-L)$.

Choose a real orthonormal tangent pair $a,b$ at
$y$ and set $nu=(a+ii b)/sqrt(2)$. The null line
$y+t nu$ stays on this complex sphere. Restrict
the scalar
$
 nu dot h(y+t nu)=sum_i frac(q_i nu dot (y times p_i),Q_i (y)^(3/2))
           (1+t b_i)^(-3/2), quad b_i=-2 frac(nu dot p_i,Q_i (y)).
$
Here and below use the active labels only. Each
amplitude has visible modulus by the tangent
projection formula and the choice of $y$.

#pagebreak()
= Returning to the center of the cap

The slopes $b_i$ have visible gaps. In the
real tangent plane project the difference
$
                  p_i/Q_i (y)-p_j/Q_j (y).
$
Pairing with $y times p_i$ shows the projection
has norm at least
$
             frac(abs(det(y,p_i,p_j)),Q_j (y) norm(y times p_i)).
$
The modulus of its dot product with $nu$ is that
norm divided by $sqrt(2)$. Thus Vandermonde as
on page nine gives a visible scalar coefficient
through order $n-1$ on the line.

For clarity take a bidisk of visible radius $r_0$
at $w=0$ where $h(X(w,0))$ is bounded by $exp(E)$.
Use the cap on page fourteen with $norm(w)<=r_0/20$,
shrinking $r_0$ if needed. The line for
$abs(t)<=r_0/20$ projects into $norm(w)<=r_0/5$
and has the prescribed axial root by continuity.
Cauchy on this disk in $t$ gives a visible maximum
of some component on the smaller $w$ ball.
Truncate the Taylor series at zero in $w$ through
an order at most $E$ sufficient to retain half
that lower bound. This is possible because the
tail above order $m$ costs at most
$exp(E) 2^(-m)$ there by Cauchy.

Hence some component in some degree at most $E$
has a visible coefficient at zero. After a real
rotation in the tangent plane, we may take that
coefficient in the first variable alone. Indeed
a homogeneous polynomial of degree $m$ evaluated
on $(1,t)$ has all the original coefficients.
Lagrange interpolation on $m+1$ equally spaced
real points in $[-1,1]$ costs at most
$exp(C(m+1)^2)$ by the product formula, including
normalization of the direction. Use any direction
for a constant.

#pagebreak()
= A slice on an ordinary sphere

With these rotated coordinates choose the family
$
                  x=X((t,d+c v),v), quad abs(c)<=1 ,
$
for real $c$. It has the axis and uniform bounds
required on page five. We will apply (3) of the
#sph. Increase its $L$ by a fixed factor to absorb
a loss of two in (2) on moving the center slightly.
This can only decrease $b$.

Before choosing the contour radius take
$D=C_2(L+1+abs(log s_0))$ and $R=e^(-D)$, with
$C_2$ large enough for that estimate whenever
$s_0/2<=s<=2s_0$. Its scale condition is independent
of the separation from the exceptional numbers.
Use $r<=R/100$ and $beta<=r$ on page five. Require
also $beta<=s_0/2$ and
$
 Q_i (sqrt(s_0+v)e_3)>=e^(-L) max(1,s_0+v)/2
                       quad (0<=v<=beta)
$
for every active label. These choices are possible
at visible sizes by (2) and the bounds on $rho$.

Choose $v_*$ real in $[beta/8,beta/4]$ so that
$s=s_0+v_*$ has the radius and separation conditions
of the #sph for some $H_*<=E$, as on page ten.
Take $P<=E$ large enough that (3) there bounds
the length of an interval in the real projection
onto the *second* coordinate by less than $v_*$.
Indeed $D,H_*,log(1/v_*)$ and the exponential
prefactor there all cost at most $E$.

If for every $c$ a point with $d=0$, $v=v_*$,
$abs(t)<=r$ had $norm(h)<=e^(-P)$, this projection
would contain $[-v_*,v_*]$. All these points are
in the ball of radius $R/10$ of that chart with
compatible roots. Thus (4) holds for some $c$.
Page eight gives the asserted minor. Together
with page thirteen this proves the jet theorem.

#pagebreak()
= Applying the robust count

For the rest of the proof allow $N_*=ceil(exp(C_3 A))$
with $C_3$ sufficiently large and take
$J>=max(L,log N_*)$. We claim there is a list $E_J$ of
at most $(N_* J)^C$ numbers depending only on
the original array and $J$. For every
$t' in [-2,2]$ with $dist(t',E_J)>e^(-J)$ and
changes satisfying
$
 max_(0<=i<=n) norm(p'_i-p_i)+max_(1<=i<=n) abs(q'_i-q_i)
                                 <=exp(-N_*^C J),            quad (6)
$
the total count is at most $N_*^C J$. We use
infinite distance to an empty list.

Use pages three to five of the #rp. Off the
initial exceptional intervals there the probe
and total strength stay nonzero. With
$R=exp(C_4 J)$ for an absolute $C_4$, that
argument handles all zeros outside
$
       norm(x)<=R, quad min_(0<=i<=n) norm(x-p_i)>=1/R .     quad (7)
$
If no fixed site is active initially, the probe
dominates in (7) by (6), since its changed strength
has modulus greater than $e^(-J)$ and the new
distance to each site is at least $1/(2 R)$.

Otherwise every zero in (7) satisfies
$
            Q_i (x)>=exp(-C_5 L) max(1,norm(x)^2)
                                    quad (i " active") .
$
For $norm(x)>=4$ use the site bounds. Within
$exp(-C_6 L)$ of an active fixed site the other
terms cost at most $exp(C L)$ by the site gaps,
while the indicated charge has magnitude at least
$e^(-L)/2$ and dominates for large $C_6$. Movements
are smaller than these radii. This gives the claim
by increasing $C_5$.

#pagebreak()
= The size of the exception list

Apply page three with $C_5 L$ and $C_4 J$ in
place of $L,J$, increasing the absolute constants
in (7) if necessary. The order $kappa$ still works,
and $b$ can only decrease. Thus every zero in (7)
passes the jet test (5) on page five of the #rp
with $N_*$ in place of its size parameter and
$a=2$. Choose $C_3$ large enough after the jet and
geometric bounds. The scale constant $C_4$ is
chosen in the pole estimate, independently of
$C_3$.

For clarity the general assertion there permits
*any* upper bound $N_*>=(n+2)$ for the size
parameter, taking $J>=log N_*$. The number of
actual terms and degree-one coordinates remains
that of the given input. All order and precision
bounds in the proof may use the larger parameter.

+ The grid and cylinder estimates on its pages
  six and seven take orders at most $N_*^C$ and
  log precision at most $N_*^C J$.
+ The interval test on its pages eight through
  ten still uses a fixed number of real variables.
  Each of the at most $n+1$ squared distances
  has $O(J)$ bins. Bounds on degrees, simultaneous
  bin lists and projected intervals are $(N_* J)^C$.
  Exponential sums of minors affect the precision
  needed but do not enter the number of inequalities.
+ The finite map and Jensen count on its pages
  eleven through thirteen cost $N_*^C$ per
  neighborhood. The global component count there
  uses threshold $exp(-N_*^C J)$ and costs at
  most $N_*^C J$, including the polynomial in
  the actual number of sites.

This proves the deterministic assertion, also when
an initially inactive charge becomes nonzero.
In particular the changes need not preserve any
incidence relations.

#pagebreak()
= Returning to the sample

Take $J=C_7(A+B)$ for a sufficiently large absolute
$C_7$ after fixing $C_3$ and the constants in the
last two pages. In particular $J>=log N_*$.
The probability of coming within $2e^(-J)$ of
$E_J$ is at most
$
                   4(N_* J)^C e^(H-J)<=e^(-s)
$
by the length of the sampling interval. On the
complement any change of $t$ by at most $e^(-J)$
keeps $t'$ in $[-2,2]$ and at distance greater than
$e^(-J)$ from that list.

Since
$
         N_*^C J<=e^(C' A) B ,
$
the second allowance on page two can be taken small
enough for (6), and the count satisfies (1).
This finishes the proof. The count before changes
is measurable since it is a semialgebraic family
with finite fibers outside an exceptional set of
measure zero. More explicitly, having at least
any given number of distinct zeros is a first
order real condition, and the tail tends to zero.

== What remains

The price for the active strengths and the site
and triangle margins is in $A$. Arbitrary ratios
of active strengths can make (1) larger than the
full complex degree at regular inputs. The result
does not replace one chosen strength by a sample
while preserving any of the original roots.
The estimate is simultaneous throughout a small
neighborhood *after* sampling.

For arrays on a plane conic through the probe
the #rp already gives a polynomial estimate
without requiring any lower bound for the nonzero
fixed charges. The new argument uses the
projective sphere in place of a differential
equation special to the conic.
