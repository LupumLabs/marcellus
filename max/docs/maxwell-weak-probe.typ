#set document(title: "One spatial probe with very small fixed charges")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.55pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.91em)
#show heading: set text(fill: rgb("#18494a"))
#let wr = link("maxwell-uniform-radii.typ")[radius estimate]
#let cw = link("maxwell-critical-windings.typ")[stationary value argument]
#let surf = link("maxwell-angular-surfaces.typ")[localization lemma]
#let sp = link("maxwell-spatial-probe.typ")[spatial probe argument]
#let rp = link("maxwell-robust-probe.typ")[robust count]
#let ct = link("maxwell-contact-transfers.typ")[ordering argument]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let dist = math.op("dist")

= A probe among very small charges

Here is a subexponential estimate with one variable
charge in real three-space. For example, place a
probe at zero and $n$ fixed sites in the unit ball.
Suppose gaps and triangle double areas, also
with zero, have inverse polynomial lower bounds.
Suppose the same for volumes of tetrahedra formed
by zero and three fixed sites. Allow arbitrary
fixed signs and strength magnitudes in
$
                   [exp(-exp(n^alpha)),1]
$
with any fixed $0<alpha<1$. Sample the probe
uniformly in any subinterval of $[-1,1]$ of length
at least $exp(-n^A)$ for fixed $A>=0$.

Then the expected number of distinct real
equilibria off the sites is at most
$
               exp(O(n^(2/3) log n+n^alpha log^3 n)).
$
We give a tail estimate including singular equilibria,
uniform over changes in the sampled array. We also
allow zero fixed charges, and relax the volume
condition to allow some planar configurations.

== Method

Apply the #wr on a sphere chosen very close to a
prescribed one. We first extend it to spheres shrinking
to zero and use inversion for large radii. This lets
us work close to weak charges at an accuracy determined
by the probe sample. Only one fixed charge is needed
to detect the first angular coefficient.

We then use the jet and parameter steps of the #sp.
Our bound is on paper. In particular we do not
deduce a bound at an arbitrary prescribed probe
strength from an expectation.

#pagebreak()
= The data

Let $p_0=0,p_1,...,p_n$ be sites in the real ball
of radius two, $n>=1$. Use $N=n+2$, $L>=log N$
and require gaps at least $e^(-L)$. Fix real
$abs(q_i)<=1$ at $1<=i<=n$. Use the following
conditions on the *active* list $I={i:q_i!=0, i>=1}$.

+ Triangle double areas are at least $e^(-L)$,
  also allowing zero as a vertex.
+ At every triple in $I$ take the circumcenter
  $c$, radius $R_0$ and a real unit normal $v$.
  For both $z=c plus.minus ii R_0 v$ require
  $
                 dist(z dot z,[0,infinity))>=e^(-L).          quad (1)
  $
  All dots in complex space are bilinear.

Use $a=e^(-L)$, $r_i=norm(p_i)$ and $p'_i=a p_i/r_i^2$
for $i in I$. Take $kappa>=1$ bounding the number
of crossings in a cyclic order of $I$ for any
threshold of
$
                   abs(b+c dot p_i+d r_i^2)
$
with complex coefficients, and also such a bound
on the inverted list $p'_i$ in its own order.
One can take $kappa=O(n^(2/3))$ by the #ct.

Write
$
 Lambda=log frac(max_(i in I) abs(q_i),min_(i in I) abs(q_i)), \
 A(J)=(kappa+sqrt(N)+log^8 N)L
             +L^2 log N log(N(J+Lambda)), quad J>=L .
$
Use $Lambda=0$ for the empty list. One can always
use the actual maximal crossings, at most $N$.
We assume $kappa<=N$ from now on.

#pagebreak()
= The bound

Take $H,u>=0$, $B=L+H+u$. Sample $t$ uniformly
in any interval of length $e^(-H)$ in $[-1,1]$.

*Theorem.* Except with probability at most $e^(-u)$
the following holds for *all* real sites and strengths
$P_i,b_i$ with
$
 abs(b_0-t)&<=exp(-C(A(B)+B)), \
 max_(0<=i<=n) norm(P_i-p_i)+max_(1<=i<=n) abs(b_i-q_i)
                                    &<=exp(-exp(C A(B))).
$
There are at most
$
                          exp(C A(B))                         quad (2)
$
distinct real solutions off the $P_i$ of
$
                  sum_(i=0)^n b_i frac(x-P_i,norm(x-P_i)^3)=0 .
$
In particular the set is finite. The new data
need not preserve any incidences or zero strengths.
The expected count before the changes is at most
$exp(C A(L+H))$. All unspecified constants $C$
are absolute and may increase.

For the example on page one use the last page
of the #wr. It gives (1) with $L=O(log N)$
by the imaginary parts. For a planar example
one can take active sites on a circle enclosing
zero in its plane, with the power of zero bounded
away from zero in absolute value. Then $z dot z$
is this negative power.

At fixed $L$ and $n$ the estimate is polynomial
in $B+Lambda$. At larger $L$ this polynomial
can have large degree. The #sp already gives
linear cost in $B$ under a lower bound on all
active magnitudes, with different geometry tests.

#pagebreak()
= A projection bound on arbitrary positive spheres

First use only the active sites and normalize their
strengths to maximum modulus one. Assume $I$
nonempty. Use $J>=L$, $H_0>=J$ and real $s$ with
$
 e^(-J)<=s<=e^J, quad abs(s-r_i^2)>=e^(-H_0)
                                                  quad (i in I).
$
Take a real center $x_0=sqrt(s) e_3$ in a real
orthonormal frame with
$
 Q_i (x_0)>=e^(-J) max(1,s), quad
                       Q_i (x)=(x-p_i) dot (x-p_i) .
$
Use $x(z)$ and $h$ of page three of the #wr.
Thus $h$ is the sum of $frac(q_i x times p_i,Q_i^(3/2))$
with normalized strengths, with any local roots.
Write
$
                   E=exp(C A(H_0)).
$

*Projection lemma.* For $R>=C J$, $r=e^(-R)$
and $P>=E R$, any interval in the projection of
$
            norm(z)<=r/10, quad norm(h(x(z)))<=e^(-P)
$
onto $Re z_1$ has length at most
$
                         r exp(-P/(E R)).                    quad (3)
$
The same holds for the other coordinate or imaginary
parts.

For $e^(-C_3 L)<=s<=1$ with fixed $C_3$, the
integral (1) of the #wr already holds with this
$E$. Use a constant multiple of $L$ there, by (1)
here, and increase $H_0$ by that factor if necessary.
Indeed $log(N D)$ there costs at most
$C log(N(H_0+Lambda))$. The local deduction with
the weaker center bound here is detailed below.

#pagebreak()
= Small spheres

Take $0<s<e^(-C_3 L)$ with $C_3$ large.
We prove the same integral estimate. A bounded
quantity in the next three pages has size at
most $e^(C L)$, uniformly in this range.

Keep the notation
$
 Y=(X,tau), quad X dot X=s tau^2, \
 G_i=(s+r_i^2) tau-2p_i dot X, quad C_i=X times p_i .
$
On unit $Y$ with at least one $abs(G_i)<=e^(-C_4 L)$
we have $norm(X)>=e^(-C L)$ for large $C_4$.
Indeed $s+r_i^2>=e^(-2L)$. Thus (9) and (10)
of the #surf hold with all costs bounded. To
see this, in the single case $abs(s-r_i^2)$
is at least $e^(-2L)/2$. For the pair case use
the positive radius estimate there. For the
exclusion of three use (1) here. The proof of
these estimates on its pages eleven to thirteen
uses the lower bound for $norm(X)$ just obtained
when needed. Away from all contacts the coefficient
bound (10) there is immediate.

In particular on $f<=2$ in the section $G_m=1$
with $abs(q_m)=1$, we have
$
     norm(Y)+max_i frac(abs(q_i),abs(G_i)^(3/2))<=e^(C L).
$
Use page fourteen there or apply the coefficient
bound on unit representatives to the normalized
sum of norm at most $e^2$. Compactness holds for
each fixed $s>0$. In a deep tube for a label $i$
we have $norm(X)>=e^(-C L)$, though the vertex
of the limiting cone prevents such a bound on the
whole sublevel.

#pagebreak()
= Rescaling the ruling

Use the column $z$ in (5) of the #wr. Put
$b=sqrt(s)$ and let $g_i (z)$ be the row of the
form $G_i$ as there, so the row of $tau$ is
$z^top/(2b)$. We have
$
          g_i (z)=frac(s+r_i^2,2b) z^top+u_i (z)
$
where $u_i$ has bounded coefficients independent
of $b$. Define
$
    Y_i (z) quad "by the matrix" quad
       b z (-(g_i)_2,(g_i)_1) .
$
Thus $G_i (Y_i (z))=0$. Write $G_*=tau$ and put
$
       D_(i j)(z)=G_j (Y_i (z))=b det(g_i (z),g_j (z)).
$
These are the rescaled determinants.

The coefficients of $Y_i$ are bounded. For $tau$
the apparent singularity cancels, since
$z^top (-z_2,z_1)=0$ with the second vector read
as a column. All other coordinates are obtained
from the entries without dividing by $b$.
For unit $z$ the matrix has norm at least
$e^(-C L)$, since
$
                b norm(g_i (z))>=(s+r_i^2)/2-C b.
$
This also bounds $norm(Y_i (z))$ from below.
The column line is recovered by taking a column
of maximal norm at the given point. This gives
the projective speed lower bound $e^(-C L)$ as
on page seven of the #cw. The upper speed bound
follows from the coefficient and norm estimates.

In these formulas the row variables are eliminated
before estimating sizes. The full linear map from
matrix entries to $Y$ can still cost $1/b$.

#pagebreak()
= The integral at small radius

For $i$ a site and $j!=i$ a site or $*$, the two
projective roots of $D_(i j)$ are separated by
$e^(-C L)$ and its coefficient norm is at least
$e^(-C L)$. The roots for fixed $i$ with different
$j$ have the same separation. Apply page seven
of the #cw using the speed bounds, pair estimates
and triple exclusion just proved. Intersections
with $tau$ there use the unit null vector at infinity
and the triangle with zero, independently of $s$.

In the tube for $i!=m$ write $u=G_i$, $G_m=1$.
For its unit column $z$ we have
$
          D_(i m)(z) Y=Y_i (z)-u Y_m (z) .                   quad (4)
$
This follows by the two row equations in the
other factor, including at a vanishing determinant
by the adjugate identity. The right side has norm
at least $e^(-C L)$ by the previous page for
$abs(u)<=e^(-K)$, with $K$ of the #wr. Thus
$abs(D_(i m)(z))>=e^(-C L)$ by page five.

Consequently the affine pencil with a root of
$D_(i m)$ at infinity has all bounds of page six
of the #wr. The ratios and the slope identities
are unchanged by the common rescaling. The proof
for an ordinary contact there applies, including
(18) of the #cw in the deep tube where $norm(X)$
has the needed lower bound. This proves the exit
lemma at the stated costs. For the moderate mass
use the graph proof on pages fifteen and sixteen
of the #wr. It needs only the degree of the smooth
quadric, the triple exclusion and the bounded
chart and depth estimates, with no bound on a
local inverse for the quadric. Pages seventeen
and eighteen there now give the integral also
in this range.

#pagebreak()
= Centers close to a weak site

We have proved the needed integral for $0<s<=1$.
Deduce (3) as on pages thirty-seven to thirty-nine
of the #cw. For clarity, on the unit ball in
$y=z/r$ every $Q_i (x(r y))$ has relative variation
at most $1/(100 N)$ and modulus and reciprocal
at most $e^(C J)$, since $R>=C J$. This uses the
center assumption here, including at a weak site.
The chart fits in one packet. The projective metric
there has $U<=C R$ since $r/sqrt(s)$ is small.
If the indicated set is nonempty then $f<=0$
on the whole chart, $f<=-P/2$ on the set and
$norm(nabla f)<=exp(P+C J)$, with derivatives in
the scaled coordinates. Indeed derivatives of $h$
in those coordinates cost at most $r e^(C J)$,
and the regularization supplies a norm lower
bound $e^(-P-C J)$. Use the local integral as
there to obtain (3).

== Inverting larger spheres

Now take $s>1$. Invert to
$
   x'=a x/s, quad s'=a^2/s, quad
              p'_i=a p_i/r_i^2, quad q'_i=a q_i/r_i .
$
The new sites have norms at most one and the new
charges have moduli at most one with a maximum at
least $a/2$. Their log ratio increases by at most
$C L$. The gap between two sites becomes
$
             a norm(p_i-p_j)/(r_i r_j)>=e^(-C L).
$
The new triangle areas with zero are also at
least $e^(-C L)$ by direct scaling of the cross
products. We check the remaining geometry.

#pagebreak()
= Inversion and triple contacts

At a contact $z$ of three fixed sites on page two
put $sigma=z dot z$. The triangle estimates give
$norm(z)<=e^(C L)$ by solving for the circumcenter
in its plane. By (1), $abs(sigma)>=e^(-L)$.
Then
$
               z'=a z/sigma, quad z' dot z'=a^2/sigma
$
has norm at most $e^(C L)$ and satisfies the three
inverted contact equations by direct expansion.
Its real part is equidistant from the inverted
sites, by subtracting the equations in pairs.
Thus they are noncollinear, since a line meets
a real sphere in at most two points. Their
circumradius is at most $e^(C L)$ by projection
of the real part into the plane. Using the product
of side lengths divided by twice the circumradius
gives double area at least $e^(-C L)$.

The two inverted contacts are exactly these images
by conjugation and the formula for a triangle.
The distance of $a^2/sigma$ to the nonnegative
axis is at least $e^(-C L)$ by (1). Use the modulus
when $Re sigma<=0$, the absolute imaginary part
otherwise.

On the inverted sphere,
$
       Q'_i (x')=frac(a^2,s r_i^2) Q_i (x), quad
                            h'(x')=sqrt(s) h(x)
$
with corresponding roots and the charges on page
eight. The site radius gaps become
$a^2 abs(s-r_i^2)/(s r_i^2)$, at least $e^(-C H_0)$.
The center distance tests hold with $C J$ and
the inverted chart uses $r'=a r/s$. Apply (3)
already proved with the parameters increased by
absolute factors and, if needed, normalize the
charges again. The log inverse radius is at most $C R$
and we may use depth $P/2$. The interval lengths
scale by $a/s$. Increasing $C$ in $E$ gives (3)
in the original coordinates.

#pagebreak()
= Angular jets

Fix $J>=L$. We use two sizes in the rest of the
proof. Write $M$ for changing polynomial bounds
$(N J)^C$ and $E$ for changing bounds $exp(C A(J))$.
Both absorb any fixed products and powers of
their own size. Also $M<=E$ with suitable constants,
and $exp(C A(H_0))<=E$ for $J<=H_0<=M$, by the
logarithm in $A$.

Take any real center $x_0$ with
$
  e^(-J)<=norm(x_0)<=e^J, quad
  Q_i (x_0)>=e^(-J) max(1,norm(x_0)^2) quad (i in I).
$
Use the original fixed charges and assume
$max_(i in I) abs(q_i)>=e^(-J)$. Multiplying the
constants in front of $J$ in these requirements
by absolute factors will be harmless.

*Jet estimate.* For the angular sum with any
local roots the minor test of page three of the
#sp holds with
$
          1<=K, quad K(K+6)<=Q<=E, quad
          abs("minor")>=exp(-E).
$
In particular the frame may be taken real.
The minor is of size $binom(Q+2,2)-K$ on the
Taylor coefficient matrix in the chosen plane,
using all three components and all monomial
shifts through order $Q$.

We give the details of the precision leading
to the chosen sphere. It is important that its
$H_0$ be bounded by $M$. After this choice we
can use $E$ in the rest of the jet construction.

#pagebreak()
= A polynomial precision before the slice

Normalize the fixed strengths as on page four.
Use the coordinates of pages fourteen to sixteen
of the #sp with $s_0=norm(x_0)^2$,
$
 X(w,v)=w_1 e_1+w_2 e_2+sqrt(s_0+v-w_1^2-w_2^2)e_3 .
$
The inverse uses $v=x dot x-s_0$. The chart,
inverse and angular sum are bounded by $e^(C J)$
on balls of radius $e^(-C' J)$ by the center
requirements. These bounds allow $s_0$ close
to zero.

In a smaller real cap on $v=0$ choose $y$ so
that all $norm(y times p_i)$ and
$abs(det(y,p_i,p_j))$, $i!=j$ in $I$, are at least
$e^(-C J)$. Indeed the area and bad band argument
on page fourteen there has cap size at least
$e^(-C J)$ in normalized directions and uses
only the triangle and gap bounds with zero.
Use a null tangent line through $y$, with direction
$nu=(a_1+ii a_2)/sqrt(2)$ for a real orthonormal
tangent pair. Its scalar restriction is
$
 nu dot h(y+t nu)=
    sum_(i in I) frac(q_i nu dot (y times p_i),Q_i (y)^(3/2))
                               (1+t b_i)^(-3/2), \
                       b_i=-2 frac(nu dot p_i,Q_i (y)).
$
The slopes have gaps at least $e^(-C J)$ by
page fifteen there. At least *one* amplitude
has modulus at least $e^(-C J)$, using a site
with normalized strength of modulus one.
Interpolation on the slopes therefore gives
a coefficient of order below $n$ and modulus
at least $exp(-M)$. Indeed the inverse moment
matrix costs at most $exp(C n J)$ by Lagrange
interpolation and the binomials have modulus
at least one.

#pagebreak()
= Choosing the squared radius

Cauchy on that line and the return to the center
on page fifteen of the #sp use orders at most
$M$ and log precision at most $M$. In detail the
line disk can have radius $e^(-C J)$ and project
into a fifth of the initial chart ball. The lower
bound on the maximum there is $exp(-M)$. Truncating
at a sufficiently large polynomial order preserves
half the bound, by geometric decay. A real
rotation in the tangent plane then costs at most
$exp(M)$ by polynomial interpolation. We have
one scalar coefficient on the first axis at the
claimed scales.

Use the family of planes in the chart
$
          w=(t,d+c v), quad d=0, quad c in [-1,1] .
$
First set $R=C_5 J$, $r=e^(-R)$ with $C_5$
large enough for (3), allowing constant multiples
of $J$ there. Use the contour construction on
page five of the #sp with its size bound replaced
by $M$. All choices there up to and including
the base radius $beta$ use only polynomial
operations on orders and log sizes. In particular
the contour radius $r_0$ and $beta$ may satisfy
$
             exp(-M)<=beta<=r_0<=r/100, quad beta<=s_0/2 .
$
Take $beta$ small enough also to preserve the
center bounds with $C J$ at the new centers
$sqrt(s_0+v)e_3$ for $0<=v<=beta$. These extra
upper bounds cost at most $C J$ in log precision.

In $[beta/8,beta/4]$ choose $v_*$ so
$s=s_0+v_*$ has the single radius gaps of page
four with $C J<=H_0<=M$. Avoid intervals of
radius $beta/(32 N)$ about the excluded values
of $v$. The condition (1) is uniform on the
entire positive axis.

#pagebreak()
= From the slice to a finite list

Apply (3) at this $s$ with projection onto the
second coordinate. We can take $P<=E$ large
enough that the bound is less than $v_*$,
since $R$ and $log(1/v_*)$ are at most $M$
and $H_0<=M$. Hence for some $c$ the whole
disk $abs(t)<=r_0$ on $v=v_*$ in the chosen
plane has $norm(h)>e^(-P)$. Otherwise the
projection would contain $[-v_*,v_*]$.
These disks fit inside the chart for (3) and
the roots can be taken to agree throughout.

This supplies (4) on page six of the #sp.
Its pages six to eight use polynomial operations
on orders and log sizes, now with bound $E$.
They give the claimed minor, including the return
to the original variables and real frame.
Restoring the original strengths multiplies
the minor by a factor of modulus at least
$exp(-J binom(Q+2,2))$, absorbed into $exp(-E)$.

== The deterministic assertion

For $J>=L$ let
$
                    N_*=ceil(exp(C_6 A(J)))
$
for a fixed sufficiently large $C_6$. Suppose
$J>=log N_*$. There is a list of at most
$(N_* J)^C$ real numbers such that whenever
$b_0 in [-2,2]$ stays at distance greater than
$e^(-J)$ from it, the count in (2) is at most
$N_*^C J$. Allow all the other changes of page
three up to a combined size
$
                         exp(-N_*^C J).
$
Here the size of a change denotes the sum of
the two maxima in its second line. Constants
in the threshold may be enlarged independently.

#pagebreak()
= Checking the region of the test

Use pages three and four of the #rp, including
the initial list of at most $N$ numbers for the
probe, total strength and fields at sites.
Those estimates allow arbitrary fixed strengths
of modulus at most one and no special geometry.
With $R_0=exp(C_7 J)$, $C_7$ absolute, they count
all solutions outside
$
        norm(x)<=R_0, quad min_(0<=i<=n) norm(x-p_i)>=1/R_0
$
by $N^C$. They handle the whole problem if
$max_(1<=i<=n) abs(q_i)<exp(-C_8 J)$ for large
absolute $C_8$ after $C_7$, including the empty
active list.

In the remaining case our jet estimate applies
throughout this region with a constant multiple
of $J$. The distance test follows directly with
$4 C_7 J$, even at a weak site. Take the multiple
also large enough for the maximum strength.
The inactive labels contribute zero to this
angular sum. We obtain the hypothesis on page
five of the #rp with size parameter $N_*$ and
order exponent two, since $A(C J)<=C' A(J)$ and
we choose $C_6$ after the jet and pole constants.

Apply the rest of the robust count there, exactly
as on page eighteen of the #sp. The input size can
be increased to $N_*$ because the cylinder orders,
the degrees and number of polynomials in the real
projection and the local zero counts have polynomial
bounds in this parameter and $J$. The number of
real variables in the projection remains fixed.
This gives the asserted list and count. The list
depends on the original array and $J$, independently
of the changes. In particular the argument controls
new zeros even when a formerly inactive site
acquires a charge.

#pagebreak()
= Sampling and expectation

Now choose
$
                     J=C_9(A(B)+B)
$
with $C_9$ large enough after $C_6$ and the
list and count constants. Then
$
    A(J)<=C (1+log C_9) A(B), quad J>=log N_* .
$
Indeed $A(B)$ is bounded by an absolute polynomial
in $N(B+Lambda)$ since $kappa<=N$ and $L<=B$.
Thus the logarithm in $A(J)$ costs at most
$C log(N(B+Lambda))+log C_9$. This proves the
first bound and gives the second by the linear
growth of $J$ in $C_9$.

The probability that $t$ is within $2e^(-J)$ of
the list is at most
$
                  4(N_* J)^C e^(H-J)<=e^(-u)
$
by further increasing $C_9$. Outside this event
we can change the probe by $e^(-J)$ and still
use the deterministic assertion. Since
$N_*^C J<=exp(C' A(B))$, this proves (2) and
the stated allowances.

The original count is measurable by real
quantifier elimination, testing for any given
finite number of distinct real zeros. To integrate
its tail put $B_0=L+H$. Increasing $u$ from zero
to $v>=0$ increases the bound (2) by at most the
factor
$
             (1+v)^p, quad p=C L^2 log N .
$
Use the tail at nonnegative integer $u$ and sum
over successive count thresholds. The extra cost
is at most $1+sum_(j>=0) e^(-j) (2+j)^p$, which
is at most $exp(C p log(2+p))$ by maximizing
$(2+j)^p e^(-j/2)$ and summing the other factor.
This is absorbed by $exp(C' A(B_0))$. The proof
of the theorem is complete.
