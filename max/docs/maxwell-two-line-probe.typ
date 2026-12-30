#set document(title: "One varying Coulomb charge on two lines")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.8pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let opb = link("maxwell-one-probe.typ")[one-probe estimate]
#let pc = link("maxwell-packet-curves.typ")[packet estimate]
#let sl = link("maxwell-strength-lines.typ")[projection argument]
#let rb = link("maxwell-robust-pair.typ")[robust two-charge estimate]
#let pr = math.op("Pr")
#let dist = math.op("dist")
#let arg = math.op("arg")
#let vol = math.op("vol")
#let ii = math.upright("i")
#let dd = math.dif
#let lg = math.op("log")
#let dc = $dd dd^c$
#let pp = math.cal("P")
#let base = math.cal("B")
#let ss = math.cal("S")
#let om = math.cal("U")

= One changing charge on two lines

Place $n>=2$ distinct sites in the unit ball in
real three-space, on two coplanar lines. Require pairwise
gaps at least $e^(-L)$, $L>=0$. Vary the strength $t$ of any one
site. Give all other sites arbitrary fixed strengths
in $[-1,1]$, including zeros. Let $Z(t)$ count the
*isolated* real zeros in all of space of
$
        sum_i frac(q_i (x-p_i),norm(x-p_i)^3), quad q_0=t ,
$
excluding the sites.

*Theorem.* For $H>=0$ take $t$ uniform in any
interval of length $e^(-H)$ inside $[-1,1]$. With
absolute constants $C$, for every $u>=0$,
$
  bb(E) Z(t) &<= n^C (1+L+H)^4 , \
  pr[ Z(t)>n^C (1+L+H+u)^4 ] &<= e^(-u) .                 quad (1)
$
Here $bb(E)$ denotes expectation. The lines can be
parallel or meet at any angle. No separation from
their intersection or bound on its location is
needed. Either line can carry arbitrarily many sites.

The #opb already handles the equilibria
in the plane. For the spatial count we use two
angular equations that share one coordinate.
The first defines a curve in two variables. We
estimate the area after imposing the second
equation, even when it is almost identically zero
on a large part of the first surface.

This paper proof keeps all data except $t$ fixed.
Pages twenty-seven and twenty-eight explain when
one may count all equilibria and give a five-site
example with a whole curve for every $t$. The
#rb allows simultaneous changes given an active
site off the line of two sampled strengths.

#pagebreak()
= Steps of the proof

We give the argument for the mean on every
interval. An elementary projection then gives
the tail. The costs can be read with
$
          N=C_0 (n+L+H), quad R=e^N , quad pp=n^C N ,
$
where $C_0$ is a sufficiently large absolute constant
and $pp$ denotes changing upper bounds of this form.

+ We first remove small balls about the sites and
  the far exterior. We introduce three coordinates
  $(z,w,y)$ and write the off-plane equations as
  $
               f(z,w)=0, quad F(z,w,y)=0, quad T(z,w,y)=t .
  $
  Each real triple gives at most two positions.
+ On $f=0$ we need a lower bound in the mean for
  a second sum $g$ coming from the same line.
  Smallness of both rows means smallness of both
  derivatives of a meridian potential. Its differential
  equation gives two disks on whose product we
  can compare with two separate scalar functions.
+ On the product of $f=0$ with the $y$-line, the
  logarithm of $abs(F)$ will be estimated after
  subtraction of a term depending on $z$. This
  term pays for cancellations of nearly coincident
  kernels. Its Laplacian has bounded mass in $z$.
+ The area estimate uses integration by parts and
  the #pc on just the first surface. A second
  integration by parts with the mean of
  $log abs(T-t)$ bounds the parameter average.

Except where noted use real positive roots on
the physical set. Complex extensions at the
integration steps use squared distances in a
sector about the positive axis and roots with
positive real part.

#pagebreak()
= A finite partition for the parameter

For arbitrary real sites and strengths as on page
one, even without the line condition, $Z(t)$ is at
most $exp(C n)$ everywhere and constant on the
intervals of $[-1,1]$ cut out by at most $exp(C n)$
points, including the endpoints.

Indeed the force predicate off the sites uses at
most $exp(C n)$ ordinary polynomial sign tests of
degrees at most $exp(C n)$ in $t,x$. First clear
the positive denominators, and reduce all radical
exponents modulo two using the squared distances.
To determine the sign of $a+b sqrt(Q)$ from one
fewer radical, take the signs of $a,b,a^2-Q b^2$.
These suffice since $Q>0$. The number of expressions
at most triples and their degrees at most double
per step up to an absolute factor. One can use total
degree giving weight one to each distance, since
its square is quadratic.

Isolation is also a formula, using a positive radius
and the absence of a different zero within that
radius. Only a fixed number of real variables is
needed. Apply the #sl on pages four and five there.
Project down to $t$ and lift successively in the
three coordinates of $x$, evaluating the quantified
part on the higher stacks. Each step costs only a
fixed power of the number and degrees of tests.
The resulting sections and open strips give at
most $exp(C n)$ cells, with truth constant on each
and projection onto its base cell. The isolated
points have finite fibers by semialgebraicity.
Thus on every cell retained for them all three
coordinate choices are sections, proving the claim.

This gives measurability and will allow us to use
the mean on very short intervals.

#pagebreak()
= Ordinary distances

Write $r_i=norm(x-p_i)$. Except on a parameter set
of probability at most $C n e^(H-N/16)$ require
$
     abs(t), quad abs(sum_i q_i), quad
               norm(F^i (p_i)) >= e^(-N/16) quad (i!=0),
$
where $F^i$ is the physical field omitting site $i$.
For the last tests project onto the probe column,
whose length there is at least $1/4$. All tests
follow by interval length. By the preceding page
the exceptional contribution to the mean is at most
one for large $C_0$.

On the remaining event all equilibria have
$norm(x)<R^(1/8)$ by comparison with the total
strength times $x/norm(x)^3$. The error is
$O(n/norm(x)^3)$ for $norm(x)>=4$. At $r_0<R^(-1/8)$
the probe dominates, since all other terms together
are $O(n e^(2L))$.

At each other site there is at most one equilibrium
in $r_i<R^(-1/8)$. Indeed $F^i$ has derivative
bounded there by $C n e^(3L)$, so its length is at
least $R^(-1/16)/2$. A zero strength at $i$ gives
no such point. For $q_i!=0$ use the fixed point map
$
        x mapsto p_i - op("sgn")(q_i) sqrt(abs(q_i))
                     frac(F^i (x),norm(F^i (x))^(3/2)) .
$
If there is one equilibrium, then
$sqrt(abs(q_i))<=R^(-1/8) sqrt(2norm(F^i (p_i)))$.
Since throughout the ball $norm(F^i)$ is comparable
to its center value, the derivative of this map is
$O(n e^(3L) R^(-1/16))$, less than one. This proves
uniqueness. The remainder of the mean estimate
can therefore use
$
       norm(x)<=R^(1/8), quad min_i r_i>=R^(-1/8).          quad (2)
$

#pagebreak()
= Coordinates for the two lines

Use the #opb on the plane of the sites. For the
rest assume the lines distinct and work off this
plane. Translate the probe to zero. The first line
contains the probe and has unit direction $e$. Write
the other active sites as
$
       a_i e quad (i in I), quad p+b_j e' quad (j in J)
$
with $e'$ a unit direction of the second line.
Here active refers to nonzero fixed strengths.
Assign any intersection site to the first line.
If $J$ is empty, rotation about the first line
rules out isolated points off it. Otherwise take
$p$ to be a site of $J$. Then $abs(a_i),abs(b_j)<=2$,
and within each line the parameters are separated
by $e^(-L)$, including $a_0=0$ on the first line.

Use the four quantities
$
       D=norm(x)^2, quad U=x dot e, \
       W=norm(x-p)^2, quad V=(x-p) dot e' .
$
The squared distances are
$
       Q_i=D-2a_i U+a_i^2, quad R_j=W-2b_j V+b_j^2 .         quad (3)
$
Include $Q_0=D$. The displacements use the translated
coordinates. The second line has either a direction
independent of $e$, or a base point $p$ independent
of $e$. The four quantities therefore determine
both coordinates in the plane and the squared
height. Conversely they are affine functions of
the two planar coordinates and $D$, of joint rank
three. Each real tuple gives at most two positions.

We give linear changes on the two pairs of variables
so they share one variable $z$. Bounds on the inverse
change back to *spatial* coordinates will not enter.

#pagebreak()
= A common coordinate

Suppose first the intersection is
$c e=p+c' e'$. Put $M=sqrt(1+4c^2)$,
$M'=sqrt(1+4(c')^2)$ and use
$
    z=frac(D-2c U,M), quad y=frac(2c D+U,M), \
    z'=frac(W-2c' V,M'), quad w=frac(2c' W+V,M') .
$
Then $M' z'+(c')^2=M z+c^2$. As
$abs(abs(c)-abs(c'))<=2$, the relation between
$z,z'$ and its inverse have bounded coefficients.
Each pair change above is orthogonal. For parallel
lines orient $e'=e$ and take
$
        z=U, quad y=D, quad w=W, quad V=z-p dot e .
$
In both cases $z,w,y$ give affine coordinates for
the triples on page five. In (2) they have modulus
at most $R^(1/2)$. All $R_j$ are affine in $z,w$
and all $Q_i$ affine in $z,y$, with bounded coefficients.

Write $A_i=partial_y Q_i$. It equals $2(c-a_i)/M$
in the meeting case and one in the parallel case.
For two distinct first-line labels let $z_(i k)$
be the $z$ at the intersection $Q_i=Q_k=0$. Then
$
 z_(i k)=cases(
    (a_i a_k-c(a_i+a_k))/M & "meeting",
    (a_i+a_k)/2 & "parallel".
 )
$
Indeed there $D=a_i a_k, U=(a_i+a_k)/2$. In particular
$
 abs(A_i Q_k-A_k Q_i)&=2abs(a_i-a_k) abs(z-z_(i k)), \
 abs(z_(i k)-z_(i l))&=abs(A_i) abs(a_k-a_l)/2 .             quad (4)
$
These identities also follow directly from (3).

#pagebreak()
= The triangular equations

Name the fixed charges $q_i$ on $I$ and $b_j^*$ on
$J$. For data $d_j$ on the second line write
$
  S(d)=sum_j d_j R_j^(-3/2), quad
  P(d)=sum_j b_j d_j R_j^(-3/2).
$
Use an orthogonal change of rows and a scalar
$
 (f(d),g(d),theta)=cases(
  ((P-c' S)/m,(S+c' P)/m,c/m) & "meeting",
  (S,P,1) & "parallel",
 )
$
where $m=sqrt(1+(c')^2)$ in the meeting case and
the argument $d$ on $S,P$ is suppressed. Use
$f,g,S,P$ alone for data $b^*$.

Off the plane the physical equations become
$
      f(z,w)&=0, \
      F_("raw")(z,w,y)&=sum_(i in I) a_i q_i Q_i^(-3/2)
                                           +theta g=0, \
      T(z,w,y)&=-Q_0^(3/2) (sum_(i in I) q_i Q_i^(-3/2)+S)=t .
                                                               quad (5)
$
Here and below the subscript $"raw"$ denotes the
unscaled sum. Indeed the coefficient of $x$ in the
force must vanish by the normal row, giving $T=t$.
In the meeting case $p=c e-c' e'$ gives the two
remaining scalar equations with $P-c'S=0$ and
$c S=theta g$ on that equation. In the parallel case
the coefficient of $p$ gives $S=0$, leaving the
indicated coefficient of $e$.

The first row is nontrivial on every open set of
radical choices. Each term has nonzero coefficient
by the assignment of intersection sites. Approach
a general point of one affine line $R_j=0$ avoiding
all other such lines by analytic continuation.
Just one term is unbounded.

#pagebreak()
= The packet and its first surface

Use complex coordinates $z,w,y$ now. On the domain
$om$ require
$
     abs(z),abs(w),abs(y)<R, quad
     abs(Q_i),abs(R_j)>1/R, quad
     abs(arg Q_i),abs(arg R_j)<pi/8                           quad (6)
$
for $i in I union {0}$ and $j in J$. Write $om^+$ for
this domain with $2R$ and $pi/4$ in place of $R$
and $pi/8$. Use positive-real-part roots. All functions
in (5) are holomorphic there.

Let $base$ be the normalization of the reduced
curve $f=0$ using the bounds on
$z,w,R_j$ on the larger domain, before imposing
any first-line conditions. Discard all components where
$z$ is constant at some $z_(i k)$ with $i,k in I$
distinct. Their physical points satisfy one of
$n^2$ prescribed nontrivial polynomial equations
in the original coordinates, of degree at most two.
The #opb covers the isolated equilibria on all of
these at a polynomial mean cost $n^C (1+L+H)^2$.
Use here that $z$ is nonconstant as a spatial
polynomial in either geometry.

Let $ss$ be the part of $base times CC_y$ above
$om^+$. We will use both packet domains on this
smooth surface. Normalization does not change
integrals of smooth forms on the smooth part
of the reduced curve. Near any point of $f=0$
in the packet all retained local branches lift. These are
ordinary algebraic curves locally, by adjoining
the nonzero radicals. In particular the normalization
is finite and proper over compact subsets, also
after restricting to the retained components.

#pagebreak()
= A meridian estimate

We give a quantitative fact for $S(d),P(d)$ in the
two variables $W,V$. Use at most $n$ distinct real
nodes of modulus at most $10$ with gaps at least
$R^(-2)$ and complex coefficients with
$
                 1/10<=max_j abs(d_j)<=1 .
$
Allow all complex radical choices. On
$
           abs(W),abs(V)<=R^2, quad min_j abs(R_j)>=R^(-2)
$
consider the points with
$
                       abs(S(d))+abs(P(d))<=e^(-T_0).         quad (7)
$
For $T_0>=n^(C_1) N$ with a sufficiently large absolute
$C_1$ they lie in at most $exp(C n)$ balls in $CC^2$
of radius
$
                          exp(-T_0/(1000 n^2)).              quad (8)
$
No lower bounds on the other coefficients enter.

Take the two roots $xi,eta$ given by
$xi+eta=2V$, $xi eta=W$. Then
$
 R_j=(xi-b_j)(eta-b_j), quad
                           U_*=sum_j d_j R_j^(-1/2).
$
Both coordinates and the inverse distances to each
$b_j$ have modulus at most $R^C$. On local disks of
radius $R^(-C)$ the given branches extend with
absolute bounds $R^C$ on $U_*$ and its first two
derivatives. Put $a=partial_xi U_*$, $b=partial_eta U_*$.
Directly,
$
     a&=-(eta S(d)-P(d))/2, quad
     b=-(xi S(d)-P(d))/2, \
     partial_eta a &=partial_xi b=frac(a-b,2(xi-eta))
                                    quad (xi!=eta).         quad (9)
$
The first line is small in (7). The second will let
us use one derivative at a time.

#pagebreak()
= Near the diagonal

Write
$
        sigma=e^(-T_0/(100n)), quad delta=e^(-T_0/(20n)).
$
First suppose $abs(xi-eta)<=sigma$. Move $eta$ to
$xi$, changing $a$ by at most $R^C sigma$. Thus
$
                abs(sum_j frac(epsilon_j d_j,(xi-b_j)^2))
                               <= R^C sigma
$
with suitable signs $epsilon_j$. Clear denominators
to get a polynomial $P_*$ of degree at most $2n$
and value at most $e^pp sigma$. At a node $b_j$
with largest coefficient modulus, $abs(P_* (b_j))$
is at least $e^(-pp)$ by the gaps.

If $P_*$ is constant this is impossible. Otherwise,
if all its roots are at distance at least $r<=1$
from $xi$, the ratio
$abs(frac(P_* (b_j),P_* (xi)))$ is at most $(R^C/r)^(2n)$
by factoring. Taking $r=sigma^(1/(4n))$ gives a
contradiction for large $C_1$. This argument includes
an exact zero by taking the nearest root directly.
Hence both coordinates are within $2r$ of a common
root. There are at most $2^n$ sign choices. Returning
to $W,V$ costs at most a factor $R^C$ in radius, so
(8) holds.

In this proof all bounds $pp=n^C N$ in choosing
$C_1$ are independent of $C_1$. In particular any
fixed finite number of costs $e^pp$ in the argument
can be absorbed by $e^(T_0/(10^5 n^2))$ by increasing
$C_1$. We next assume $abs(xi-eta)>sigma$ at a point
of (7).

#pagebreak()
= Two derivative traces

At this point $(xi_0,eta_0)$ use
$
      p(s)=a(xi_0+s,eta_0), quad q(s)=b(xi_0,eta_0+s).
$
For each trace some Taylor coefficient of order
less than $n$ has modulus at least $e^(-pp)$.
Indeed up to nonzero binomial factors of modulus
at least one the coefficients of $p$ are
$
       sum_j c_j (xi_0-b_j)^(-l), quad
               c_j=-d_j (eta_0-b_j) R_j^(-3/2)/2
$
at order $l$, with values on the chosen branches.
The nodes $1/(xi_0-b_j)$ have gaps at least $R^(-C)$
and sizes at most $R^C$. The inverse Vandermonde
bound is $e^pp$ by the determinant formula and
cofactors. Some $abs(c_j)>=R^(-C)$, proving the
claim. The other trace just interchanges coordinates.

For either trace $h$ and $0<r<=delta$ let $M_(h)(r)$
be the maximum modulus in the closed disk of radius
$r$. By Cauchy's inequality
$
             M_(h)(r)>=e^(-pp) r^(n-1).
$
On some circle of radius in $[r/2,r]$ one has
$
                       abs(h)>=e^(-pp) M_(h)(r).               quad (10)
$
Indeed truncate at degree $n-1$. The error on
the disk is at most $e^pp r^n$ by the analytic
bounds. Choose a radius missing the moduli of
all roots of the truncation by at least $r/(8n)$.
Every linear factor there has modulus at least
$1/(32n)$ times its maximum on the disk, by the
triangle inequality. This proves (10) after absorbing
the truncation error using $r<=delta$. The assertion
also holds for a constant truncation.

#pagebreak()
= A product of disks

Both traces at the center have modulus at most
$R^C e^(-T_0)$. Their maxima at $delta$ are greater
than $lambda=e^(-T_0/3)$. For each choose by continuity
a radius giving maximum $lambda$, then use (10)
to reduce that radius by a factor of at most two.
Take the product of these last two closed disks in
the coordinate increments. Each trace has modulus
at most $lambda$ and on its boundary at least
$e^(-pp) lambda$. Each has a zero inside. Indeed
subtracting its value at zero preserves the number
by Rouché's theorem.

On the product $abs(xi-eta)>=sigma/2$. Let $M$ be
the supremum there of the two absolute derivatives
$abs(a),abs(b)$. By (9) and integration in the
other variable,
$
    abs(a-p(xi-xi_0)), abs(b-q(eta-eta_0))
                                   <= C (delta/sigma) M .
$
Consequently $M<=2lambda$ and the errors are
smaller than the boundary lower bound of either
trace. The straight homotopy from the two separate
traces to $(a,b)$ has no zero on the boundary of
the product. The degree there is positive, being
the product of the two scalar zero counts. Thus
$(a,b)$ vanishes inside. The common zero set there
is a compact analytic subset of the open product
and hence finite, by the maximum principle on
each component.

Away from $xi=eta$ these are isolated zeros of
$S(d),P(d)$ in $W,V$ on their radical graphs by (9).
They number at most $2^n (3n+2)^2$ in all by
adjoining the individual roots and clearing both
sums with their product cubed. Each original point
is within $R^C delta$ of one of them. This finishes
the proof of (8).

#pagebreak()
= Normalizing the last angular equation

Return to (5). Divide $F_("raw")$ by
$
    C_* = max({abs(a_i q_i): i in I}
              union {abs(theta b_j^*): j in J}).
$
If this is zero, $I$ is empty and $theta=0$. Then
all active sites, including the probe if active, are
collinear, dealt with on page four of the #opb.
Otherwise put $h_i=a_i q_i/C_*$, $d_j^0=theta b_j^* / C_*$.
We need the zeros of
$
            F=sum_(i in I) h_i Q_i^(-3/2)+g(d^0).           quad (11)
$
There is no lower bound on $C_*$.

In the meeting case single out a label $o in I$ if
$abs(a_o-c)<=R^(-20)$. There is at most one.
Call all others ordinary and write $I_*$ for their set.
In the parallel case all labels are ordinary.
When $o$ exists, $abs(c)<=3$, $abs(c')<=5$.
Put $Q_*=M z+c^2$, the squared distance to the
intersection. On $om^+$,
$
      abs(Q_o-Q_*)<= C R abs(a_o-c), quad
      abs(Q_*)>=1/(3R), quad abs(arg Q_*)<=pi/3 .           quad (12)
$
This follows from (3) and the bounds on $D,U$.
In the second pair of coordinates we have
$Q_*=W-2 c' V+(c')^2$. One may thus use an extra
node $b_*=c'$ on the second line. Its distance from
each $b_j$ is at least $e^(-L)-R^(-20)$ by the gap
from the site $o$. This is why at most one label
needs special treatment even when sites can lie
arbitrarily close to the meeting point.

#pagebreak()
= A companion sum on the base

Let $beta$ be the largest modulus among the $d_j^0$
and $h_o$ if present. Thus $0<=beta<=1$ and if
$beta<1$ some ordinary $abs(h_i)=1$.

For $beta>0$ use $d_j=d_j^0/beta$ at the original
second-line sites. When $o$ exists use in addition
$d_*=h_o/(m beta)$ at the extra node of page thirteen.
This extra node has coefficient zero in $f(d)$,
and its coefficient in $g(d)$ is $m d_*$. Thus
on $base$ where used we have
$
       f(d)=0, quad
       beta g(d)=g(d^0)+h_o Q_*^(-3/2),                     quad (13)
$
omitting the last term when appropriate. Use the
branches of (12). The coefficients have maximum
modulus between $1/10$ and one. Define
$
       G=g(d) quad (beta>0), quad G=1 quad (beta=0) .
$
In particular $G$ depends only on the base. On
$ss$ above $om^+$ a very small value of $G$ forces
the smallness in (7) by orthogonality of the two
rows. The hypotheses there hold, including the
coordinate and inverse bounds.

Write $dd A$ for Euclidean area on the normalized
base induced by the two coordinates $z,w$. For
$T_0>=n^C N$,
$
     integral_(abs(G)<=e^(-T_0)) dd A
                    <= exp(-T_0/(C n^2)),                   quad (14)
$
restricting to base points occurring in $ss$. Indeed
the coordinate changes from $W,V$ are bounded.
Use the balls of (8) with $T_0$ decreased by one.
In a ball of radius $r$ the base has area at most
$n^C r^2$, as we detail next.

#pagebreak()
= Slicing the first surface

For any nonconstant affine coordinate on $base$
the number of regular preimages of any value is at
most $n^C$, away from singular points downstairs.
Indeed a line slice of $f=0$ uses just one sum with
$O(n)$ terms and affine radicands, with coefficients
of polynomial degree after absorbing even powers.
Use (1) of the #pc on the projective line with our
positive-real-part choices. A slice contained in
the zero set cannot give such a regular preimage.
The pullback of area under that coordinate is thus
bounded in integral by $n^C$ times the area of the
range, by change of variables. This applies also
with a nonnegative weight on the range. Summing
for $z,w$ gives the ball estimate in (14).

Similarly on $ss$, any pair of affine functions
of $z,w,y$ has at most $n^C$ regular preimages away
from the lower-dimensional singular locus of the
image. Indeed the common affine level is a line
if the functions are independent. The integrals
can ignore all base singular points. Dependent
functions pull back zero volume. This proves the
corresponding weighted integral estimate in two
complex dimensions. No bound on the genus of the
full radical cover enters.

For holomorphic $l$ write
$
           abs(dd l)^2=frac(ii,2) dd l and overline(dd l) .
$
Use on $ss$ the closed nonnegative form
$
   omega = R^(-2)(abs(dd z)^2+abs(dd w)^2+abs(dd y)^2)
         +sum_i abs(dd Q_i)^2/abs(Q_i)^2
         +sum_j abs(dd R_j)^2/abs(R_j)^2 .
$
Here $i$ includes the probe and $j$ uses the
original second-line labels. Every summand is
from an affine coordinate.

#pagebreak()
= Two volume estimates

On $ss$ also allow
$
      nu=r^(-2) bold(1)_(abs(z-a)<2r) abs(dd z)^2
$
with any center $a$ and any $r>=R^(-C_2)$, $C_2$
a fixed sufficiently large absolute constant. Then
$
    integral_ss (omega+nu) and omega <= n^C N^2, \
    integral_ss (1+lg^(-) abs(G)) (omega+nu) and omega
                                      <=n^C N^3,             quad (15)
$
where $lg^(-) x=max(0,-lg x)$. First expand into pairs
of affine coordinates and use page fifteen. The
normalized disk weights have bounded mass. Each
logarithmic weight has mass $O(N)$ on its range,
since moduli are between $1/(2R)$ and $C R$.

For the second assertion it suffices to handle the
tail of $lg^(-) abs(G)$ beyond $n^C N$. Now a crude
bound suffices for the forms. Their displayed product
is at most
$
                  R^C dd A and abs(dd y)^2
$
by (6) on the larger domain. The $y$ range has
area $O(R^2)$. Integrate (14) from $n^C N$ to
infinity with the constant in this threshold large
enough after $C_2$. This gives the second bound.

We use ordinary natural logarithms. The estimate
shows in particular that $G$ does not vanish on a
whole open part of the base used here. Only (14)
used the meridian equation. The next steps will
estimate $F$ in the remaining single variable $y$.

#pagebreak()
= Vertical Taylor coefficients

Fix a point in $om$ on $ss$. With the same base
coordinates $z,w$ use the disk of radius $3r$ about
the given $y$, where $r=R^(-8)$. This disk is in
$om^+$. Write $H_*$ for the supremum
of $abs(F)$ within $r/4$ of the center.

At the center use the list
$
       u_i=h_i Q_i^(-3/2), quad mu_i=A_i/Q_i quad (i in I)
$
and add $u_infinity=g(d^0)$ at $mu_infinity=0$, with a separate
index $infinity$ for the constant term. For
$0<=l<=n+1$,
$
                  abs(sum_i u_i mu_i^l)<= e^pp H_*           quad (16)
$
including the constant term with $0^0=1$. Indeed
these are the Taylor coefficients in $y$ divided
by binomial coefficients of absolute value at least
one. Use Cauchy's inequality.

All slopes $mu_i$ have modulus at most $C R$.
For ordinary labels $abs(A_i)>=R^(-22)$, by the
definition of $o$ and the formula on page six,
including the case of large $abs(c)$. Thus
$abs(mu_i)>=R^(-24)$. When $o$ exists, ordinary
$abs(mu_i)>=R^(-3)$ by separation from $a_o$,
whereas $abs(mu_o)<=4 R^(-19)$. Group $o$, if
present, with the constant term. This group is
separated from the ordinary slopes.

For ordinary labels (4) gives
$
      abs(mu_i-mu_k)=frac(2abs(a_i-a_k) abs(z-z_(i k)),
                                                abs(Q_i Q_k)).
$
We next explain which nearly coincident slopes
will be kept together.

#pagebreak()
= Grouping the ordinary labels

If $beta<1$, fix $l$ with $abs(h_l)=1$ among the
ordinary labels. Use disks in the $z$-plane around
all $z_(l k)$ with $k$ ordinary and $k!=l$, of radius
$2 delta$ where $delta=R^(-200)$. They are disjoint
by (4). In such a disk, with center $z_0$, pair the
ordinary labels $i,k$ whenever
$
                       abs(z_(i k)-z_0)<=R^(-100) .
$
All other ordinary labels are singletons. In the
exterior of the disks of radius $delta$, pair instead
when $abs(z_(i k)-z)<=R^(-100)$. This second convention
can be used everywhere for $beta=1$. We use the
two rules separately on overlapping regions.

These are disjoint pairs. Indeed for fixed ordinary
$i$ the values $z_(i k)$ for different $k$ have gaps
at least $R^(-25)$ by (4). Between different groups
all slope differences have modulus at least $R^(-106)$
by page seventeen. Within an ordinary pair
$
     abs(z-z_(i k))<=2 R^(-100), quad
     abs(mu_i-mu_k)<= C R^2 abs(z-z_(i k)) .
$
These bounds hold throughout the $y$-disk. The
ratio $mu_i/mu_k$ is close to one. Consequently
$A_i/A_k$ is positive, since the arguments of
$Q_i,Q_k$ have modulus at most $pi/4$. For data
with a negative ratio the region in question is
empty. On a nonempty region put
$
                  kappa_(i k)=(A_i/A_k)^(3/2)>0
$
using one fixed order of each pair. The choice of
root in this comparison is important.

#pagebreak()
= Bounds from a pair of moments

For each group multiply by the polynomial $P(v)$
which is the product of $v-mu_j$ over labels outside
that group, including the constant label if outside.
Its coefficients are bounded by $e^pp$ and on the
group its modulus is at least $e^(-pp)$.
By (16) the sum $sum_i u_i P(mu_i)$ is bounded by
$e^pp H_*$. This controls $abs(u_i)$ by $e^pp H_*$ for
a singleton. For a pair $i,k$ also use
$(v-mu_i) P(v)$ and then $(v-mu_k) P(v)$ to obtain
$
       (abs(u_i)+abs(u_k)) abs(mu_i-mu_k)<=e^pp H_*, \
                          abs(u_i+u_k)<=e^pp H_* .
$
The second bound uses the first and
$abs(P(mu_i)-P(mu_k))<=e^pp abs(mu_i-mu_k)$.
This works at equality of the slopes.

For the constant group we conclude
$
                           beta abs(G)<=e^pp H_* .             quad (17)
$
When $o$ exists, use (12) to replace $u_o$ by
$h_o Q_*^(-3/2)$ in the pair sum and then apply
(13). The absolute error is at most
$
        R^C abs(h_o) abs(a_o-c)<=R^C abs(u_o mu_o)
$
since $M$ is bounded here. This proves (17) even
at the exact intersection. The contribution of the
constant group to $abs(F)$ is at most $R^C beta$
throughout the disk, directly from the coefficient
sizes and the bounded orthogonal change in (5).
This last bound also applies when $beta=0$.

#pagebreak()
= A positive scale except at one level

For an ordinary pair the identity
$
       Q_i/Q_k=(A_i/A_k) (mu_k/mu_i)
$
uses a second factor close to one. On our branches
we may raise the two factors separately to the
power $3/2$. Hence throughout the disk
$
   abs((Q_i/Q_k)^(3/2)-kappa_(i k))
                          <= R^C abs(z-z_(i k)).
$
For each singleton take $abs(h_i)$. For each
ordinary pair take the two numbers
$
         abs(h_i+kappa_(i k) h_k), quad
         (abs(h_i)+abs(h_k)) abs(z-z_(i k)) .
$
Let $D_* (z)$ denote the maximum of all
these and $beta$. The last page, (4) and the ratio
comparison above show
$
 H_*&>=e^(-pp) D_* (z) min(1,abs(G)), \
                abs(F)&<=e^pp D_* (z) quad "throughout the disk".
$
Indeed the pair difference test bounds the second
number and the pair sum then bounds the first.
The same comparison gives the upper bound.

For $beta=1$ use $Lambda=1$. In the exterior case
also use $Lambda=1$, since the group of $l$ gives
$D_* (z)>=delta$. In a disk around $z_0=z_(l k)$ take
$
               a=D_* (z_0), quad Lambda=sqrt(a^2+abs(z-z_0)^2),
$
using the fixed pairs for that disk in evaluating $a$.
Here $D_* (z)>=abs(z-z_0)$ by the pair of $l$. The
maximum is Lipschitz in $z$ with constant at most
two. Thus it is comparable to $Lambda$. In all
cases both displayed bounds hold with $Lambda$
in place of $D_* (z)$, increasing $pp$ as needed.

#pagebreak()
= A logarithm on the first surface

On any of the regions just described, with its own
$Lambda$, we claim
$
  integral_(ss inter om)
      abs(lg abs(F)-lg Lambda) (omega+nu) and omega
                                     <=n^C N^3,             quad (18)
$
restricting the integral to that region and using
$nu$ as on page sixteen. In a disk with $a=0$ the
base points $z=z_0$ have zero area since the constant
components there were discarded. By (14) the base
points with $G=0$ can also be omitted.

At all other base points the lower bound for $H_*$
gives a point within $r/4$ of the prescribed $y$
where
$
            lg abs(F) >= lg Lambda-pp-lg^(-) abs(G).
$
Enlarge $pp$ to take an interior point. On the disk
of radius $2r$ about this new point the logarithm
is at most $lg Lambda+pp$. Subharmonicity gives
the following bound on the disk of radius $r$ about
the original center,
$
   integral abs(lg abs(F)-lg Lambda) abs(dd y)^2
                        <= C r^2 (pp+lg^(-) abs(G)).         quad (19)
$
Indeed apply the mean inequality on the larger
disk to the nonpositive function obtained by
subtracting the upper bound.

These facts also show $F$ cannot vanish identically
on an open part of the smooth surface over $om$.
Such a part would contain points over a base open
set, hence over good base points as above. The
identity theorem in $y$ on the larger disk would
contradict the lower bound. No assertion of simple
zeros is needed.

#pagebreak()
= Integrating over the disks

For fixed base point tile the $y$-plane by disjoint
squares of side $r/3$, up to their edges. For every
square meeting the domain in (18) use one meeting
point as center. The whole square lies in the disk
of (19) and in the enlarged packet $om^+$.

The density of each summand of
$(omega+nu) and omega$ in a local base coordinate
and $y$ is comparable throughout this square or
identically zero. Indeed its numerator is the
squared modulus of a two by two determinant made
from affine coordinates in $z,w,y$, so is independent
of $y$. All denominator factors $abs(Q_i)$ are
comparable by the choice of $r$, and the remaining
weights depend only on the base. Thus (19) bounds
the integral on each square by a constant times
the full square mass times $pp+lg^(-) abs(G)$.
Sum and apply (15) to get (18). No estimate for the
number of squares is used.

== Differential normalization

Use $dc=(ii/pi) partial overline(partial)$, so on a
curve $dc lg abs(l)$ is the zero divisor of a nonzero
holomorphic function $l$, as a measure. On a smooth
surface the same formula gives integration over the
zero curves with multiplicities. In the use below
one can check the surface formula by slicing in
local coordinates. For a test form consisting of a
scalar times the squared differential of a linear
coordinate, integrate first on its one-dimensional
fibers. Generic fibers count the divisor multiplicities
by the one-variable formula and change of variables.
Components in fibers contribute zero for that form.
Such forms span real $(1,1)$ forms by polarization.
Local integrability follows from (19) in the chart
away from the exceptional base points, and in general
from local factorization by Weierstrass preparation.

#pagebreak()
= Paying for the subtracted scale

In each region the function $lg Lambda$ is
subharmonic as a function of $z$. We have
$
              integral_(ss inter om) dc lg Lambda and omega
                                            <= n^C N         quad (20)
$
on that region. For $Lambda=1$ the left side is zero.
Otherwise first take $a>0$. Up to the normalization
constant the Laplacian measure is
$
            frac(a^2 abs(dd z)^2,(a^2+abs(z-z_0)^2)^2).
$
Its total planar mass is bounded independently of
$a$. Pair it with each summand of $omega$ and use
the affine slicing estimate on page fifteen. Each
remaining coordinate costs at most $O(N)$.

For $a=0$ take the limit through positive $a$. The
functions converge locally in $L^1$ even on $ss$.
Indeed no retained base component has $z$ identically
$z_0$, so locally the limiting singularity is at worst
a finite multiple of an ordinary logarithm in a base
parameter plus a bounded term. Test against compact
smooth cutoffs in the enlarged packet and use the
uniform bound just obtained there, then exhaust the
desired region. This proves (20), including when
the subtracted function has a divisor.

== Cutoffs

Take smooth functions $0<=chi,chi_1<=1$ compactly
supported in $om$, equal to one on all the real
targets of (2) in coordinates $z,w,y$, with $chi_1$
equal to one near the support of $chi$. Use the
coordinate and distance inequalities only, so the
supports lift properly to $ss$. We give their
derivative estimates next.

#pagebreak()
= Area of the angular curve

Take products of cutoffs in $z/R,w/R,y/R$, and in
the real and imaginary parts of the logarithms
of the radicands in (6). Use fixed smooth transition
widths, translated as needed for the lower radial
cutoffs. This is possible by (2) and the bounds on
page six. Their complex Hessians are bounded in
both signs by $n^C omega$, and their squared first
differentials likewise. Indeed the coordinates
and logarithms are holomorphic. The product rule
and the inequality for sums of squares give these
bounds on the ambient domain and on restriction.

For $beta<1$ take a smooth partition of unity in
$z$ using one function per disk of page eighteen,
equal to one at distances at most $delta$ from its
center and supported at distances below $2delta$.
Use one minus their sum in the exterior. For $beta=1$
take just one function. Write $psi$ for a member.
Then $dc(psi chi_1)$ is bounded in both signs by
$n^C$ times $omega$ plus the sum of the forms $nu$
from page sixteen at the cutoff disks, with the
same polynomial factor. Take $C_2>=200$ there.

Let $Gamma$ be the zero divisor of $F$ on $ss$ over
$om$. By integration by parts with the closed form
$omega$,
$
   integral_Gamma psi chi_1 omega
       &= integral_ss psi chi_1 dc lg Lambda and omega \
       &quad + integral_ss (lg abs(F)-lg Lambda)
                           dc(psi chi_1) and omega .
$
Use (18) and (20), with the scale for this member
of the partition. The integrals use compact support
over $om$. Sum over the partition to get
$
                      integral_Gamma chi_1 omega <= n^C N^3 .
                                                               quad (21)
$

#pagebreak()
= Counting levels of the probe

On the open packet of (6) the function $T$ in (5)
is bounded by $R^C$. For the sampling interval $J_0$
put
$
          u(v)=e^H integral_(J_0) lg abs(v-t) dd t .
$
For $abs(v)<=R^C$,
$
                   -H-C<=u(v)<= C N .
$
The upper bound is immediate. For the lower bound
rescale to length one and use integrability of
$lg^(-) abs(t)$ on the real line, projecting $v$ to
its real part. These estimates also give a $C N$
bound for the mean absolute logarithm.

Normalize the curves of $Gamma$, using the divisor
multiplicities. For almost every $t$ in $J_0$ no
component has $T$ identically $t$. There are only
countably many components, since these are analytic
curves in a second countable surface. For these
parameters the zeros of $T-t$ on the normalized
curves are discrete. By the one-variable formula,
Fubini and (21), their expected count weighted
by $chi$ is
$
       integral_Gamma u(T) dc chi
                  <= C N n^C integral_Gamma chi_1 omega
                  <= n^C N^4 .                             quad (22)
$
Indeed for each such parameter one integrates
$lg abs(T-t)$ against $dc chi$ on each normalized
curve. The mean absolute bound and (21) justify
the exchange even for the signed differential.

Each real equilibrium in the remaining part of
(2) off the plane lifts to a zero so counted, by (5)
and the successive normalizations. It need not be
a smooth point of either zero set. Each triple
represents at most two positions. Thus (22) pays
for all the isolated equilibria still to be counted.

#pagebreak()
= The mean and tail

Combine (22) with the costs of the removed loci on
pages four, five and eight. Since $N=C_0(n+L+H)$
this gives the first bound in (1).

For the second bound take the finite partition of
page three. In the sampling interval remove the
points within distance
$
                        ell=e^(-C n-H-u)
$
of its partition points, including the endpoints
of $[-1,1]$. This costs a fraction at most $e^(-u)$
when $C$ is large enough. At every other $t$ the
count is constant on a centered interval of length
$ell$, still inside $[-1,1]$. Apply the mean estimate
there with $log(1/ell)$ in place of $H$. This proves
the tail.

== Dependence on the geometry

The argument costs no inverse angle even to a
logarithmic power. Its use of the second line is
twofold. The angular sum $f$ omits the first-line
labels, so the first surface has one free coordinate.
The second contribution from that same line then
forms a meridian pair with $f$. This controls the
logarithm of the companion sum even when a whole
group of first-line terms is arbitrarily small.
The separation of the sites was used, in particular,
for both the meridian traces and the disjoint groups
on page eighteen.

No unconditional count at a prescribed strength
is established here. Parameter values supporting
a whole curve of equilibria, and isolated equilibria
at the excluded exceptional values, are not controlled
by the integration in (22). The count on the original
real set throughout is without multiplicity.

#pagebreak()
= When to count all equilibria

Assume now that the probe together with the active
fixed sites is noncollinear. Then (1) holds with all
equilibria counted, including almost sure finiteness,
unless the probe is the meeting point and the
following holds for some real $d>0$.

+ On each line all active fixed sites form pairs at
  signed parameters $a,a'=d/a$ about the probe,
  $a!=a'$. With their respective charges $q,q'$,
  $
                       a q+a' q' (a'/a)^(-3/2)=0 .          quad (23)
  $

In fact outside finitely many parameter values
all nonisolated points must lie on the sphere
$norm(x)^2=d$ in the translated coordinates, if
such a sphere exists. To see this, on the plane the angular
condition about the probe is one nontrivial analytic
equation. Near any fixed active site its contribution
has a nonzero linear numerator in the displacement
over the distance cubed, and all other terms stay
bounded. The real semialgebraic zero set has
dimension at most one. The probe strength is then
determined by the radial row, so the fiber is finite
outside finitely many values, by cell decomposition.

Off the plane take the open packets above for a
sequence $N$ tending to infinity. Every fixed position
eventually qualifies in (2). If the probe is away
from the meeting point, including parallel lines,
$beta>0$ since $theta!=0$ and $J$ is nonempty.
In this case retain *all* components on page eight.
The only need for discarding any was $Lambda=0$
on a whole component, which is impossible since
$a>=beta$ on page twenty. In either case (22)
gives finite fibers on the retained compact targets
for almost every $t$. Intersect these full measure
sets along the sequence. An off-plane arc avoiding
the discarded levels would have a compact subarc
in one such target, an impossibility.

#pagebreak()
= The crossing and a five-site example

With the probe at the crossing $c=0$ and $z=D$.
For this page rebase the second line at zero,
replacing $b_j$ by $b_j-c'$ and $V$ by $x dot e'$.
It remains to check $D=d=a_i a_k>0$. At fixed $d$
the angular rows are separate functions of $U$
and $V$, one per line. A row vanishes
identically on a physical open interval exactly when
its line satisfies (23). Indeed for a nonzero parameter
$a$ the radicand in that variable is $d-2a U+a^2$.
Its zero is shared only with $a'=d/a$ if distinct.
The two radicands have ratio $a'/a>0$. Group them
using positive roots. The remaining terms with
distinct zeros are independent by continuation to
each zero as on page seven.

Unless both rows vanish identically, their common
real set on that level has dimension at most one.
Use the same argument with the solved charge as in
the plane. If both do vanish identically, the value
$d$ is unique, since two such inversions would give
a positive dilation preserving a nonempty finite set
of nonzero parameters. All the almost sure exclusions
of nonisolated points away from the indicated sphere
hold outside a finite set, since those parameter
events are semialgebraic. A nonisolated point in
an open region gives an arc there by semialgebraic
curve selection. A point of the plane could also be
a limit of such an arc from off the plane.

For example put fixed charges $1,-1/2,-1,1/2$ at
$e_1,e_1/4,e_2,e_2/4$ and the probe at zero.
At $D=1/4$ both rows vanish identically, and
$
 T=3/8 ((5/4-2U)^(-3/2)-(5/4-2V)^(-3/2)).
$
In $U^2+V^2<1/4$ this takes every value in $[-1,1]$
regularly. Use $V=0$, $0<=U<1/2$ and interchange
the coordinates. Thus every sampled strength can
have a whole arc of equilibria.
