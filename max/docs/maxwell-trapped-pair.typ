#set document(title: "A trapped pair on a Coulomb polar curve")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9.9pt)
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let pw = link("maxwell-pair-windings.typ")[pair winding estimate]
#let ct = link("maxwell-contact-transfers.typ")[transfer graph]
#let cc = link("maxwell-connected-transfers.typ")[connected example]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let grad = math.nabla

= A trapped pair

Suppose two squared distances are very small on
a complex polar curve of the Coulomb field. Start
where both distances have room to grow before
leaving their prescribed ranges. How likely is
the field to reach a very small positive level
before either distance gets too large?

*Result.* The probability can be zero, even with
real signed charges, inverse polynomial site margins
and a field level much smaller than the smallest
charge. Each of the two distance walls has harmonic
measure bounded below by a positive constant.
The example is an annulus on the actual polar
curve, with high probability over the two rows
defining that curve.

We first prescribe a stationary curve for a
potential consisting of two point charges and
a harmonic polynomial. The two distances have
constant product there. We then synthesize the
needed Taylor coefficients of the polynomial by
real point charges and follow the perturbed polar
curve. One fixed matrix rank in the proof is
checked by finite arithmetic. We give the full
calculation.

The #pw restricts the likely signs on exit.
Our result concerns *which wall* is reached.
It gives neither a physical starting equilibrium
nor a large component in a #ct. The #cc concerns
a different question about paths through a
physical start.

#pagebreak()
= Coordinates

Use complex position $Y in CC^3$, bilinear dots
and crosses, and Hermitian norms. Take $n$ real
sites $p_l$ in the closed unit ball and nonzero
real charges $q_l$ with $abs(q_1)=max_l abs(q_l)=1$.
In a chart with all $R_l!=0$ write
$
 R_l^2=(Y-p_l) dot (Y-p_l), quad G_l=R_l^2/R_1^2, \
 d_l=-log abs(G_l), quad
 F=sum_l frac(q_l (Y-p_l), R_l^3), \
 H=R_1 (F,-(Y-p_1) times F) in CC^6.                        quad (1)
$
Fix a local choice of $R_1$. With $z=(Y-p_1)/R_1^2$
and roots $w_l=R_l/R_1$ these are the field and
distances of the #pa. All our charts have
$abs(R_1)$ bounded above and below by positive
constants. Thus we can also work on that inverted
graph. The polar curve uses two complex unit
linear forms $b_1,b_2$ on $CC^6$ and equations
$
                         b_1 H=b_2 H=0 .
$
The forms are sampled independently with the
rotation invariant law. Use
$
 K=n^(3/4), quad D_0=n^(21/20), quad P=n^(6/5), \
 D=max_l log frac(1,abs(q_l)) .
$
Letters $C,c_0$ will denote positive absolute
constants that can change with the estimate.
All estimates below are for sufficiently large
$n$.

#pagebreak()
= Statement

For all sufficiently large $n$ there are data as
above and distinct labels $i,j!=1$ with
$
 D=D_0+O(sqrt(n)), quad abs(q_i)=abs(q_j)=e^(-D) .
$
Every four distinct columns among
$
                   (1,p_l,norm(p_l)^2), quad (0,0,1)
$
have least singular value at least $n^(-C)$.

*Theorem.* With probability at least $1-e^(-c_0 K)$
over the rows there is a component of the polar
curve in
$
         d_i>K, quad d_j>K, quad norm(H)<e^(-P)               quad (2)
$
whose closure is a compact smooth annulus in the
regular locus, with
$
       d_i+d_j=31K/5+O(1), quad norm(H)<=e^(-2P)
$
throughout the closure. Its two boundary circles
are on $d_i=K$ and $d_j=K$, respectively. There
is an interior point with $d_i=2K$, $d_j>=4K$.

At that point harmonic measure assigns zero to
the field wall in (2), and gives the two distance
walls masses
$
            16/21+O(1/K), quad 5/21+O(1/K)
$
in the order displayed. Indeed $d_i$ is harmonic
and is $K$ on the first wall and $26K/5+O(1)$ on
the second. This gives the masses once the geometric
assertions are proved.

#pagebreak()
= An algebraic annulus

Put $p_i=0$, $p_j=(1,0,0)$ and write
$
         X=Y_1, quad U=Y_2+ii Y_3, quad V=Y_2-ii Y_3 .
$
The Laplacian is $partial_X^2+4 partial_U partial_V$.
Use a small real $c>0$, choosing $a$ near one by
$c=a^3 (1-a^3)$. Eventually $c=e^(-31 K/10)$.
Prescribe
$
 r=t^3, quad s=c/t^3, quad
 x=frac(1+t^6-c^2/t^6,2), \
 u=t-a, quad v=frac(t^6-x^2,t-a), quad
 (X,U,V)=(x,u,v).                                          quad (3)
$
Here $x,u,v$ are functions of $t!=0$. They are
Laurent polynomials, since $x(a)=a^3$ and hence
the numerator in $v$ vanishes at $a$. We have
$
        x^2+u v=r^2, quad (x-1)^2+u v=s^2 .
$
On this curve choose $R_i=r$, $R_j=s$. In
particular both roots are single valued.

We need two harmonic polynomials. The first
has a stationary curve (3) and controls the
two derivatives transverse to that curve.
The second compensates the derivatives of
$1/R_i+1/R_j$ there. The degree of each will
be bounded by an absolute constant. In this
step the polynomial coefficients are allowed
to be complex in the original coordinates.

#pagebreak()
= A transverse Hessian

Take $t=U+a$ and denote differentiation in $t$
by a prime. Put
$
 A=t^18, quad B=-A x, quad E=-A v-2(A x^2)', \
 J=A v x+2(A x^3)'/3, \
 W=A X V+B V-2A' X^3/3-2 B' X^2+E X+J .                    quad (4)
$
These are polynomials. Indeed $x,v$ have pole
orders at most $6,12$ at zero, respectively.
Their Laurent coefficients stay bounded as
$c$ decreases to zero, by division by the monic
$t-a$ after clearing the pole in $v$. Thus $W$
also has bounded coefficients.

Applying the Laplacian gives
$
                 -4A' X-4 B'+4(A' X+B')=0 .
$
Substitution of (3) gives $W=W_X=W_V=0$.
For instance
$
       W_X (x,u,v)=A v-2 A' x^2-4 B' x+E=0 .
$
Differentiation of the first equality along
(3) gives $W_U=0$ as well. In the transverse
variables $X,V$ we have
$
      W_(V V)=0, quad W_(X V)=t^18, quad
            det W_((X,V),(X,V)) = -t^36 .                   quad (5)
$
The last determinant denotes the two by two
Hessian with $U$ held fixed. The power in (5)
will cost only $O(K)$ in the logarithm of the
inverse norm.

#pagebreak()
= Interpolating the pole terms

*Lemma.* There is a harmonic polynomial $Z$ of
degree at most $51$, with coefficients bounded
by $c^(-C)$ for all sufficiently small $c>0$,
such that $Z+1/R_i+1/R_j$ is stationary on (3).

We work in the coordinate order $(U,X,V)$.
The two target triples of partial derivatives
for $Z$ are to be added. They are
$
        t^(-9)(v/2,x,u/2), quad
        t^9 c^(-3)(v/2,x-1,u/2).                           quad (6)
$
Write
$
  L_eta=U+eta X-eta^2 V/4, quad
  h_(d k)=[eta^k] L_eta^d .
$
Each $h_(d k)$ is harmonic, since the linear
form has null gradient. Use all the polynomials
$h_(d k)/d$ with
$
       d>=1, quad 0<=k<=min(6,2d), quad d+5k<=51 .           quad (7)
$
Number the partials $j=0,1,2$ in the order
above, using $j$ locally as a coordinate index.
The $j$-th entry of the derivative triple of
$h_(d k)/d$ on (3) is
$
   alpha_j h_(d-1,k-j) (u,x,v), quad
          (alpha_0,alpha_1,alpha_2)=(1,1,-1/4) .             quad (8)
$
Out of range coefficients mean zero.

#pagebreak()
= The Laurent ranges

The entries of (8) have exponents in
$
           -36+6j <= l <= 50-5j .                           quad (9)
$
Indeed the three variables in $L_eta$ have
lower exponents $0,-6,-12$ and upper exponents
$1,6,11$. This gives a space of dimension
$87+76+65=228$. We claim that the span of (8)
has dimension $212$. We first give the upper
bound and check that (6) satisfies the same
restrictions.

One constraint is that the residue at zero of
$
           (f_0+f_1 x'+f_2 v') dif t
$
is zero for a derivative triple $f$. This is the
differential of a Laurent polynomial on (3).
Both triples (6) have this property too, using
the negatives of the corresponding reciprocal
distances.

Another fifteen constraints are supported on
the *first twelve coefficients* of each entry
in (9). They are independent of the residue
constraint, as is seen by using $f_0=t^(-1)$,
$f_1=f_2=0$. The first twelve coefficients all
vanish on (6). In fact the three lowest possible
exponents in (6) are $-21,-15,-9$, respectively,
and the upper bounds in (9) also hold.

We prove the fifteen constraints by bounding
the dimension of the image in those $36$
coefficients by $21$.

#pagebreak()
= Three short expansions

Let $b=x/(2u)$. To read the first twelve
coefficients of entry $j$, take
$
               t^36 b^j f_j / alpha_j mod t^12 .
$
This is an invertible change on the indicated
coefficients, since $b$ has a pole of exact
order six. On the curve,
$
       L_eta=u(1+eta b)^2-eta^2 t^6/(4u) .
$
In computing $h_(d-1,k-j)$ the last summand
therefore costs at least $18$ extra powers of
$t$ relative to the lower exponent $-6(k-j)$.
Thus the transformed triple from (8) is
$
   t^36 b^k u^(d-1)
       lr((binom(2d-2,k-j)))_(j=0)^2 mod t^12 .             quad (10)
$
Only $k=6,5$ can contribute. Up to a common
nonzero multiple depending on $d,k$, the
binomial vector in (10) is
$
      ((2d-k)(2d-k-1), k(2d-k), k(k-1)).
$
This follows by taking out
$(2d-2)!/(k!(2d-k)!)$ and also covers vanishing
binomial coefficients at the ends.

For $k=6$ take $h=12$ and for $k=5$ take $h=6$.
After removing the scalar $(-a)^(d-1)$, we need
the first $h$ coefficients of $(1-t/a)^(d-1)$
times the displayed vector, then a fixed factor
of order $12-h$.

#pagebreak()
= Dimension and lower bound

The resulting vector is polynomial in $d$ of
degree at most $h+1$. Its coefficient of $d^(h+1)$
is a nonzero multiple of $(t^11,0,0)$, by the
term of order $h-1$ in the binomial expansion.
The two spans therefore have dimensions at most
$14$ and $8$ and lie in coefficient spans sharing
this vector. Their sum has dimension at most
$14+8-1=21$, as required.

For the lower bound take $a=2$ modulo $101$.
Then $c=-56$. The $246$ triples in (8) have
rank $212$ by the calculation on the next two
pages. This gives a nonzero minor over the
rationals as a function of $a$. All Laurent
coefficients used in it come from polynomial
arithmetic with denominators powers of two.
In particular, clearing the Laurent pole before
division by $t-a$ uses a monic divisor.

This minor stays nonzero for all real $a<1$
sufficiently close to one, since a nonzero
polynomial has only finitely many roots.
The upper bound now gives equality. The residue
and the fifteen independent constraints already
account for the full codimension, and (6)
satisfies them. This proves solvability of the
two interpolation problems.

Using the same minor to solve, the resulting
coefficients are rational functions of $a$.
Since $1-a$ is comparable to $c$, their magnitudes
are bounded by $c^(-C)$. Taking the sum proves
the lemma.

#pagebreak()
= Finite rank check

The two code blocks concatenate to a Python
calculation with no imports. Dictionaries
represent Laurent polynomials by their nonzero
coefficients modulo $101$. In the elimination
step we also use dictionaries with keys $(j,l)$
for the three Laurent entries. Omitting the
factors $alpha_j$ in (8) preserves the rank.

```python
p = 101
def add(A, B):
    R = A.copy()
    for i,x in B.items():
        R[i] = (R.get(i,0)+x)%p
        if not R[i]: del R[i]
    return R
def mul(A,B):
    R = {}
    for i,x in A.items():
        R = add(R,{i+j:x*y for j,y in B.items()})
    return R
U = {1:1,0:-2}
X = {-6:-56**2*51,0:51,6:51}
P = add({6:1},mul({0:-1},mul(X,X)))
V = {}
while P:
    i = max(P)
    assert i > -12
    B = {i-1:P[i]}
    V = add(V,B)
    P = add(P,mul({0:-1},mul(B,U)))
J = [U,X,mul({0:25},V)]
```

Here $51$ is $1/2$ and $25$ is $-1/4$ in the
field. The loop divides $t^6-x^2$ by $t-2$ in
descending order, stopping before introducing
a power below $-12$.

#pagebreak()
= Elimination

At the start of step $d$, the entries of
$(h[0],dots,h[6])$ represent the coefficients
through order six of $L_eta^(d-1)$ on the curve.
Only these seven are needed to advance by
multiplication with $L_eta$.

```python
B = {}
h = [{0:1}]+[{} for _ in range(6)]
for d in range(1,52):
    for k in range(min(6,2*d,(51-d)//5)+1):
        v = {(j,i):z for j in range(3) if k>=j
             for i,z in h[k-j].items()}
        while v:
            b = min(v)
            if b not in B:
                t = pow(v[b],-1,p)
                B[b] = {i:t*x%p for i,x in v.items()}
                break
            v = add(v,{i:-v[b]*x for i,x in B[b].items()})
    g = [{} for _ in h]
    for k in range(7):
        for j in range(min(k,2)+1):
            g[k] = add(g[k],mul(J[j],h[k-j]))
    h = g
    if d in (10,20,30,40,51): print(len(B))
```

Each new pivot is normalized to one. The printed
ranks are $64,134,191,211,212$ in that order.

#pagebreak()
= Making complex jets with real charges

Let $Y_*$ be the fixed point
$
           (X,U,V)=(1/2,-1,1/4), quad
           Y_*=(1/2,-3/8,5ii/8).
$
Fix a sufficiently small real closed cube $B$
about $(0,0,1/2)$ inside the unit ball, and set
$
                     Q(p)=(p-Y_*) dot (p-Y_*) .
$
This is nonzero on a fixed complex neighborhood
of the cube. Choose one analytic branch of
$1/sqrt(Q)$ there. It gives the local potentials
$1/R_l$ near $Y_*$ for sites $p_l in B$.

*Interpolation assertion.* Let
$m=floor(sqrt(n)/5)$. Suppose $T$ is any harmonic
polynomial of bounded degree with coefficients
bounded by one fixed constant. Then we can take
$n-2$ sites in $B$ and real amplitudes $a_l$ with
$
              1/(2n)<=abs(a_l)<=e^(C m)
$
so that the Taylor coefficients of
$
                    sum_(l!=i,j) a_l/R_l
$
at $Y_*$ through total order $m$ agree with
those of $T$. We can impose the site margins
in the statement, including the two fixed sites
and the column at infinity. Here $C$ can depend
on the fixed degree and coefficient bounds.

The amplitudes will be normalized only at the
end. Both the real and imaginary parts of the
jet must be matched using real amplitudes.

#pagebreak()
= Coordinates of a harmonic jet

Write $L_eta (Y)=v_eta dot Y$ for the null linear
form already used. Use complex jet coordinates
$
  [eta^k] frac(partial_(v_eta)^d f(Y_*),(2d-1)!!),
          quad 0<=d<=m, quad 0<=k<=2d                        quad (11)
$
with denominator one at $d=0$. They determine
the harmonic jet. In fact the directions $v_eta$
up to scaling fill a dense open part of the
projective null conic, by their formula
$
       v_eta=(eta,1-eta^2/4,ii(1+eta^2/4)).
$
A homogeneous harmonic term vanishing there
must be divisible by the irreducible quadratic
$Y dot Y$. No nonzero such term can be harmonic.
For example, take out its largest power $l>0$
of that quadratic and apply the Laplacian. If
the remaining factor has degree $b$, the coefficient
of the term with power $l-1$ is $2l(2b+2l+1)$
times that factor, a contradiction.

For a unit charge at $p$, (11) gives
$
              h_(d k) (p-Y_*) Q(p)^(-d-1/2) .               quad (12)
$
Indeed on the null line the squared distance
is affine and the Taylor expansion gives the
double factorial. Let $A(p)$ collect real and
imaginary parts of (12) in a column of length
$r_0=2(m+1)^2$. Its norm is at most $e^(C m)$
on $B$. The coordinates of the target in the
assertion are bounded by the same estimate.

#pagebreak()
= Quantitative independence

For every real unit row $b$ of length $r_0$,
$
                     max_(p in B) abs(b A(p))>=e^(-C m).    quad (13)
$
To see this write
$
 b A(p)=Re frac(R(p),Q(p)^(m+1/2)), \
 R(p)=sum_(d,k) beta_(d k) h_(d k) (p-Y_*) Q(p)^(m-d),
                      quad sum abs(beta_(d k))^2=1 .
$
The polynomial $R$ has a coefficient of size
at least $e^(-C m)$ in the cylindrical coordinates
of $p-Y_*$. Indeed each $d$ gives a different
total degree $2m-d$ and each $k$ a different
weight under weights $0,1,2$ for $U,X,V$.
The quadratic $Q$ in these coordinates is
$X^2+U V$, of weight two.

For $k<=d$, the monomial $U^(d-k) X^k$ in
$h_(d k)$ has coefficient $binom(d,k)$. For
$k>d$, the monomial $V^(k-d) X^(2d-k)$ has
coefficient $(-1/4)^(k-d) binom(d,k-d)$.
They retain their coefficients on multiplying
by $X^(2(m-d))$ from the quadratic power, since
one of $U,V$ is absent. Use an index with
$abs(beta_(d k))>=1/(m+1)$.

It remains to check that taking a real part
does not lose more than the allowed factor.
This is where the nonreal center matters.

#pagebreak()
= Separating the two singularities

For any polynomial write a star for conjugation
of its coefficients in the original Cartesian
variables. The function on the cube extends to
$
           1/2 lr(( frac(R,Q^(m+1/2))
                      +frac(R^*,(Q^*)^(m+1/2)) ))
$
with corresponding branches. Continue it along
a fixed loop from the cube center that changes
just the first sign. For example
$Y_*+(1,ii,0)$ is a smooth point of $Q=0$ off
$Q^*=0$. Use a small transverse circle there and
an access path avoiding the two quadrics, returning
on the reverse path. Such a path exists already
in the complex line joining the endpoints by
avoiding finitely many points.

On a fixed chain of neighborhoods along the loop,
both summands are bounded by $e^(C m)$. This
follows from the fixed positive distances from
the two quadrics and the binomial expansion of
the numerators. If the original maximum on the
cube is $epsilon<=1$, the extension on a fixed
complex ball at the starting point is bounded
by $e^(C m) epsilon^theta$ for a fixed $theta>0$.
Indeed apply the two constants inequality in
one coordinate at a time. In a fixed disk slit
along an interior real segment the harmonic
measure of the slit is bounded below on a
smaller disk about its midpoint. This follows
by positivity and continuity up to the interior
of the slit on each side. Use three such steps
inside a polydisk of analyticity.

#pagebreak()
= Propagation and thickness

A finite chain of overlapping balls propagates
the estimate around the loop, decreasing $theta$
by a fixed factor if needed. One may use
three concentric radii in fixed ratios on each
ball and the three circles theorem on complex
lines. All balls can be fixed before $m$ and
the row are chosen.

Subtract the two extensions at the starting
point. On a fixed complex ball we now have
$abs(R)<=e^(C m) epsilon^theta$. Polynomial
coefficient bounds there give this same form
of estimate in the coordinates centered at
$Y_*$. Indeed apply Cauchy on a fixed polydisk
and then a fixed affine substitution in degree
at most $2m$. The lower coefficient bound gives
(13).

We will also use the following consequence.
For any nonzero real row $b$, the set
$
     {p in B : abs(b A(p))>=1/2 max_B abs(b A)}
$
has volume at least $c_0 m^(-6)$. Normalize the
row to norm one. On a concentric complex
polydisk of twice the cube radius the function
is bounded by $e^(C m)$, taking $B$ small enough
at the outset. Its Taylor polynomial of degree
$C' m$ on the cube approximates it to within
one tenth of the maximum by (13) and a sufficiently
large fixed $C'$. Apply the univariate Markov
inequality along each real coordinate of the
cube. The polynomial has gradient bounded by
$C m^2$ times the maximum. In a ball of radius
$c_0/m^2$ about a maximizer, intersected with
the cube, this proves the assertion.

#pagebreak()
= Choosing well separated sites

Impose a lower bound $n^(-100b)$ on the exterior
product norm of every $b$ distinct site columns,
including the column at infinity, $1<=b<=4$.
The fixed columns satisfy it. These bounds imply
the required least singular value estimate by
bounded column norms.

With any configuration satisfying these bounds,
we can add a column from $B$ or replace one
variable column, after removing it, losing at
most $C n^(-47)$ in available volume. For each
choice of $b-1$ other columns it suffices to
keep the new column at distance at least
$n^(-100)$ from their span. Take a real unit
normal to the span. Its pairing with the new
column has the form
$
             f(p)=a_0+a_1 dot p+a_2 norm(p)^2
$
with coefficient vector of norm one. The
volume where $abs(f)<delta$ is $O(sqrt(delta))$
uniformly for $0<delta<1$. For $abs(a_2)$
bounded below, use the quadratic on parallel
coordinate lines. For small $abs(a_2)$ one
coordinate derivative is bounded away from zero
if $norm(a_1)$ is appreciable, and otherwise
the constant dominates. Taking the union over
$O(n^3)$ choices gives the claim.

In particular there is room for two disjoint
ordered lists of $r_0$ sites each giving a basis
of columns $A(p)$. Choose them successively,
using (13) and the thickness estimate with a
unit normal to any deficient span. Add the
remaining sites with the same geometric margins.

#pagebreak()
= Real amplitudes

With these list sizes and all $n-2$ variable
sites, maximize the product of absolute determinants
of the two bases subject to the closed geometric
constraints. Compactness gives a positive maximum.
For either basis matrix $M$, a row $b$ of
$M^(-1)$ satisfies $abs(b A(p))<=1$ at every
admissible replacement for the corresponding
column. Otherwise the replacement increases
the product. By thickness and the volume estimate,
$max_B abs(b A)<=2$. Thus (13) yields
$
                       norm(M^(-1))<=e^(C m) .
$
Solving with the first basis gives amplitudes of
size at most $e^(C m)$ producing the desired jet,
allowing zeros for now.

For each exterior label $l$ choose a vector
$k_l$ in the real kernel of the full matrix of
columns $A(p)$, with entry one at $l$ and norm
at most $e^(C m)$. Indeed cancel that column
using a basis that omits it. Add to the solution
a sum $sum_l theta_l k_l$ with independent
uniform real coefficients in $[-1,1]$. For
each coordinate, conditioning on the others'
coefficients gives probability at most $1/(2n)$
of absolute value less than $1/(2n)$, by varying
its own coefficient. The union bound gives a
choice satisfying all lower bounds. The upper
bound still has the required form.

This proves the interpolation assertion with
real charges and real sites, even though the
point at which the jets are matched is complex.

#pagebreak()
= The small field

Take $c=e^(-31 K/10)$ in (3), $epsilon=e^(-D_0)$
and use the comparison potential
$
       cal(V)=W+epsilon Z+epsilon/R_i+epsilon/R_j .          quad (14)
$
Its gradient vanishes on (3). The polynomial
$T=W+epsilon Z$ satisfies the interpolation
hypotheses since $D_0/K$ tends to infinity.
Choose the exterior amplitudes as just proved,
and the two remaining amplitudes equal to
$epsilon$. Let $Q_0$ be the largest absolute
amplitude. Relabel an exterior site attaining
it as site one. Divide all amplitudes by $Q_0$
to obtain the charges. Then $D=D_0+O(m)$ and
the two specified charges attain the smallest
absolute value.

Before division, the actual potential differs
from (14) by a holomorphic function near $Y_*$
whose Taylor terms through degree $m$ vanish.
The two singular terms cancel in the difference.
On a fixed ball there the difference is bounded
by $e^(C m)$ by the choice of the cube and
amplitudes. Thus on
$
                       norm(Y-Y_*)<= e^(-0.14K)
$
the difference and all its derivatives through
order three are bounded by
$
                          e^(-m K/10) .                      quad (15)
$
Indeed sum the Taylor tail from degree $m+1$
using Cauchy estimates on a fixed smaller polydisk.
Here $m K/P$ tends to infinity. The normalization
changes the logarithm of a nonzero norm by at
most $O(m)$.

#pagebreak()
= Bounds along the annulus

Keep the closed annulus in $t$ given by
$
        0.98 K <= -6 log abs(t) <= 5.22 K .                  quad (16)
$
Both $abs(r)^2$ and $abs(s)^2$ are between
$e^(-5.22 K)$ and $e^(-0.98 K)$. Uniformly
on (16) the curve lies within $e^(-0.15 K)$
of $Y_*$ for large $n$, since $abs(t)<=e^(-0.98 K/6)$.
Its derivative in the order $(U,X,V)$ satisfies
$
              (1,x',v')=(1,0,1/4)+O(e^(-0.1 K)) .
$
Indeed $x'=3(t^5+c^2 t^(-7))$ and
$6.2-7 dot 0.87=0.11$. Also
$v'=(6 t^5-2x x'-v)/(t-a)$.
The use of $t^3$ in (3) keeps this direction
uniform up to both ends.

On transverse disks in $X,V$ of radius $e^(-10K)$
at fixed $U=t-a$, the roots continue from (3)
by the small relative changes of their squares.
The comparison potential and its derivatives
through order three there are bounded by $e^(C K)$.
Along the curve, relative to the polynomial $W$,
the Hessian in $X,V$ changes by at most
$e^(-D_0+C K)$, including both pole terms and
the polynomial correction. By (5), the inverse
of this transverse Hessian of (14) on (3)
has norm at most $e^(C K)$.

#pagebreak()
= The polar rows

Write $M(Y)$ for the linear map from the
potential derivative triple in order $(U,X,V)$
to $H$ by (1), so it includes the fixed invertible
change to the negative Cartesian gradient. It is
injective and its extreme singular values are
bounded above and away from zero uniformly near
$Y_*$. This uses $p_1 in B$ and the nonvanishing
of the first squared distance there.

On (3) the derivative of the comparison field
in $X,V$ is
$
             M(Y) N(t) cal(V)_((X,V),(X,V)), \
             N(t)=mat(-x',-v';1,0;0,1).
$
Indeed the gradient vanishes there and its
derivative kills $(1,x',v')$ by stationarity.
Use symmetry of the full Hessian. Let $N_*$ use
the limiting values in $N(t)$ and let $b$ have
rows $b_1,b_2$.

Except with probability at most $e^(-c_0 K)$,
$
        sigma_"min" (b M(Y_*) N_*) >= e^(-K/100) .            quad (17)
$
To see this, restrict the two rows to an
orthonormal basis of the fixed two-plane.
With probability at least $1-C e^(-K/200)$
the norm of the first restriction and the
distance of the second restriction from the
span of the first are both at least $e^(-K/400)$.
Use a fixed unit coordinate for the first test
and a conditional unit coordinate for the second.
The squared modulus of one complex coordinate
on the unit sphere in $CC^6$ has bounded density.

#pagebreak()
= An actual graph over the annulus

The two estimates for the restrictions give a
determinant lower bound $e^(-K/200)$. The
uniform singular value bounds on $M(Y_*) N_*$
and the bounded row norms give (17). The
variation estimate on (16) now gives the same
lower bound up to a factor two for $b M(Y) N(t)$
along (3).

Work with the rows applied to the field *before*
division by $Q_0$, which gives the same two
equations. By (15) and the bounds just proved,
at the comparison curve these equations have
residual at most $e^(-m K/11)$ and transverse
derivative invertible with inverse norm at most
$e^(C K)$. Their second derivatives on the
transverse disks are bounded by $e^(C K)$.
For each $t$ on (16) there is a unique solution
in the closed transverse ball of radius
$
                             e^(-m K/20) .
$
Indeed subtract the equations multiplied by
the inverse derivative at the center from the
variable. This map moves the center by less
than one quarter the radius and has derivative
norm less than $1/2$ in the ball.

Consequently the solution is holomorphic in
$t$ on a neighborhood of the closed annulus,
by invertibility and uniqueness. All roots
are the continuations just specified. This
gives an embedded graph in the smooth locus
of the actual polar curve since $t=U+a$.
Along it, even the full field after normalization
satisfies
$
             norm(H)<=e^(-m K/20+C K)<=e^(-2P) .             quad (18)
$
Use (15), stationarity of (14) on (3), and
the derivative bounds to compare the fields.

#pagebreak()
= The two exits

On the new graph the changes in $R_i^2$ and
$R_j^2$ from $t^6$ and $c^2/t^6$ have relative
size $O(e^(-m K/20+C K))$. The first squared
distance differs from $Q(p_1)$ by $O(e^(-0.15K))$.
On the smaller annulus
$
               0.99K <= -6 log abs(t) <= 5.21 K
$
these error estimates hold also after applying
$t partial_t$ to the holomorphic errors, by
Cauchy on disks of radius $abs(t)/4$. Thus
$
 d_i &= -6 log abs(t)+log abs(Q(p_1))+o(1), \
 d_j &= 6.2 K+6 log abs(t)+log abs(Q(p_1))+o(1),
$
with radial derivatives in $log abs(t)$ given
by $-6+o(1)$ and $6+o(1)$, respectively.

Each wall $d_i=K$ or $d_j=K$ is therefore a
smooth radial graph on the smaller annulus,
one at each end up to the indicated margins.
Between them is an open annulus satisfying (2),
with a smooth closed curve on which $d_i=2K$
and $d_j>=4K$.
It is a full component in (2). Indeed it is
open there by the local polar graph and closed
there by compactness of its closure and the
location of its boundary on the two excluded
walls. This proves the theorem.

The estimates are specific to the displayed
precision. The construction does not rule out
a different exit estimate at much smaller field
levels or with additional restrictions on how
the starting point is reached.
