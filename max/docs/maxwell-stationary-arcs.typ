#set document(title: "Stationary arcs and two free strengths in a reflected Coulomb array")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let os = link("maxwell-one-strength.typ")[one free strength]
#let pp = link("maxwell-pair-profiles.typ")[contact profiles]
#let pl = link("maxwell-paired-levels.typ")[paired levels]
#let dd = math.dif

= Two odd strengths and all even components

Put signed charges at $(T,T^2,0)$ for
$T=plus.minus a_l$, $0<a_1<...<a_m<=1$, $n=2m$. Write
$
  q_(l,plus.minus)=plus.minus b_l+d_l, quad
     abs(b_l)<=1, quad 0<max_l abs(d_l)<=1 .
$
Fix all sites and all odd strengths $b_l$ except
$b_1,b_2$. We give an estimate applying to *every
choice of the even strengths* $d_l$ at once. We
exclude a small set in the $(b_1,b_2)$ plane,
independently of the even strengths. The geometric
and size assumptions are on page two.

In particular outside short intervals for $b_2$,
and then short intervals for $b_1$ depending on
$b_2$, we bound the maximum over the entire even
box subject to the size assumptions. This removes
the small amplitude requirement of the first result
of #os with one additional odd strength free.
The two levels here are the two smallest. They
serve a particular purpose in the proof.

The count includes the complex local multiplicities
of all off-plane equilibria on the positive lifts.
The case $d=0$ is excluded since it permits curves
of equilibria. We give a paper estimate. The
maximum including the exceptional odd strengths
remains open.

#pagebreak()
= The bound

Fix $A,B,J>=1$ and take $n$ sufficiently large.
Use the geometry of #pp. All signed node gaps
are at least $n^(-A)$. If every quartet of distinct
nodes whose sum has modulus at most $n^(-B)$ uses
two complete levels, set $delta=1$. Otherwise, on
each such quartet $I$ not using two complete levels
require
$
   min_(epsilon in {plus.minus 1}^I)
       abs(sum_(T in I) epsilon_T sqrt(1-T^2))>=delta, \
                  C h log n<=delta<=1 ,
$
where $h$ is the maximum gap of the ordered
$arccos T$, including $0,pi$, and $C$ is sufficiently
large in terms of $A,B,J$. Require
$
                n^(-A)<=abs(q_(l,plus.minus))<=2 .           quad (1)
$

*Theorem.* There is a set $E subset [-1,1]^2$
of area at most $exp(-n^J)$ such that for
$(b_1,b_2)$ outside $E$ all the indicated lifts
are complex isolated and the count is at most
$
                      n^(O_(A,B,J)(1/delta)).                quad (2)
$
The set can be taken semialgebraic with polynomially
many tests of polynomial degree. It is independent
of $d$. Only polynomially many intervals of total
length at most $exp(-n^J)$ need be excluded for
$b_2$, and then the same holds for $b_1$ with
$b_2$ fixed. The powers in all polynomial costs
depend only on $A,B,J$.

One can use intervals open or closed by an arbitrarily
small increase in length, taking a larger exponent
in the proof first. We will in fact cover all bad
pairs by very thin neighborhoods of semialgebraic
sets of dimension at most one.

#pagebreak()
= Structure of the proof

An agreeing contact is supported on a pair of
levels $i,j$ away from $1,2$. At very small amplitude
we use the matrix of #os. For larger amplitudes we
normalize the four active roots. This leaves one
real parameter, a displacement $beta$, outside the
exterior levels.

The exterior even strengths have two sequences
of moments on the levels. We recover them in
increasing order from a single stationary value.
The key step is a factorization using the two
null directions of the active Hessian. It avoids
division by a varying strength in the reconstruction
polynomials. The polynomials use weights three
and five for two coordinates on the free plane.

The moments come from a finite set of nodes. At
high orders they must be linear combinations of
the earlier ones. If the leading forms of these
constraints vanished together we would obtain
a stationary arc for a much smaller potential.
Its derivatives separate into four rational maps.
We use finite monodromy to exclude the needed
relation among their inverse branches, except at
special values of the displacement.

For each ordinary displacement the leading forms
therefore bound the two free coordinates by
separate monic equations, with errors small enough
to pass to exact roots. Projecting over the one
displacement gives at most curves. The special
displacements can instead be fixed up to a small
error, so one equation suffices there.

#pagebreak()
= Bounds and the chart reduction

Use $P$ for changing polynomial bounds and $exp(P)$
for bounds with polynomial logarithm. Powers can
depend on earlier fixed choices. A condition that a
quantity be very small will use $exp(-n^L)$ with $L$
sufficiently large after the indicated costs. We give
the order of the choices at the end.

Put $sigma=max_l abs(d_l)$ and $D_l=d_l/sigma$.
Use the chart reduction on pages three through six
of #os, omitting *both* levels $1,2$ by pages seven
through ten of #pl. The multiplier for two levels
uses the product there and costs just a fixed power.
Use the original strength disks with one common
scale per level and independent changes of size
$sigma$ times the disk radius.

Here are the precise local tasks. Ignore contacts
with $max(abs(d_i),abs(d_j))>=n^(-K_0)$ by the
first exclusion on page three of #os. The fixed
$K_0$ can be as large as needed for the local
estimates before choosing the collar powers. At
the others $abs(b_i),abs(b_j)>=n^(-A)/2$.
Use all three roots
$
     w^3=-frac(a_j b_j,a_i b_i), quad c=w^2, quad 2<i<j<=m.
$
Write $u_l=a_l^2$, $L(y)=(y-u_i)(y-u_j)$, and take
one square root $s_l^2=L(u_l)$ at each exterior
label $l!=i,j$. Only polynomially many sign choices
are needed, on the list given by the forest argument
on page five there. The two omitted levels change
the threshold for the ordinary cycle by a polynomial
factor. The list is independent of $b_1,b_2,d$.

#pagebreak()
= The scalar task

As in #os let $R(y)$ be monic quadratic and take
squared distances $R(u_l) minus.plus 2a_l X$. Use
$
   R(u_i)=t^2, quad R(u_j)=t^2(c+z), quad X=t^2 x .
$
The active roots are $t$ times the roots near
$1,w$ respectively. The exterior roots are near
$s_l$ for both signs. Put
$
           p=t sum_(l,plus.minus)
              frac(plus.minus b_l+d_l,sqrt(R(u_l) minus.plus 2a_l X)).
$
The small solution of $p_x=p_z=0$ is unique on a
fixed inverse polynomial disk by the invertible
Hessian on page four of #os. Denote its critical
value by $p_*$. At the central strengths in every
listed chart we need
$
          sup abs(frac(t p'_(*)(t)-p_(*)(t),sigma))
                                               >=exp(-P) .    quad (3)
$
The disk here is the fixed inner disk used on
pages four to six there.

The upper bound $P$ on a larger disk over all input
parameters follows by the amplitude integration
there. Thus (3) proves isolation and (2) by the
corrected mean and largest minor argument exactly
as on those pages. We need no simultaneous choice
of charts or modified data for different central
inputs in that argument. We do need the same list
and bounds for all the exclusions below.

The remaining calculations take place at central
strengths. Put
$
             H_0=2 sum_(l!=i,j) frac(a_l b_l,s_l^3).
$

#pagebreak()
= Two preliminary exclusions

First take $sigma<=exp(-n^C)$ with $C$ sufficiently
large for pages seven through twelve of #os using
$b_1$ as the auxiliary coefficient. We recall why
the deletions can be made near polynomially many
curves. The Taylor matrix there has entries polynomial
in $b_1,b_2$ of polynomial degree, since both occur
only in the exterior sum of (4) there. On real
inputs use the determinant of its Hermitian Gram
matrix. For each $b_2$ in the box this is a real
polynomial in $b_1$ with some coefficient of modulus
at least $exp(-P)$. Indeed at the large real
evaluation on page twelve there the least singular
value has this bound uniformly over $b_2$. Both the
degree and the logarithm of the evaluation point
are polynomial.

Delete small neighborhoods of the real projections
of the complex roots in $b_1$, keeping $b_2$ fixed
in taking the roots. They make a semialgebraic set
of dimension at most one before thickening, by
finiteness of every fiber. By the root estimate on
page six there, at distance at least $exp(-n^M)$
we get the required determinant bound for any
fixed $M$, increasing powers in $P$ and then $C$.
This proves (3) in that range.

Also delete the region
$
                        abs(H_0)<exp(-n^I)                    quad (4)
$
for a sufficiently large fixed $I$. It lies near
a line since the coefficient of $b_1$ has modulus
at least $1/P$. By page thirteen there, (3) follows
when $abs(D_i),abs(D_j)<=exp(-n^L)$ with $L$ large
after $I$. Indeed the constant exterior odd
coefficient suffices for the comparison at two
zero active components.

#pagebreak()
= The active point at the remaining amplitudes

Henceforth
$
    sigma>=exp(-n^C), quad
          max(abs(D_i),abs(D_j))>=exp(-n^L) .
$
Suppose the supremum in (3) is below
$epsilon=exp(-n^N)$ with $N$ chosen last. Thus
through any prescribed polynomial order every
Taylor coefficient of $p_*$ except degree one
has modulus at most $exp(P) epsilon$ by Cauchy's
estimate. No loss in the proof depends on $N$.

Write $(x_0,z_0)$ for the stationary point at
$t=0$, $r=a_j/a_i$, and set
$
                  beta=2a_i x_0, quad s=frac(c+z_0,r).
$
Use pages fourteen and fifteen of #os. In particular
$w$ is real, so $x_0,z_0$ are real by uniqueness,
and $abs(beta)>=exp(-P)$. Also $s$ and its reciprocal
are positive and at most $P$. By taking $K_0$ large
the moduli of $beta,z_0$ are below any required
fixed inverse power. Here the required powers are
specified by the initial margins and the polynomial
order used below, independently of the collar scales.

For clarity the active inverse cube comparison
there uses $e_l=d_l/b_l$ at $i,j$. The ratios
of $1 plus.minus e_l$ to the cubes of the corresponding
roots after removal of $t$ equal a common $M_l$
up to $O(P epsilon)$ within each pair. We have
$M_j=M_i/w^3$, $M_i$ close to one. These facts
follow by the two transverse equations and the
constant coefficient of $p_*$. They use no prior
choice of the direction $D$.

#pagebreak()
= Exact normalization on a real curve

Set
$
        f(y,beta)=((y-beta)^(3/2)+(y+beta)^(3/2))/2 .
$
The comparisons give
$
 M_i=1/f(1,beta)+O(P epsilon), quad
          f(s,beta)= (c/r)^(3/2) f(1,beta)+O(P epsilon).
$
Indeed add the two expressions for $1 plus.minus e_l$
at each level, using the sign of $w$ at the second.
Move $s$ by $O(P epsilon)$ to impose exactly
$
                f(s,beta)= (c/r)^(3/2) f(1,beta) .            quad (5)
$
The derivative in $s$ is positive and at least
$1/P$. Thus $s$ is a single function of the
small real $beta$.

Use the new chart coordinates
$
        x=frac(beta+u,2a_i), quad c+z=r(s+v).
$
Divide $p$ by $C_*=b_i/f(1,beta)$. Its active
part can now be replaced by the exact function
$
  p_(0)(u,v)=sum_(l=1)^4 epsilon_l frac(R_l^(3/2),sqrt(R_l+Y_l)), \
  (epsilon_l)=(1,-1,-1,1), \
  (R_l)=(1-beta,1+beta,s-beta,s+beta), \
  (Y_l)=(-u,u,v-u,v+u).                                     quad (6)
$
Here $l$ in the four-tuples numbers the active
charges only. The roots are positive at zero.
The replacement uses the preceding inverse cube
comparison and costs $O(P epsilon)$ on the chart
disks. The exact function has value and gradient
zero at the origin. By contraction the stationary
value after the changes still has all tested
coefficients bounded by $exp(P) epsilon$.


#pagebreak()
= Exterior coefficients

Put $Delta=u_j-u_i$, $alpha=(y-u_i)/Delta$, and
write $W=beta+u$. The two exterior squares at
$y=u_l$ are $L(y)(1+t^2 d_(plus.minus)(y))$ with
$
  d_(plus.minus)(y)=frac(1-alpha+r alpha (s+v) minus.plus sqrt(y/u_i) W,
                                                    L(y)).
$
These slopes are distinct notation from the even
strengths $d_l$. Use the two rational functions
$
     S_k=frac(d_+^k+d_-^k,2), quad
     T_k=frac(d_+^k-d_-^k,2 sqrt(y/u_i))
$
and functionals on the exterior levels
$
    cal(D)(g)=sum_(l!=i,j) frac(2d_l,C_* s_l)g(u_l), \
    cal(B)(g)=sum_(l!=i,j) frac(2a_l b_l,a_i C_* s_l)g(u_l) .
$
Dropping the linear term in $t$, which is constant
in $u,v$, the normalized potential becomes
$
    p_0+t^3 E(t^2,u,v), quad
     E(T,u,v)=sum_(k>=1) E_k T^(k-1), \
     E_k= c_k (cal(D)(S_k)+cal(B)(T_k)), quad
                  c_k=binom(-1/2,k).                         quad (7)
$
The dependence on $sqrt(y)$ disappears in both
$S_k,T_k$. They have no poles except at $u_i,u_j$,
of order at most $k$, and vanish at infinity.
Thus we need just two sequences of moments for
the unknown exterior even strengths.

#pagebreak()
= The two new moments at each order

Define for $k>=1$
$
  M_(k,i)=c_k (-Delta)^(-k) cal(D)((y-u_i)^(-k)), \
  M_(k,j)=c_k (r/Delta)^k cal(D)((y-u_j)^(-k)).
$
Let $m_(k)(a,b)=((a-b)^k+(a+b)^k)/2$.
The even contribution in (7) is
$
      M_(k,i) m_(k)(1,W)+M_(k,j) m_(k)(s+v,W)                quad (8)
$
plus a linear combination of moments at lower
orders with coefficients polynomial in $u,v$.
Indeed the two highest partial fractions in $S_k$
are obtained by clearing the denominator and
evaluating at each active level. At $u_j$ the
two numerator values are $r(s+v minus.plus W)$.

Through any polynomial number of orders all
coefficients in this calculation, and the actual
moments, are bounded by $exp(P)$. For example
expand the partial fractions on circles of fixed
inverse polynomial radii about the two levels and
use Cauchy estimates. The costs include inversion
of $c_k$, whose modulus is at least $2^(-k)$.

The recovery will use both moments even when the
number reconstructed exceeds the number of
exterior levels. Take
$
                 K=10(2m+6)^3 .
$
We will reconstruct through $k=K$. A finite set
of nodes must satisfy additional relations already
at $k>m$.

#pagebreak()
= Coordinates on the free plane

Write the odd contributions at $k=1,2$ as
$
     H W, quad W (J_1+J_(2)(s+v)),
$
where
$
  H=-c_1 cal(B)(1/L), quad
  J_1=-2 c_2 cal(B)((1-alpha)/L^2), \
  J_2=-2 c_2 r cal(B)(alpha/L^2).
$
In particular $H=H_0/(2a_i C_*)$ has modulus at
least $exp(-P)$ by (4) outside the deletion.
Take $H,J_1$ as affine coordinates in place of
$b_1,b_2$, allowing complex values.

This change and its inverse cost at most $P$.
Indeed the two columns of the first row have
moduli at least $1/P$, and the ratios in the
second row use
$
  frac(1-alpha,L)=frac(-1,Delta(y-u_i)), quad
  frac(alpha,L)=frac(1,Delta(y-u_j)).
$
The first function has separated values at the
two free levels. By taking differences we get
$
         J_2=lambda J_1+ "an affine function of " H, \
   lambda=-r frac((u_1-u_i)(u_2-u_i),(u_1-u_j)(u_2-u_j)) .
$
Here $lambda<0$ and $abs(lambda)<r^(-3)$ because
both free levels are below $u_i$. In particular
$abs(lambda),1-abs(lambda)>=1/P$.

Give $H$ weight three and $J_1$ weight five.
All odd contributions at $k>=3$ are affine in
these variables, of weight strictly below $2k+1$.

#pagebreak()
= Factoring the even stationary value

Temporarily use independent variables $q,T$ in
$
                     p_(0)(y)+q E(T,y), quad y=(u,v).
$
Here $y$ is a transverse vector, unrelated to the
level argument on page nine. Write $Phi(q,T)$
for the small stationary value, $A$ for the Hessian
of $p_0$ at zero and $g(T)=nabla_y E(T,0)$.
The matrix $A$ and its inverse cost at most $P$
by (6) and the smallness of $beta$. We claim
$
 frac(Phi(q,T)+Phi(-q,T),2q^2)
             =g^top B(q^2,T)g, quad B(0,T)=B_0=-A^(-1)/2    quad (9)
$
with symmetric analytic $B$.

Indeed the stationary displacement is $q D g$ for
an analytic matrix $D$ starting with $-A^(-1)$.
To see this, subtract the gradient at zero in
the stationary equation, writing the difference
by the integrated Hessian on the displacement
segment. Invert that matrix and take its negative.
Substitute in the value using the same second
order Taylor formula. The remainder after
$q E(T,0)$ is quadratic in $q g$. Its constant
matrix at $q=0$ is $-A^(-1)/2$. Taking the even
part proves (9).

Use the square root near identity
$
       P_*= (I+B_0^(-1)(B-B_0))^(1/2).
$
It is self-adjoint for the bilinear form $B_0$
by the power series, and $B=P_*^top B_0 P_*$.
Thus (9) factors using the two directions
$a=(U,V)$ satisfying $a^top A a=0$.

#pagebreak()
= Choosing one direction

Scale each direction by making a largest component
one. At $beta=0$ the directions are the two axes.
For small $beta$ they are real and separated.
The form $g^top B_0 g$ is a nonzero scalar times
the product of the two forms $a^top g$. Indeed
$A a$ spans their respective kernels and is null
for the inverse form. The scalar and its inverse
cost at most $P$.

Put $q=t^3$, $T=t^2$. We use the two series
$
  O_(*)(T)=frac(Phi(q,T)-Phi(-q,T),2q), quad
  Z_(a)(T)=a^top P_(*)(T^3,T)g(T) .                             quad (10)
$
Both use only even powers of $q$. The coefficients
of $O_*$ and of the product of the two $Z_a$ through
order $K-1$ in $T$ have modulus at most
$exp(P) epsilon$ by (9) and the tested Taylor
coefficients on page seven. The orders in $t$
used are at most $2K+4$.

The first component of $g(0)$ is $H$ by (8).
Thus at least one of the factors has constant
coefficient of modulus at least $exp(-P)$, by
the separation of directions. Divide the product
by this factor. We obtain, for the other direction
$a$,
$
   abs([T^l] O_*), abs([T^l] Z_a)<=exp(P) epsilon
                        quad (0<=l<K).                       quad (11)
$
All series used here have coefficients through
the given orders bounded by $exp(P)$ by contraction
and analytic bounds on fixed inverse polynomial
disks. Formal division through $K$ therefore costs
only $exp(P)$, increasing the power. We use division
only on the errors.

#pagebreak()
= The direction and the gradient

The null equation from (6) is
$
  frac(beta (s^2-1),1-beta^2) U^2+2s U V-beta V^2=0 .         quad (12)
$
Indeed the quadratic form before a nonzero scalar
uses the four terms $epsilon_l Y_l^2/R_l$.
There are two possibilities for the chosen $a$.

+ $V=1$ and $abs(U)<=P abs(beta)$.
+ $U=1$ and
  $
     V=frac(beta (1-s^2),2s) (1+O(P beta^2)).
  $
  In this case $abs(V)>=exp(-P)$ since
  $Z_(a)(0)=H+V partial_v E_1$ is small by (11)
  and $abs(H)>=exp(-P)$. In particular $s!=1$.

The two estimates follow by solving near each
axis, using $s,1/s<=P$. In the second, (12) gives
$(2s-beta V)V=beta(1-s^2)/(1-beta^2)$, so the
relative estimate works also for $s$ close to one.

At step $k$ of (11), the two new moments in (8)
occur via evaluation at zero and differentiation
along $a$. Thus their matrix has first row
$
                       m_(k)(1,beta), quad m_(k)(s,beta)
$
and second row the derivatives in directions
$(0,U)$ and $(V,U)$ respectively. Indeed the
part of $O_*$ of order zero in $q$ is $E(T,0)$
and $P_(*)(0,T)=I$. All other terms carry a factor
$T^3$ after substitution, so use only earlier
coefficients of $E$.

#pagebreak()
= Invertibility through all tested orders

Divide the determinant of the preceding matrix
by $k m_(k)(1,beta)m_(k)(s,beta)$. The result is
$
       V frac(m_(k-1)(s,beta),m_(k)(s,beta))
                              +U (D_(k)(s)-D_(k)(1)), \
       D_(k)(x)=frac((x+beta)^(k-1)-(x-beta)^(k-1),
                                      2m_(k)(x,beta)).
$
For $k<=K$ we have uniformly
$
 frac(m_(k-1)(s,beta),m_(k)(s,beta))=s^(-1)(1+O(P beta^2)), \
 D_(k)(s)-D_(k)(1)=(k-1)beta (s^(-2)-1)(1+O(P beta^2)).
$
For the difference, expand in $z=beta^2/x^2$.
For $k>=2$ the expression for $D_(k)(x)$ is
$(k-1) beta x^(-2)$ times an analytic function
equal to one at zero, with bounded modulus on
$abs(z)<=1/(100 K^2)$ by the binomial formulas.
Its derivative on a smaller disk costs $P$.
Apply the real mean value theorem in $x^(-2)$.
For $k=1$ the difference vanishes.

In the first case on page fourteen the normalized
determinant is $s^(-1)(1+O(P beta^2))$. In the
second case it is
$
          (k-1/2) beta(s^(-2)-1)(1+O(P beta^2)).
$
Both have modulus at least $exp(-P)$, as do the
two $m_k$ factors. All the polynomial powers
needed for these small-$beta$ estimates depend only
on the initial margins and $K$. This specifies
the required small range on page seven.


#pagebreak()
= Reconstructed polynomials

Use (11) with right sides set to zero to solve
for successive pairs of moments. Denote the
solutions by $M^*_(k,i),M^*_(k,j)$. They are
polynomials in $H,J_1$ of weighted degree at
most $2k+1$. In particular there is no division
by $H$ in this recursion.

Here are details of degree and cost. A coefficient
of $q^l$ in the stationary value uses $l$ copies
of the exterior input $E$, by rescaling $q$.
The coefficient of $q^(2b)$ in $P_*$ uses $2b$
copies. Indeed the stationary displacement has
the same homogeneity in each order. The integrated
Hessian in the proof of (9), its inverse, and the
matrix left after taking out both copies of $q g$
in the Taylor formula have that homogeneity as
well. The square root preserves it.

Thus in either series of (10) a term from $q^(2b)$
after taking the indicated quotient or product
uses $2b+1$ entries $E_(k_l)$ with
$
        sum_l (k_l-1)=k-1-3b
$
at step $k$. Consequently
$sum_l (2k_l+1)=2k+1$. By (8) and page eleven
the assertion follows inductively. In particular
terms involving lower partial fractions in (8)
are strictly below top weight. The same holds
for the odd terms except $H W$ and
$J_1 W (1+lambda (s+v))$.

At the actual input the moments satisfy
$
             abs(M_(k,a)-M^*_(k,a))<=exp(P) epsilon
                       quad (a=i,j, 1<=k<=K).                quad (13)
$
We justify this and record the coefficient costs
next.

#pagebreak()
= Accounting for the algebraic costs

The sum of absolute values of coefficients of
each reconstructed polynomial is at most $exp(P)$.
In the top weight, the only inputs are
$
                     beta,s,U,V,lambda .                     quad (14)
$
There the coefficients are rational functions
of (14) of polynomial degree and integer heights
at most $exp(P)$ after clearing denominators.
Their common denominator can be taken with modulus
at least $exp(-P)$ on the parameter range. The
full coefficients use also the fixed array and
the normalization $C_*$. With those array constants
allowed, their degrees in (14) and $C_*$ and their
denominator costs have the same bounds.

To verify these statements first compute each
step before substituting previous moments. Expand
(6) with coefficients
$epsilon_l c_j R_l^(1-j) Y_l^j$ at degree $j$.
In solving for displacement, terms are obtained
by the inverse Hessian applied to exterior gradients
or to terms at least quadratic in displacement.
In order $l$ of $q$ an expansion tree has $l$
exterior vertices, all other internal vertices
of valence at least two in the direction of the
inputs, hence at most $l-1$ such internal vertices.
The same bounds up to polynomial factors work for
composition in the value, the integrated Hessians,
their inverses by geometric series and the square
root by its binomial series. These operations are
performed in a fixed number of successive expansions.
All orders needed are $O(K)$.

In particular every resulting product uses only
polynomially many factors of polynomial cost in
the logarithm. The number of products is at most
$exp(P)$ by recording each tree, its indices and
orders. The last substitution within the step
uses the fixed partial fractions on page ten and
one two by two inverse from page fifteen.

#pagebreak()
= Substitution across steps

In expanding the solutions for moments across
steps, regard the earlier moments as children
of the current step. The sum of their weights is
at most the current weight by page sixteen and
each child has strictly smaller weight. Thus each
depth has at most $2K+1$ children and the depth
is at most $K$. This keeps the logarithmic cost
and the degrees polynomial. A common denominator
uses at most polynomial powers of the polynomially
many basic denominators. These include integers
from binomial coefficients, active factors in
(6), determinant factors in the two inversions,
and for the full calculation the fixed geometric
denominators. Their lower bounds have all been
verified. This proves the claims on page seventeen.
Allowing the true errors in (11) as extra terms
at each step gives (13) by the same expansion,
since every term in the difference uses an error.

Interpolate on the $m-2$ exterior nodes
$(u_l-u_i)^(-1)$, adding zero and requiring
zero constant. The nodes are bounded by $P$ and
separated by $1/P$, also from zero. Hence each
actual moment $M_(k,a)$ with $k>m$ is a fixed
linear combination of $M_(l,i)$ with $1<=l<=m-2$,
of coefficient cost $exp(P)$ by the product
formula. Apply these same linear relations to
the reconstructed polynomials, subtracting the
combination from $M^*_(k,a)$. This gives polynomials
$G_(k,a)(H,J_1)$ with
$
  abs(G_(k,a))<=exp(P) epsilon quad
                         (m<k<=K, quad a=i,j).               quad (15)
$
Their parts of weight $2k+1$ are exactly the
corresponding parts of the reconstructed moments.
These leading forms, possibly individually zero,
use only (14).

#pagebreak()
= The leading forms

For the next argument let $H,J_1$ be arbitrary
complex numbers, and write $B=J_1$. Suppose that
all the leading forms on page eighteen vanish at
them. Write $M^0_(k,a)$ for the evaluated top
moments. They vanish for $m<k<=K$. The weighted
calculation on page sixteen says that (11) with
zero right sides is satisfied through $K$ steps
for the following potential,
$
 p_(0)(u,v)+t^3 H W+t^5 B W(1+lambda (s+v)) \
 +sum_(k=1)^m t^(2k+1)
       (M^0_(k,i) m_(k)(1,W)+M^0_(k,j) m_(k)(s+v,W)).
$
Indeed retain only the terms of the indicated
weights at every step, using (8) with no lower
partial fractions. Both series in (10) vanish
through order $K-1$. By (9) and the other factor,
the critical value is $O(t^(2K+3))$.

Divide by $t$ and set
$
          Y=t^2, quad Z=t^2 (s+v), quad X=t^2 W, \
          (x_1,x_2,x_3,x_4)=(Y-X,Y+X,Z-X,Z+X).
$
With $P_a$ polynomials of degree at most $m$,
the resulting potential is
$
 cal(V)=sum_(l=1)^4 epsilon_l frac(R_l^(3/2),sqrt(x_l))
                +H X + B X(Y+lambda Z) \
       +P_(i)(x_1)+P_(i)(x_2)+P_(j)(x_3)+P_(j)(x_4).                 quad (16)
$
The polynomials have coefficients $M^0_(k,a)/2$.
The only constraint on the four $x_l$ is
$sum_l epsilon_l x_l=0$.

#pagebreak()
= From the high order to an arc

Write $z_l=sqrt(x_l)$ with leading term
$t sqrt(R_l)$. The derivatives of (16) in $X,Z$
vanish along the transverse graph. Its derivative
in $Y$ is $O(t^(2K))$ by differentiating the
stationary value after division by $t$ and using
$frac(dd Y,dd t)=2t$. Thus four functions
$
        f_(l)(z_l)=frac(R_l^(3/2),z_l^3)+Q_(l)(z_l^2)
$
agree up to $O(t^(2K))$. Here
$
 Q_(1)(x)&=H+B x-2P'_(i)(x), quad Q_(2)(x)=H+B x+2P'_(i)(x), \
 Q_(3)(x)&=-lambda B x+2P'_(j)(x), quad
 Q_(4)(x)=-lambda B x-2P'_(j)(x).                               quad (17)
$
Indeed use $X=(x_2-x_1)/2$ in $H X$ and write
$X Y=(x_2^2-x_1^2)/4$, $X Z=(x_4^2-x_3^2)/4$.
Multiply each unconstrained derivative by
$-2 epsilon_l$.

Keep $z_1$ and solve $f_(l)(z_l)=f_(1)(z_1)$ exactly
on the nearby branches. The corrections are
$O(t^(2K+4))$ by solving in $z_l/t$ after multiplying
by $t^3$. Thus the sum $sum_l epsilon_l z_l^2$
still vanishes to order greater than $2K$.
It must vanish identically. After clearing powers
of $z_l$ the three equations have degrees at most
$2m+6$ and give a curve near zero by finiteness
over $z_1$. Its component has degree at most
$(2m+6)^3$ by Bézout. The order on our branch
of a nonzero quadratic restriction is at most
twice this degree, since $z_1$ is a parameter.


#pagebreak()
= Four inverse branches

We have reached the following situation. Four
rational maps of the form
$
        f(z)=a/z^3+Q(z^2), quad a!=0
$
have selected inverse branches at large $L$ with
$
   f_(l)(z_l)=L, quad x_l=z_l^2, quad
                        x_1-x_2-x_3+x_4=0 .                 quad (18)
$
Here $z_l L^(1/3)$ tends to $sqrt(R_l)$ with the same
local determination of the power of $L$ in all four
expansions. We prove
that (18) with (17) and $beta!=0$ requires either
$H=B=0$ or
$
           H=0, quad
          lambda=-frac(s(1-beta^2),s^2-beta^2) .             quad (19)
$
This part of the argument is exact. All $R_l$ on
page eight are positive real numbers. The coefficients
of the four polynomials may be complex.

Use the finite group of simultaneous continuations
of all inverse branches over the $L$ sphere with
the branch values removed. For each map the action
on its branches is transitive, since its source
sphere minus finitely many points is connected.
A relation among germs persists on continuation.
All representations are over the complex numbers,
and all refer to the simultaneous group, which
surjects onto each separate monodromy group.
We will use decomposition into irreducibles for
a finite group, equivalently the invariant
orthogonal complements obtained by averaging an
inner product.

#pagebreak()
= When some exponent is not divisible by three

Suppose $Q(x)=sum_k p_k x^k$ has degree $d$ with
some nonzero $p_k$ at $k$ not divisible by three.
The degree of $f$ is $M=2d+3$. Its action on the
inverse branches is doubly transitive.

To prove this consider ordered distinct pairs
$z_1,z_2$ with $f(z_1)=f(z_2)$. Write
$r=z_1/z_2$ away from zero and infinity. Dividing
out the diagonal gives
$
 a (1+r+r^2)=r^3 sum_(k>=1) p_k
                   (1+r+...+r^(2k-1)) z_2^(2k+3).
$
As a polynomial equation in $1/z_2$ after clearing
powers, this is Eisenstein at $r=-1$. The leading
coefficient is nonzero there. All others vanish
there, the constant to order exactly one.
There is no component with constant $r$ away
from the omissions. Such an $r$ would have to
be a primitive cube root of unity with $r^(2k)=1$
for all contributing $k$. Thus the ordered pair
curve is irreducible. Over the regular values its
open cover is connected by normalization, proving
the asserted transitivity on ordered pairs.

The permutation space on $M$ letters has just two
independent commuting matrices since entries are
constant on orbits of ordered pairs including the
diagonal. Hence the complement of the constants
is irreducible. Its image in the germs $z^2$ is
nonzero since their values are distinct generically.
Indeed $z$ and $-z$ cannot have the same image at
a finite nonzero $z$. Thus the nonconstant
representation in these germs is the irreducible
of dimension $M-1$, after subtracting the invariant
mean of the branches.

#pagebreak()
= When all exponents are divisible by three

Write $Q(x)=P(x^3)$, $w=z^3$. The equation becomes
$
                 L=a/w+P(w^2), quad x=w^(2/3).
$
If $P$ has degree $d>=1$ the map on $w$ has degree
$M=2d+1$. It acts doubly transitively by the loop
about infinity, which fixes one branch and cycles
the other $M-1$, together with transitivity.

Choose one determination of $w^(2/3)$ per letter.
All conjugates are obtained from these by cube
root factors. Their formal span on $M$ symbols
is a representation by permutations with those
phase factors. It is irreducible. To see this,
for two distinct letters put $r=w_1/w_2$ on the
connected ordered pair curve. If $P(x)=sum p_k x^k$,
$
            a=r sum_(k>=1) p_k (1+r+...+r^(2k-1))
                                                 w_2^(2k+1).
$
The same Eisenstein argument at $-1$ gives degree
$M$ over $r$ and total ramification over $-1$.
Indeed in $1/w_2$ the only root there is zero
with multiplicity $M$, and the derivative in $r$
of the constant coefficient is nonzero. The ratio
$r$ cannot have a meromorphic cube root on the
compact normalization. Otherwise the map to $r$
would factor through cubing, and there would be
at least three points above $-1$ by surjectivity.

Consequently a loop fixing both letters gives
different phase factors on them. Otherwise
$r^(2/3)$ would be single-valued off finitely
many points, hence meromorphic by algebraicity,
also giving a cube root. This argument works
after all the extra finite omissions in the
simultaneous group.

#pagebreak()
= Irreducible contributions and finite branch values

In the preceding representation each off-diagonal
entry of a commuting matrix vanishes by the loop
fixing that pair. The diagonal entries are equal
by transitivity. This proves irreducibility and
the image in actual germs is nonzero. It has odd
dimension $M$. If $P$ is constant instead, the
single germ up to phases is a nonzero multiple of
$(L-P)^(-2/3)$, giving a nontrivial representation
of dimension one. These cases are distinct from
the even dimensions on page twenty-two.

For the nontrivial irreducible contributed by each
map, attach to a finite $L$ the codimension of
the space fixed by a small loop there. This number
is the same for isomorphic representations of the
simultaneous group. For the map on page twenty-two
it is the total ramification at that value, since
it is the number of letters minus the number of
cycles. Removing the invariant mean makes no
difference. For the map on $w$ of positive $d$
the same assertion holds for its ramification.
At any finite value every preimage $w$ is nonzero
and finite, so each cycle has phase product one
by choosing local roots. For the one-dimensional
case put the resulting mass one at the constant
$P$.

In every case this gives positive total mass. Use
its weighted mean of the finite values and denote
it by $mu(Q)$. We show that it is independent of
$a$ and satisfies
$
                 mu(C-Q)=C-mu(Q)                             quad (20)
$
for any constant $C$.

#pagebreak()
= A mean of critical values

For a nonconstant polynomial $P$ of degree $d$,
both computations concern a map
$
                   z mapsto a/z^b+P(z^2)
$
with $b=3$ or $1$. Its finite critical points
with multiplicities are the roots of
$
                   2 z^(b+2) P'(z^2)-b a=0 .
$
There are $2d+b$ such roots, all nonzero.
The sums of their inverse powers through order
$b$ vanish by Newton's identities for the reciprocal
polynomial. The sums of their positive powers
through order $2d$ are independent of $a$, as it
occurs only in the constant term. Thus the sum
of the critical values is independent of $a$.
Replacing $a$ by $-a$ as well as $P$ by $C-P$
gives (20). The constant case is immediate.

For (17) it follows that
$
        mu(Q_1)+mu(Q_2)=2H, quad mu(Q_3)+mu(Q_4)=0
$
*when $B=0$*. For a nonzero $B$ we will use a
different argument. The linear terms common to
the signed maps in a pair need not disappear from
this mean.

In a relation (18), group the four nontrivial
contributions according to isomorphism type.
No group is a singleton, since each germ has a
nonzero nontrivial component. If there are two
groups of two, the two signed terms in each group
must sum to a rational function of $L$. This
follows by projecting to the nontrivial constituents.
That sum is actually zero. The invariant part is
zero on pages twenty-three and twenty-four, and
on page twenty-two it has no finite poles, since
all inverse values there stay finite. The rational
sum tends to zero at infinity on the small
branches.

#pagebreak()
= The two possible groupings

Two signed terms in (18) can cancel only when
their leading coefficients have equal magnitudes
and their signs in (18) are opposite. Since
$beta!=0$, cancellation within the first pair or
within the second is impossible. Hence two groups
of two would give $x_1=x_3$, $x_2=x_4$ and $s=1$.
For these equalities each pair of inverse $z_l$
also agrees on the branches with the same leading
term. Thus $Q_1=Q_3$ and $Q_2=Q_4$. By (17)
$
                       H=0, quad B(1+lambda)=0 .
$
This is already enough since $abs(lambda)<1$.

Suppose then that all four nontrivial contributions
are isomorphic. For $B=0$ the common mean of
page twenty-five gives $H=0$. For $B!=0$ at least
one map has a nonzero linear term in $Q$. Hence
all four are in the case of page twenty-two by
parity of dimension. Their letters have the same
cardinality $M$. We need the following fact.

*Incidence lemma.* Suppose two doubly transitive
actions on $M>=5$ letters, $M$ odd, of the same
finite group have isomorphic complements to the
constants. Suppose also that a single group element
acts on each by cycles of lengths $3,M-3$.
Then there is an equivariant bijection of the two
sets of letters.

Here the loop about infinity has precisely that
cycle description since the two poles have those
orders. We include the proof of the lemma to
handle possible inequivalent actions with the
same character.

#pagebreak()
= Two transitive actions

The action on the product of the letter sets has
exactly two orbits. Indeed the intertwining space
of the permutation representations has dimension
two by the hypothesis and irreducibility of their
complements. Its matrices are precisely those
constant on the orbits.

Use the smaller orbit as a zero-one incidence
matrix. Its row and column sums are a common
$k$ with $1<=k<=M/2$. Every two distinct rows
meet in the same number $l=k(k-1)/(M-1)$ of
ones, by double transitivity and counting. Thus
each row differs from another by exactly
$
               D=k-l=frac(k(M-k),M-1)
$
ones in the first but not the second. If $D=1$,
then $k=1$ giving the desired bijection.

Look at the three rows of the short cycle. On
the $M-3$ long columns, each is periodic with
period three in cyclic order. If these three rows
agree there, the equal sums on the other three
columns give $D<=1$. Otherwise $M-3$ is divisible
by three and this block contains translates of
a nonconstant binary pattern of length three.
Hence
$
       frac(M-3,3)<=D<=frac(M+1,4),
$
where the last bound uses odd $M$. Thus $M<=15$.
The only possibilities divisible by three are
$9,15$. At $M=9$ integrality of $l$ forces $k=1$.
At $M=15$ we need $k=7$, $l=3$, $D=4$.

#pagebreak()
= The case of fifteen letters

Each short row then has four ones among the long
columns and all three short entries are one.
Each long column meets one short row, and each
long row meets one short column by invariance
and counting. The remaining twelve by twelve
block is circulant, given by a subset $E$ of
the cyclic group of order twelve of size six.
Intersections of $E$ with its translates have
size two for nonzero shifts divisible by three,
and three for all other nonzero shifts. Indeed
the two long rows have their one short entry
in common exactly for shifts divisible by three.

Each residue class modulo three contains two
members of $E$, since a long row meets every
short row in three entries including one short
column. Use the coordinates modulo three and
modulo four. In each of the three classes the
chosen pair in the four-cycle is adjacent or
opposite. A unit shift in the four-cycle alone
gives total intersection two, so exactly two
classes use adjacent pairs.

Now shift by one class modulo three and by an
arbitrary amount modulo four. The two comparisons
of an adjacent pair with an opposite pair give
one each. The remaining comparison of adjacent
pairs cannot give one for every shift, since
some translation makes the two pairs identical.
This contradicts the required total three and
proves the incidence lemma.

#pagebreak()
= Returning from the bijections

An equivariant bijection of inverse branches gives
an isomorphism of the two source spheres over $L$.
Indeed it identifies the unbranched covers by
continuation of local inverses and extends over
every omitted value by the local power maps.
The resulting fractional linear map fixes zero
and infinity since the two pole orders $3,M-3$
are distinct. Hence it scales $z$ by a constant.

After identifying all four actions with the first,
each selected $x_l$ is a nonzero constant times
one of the $M$ inverse square values of the first
map. In a linear relation among those values the
coefficient vector must be constant, by the
injective image of the complement on page
twenty-two. In (18) at most four letters occur
and $M>=5$. Therefore the coefficient sum at
each used letter vanishes separately.

If the selected letters split into two pairs,
their actual terms cancel in pairs and page
twenty-six applies. Otherwise all four use the
same letter. Comparing their expansions at
infinity, on the branch we have
$
                      x_l=R_l y
$
for one common $y$. Since the square roots have
the same prescribed leading sign, all inverse
cube terms $R_l^(3/2)/z_l^3$ then agree. Consequently
the four polynomials $Q_(l)(R_l y)$ are equal.

For each degree $k>=2$ the coefficients in
$Q_1,Q_2$ are negatives, yet $R_1,R_2$ are positive.
Thus these coefficients vanish. Comparing the
constant terms gives $H=0$. If $D$ is the common
linear coefficient after scaling, we have
$
  D (1/R_1+1/R_2)=2B, quad D (1/R_3+1/R_4)=-2lambda B.
$
Since $B!=0$ these give (19). This completes the
proof of the obstruction to (18).


#pagebreak()
= Quantitative facts in fixed dimension

We spell out the passage from the exact obstruction
to estimates. We use the standard fixed-dimensional
bounds for cylindrical algebraic decomposition.
For polynomially many real polynomials of polynomial
degree in a *fixed* number of real variables, the
following costs are polynomial.

+ Elimination of real quantifiers and a decomposition
  into cells use polynomially many tests and cells
  of polynomial degree. Arbitrary real coefficients
  are allowed for this statement. In particular
  projections do not increase dimension and finite
  fibers over a set of dimension at most one give
  dimension at most one.
+ With integer coefficients of modulus at most
  $exp(P)$ the univariate projection polynomials can
  also be taken with coefficients of modulus at
  most $exp(P)$, increasing the power. Thus a
  continuous positive function specified by such
  data on a nonempty compact set has minimum at
  least $exp(-P)$. Apply projection to the graph
  with the value coordinate retained. A positive
  endpoint is a nonzero root of one of the resulting
  polynomials, to which the elementary reciprocal
  root bound applies.

These costs follow for instance from the usual
projection by coefficients and subresultants,
using truncations for degree drops. Each step raises
the number and degrees by at most fixed powers.
The determinants have polynomial size, hence
polynomial logarithmic coefficient cost, and the
number of projection steps is fixed. Throughout
we use real and imaginary parts for complex
quantities. Rational functions use the same
bounds on domains with their denominators nonzero.

The height requirement in the second fact is
important. We use it on the *universal leading
forms*, never on the given positions or strengths
as coefficients.

#pagebreak()
= Uniform leading bounds

Use compact parameter ranges for (14). We may
impose all the following closed bounds for fixed
sufficiently large powers.

+ $s$ and its positive reciprocal are at most $P$, $lambda<0$, and
  $abs(lambda),1-abs(lambda)>=1/P$.
+ $abs(beta)$ has upper bound a sufficiently small
  inverse polynomial as on page fifteen and lower
  bound $exp(-P)$. In particular $R_l>=1/P$.
+ Use (12), and either $V=1$, $abs(U)<=1$, or
  $U=1$, $exp(-P)<=abs(V)<=1$.

Every required chart is covered. The lower bounds
involving exponentials can always be rounded down
to negative integral powers of two with polynomial
exponents, and the polynomial bounds to rational
ones. In particular these are data of the second
fact on page thirty. All denominators of the
leading forms are nonzero there by page fifteen.
We write $G^0_(k,a)$ for those forms.

Two consequences of pages nineteen through
twenty-nine are needed. First, on the whole range
$
           max_(k,a) abs(G^0_(k,a)(1,0))>=exp(-P).            quad (21)
$
The maximum uses $m<k<=K$, $a=i,j$. Indeed
$H=1,B=0$ was excluded for the common vanishing.
Use the compact minimum on page thirty and the
degree and height estimates on page seventeen.

Second, on imposing also
$
        abs(lambda+frac(s(1-beta^2),s^2-beta^2))>=chi,        quad (22)
$
where $chi$ is a fixed lower bound of type
$exp(-P)$, there is no common nonzero complex
zero of the leading forms in $H,J_1$. We next
quantify the algebraic consequence of this fact.

#pagebreak()
= Reduction to two monic equations

Use $H=x^3$, $J_1=y^5$. Then
$G_(k,a)(x^3,y^5)$ has ordinary degree at most
$2k+1$, with homogeneous part there obtained by
the same substitution into $G^0_(k,a)$. On (22)
these parts have no common projective zero.
Put $d=2K+1$, $D=2d-1$. Take all monomial
multiples of the parts in degree $D$. They span
the binary forms of that degree.

Indeed their multiples already in degree $d$
give a space with no common projective zero.
Choose two relatively prime forms of that degree
by taking any nonzero one and then avoiding its
finitely many roots. Products of these two forms
with degree $d-1$ forms span degree $D$, by
coprimality and dimension. This proves the claim
with the full list of multiples.

Let $A$ be the matrix whose columns are the full
list in degree $D$ in monomial coordinates.
The determinant of $A A^*$ is positive. Its entries
use only the variables (14) and the top coefficients,
so the rational degrees and logarithmic heights
are polynomial by page seventeen and determinant
expansion. Here and below use a common denominator
for all entries, then only polynomial size
determinants. By page thirty the determinant is
bounded below by $exp(-P)$, with powers now allowed
to depend on the choice of $chi$. Thus the right
inverse $A^*(A A^*)^(-1)$ has norm at most $exp(P)$.

Using the full equations (15) instead of the
homogeneous parts, we can therefore replace each
degree $D$ monomial at an actual tested pair by
a combination of lower degrees, with coefficients
at most $exp(P)$ and errors at most $exp(P) epsilon$.
The coordinates $x,y$ here have modulus at most
$P$ by page eleven.

#pagebreak()
= Projecting over the displacement

Take the vector $v$ of all monomials of degree
less than $D$ at $x,y$, including one. The preceding
replacements give square matrices $M_x,M_y$ with
$
    x v=M_x v+O(exp(P) epsilon), quad
    y v=M_y v+O(exp(P) epsilon).
$
They have polynomial size and entries bounded by
$exp(P)$, rational in the parameters and $C_*$
with polynomial degrees, allowing the fixed array
constants. Their dependence on the free pair has
disappeared, since we used the formal variables
$H,J_1$ in each full equation. In particular the
affine part involving the other odd strengths on
page eleven is fixed once the displacement is fixed.

Multiplying by adjugates and using the constant
monomial, we obtain
$
   abs(det(x I-M_x)), abs(det(y I-M_y))<=exp(P) epsilon .
$
Both polynomials are monic of polynomial degree.
Thus $x,y$ are within $exp(-n^M)$ of exact roots
for any required fixed $M$, taking $N$ in $epsilon$
sufficiently large. This follows by factoring and
using the product of distances to roots.

Take all such exact root pairs at each displacement,
return by the power and affine changes on pages
eleven and thirty-two, and take real parts. Their
images in $[-2,2]^2$ form a semialgebraic set of
dimension at most one and polynomial complexity.
Indeed over $beta$ we have (5) with a unique $s$,
the two normalized directions and finitely many
root choices. The normalization $C_*$ uses only
fixed radicals and (5). Eliminating these variables
and the real and imaginary parts of the two roots
costs only polynomially by page thirty. The actual
bad pairs are within the required small neighborhood,
increasing $M$ first to absorb polynomial losses.

#pagebreak()
= The special displacement

It remains to construct the threshold $chi$ and
treat the reverse of (22). Write $s_0=c/r$ and
$u=beta^2$. Equation (5) gives an analytic function
$s=s(u)$ on an inverse polynomial disk, with
$s(0)=s_0$. Indeed
$
    f(s,beta)=s^(3/2)(1+3u/(8s^2)+O(P u^2)),
$
and the derivative in $s$ at zero displacement
has inverse at most $P$. The binomial expansion
and contraction give polynomial bounds also on
the first two $u$ derivatives on smaller disks.

Put $g(u)=s(1-u)/(s^2-u)$. Direct differentiation
gives
$
   s'(0)=s_0 (1-s_0^(-2))/4, quad
    g(0)=1/s_0, quad
    frac(g'(0),g(0))=5/4 (s_0^(-2)-1) .
$
If $abs(lambda+g(u))<chi$ anywhere in the small
range, we have $s_0>=1+1/P$ by the strict
polynomial margin on $1-abs(lambda)$ on page
eleven. Here $chi$ can be taken below a sufficiently
small fixed inverse power. Thus the derivative of
$g$ is negative and bounded away from zero by
$1/P$ on the whole small real interval. This
requires only a fixed inverse polynomial upper
bound for $abs(beta)$ as allowed on page seven.

Consequently the failing displacements of each
sign have diameter at most $P sqrt(chi)$. We can
use a separate representative in the allowed
range for each sign and direction type on page
thirty-one whenever present. Up to this point
no bound for this case uses the reciprocal of
$chi$.

#pagebreak()
= One equation at a fixed displacement

For each representative choose an equation in
(21) with the stated lower bound. Its weight
$2k+1$ is a multiple of three, since its leading
part does not vanish at $(1,0)$. Hence in the full
polynomial in (15), as a polynomial in $H$ at
fixed $J_1$, the leading coefficient is constant
in $J_1$ of modulus at least $exp(-P)$. The same
holds with $b_1$ as variable and $b_2$ fixed, by
the affine substitution on page eleven. Indeed
every term involving $J_1$ has smaller ordinary
degree, and $H$ has slope in $b_1$ of modulus
at least $1/P$.

At an actual bad pair in the corresponding range
the chosen polynomial at the representative has
modulus at most
$
                         exp(P)(epsilon+sqrt(chi)).
$
To see this use (15) and compare the coefficients
and the affine change at the two displacements.
Their differences cost at most $exp(P)$ times
the distance. Equations (5), (12) with the chosen
normalizations give this estimate first for $s,U,V$
by the separated simple branches on the small
range. For the full formulas on pages seventeen
and eighteen use the common denominators bounded
below at both endpoints and subtract rational
functions. This uses only the bounds before (22).

Thus for each fixed $b_2$ the tested $b_1$ is as
near as required to the real projection of a
complex root at that $b_2$, taking $chi$ and then
$epsilon$ sufficiently small. The degree and
leading coefficient bound suffice by factoring.
Again the exact projected set in the bounded box
has dimension at most one with polynomial complexity.
In particular the choice of $chi$ in this case
can precede the compact minimum on page thirty-two.

#pagebreak()
= Sizes of the excluded sets

We summarize the order of choices. Fix an exponent
$M>J+2$ for a covering radius $exp(-n^M)$,
increasing it by fixed amounts in intermediate
estimates. Choose the local range by $K_0$ and
then the collar and disk powers as on pages four
and five. The local requirements on $K_0$ are
only the polynomial orders and geometric bounds
on pages seven, fifteen and thirty-four. The
polynomial list of charts is now fixed. Take
$C,I,L$ on page six sufficiently large for this
radius and the comparisons there.

The lower bounds on page thirty-one are fixed
next. Choose $chi$ a negative power of two of
the required size by page thirty-five. Use this
same $chi$ for page thirty-two, then choose $N$
large for all remaining errors. The powers are
independent of the actual free strengths and
the even components.

Summing over the polynomial list, all exclusions
are covered in the square by radius $exp(-n^M)$
neighborhoods of sets in $[-2,2]^2$ of dimension
at most one with polynomial complexity. These
neighborhoods still have polynomial complexity
by page thirty. Their area is at most
$P exp(-n^M)$. For instance a square mesh of side
comparable to the radius meets the sets in at
most $P$ times the reciprocal radius many squares.
Each vertical or horizontal mesh line has only
polynomially many intersections by the one-variable
degree bounds, choosing the mesh translation to
avoid lines containing an arc. A square with no
boundary intersection but meeting a set must
contain a connected component, and those number
at most $P$. Enlarging the mesh cover by a bounded
number of neighbor layers proves the area bound.

#pagebreak()
= Returning to the physical count

For all but a set of $b_2$ of length at most
$P exp(-n^M/2)$ the horizontal sections of these
neighborhoods have length at most $exp(-n^M/2)$,
by integration. Each such section has polynomially
many intervals. We justify also an interval cover
of polynomial cardinality for the bad $b_2$.

Apply a cylindrical decomposition in the two
coordinates to the neighborhoods. Every section
is a union of at most $P$ intervals and points.
If the total length exceeds $exp(-n^M/2)$, one
interval has length at least $exp(-n^M/2)/P$.
Use the set of $b_2$ admitting any such subinterval
as a larger exclusion. It still has length at most
$P exp(-n^M/2)$ by integration with a larger
polynomial. It is described by a fixed number
of additional real variables using endpoints and
interval containment, hence has only polynomially
many intervals and points by page thirty.
This proves the interval assertions with slack.

Outside the plane exclusions the assumed failure
of (3) is impossible on the list of charts, at any
allowed amplitude. The reduction on page five
therefore proves (2), including isolation and the
multiplicity statement.

In particular for every fixed geometry and all
the other odd strengths as on page one, an excess
over (2) for *some* admissible even vector places
the two odd strengths in the same small plane
set. No countable choice of even directions is
needed. The estimates do not allow a prescribed
point of that plane to be discarded when taking
an unrestricted maximum.


#pagebreak()
= Other choices of the two levels

One may take two fixed free levels $h,g$ and
omit any fixed bounded number of levels containing
them on page four. For each remaining $i,j$ for
which $abs(b_i),abs(b_j)>=n^(-A)/2$, put
$
   lambda=-r frac((u_h-u_i)(u_g-u_i),(u_h-u_j)(u_g-u_j)),
                 quad s_0=c/r
$
using the real cube root $w$ on page four.
For any fixed $D>=1$ it suffices to require
$
           max(abs(1+lambda),abs(1-s_0))>=exp(-n^D).         quad (23)
$
The conclusion of page two holds with these free
levels and powers and mesh constant allowed to
depend also on $D$ and the number of omissions.

The changes through page ten are only in the names
of the free levels and the powers needed for the
omissions, by the same bounded product on page
seven of #pl. The matrix on page six uses $b_h$.
On page eleven the two ratio formulas still give
a polynomially invertible change, now allowing
also imaginary column factors from $s_h,s_g$.
The real number $lambda$ may have either sign,
with modulus and reciprocal at most $P$.

On page twenty-six the case of two cancelling
pairs gives $H=0$ and, if $B!=0$, gives
$s=1$, $lambda=-1$, which still implies (19).
All other parts of the obstruction are unchanged.
Use the enlarged closed range $abs(lambda)<=P$
on page thirty-one. The leading bounds (21) and
the rank assertion under (22) continue to hold
by exactly the same compact minimum, now on that
range. In particular no height assumption is made
on the actual value of $lambda$.

#pagebreak()
= Uniform control of the special interval

For the special displacement write $g(u,s_0)$ for
the function on page thirty-four. If $s_0=1$,
(5) has $s=1$ throughout and $g(u,1)=1$. On the
whole small interval the following hold with
polynomial bounds fixed by the original margins,
$
 abs(g(u,s_0)-1)<=P abs(s_0-1), \
       abs(partial_u g(u,s_0))>=abs(s_0-1)/P .
$
Indeed on a polynomially bounded positive
$s_0$ range with reciprocal bounded by the same
polynomial, enlarged to include one, the implicit
formula on page thirty-four has polynomial
bounds for derivatives through order three.
Use the same contraction with $s_0$ on a small
complex disk about each real center and Cauchy
estimates. This gives the first inequality.
The derivative at $u=0$ has modulus at least
$abs(s_0-1)/P$ by the explicit formula there.
The change of this derivative costs at most
$P u abs(s_0-1)$ by the mixed derivative bound
and constancy at $s_0=1$. This proves the second
after shrinking the inverse polynomial range on
page seven.

Take $chi$ sufficiently small after (23). If
(22) fails anywhere then $abs(s_0-1)>=exp(-P)$
by (23) and the first inequality. Thus the
derivative has constant sign and modulus at least
$exp(-P)$, independently of any further shrinking
of $chi$. The diameter bound for each sign of
$beta$ is now $exp(P) sqrt(chi)$. This is absorbed
on page thirty-five before using page thirty-two.

For instance no extra test is necessary when both
free levels lie among a bounded number of smallest
levels or both among a bounded number of largest
levels. Omit that entire end. The first case uses
page eleven, and in the second $abs(lambda)>r$
directly from the formula on page thirty-eight.
