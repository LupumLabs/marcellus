#set document(title: "Scalar levels at a Coulomb contact with a small active term")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.1pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.88em)
#show heading: set text(fill: rgb("#18494a"))
#let ng = link("maxwell-null-graph.typ")[null graph argument]
#let sl = link("maxwell-scalar-levels.typ")[scalar level argument]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let pj = link("maxwell-pair-jensen.typ")[pair comparison]
#let ii = math.upright("i")
#let grad = math.nabla
#let tr = math.op("tr")
#let av = math.op("Avg")
#let wedge = $∧$

= A scalar equation at one small square

At a small squared distance to a Coulomb
site we give two local estimates for the
field with complex positions and any
choices of the other signs.

+ On the exact cone the exterior field
  modulo the contact column has a lower
  bound. On a ball of radius $exp(-t)$
  its log cost is $O(n t)$ with suitable
  clearances. This includes the vertex.
+ Off the cone, even a very small field
  term at the contact can permit a
  stronger test. We work on a large chart
  with an analytic function of just two
  coordinates. Its log cost for a given
  precision can involve a small multiple
  of the activity loss. This can save
  a factor nearly as large as $n$ compared
  to using the activity to set the radius
  for the #ng.

We use a weighted maximum to control
the relative variation of a small row,
then clear powers of that row in a
product over three local graphs. We
also give the resulting sign estimates
on a fixed chart. The arguments are
on paper.

#pagebreak()
= Data

Take at most $n$ sites in the real unit
ball of three dimensions, $n>=2$. Choose
distinct indices $1,j$ and let $I$ contain
$1$ and omit $j$. Put
$
 b_l=p_l-p_1, quad k_l=norm(b_l)^2, quad
                   y_l=b_l/k_l quad (k_l>0).
$
Take $h>=log(n+2)$ and require
$
 k_l>=e^(-h) quad (l in (I union {j}) without {1}), \
 norm(y_l-y_j)>=e^(-h) quad (l in I without {1}).
$
Use bilinear products and Hermitian norms.
Take complex $abs(q_l)<=abs(q_1)=1$ and
set, for $z in CC^3$,
$
 u=z dot z, quad R=z-y_j, \
 G_l=1-2b_l dot z+k_l u, quad G_j=k_j R dot R, \
 C_l=(z-u b_l,z times b_l), \
 H_I=sum_(l in I) frac(q_l C_l,v_l^3), quad
                   F=H_I wedge C_j .
$
Use $v_l^2=G_l!=0$ for $l in I$ with
$v_1=1$. Write $H=H_I+q_j C_j/v_j^3$
when also using the term at $j$.

Fix a center $z^0$ with
$
   G_j (z^0)=0, quad norm(z^0)<=e^h, \
             abs(G_l (z^0))>=e^(-h) quad(l in I).            quad (1)
$
Fix the roots there arbitrarily. Near
this center continue them by the square
roots of ratios close to one.

#pagebreak()
= A lower bound on the cone

Use absolute constants $C$ which can
increase. Take $t>=C_0 h$ for a sufficiently
large absolute $C_0$. Then the roots on
$I$ are holomorphic on the ball of radius
$10 e^(-t)$ about $z^0$.

*Cone estimate.* On $G_j=0$ within distance
$e^(-t)$ of $z^0$ one has
$
                         sup norm(F)>=exp(-C n t).            quad (2)
$
In fact a short piece of a ruling in that
ball suffices. On this piece $u$ is
nonvanishing, and for either root and
every constant $a_*$,
$
            sup abs(sum_(l in I) frac(q_l,v_l)
                         -frac(a_*,sqrt(u)))>=exp(-C n t).   quad (3)
$
The virtual pole at zero in (3) allows the
unknown critical value. There is no
term or strength hypothesis at $j$ in
this estimate.

A smooth chart will use the following
additional condition after permuting the
spatial coordinates, indexed by $1,2,3$,
$
                   abs(R_1 (z^0))>=e^(-h) .                 quad (4)
$
Use coordinates
$
      x=G_j, quad y=(z_2-z^0_2,z_3-z^0_3), quad z=Z(x,y)
$
on the branch through $z^0$, taking
the first component by
$R_1^2=x/k_j-R_2^2-R_3^2$. The chart
extends to a polydisk of radius $e^(-C h)$
by (4), before the choice of $C_0$.
Here and below use the maximum norm
for polydisks.

#pagebreak()
= A scalar estimate using the term at $j$

In the smooth chart fix a unit complex
row $L$ on $CC^6$ and set
$
  A(x,y)=L H_I, quad J(x,y)=L C_j, quad A_0 (y)=A(0,y).
$
Suppose at the center
$
 abs(J(0,0))>=e^(-h), quad abs(A_0 (0))>=e^(-a), \
        h<=a<=exp(t), quad D=-log abs(q_j)>=5a/2+C t .     quad (5)
$
Use $q_j!=0$. The upper bound on $a$
can also be replaced by $exp(C' t)$ for
fixed $C'$ by adjusting constants. We
give the proof with (5).

*Lifted estimate.* For any integer $r>=1$
there is a holomorphic scalar $P_r (y)$
on a polydisk of radius $e^(-C_2 h)$,
with $C_2$ fixed before $C_0$. It satisfies
$
 sup abs(P_r)<=exp(C r h), \
 sup_(norm(y)_infinity<=e^(-t)) abs(P_r)
                   >=exp(-5 r a-C(n t+a)) .                quad (6)
$
The first supremum uses the whole disk.
For $S>=C h$, $P>=1$, consider
$
    0<abs(x)<=e^(-S), quad norm(H)<=e^(-P), \
                   norm(y)_infinity<=e^(-C_2 h)             quad (7)
$
in this chart. At every such point
$
 abs(P_r (y))<=exp(C r h)
    lr(( e^(-P)+exp(-r min(5S,2D)))) .                      quad (8)
$
Use either sign at $j$. No lower bound
on $abs(A_0 (y))$ is needed at these points.

#pagebreak()
= Sizes and a launch condition

The costs in (6) and (8) leave room
when $min(5S,2D)>5a$ with enough margin
for $C h$ and enough initial precision.
For example if this minimum is at least
$(5+delta)a+C_delta t$ with fixed
$delta>0$ and $a<=n t$, one can obtain
arbitrarily large fixed multiples of
$n t$ in the log ratio of the two bounds
by taking $P$ sufficiently large on
that scale. We will quantify the polynomial
approximation on page twenty-six.

Here is one way to check the row bound.
Suppose at $(x_0,0)$ we have
$
  abs(x_0)<=exp(-a-C h), quad norm(H)<=exp(-a-C h), \
                      norm(q_j C_j/v_j^3)>=2 e^(-a) .       quad (9)
$
Choose $L$ attaining the norm of $C_j$
at $z^0$. On $G_j=0$ we have
$
 z-u b_j=(I_3-2 b_j b_j^t/k_j) R
$
with a real orthogonal matrix, so (4)
gives the required bound for $J$.
At $(x_0,0)$ the row attains at least
nine tenths the norm of the column by
its derivative bound. Thus
$abs(A(x_0,0))>=1.7 e^(-a)$. By the
same derivative estimate for $A$,
$abs(A_0 (0))>=e^(-a)$. All these costs
are at most $exp(C h)$ in the chart,
by the inverse bounds in (1), (4).

If $a$ only bounds the activity loss,
(9) need not give the lower bound on
$D$ in (5). One should check this
separately.

#pagebreak()
= Choosing a short ruling

We first prove (2) and (3). Write $P_0$
for a changing bound $exp(C t)$. Insert
a virtual label $*$ with $y_*=0$,
$k_*=1$, $G_*=u$. For $l in I without {1}$
and for $*$ write $d_l=y_j-y_l$. We have
$e^(-C h)<=norm(d_l)<=e^(C h)$, since
$norm(y_j)>=1/2$ for the virtual label.

Use real orthonormal coordinates in which
$
        abs((d_l)_1-ii (d_l)_2)>=e^(-C h)
$
for every such $l$. A uniform choice of
the third axis suffices with positive
probability. Indeed the excluded relative
sine $n^(-2)$ at each of these real
directions costs $O(n^(-4))$ by spherical
area, and there are at most $n$ directions.

Parametrize null vectors in these
coordinates by
$
           Psi(v,w)=(v^2-w^2,ii(v^2+w^2),2 v w) .
$
Write $R(z^0)=Psi(v_0,w_0)$ with both
parameters bounded by $exp(C h)$.
This follows by taking the two square
roots prescribed by the first two entries
and matching the third entry by the sign,
also at the zero vector. Vary just $w$
on a disk about $w_0$ of radius $e^(-C t)$
small enough that $z=y_j+Psi(v_0,w)$
stays within $e^(-t)/4$ of $z^0$.

#pagebreak()
= Uniform slopes on the ruling

The polynomials in $w$
$
          d_l dot Psi(v_0,w), quad
               norm(d_l)^2+2 d_l dot Psi(v_0,w)
$
are quadratic with leading coefficients
of modulus at least $e^(-C h)$. Pick a
point of the disk avoiding disks about
their zeros of radius the disk radius
divided by $10 n$, by area. Put
$R'=Psi(v_0,w)$ and $z'=y_j+R'$ there.
All these polynomial values have modulus
at least $1/P_0$ by factorization.

On $z=z'+tau R'$ with $abs(tau)<=1/P_0$
for a suitable bound $P_0$, we stay within
the specified ball and have
$
 G_l (z)=G_l (z')(1+alpha_l tau), \
 alpha_l=frac(2 d_l dot R',norm(d_l)^2+2 d_l dot R'), quad
             1/P_0<=abs(alpha_l)<=P_0 .
$
This includes $*$, so the virtual root
extends holomorphically on this disk and
has modulus at least $1/P_0$. Also
$norm(R')>=1/P_0$ by the dot product
bound, so $norm(C_j)>=1/P_0$ there by
the reflection formula on page five.
We have $norm(z)>=1/P_0$ by the bound on
$u$. All roots here and the normalized
ratios can be taken with either initial
sign allowed by the data.

#pagebreak()
= Interpolating the anchor

Let the supremum in (3) on this disk
be $epsilon$. Set $q_*=-a_*$, take
$v_*=sqrt(u)$ and include the anchor
with $alpha_1=0$. Dividing the order $m$
coefficient of the sum by $binom(-1/2,m)$
gives
$
                    sum_l frac(q_l,v_l (z')) alpha_l^m .
$
Use the monomial one at order zero.
For $m<=n$ this costs $epsilon exp(C n t)$
by Cauchy and $abs(binom(-1/2,m))>=4^(-m)$.
The polynomial
$
              product_(l!=1) (1-X/alpha_l)
$
on the same list has degree at most $n$
and coefficient norm at most $exp(C n t)$.
Its moment is precisely $q_1$, of modulus
one. This proves (3) including repeated
slopes and arbitrary other signs.

Now let $epsilon$ bound $norm(F)$ on
the ruling disk. At each point add a
multiple of $C_j$ to $H_I$ to obtain a
vector of norm at most $P_0 epsilon$,
by the lower bound on the column.
We show
$
 abs(dif (sqrt(u) sum_(l in I) frac(q_l,v_l)))
                   <=P_0 epsilon norm(dif z)                 quad (10)
$
on this disk. Integrating (10) gives the
upper bound $P_0 epsilon$ in (3) with
$a_*$ chosen as the central value of
the product in (10). This proves (2)
once we check (10).

#pagebreak()
= The tangential derivative

Write $(a',b',c')$ for the sum of the
coefficients $q_l/v_l^3$ times $(1,b_l,k_l)$,
including the added coefficient at $j$.
Set $V=sum_(l in I) q_l/v_l$. Then
$
 V=a'-2 z dot b'+u c', \
 dif V=(b'-c'z) dot dif z .
$
Indeed the extra coefficient contributes
nothing to either formula because
$G_j=dif G_j=0$ on the surface. No
derivative of the coefficient is taken.
Hence
$
 dif(sqrt(u) V)=(a'-2z dot b') dif sqrt(u)
                              +sqrt(u) b' dot dif z .
$
The vector $(a' z-u b',z times b')$ has
norm at most $P_0 epsilon$. Thus $b'$
is within $P_0 epsilon$ of some $lambda z$
by its cross product with $z$, using
the Hermitian norm on the orthogonal
complement. The first block then puts
$a'$ within $P_0 epsilon$ of $lambda u$.
This multiple of $(u,z)$ cancels in the
display by $z dot dif z=sqrt(u) dif sqrt(u)$.
This proves (10).

In a smooth chart one may apply (2) on
a smaller ball, using $t+C h$ in place
of $t$. There the cone is covered by
$Z(0,y)$ on $norm(y)_infinity<=e^(-t)$
by the square root choice. Thus its
supremum there also satisfies (2),
with an adjusted constant.

#pagebreak()
= The functions in the smooth chart

We turn to (6) and (8). Use (4), (5).
On a polydisk
$
             abs(x), norm(y)_infinity<=2 e^(-C_2 h)
$
we have upper bounds $exp(C h)$ for
$A,J,H_I,F,Z$ and their first two
derivatives, and $abs(J)>=e^(-h)/2$
by taking $C_2$ sufficiently large.
The estimates follow from (1), the
explicit chart and fixed order Cauchy
bounds. We retain the lower bound
$abs(R_1)>=e^(-h)/2$.

The equation $L H=0$ gives
$
          x^3 A(x,y)^2=q_j^2 J(x,y)^2.                      quad (11)
$
At nonzero $x$ satisfying (11) exactly
one sign at $j$ makes the row zero.
On the corresponding graph
$
               H=H_I-frac(A,J) C_j .
$
In particular $norm(H)<=exp(C h) norm(F)$
there. Indeed subtract the orthogonal
projection onto the column first, then
apply the row to eliminate the remaining
column coefficient.

We will use three small roots of (11)
on a subdisk of our test disk in $y$.
There is no assumption that such roots
remain simple over the whole chart,
or that they can be chosen globally.

#pagebreak()
= A place with controlled relative variation

Write $R_0=e^(-t)$, $m=ceil(a+h+1)$.
On $norm(y)_infinity<=R_0$ maximize
$
             abs(A_0 (y)) (1-norm(y)_infinity/R_0)^m .
$
Write $y'$ for a maximizer,
$alpha=abs(A_0 (y'))$. Then $alpha>=e^(-a)$.
The distance to the wall is at least
$c R_0$ by comparison at zero and
$alpha<=e^(C h)$. Here $c>0$ is absolute.
On a polydisk about $y'$ of radius
$c R_0/(4m)$, the supremum of $abs(A_0)$
is at most $2 alpha$, since the wall
distance decreases by at most its initial
value divided by $4m$.

By Cauchy on this polydisk there is a
concentric polydisk of radius $r_0$
with
$
  r_0>=exp(-C t), quad
           abs(frac(A_0 (y),A_0 (y'))-1)<=1/100 .
$
We used $a<=exp(t)$ and may shrink by
an additional fixed factor for
$abs(frac(J(0,y),J(0,y'))-1)<=1/100$ by the
chart bounds. Further fixed fractions
of this disk will all have radii at least
$exp(-C t)$.

In what follows use $P_0=exp(C t)$
again for changing upper bounds. We may
require the constant multiplying $t$ in
the lower bound on $D$ in (5) sufficiently
large after all such fixed powers needed
for the argument.

#pagebreak()
= Three graphs

Put
$
                   eta=(abs(q_j)/alpha)^(2/3).
$
Then
$
                 eta<=e^(-a-C t)<=alpha e^(-C t)             quad (12)
$
with as large a fixed power as needed.
The three cube roots $x_b^0$ of
$frac(q_j^2 J(0,y')^2,A_0 (y')^2)$ have common
modulus between $eta/P_0$ and $P_0 eta$.
On the polydisk of radius $r_0$ the
three roots of (11) near these values
are simple holomorphic functions $x_b (y)$
with
$
                        abs(frac(x_b (y),x_b^0)-1)<=1/10 .
$
Indeed the relative changes of $A,J$
from $(0,y')$ are each at most $1/90$
on the three indicated disks by the
preceding page and (12). On their
boundaries $abs((x/x_b^0)^3-1)>=1/4$.
Use Rouché after dividing by $A^2$.
The implicit functions agree on overlaps
by uniqueness.

Write
$
                 Z(x_b (y),y)=(X(y),z^0_"rest"+y)
$
for any of these graphs. The root at $j$
giving zero row is holomorphic by its
unique choice. There,
$
    alpha/P_0<=abs(q_j/v_j^3)<=P_0 alpha, \
                     eta/P_0<=abs(G_j)<=P_0 eta .
$
The functions $X,frac(x_b (y),eta),H$ have
bounds $P_0$ including derivatives through
any needed fixed order after taking
successive smaller concentric disks.

#pagebreak()
= Following a nearly null graph

For each graph, on the concentric polydisk
of radius $r_0/8$ we claim
$
                   sup norm(H)>=alpha exp(-C n t).          quad (13)
$
We give the details of the adaptation of
the #ng. Assume $norm(H)<=epsilon$ there.
It suffices to work with $epsilon<=alpha/P_0$
for a sufficiently large fixed power.
Write $N=(1,-grad X)$. Differentiating
$G_j=k_j R dot R$ along the graph gives
$
                 norm(N-R/R_1)<=P_0 eta .                  quad (14)
$
Here $dif x_b$ costs at most $P_0 eta$
by the relative control on page twelve.

As on page five of the #ng we can use
a subdisk of radius at least $1/P_0$
where $abs(u)>=1/P_0$. Indeed one half
the gradient of $u$ on the graph is
$
 (y_j)_"rest"-(y_j)_1 R_"rest"/R_1+O(P_0 eta).
$
If the main term has norm $b$, then
$y_j$ lies within $b$ of $(y_j)_1 R/R_1$.
Squaring gives
$
               1/4<=norm(y_j)^2<=P_0 (eta+b)
$
by the bound on $G_j$. Thus the gradient
has an inverse bound. Cauchy gives a point
in the inner half with $abs(u)>=1/P_0$,
and the upper derivative bound keeps
it on a neighborhood. Choose a root
there.

#pagebreak()
= Trace and precision

Use the harmonic function in ambient
variables
$
               U=sum_(l in I union {j}) frac(q_l,v_l)
                                  -frac(a_*,sqrt(u)) .
$
There is a choice $abs(a_*)<=P_0$ with
$norm(grad U)<=P_0 epsilon$ on this
subdisk. Indeed the calculation on page
nine now uses the full field, giving a
bound $P_0 epsilon$ for the ambient
derivative of the product of $sqrt(u)$
with the potential. Integrate along the graph
and use its value at the center as $a_*$.
The size bound uses also
$abs(q_j/v_j)<=P_0 alpha eta$.

Its ambient Hessian $M$ satisfies there
$
 M=frac(3 k_j^2 q_j,v_j^5) R R^t+O(P_0), \
  abs(M_(1 1))>=frac(alpha,P_0 eta), quad tr M=0 .
$
The displayed term dominates by (12).
All remaining terms cost at most $P_0$,
including $-k_j q_j/v_j^3$ times the
identity. Each ambient potential is
harmonic by direct differentiation.

By Cauchy on the restricted gradient,
each column after the first differs
from the first times the negative
corresponding derivative of $X$ by at
most $P_0 epsilon$ on a smaller disk.
Symmetry gives
$
            M=M_(1 1) N N^t+O(P_0 epsilon).
$
Consequently the function $B=N dot N$
satisfies
$
       abs(B)+norm(grad B)<=P_0 epsilon eta/alpha           quad (15)
$
by the trace and one more Cauchy estimate.

#pagebreak()
= Straightening with the relative loss

Use pages eight and nine of the #ng,
with the error in (15). For clarity,
starting at the center of a further
subdisk let $y'_(tau)=-grad X(y_tau)$,
where the prime denotes complex time
derivative. On a time disk of radius
$1/P_0$ the flow exists by contraction
for the integral equation. Along it
$
      y''_(tau)=grad B/2, quad
                    frac(d,d tau) X(y_tau)=1-B .
$
Hence in that disk the path on the graph
is within $P_0 epsilon eta/alpha$ of
its line with direction the initial $N$.
This direction can be made exactly null
by changing a component other than the
first by at most $P_0 epsilon eta/alpha$.
Indeed at least one such component has
modulus at least $1/2$ by (15), so use
the local square root for this component.

Let $z'$ be the initial position, $R'=R(z')$.
Multiply the null direction by $R'_1$ to
give $d$, rescaling time accordingly. By
(14), $norm(d-R')<=P_0 eta$. On a disk
of radius $1/P_0$ on the line $z'+tau d$
we have
$
                           norm(grad U)<=P_0 epsilon.        quad (16)
$
Indeed every point is matched to the graph
with distance at most $P_0 epsilon eta/alpha$.
All squares including $u,G_j$ remain
within one tenth in relative value on the
joining segments for $epsilon<=alpha/P_0$
with a sufficiently large power. The roots
therefore match continuously. The upper
bound on the Hessian there is $P_0 alpha/eta$,
which cancels the larger displacement.

#pagebreak()
= Recovering the small field term

Include $*$ with $q_*=-a_*$ again.
For the terms other than one put
$
 T_l=z'-y_l, quad beta_l=frac(2 T_l dot d,T_l dot T_l),
                 quad c_l=-frac(k_l q_l,v_l (z')^3) .
$
Then $abs(beta_j-1)<=P_0 eta$, all
$abs(beta_l)<=P_0$ and
$abs(beta_l-beta_j)>=1/P_0$ for $l!=j$.
Indeed
$
          beta_l-1=-frac((T_l-d) dot (T_l-d),T_l dot T_l) .
$
For $j$ the numerator costs $P_0 eta^2$.
Otherwise it differs from the real
$norm(y_j-y_l)^2$ by at most $P_0 eta$.

By (16) and the binomial calculation
(12) of the #ng, for any polynomial $p$
of degree at most $2n$ and coefficient
norm at most $exp(C n t)$ we have
$
 norm(sum_l c_l (
    T_l p(beta_l)+2(beta_l T_l-d)p'(beta_l)))
                     <=epsilon exp(C' n t).
$
Indeed divide each Taylor coefficient
of the gradient by $binom(-1/2,m)$,
using linear distance squares on the
null line. Take
$
      p_0=product_(l!=j) ((X-beta_l)/(beta_j-beta_l))^2, \
                 p=p_0 (1-p'_0 (beta_j)(X-beta_j)).
$
This gives $norm(c_j T_j)>=alpha/P_0$
on the left. The norm and degree bounds
hold by the slope estimates. This proves
(13).

#pagebreak()
= A common scalar residual

On each of the three graphs choose a
point in the inner eighth giving (13),
allowing a factor two. At these points
$norm(F)>=alpha exp(-C n t)$ by page ten.
Choose a single unit row $L'$ in the
exterior product space with
$
                  abs(L' F)>=alpha exp(-C n t)
$
at all three points. For instance a
uniform complex unit row achieves a
fixed small fraction of each norm there
with positive probability by the bounded
dimension. Put $f(x,y)=L' F$.

On the polydisk about $y'$ of radius
$r_0/2$ write $f_b (y)=f(x_b (y),y)$.
There exists a point on its distinguished
boundary where
$
             abs(product_b f_b (y))>=exp(-C(n t+a)).          quad (17)
$
Indeed $log abs(f_b)$ is bounded above
by $C h$ and has a lower bound
$-C n t-a$ at one point of the concentric
quarter disk for each $b$. By the Poisson
inequality in each variable its torus
mean is at least $-C(n t+a)$, using
the uniform positive lower bound for
the product Poisson kernel against
the nonnegative deficit from $C h$.
Apply this first to logs cut below at
a negative constant and then use
monotone convergence of the deficits.
Add the means. Here and throughout this
torus $abs(A_0)>=alpha/2$.

The row $L'$ is now fixed for the
construction on the entire smooth chart.

#pagebreak()
= A product on a varying disk

At fixed $y$ in the chart with
$A_0 (y)!=0$ use a complex variable $T$
in place of $q_j^2$ in (11). Abbreviate
$A_0=A_0 (y)$. On
$
    abs(x)<=r_y=e^(-C_3 h) abs(A_0)
$
for large fixed $C_3$ the relative
variation of $A$ is at most a tenth,
by the bounds on page ten. This disk
is inside the chart. For
$
         abs(T)<=T_y=e^(-C_4 h) abs(A_0)^5                  quad (18)
$
with a sufficiently large fixed $C_4$
the terms satisfy on its boundary
$
                abs(T J^2)<=abs(x^3 A^2)/2 .
$
There are exactly three roots, counted
with multiplicities. Define
$
         N(y,T)=product_(x " among these roots") f(x,y)
                           =sum_(m>=0) c_m (y) T^m .
$
This function is holomorphic in $T$
past (18) and bounded by $exp(C h)$.
For example its power sums for the
three values are contour integrals on
the fixed circle with the logarithmic
derivative of $x^3 A^2-T J^2$. Use the
elementary symmetric polynomial identities.
Cauchy gives
$
               abs(c_m)<=exp(C h) T_y^(-m).                 quad (19)
$
At the point of (17), $q_j^2$ is in
the inner half of (18) and the three
roots used there are precisely these,
by (12) and the lower bound on $A_0$.
Take the constant in (5) large enough
for both assertions.

#pagebreak()
= Clearing to finite order

For each $m$ the product $A_0^(5m)c_m$
extends holomorphically over the whole
$y$ polydisk with bound $exp(C(m+1) h)$.
For detail take a power $p=1,2,3$ and
the sum of the powers of order $p$ of the three
values. Its constant term is $3 f(0,y)^p$.
The coefficient of $T^m$ for $m>=1$ is
$
     frac(1,m) [x^(3m-1)] partial_x (f^p) (J/A)^(2m) .       quad (20)
$
Indeed in the logarithmic derivative
expand
$
     log(1-T J^2/(x^3 A^2))
$
on the circle, and integrate the derivative
of each term by parts. Taking the coefficient
in $x$ uses at most $3m-1$ further powers
of $1/A_0$ in addition to $2m$, by geometric
expansion about $A_0$. The product of the
three values is
$
               (p_1^3-3 p_1 p_2+2 p_3)/6
$
in terms of the three power sums. In its
coefficient of order $m$ the needed powers
therefore total at most $5m$. This proves
the extension, and (19) gives the asserted
bound by continuity since $A_0 (0)!=0$.

Define
$
           Q_r (y)=sum_(m=0)^(r-1)
                     A_0^(5r) c_m (y) q_j^(2m) .            quad (21)
$
It is holomorphic on the chart with
$abs(Q_r)<=exp(C r h)$ by the extension
and $abs(A_0)<=exp(C h)$.

#pagebreak()
= A lower bound after clearing

At the point from (17), (19) gives
$
 abs(Q_r-A_0^(5r) N(y,q_j^2))
      <=exp(C r h) exp(-2r D).                               quad (22)
$
Indeed the tail starts at order $r$ with
geometric ratio at most $1/2$, and the
denominator from (18) cancels. At that
point
$
 abs(A_0^(5r) N(y,q_j^2))
                >=exp(-5r a-C r h-C(n t+a)).
$
Use $abs(A_0)>=e^(-a)/2$. To have the
bound for *every* truncation order, take
as $P_r$ either $Q_r$ or $Q_r+q_j^(2r)$,
whichever has larger modulus there.
The larger modulus is at least
$exp(-2r D)/2$. It is also at least
$abs(Q_r)$. Thus by (22) it dominates
the preceding lower bound up to a factor
$exp(C r h)$. More precisely this gives
$
 sup abs(P_r)>=exp(-5r a-C r h-C(n t+a))
$
on the test disk.

We may remove $C r h$ here by multiplying
the chosen scalar by $exp(C r h)$ with
that fixed constant. This is allowed in
the upper bounds of (6), (8). We use the
rescaled scalar in the statement. When
the omitted tail in (22) is below half
the lower bound for the full product,
the unshifted $Q_r$ also works with
the same rescaling.

#pagebreak()
= An approximate field equation

At an actual point of (7) set
$
           T'=frac(x^3 A(x,y)^2,J(x,y)^2) .
$
Then
$
 abs(T'-q_j^2)<=exp(C h-P), quad
                 abs(f(x,y))<=exp(C h-P).                   quad (23)
$
Indeed $abs(A+q_j J/v_j^3)<=e^(-P)$.
Multiply by $v_j^3/J$, use $v_j^6=x^3$
and take a difference of squares. The
second inequality uses $H wedge C_j=F$.
In particular $abs(T')<=exp(C h)$.

Replacing $q_j^2$ in (21) by $T'$ costs
at most $exp(C r h-P)$ by the cleared
coefficient bounds and the elementary
difference of powers. Denote the new
value by $Q'_r$.

First suppose
$
                   abs(A_0)<=exp(C_5 h-S)
$
for a fixed large constant $C_5$ chosen
below. Then $abs(A(x,y))<=exp(C h-S)$
by the derivative bound, so
$abs(T')<=exp(C h-5S)$. The $m$th term
of the new sum costs at most
$
     exp(C r h) abs(A_0)^(5(r-m)) abs(T')^m
                        <=exp(C r h-5r S) .
$
This applies at $A_0=0$ by the cleared
extension. Thus $Q'_r$ has this bound as
well with a change of constant. This
case requires no choices of small roots
of (11) away from the launch.

#pagebreak()
= The other actual points

When $abs(A_0)>exp(C_5 h-S)$, take $C_5$
sufficiently large after $C_3,C_4$ of
page eighteen. Then
$
         abs(x)<r_y, quad abs(T')<=T_y/2 .
$
Indeed $abs(x/A_0)<e^(-C_5 h)$ and
$abs(T')<=exp(C h) abs(x)^3 abs(A_0)^2$.
The actual $x$ is among the three small
roots at $T'$, so (23) gives
$
               abs(N(y,T'))<=exp(C h-P) .
$
As in (22),
$
 abs(Q'_r-A_0^(5r) N(y,T'))
       <=exp(C r h) abs(T')^r \
       <=exp(C' r h) (exp(-2r D)+exp(-P)) .
$
Here we used (23) and $P>=1$. The two
cases prove (8), allowing the additive
constant and rescaling on page twenty.
This completes the lifted estimate.

The power five in the clearance is from
two powers of the row in (11) and a
moving circle of radius proportional
to the row in a cubic equation. In
particular, when $S$ exceeds the row loss
by a fixed fraction and $2D$ exceeds five
times that loss by a fixed fraction, the
precision cost can be linear in $n t+a$.
We give details next.

#pagebreak()
= A fixed chart consequence

Take fixed $A'>=1$. We give
packet bounds for the signs of up to $n$
squares, including sites omitted from
the equations. Assume
$
          t>=C h, quad t<=n^(A'), quad
                      norm(z^0)<=n^(A') .
$
In the remaining pages constants can
also use $A'$. For the signs use
continuous nonzero roots $v_l$ of all
the tested $G_l$. The sites defining these
squares also lie in the real unit ball.
Assume that at most
three of these squares have modulus below
$n^(-A')$ at any point.

Take continuous actual data on a
metrizable space. Test subharmonicity
on disks where $z$ is holomorphic. These
can in particular be disks in a Riemann
surface. Use the choices of exterior roots
on $I$ continued from (1) throughout
the chart. Put
$
                          rho=e^(-t).
$
Take one of the following three cases.

+ *Smooth lifted.* Use (4) and the row
  and strength bounds (5) with $a<=n t$.
  Require
  $
   g=min(5S,2D)-5a>=C h, quad Lambda=1+a/g, \
                          t>=C Lambda log(n+2) .
  $
  Use (7) with $P>=C Lambda n t$ and
  $norm(y)_infinity<=rho/16$.

+ *Smooth cone.* Use (4) with
  $norm(y)_infinity<=rho/16$ and
  $
           abs(x)+norm(F)<=exp(-C n t) .                    quad (24)
  $
  There is no requirement on a term
  at $j$. Use $x=G_j$ also in the next
  case.

#pagebreak()
= The sign bound

+ *Vertex.* Use (1) with $z^0=y_j$.
  Require $norm(z-y_j)<=rho/16$ and (24).
  Again there is no requirement on a
  term at $j$.

Use $Lambda=1$ in the two cone cases.
In all cases the data must use the
specified chart and root choices on $I$.
Testing a sign at $j$ requires $G_j!=0$.
In (24) the use of the exterior field
allows a term at $j$
to be present with any strength. Indeed
the wedge product removes it identically.

Use packets as on page three of the #dp,
with angular tolerance $pi/5$ and up to
three labels free per packet.
For any input packet there is a continuous
function valued in $[0,1]$, subharmonic
on the test disks, with
$
       "value on input" >=exp(-C sqrt(n) ell^(5/2)), \
     "output count" <=exp(C sqrt(n) ell^(7/2)), quad
                       ell=log(n+2).
$
The output count is the number of packets
covering its positive set. They can be
common to all such actual spaces with
the same chart and data. These assertions
are for sufficiently large $n$. For
a compact bordered surface with $z$
holomorphic inside this gives
the same lower bound on harmonic measure
of the output list from any matching
interior start by submean.

We prove this by constructing the inputs
of the #dp. Write $E=n t$. Constants in
the choice of the lower bounds on $t,S,D$
and the field precision may all be taken
large enough in terms of $A'$.

#pagebreak()
= A separation on the tangential disk

In the lifted case let
$
        g=min(5S,2D)-5a, quad r=ceil(C_6 E/g).
$
Choose $C_6$ large after (6), (8). Since
$g>=C h$ and $a<=E$, we have
$
           r h<=h+C_6 E h/g, quad
           r a<=E+C_6 E (Lambda-1) .
$
Take the constant in the lower bound on
$g$ sufficiently large after $C_6$. Thus
the first expression is at most $2 E$.
Take $P$ larger than a sufficiently large
fixed multiple of $Lambda E$, after
these choices.
Then (6), (8) give
$
   sup_"actual" abs(P_r)<=e^(-100E)
         sup_(norm(y)_infinity<=rho) abs(P_r).
$
Indeed the log loss from $5 r a$ cancels
against that part of $r min(5S,2D)$,
leaving $r g>=C_6 E$ for that term.
The separate term at precision $P$ uses
the displayed bound on $r a$.

Divide by the supremum on this $rho$
disk and use the scaled variable $Y=y/rho$.
This gives a holomorphic scalar of unit
supremum on the unit bidisk, bounded
by $exp(C Lambda E)$ on the bidisk of radius
$exp(t/2)$, and at most $e^(-100E)$ in
modulus on actual data. The larger disk
fits by $t>=C h$.

For the smooth cone case use an entry of
$F(Z(0,y))$ attaining the lower bound
on page nine. The shift from $x$ to zero
costs at most $exp(C h) abs(x)$ in that
entry. Thus (24) gives the same conclusion
after the same normalization.

#pagebreak()
= A polynomial of small enough degree

In these two cases use a Taylor approximation
in $Y$ to total degree
$
                           d=ceil(C_7 Lambda E/t)
$
with fixed large $C_7$. It has error
below $e^(-150E)$ on the bidisk of radius
$100$ by Cauchy on the larger bidisk,
summing the tail with at most $m+1$
terms of degree $m$. Hence after another
normalization we have a polynomial $Q$
with
$
   sup_(norm(Y)_infinity<=1) abs(Q)=1, quad
                  abs(Q(Y))<=e^(-50E) " on actual data".   quad (25)
$
We can require $d<=epsilon E/ell$ for any
fixed $epsilon>0$ by taking $t>=C Lambda ell$
with a sufficiently large constant. The
constants in the growth bound on page
twenty-five are independent of this last
increase.

In the vertex case use $Z'=(z-y_j)/rho$.
Take an entry of $F$ attaining (2)
somewhere on the unit ball of null
vectors in $Z'$. Divide by its supremum
on that part of the cone. The analytic
entry in $Z'$ then has bound $exp(C E)$
on the polydisk of radius $exp(t/2)$,
and is below $exp(-200E)$ in modulus at
actual points by (24) with sufficiently
large constant. Use the same approximation
now in three variables, allowing
$(m+1)^2$ terms of degree $m$. Call
this polynomial $P_*$. Its supremum on
the null unit ball is at least $1/2$.

#pagebreak()
= Both spatial roots at the vertex

Use the argument on pages six and seven
of the #sl. Write $Z'=(Y_1,Y_2,w)$ and set
$
 Q_0 (Y)=P_* (Y,w) P_* (Y,-w), quad
                            w^2=-Y_1^2-Y_2^2 .
$
This is a polynomial of degree at most
$2d$. On actual data
$
       abs(w^2+Y_1^2+Y_2^2)<=exp(-C n t+h+2t)
$
by (24). One of the two exact roots
therefore lies within the square root
of this bound of the actual $w$.
The value and first derivative bounds
for $P_*$ on the polydisk of radius
two are $exp(C E)$ by construction.
We can take the constants in (24) and
the approximation accuracy large enough
to get $abs(Q_0)<=e^(-100E)$ at actual
points. More explicitly fix the growth
bound $e^(C_8 E)$ for $P_*$ there from
the analytic entry and an error at most
one. Require Taylor error at most
$e^(-(200+2C_8)E)$ and use that same
bound on the actual normalized entry.
These choices just increase the constant
in $d$ and the requirement in (24).

The supremum of $abs(Q_0)$ on the bidisk
of radius two is at least $exp(-C d)$.
Indeed substitute $Psi(v,w')$ from
page six into $P_*$. On the unit bidisk
the resulting polynomial has supremum
at least $1/2$ by coverage of the null
unit ball. Its mean log modulus on the
unit torus is at least $-C d$ by the
one-variable polynomial mean bound in
each variable.

#pagebreak()
= Uniformity over the last coordinate

Multiplication by the reflection
$w' mapsto -w'$ doubles this mean and
gives the substitution in $Q_0$.
This proves the asserted lower bound.
Returning to the unit bidisk costs at
most another factor $exp(C d)$ by Cauchy
on coefficients. Divide by the resulting
supremum to obtain (25) also in the
vertex case. Enlarge $d$ to twice its
previous value to cover all three cases.

Apply pages eight and nine of the #sl.
There is a real $alpha in [-1,1]$ such
that
$
             p(y',t')=Q(y',t'+alpha y')
$
has a nonzero constant leading coefficient
$b$ in $y'$ and satisfies
$
         inf_(abs(t')<=3) sup_(abs(y')<=4) abs(p)
                                  >=exp(-C d).
$
Use the interpolation loss $exp(C d)$
there, starting from (25). We may assume
there is at least one actual point,
so $Q$ is nonconstant. On any fixed
bounded polydisk in these coordinates
the supremum is at most $exp(C d)$
by the unit bound and Cauchy. Thus
$
   abs(av_theta log abs(p(e^(ii theta),t')))<=C d
                      quad (abs(t')<=3)
$
by the elementary mean bound for
polynomials of degree at most $d$.
The lower bound follows by factoring
in $y'$ and using that each factor on
radius four costs at most five times
the larger of one and its root modulus.

Denote all roots of this polynomial over
$t'$ by $b_i (t')$, with multiplicity.
This is a finite algebraic family of
degree at most $d$, including when some
roots coincide identically.

#pagebreak()
= The two profiles

In the smooth cases use these roots as the
model in one transverse coordinate, with
base $t'$. Use the profile of the #dp,
$
 D_f=E+log abs(b)+sum_i log max(
                          abs(y'-b_i),e^(-f)).
$
Throughout the polydisk of radius three
$D_0=E+O(d)$ by the mean bound, since
$max(1,abs(y'-b_i))$ and $max(1,abs(b_i))$
differ by a bounded factor. On actual
data $D_(4E)<=0$. Indeed the sum together
with $log abs(b)$ there is the mean log
modulus of $p$ on the circle of radius
$e^(-4E)$ about $y'$ at fixed $t'$.
By (25) and the derivative bound $exp(C d)$
it is at most $-3E$ for large $n$.

In the vertex case take instead all
$
   (b_i,plus.minus w_i), quad
                 w_i^2=-b_i^2-(t'+alpha b_i)^2 .
$
Use generic multiplicities on the
normalizations, including both copies
at a repeated root. These are the fibers
of page ten of the #sl with degree at
most $2d$ by the quadratic equation.
For the two transverse coordinates
$(y',w)$ use $E+2 log abs(b)$ as the
constant in the profile. Again
$D_0=E+O(d)$ since
$abs(w_i)<=C(1+abs(b_i))$. On actual data
we have $D_(4E)<=0$ by page twelve of the
#sl using (25) and the square error on
page twenty-seven here.

#pagebreak()
= Application and limits

Use $B=E$ in the #dp. Take its polynomial
bound exponent large enough after $A'$
for all degrees, $E$, and all squares
on the enlarged coordinates. Indeed
$d<=C n(1+n t)$ and all positions
there are within one of $z^0$ by the chart
bounds and $t>=C h$. Take its local count
bound to be the whole fiber size, at
most $2d$. The profile and count
requirements follow from page twenty-nine
and $d<=epsilon E/ell$ with sufficiently
small fixed $epsilon$.

For tests use the actual squares as
functions of the new coordinates at the
vertex. In a smooth chart use instead
$G_l (Z(0,y))$ computed at the tangential
position. The error from $x$ costs
$exp(C h) abs(x)$, smaller than any
required inverse power by our choice of
constants in the lower bound on $S$ or
in (24). The sector words
in all cases are polynomially many by
the bounded degree ray tests in the real
and imaginary parts of the three spatial
coordinates. The actual positions have
all normalized coordinates of modulus
at most one. Thus the #dp applies and
proves page twenty-four.

For example $h,t$ of fixed polylogarithmic
order with $t>=C h$ allow $S=n^(9/10)$,
$a=n^(17/20)$ and $D>=n^(9/10)$ with
precision $P=n^(101/100)$ in the lifted
case. At depth $n^(26/25)$ the smooth
cone and vertex tests work directly
with that precision. These are local
bounds. Extending the chart, controlling
returns, and obtaining the required
clearances from the #pj are separate
questions.
