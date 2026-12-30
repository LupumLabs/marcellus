#set document(title: "Dense position changes on a line of Coulomb pairs")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 14.2pt, lang: "en")
#set par(leading: 0.70em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let mm = link("maxwell-mirror-motion.typ")[mirror motion]
#let mv = link("maxwell-mirror-valency.typ")[mirror valency]
#let mc = link("maxwell-mirror-circles.typ")[mirror circles]
#let grad = math.nabla
#let ord = math.op("ord")
#let ii = math.upright("i")
#let av = math.op("Avg")

= Dense motions on a line of pairs

Use real coordinates $(s,v,y)$ in space and an odd number
$N>=5$ of Coulomb pairs with sites and charges
$
   p_i^plus.minus=(z_i,0,plus.minus b), quad
   q_i^plus.minus=plus.minus c_i/(2 b), quad 1<=i<=N .
$
Take $L>=log(N+2)$ and assume for all distinct labels
$
 norm(p_i^+)<=1, quad b>=e^(-L), quad
 e^(-L)<=abs(c_i)<=1, quad abs(z_i-z_j)>=e^(-L).
$
On the mirror $y=0$ put
$
 g_i=(s-z_i)^2+v^2+b^2, quad r_i=sqrt(g_i), quad
 H=sum_i c_i/r_i^3 .
$
The potential is zero there with normal derivative $H$.
Let $A$ be any compact subset of $H=0$ with $grad H!=0$
in the real plane.

*Theorem.* There are neighborhoods of $A$ and of
the array such that all real perturbations in the
second neighborhood of either type on page two have
at most
$
                           exp(C L)                             quad (1)
$
isolated equilibria in the first neighborhood, including
their complex multiplicities on the local physical
branches. The constant $C$ is absolute. The neighborhoods
may depend on the full data. For inverse polynomial
margins this gives a polynomial count.

The proof treats every choice of the exterior radical
signs at every pair contact. A quadratic relation between
two slopes permits recovery of all relevant moments from
two series. Close coincidences of one slope are allowed.

#pagebreak()
= Two classes of perturbations

Keep opposite strengths within each pair, allowing their
common magnitude to change. Write $p_i^+,p_i^-$ also
for the perturbed locations, and let $R$ denote reflection
in $y=0$. Use either condition below for the whole array.

*Normal.* For each $i$, $p_i^--R p_i^+$ is parallel to
the $y$ axis. There are no further hypotheses on the
base data. In particular the midpoints can all move
independently in the normal direction.

*Longitudinal.* For each $i$, $p_i^--R p_i^+$ is parallel
to the $s$ axis. In this case require at the base array
$
                abs(abs(c_i)-abs(c_j))>=e^(-L)
                       quad (i!=j).                            quad (2)
$
The positional mismatch can be zero in either class.
The upper locations have no extra restrictions. Perturbed pairs need
not share a height or project to a common straight line.
In either case one may first align a moving plane and
frame by a rigid motion tending to the identity. More
precisely the same bound holds for images of sufficiently
small allowed perturbations by sufficiently small rigid
motions, by shrinking the neighborhoods.

We will count zeros of the differential of one of
the following functions on the complex curve $H=0$.
$
  f=sum_l d_l/r_l^3, & quad
     d_1=0, quad max_l abs(d_l/c_l)=1 ,                        quad (3) \
  f=sum_l a_l (s-z_l)/r_l^3, & quad
     max_l abs(a_l)=1 .                                       quad (4)
$
Use (2) for (4). The two classes are treated separately.
The theorem allows arbitrarily small differences from
exact reflection with no lower bound on their relative
sizes. It does not address arbitrary simultaneous
displacements in several directions or independent
changes of the two strengths in a pair.

#pagebreak()
= Coordinates at a contact

Use the compact normalized curves from page ten of
#mv. Throughout, $E$ stands for a bound $exp(C L)$
and $P$ for $(N+L)^C$ with absolute constants allowed
to increase at each use. In particular $E$ can absorb
any fixed power of $N$. A disk of radius $1/E$ means
a disk of radius $exp(-C L)$ for a fixed sufficiently
large $C$. When we shrink it by another such factor
all subsequent constants may depend on those choices.

Fix a pair $i,j$ and put $Delta=z_j-z_i$. The two
intersections of $g_i=g_j=0$ have
$
 s_0=(z_i+z_j)/2, quad v_0=plus.minus ii sqrt(b^2+Delta^2/4).
$
For $l!=i,j$ the center values
$
      gamma_l=(z_l-z_i)(z_l-z_j)
$
of $g_l$ have modulus at least $e^(-2L)$. Thus #mv
applies with $2 L$ for its margin parameter. Sorting
the $z_i$ cyclically gives bounded crossing number there
because $abs(g_i)^2$ is a quartic in the real label
coordinate $z_i$ at each complex position.

Take $t=r_i$, $w=r_j/t$, $w_0^3=-c_j/c_i$, $c=w_0^2$.
The exterior roots at the center can have either sign.
The branch disk on $H=0$ has
$
  u=g_i=t^2, quad Z=g_j-c g_i=B(t), quad
  B=t^2 (w^2-c)=O(E t^5) .
$
Here and below size estimates on complex powers use
their moduli. At fixed $i,j,c$ we use $u,Z$ as
independent plane coordinates when extending functions
off this branch. Indeed
$
               s=s_0+((1-c) u-Z)/(2 Delta)
$
and $v_0!=0$.

#pagebreak()
= A quadratic relation

For each exterior label we have exactly
$
 g_l=gamma_l (1+lambda_l u+mu_l Z), \
 lambda_l=-1/(Delta (z_l-z_i))+c mu_l, quad
 mu_l=1/(Delta (z_l-z_j)).
$
The nodes $(lambda_l,mu_l)$ and the additional node
$(0,0)$ all satisfy
$
 c mu^2=lambda mu+((1-c) mu+lambda)/Delta^2 .                 quad (5)
$
This follows on putting $alpha=lambda-c mu$, since
$alpha mu=-(alpha+mu)/Delta^2$. All coordinates and
their first derivatives with respect to the exterior
parameter $z_l$ are bounded by $E$. The $mu$ coordinates
are separated by $1/E$, including from zero, and
$abs(frac(dif mu_l,dif z_l))>=1/E$.

For a small enough $epsilon=1/E$ no three exterior
$lambda$ values lie in a disk of radius $epsilon$.
Indeed replace each by the disk center in (5). The
resulting quadratic in $mu$ has modulus at most
$E epsilon$ at three separated points, with this $E$
fixed before choosing $epsilon$. Interpolation bounds
its leading coefficient by $E^3 epsilon$ times an
absolute constant. This contradicts $abs(c)>=1/E$
after decreasing $epsilon$.

Join two exterior labels if their $lambda$ values
are closer than $epsilon$. The graph has maximum
degree one. Since $N-2$ is odd, there is a label $l_0$
whose $lambda$ is separated from every other one by
at least $epsilon$. We use this only to prevent
the two values $B(t)$ and $B(-t)$ from agreeing to
extreme accuracy throughout a disk. Recovery of
coefficients below uses the separated $mu$ coordinates.

#pagebreak()
= The two values separate

Write
$
 M(u,Z)=sum_(l!=i,j) frac(c_l,r_l (0)^3)
                       (1+lambda_l u+mu_l Z)^(-3/2)
$
using powers equal to one at the origin. On a bidisk
of radii $1/E$ this is holomorphic and bounded by $E$.
Set $M_0 (u)=M(u,0)$. On each sufficiently small disk
of radius $1/E$,
$
                      sup abs(M_0)>=exp(-P) .                  quad (6)
$
Indeed take the polynomial
$product_(l!=i,j,l_0)(X-lambda_l)$ of degree $N-3$.
Its coefficient sum in modulus is at most $exp(C N L)$
and its value at $lambda_(l_0)$ has modulus at least
$exp(-C N L)$. Applying the weighted sum of evaluations
with weights $frac(c_l,r_l (0)^3)$ shows that some moment of
degree at most $N-3$ has modulus at least $exp(-C N L)$.
Its multiplier in the Taylor series of $M_0$ is a
binomial coefficient of modulus at least one. Cauchy's
inequality proves (6).

The branch equation gives
$
 B=c t^2 ((1+t^3 M(t^2,B)/c_i)^(-2/3)-1)
   =t^5 F(t) M_0 (t^2).
$
For the last equality first factor out $t^5 M(t^2,B)$.
The remaining holomorphic factor has value
$-2c/(3 c_i)$ and modulus at most $E$. Use
$M=M_0+Z M_1$, $abs(M_1)<=E$ on a smaller bidisk,
and absorb the term in $B$ on the left. Thus $F$
and $1/F$ are bounded by $E$ after shrinking.
The same holds for $F(t)+F(-t)$ by Cauchy's inequality.
Consequently (6) on $abs(u)<=r^2$ and the maximum
principle on the circle give
$
        sup_(abs(t)<=r) abs(B(t)-B(-t))>=exp(-P)              quad (7)
$
for every fixed sufficiently small radius $r=1/E$.

#pagebreak()
= Quantitative recovery on the branch

Let $D$ be a linear combination of evaluations at the
nodes of (5), including the origin, and of the first
derivatives in $z_l$ at exterior nodes. These derivatives
act along the given parametrization with $i,j,c$ fixed.
For $a in {1/2,3/2}$ form
$
            J(u,Z)=D[(1+lambda u+mu Z)^(-a)] .
$
Here $D$ acts in $lambda,mu$. Suppose the coefficients
of $D$ have moduli at most $E$. For a fixed sufficiently
small $r=1/E$ and any real $R>0$ we claim
$
 sup_(abs(t)<=r) abs(J(t^2,B(t)))<=e^(-R)
    quad ==> quad
 "each coefficient has modulus" <= e^(-R+P).                quad (8)
$
All losses in $P$ are independent of $R$.

Interpolate affinely in $Z$ at $B=B(t), B'=B(-t)$,
using divided differences, and write
$
 J_1 (u)&=(J(u,B)-J(u,B'))/(B-B'), \
 J_0 (u)&=J(u,B)-B J_1 (u), quad u=t^2 .
$
Both are even holomorphic functions of $t$, including
when the two nodes agree. This follows by integrating
the $Z$ derivative on the joining segment. They are
bounded by $E$ after choosing $r$ inside the bidisk
of convergence with room to spare.

We recall the estimate used to divide by $B-B'$.
For a holomorphic function bounded by $exp(P)$ on
a disk, a value of modulus at least $exp(-P)$ on
the inner half gives a lower bound $-C P$ for the
boundary mean of the log modulus. Indeed apply the
subharmonic Poisson inequality after subtracting
the upper bound $P$. The Poisson weight is at least
$1/3$. All circles used here lie inside holomorphic
extension disks.

#pagebreak()
= Triangular equations

Apply this estimate on $abs(t)=r$ to $B-B'$ using
(7) at $r/2$. At any point with $abs(t)<=r/2$ the
Poisson weights on that circle are also at most
three. The weighted average of $log abs(B-B')$ is
therefore at least $-P$ by the upper bound and the
mean estimate. Since $abs((B-B')J_1)<=2e^(-R)$ on
the circle, this gives $abs(J_1)<=exp(-R+P)$ inside
the half disk. The same follows for $J_0$ by subtraction.
Isolated zeros on the circle cause only integrable log
singularities. Identically zero quotients already
satisfy the estimate.

The interpolating remainder of $Z^q$ is $U_q+Z V_q$.
For $q=0,1$ use the monomial itself. For $q>=2$,
$
 V_q=sum_(h+k=q-1) B^h (B')^k, quad U_q=-B B' V_(q-1).
$
Since $B,B'$ vanish to order at least five in $t$,
$
 ord_u V_q>=ceil(5(q-1)/2), quad ord_u U_q>=ceil(5q/2).
$
Here $ord_u$ means order in the even coordinate $u$.
By expanding $J$ the coefficients of $u^m$ in $J_0,J_1$
are respectively
$
 binom(-a,m) D(lambda^m), quad
        (m+1) binom(-a,m+1) D(mu lambda^m)
$
plus combinations of $D(lambda^p mu^q)$ with
$q>=2$, $p+q<=m-1$. In fact $p$ plus the corresponding
order of $U_q$ or $V_q$ must be at most $m$.
These expressions are finite at each degree. Reduce
$mu^2$ by (5) until the exponent of $mu$ is at most
one. This never increases total degree and is valid
also under the derivatives in $D$.

#pagebreak()
= Costs and interpolation

Use $0<=m<=2N$. Cauchy's inequality on the half disk
bounds the two coefficients of $u^m$ by $exp(-R+P)$.
The multipliers of the two displayed moments have
reciprocals bounded by $exp(P)$, directly from the
binomial products. All weights in the lower degree
combinations have sum of moduli at most $exp(P)$.
Indeed the binomial expansion to total degree $2N+1$
costs at most $exp(C N)$ in each monomial coefficient.
The $U_q,V_q$ coefficients used cost at most
$exp(C N L)$ by the formulas and Cauchy's inequality.
Reduction by (5) takes at most $2N$ substitutions
along any term, each with coefficient sum at most $E$.
There are only polynomially many initial monomials.

Induction through these $2N+1$ stages still costs at
most $exp(P)$, increasing the absolute exponent in
$P$. It bounds both moments on page seven by
$exp(-R+P)$ at every stage. Reduction once more gives
$
              abs(D(mu^m))<=exp(-R+P), quad 0<=m<=2N .
$
For a node $h$ including the origin let $L_h (X)$ be
the Lagrange polynomial equal to one at $mu_h$ and
zero at all other $mu$ coordinates. Its coefficient
sum in modulus is at most $exp(C N L)$ by separation.
The polynomials
$
 (1-2 L'_h (mu_h)(X-mu_h)) L_h (X)^2, quad
 (X-mu_h) L_h (X)^2
$
of degree below $2N$ isolate the value and the ordinary
first derivative there. Apply $D$ with $X=mu$, dividing
the derivative output by $frac(dif mu_h,dif z_h)$ at each
exterior node. This proves (8).

In particular a constant term in a test of the form
$J$ is harmless. It corresponds precisely to the
evaluation at the origin.

#pagebreak()
= The normal test

Use the tangent derivative of #mv, page eleven,
$
 T=partial_v H partial_s-partial_s H partial_v, quad W=T f .
$
The function $W$ has poles only at contacts and
of order at most ten. Indeed $f$ has poles of order
at most three there and is bounded at infinity, since
all squared distances grow at least as fast in modulus
as $norm((1,s,v,s^2+v^2))/E$ there. The derivation has
no other poles. On a contact disk $t^6 T t$ is a
holomorphic unit with both it and its inverse bounded
by $E$, after shrinking. This follows from the explicit
Jacobian formula there by Cauchy's inequality. Hence
$abs(t^10 W)<=E$ using the Laurent expansion of $f$.

We claim for both (3) and (4) and each fixed sufficiently
small radius $r=1/E$ that
$
                sup_(abs(t)<=r) abs(t^10 W)>=exp(-P).         quad (9)
$
Suppose the supremum is at most $exp(-R)$.
Then $t^4 frac(dif f,dif t)$ is bounded by $exp(-R+P)$.
Cauchy's inequality bounds all principal coefficients
of $f$ by $exp(-R+P)$. Its regular part differs from
its constant coefficient by at most $exp(-R+P)$ on
the half disk, by summing the resulting geometric
series. The constant coefficient has modulus at most
$E$ by the a priori bound for $t^3 f$ on a fixed circle.

For (3) subtract $(d_j/c_j) H=0$, writing the new
numerators as $d'_l=d_l-c_l d_j/c_j$. Then $d'_j=0$
and $d'_i$ is the coefficient of $t^(-3)$. Apply (8)
with $a=3/2$ to the regular part minus its constant.
The exterior coefficients are $frac(d'_l,r_l (0)^3)$.
Thus every $abs(d'_l)<=exp(-R+P)$. Since $d_1=0$
this contradicts normalization for $R$ sufficiently
large of size $P$, proving (9).

#pagebreak()
= The longitudinal test

In (4) the principal part comes from
$
      t^(-3) (a_i (s-z_i)+a_j w^(-3) (s-z_j)).
$
Put $A_i=a_i$, $A_j=a_j w_0^(-3)$. Since
$w=w_0+O(E t^3)$, the coefficients of $t^(-3)$ and
$t^(-1)$ are respectively
$
         Delta/2 (A_i-A_j), quad (1-c)/(2 Delta) (A_i+A_j).
$
Condition (2) gives $abs(1-c)>=1/E$, since
$abs(c)^(3/2)=abs(c_j/c_i)$ and the derivative of
$X^(3/2)$ on the relevant positive interval is bounded
by $E$. The two principal coefficients thus force
$abs(a_i),abs(a_j)<=exp(-R+P)$. The regular parts of
these two terms are bounded by $exp(-R+P)$ on the
half disk by Cauchy's inequality on the full circle.

Each exterior term is exactly
$
    a_l partial_(z_l) (1/r_l)
      =a_l partial_(z_l) (frac(1,r_l (0))
                      (1+lambda_l u+mu_l Z)^(-1/2)).
$
Take this derivative with position fixed, hence with
$u,Z$ fixed, using the local root with the specified
sign. It includes differentiation of $frac(1,r_l (0))$ and
has coefficient $frac(a_l,r_l (0))$ for the node derivative
of the power. All coefficients are bounded by $E$.
Apply (8) with $a=1/2$ to the exterior sum minus the
constant coefficient of the full Laurent series of $f$.
We obtain $abs(a_l)<=exp(-R+P)$ for every exterior
label. This again contradicts normalization and
proves (9).

When $c=1$ the second principal coefficient disappears.
This is the reason for (2) in this proof. It is not
used for normal motions.

#pagebreak()
= A disk containing the physical locus

We recall the construction from pages twelve to fourteen
of #mv with the cyclic order of page three. There one
uses a number $1-2/N<=beta<=1-1/N$ with a quantitative
margin at contacts, and the meromorphic functions
$
 Y=product_(i arrow.r j) frac(1+beta r_i/r_j,2),
              quad pi=exp(-4 K)/Y
$
where $K$ is $2L$ times a bounded crossing number
taken at least one. The selection there gives a union
of open subsets on the normalized curves with a proper
map $pi$ to the unit disk of total degree $D_*<=E$.
All physical points are included with $abs(pi)<1/4$.
The construction applies for all sufficiently large $N$.
For bounded $N$ use the mirror theorem of #mc.
Two pairs cannot be collinear, and a circle through three
whole pairs would give three collinear upper members on a circle.

The fiber of zero consists of selected contacts $h$.
Near each one, in its own parameter $t$,
$
         pi=A_h t^(b_h)(1+O(E t)), quad b_h in {1,2},
           quad 1/E<=abs(A_h)<=E .
$
The leading constants are bounded on both sides by
the selection in #mv. To see the uniform error on a
disk of radius $1/E$, remove the leading powers on
all individual edge factors of $Y$. Each resulting
factor has modulus between $1/E$ and $E$ at the center
by the margins for $beta$ there. Its first derivative
on a smaller disk is bounded by $E$ by the contact
formulas. Thus the relative change in the product
is $O(E t)$, since $N<=E$ and we can shrink again.

On $abs(pi)=7/8$ we have $abs(W)<=exp(P)$. Indeed
with $S=norm((1,s,v,s^2+v^2))$ all $abs(g_i)>=S/E$
there by the estimate on page fourteen of #mv. This
suffices directly in the formulas for $T$ and $f$.

#pagebreak()
= From local size to a global count

At every $h$ choose $zeta=pi^(1/b_h)$ locally, so
$abs(zeta/t)$ is between $1/E$ and $E$. On a smaller
disk Cauchy's inequality bounds the change of its
derivative by half the modulus of the initial derivative.
Thus this is injective there by segment integration
and its image contains a disk of radius $1/E$.
The different contact disks can be taken disjoint
at this scale by the unique pair and branch description
of #mv, page ten.

For one common $sigma=1/E$ the disks
$abs(zeta)<=sigma^(1/b_h)$ exhaust the inverse image
of $abs(pi)<=sigma$. Indeed they lie in the selected
union by connectedness to their centers, and already
account for the full degree by the orders above zero.
The inner half of each disk in $zeta$ contains a disk
in $t$ of radius $1/E$. Therefore (9) and the mean
estimate of page six give
$
 av_(abs(zeta)=sigma^(1/b_h)) log abs(t^10 W)>=-P.
$
The same lower bound holds with $W$ alone.

Let $m$ be the number of contacts over zero. Form
$
         G(z)=z^(10m) product_(pi(p)=z) W(p)
$
with repetitions. This is holomorphic by the local
power maps, since a pole of order at most ten at
one $h$ contributes pole order at most ten downstairs.
It is nonzero as a function by (9). The mean of its
log modulus on $abs(z)=sigma$ is at least $-D_* P$,
since each local mean is counted $b_h$ times.
On $abs(z)=7/8$ its log modulus is at most $D_* P$.
Jensen between the circles gives at most $D_* P$
zeros with multiplicities on $abs(z)<=1/4$, enlarging
$P$. Indeed each zero there costs at least
$log((7/8)/(1/4))$ when $sigma<1/4$.

#pagebreak()
= Returning to the perturbed array

Away from $z=0$ the orders in $G$ add the orders in
$W$. At regular physical points $T$ is nonvanishing,
so we have counted zeros of $dif f$ there including
multiplicities at a cost $D_* P<=exp(C L)$.

For normal motions first translate in $y$ so the
midpoint of pair one lies on $y=0$. This preserves
the hypothesis and tends to the identity. For either
class compare the resulting array with that keeping
the upper members and exactly reflecting them with
opposite strengths. The comparison has a critical
arc on the mirror near each point of $A$ by the
implicit function theorem. The spatial Hessian has
rank two there. Indeed the two tangential derivatives
vanish along the plane, and the mixed normal derivative
in a suitable tangential direction is nonzero.

For a sequence tending to the base array let $delta$
be the largest displacement of a lower member from
its comparison. If zero there are locally no isolated
points. Otherwise divide the displacements by $delta$
and pass to a convergent subsequence of unit maximum
norm. The first variation on the plane is then (3)
or (4) up to a nonzero scalar. In fact a lower member
with signed limiting displacement $h_i$ contributes
$
 -frac(c_i h_i,2 b r_i^3) cases(
            b & "in the normal case," ,
            s-z_i & "in the longitudinal case." )
$
The first normal displacement is zero by translation.

As on page twenty of #mv solve the two transverse
stationarity equations locally. On this graph the
remaining derivative divided by $delta$ converges
holomorphically to the arc derivative of this variation.
Subtract the zero comparison derivative and integrate
along the displacement segment, using stationarity
in the transverse variables. Rouché bounds the total
nearby multiplicities by the limiting orders on $A$,
using disjoint charts at its finitely many zeros and
zero-free charts elsewhere. Failure of (1) in shrinking
neighborhoods would contradict this subsequence bound.

#pagebreak()
= Generic directions with arbitrary amplitudes

Keep the same base arrays, with no assumption (2).
Here is a second theorem with one direction per pair,
chosen once for a whole neighborhood. Use dimension
$d=3$ for displacements or $d=4$ to include a strength
coordinate. For each label choose a real unit vector
$e_l in RR^d$. Allow arbitrary nearby upper members
and strengths. Reflect them with opposite strengths
as before, then add $h_l e_l$ to the lower data, using
its last coordinate as a charge increment for $d=4$.
The real amplitudes $h_l$ are arbitrary subject to
being nearby.

*Direction theorem.* For independent uniform choices
on the spheres the conclusions of (1) hold for this
class, with probability at least $1-e^(-N)$. In fact
outside a set of at most that probability there are
open neighborhoods of the chosen directions in which
all of them may also vary. The neighborhoods of the
array and $A$ can be used simultaneously over those
directions. An explicit test is given on page sixteen.

Put $e_l=(X_l,V_l,Y_l,Q_l)$ with $Q_l=0$ in dimension
three. On $H=0$ use
$
 F_l (e_l)=-frac(c_l,2 b) frac(
    X_l (s-z_l)+V_l v+Y_l b,r_l^3)+Q_l/r_l,
       quad f=sum_l h_l F_l (e_l).                            quad (10)
$
These functions are the first variations as on page
thirteen. They obey all the upper bounds used on
pages nine to twelve for $max_l abs(h_l)=1$, including
for complex amplitudes. In particular $v/r_l^3$ is
bounded at infinity like $s/r_l^3$.

As before we need (9) on every contact disk, using
a single sufficiently small common radius $r=1/E$
in the $t$ coordinates. Choose this radius to fit
inside the inner half disks on page twelve with room
to double it in the original branch charts.

#pagebreak()
= A minor at each contact

Fix any one of the contact germs, including all root
choices. There is a tuple of coordinate vectors
$e_l^*$ for which (9) holds uniformly over the amplitudes.
To see this, take the normal direction for every label
other than $i$. For $i$ take either the $s$ or $v$
direction, choosing one with a large coefficient of
$t^2$ in that coordinate. Such a coefficient has modulus
at least $1/E$ by the identity $g_i=t^2$ and the zero
first derivatives of both coordinates.

Now the coefficient of $t^(-1)$ in (10) comes only
from $i$. Indeed $w^(-3)$ has no quadratic term.
This coefficient has modulus at least $abs(h_i)/E$.
If the left side of (9) is at most $e^(-R)$, page
nine gives $abs(h_i)<=exp(-R+P)$. Remove this term
of (10). The remaining normal combination has zero
numerator at $i$. By (3) and (9), using $i$ as anchor
and rescaling, all other $abs(h_l)<=exp(-R+P)$ too.
This proves the assertion.

Form a matrix with $N$ columns. Its $l$th column
consists of coefficients through degree $m$ of
$
               t^10 T F_l (e_l),                              quad (11)
$
using powers of $t/r$. We can take $m<=P$ large enough
that, at $e^*$, the least singular value is at least
$exp(-P)$. Indeed the tail of every unit maximum norm
combination on $abs(t)<=r$ is bounded by $E 2^(-m)$
from the doubled circle. Make it less than half
the lower bound just proved. The sum of the first
$m+1$ coefficient moduli is then at least $exp(-P)$,
and conversion to Euclidean norms costs only polynomial
factors. By Cauchy–Binet some square minor $D(e)$ of
size $N$ thus has $abs(D(e^*))>=exp(-P)$, since there
are at most $(m+1)^N$ choices.

#pagebreak()
= The simultaneous direction test

At each germ use such a minor and impose
$
                abs(D(e))>=e^(-6N^2) abs(D(e^*)) .             quad (12)
$
This is sufficient. Each column has norm at most
$E sqrt(m+1)$ by Cauchy's inequality, so the other
singular values of the square matrix are bounded
by $exp(P)$. Thus the least singular value is at
least $exp(-P)$. A coefficient of (11) for any unit
maximum norm combination has at least this size,
adjusting $P$, and (9) follows by Cauchy's inequality.
The same works with half the threshold in (12).
There are finitely many germs so this last condition
persists throughout a neighborhood of the directions.

For the probability estimate $D$ is linear separately
in each real vector. Starting at $e^*$ replace the
vectors by their random values one at a time. When
the current value is nonzero, the conditional probability
of decreasing its modulus by a factor greater than
$1/epsilon$ is at most $2 epsilon$. Indeed rotate the
complex output so the current value is real, and use
the real part of the linear functional. Its norm is
at least the current modulus. A fixed scalar projection
of the uniform unit vector onto a unit axis has density
at most one in dimensions three and four, by slicing
the sphere. With $epsilon=e^(-6N)$ a union bound over
$N$ replacements and at most $6 N^2 2^(N-2)$ germs
gives failure probability at most $e^(-N)$.

Apply pages eleven to thirteen, normalizing the $h_l$
by their maximum modulus. In the subsequence argument
take the limiting directions as well, having shrunk
their neighborhoods so the closures retain half the
threshold. This proves the direction theorem. The
test uses the original strengths without any generic
assumption about them.

#pagebreak()
= A family reaching the normal directions

For another application drop the unit normalization of
the directions and keep opposite charges. Allow the
following displacements of the lower members from
reflection,
$
             h_l (0, eta z_l, 1), quad
             abs(eta)<=exp(-(N+L)^C).
$
Here $C$ is a sufficiently large absolute constant.
Use the original $z_l$. The bound (1) holds in common
neighborhoods for this whole family, including when
$eta$ varies with the perturbations all the way to
zero. The matrix in (11) loses rank at zero.

Translate by $-h_1/2$ in $y$ before comparing. The
displacements now have the form
$
         (0, z_l (k+eta H_l), H_l), quad
         H_l=h_l-h_1, quad k=eta h_1 .
$
Normalize by $max(abs(k),max_l abs(H_l))$, treating
zero as exact cancellation. For normalized coefficients
at $eta=0$ the test on the curve, up to a common
factor, is
$
              sum_l frac(c_l (b H_l+k z_l v),r_l^3).
$
In fact we can allow independent $H_l,k$ with $H_1=0$.
The $t^2$ coefficient of $v$ at a contact is
$(1+c)/(4 v_0)$ by $g_i=t^2$ and page three. Its
modulus is at least $1/E$, since $c^3$ is positive
real. The $t^(-1)$ coefficient of the test is therefore
$
                 k c_i (z_i-z_j) (1+c)/(4 v_0).
$
As on page fifteen this controls $k$, then (3)
controls the remaining coefficients. Thus (9) holds.
For general $eta$ the extra term changes $t^10 W$
by at most $E abs(eta)$ by the upper bounds. Choose
$C$ to absorb this in (9), and apply the subsequence
argument of page thirteen with the new normalization.

#pagebreak()
= An explicit profile with a large tilt

Here is a different choice of mismatches,
$
           h_l (1, eta, (2 z_l/3-2)/b).
$
The conclusion (1) holds with $eta=0$ under (2).
Without (2) it holds with $eta=exp(-(N+L)^C)$
for a sufficiently large absolute $C$. Again the
$h_l$ are arbitrary and the charges remain opposite.
The test, after scaling the amplitudes, is
$
     f=sum_l frac(a_l (s-2-z_l/3+eta v),r_l^3),
                  quad max_l abs(a_l)=1.                      quad (13)
$
We first treat the exterior sum for $eta=0$. At a
fixed contact set
$
 rho_l=s_0-2-z_l/3, quad d_l=frac(a_l,r_l (0)^3) quad (l!=i,j) .
$
Use the same formula for $rho_i,rho_j$. All $rho$
have modulus at least $2/3$. Write $A(P_0)$ for
$sum_(l!=i,j) d_l P_0 (alpha_l,mu_l)$ on polynomials
in the coordinates of (5), where $alpha=lambda-c mu$.
Write $D(P_0)$ for the analogous sum with additional
factor $rho_l$.

Suppose the exterior sum differs from a constant by
at most $exp(-R)$ on the branch disk. We prove that
all $abs(a_l)<=exp(-R+P)$ there for $l!=i,j$.
Use the expansion of
$
    sum_(l!=i,j) d_l (rho_l+(U-V)/(2 Delta))
                       (1+alpha_l U+mu_l V)^(-3/2)
$
minus the constant, with $U=u$, $V=c u+Z$. The
constant can be taken bounded by $E$ by evaluation at
the center. Interpolate in $Z$ exactly as on pages
six and seven. Both interpolating series have small
coefficients through degree $2N$, of size at most
$exp(-R+P)$. We explain how to recover all the
positive-degree moments without knowing $A(1)$.

#pagebreak()
= Recovering positive moments

The homogeneous part of degree one in $U,V$ has
coefficients
$
 -3/2 D(alpha)+A(1)/(2 Delta) &= -3/2 rho_i A(alpha), \
 -3/2 D(mu)-A(1)/(2 Delta) &= -3/2 rho_j A(mu).
$
Indeed $z_l alpha_l=z_i alpha_l-1/Delta$ and
$z_l mu_l=z_j mu_l+1/Delta$. The unknown zeroth
moment cancels. These coefficients are small by
taking the coefficients of $u$ in the constant
interpolant and of $1$ in the linear interpolant
and undoing the linear coordinate change.

Proceed by degree $2<=m<=2N$. For degree $m$
take the coefficients of $u^m$ and $u^(m-1)$ in
the two interpolants respectively. The terms from
$Z^q$, $q>=2$, involve only lower homogeneous degrees
by page seven. Thus, up to already controlled terms,
the two coefficients are
$
         binom(-3/2,m) D(lambda^m), quad
         m binom(-3/2,m) D(mu lambda^(m-1)).
$
Indeed the factor $(U-V)/(2 Delta)$ uses moments of
$A$ one degree lower. In degrees at least two these
are positive-degree moments. The entire homogeneous
part of degree one was already controlled.

Relation (5) is equivalent to
$alpha mu=-(alpha+mu)/Delta^2$. For degree two the $A(1)$ terms in $D(alpha)+D(mu)$
cancel, so this controls $D(alpha mu)$ as well. Every
mixed monomial reduces to lower degrees without a constant.
Thus the last two moments give, modulo lower terms,
$D(alpha^m)+c^m D(mu^m)$ and $c^(m-1)D(mu^m)$.
In turn $D(alpha^m)$ equals $rho_i A(alpha^m)$
plus $A(alpha^(m-1))/(3 Delta)$, and likewise for
$mu$ with $rho_j$ and a minus sign. This completes
the induction, with the costs of page eight since
$abs(c)^(-m)<=exp(C N L)$. Interpolate at the
separated nonzero $mu_l$ using polynomials divisible
by $X$ to recover the $d_l$. This proves the claim.

#pagebreak()
= The two internal amplitudes

Return to (13). The exterior estimate gives a lower
bound $exp(-P)$ for the supremum of $abs(t^10 W)$
for the exterior sum alone at $eta=0$ with maximum
exterior amplitude one. Indeed the conversion to a
constant comparison on a smaller disk is exactly
page nine. Fix the absolute exponent in this lower
bound first. Then choose $C$ in the prescription for
$eta$ so large that the bound survives up to a factor
two, by the same upper estimate $E abs(eta)$ as on
page seventeen. This step involves no lower bound
on any difference of strength moduli.

Suppose for the full test the supremum in (9)
is at most $exp(-R)$. The two principal coefficients
of orders minus three and minus one are
$
   (rho_i+eta v_0) a_i+(rho_j+eta v_0) a_j w_0^(-3), \
   ((1-c)/(2 Delta)+eta (1+c)/(4 v_0))
                        (a_i+a_j w_0^(-3)).
$
For $eta=0$ under (2) the first factor of the second
line has modulus at least $1/E$. For the chosen
nonzero $eta$ it has modulus at least $exp(-P)$,
now allowing $P$ to depend on the fixed $C$.
Indeed when $c$ is real it is positive, the two
summands are real and purely imaginary respectively,
and the second has modulus at least $eta/E$.
For nonreal $c$ its argument is $plus.minus 2 pi/3$,
so the first summand is bounded away from zero and
the other is negligible.

Since $rho_i-rho_j=Delta/3$, page nine gives
$abs(a_i),abs(a_j)<=exp(-R+P)$. Remove both terms
and apply the stable exterior estimate. This forces
all amplitudes to be at most $exp(-R+P)$, proving
(9) by normalization. The same count and transfer
as on pages eleven to thirteen complete (1) for
this family. The argument still leaves open arbitrary
simultaneous position and strength errors.

#pagebreak()
= A strength profile with arbitrary scales

Keep the data on page one, without (2). Let the nearby
sites remain paired by reflection. The upper charges
are free. Allow the lower charges to differ from
cancellation by a real multiple of a vector $d$ with
$
 max_l abs(d_l)=1, quad (xi+eta z_l) d_l=lambda c_l,
                       quad xi^2+eta^2=1 .                        quad (14)
$
Here $xi,eta,lambda$ are real and can vary with the
perturbation. Use the original
$z_l,c_l$. This includes a change at one lower member
when a denominator vanishes. The same conclusion (1)
holds with common neighborhoods for the whole class.

Put $Q=s^2+v^2+b^2$ and
$
  f=sum_l d_l/r_l, quad D_k=sum_l z_l^k d_l/r_l^3
                quad (k=0,1), quad J=xi D_1-eta D_0 .
$
On $H=0$ we have $xi D_0+eta D_1=0$. Consequently
$
      dif f=D_1 dif s-D_0/2 dif Q
             = J/2 dif(2 xi s+eta Q).                            quad (15)
$
The coefficients of the normal sum $J$ cannot be
within $1/E$ of any common multiple of the $c_l$,
for a sufficiently large choice of $E$. Indeed invert
the rotation from $(D_0,D_1)$ to $(lambda H,J)$.
Such an approximation with error $epsilon$ would give
$
        abs(d_l-a c_l)<=epsilon, quad
        abs(z_l d_l-b' c_l)<=epsilon
$
for some scalars $a,b'$ and every $l$. Subtraction
gives $abs(z_l a-b')<=2e^L epsilon$, hence
$abs(a)<=4e^(2L) epsilon$ by separation, contradicting
the normalization for small enough $epsilon$.

#pagebreak()
= Counting through the factorization

Subtract the multiple of $H$ killing the first
numerator of $J$. After this subtraction the maximum
of the numerator moduli divided by $abs(c_l)$ is
between $1/E$ and $E$. Hence (3) and (9) give
$
                 sup abs(t^3 J)>=exp(-P)
$
on any sufficiently small fixed disk as on page nine.
Indeed an upper bound for this holomorphic function
bounds $t^10 T J$ on the half disk by Cauchy's
inequality with loss at most $E$.

For $L_0=2 xi s+eta Q$ one has
$
 L_0-L_0 (0)= eta t^2+
     frac(xi+eta z_i,Delta)((1-c)t^2-B(t)).
$
Here $B(t)$ is the branch function of page three. If $abs(xi+eta z_i)$
is below a sufficiently small $1/E$, then $abs(eta)$
is bounded away from zero by normalization, and the
quadratic coefficient has modulus bounded away from
zero. Otherwise the odd part gives a lower bound
$exp(-P)$ for the supremum of the increment by (7).
In either case the supremum of $frac(dif L_0,dif t)$ is
at least $exp(-P)$ by integration.

Each factor just estimated is bounded above by $E$.
Use the mean estimate of page six on each, with
the lower bounds on the inner half. By (15)
$
         t^10 T f= t/2 (t^6 T t)(t^3 J) (dif L_0)/(dif t) .
$
Thus its boundary mean log modulus is at least $-P$.
This proves (9) even when the principal parts of $f$
cancel. Apply pages eleven to thirteen with the
normalized strength differences. All limiting vectors
still satisfy (14) by compactness, as $abs(lambda)<=2e^L$.
This proves the asserted uniformity.
