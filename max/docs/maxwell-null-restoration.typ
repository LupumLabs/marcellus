#set document(title: "Null lines, harmonic gradients and two separated pole depths")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 14.0pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let inv = link("maxwell-jet-invariant.typ")[real jet test]
#let prod = link("maxwell-jet-product.typ")[product estimate]
#let clear = link("maxwell-jet-clearance.typ")[small charge estimate]
#let tiers = link("maxwell-jet-tiers.typ")[jet tiers]
#let grad = math.nabla
#let dd = math.partial
#let tr = math.op("Tr")
#let pol = math.op("poly")
#let ii = math.upright("i")

= Detecting a transverse jet on null lines

A complex harmonic potential can have a whole
surface of critical points. For example a square
of a null linear form is harmonic. A lower bound
on some Taylor coefficient of the gradient alone
does not rule this out.

We give a quantitative criterion. On every null
line through the center, require a coefficient
of the gradient to be large. Then some complex
plane carries a large transverse minor in the
sense of the #prod. The loss in jet order is
polynomial. Requiring a coefficient of a certain
cross product on each line also gives uniform
tests for all single contacts as in the #inv.
This stronger condition is detected by one
polynomial vector of the low order jet.

For a Coulomb sum, two sufficiently different
pole depths can force this cross product condition.
One pole is deep enough to be detected by the
given derivatives, the second much deeper still.
Up to three small denominators may be present.
The deep poles can have arbitrary complex phases.

These are local results in ordinary coordinates.
The proofs do not use a lower bound on the
gradient or its Jacobian at the center. They
do not alone count equilibria.

#pagebreak()
= The line and plane tests

Write $F=grad V$ at the origin in $CC^3$, with $V$
holomorphic and harmonic. Use bilinear dots and
cross products and Hermitian norms. The null
directions are
$
             cal(N)={n:n dot n=0, norm(n)=1}.
$
Use ordinary monomial coefficients. Take $k>=1$
and put
$
 m=k+2, quad D=10^12 m^12, quad d=4m D, \
       K=binom(2d,2), quad Q=K(K+6).
$
Suppose the field coefficients through order $Q$
have modulus at most $exp(A)$, $A>=1$. At
precision $J>=1$ the line test requires
$
  max_(0<=r<=k) norm([t^r] F(t n)) >= exp(-J)
                               quad (n in cal(N)).            quad (1)
$
The cross test uses $n times F(t n)$ in the
same inequality. It implies (1).

For a list of germs $U$ and a real orthonormal
two-frame $E$, use the matrix with columns
the coefficients through order $Q$ in $y$ of
$
               y^beta U_l (E y), quad abs(beta)<=Q .
$
Here $y$ has two variables. A *plane bound* means
some such frame with a minor of size
$binom(Q+2,2)-K$ of modulus at least
$
                       exp(-m^C (A+J))                       quad (2)
$
for a varying absolute constant $C$. We can require
the rows to be all those of degrees $2d-1,...,Q$.
A polynomial grid of real frames suffices, by
page six of the #prod.

#pagebreak()
= Results for harmonic jets

*Plane theorem.* Under (1) we have the plane bound
for $F$ itself. Under the cross test we also have
the plane bound for
$
                    (G, (b+h) times F(h)), \
        G(h)=(b+h) dot (b+h), quad norm(b)<=exp(A) .         quad (3)
$
It holds for every such $b$, with possibly different
frames. The first list can in particular use a
complex harmonic gradient with no reality assumption
on any coefficient.

*Polynomial test.* There is a polynomial vector
$N(F)$ in the coefficients through degree $k$ only,
of degree at most $m^C$. If those coefficients are
bounded by $exp(A)$, then
$
             norm(N(F))<=exp(m^C A) .
$
The cross test implies $norm(N(F))>=exp(-m^C (A+J))$.
Conversely $norm(N(F))>=exp(-J)$ implies the cross
test with $m^C (A+J)$ in place of $J$.
Only the application of the plane theorem needs
bounds on the higher orders and harmonicity.

We first prove the plane theorem for the field.
The argument is quantitative even for a nearly
repeated critical branch. On a small patch where
the gradient is tiny on such a branch, the
Laplacian forces an approximate characteristic
equation for its graph. Integrating that equation
for a short time gives a nearly straight null
line *at a nearby point*. Translating its low
jet back to the center will suffice.

#pagebreak()
= Choosing a first variable

Truncate $V$ through degree $Q+1$ and subtract
its constant. This leaves all required jets
unchanged and preserves harmonicity. Its coefficients
are bounded by $exp(A)$ by integration. Write
$P$ for variable upper bounds $m^C (A+J)$ and
call a lower bound *visible* if at least $exp(-P)$.
There will be a fixed number of increases of $C$.
In particular $Q$ is polynomial in $m$, independent
of the precisions. All derivatives of bounded
order on fixed balls have upper bounds $exp(P)$.

By (1) some coefficient of $F$ through degree $k$
is visible, using monomial expansion. Thus some
positive degree term of $V$ through degree $k+1$
has a visible coefficient. It has visible modulus
at a real unit vector. Indeed tensor interpolation
in the real cube by equally spaced nodes costs
$exp(O(m log m))$ in coefficient sums, and
homogeneity transfers to the sphere.

Take this direction as first axis and use real
orthonormal coordinates $(u,y)$, $y in CC^2$.
In $V_u (u,0)$ some coefficient through degree
$k$ is visible. Choose a small visible radius $r$
on which one such term dominates the sum of
all other terms by a factor at least two.
As on page eight of the #prod, vary $-log r$
to avoid all pairwise ties among the first $k+1$
nonzero or zero positions, ignoring zero entries.
Intervals of length $2B$ per pair suffice to
give ratios at least $exp(B)$. Take $B$ larger
than the preceding logarithmic bounds and begin
at $-log r>=2B$ to control all higher terms.

#pagebreak()
= The nearby roots

Thus $V_u$ has a visible modulus lower bound
on $abs(u)=r$ for $norm(y)_infinity<=delta$
with $delta>0$ visible. Its number of roots
in the disk is a fixed $p<=k$, by Rouché.
If $p=0$, $V_u (0,0)$ has visible modulus by
the minimum principle and the plane bound follows
using the unit as on page ten of the #prod.

We can take $r,delta$ so small that throughout
this cylinder a *fixed* derivative $dd_u^j V$
of order $1<=j<=k+1$ has visible modulus, by
the choice of axis and the derivative bounds.
Also take them small enough that translating
the coefficients in (1) to any point of this
cylinder changes them by less than $exp(-J)/4$,
uniformly in unit directions. The coefficient
norms and degrees bound these translation
derivatives by $exp(P)$. The requirements on
$r$ are imposed before selecting its dominant
term, then $delta$ is chosen.

Choose a much smaller visible number $rho>0$.
Require $rho<delta^3/100$ and make $1/rho$ larger
than all preceding size and inverse visibility
bounds, including those on fixed balls for
derivatives through order $k+2$, and larger than
$10^6 (Q+2)^10$. We will show that for some
$norm(y)_infinity<=rho$ we have
$
        norm(grad V(u,y)) >= rho^D
               quad "at all the" p "roots of" V_u .          quad (4)
$
In this statement roots are always taken inside
the chosen disk. The bound depends on $rho$ but
the power $D$ does not.

#pagebreak()
= A patch of holomorphic roots

Assume (4) false. There is a bidisk of radius
$a>=rho^2$ in the $rho$ bidisk in which the roots
of $V_u$ are holomorphic functions, allowing
repetitions. Here is a verification without any
height assumption on its discriminant.

Take the product of distinct irreducible polynomial
factors of $V_u$ involving $u$. Its leading coefficient
times its discriminant in $u$ is a nonzero polynomial
in $y$ of degree at most $4(Q+1)^2$. Factors
independent of $u$ have no zero in the working
bidisk, by the circle bound. If the polynomial
in $y$ has degree $b$, take a point of maximum
modulus on the closed bidisk of radius $rho/2$.
On enlarging the radius by the factor
$1+1/(b+1)$ its maximum increases by at most
$exp(1)$, by applying the one-variable polynomial
bound on radial disks. Cauchy gives a zero-free
bidisk at the point of radius $c rho/(b+1)$
for an absolute $c$ (one may take $1/100$).
This proves the assertion by simple root
continuation on a simply connected bidisk.
The boundary $abs(u)=r$ separates the required
roots throughout.

On the concentric bidisk of radius $a/4$, a
single holomorphic root $lambda(y)$ has gradient
norm below $rho^D$ on a subset of volume fraction
at least $1/p$. We mean the gradient of $V$
evaluated on its graph. By the submean inequality,
on that whole smaller bidisk
$
     norm(grad V(lambda(y),y)) <= rho^(D/(32m)).              quad (5)
$
Indeed take the log norm on bidisks of radius
$a/2$ centered there. Each contains the subset
with volume fraction at least $1/(16p)$, and
the remaining upper bound is $log(1/rho)$.

#pagebreak()
= The characteristic equation

Write $s=u-lambda(y)$ and
$
    V(lambda(y)+s,y)=sum_(l>=0) A_l (y) s^l, \
               b=1+grad lambda dot grad lambda .
$
Here derivatives on the right are in $y$.
The polynomial sum is finite, $A_1=0$, and
$norm(grad A_0)<=rho^(D/(32m))$ by (5).
The Laplacian becomes
$
     b dd_s^2 -2 grad lambda dot grad_y dd_s
                      -(Delta lambda) dd_s + Delta_y .
$
Consequently
$
  b (l+2)(l+1) A_(l+2)
      &=2(l+1) grad lambda dot grad A_(l+1) \
      &quad +(l+1) Delta lambda A_(l+1) - Delta A_l .         quad (6)
$

Put $M=1000m^2$. On the concentric bidisk of
radius $a/8$ we claim
$
                            abs(b)<=rho^M .                  quad (7)
$
On radius $a/6$ the first two derivatives of
$lambda$ and the first derivatives of $b$ are
at most $rho^(-10)$ by Cauchy and $a>=rho^2$.
If (7) fails, on a bidisk of radius $rho^(M+20)$
about a violating point we have
$abs(b)>=rho^(M+1)$.
Use (6) there through $l=k-1$. Subtracting
a constant makes $A_0$ bounded by $rho^(D/(40m))$
on that bidisk by (5). This does not change
the recurrence.

#pagebreak()
= Integrating the equation

Shrink the last bidisk in $m$ equal steps to half
its radius. Per step the first two derivatives
cost at most $rho^(-3(M+20))$ by Cauchy.
Including division by $b$ and all factors on
the right of (6) costs at most $rho^(-10(M+20))$
per step. Starting with $A_0$ after subtraction
and $A_1=0$ gives
$
      abs(A_j)<=rho^(D/(40m)-10m(M+20))
                                   quad (1<=j<=k+1) .
$
This contradicts the chosen visible $u$ derivative
since $1/rho$ dominates the factorials and inverse
bounds. This proves (7).

Let $y_0$ be the original patch center. Integrate
the holomorphic equation
$
         y'(t)=grad lambda(y(t)), quad y(0)=y_0 .
$
It has a solution for $abs(t)<=rho^30$ staying
within $rho^10$ of $y_0$, by the contraction
principle on the integral equation using the
derivative bounds above. On this smaller region
Cauchy applied to (7) gives
$norm(grad b)<=rho^(M-5)$. Along the solution
$
   frac(d,d t) grad lambda(y(t)) = frac(1,2) grad b(y(t)), \
              frac(d,d t) lambda(y(t))=b(y(t))-1 .
$
Thus $(lambda(y(t)),y(t))$ lies within
$rho^(M-10)$ of the line through
$X_0=(lambda(y_0),y_0)$ in direction
$(-1,grad lambda(y_0))$, at the same time $t$.

#pagebreak()
= A null line and a contradiction

By (7) the first component of that direction
can be changed by at most $2 rho^M$ to make
its bilinear square zero, taking the square
root near $-1$. Its Hermitian norm is at least
$1/2$. On normalizing it we obtain a unit null
direction $n$ such that
$
    norm(grad V(X_0+t n)) <= rho^(M-20)
                     quad (abs(t)<=rho^30/2) . quad (8)
$
Indeed compare at time $t$ divided by the norm
before normalization and use (5), the line error
and the derivative bound $1/rho$ on a fixed ball.
Cauchy through order $k$ contradicts (1) translated
to $X_0$, since $M-20-31k>1$ and we chose
$rho$ sufficiently small. This proves (4).

= A finite map on a plane

Choose a $y$ as in (4) and write it as $t_0 e$
with $e$ a unit vector, $abs(t_0)<=2rho$.
For zero $y$ take any such $e$. On the plane
$(u,t e)$ put $f=V_u$ and choose a bounded linear
combination $g$ of the other two derivatives
of $V$ with
$
          abs(g)>=rho^(D+1)
                   quad "on all roots at" t_0 .
$
This follows by independent coefficients uniform
on unit disks. At each root one coefficient
multiplies a value of modulus at least $rho^D/2$.
The excluded disks have total probability at most
$4p rho^2<1$.

#pagebreak()
= Counting the sheets

Use the product of $g$ over the $p$ roots
of $f$ at $t$, counted with multiplicity. It is
holomorphic on $abs(t)<delta$ and bounded by
$rho^(-2p)$ there. As on page eleven of the
#prod, symmetric functions of bounded holomorphic
values on a proper finite family are holomorphic,
by removability and conservation of number.
At $t_0$ the product has modulus at least
$rho^(p(D+1))$. Its Taylor tail above order
$d=4m D$ there is at most
$
                   2rho^(-2p) (4rho/delta)^(d+1)
$
by Cauchy. This is below half the lower bound
by the choice of $rho$. Some coefficient through
degree $d$ is therefore visible.

Apply the dominant term argument of page four
to this series, estimating its tail on radius
$delta/2$ by Cauchy. There is a circle of visible
radius inside that disk on which the product
has visible modulus and inside which it has at
most $d$ zeros. For precision, the weighted
winning term at radius $sigma$ is at least
$exp(-P) sigma^d$. The tail there is bounded by
$2 rho^(-2p) (2sigma/delta)^(d+1)$, so taking
$-log sigma$ initially large of size $P$ suffices.

The same lower bounds up to a factor two persist
when making a sufficiently small constant change
in both targets, with visible allowed size.
Use the circle bound for $f$ first, then Cauchy
in the targets for the holomorphic product. Thus
$(f,g)$ is a proper finite map on this bidisk over
a target ball of visible radius, with degree at
most $d$.

#pagebreak()
= Passing to high rows

For the degree assertion, at each $t$ separate
the points of the first fiber by small neighborhoods.
Each point satisfying the second equation as
well contributes a zero of a local product in $t$.
The total number of distinct points is at most
the zero count of the product. Move to a regular
target to get the multiplicity bound by conservation
of local degree.

We recall the final step from pages fourteen and
fifteen of the #prod. If $(f,g)$ at zero is outside
the half target ball, an entry has visible constant
coefficient. Otherwise, in each coordinate take
the monic characteristic polynomial on the fibers
of this finite map. The degree is at most $d$ and
the coefficients are holomorphic in the targets
with bounds $exp(P)$. Substituting the actual
targets gives zero near the center. By integration
in the targets back to zero this expresses each
coordinate polynomial at target zero as a combination
of $f,g$ with multiplier jets bounded by $exp(P)$
through degree $Q$, by Cauchy on the target ball.
The same bound holds after replacing $f,g$ by
their expressions in field components.

These two pure variable relations give all the
required high rows with a visible minor, by the
scaling and inversion on pages eight and nine
of the #prod. The plane has a Hermitian orthonormal
frame in complex coordinates. Pages five and six
of the same note give a real frame with the same
rows and visible modulus. This proves (2) under (1).

#pagebreak()
= The single contact list

Suppose the cross test holds. If $abs(b dot b)$
has a visible lower bound, (3) contains a unit
with visible constant. We give the remaining argument
first with the constant removed and the linear
coefficient exactly null. Thus write
$
               G=2b dot h+h dot h, quad b dot b=0 .
$
At $b=0$ take any $n in cal(N)$ and use the plane
$
                    h=v n+w overline(n) .
$
This is a Hermitian orthonormal frame and
$G=2v w$. On $w=0$ the cross part of (3) is
$v n times F(v n)$. Multiply by $v$. Subtracting
multiples of $G$ removes every mixed term. Thus
a pure series in $v$ has a visible coefficient by
degree $k+2$. Interchanging the coordinates gives
the other pure series. These are relations through
degree $Q$ with multipliers bounded by $exp(P)$.
One may truncate the pure series at $k+2$ and
use pages eight and nine of the #prod with
$q=k+2,q_1=Q$. This gives all the required high
rows, discarding extra rows if necessary by
expansion of the larger minor.

The bound just obtained persists when $norm(b)$
is below a sufficiently small visible threshold,
by polynomial substitution and determinant
expansion. Above that threshold write $b=lambda n$,
$norm(n)=1$. In the same plane
$
                        G=2w(lambda+v). quad (9)
$
The parenthesis is a unit whose inverse through
order $Q$ costs at most $exp(P)$ by a geometric
series. This gives the relation for $w$ directly.

#pagebreak()
= Smooth contacts and the polynomial vector

On $w=0$ the cross in (3) is now
$(lambda+v) n times F(v n)$. Divide by the same
unit and remove the terms involving $w$. This
gives a relation with a visible coefficient through
degree $k$ in $v$, and we conclude as before.

For general $b$ change just its first entry by
at most $abs(b dot b)^(1/2)$ to make its square
zero, taking the nearer root. The resulting
minor persists for sufficiently small $abs(b dot b)$
by the same determinant bound, including the
constant term of $G$. Otherwise use the unit case.
This proves the plane theorem.

For the polynomial vector use variables $(n,c)$
in $CC^4$. Take the forms
$
    c, quad n dot n, quad
            "entries of" [t^r](n times F(t n))
                        quad (0<=r<=k) .
$
Homogenize to degree $k+1$ by using all monomial
multipliers of the required degrees. Define $N(F)$
by the coefficient vector of the four-row resultant
of these forms on page ten of the #inv.
The number and the degrees of the forms are
polynomial in $m$, with coefficient bounds
$exp(m^C A)$. The exact common directions of the
first two tests on the unit sphere have $c=0$
and $n in cal(N)$. The lower bound there extends
to a visible neighborhood by the square root
adjustment and normalization, as on page thirteen
of the #inv. Outside use the first two forms.
Equations (11) through (13) there give all claims,
including the converse by evaluation at $(n,0)$.

#pagebreak()
= Two separated depths

Here are sufficient conditions for the cross test
at a complex point. Use local radicals and write
$
 V(h)=-sum_l q_l ((d_l+h) dot (d_l+h))^(-1/2),
     quad F=grad V, \
 G_l=d_l dot d_l !=0, quad
     t_l=-log abs(G_l), quad D_l=-log abs(q_l) .
$
All strengths are nonzero with modulus at most one.
Let $H>=1$ bound the logarithm of the number of
labels, with $norm(d_l)<=exp(H)$.
Suppose that at most three labels are deep,
meaning $t_l>100 H$. For these labels assume
$
     abs(q_l/G_l^(3/2))<=exp(H), \
     abs(d_l dot d_s)>=exp(-H) quad (l!=s " deep"), \
     abs(det(d_l,d_s,d_a))>=exp(-H)
                       quad (l,s,a " distinct deep").        quad (10)
$
With only two deep labels the last condition is void.

*Restoration theorem.* Suppose two labels $i,j$
and numbers $T,R$ satisfy
$
   10^5 H<=T<=t_i<=R, quad D_i<=R .
$
Take an integer $k>=10+8R/T$. Assume
$
          t_j>=10^4 k R, quad
          (k+3/2)t_j-D_j>=10^4 k R .                         quad (11)
$
Then the cross test holds at order $k$ with
lower bound one. Thus the low jet alone restores
the polynomial test on page three with cost
polynomial in $k$ times a logarithmic upper bound
for that jet. The theorem requires no control of
the phase of a strength or radical.

#pagebreak()
= Moments on a null line

Fix $n in cal(N)$. On $h=t n$, crossing the
gradient with $n$ removes the $t n$ numerator.
The squared denominators are affine in $t$.
Hence
$
 S_r &=frac([t^r](n times F(t n)),binom(-3/2,r))
      = sum_l B_l sigma_l^r, \
 B_l &=q_l (n times d_l)/G_l^(3/2),
       quad sigma_l=2(n dot d_l)/G_l .                         quad (12)
$
The generalized binomial coefficient has modulus
at least one. For $0<=r<=k$ the nondeep terms
together have norm at most $exp(200(r+1)H)$,
by the elementary bounds. For the deep terms
we have $norm(B_l)<=exp(2H)$.

First suppose $abs(n dot d_i)<=exp(-20H)$.
Then $n$ is within $exp(-6H)$ of the complex
span of $d_i$. To see this use the Hermitian
orthonormal basis $n,overline(n),e$ with $e$
a real unit vector perpendicular to the real
and imaginary parts of $n$. In
$
                     d_i=a n+b overline(n)+c e
$
we have $b=n dot d_i$ and $c^2=G_i-2a b$,
so $abs(c)<=exp(-9H)$. The pair bound in (10)
implies $norm(d_i)>=exp(-2H)$, giving the claim
by division by $a$.

In particular $abs(n dot d_j)>=exp(-4H)$ by (10).
If a third deep label $l$ occurs, also
$
                    abs(det(n,d_j,d_l))>=exp(-4H)
$
by the same substitution. In these estimates one
can use $abs(a)<=exp(H)$ and the error in
$d_i-a n$ bounded by $2exp(-9H)$.

#pagebreak()
= The highest moment

With a third label $l$, pair $S_k$ bilinearly
with $d_l$. This kills the $l$ term and the
pairing with $n times d_j$ has modulus at least
$exp(-4H)$. Without a third label use the norm
directly. Indeed $norm(n times d_j)>=abs(n dot d_j)$
by the perpendicular component argument on
page six of the #inv. Thus after dividing the
functional by its norm if necessary the $j$
term has size at least
$
                  exp((k+3/2)t_j-D_j-6(k+1)H) .
$
The $i$ term costs at most
$exp(2H+k(R+2H))$. The nondeep terms have the
bound on the previous page. By (11) this proves
$norm(S_k)>=1$.

Now suppose $abs(n dot d_i)>exp(-20H)$.
Take $r=ceil(4 R/T)$, so $r+1<=k$. The $i$ term
has a large scalar coefficient in front of
$n times d_i$,
$
     abs(q_i sigma_i^r/G_i^(3/2))
          >= exp(-R+r(t_i-20H)) >=exp(2R) .                 quad (13)
$
Here $r<=5R/T$, and the inequality on $T$
leaves room for all nondeep terms.

If $abs(sigma_j)>=exp(3R)$ take
$
                         S_r-S_(r+1)/sigma_j
$
to eliminate $j$. This multiplies the scalar in
(13) by a factor of modulus at least $1/2$ since
$abs(sigma_i)<=exp(R+2H)$. The new nondeep error
is at most $2exp(200(r+2)H)$.

#pagebreak()
= A small effective frequency

If $abs(sigma_j)<exp(3R)$ simply use $S_r$.
Now $abs(n dot d_j)<=exp(3R-t_j)$. In the same
null basis as on page fifteen, $d_j$ has its
last two entries bounded by
$exp(3R-t_j/2)$, by $d_j dot d_j=G_j$.
Thus by (10) the unwanted $j$ term has norm at most
$
                    2 exp(H+3(r+1)R-t_j/2) <=1 .
$
In either case we have the $i$ term of (13),
possibly with a factor of modulus at least $1/2$,
and errors of norm at most $exp(R/4)$ apart from
a possible third deep label $l$.

To handle that label put $p=n dot d_i$ and
$w=(n times d_i)/p$. Then
$
 w dot w=-1, quad norm(w)<=exp(21H), \
                d_l=a n+b d_i+c w .
$
This is a basis since $p!=0$. We have
$
 b=(n dot d_l)/p, quad c=-w dot d_l, \
        G_l=b(2d_i dot d_l-b G_i)-c^2 .
$
In particular $abs(b)<=exp(21H)$, $abs(c)<=exp(22H)$,
and by (10) and the size of $t_i$,
$
                abs(b)<=exp(H)(abs(G_l)+abs(c)^2) .           quad (14)
$
Indeed $abs(2d_i dot d_l-b G_i)>=exp(-H)$.
This controls the projection even when $n$ is
very close to the direction of the third pole.

#pagebreak()
= The third pole

If $abs(c)<=abs(G_l)$, (14) gives
$abs(sigma_l)<=exp(5H)$. Its contribution, even
in the difference of moments, has norm at most
$2exp(2H+5(r+1)H)$. Since
$norm(n times d_i)>=abs(p)>exp(-20H)$,
the $i$ term dominates by (13).

Otherwise (14) gives
$
       norm(n times d_l)<=exp(50H) abs(c), \
       abs(det(n,d_i,d_l))=abs(p c).
$
For the first inequality use
$n times d_l=b(n times d_i)+c(n times w)$
and $abs(c)<=exp(22H)$. The cross product of
$n times d_i$ and $n times d_l$ is a multiple
of $n$ with modulus of the multiplier $abs(p c)$.
Consequently the distance of the first vector
to the complex span of the second is at least
$exp(-70H)$. Here the norm of the cross product
of two complex vectors equals the product of
the norm of one and the Hermitian distance
of the other to its span, by the Gram identity.

Projecting out the third term therefore leaves
norm greater than three after the errors.
The same conclusion is immediate with no third
deep label. Since we used either a single moment
or a combination of two with coefficients of
modulus at most one, some $norm(S_s)>=1$ for
$s<=k$. This proves the restoration theorem.

#pagebreak()
= Bounds on the transition

For clarity, suppose the largest value
$
                   B=max_l ((k+3/2)t_l-D_l)
$
is positive. At the given point, the coefficients
of $F$ through degree $k$ are then bounded by
$
                     exp(B+C(k+1)H) .                         quad (15)
$
Indeed expand the denominator as a power of
$1+(2d_l dot h+h dot h)/G_l$. Each term uses at
most $k$ additional inverse factors and binomial
coefficients and coefficient sums bounded by
$exp(C(k+1)H)$. If $t_l<=0$ there is no increase
from the inverses. This proves (15), including
summation over the labels.

Thus whenever the earlier pole $i$ meets the
hypotheses on page fourteen and
$
                     B>=10^4 k(k+2) R ,
$
a maximizing label $j$ satisfies (11) since
$D_j>=0$. We may use (15) in the low jet test
and have
$
   -pol(k)(B+H) <= log norm(N(F)) <= pol(k)(B+H) .
$
These estimates work on an interval of $B$,
including when the maximizing label changes.
The higher order estimates needed to obtain
actual transverse rows may still cost the full
logarithmic depths. In particular (15) must
not be used unchanged beyond order $k$.

#pagebreak()
= Checking the ordinary geometric inputs

One setting for (10) is a subset of the active
charges of the #tiers on actual lifts, using
ordinary rather than inverted squared distances.
We record the elementary checks. Suppose the site
norms are at most two, the center $x$ has norm
at most $exp(h)$, the number of sites and strength
magnitudes are at most $exp(h)$, and real site
gaps are at least $exp(-h)$, with $h>=1$.
Take $d_i=x-p_i$. At any label with
$abs(G_i)<=exp(-10h)$ no special lower bound
on the length of $d_i$ alone is needed.

For any two such labels
$
  2 d_i dot d_j=G_i+G_j-norm(p_i-p_j)^2
$
has modulus at least $exp(-2h)/2$.
For three, the Gram determinant has leading
term $2(d_i dot d_j)(d_j dot d_l)(d_l dot d_i)$.
If the three depths exceed $100h$, the other
terms are negligible since they contain a
diagonal entry and all vectors have norms at
most $exp(3h)$. Thus the determinant of the
three vectors has modulus at least $exp(-10h)$.
For two the bilinear Gram matrix is invertible
with the same type of bounds.

Suppose at most three squared distances have
depth above $100h$, and the full field sums to
zero for the chosen complex strengths. If two
or three have depth above $100h$, move all other
terms to the other side. Its norm is at most
$exp(160h)$. Inverting the Gram matrix gives
$
                  abs(q_i/G_i^(3/2))<=exp(300h)
$
at the deep labels, where $q_i$ now denotes
the actual strength.

#pagebreak()
= Scope

In this last setting use $H=400h$ and apply the
restoration theorem to a sublist retaining two
poles satisfying its thresholds. Keep the full
array normalization. More generally the retained
magnitudes may be at most one and at most
$exp(100h)$ times the actual magnitudes. Then
(10) follows from page twenty since a deep label
for $H$ is deep there as well. Normalizing a
sublist independently need not preserve (10).

In the #tiers the frozen magnitudes are at most
one and at most $2n$ times the actual ones by the
box before (5) there. Enlarge $h$ to include $log(2n)$ and the
log bounds on $z$ and $1/u$, $u=z dot z$, before
testing the two thresholds. This bounds $x=p_1+z/u$
after a further absolute factor in $h$. The
four-column margin gives at most three very small
squared distances as on page four there, taking
$h$ also large compared with the logarithmic margin.
Indeed the inverted squares are the ordinary
ones multiplied by $u$.

The presence of a second pole in the restoration
argument has mathematical content. In complex
coordinates $a,b,c$ with squared length $s=a b+c^2$,
use $u=a$, $v=c/a$ near a point where $a!=0$.
Then
$
                E=u^(-1/2) h(s/u)
$
is harmonic for arbitrary holomorphic $h$ of one
variable, by applying $4 dd_a dd_b+dd_c^2$.
Choose a branch and a nonzero value $w_0$ near
zero. With $h$ the negative linear Taylor
polynomial of $q w^(-1/2)$ at $w_0$, the potential
$
                        E+q s^(-1/2)
$
has critical surface $s=w_0 u$, since its factor
as a function of $s/u$ has a double zero there.
On the ball of radius $1/4$ about $(1,w_0,0)$,
$E$ is holomorphic with supremum norm
$O(abs(q) abs(w_0)^(-3/2))$. Hence we can make any
prescribed finite jet small by taking $q$ small
in terms of $w_0$ and the order, by Cauchy.
This example is local. It makes no assertion
about realizing $E$ by a fixed set of physical
charges.
