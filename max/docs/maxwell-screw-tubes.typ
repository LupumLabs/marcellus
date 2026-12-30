#set document(title: "A screw motion of a transverse harmonic test")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let st = link("maxwell-sheared-tubes.typ")[shear theorem]
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let tw = link("maxwell-transverse-width.typ")[transverse width theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let card = math.op("card")
#let grad = math.nabla
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= From vertices to the whole set

For a shrinking tube in three dimensions
the #st gives an obstruction to the
failure of a positive harmonic moment
bound. At many axial contacts a compact
set of transverse positions must have
polygonal convex hull. The limiting
count has a positive atom at each
vertex at the relevant weight level.

We prove that the *whole set is finite*,
and each point requires such an atom.
In particular an infinite sequence
approaching a single vertex, or a
continuum inside a triangle of large
atoms, is excluded. There is no condition
on the number of components of the set,
on their diameters or on the rate of
convergence. The argument is on paper.

The earlier test moves positions along
a supporting line. Here the motion is
around an arbitrary exterior point,
with angle proportional to the axial
displacement. This lets us work on a
supporting circle. The quantitative
point is to keep the lower bound on
the necessary atom independent of the
radius and location of the circle.

#pagebreak()
= The moment problem

Use the hypotheses of the #st. In detail
take at most $n$ real positions $a_i$
of norm at most one in three dimensions
with positive weights $w_i$ of sum one.
In moving orthonormal coordinates the
tube list has
$
 a_i=(t_i,h Y_i), quad norm(Y_i)<=C, quad
                 1/n<=h=h_n<=n^(-1/2-epsilon)
$
with fixed $C>=1$, $0<epsilon<1/2$.
For each remaining label allow weight
at most $exp(-gamma n log n)$ or distance
at most $n^(-gamma)$ from one of finitely
many centers $(c_l,0)$ with $abs(c_l)<=1$,
including zero. The number is bounded
but the centers may move. Assume
$abs(t_i)>=c$ and $w_i>=exp(-C' n)$ at
some label of either list for each large
$n$, with $C'>=1$, $c,gamma>0$ fixed.

For complex bilinear product and
Hermitian norm put
$
  M_j=sup_(z dot z=0,norm(z)=1)
                   abs(sum_i w_i (z dot a_i)^j).
$
We seek integers
$
             1<=j=o(n), quad M_j>=exp(-o(n log n)).          quad (1)
$
If this fails we can pass to a subsequence
with some fixed $0<eta<=1$ and
$
               M_j<=exp(-eta n log n) quad (1<=j<=eta n).   quad (2)
$
Indeed if for each $eta$ the opposite
holds eventually, take $eta$ down to zero
slowly. We work on the subsequence (2).

#pagebreak()
= Marks and contacts

Use (4), (5), (7), (8) on pages two and
five of the #st. Fix $0<kappa<epsilon/4$.
On tube labels put
$
 s_i=w_i^(1/n), quad P_i=frac(1,n) sum_("tube" j)
       log sqrt((t_i-t_j)^2+n^(-2kappa)).
$
Take simultaneous limits of the centers,
of the compact sets of $(t_i,Y_i,s_i,exp(P_i))$
in Hausdorff distance to $K$, and of
$
            frac(1,n) sum_("tube" i) delta_((t_i,Y_i,s_i))
$
weakly to $Xi$. Write $xi$ for its axial
marginal. The finite support reduction
on page six there ensures nonempty tube
lists. Put
$
 H(t)=max{log s:(t,Y,s,w) in K}, quad
          P(t)=integral log abs(t-x) dif xi(x),
$
with $log 0$ and an empty maximum both
$-infinity$. At Lebesgue almost every
$b$ write $mu_b$ for the finite measure
such that as $r arrow.b 0$ the image of
$Xi/r$ under $(t,Y,s) mapsto ((t-b)/r,Y,s)$
converges to $dif u times mu_b$ against
continuous compactly supported tests.
This includes the axial density.

We use the axial contacts on pages
six and seven there, a set of $b$ of
positive length. They have finite
$H(b),P(b)$ and
$
 s_b=exp(H(b)), quad
             cal(K)={Y:(b,Y,s_b,exp(P(b))) in K} !=emptyset .
$
The set $cal(K)$ depends on $b$. We
identify the transverse plane with $CC$.

#pagebreak()
= The result

*Theorem.* At every such contact, $cal(K)$
is finite. There is a number $c_b>0$ such
that
$
                   mu_(b)({(Z,s_b)})>=c_b quad (Z in cal(K)).
                                                               quad (3)
$
Consequently (1) holds, for instance, if
for every choice of the limits on page
three, at almost every $b$ with finite
$H(b),P(b)$ and nonempty $cal(K)$ the set
is infinite or contains any point lacking
the indicated atom. A single permitted
$kappa$ suffices for this test.

Write $Omega$ for the unbounded component
of $CC without cal(K)$. It will suffice
to prove the following statement. For
every
$
 z_0 in Omega, quad abs(z_0)<=C+1, quad
                  rho=dist(z_0,cal(K))>0
$
we have
$
    mu_(b)({(Y,s_b):Y in cal(K), abs(Y-z_0)=rho})>=c_b .       quad (4)
$
In particular only the points actually
in $cal(K)$ are counted. We prove this
with one $c_b$ for all these exterior
points, including arbitrarily small
positive $rho$. Auxiliary parameters
and the stage after which estimates
hold may depend on $z_0$.

The last step will use uniqueness of
the nearest point at almost every
exterior center. It matters here that
$cal(K)$ is held fixed while changing
the auxiliary parameters. This is the
purpose of the marked limit on page
three.

#pagebreak()
= The cylindrical test

For each center in (4) use logarithmic
radius $x=log(abs(Y-z_0)/rho)$ and angle
$theta$ around $z_0$. The set $cal(K)$
lies at $x>=0$. On the axial scale
$delta$ of contact put $u=(t-b)/delta$.
Our motion replaces $theta$ by
$
                  phi=theta+tau u, quad 1<=tau<=2 .
$
In the cylinder this looks like a shear,
but the original harmonic equation now
changes. We construct a field for the
changed equation. To keep its logarithmic
estimate uniform we use two different
representations.

+ Up to an angular frequency of order
  $R=n delta$ we test the original field
  with axial factors $exp(-ii l tau u)$.
  The moment assumption makes these
  fields small in the exterior. Derivative
  vectors implement the change in the
  equation exactly through the orders
  needed.
+ Above this cutoff we construct a
  Green kernel directly on a finite
  cylinder. These modes decay exponentially
  across a fixed interval of log radii.
  We verify its singular part and a
  derivative estimate to recover the
  local residues.

Both parts give a common rate on $x=-1$.
The logarithmic estimate and the cost
of the poles then use disks of fixed size
in the cylinder, regardless of $rho$.
The last step averages in $tau$. It
uses a log integrability property of the
axial marks to justify taking the limit
near a coincident angle.

#pagebreak()
= Fixed contacts and auxiliary thresholds

Here are the precise inputs from pages
six through fifteen of the #st, with
an enlargement of one fixed interval.
Fix $b$ and its stages $M->infinity$,
$D->0$, $M D->0$, $delta=D/M$, taking
$n$ sufficiently large on our subsequence
at each stage. In particular we take
$D log n->infinity$ and can take $delta$
larger than every fixed negative power
of $n$ eventually. We have
$
        frac(1,R) sum_("tube" i) delta_((u_i,Y_i,s_i))
                  -> dif u times mu_b, quad u_i=frac(t_i-b,delta)
                                                               quad (5)
$
against continuous compactly supported
tests.

Let $A>=2$ be any fixed threshold. It
will later be chosen depending on the
center. The construction gives a real
polynomial $g$ of degree at most $eta n/2$,
coefficient sum $exp(O(n))$, with zeros
at all $c_j$ of orders at least $a' n$
for some $a'>0$, and
$
              W_1=max_("tube" i) w_i g(t_i)=exp(O(n)).
$
The last equality is two-sided in the
log. Call a tube label near if
$abs(t_i-b)<=M D$. For $1<=q<=A$ use
$
       I_q={i " near": w_i g(t_i)>=W_1 exp(-q R)} .
$
On the near list $g(t_i)>0$ and
$
           frac(w_i g(t_i),W_1)<=
              exp(o(R)-a R log(1+u_i^2)),                   quad (6)
$
with $a>0$ independent of $A$. Thus
$abs(u_i)<=T_q$ on $I_q$, for example
with $T_q=exp((q+2)/a)$.

#pagebreak()
= Which points are retained

For this use of the #st choose the
integer $W$ on page ten there larger
than $2 T_A$ as well as satisfying the
stated lower bound. Nothing up to that
choice depends on $A$. Choose the root
fraction $lambda$ small after $W$. This
keeps $a$ from (12) there unchanged in
(18) there, which gives (6) here.

The proof on page fourteen there gives
uniformly on $I_A$
$
                dist(Y_i,cal(K))->0, quad s_i->s_b.          quad (7)
$
Indeed $abs(u_i)<=W/2$ and $log Q(t_i)=O(R)$
for the extra polynomial $Q$ there,
allowing constants depending on $A$.
This is all that was required for the
last mark to tend to $exp(P(b))$.
For every $Z in cal(K)$, the matching
label $i_*$ on page fifteen there satisfies
$
 u_*->0, quad Y_*->Z, quad
                 frac(w_* g(t_*),W_1)=exp(-o(R)).           quad (8)
$
These statements use the original $K$
and $mu_b$, independent of $A,W,lambda$.
The polynomial and the selected stages
can depend on them.

We will need the following estimate
with $L=n^(1+2kappa) h$,
$
 lim_(s arrow.b 0) limsup_n frac(1,R)
    sum_(i in I_1, abs(u_i-u_*)<=s)
       (1+log^+ frac(1,abs(u_i-u_*)+1/L))=0 .               quad (9)
$
This is (37) on page twenty-seven there,
using $I_1$ inside the enlarged root
interval. The estimate follows from
matching the marked log and comparing
the cutoff logs, independently of any
rotation of the positions.

#pagebreak()
= Derivative vectors before motion

Take
$
  B=n^(2kappa), quad L=B n h, quad J=floor(n D/8).
$
Then $L->infinity$, $L^2=o(R)$,
$J/R->infinity$ and $J/L>=n^(1/3)$
eventually. On the tube define
$
 v_(i,j)=frac(w_i g^((j))(t_i),W_1 (B n)^j), quad
                    v_i=(v_(i,j))_(j=0)^J .
$
Use Euclidean and induced matrix norms.
For $0<=j<=2J$ we have
$
 abs(v_(i,j))<=cases(
    2^(-j) v_(i,0) quad & "near",
    2^(-j) exp(-n D/3) quad & "otherwise".
 )                                                           quad (10)
$
This is (27) of the #st with no rotation,
using the Cauchy radii $3j/(B n)$ for
$j>0$. In particular $norm(v_i)<=2 v_(i,0)$
on near labels. All extended derivative
entries have bound $exp(O(n))$.

Let $S$ be the upper shift on $0,...,J$
given by $(S v)_j=v_(j+1)$ with zero at
the end. For a matrix $P$ in this space
write
$
 G_(P)(z)=frac(1,2 pi) sum_(j>=0)
 frac((-P^2/4)^j abs(z)^(2j),(j!)^2)
        (log abs(z)-sum_(k=1)^j 1/k).
$
This is the fundamental solution of
$Delta+P^2$ with a unit matrix source.
The series converges with derivatives
off zero. The identity follows by the
radial Laplacian and the leading log
as on page sixteen of the #at. The
series works also for complex $P$.

#pagebreak()
= Modulating the axial weight

Fix a sufficiently small constant
$alpha>0$ depending only on $eta$.
For each integer $l$ with
$abs(l)<=alpha R$ set
$
  k_l=l tau/delta, quad
              g_(l)(t)=g(t) exp(-ii k_l (t-b)),
$
so $abs(k_l)<=2 alpha n$. Use $v_i^l$
for the derivative vectors of $g_l$
with the same normalization. The bounds
(10) hold also for these entries, with
$v_(i,0)$ still real on the right. Indeed
the Cauchy estimates there have extra
factor at most $exp(6 alpha j/B)$,
absorbed in the margin from $3^(-j)$.

To make a polynomial test replace the
exponential by its Taylor polynomial
at $b$ of degree $floor(eta n/8)$.
On $abs(t)<=2$ the error is $exp(-c n)$
for some $c>0$ independent of $l,tau$,
by taking $alpha$ small, using
$j!>=(j/e)^j$. The resulting polynomial
$g_l^*$ has coefficient sum $exp(O(n))$,
degree at most $5 eta n/8$ and the required
zeros at the centers. Use (10) for its
normalized derivatives, with an extra
factor $1+exp(-c n)$ at order zero.
Through $2J$ the entries differ from those
for $g_l$ by at most $exp(-c' n)$, $c'>0$.

Indeed apply the same Cauchy estimates
to $g$ times the error, using (14),
(17), (19) of the #st and its bounds
for $W_1$. On near labels the real
weight before modulation is at most
one in this normalization. Elsewhere
the remote bound applies. At all
higher orders the polynomial version
still has normalized entries at most
$exp(O(n))$.

#pagebreak()
= Exterior estimate before motion

For compact $E subset Omega$ and the
fields
$
 U_q^(l)(z)=sum_(i in I_q) G_(L S)(z-Y_i) v_i^l
$
we claim, uniformly for $abs(l)<=alpha R$
and $1<=tau<=2$,
$
              norm(U_A^l)<=exp(-c_E A R+o(R)) quad "on" E,   quad (11)
$
with $c_E>0$ *independent of* $A$. Here
and below each $A$ is fixed before
taking limits.

We give the details of the moment input.
For transverse $Y$ write $Y_±=Y_1±ii Y_2$
and put
$
 V_m^±(Y)=Y_±^m sum_(k>=0)
        frac(m! (-(L S)^2/4)^k norm(Y)^(2k),k! (m+k)!).
$
Over all tube labels and for a sufficiently
small fixed $a_0>0$ we have
$
 norm(sum_i V_m^±(Y_i) v_i^l)<=exp(-c_1 n D)
                            quad (0<=m<=a_0 n D).           quad (12)
$
As on pages thirteen and fourteen of
the #tw, test in coordinate $0<=j<=J$
the harmonic polynomial
$
 frac((X_±/h)^m,(B n)^j) sum_(k>=0)
       frac(m! (-1/4)^k norm(X)^(2k),k! (m+k)!)
                                  (g_l^*)^((j+2k))(t).
$
Harmonicity follows by cancellation
between successive indices. Degree
is at most $5 eta n/8+m<=eta n$, and
minimum degree in each system shifted
to a center is at least $a'n-j+m$.
This includes the original coordinates
since zero is a center.

#pagebreak()
= Checking the cutoff

The coefficient sum in any of the
indicated systems is at most
$n^m exp(O(n))$, since each derivative
costs at most $n$ and $n^(2k)$ is summed
against $O(1)^k/(k!)^2$. Thus (9) of the
#at and (2) give bound $exp(-c' n log n)$
on the weighted sum of the test since
$m=o(n)$. This still holds on removing
the extra list by the weights or shifted
minimum degrees, and on dividing by $W_1$.

The terms with $j+2k<=J$ give coordinate
$j$ in (12) for the polynomial derivative
vectors. The part $J<j+2k<=2J$ costs
per label at most
$
                   C^m 2^(-J) exp(C L)
$
by (10) and the series. Choosing $a_0$
small gives exponential decay on scale
$n D$. The remaining terms have $k>J/2$,
so by $J/L>=n^(1/3)$, the factorials and
the full derivative bound, their total
cost per label is at most
$
               exp(O(n)-c' n D log n)<=exp(-n).
$
The Taylor replacement in the vector
through $J$ can now be undone with cost
$exp(-c' n+O(L+m))$, changing $c'$ as
needed. Labels and coordinates introduce
only polynomial factors. This proves (12).

On $4C<=abs(z)<=5C$, the expansions on
pages fifteen and sixteen of the #tw
give matrix coefficients of norm at most
$exp(O(L))(2C)^(-m)$ for $V_m^±$ in the
kernel and first derivatives. Thus the
field of all tube labels and its first
derivatives there have size
$exp(-c' n D)$, using (12) and bounding
the angular sums above its cutoff by
$2 n C^m exp(O(L))$.

#pagebreak()
= Continuation at arbitrary fixed rate

On discarding labels outside $I_A$ their
vectors cost $O(exp(-A R))$ each by (10)
and $D/delta->infinity$. On bounded
regions kernel and first derivatives
have the bound
$
       exp(O(L))(1+1/abs(z-Y_i))
$
by the series. Thus on the annulus
the field $U_A^l$ and its first derivatives
are bounded by $exp(-A R+o(R))$. They
are bounded by $exp(o(R))$ on each compact
subset of $Omega$, since (7) holds.

Use pages seventeen through nineteen of
the #tw on disks compactly inside
$Omega$. Explicitly, for the real or
imaginary part $U$ of $U_A^l$ form
$
      F=(U,L^(-1) dz U), quad
               V=log norm((F,exp(-n))).
$
Away from sources $Delta U=-(L S)^2 U$
and $norm(db F)<=L norm(F)$. Hence $V$
has a continuous correction of size
$O(L+L^2)=o(R)$ making it subharmonic
on each fixed such disk. The artificial
component is negligible since $R=o(n)$.

Use finite chains of disks from the
annulus to cover $E$. On each chain
take steps at most $r$ with disks of
radius $4r$ staying compactly inside
$Omega$. The three-circle inequality for
the corrected log transfers a rate $p R$
on radius $r$ to $p R/2$ on radius $2r$,
up to $o(R)$, by the outer bound. The
chains depend only on $E,Omega,C$.
This proves (11), with uniformity in
$l,tau$ and the stated independence of
the constant. The selection of $n$ can
depend on the chains.

#pagebreak()
= The matrix change in a mode

Fix an exterior center as on page four,
and take
$
 E={z:rho e^(-2)<=abs(z-z_0)<=rho e^(-1/2)}.
$
It lies compactly inside $Omega$. From
now on choose $A>=2$ with $c_E A>=2$,
with the larger auxiliary interval on
page seven. Write
$
        d=frac(h tau,delta), quad P_l=L S-ii l d I.
$
We claim for $abs(l)<=alpha R$ and on
$E$ that
$
 norm(sum_(i in I_1) G_(P_l)(z-Y_i)
                         e^(-ii l tau u_i) v_i)
                      <=exp(-R+o(R)).                        quad (13)
$
First $U_1^l$ has this bound, since
$U_A^l$ does by (11), and the difference
uses only labels of value at most
$W_1 exp(-R)$ staying a fixed distance
away. We now change the matrix.

For $lambda=-ii l d/L$ let
$
   (T_lambda v)_j=sum_(p=0)^j binom(j,p) lambda^(j-p) v_p.
$
This matrix has inverse $T_(-lambda)$
by the binomial identity. The product
rule gives
$
                 v_i^l=e^(-ii l tau u_i) T_lambda v_i.
$
Both matrix norms are bounded by
$(J+1)(1+abs(lambda))^J=exp(o(R))$ since
$abs(lambda)<=2 alpha/B$ and $J/B=o(R)$.
Moreover
$
              S T_lambda=T_(lambda)(S+lambda I)
$
through rows $0,...,J-1$, by Pascal's
identity. Thus the negative sign in
$P_l=L(S+lambda I)$ goes with the
negative phase multiplying the source.

#pagebreak()
= End rows and Fourier coefficients

Apply $T_(-lambda)$ to $U_1^l$. Through
row $floor(J/2)$ and kernel series index
$k<=J/4$ the result is exactly the sum
in (13) with the same truncation, by
the preceding row identity iterated
$2k$ times. The tails $k>J/4$ in either
kernel on $E$ cost $exp(-c' J log n)$
per term of the label sum, after the
matrix norm allowance. Indeed the source
distances are bounded above and below
by fixed positive constants here,
$norm(P_l)<=2L$ and $J/L>=n^(1/3)$.
Higher rows of (13) use only entries
$v_(i,j)$ with $j>J/2$ by triangularity,
so cost at most $exp(O(L)) O(2^(-J/2))$
per label by (10). This proves (13).

For $i in I_1$ write
$
  Y_i-z_0=r_i e^(ii theta_i), quad
  x_i=log frac(r_i,rho), quad phi_i=theta_i+tau u_i
$
with angles modulo $2 pi$. Then
$x_i>=-o(1)$ by (7), and $x_i$ are bounded
above with a bound depending on the
center. Set $r(x)=rho e^x$. For low modes
$abs(l)<=alpha R$ define
$
 U_(l)(x)=frac(1,2 pi) integral_0^(2 pi) e^(-ii l theta)
       sum_(i in I_1) G_(P_l)(z_0+r(x)e^(ii theta)-Y_i)
                              e^(-ii l tau u_i) v_i dif theta .
$
This new notation uses a single subscript.
By (13),
$
      norm(U_(l)(x))<=exp(-R+o(R)) quad (-2<=x<=-1/2).          quad (14)
$

#pagebreak()
= The differential equation

For all the low modes we have
$
 (partial_x^2-l^2+r(x)^2 P_l^2) U_l
       =frac(1,2 pi) sum_(i in I_1)
                           e^(-ii l phi_i) v_i delta_(x_i).  quad (15)
$
Indeed use the fundamental solution and
multiply by $r(x)^2$ to pass to log polar
coordinates, which cancels the area
Jacobian on a point source. Taking a
Fourier coefficient gives (15). The
log singularities are integrable even
on a circle through sources.

We will sum $U_(l)(x) e^(ii l phi)$,
supplying the missing high modes with
this same equation. Use the finite open
cylinder
$
 -3<x<3+log frac(2C+2,rho), quad
                     phi in RR/(2 pi ZZ).
$
On this cylinder $r(x)$ has a fixed upper
bound independent of center. Its lower
bound can depend on the center. The low
modes have a bound uniform in $x$ of
$exp(o(R))$ by the series and $norm(P_l)<=2L$.
Indeed one can use
$exp(O(L))(1+abs(log abs(z-Y_i)))$ for
the kernel on the bounded region and
integrate the log in angle. On these
circles that integral is bounded by a
constant depending on the center because
$r(x),r_i$ are bounded below.

The cylinder operator before changing
the radial coordinate is
$
  partial_x^2+partial_phi^2+r(x)^2 (L S-d partial_phi)^2 .
$
Its mode equations are (15). Its
coefficient of $partial_phi^2$ is scalar,
which allows one change of variable for
the entire vector.

#pagebreak()
= Straightening the cylinder

Put
$
   a(x)=sqrt(1+d^2 r(x)^2), quad
   y(x)=integral_0^x a(s) dif s, quad y_i=y(x_i).
$
The new interval $(p,q)$ has $p<=-3$,
$q>=3$ and all sources at least distance
two from its ends for large $n$. We
have $a=1+o(1)$ uniformly and $y=x+o(1)$
for the fixed center. Divide the equation
by $a^2$. In the new coordinates the
operator is
$
 cal(L)=Delta+B_0 partial_y+B_1 partial_phi+B_2, \
 B_0=frac(a',a^2) I, quad B_1=-frac(2 r^2 L d,a^2) S,
                         quad B_2=frac(r^2 L^2,a^2) S^2,
$
where $a'$ denotes the $x$ derivative,
$Delta=partial_y^2+partial_phi^2$ and
the coefficients are evaluated at
$x=x(y)$. Uniformly
$
   norm(B_0)+norm(B_1)=o(1), quad norm(B_2)=O(L^2)=o(R),
$
using $L d<=2 n^(1+2kappa) h^2/delta=o(1)$.

Write $cal(L)_l$ for the mode operator,
substituting $ii l$ for $partial_phi$.
Then $U_(l)(x(y))$ for low modes satisfies
$
 cal(L)_l U_l=frac(1,2 pi) sum_(i in I_1)
       e^(-ii l phi_i) frac(v_i,a(x_i)) delta_(y_i).          quad (16)
$
The single remaining factor of $a$ in
the denominator comes from transforming
the delta. The operator is real, and
the modes at opposite indices are
complex conjugates.

#pagebreak()
= A high frequency Green kernel

For $m=abs(l)>alpha R$ use the free
Dirichlet kernel of $partial_y^2-m^2$ on
$(p,q)$. At a source coordinate $s$ it is
$
 G_m^(0)(y,s)=-
 frac(sinh(m (min(y,s)-p)) sinh(m (q-max(y,s))),
                  m sinh(m (q-p))) .
$
It has derivative jump one. Both
$m abs(G_m^0)$ and $abs(partial_y G_m^0)$
are bounded by $C_1 e^(-m abs(y-s))$,
with one-sided derivatives allowed.
This follows from the exponentials and
$q-p>=6$.

Let $K_l$ be a matrix kernel obtained
from
$
 K_(l)(y,s)=G_m^(0)(y,s) I \
  -integral_p^q G_m^(0)(y,t)
   (B_0 partial_t K_l+(ii l B_1+B_2) K_l)(t,s) dif t .
$
Use at each $s$ the norm
$
 sup_y e^(m abs(y-s)/2)
            (m norm(K_(l)(y,s))+norm(partial_y K_(l)(y,s))).
$
Use continuous kernels with piecewise
continuous first derivative on the two
closed subintervals at $s$. In this norm
the integral map costs at most
$
 frac(C_2,m) sup_y (norm(B_0)+norm(B_1)+norm(B_2)/m)=o(1/m)
$
by the triangle inequality on distances
and integration of $exp(-m abs(y-t)/2)$.
The estimate applies also to the
derivative of the integral by splitting
at $t=y$. The correction has continuous
first derivative. Thus we get a Green
kernel with unit derivative jump and
$cal(L)_l K_l=I delta_s$. All bounds are
independent of the size of the matrix.

#pagebreak()
= Summing the modes

By contraction, for fixed $s$ the norm
on page seventeen is bounded by a
constant, and the norm of
$K_l-G_m^0 I$ is $O(1/m)$. Define high
modes by
$
 U_(l)(y)=frac(1,2 pi) sum_(i in I_1)
         e^(-ii l phi_i) K_(l)(y,y_i) frac(v_i,a(x_i)).
$
For low modes also use $y$ as the argument
by the change on page sixteen. Write
$
                     U(y,phi)=sum_l e^(ii l phi) U_(l)(y).
$
This defines a real distribution with
$
       cal(L) U=sum_(i in I_1) frac(v_i,a(x_i))
                                    delta_((y_i,phi_i))       quad (17)
$
by (16) and the high mode equations.
Indeed the high coefficients are
$O(n/m)$, so the sum also converges
in $L^2$ at each fixed $n$. Equation (17)
can be tested by finite Fourier sums,
then by approximation on smooth tests.

On $-3/2<=y<=-3/4$ we have a constant
$c_2>0$, independent of the exterior
center, with
$
                   norm(U)<=exp(-c_2 R) .                   quad (18)
$
Use (14) and the fact that $y_i>=-o(1)$.
For the high modes sum
$O(n e^(-m/4)/m)$ by page seventeen.
The number of low modes costs only a
polynomial. One can take, for example,
$c_2=min(1,alpha)/10$.

We next check the singularities, size
and differentiability elsewhere. This
also justifies using the distribution
as a field and applying a logarithmic
estimate in the new coordinates.

#pagebreak()
= The singular part

Identify $(y,phi)$ locally with
$z=y+ii phi$. At each source $z_i=y_i+ii phi_i$
subtract the periodic log kernel times
$v_i/a(x_i)$, using
$
                  P(z)=frac(1,2 pi) log abs(2 sinh(z/2)).
$
It equals $log abs(z)/(2 pi)$ plus a
smooth term near zero. The function is
periodic in the angular variable and
satisfies $Delta P=delta_0$ on the cylinder.
Its zero mode is $abs(y)/(4 pi)$ and
its mode $l!=0$ is
$
                    -frac(e^(-m abs(y)),4 pi m).
$
This follows by expanding $log(1-e^(-z))$
for $y>0$ and using reflection.

The difference after subtraction,
$
                  U-sum_(i in I_1) P(z-z_i) frac(v_i,a(x_i)),
$
is continuous and locally has square
integrable first weak derivatives.
For high modes the correction on page
eighteen costs $O(1/m^2)$ per source in
value and $O(1/m)$ in both derivatives.
This gives uniform convergence for values
and square summability for derivatives.
The difference of $G_m^(0)(y,s)$ from the
whole-line kernel $-e^(-m abs(y-s))/(2m)$
is exponentially small with its first
derivative when $s$ is a source level.
Indeed this difference solves the
homogeneous equation with exponentially
small boundary data since $s$ stays
distance two from the ends. Use the
hyperbolic sine formula, allowing one
factor $m$ for the derivative.

For the finitely many low modes, continuity
and piecewise bounded first derivatives
follow from the ordinary differential
equation (16) with delta sources.

#pagebreak()
= Interior regularity and size

By page fifteen the low modes contribute
at most $exp(o(R))$ to the difference
on page nineteen, using also the explicit
low modes of $P$ and polynomial factors
in $n$. The high mode errors are bounded
by a polynomial in $n$. Consequently
$
               norm(U)<=exp(o(R))
$
outside disks of radius $n^(-4)$ around
the sources, uniformly in $tau$ for our
fixed center. Here $P$ itself is bounded
there by $O(log n)$ with an additive
constant depending on the center.

Off the sources $U$ is smooth. Indeed
it has locally square integrable first
derivatives by page nineteen and (17)
gives a locally square integrable
Laplacian. Cutting off inside a coordinate
disk, the Fourier estimate for the
Laplacian gives two square integrable
derivatives, by multiplication by the
squared frequency. Iterating on smaller
disks with the smooth coefficients gives
all orders, hence smoothness by Sobolev
embedding, at each fixed $n$.

For clarity we give the derivative
estimate used below. In a source-free
disk of radius $s<=c_3/L$, if a smooth
vector function $V$ satisfies
$cal(L) V=G$, then at the center
$
 s norm(grad V)<=C_3 (sup norm(V)+s^2 sup norm(G)).           quad (19)
$
This holds with absolute constants up
to dependence on the coefficient bounds
on page sixteen. We use disks with
closure inside the source-free region.

#pagebreak()
= Derivative control

For the Laplacian alone (19) follows
by differentiating the disk Poisson and
Green formulas at the center. On the
unit disk the differentiated boundary
kernel is bounded and the differentiated
area kernel at $w$ costs $O(1/abs(w))$.
The proof uses just the triangle inequality
in the vector norm and scaling.

For the lower terms let $M$ be the
supremum of distance to the disk boundary
times $norm(grad V)$. At any point of
boundary distance $r$ apply this Laplacian
bound on radius $r/2$. The first derivative
terms cost $O(r M)$ on the right of the
estimate for $r norm(grad V)$, and the
zeroth order term costs at most
$O(s^2 L^2 sup norm(V))$. Absorbing the
first cost for small $c_3$ proves (19).

We conclude that on the subcylinder
$-2<=y<=1$, away from source disks
of radius $n^(-3)$,
$
  norm(U)+norm(grad U)<=exp(o(R)),                           quad (20)
$
using radius $n^(-4)$. On $y=-1$ the
stronger bound $exp(-c_2 R/2)$ holds
by (18). At a source $z_*$ with aggregate
vector $v_*'$ in (17), we have
$
        (z-z_*) dz U(z)->frac(v_*',4 pi).
$
In fact after subtracting its log term
the remainder is continuous there. Apply
(19) on radius half the distance to the
source to that remainder minus its value
at the source. At fixed $n$ and sufficiently
small radius no other distinct source
interferes. The inhomogeneous term is
$O(1/abs(z-z_*))$ from the lower terms
on the logarithm and a bounded constant.
This proves the stated limit.

#pagebreak()
= A logarithmic estimate on the cylinder

Use
$
     F=(U,L^(-1) dz U), quad
                   V=log norm((F,exp(-n))).
$
Off sources (17) and the coefficient
bounds give $norm(db F)<=C_4 L norm(F)$.
Here $U$ is real, so its two first
derivatives are controlled by $dz U$.
On any fixed disk of radius at most two
in the region $-2<y<2$, pages seventeen
and eighteen of the #tw thus give a
continuous correction of size
$O(L+L^2)=o(R)$ making $V$ subharmonic
away from the sources. If the disk has
radius $s$, further adding
$
                   sum_P log frac(abs(z-P),2s)
$
over its distinct interior source
locations gives a subharmonic extension.
Indeed the derivative limit on page
twenty-one is nonzero at each source
since its first aggregate coordinate is
positive. This makes the corrected log
bounded on approach to each such point.

All correction estimates are uniform
in $tau$. The upper bound for $V$ in
(20) is $o(R)$ and on $y=-1$ it is at
most $-c_2 R/3$. We need a bound with
linear dependence on the distance to
the line $y=0$. Fix $0<r<1/20$. On
$-3r<=y<=-r$ and at any angle we have
$
                     V<=-c_5 r R+o(R)                        quad (21)
$
with $c_5>0$ independent of frame, center
and $r$. The sizes of the little-oh
terms are only required at fixed center
and $r$, and may depend on them.

#pagebreak()
= From the strip to a disk

At angle $theta_0$ use the rectangle
$
    -1<=y<=-r/2, quad abs(phi-theta_0)<=1
$
and the nonnegative harmonic function
$
   frac(sinh(pi (-y-r/2)/2) cos(pi (phi-theta_0)/2),
                                   sinh(pi/2)).
$
The function vanishes on three sides
and is at most one on $y=-1$. All
sources satisfy $y_i>=-o(1)$, so use
the maximum principle on the corrected
log with this barrier, multiplying it
by $-c_2 R/3$ and allowing $o(R)$.
The correction may be taken on a disk
of radius $5/4$ about the rectangle
center. On the center angle with
$-3r<=y<=-r$ the barrier is at least
a fixed positive multiple of $r$.
This proves (21).

Fix a nearest $Z in cal(K)$ to $z_0$ and
use $z_* = ii arg(Z-z_0)$ on the cylinder.
Let $cal(P)$ be the distinct sources in
the disk of radius $4r$ about $z_*$. We
obtain for $abs(z-z_*)<=r/2$
$
 V(z)+sum_(P in cal(P)) log frac(abs(z-P),8r)
                           <=-c_6 r R+o(R) .                quad (22)
$
Indeed choose a circle about $z_*$ of
radius in $[2r,3r]$ avoiding all disks
of radius $n^(-3)$ about the sources.
Their excluded radii have length at most
$2 n^(-2)$. The pole logs are nonpositive
on the circle, and (21) applies on the
left arc of one third of the circle.
Use (20) elsewhere. The Poisson kernel
on the inner disk is at least $3/5$ in
normalized units. This gives (22) with
$c_6>0$ independent of the center and $r$.

#pagebreak()
= A residue near the chosen point

Use (8) at $Z$. The corresponding
cylinder source $z_n$ tends uniformly
to $z_*$ since $u_*->0$. For almost every
radius $s$ between $c_7/(2L)$ and $c_7/L$
with $c_7>0$ sufficiently small, we have
$
                    max_(abs(z-z_n)=s) V(z)>=-o(R).         quad (23)
$
Here and below use a local branch of
the angle around $z_*$.

To check this, on the disk of radius
$2 c_7/L$ use the change of basis of
pages nineteen and twenty of the #at.
Off the poles write $db F=Q F$ with
$norm(Q)<=C_4 L$, by the rank one map
on the line of $F$, using zero at zeros
and poles. A Cauchy integral solving
$db M=-M Q$ costs at most $8 c_7/L$ in
operator norm before multiplication
by $Q$. Taking $c_7$ small gives by
contraction a continuous matrix with
$norm(M-I)<=1/10$. Thus $M F$ is
holomorphic off the poles, with simple
poles by the derivative limit on page
twenty-one and the log expansion.

Take the first coordinate of the second
block of $4 pi L M F$. At a source the
real part of its residue is at least
$4/5$ times the sum of the first
coordinates of $v_i/a(x_i)$ there, by
(10). In particular $z_n$ gives at least
$exp(-o(R))$ by (8) and $a=1+o(1)$.
All these residues have positive real
parts. Integration on each indicated
circle avoiding poles now gives (23),
since $L s<=c_7$. The argument is
uniform in $tau$.

#pagebreak()
= Averaging the distances

Average (22) at a point of maximum in
(23) over those radii. For a pole at
distance $d'$ from $z_n$ use the radial
lower bound $abs(d'-s)$ for its distance
to the maximum point. Its cost is at most
$
                        log^+ frac(C_5 r,d'+1/L).
$
Indeed scale the radial interval by $L$,
then use integrability of the log on
bounded intervals and direct comparison
for large $L d'$. The constant depends
only on $c_7$. Including all labels and
counting repetitions therefore gives
$
 c_6 r<=o(1)+frac(1,R) sum_(i in I_1)
                log^+ frac(C_5 r,dist(z_i,z_n)+1/L),         quad (24)
$
where $dist$ uses the shortest angular
difference modulo $2 pi$. The estimate
holds at every fixed $1<=tau<=2$ with
uniform error.

We integrate (24) in $tau$ on that
interval. In bounding a positive log
we may drop the radial distance and use
only
$
  dist(theta_i-theta_*+tau (u_i-u_*),2 pi ZZ)
$
with $theta_*$ the unsheared angle of the
matching label. The differences $u_i-u_*$
have absolute values at most $2 T_1$
by page six. With angles taken initially
in $[0,2 pi)$ only $O(1+T_1)$ translates
by $2 pi$ need be considered to reach
a nearest representative.

The number $T_1$ is independent of the
exterior center. Using the larger list
$I_A$ here could lose this uniformity.

#pagebreak()
= Passing the logarithm to the limit

For each translate the bound on the
excess of the positive log above $B_0$
uses the integral
$
     integral_1^2 log^+ frac(C_5 r exp(-B_0),abs(a+tau v)+1/L)
                                                 dif tau
$
with some real $a$ and $v=u_i-u_*$.
At $abs(v)>=s>0$ this is at most
$2 C_5 r exp(-B_0)/s$ by scaling and
integrating over the entire line. For
large $B_0$ we always have the bound
$
                C_6+log^+ frac(1,abs(v)+1/L).
$
For $abs(v)<=1/L$ this is immediate.
Otherwise divide by $abs(v)$ and use
the bounded integral of
$log^+(1/abs(x))$ on the real line.

The count in $I_1$ is $O(R)$ by (5).
Consequently (9) implies that the
normalized integrated sum of excesses
tends to zero as $B_0->infinity$ after
a limsup in $n$. Indeed use the first
estimate with $s$ fixed, then the second
for $abs(v)<s$ and let $s$ decrease.

Take a weak limit of the counts on $I_1$
normalized as in (5). This measure is
dominated by $dif u times mu_b$ restricted
to $abs(u)<=T_1$, $Y in cal(K)$ and $s=s_b$
by (5), (7). With a fixed log cutoff,
the integrand on the right of (24)
converges uniformly as a function of
the marks and $tau$ on a compact
neighborhood of this support avoiding
$Y=z_0$. Indeed $y(x)->x$ uniformly,
the angle is continuous modulo $2 pi$
and $z_n->z_*$. Thus we may pass to the
limit and then remove the cutoff.

#pagebreak()
= The nearest point estimate

For $Y in cal(K)$ write
$
 x(Y)=log frac(abs(Y-z_0),rho), quad
        psi(Y)=arg(Y-z_0)-arg(Z-z_0).
$
In the limiting integral from (24),
the normalized count is dominated as on
page twenty-six. The integrand vanishes
unless $0<=x(Y)<=C_5 r$. For any such
$Y$ and any $1<=tau<=2$ its integral
in $u$ is bounded above by
$
 integral_(-T_1)^(T_1) log^+
        frac(C_5 r,dist(psi(Y)+tau u,2 pi ZZ)) dif u
                              <=C_7 r .
$
Use the same bounded number of translates
as on page twenty-five and integrate on
the line in each term. In particular
$C_7$ is independent of $rho$ and $z_0$.

We obtain
$
 c_6 r<=C_7 r mu_(b)({(Y,s_b): Y in cal(K), x(Y)<=C_5 r}).
$
As $r$ tends to zero this proves (4)
with $c_b=c_6/C_7$.

The order of choices is important. The
contact and its marks were fixed before
the exterior center. The allowed low
mode slope $alpha$ only used $eta$,
and the final cutoff $T_1$ used the
original axial polynomial. The cost of
reaching an individual exterior circle
was absorbed by taking $A$ sufficiently
large for that circle. The estimates
after (14) use upper bounds for the
physical radii only in their leading
coefficients. The inner radius can
affect errors at fixed center, which
disappear before we vary the center.

#pagebreak()
= Why the whole set is finite

The distance to a compact set is
Lipschitz, hence differentiable almost
everywhere by Rademacher's theorem.
At a differentiability point $z_0$ of
positive distance the nearest point
is unique. Indeed each nearest $Y$ gives
the same gradient by touching from above
with $abs(z-Y)$, so all the unit vectors
$(z_0-Y)/abs(z_0-Y)$ coincide.

Let $P$ be the set of points of $cal(K)$
with the mass bound in (3). It is finite
because $mu_b$ is finite. By (4) the
distance to $cal(K)$ equals the distance
to $P$ almost everywhere on
$
                   Omega inter {z: abs(z)<C+1}.
$
This open set is nonempty and the
distances are continuous, so equality
holds throughout it. Every boundary
point of $Omega$ belongs to $cal(K)$
and has norm at most $C$. By approach
from inside $Omega$ it has distance zero
to $P$. Hence $partial Omega subset P$.

Now $Omega$ is both open and closed
relative to $CC without P$, since it
misses $P$ and all its boundary lies in
$P$. The complement of finitely many
points in the plane is connected, so
$Omega=CC without P$. This implies
$cal(K)=P$ as asserted.

No contour surrounding an individual
component of the set was assumed. In
particular the argument also excludes
a continuum hidden behind arbitrarily
many small components.

#pagebreak()
= Applications and limitations

One consequence concerns a transverse
population with two different kinds of
limits. Use the grid on page three of
the #st with $h=n^(-2/3)$ and weights
$exp(-n(1+t))$. Add three transverse
points at each of the same axial rows,
all with the same weight there, at the
vertices of an equilateral triangle
strictly surrounding the unit circle,
say with circumradius three and center
zero. To give the vertices positive
limiting count, take $m$ copies of each
per row and change the row count to
$J=floor(n/(8m))$ with
$m=ceil(log log(n+10))$. Assign the
remaining mass near zero as allowed.

The weight and position conditions hold
and (8) of the #st gives the whole circle
and the three vertices at each interior
axial position. Indeed the normalized
axial counts are uniform row sums tending
to constant density on $[0,1/2]$. In (7)
there the smoothed log potential converges
uniformly there to that of the limiting
density. The log at height $n^(-kappa)$
has variation and supremum in modulus
$O(log n)$ on this interval, so the
quadrature and rounding errors are
$O(frac(m log n,n))$. Removing the smoothing
costs $O(n^(-kappa))$ by log integrability
and scaling. There are no other finite
profile positions outside this interval.

Thus the polygonal necessary condition
there allows this example, since all
three vertices have positive atoms.
Finiteness fails at almost every axial
position of finite profile, so the
present theorem gives (1). It allows
arbitrary further positions and weights
in the extra list subject to the stated
bounds and normalization.

#pagebreak()
= Range of the argument

For the bounded number of rival axes
in #aj, the obstruction applies on the
chosen positive list under the same
separation and weight conditions as on
page thirty of the #st. In fact the
scalar estimates there are unchanged.
The polynomials tested on page ten here
have a minimum degree at least a fixed
positive multiple of $n$ and their
coefficient sums are $exp(o(n log n))$.
Thus the high range estimate (7) in
#aj suffices under failure of (1) for
the full list. All other operations
use only the positive list.

For the #sl take the inverse positions
with positive weights proportional to
$q_i/d_i$ and assume the normalizing
sum is at least $exp(-o(n log n))$.
Whenever the obstruction is excluded,
(1) supplies the moment input for
$E=c' n log(n+2)$ with fixed $c'>0$.
The chart and branch hypotheses there
are still required.

We have not excluded concentration at
a finite collection of active points.
The argument varies the exterior center
only after taking the limiting marks.
It does not provide a uniform estimate
at radii tending to zero with the input
size. In particular it gives no control
of subclusters approaching a single
active point at different speeds. The
fixed power gap in the tube width and
the witness of finite exponential depth
also remain in force.