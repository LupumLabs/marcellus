#set document(title: "Transverse counts in a wider tube")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let avg = math.op("avg")
#let card = math.op("card")
#let meas = math.op("meas")
#let divg = math.op("div")
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= A larger transverse scale

Consider at most $n$ points $a_i$ in the
real three-dimensional unit ball with
positive weights $w_i$ of sum one. Put
$
 M_k=sup_(z dot z=0,norm(z)=1)
                  abs(sum_i w_i (z dot a_i)^k)
$
with complex bilinear product and
Hermitian norm. We seek integers
$
            1<=k=o(n), quad M_k>=exp(-o(n log n)).           quad (1)
$

The #ac proves (1) for a tube of radius
$C/n$, including a population near finitely
many axial centers. We allow the tube
radius to be $o(1/sqrt(n))$ under a
condition on transverse counts after
rescaling to the width of the tube.

The analytic issue is that the matrix in
the transverse equation can now grow with
$n$. A local meromorphic representation
still works, but on shrinking disks. We
use it on a short contour that can enclose
several poles. On the larger scale we control
a logarithm of a vector norm by a
distributional Laplacian inequality. This
is a paper proof.

#pagebreak()
= The lists

Fix $C>=1$, $gamma>0$ and use orthonormal
coordinates allowed to vary with $n$.
Write $a_i=(t_i,X_i)$, where $X_i$ is
two-dimensional. Split the labels into a
tube list and an extra list. For the tube
use
$
           X_i=h Y_i, quad norm(Y_i)<=C, \
                    1/n<=h=h_n=o(1/sqrt(n)).                quad (2)
$
Set $N=n h$. On the extra list require
$
    min_l norm(a_i-(c_l,0))<=n^(-gamma) quad "or" quad
                          w_i<=exp(-gamma n log n),
$
with a fixed finite number of centers
$c_l in [-1,1]$ including $c_0=0$. The
centers may move with $n$. We can reduce
$gamma$ to make it at most one. Require
a label in either list with
$
              abs(t_i)>=c, quad w_i>=exp(-C' n)             quad (3)
$
for fixed $c>0$ and $C'<infinity$ at each
large $n$.

For example we will prove (1) if the
following count estimate holds on the
tube. For all $b in [-1,1]$, $Z in RR^2$
and $0<u,r<=1$ require
$
  card{i: abs(t_i-b)<=u, norm(Y_i-Z)<=r}
                      <= C' n u r^alpha+o(frac(n,log n))          quad (4)
$
with $alpha>0$ and uniform error.
This permits clusters shrinking at
arbitrary rates inside the tube if their
sizes fit this bound.

The result below uses a weaker condition.
In particular it can allow arbitrary
counts over exceptional sets of axial
positions.

#pagebreak()
= The transverse test

Write $s_i=w_i^(1/n)$. For $b in [-1,1]$
and $0<u,r<1$ define
$
 J_(n)(b,u,r)=sup_(Z,s) frac(1,n u)
      sum_(i in T(b,s,u))
         log^+ frac(r,norm(Y_i-Z)+1/N),                      quad (5)
$
where $Z in RR^2$, $s in [0,1]$ and
$T(b,s,u)$ is the tube list restricted by
$
                    abs(t_i-b)<=u, quad abs(s_i-s)<=u.
$
These tests are measurable in $b$,
since at fixed $n,u$ the axial windows
take only finitely many index sets on
Borel sets of $b$. The notation $meas$
denotes Lebesgue measure of positions
$b in [-1,1]$.

*Theorem.* Under the assumptions on the
lists, (1) holds provided for every
$epsilon>0$,
$
 lim_(r arrow.b 0) liminf_(u arrow.b 0) limsup_n
          meas{b:J_(n)(b,u,r)>epsilon}=0 .                     quad (6)
$
Thus the small axial width $u$ can be
chosen along favorable scales after
choosing $r$. The test at a single scale
allows the worst possible transverse
center and weight interval.

To see why (4) suffices, write the log
as a layer integral over radii between
$1/N$ and $r$, with measure $frac(dif x,x)$.
Dropping the weight restriction gives
$
     J_(n)(b,u,r)<=C' r^alpha / alpha+o(1)
$
for fixed $u,r$ uniformly in $b$, since
$log N<=log n$ for large $n$. If $N$
is bounded the test holds with no count
restriction by the cutoff in the log.

#pagebreak()
= A population on transverse circles

Take $m=floor(sqrt(n)/2)$ and $m^2$ tube
labels with
$
  t_i=frac(i,2m^2), quad
  Y_i=(cos(2 pi i/m),sin(2 pi i/m)), quad
                    1<=i<=m^2 .
$
For instance use $h=n^(-2/3)$. For every
complete block of $m$ consecutive labels
the number of $Y_i$ in any ball of radius
$r<=1$ is $O(m r+1)$ by the arc length
bound on a circle. The axial condition
leaves at most $4 m^2 u+1$ consecutive
indices. Splitting into blocks gives
(4) with $alpha=1$ and error $O(sqrt(n))$.

For any fixed $p>0$ take
$
                       w_i=exp(-n (1+p t_i))
$
on this list. One can put the remaining
mass arbitrarily within distance $n^(-gamma)$
of zero, subject to the number of labels.
There is finite exponential depth away
from zero by the last tube label. The
theorem applies independently of these
extra choices.

The axial count of the tube approaches
a constant density on an interval, and
the limiting weight roots there lie on
the single graph $s=exp(-1-p t)$.
Thus an absence of mass on such graphs
as used in #aj does not explain the
conclusion in the axial direction. Also
$n h$ tends to infinity, so a direct
phase bound on even powers of order
proportional to $n$ in the tube need not
be small.

#pagebreak()
= Exact cancellation at lower orders

For the same example the extra population
can make *all* harmonic moments of positive
degrees through $d=floor(sqrt(n)/3)$
vanish exactly. Indeed take a sphere about
zero of radius $R_0=n^(-gamma)$. Write
$a_i=r_i omega_i$ on the tube list with
$omega_i$ unit. On the unit sphere use
the density
$
  1-sum_i w_i
    -sum_(k=1)^d sum_i w_i (r_i/R_0)^k
                           (2k+1) P_(k)(omega dot omega_i)
$
relative to uniform probability measure,
with both label sums over the tube.
Here $P_k$ is the Legendre polynomial
normalized at one. This density is
positive for large $n$ since $abs(P_k)<=1$
on the interval, $R_0^(-d)=exp(o(n))$
and $w_i<=exp(-n)$. The bound on $P_k$
follows also from the zonal average on
page twelve of the #at.

Transfer the density by $omega mapsto R_0 omega$.
Its mass is the desired remaining mass.
The reproducing identity on that same
page and orthogonality of distinct
spherical degrees give exact cancellation
of the tube contribution at each of the
stated positive degrees.

By the convex hull theorem of Carathéodory,
one can take at most $(d+1)^2$ points
for this population with the same mass
and these moments. Indeed normalize to a
probability measure and use the evaluation
vector for a real basis in the positive
degrees. The dimension is
$sum_(k=1)^(d) (2 k+1)=(d+1)^2-1$.
Compactness of the sphere ensures that
the average belongs to the convex hull.
Zero coefficients can be omitted. The
two lists together then have at most
$n$ labels.

#pagebreak()
= Starting the proof

If (1) fails we may take a subsequence
with
$
          M_k<=exp(-eta n log n) quad (1<=k<=eta n)           quad (7)
$
for fixed $0<eta<=1$. We work on this
sequence. We can suppose $N->infinity$,
since any bounded subsequence is handled
by the #ac.

Use the construction of that proof with
the marks $Y_i$ in (2). We give the details
of the selection needed to use (6), then
verify the varying bounds in the transverse
equation and the final contradiction.

The first seventeen pages of the #ac
before the selection of the small scales
apply unchanged. Indeed the transverse
marks remain bounded and the projected
positions $t_i+ii (X_i)_1$ of tube labels
still have the same limits as $t_i$.
The scalar estimates there depend only
on this convergence. The finite support
contingency there also uses only that
convergence and the hypotheses on the
extras and on a nonzero position in (3).

In particular take a Hausdorff limit
$
                   K=lim {(t_i,Y_i,s_i):i " in the tube"} .
$
The profile
$
                   H(t)=max{log s:(t,Y,s) in K}
$
with $-infinity$ allowed has a contact
set of positive length in an interval
$I_0 subset (-1,1)$ away from all limiting
centers. We recall just what the estimates
there give on this interval.

#pagebreak()
= Contact and the scales

Use $v,A,alpha,beta_l$ and $I_0$ as on
pages eight through seventeen of the #ac.
In particular $v$ is a log potential on
the plane, $H+v<=A$ on the axial interval,
and $alpha,beta_l$ are positive with
$alpha+sum_l beta_l<eta/16$. We have
a Borel set $E subset I_0$ of positive
length where

+ $H(b)+v(b)=A$ with $H(b)$ finite,
+ $v$ is differentiable on the real
  line with derivative $p$ at $b$,
+ (18) and (19) of the #ac hold at $b$
  for each fixed dyadic $M>=4$.

Take $E$ so $abs(p)$ and the density
$rho$ in those formulas are bounded by a
fixed constant. Indeed the contact set
has full mass for the absolutely continuous
measure $nu$ there, and the other
properties, including finite values of
the derivatives and densities, hold at
almost every point. We can also take the
constant in (19) uniform over $E$, since
the gradient there converges to
$(p,pi rho)$ at fixed $M$. The scale from
which the bounds hold can depend on $b,M$.

For the shell sums $B_(M,D)(b)$ from
(13) of the #ac, we have
$
      lim_(M->infinity) sup_D integral_(I_0)
                          B_(M,D)(b) dif b=0,               quad (8)
$
with $D$ dyadic. We will take
$
       M->infinity, quad D->0, quad M D->0, quad
                  delta=D/M, quad R=n delta .
$
The two scales $D,delta$ are chosen
before taking $n$ large at each stage.

#pagebreak()
= The extra selection needed

Here is the form of selection we use.
For any fixed dyadic $P>=1$ and $epsilon>0$
we may choose $b in E$, a fixed $r_1>0$
and scales as on page seven so that

+ $B_(M,D)(b)->0$ and (18) of the #ac
  holds with error $o(delta)$ throughout
  $abs(x-b)<=M D$, together with (19)
  there as stated,
+ for the selected $n$ at each remaining
  stage,
  $
                      J_(n)(b,P delta,r_1)<=epsilon .           quad (9)
  $

At each stage we can impose sufficiently
large lower thresholds on $n$ after fixing
$M,D$, provided they are independent of
the final choice of $b$. We will specify
these thresholds. The value of $P$ will
only need to depend on the bound for
$abs(p)$ on $E$ and the fixed localization
constants. The small choice of $epsilon$
will depend on $P$ and numerical constants.

First take $r_1<1$ such that there are
arbitrarily small $u$ with
$
           limsup_n meas{b:J_(n)(b,u,r_1)>epsilon/2}
                              <meas(E)/4 .
$
This follows by (6). We can round $u$
down to the nearest dyadic width and
use threshold $epsilon$ since the
smaller window costs a factor at most
two in (5).

Next take $M$ tending to infinity so
that the suprema of the integrals in (8)
are summable. At each stage choose
an arbitrarily small one of these dyadic
$u$, setting $delta=u/P$, $D=M delta$.

#pagebreak()
= A fixed point on good stages

In this choice arrange $M D->0$ and
make the set of $b in E$ where the local
estimates on page eight fail have summable
measures. For the error in (18) of the
#ac use the requirement that it be at
most $D/M^2$ on the indicated interval.
This is possible since at each fixed
$M$ we have the estimates for all
sufficiently small $D$ at each $b in E$.
The tests use suprema of continuous
functions on moving compact sets and
measurable densities.

Now take $n$ on our original subsequence
large enough at each stage. We can impose
(9) outside a set of measure less than
$meas(E)/2$. The set of points of $E$
satisfying (9) at infinitely many stages
has positive measure by taking the limsup
of the good sets. At almost every point
of $E$ the local estimates hold eventually
and $B_(M,D)(b)->0$ by summability.
Choose a single $b$ meeting these
conditions and pass to its good stages.
This proves the stated selection.

In particular the hypotheses (20) of
the #ac hold on these stages. For $n$
we require
$
             frac(R,log n)->infinity, quad N^2/R->0,
             quad D log(1/h)->infinity.                     quad (10)
$
These are possible for each successive
choice of scales since $N^2/n=n h^2->0$
and $h->0$. They also give $D log n->infinity$.
We use $R=o(n D)$ and $N=o(R)$ below.

#pagebreak()
= The localized vectors

Continue to use pages eighteen through
twenty-five of the #ac. Denote its real
polynomial by $g$, its maximum
$max_("tube" i) w_i g(t_i)$ by $W$, and
put
$
   J=floor(n D/8), quad
    v_(i,j)=frac(w_i g^((j))(t_i),W (B n)^j), quad
             v_i=(v_(i,j))_(j=0)^J
$
for the tube labels. Here $B>=1$ is
a sufficiently large fixed constant, and
we distinguish the vector $v_i$ from
the log potential $v$. Use Euclidean and
induced matrix norms.

Call a tube label near if
$abs(t_i-b)<=M D$. The following bounds
are (30) and (34) there, using the
extended derivative list beyond $J$ as
needed.
$
    frac(log W,n)&=A+pi rho D+o(delta), \
   abs(v_(i,j))&<= 2^(-j) v_(i,0) quad "on near labels", \
   abs(v_(i,j))&<= 2^(-j) exp(-D n) quad "otherwise"
                              quad (0<=j<=2J).              quad (11)
$
For all indices $abs(v_(i,j))<=exp(O(n))$.
The vectors $v_i$ are bounded and
$norm(v_i)<=2 v_(i,0)$ on near labels.

At each fixed threshold $a>=1$ retain
the near labels with
$
                        v_(i,0)>=exp(-a R).                 quad (12)
$
Their $Y_i$ approach the compact set
$
               cal(K)={Y:(b,Y,exp(H(b))) in K}.
$
Every point in this nonempty set has
labels tending there with
$v_(i,0)>=exp(-o(R))$, retained at threshold
one. These are the conclusions on pages
twenty-three and twenty-four there.

#pagebreak()
= Checking the quantifiers

The lower thresholds on $n$ for these
uses of the #ac can indeed be imposed
independently of the choice of $b$.

+ Take the Hausdorff error on page six
  $o(delta)$. The roots $exp(H(b))$ are
  bounded below on $E$ by compactness
  of $I_0$ and the contact equality.
  The log approximation for labels
  matching such a point is therefore
  uniform.
+ The approximation of the smoothed log
  potential and gradient in (21) there
  uses only $D$, the fixed centers in
  the limit, the auxiliary measure and
  a distance from the centers. On $I_0$
  the latter can be fixed uniformly.
  The upper bound (24) there concerns
  the whole tube list, independently of
  $b$.
+ Take the upper shell radius small
  enough for the neighborhood of $I_0$
  used in (8). The cost of rounding the
  shell exponents divided by $n$ in the
  sum with inverse radii is at most
  $C'/(n M D)$. The remaining estimates
  on the analytic factors follow on the
  good stages from the shell sum tending
  to zero. In particular the constant
  in the gradient estimate in (29) there
  is bounded using the uniform gradient
  bound on $E$.
+ The count estimate (33) there will
  be replaced by (9). No raw count
  estimate at threshold one is needed
  below.

Estimates such as differentiability at
the final $b$ are used only along its
good stages. No selection of a further
$n$ at an already fixed stage is needed
for those estimates.

#pagebreak()
= The joint window

At threshold one, (12) gives
$
                         abs(t_i-b)<=C_* delta
$
with $C_*$ depending only on the fixed
last factor in the #ac. This is the
estimate on page twenty-four there
before the count is taken. We also have
$
        log s_i >= A-v(t_i)-delta-o(delta),
        quad log s_i<=A-v(t_i)+o(delta).
$
For the lower bound, use (11) and
$w_i g(t_i)>=W exp(-R)$, since on the
near list
$
                   frac(1,n) log g(t_i)<=v(t_i)+pi rho D+o(delta).
$
This last estimate is (22) there with
the polynomial approximation and the
remaining real factor bounded by two.
The upper bound on $log s_i$ is (24)
there.

By differentiability at $b$,
$
           abs(s_i-exp(H(b)))<=
                         (2+C_* (abs(p)+1)) delta
$
for large $n$, since $exp$ has derivative
at most one on the nonpositive half-line.
Choose $P$ on page eight larger than
this coefficient and $C_*$, using the
bound for $abs(p)$ on $E$. Thus for every
transverse center $Z$,
$
     sum_(i " retained at one")
          log^+ frac(r_1,norm(Y_i-Z)+1/N)
                             <=epsilon P R.                 quad (13)
$
This controls the cost of poles at the
end of the argument, including many at
the same location. We can take $epsilon$
as small as necessary after fixing $P$.

#pagebreak()
= A changing transverse equation

Let $S$ be the shift on $0,...,J$ given by
$(S x)_j=x_(j+1)$ with zero at the end.
This time put
$
             L=B N, quad T=L^2 S^2, quad
                      norm(T)<=L^2=o(R).
$
Use $Y_±=Y_1±ii Y_2$ and
$
 U_(l)^±(Y)=Y_±^l sum_(k>=0) frac(l! (-T/4)^k norm(Y)^(2k),k! (l+k)!).
$
We claim that for positive fixed $c_*,c_1$
sufficiently small we have
$
   norm(sum_("tube" i) U_(l)^±(Y_i) v_i)<=exp(-c_1 n D)
                            quad (0<=l<=c_* n D).           quad (14)
$

Use the harmonic lift on page twenty-six
of the #ac, replacing $n X_±$ there by
$X_±/h$. The fixed scaling of each
polynomial by $N^(-l)$ only reduces the
coefficient bound, and all degree estimates
are unchanged. Thus the test on all labels
by (7), removal of the extra list by the
shifted minimum degrees or tiny weights,
and division by $W$ still give a bound
$exp(-c' n log n)$ for fixed $c'>0$.
The harmonic polynomials are tested before
any truncation of their derivative lists.

Specifically for coordinate $0<=j<=J$
the result on each tube label after
substituting $X_i=h Y_i$ and multiplying
by $w_i/W$ is
$
 (Y_i)_±^l sum_(k>=0)
         frac(l! (-L^2/4)^k norm(Y_i)^(2k),k! (l+k)!)
                             v_(i,j+2k).
$
We must restrict the sum to $j+2k<=J$.

#pagebreak()
= Cutting off the high derivatives

For $J<j+2k<=2J$ the discarded terms
per label have total magnitude at most
$
           C^l 2^(-J) sum_(k>=0) frac((L C/2)^(2k),(k!)^2)
                         <=C^l 2^(-J) exp(L C)
$
by (11). Since $L=o(R)$ and $R=o(n D)$
this has the required exponential decay
for small $c_*$.

For $j+2k>2J$ we have $k>J/2$. Its
total cost per label is at most
$
           exp(O(n)) sum_(k>J/2) frac((L C/2)^(2k),(k!)^2).
$
Here $J/L$ grows as a fixed constant
times $D/h$. In particular
$
                    log(J/L)>=frac(1,2) log(1/h)
$
eventually by (10). Using $k!>=(k/e)^k$
and the ratio of successive terms bounds
this cost by
$
                 exp(O(n)-c' n D log(1/h)).
$
This is smaller than $exp(-n)$ eventually
by (10). Allowing a polynomial cost for
coordinates and labels proves (14).

Notice that (14) needs less than the full
width restriction $L^2=o(R)$. It will be
important when estimating the logarithm
on fixed disks.

#pagebreak()
= The field and its exterior bound

In the complex transverse coordinate
identify $Y_i$ also with its position.
Use the matrix fundamental solution for
$Delta+T$ on page sixteen of the #at,
$
 G(z)=frac(1,2 pi) sum_(k>=0)
         frac((-T/4)^k abs(z)^(2k),(k!)^2)
          (log abs(z)-sum_(j=1)^k frac(1,j)).
$
Set $dz=(partial_x-ii partial_y)/2$ and
$db=(partial_x+ii partial_y)/2$ for $z=x+ii y$.
Define
$
        U(z)=sum_("tube" i) G(z-Y_i)v_i, quad
                   F=(U,L^(-1) dz U).
$
Use $F_a$ for the field with only labels
retained in (12) at threshold $a$.

On any fixed bounded region
$
      norm(G(z))+norm(dz G(z))<=
                         exp(O(L))(1+1/abs(z)).
$
This follows by the factorials as on
page fourteen. Indeed a polynomial in $k$
from the harmonic numbers or differentiation
can be absorbed by increasing a fixed base
to the power $k$. For $abs(z)<=1$ terms
with $k>=1$ have bounded radial factors
even with a single derivative, after
this allowance. Near zero for each fixed
$n$ we have
$
      G(z)=frac(log abs(z),2pi) I +o(1),
              quad z dz G(z)->frac(I,4pi).
$
Thus the second block of a field has
leading simple pole behavior.

We use (14) in the closed annulus
$4C<=abs(z)<=5C$. The derivation there
is as in the #at, with costs recorded
next.

#pagebreak()
= Continuation targets

In the expansions on page seventeen of
the #at, $G(z-Y)$ and its derivative
extend in $Y_+,Y_-$ to the bidisk of radius
$2C$ with bound $exp(O(L))$ in the stated
annulus. Indeed the log is bounded in
these variables for such $z$ and the
factorials give this bound also with
the bounded complex squared distances.
Thus the matrix coefficients of $U_(l)^±$
there cost at most
$
                        exp(O(L))(2C)^(-l).
$
Each angular sum before this coefficient
costs at most $n C^l exp(O(L))$ by the
factorials and bounded vectors. Apply
(14) through $c_* n D$, then the geometric
tail. Since $L+log n=o(n D)$, we get
$
              norm(F)<=exp(-c' n D)
                                quad (4C<=abs(z)<=5C).
$
In particular for any fixed $a>=1$,
$
                     norm(F_a)<=exp(-a R+o(R))              quad (15)
$
there, by the field bounds and the
discarded vectors in (11), (12).

Let $Omega$ be the unbounded component of
$CC without cal(K)$. On each compact
subset of $Omega$, retained locations
stay a fixed positive distance away.
Consequently
$
          norm(F_a)<=exp(o(R)), \
                  norm(F_a-F_1)<=exp(-R+o(R)).             quad (16)
$
These estimates use $L+log n=o(R)$.
As in the #ac we aim to continue (15)
to compact subsets, at a fixed fraction
of its rate depending on the compact
set. The next argument avoids a long
chain of disks of shrinking radii.

#pagebreak()
= A vector logarithm

Write $F$ temporarily for any retained
field. Off its source locations
$U$ is real and $(Delta+T)U=0$, whence
$
        db F=(overline(dz U),-T U/(4L)), quad
                            norm(db F)<=L norm(F).
$
Adjoin a constant component and set
$
             f=(F,exp(-n)), quad V=log norm(f).
$
These functions are smooth off the poles
and $norm(db f)<=L norm(f)$. We claim
$
             Delta V>=divg X-2L^2, quad norm(X)<=2L          quad (17)
$
there for a real vector field $X$.

Use the Hermitian product linear in its
first entry and let $Pi$ be orthogonal
projection on the line of $f$. Put
$
       p=norm(f)^2, quad
        a=frac(⟨dz f,f⟩,p), quad
        d=frac(⟨db f,f⟩,p).
$
Then $2 dz V=a+overline(d)$. Direct
differentiation gives
$
  db a-dz d
    =frac(norm((I-Pi) dz f)^2-norm((I-Pi) db f)^2,p).
$
Indeed the mixed second derivatives
cancel. The derivatives of the second
entries give the difference of the
squared norms before projection, divided
by $p$. The derivatives of the denominators
use $(db p)/p=d+overline(a)$ and
$(dz p)/p=a+overline(d)$, giving
$-abs(a)^2+abs(d)^2$.

It follows that $Delta V$ equals
$4 Re(dz d)$ plus twice the displayed
difference. Take $X=2(Re d,Im d)$ and
use $abs(d)<=L$. This proves (17).

#pagebreak()
= Removing the divergence

On any fixed disk $D_0$ of center $z_0$
and radius $r_0$ define $X$ to be zero at
the finitely many poles and set
$
      H_(0)(z)=frac(1,2pi) integral_(D_0)
              frac(X(w) dot (z-w),abs(z-w)^2) dif "area"(w)
$
using real planar vectors. Then $H_0$ is
continuous with $abs(H_0)<=C' L r_0$. This
follows by integrability and translation
continuity of the kernel on bounded sets.
In distributions on the disk we have
$Delta H_0=divg X$, by convolving with
the gradient of the fundamental solution
$frac(log abs(z),2pi)$ and extending $X$ by
zero outside. We use this identity in the
open disk only.

Consequently
$
               V-H_0+frac(L^2,2) abs(z-z_0)^2
$
is subharmonic away from the poles, by
(17) and continuity. The correction to
$V$ is $O(L r_0+L^2 r_0^2)=o(R)$ for a
fixed disk. For each distinct source
position $Z$ in the disk add also
$
                       log frac(abs(z-Z),2 r_0).
$
The result extends to a continuous
subharmonic function on the disk.
Indeed the sum of the vectors at each
retained position has strictly positive
first coordinate by (12). The local
expansion on page fifteen shows that
$abs(z-Z) norm(f)$ tends to a strictly
positive finite number there. Thus the
corrected log has a finite limit, and the
isolated singularity for subharmonicity
is removable. This step requires no
uniform lower bound on the individual
limits and handles coincident positions.

#pagebreak()
= Continuing on fixed disks

For every compact $E'$ in $Omega$ we have
$
                 norm(F_1)<=exp(-R+o(R)) quad "on " E'.      quad (18)
$
Indeed take any fixed $a>=1$. Use finitely
many chains of disks along paths in $Omega$
from the open annulus in (15) to cover
$E'$. As on page twenty-one of the #at,
take a radius $r$ on each path so the
disks of radius $4r$ there stay compactly
inside $Omega$, start with a disk of
radius $r$ inside the annulus and advance
in steps of at most $r$. All these disks
are free of retained poles for large $n$.

On each such disk apply the preceding
correction to the logarithm with
$F=F_a$. The resulting subharmonic
function has upper bound $o(R)$ on the
outer disk by (16). If $V<=-p R+o(R)$
on the disk of radius $r$, the subharmonic
three-circle inequality gives
$V<=-p R/2+o(R)$ on the disk of radius
$2r$ by interpolation with the radius
$4r$. One can start with (15) since
$n/R->infinity$. Disk closures can be
taken in slightly larger disks as needed.

The resulting bound on $E'$ has rate
$c_(E') a$ with $c_(E')>0$ independent of
$a$. Take $a$ large enough there and
use the difference estimate in (16).
This proves (18). It is important that
the same $F_1$ works on every compact
set, though the starting index can vary.

#pagebreak()
= An exterior half-disk

Choose $Z_* in cal(K)$ of maximal real
part. Let $0<r<1$ be fixed, to be made
small later. Use the logarithm $V$ from
page seventeen with $F=F_1$ on the disk
of radius $4r$ about $Z_*$. Write $cal(P)$
for the distinct retained positions
inside this disk. We claim for
$abs(z-Z_*)<=r/2$ that
$
   V(z)+sum_(Z in cal(P)) log frac(abs(z-Z),8r)
                                  <=-c_2 R+o(R)             quad (19)
$
with $c_2>0$ absolute, using the
extension at poles.

Choose a boundary radius in $[2r,3r]$
whose circle misses all disks of radius
$n^(-3)$ around retained positions.
Deleting the corresponding radii costs
at most $2 n^(-2)$. On this circle
$V<=o(R)$ by the kernel bound and (10).
On the arc with
$
                     Re(z-Z_*)>=abs(z-Z_*)/2
$
we have $V<=-R+o(R)$ by (18), since
these arcs lie in a fixed compact subset
of $Omega$ for the chosen $r$.

Apply the full correction of page
eighteen. The pole terms are nonpositive
and the other terms cost $o(R)$. On
the interior disk of radius $r/2$ the
Poisson kernel relative to the center
is bounded below by $3/5$, as the ratio
of radii is at most $1/4$. The arc has
one third of the circle. The Poisson
bound now proves (19), for instance
with $c_2=1/6$.

#pagebreak()
= A short contour

Use (12) at threshold one and choose a
retained label with position $Z_n->Z_*$
and vector of first coordinate at least
$exp(-o(R))$. Let $a_0>0$ be a small
absolute constant. On each circle
$
         abs(z-Z_n)=s, quad frac(a_0,2L)<=s<=frac(a_0,L)
$
which contains no retained position on
the circle itself, we claim
$
                             max V>=-o(R).                  quad (20)
$

Use the change of basis on pages nineteen
and twenty of the #at on the disk of
radius $2a_0/L$ about $Z_n$. To check
the scale, $db F_1=Q F_1$ off the poles
with a measurable matrix of norm at most
$L$ by page seventeen. Take the rank one
map on the line of the vector, extended
by zero on its orthogonal complement,
and zero at zeros and poles. The Cauchy
integral operator solving the $db$ equation
on this disk costs at most $8a_0/L$ in
supremum norm. Thus $8a_0<=1/12$ gives
a continuous matrix $M$ within $1/10$
of the identity with $db M=-M Q$ in
distributions, by contraction.

As in that proof $M F_1$ is holomorphic
off the poles, by the distributional
product rule there. Its product with
$z-Z$ has limit
$
                 frac(1,4pi L) M(Z)(0,sum_(Y_i=Z) v_i)
$
at each source $Z$, summing over the
retained labels. This gives a meromorphic
extension. Only this shrinking disk needs
a matrix close to the identity.

#pagebreak()
= The cost of nearby poles

Take the first coordinate of the second
block of $4 pi L M F_1$. At each pole the
residue has real part at least $4/5$
times the sum of first coordinates there,
by (11) and the bound on $M-I$. On the
circles of page twenty-one, integration
therefore gives
$
                    C' L s max norm(F_1)>=exp(-o(R)).
$
This proves (20) since $L s<=a_0$.

For large $n$ all these circles lie inside
$abs(z-Z_*)<=r/2$ as $L->infinity$. Use
(19) at a point of maximum $V$ and the
radial lower bounds for distances to the
poles. For almost every such $s$,
$
       c_2 R<=o(R)+sum_(Z in cal(P))
                  log frac(8r,abs(abs(Z-Z_n)-s)).
$
The errors are uniform in those radii.
Average in $s$. The contribution of a
pole at distance $d$ from $Z_n$ is at
most
$
                   log frac(C' r,d+1/L)
           <=log^+ frac(C' B r,d+1/N).                      quad (21)
$
The constant depends only on $a_0$.
Indeed after scaling by $L$ we need an
upper bound for
$
        log(1+x)-avg_(a_0/2<=y<=a_0) log abs(x-y)
$
at $x=L d>=0$. Use log integrability
on bounded sets and direct comparison
elsewhere. The second inequality in
(21) uses $L=B N$ and $B>=1$.

#pagebreak()
= Conclusion and use

First take $epsilon P<c_2/2$ in (9)
after choosing $P$ on page twelve. Now
use any fixed $r$ small enough that
$C' B r<=r_1$ in (21). We were free to
make this choice after the selection of
the good stages, since (18) holds on
every fixed exterior compact set.

The sum in the averaged estimate on
page twenty-two is bounded by (13) at
$Z_n$. Counting distinct positions in
$cal(P)$ can only reduce the upper bound
with the nonnegative log terms. We get
$
                      c_2 R<=o(R)+epsilon P R,
$
a contradiction. This proves (1).

The result can also be used for the
chosen positive list in the bounded
number case of #aj, under the separation
hypothesis (2) there and the weight
normalization there. Indeed pages fifteen
and sixteen there show how to make the
scalar contact construction using only
the high range of moments available from
harmonic interpolation. The remaining
moment test here on page thirteen uses
exactly the same degree range as in that
transfer, with no larger coefficient costs.
The other lists can have signed weights
as allowed there. They play no part in
the count test (6).

For the #sl apply (1) to its inverse
positions with weights proportional to
$q_i/d_i$. Require the original sum on
the positive list used for normalization
to be at least $exp(-o(n log n))$. Then
(1) supplies the moment input at any
fixed $E=epsilon n log(n+2)$ for
$epsilon>0$, leaving the other chart
and branch assumptions in force.

#pagebreak()
= Why a small scale enters

The defect in (17) costs $O(L^2)$ on
fixed disks, leading to the width condition
in (2). The logarithm in (5) has a
different origin. Even if a single pole
has a large residue, our short contour
has radius comparable with $1/L$.
Many locations concentrated that close
to the pole can make the correction in
(19) very large there.

An illustration uses a simpler scalar
equation $Delta+L^2$. Replace $T$ by
$L^2$ in the convergent series for $U_l^±$
on page thirteen. Place equal positive
weights of sum one at $m$ equally spaced
angles on a circle of radius $x/L$ where
$
                sum_(k>=0) frac((-x^2/4)^k,(k!)^2)=0.
$
Such an $x$ exists between zero and
three by the series test on page three
of the #at. The angular sum of order
zero vanishes. So do all positive
orders below $m$ by the roots of unity.
At order $m$ the sum has modulus at most
$
            (x/L)^m sum_(k>=0) frac((x^2/4)^k,(k!)^2).
$
This can be much smaller than an exponential
of fixed rate in $m$ as $L$ grows.
This illustration does not realize the
full system of derivative vectors or
give a counterexample to (1).

The unrestricted transverse count problem
for wider tubes remains open here, as does
a general moment bound for arbitrary
three-dimensional positions.