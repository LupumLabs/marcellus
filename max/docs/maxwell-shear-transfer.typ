#set document(title: "A fixed power for positive tubes and transport in a scalar chart")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14.3pt, lang: "en")
#set par(leading: 0.73em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let se = link("maxwell-shear-entropy.typ")[shear argument]
#let lt = link("maxwell-log-tubes.typ")[logarithmic tube argument]
#let ae = link("maxwell-axial-entropy.typ")[axial entropy argument]
#let at = link("maxwell-axial-tube.typ")[axial tube argument]
#let aj = link("maxwell-axial-jets.typ")[jet argument]
#let sl = link("maxwell-scalar-levels.typ")[scalar level argument]
#let dp = link("maxwell-distance-priority.typ")[distance priority theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let card = math.op("card")
#let avg = math.op("Avg")
#let dist = math.op("dist")

= A fixed power for positive tubes

Use at most $n$ points $a_i=(t_i,X_i)$ in
the real unit ball in three dimensions,
with orthonormal coordinates allowed to
vary. Take positive weights $w_i$ of sum
one. With bilinear product and Hermitian
norm define
$
 M_k=sup_(norm(z)=1,z dot z=0)
                    abs(sum_i w_i (z dot a_i)^k).
$

*Theorem 1.* Fix $0<eta,c<=1$, $C,C'>=1$
and an integer $J>=1$. Put
$
 D &=10+C+C'+c^(-1)+J+eta^(-1), \
 H &= D^a, quad alpha=exp(-exp(H)), quad
              kappa=eta/(512J)
$
for a sufficiently large absolute $a$.
Each label must satisfy at least one of
$
 norm(X_i)&<=C n^(-1+alpha), \
 w_i&<=e^(-H n), \
 min_(1<=j<=J) norm(a_i-(c_j,0))&<=e^(-H)
$
for $J$ moving centers $c_j in [-1,1]$
including zero. Suppose some label has
$
            abs(t_i)>=c, quad w_i>=e^(-C' n).
$
Then for all sufficiently large $n$ in
terms of these data, there is an integer
$
       kappa n<=k<=eta n, quad M_k>=e^(-H n).                 quad (1)
$
There are no other count, spacing or
relative weight hypotheses.

#pagebreak()
= What a fixed fraction gives

The #se gives a moment of order $o(n)$
with log cost $o(n log n)$ for tube
radius $n^(-1+o(1))$, under its extra
label conditions. Already by diagonal
selection it gives a fixed positive power
gain in radius if both tolerances in its
conclusion are fixed positive fractions.
Indeed counterexamples at powers tending
to zero and sizes tending to infinity
would contradict that result.

Here we obtain a dependence of the power
on the data, a lower endpoint on the
degree, a log cost linear in $n$ and
fixed thresholds on the extra labels.
The proof uses the estimates of that
argument, with a quantitative replacement
for its final compactness step. We
also allow complex weights on other
axes, tracking their total cost.

One application *only requires a fixed
fraction*. In the #sl suppose the log
precision $E$ satisfies
$
                    E>=c' n log(n+2)
$
for fixed $c'>0$. We show that the full
conclusion for sign transport there holds
in a tube as in Theorem 1, with $eta$
sufficiently small for the chart and $c'$.
Use the mass $Z$ and rival cost $B_*$ within
the budget on page thirty.
The lower bound on $E$ and the tube
condition are imposed on different
objects. The chart governs a motion in
space. The tube concerns inverse sites
from its real center or a nearby point.

These are paper results. In particular
we do not prove an $o(n)$ order at one
fixed positive power or make the power
uniform as $c'$ decreases to zero.

#pagebreak()
= Tracking the losses

We use the following conventions in
proving Theorem 1. Call bounds
$
              D^b, quad exp(D^b), quad exp(exp(D^b))
$
respectively polynomial, single exponential
and double exponential in the data.
Here $b$ is absolute and can increase.
A positive parameter has a given inverse
bound if its reciprocal has that bound.

We work by contradiction on a sequence
with fixed data and
$
              M_k< e^(-H n) quad (kappa n<=k<=eta n).        quad (2)
$
Use a partition according to the three
permissions on page one. Use the first list
as the tube. Use $h=n^(-1+alpha)$,
$N=n h$, $X_i=h Y_i$ there. We can and do
require $alpha<1/100$. In the proof we
make only the following demands on $H$
and $alpha$.

+ $H$ is sufficiently large with
  polynomial requirements.
+ $alpha$ is sufficiently small with
  double exponential inverse requirements.

The constants in these demands are
independent of $H$ and $alpha$. Limits
and little-oh errors can be taken after
fixing all constants, passing to further
subsequences. We do not give a bound for
the starting size $n$.

In references to formulas we use the
numbering of the named argument. We
keep its notation locally when estimating
the constants. In particular the positive
coefficient of the smoothed log potential
in the #lt will here be called $gamma$
to distinguish it from the width exponent.

#pagebreak()
= A contour using the high degrees

Apply pages six through nine of the
#ae as on page four of the #lt with
$
 d=n^(-1/3), quad gamma=eta/64, quad
                  beta_j=beta_*=eta/(64J).
$
Here $h<=d^2$ eventually and
$N^2+log n=o(n d)$. The only change
needed for the data of Theorem 1 is in
the scalar estimate (8) of the #ae.

Indeed take the polynomial $Q$ there,
of degree below $eta n$ with real roots
of modulus at most four. Its order at
zero is at least $s=ceil(kappa n)$ by
the chosen center exponents. For the
projection $z_i=t_i+ii (a_i)_2$ subtract
the Laurent terms through order $s$ from
$sum_i w_i/(z-z_i)$ as in (15) on page
fifteen of the #aj. The divided
differences then use only moments of
orders $s$ through $deg Q-1$, with
projection normalization and coefficients
costing $exp(O(n))$ on $abs(z)<=12$.
The error in replacing $Q(z)$ by $Q(z_i)$
is at most $exp(-H n+O(n))$ by (2).

On the extra labels the weighted
$Q(z_i)$ terms off disks of radius
$n^(-4)$ cost at most
$
               exp(-H beta_* n/2+O(n)).
$
Use either the tiny weight or the factor
at the specified center to order at
least $beta_* n/2$. Inadmissible tube
labels use that factor at distance at
most $d+C h$. All constants in these
$O(n)$ bounds are absolute, by the
bounded roots and $deg Q<=n$.

#pagebreak()
= Uniform control of the support

Consequently the remainder $exp(-n B_n)$
in (8) of the #ae can be taken with
$B_n=frac(H beta_*,4)$ for large $H,n$.
The rectangles on page nine there avoid
zero and hence the subtracted Laurent
terms do not affect the residue argument.

In its (9) we can use endpoints on either
side of the given witness with
$v$ bounded below by a negative polynomial
in the data. Indeed on either side use
length $c/4$ away from zero in $[-2,2]$,
avoiding the forbidden intervals at the
centers, roots and projections of total
length $o(1)$. The log integrals give
$integral_(-2)^2 abs(v)<=O(1)$. Thus
a polynomial requirement on $H$
ensures a nonempty admissible set and
$
             -D^b<= A_0<=O(1)
$
for an absolute $b$, with $-B_n<A_0-1$.
In particular we can now use (10)
and (11) there without any remainder
from this new threshold.

For clarity, the resulting probability
$nu$ on real tube coordinates has
$
 v(t)&=sum_j beta_j log abs(t-c_j)
   +gamma integral log sqrt((t-u)^2+d^2) dif nu(u), \
 g_i&=A_0-frac(log w_i,n)-v(t_i)>=0
$
at admissible labels, with equality at
the labels used to form $nu$. Put
$g_i=infinity$ at the remaining tube labels.
The support stays at inverse single
exponential distance from the centers,
since $v(t_i)>=A_0$ there and each
$beta_j$ has polynomial inverse. Also
$
 integral.double log^+ frac(1,abs(t-u)+d)
                              dif nu(t) dif nu(u)<=D^b
$
by the same lower bound and the
polynomial inverse of $gamma$.

#pagebreak()
= Choosing the intervals

Take simultaneous limits of the centers
and of $nu$ weakly. The last estimate
implies the limiting measure gives each
interval of length $r<1/2$ mass at most
$
                       sqrt(D^b/log(1/r)).
$
Use truncated kernels and the lower
bound on pairs in the interval. Thus
there are no atoms.

Use the nested intervals on page twelve
of the #ae. Write $I$ for its largest
interval, reserving $J$ for the number
of centers. We may require all their nesting
gaps and their separation from the
centers to have single exponential
inverse and a smaller interval strictly
inside $J_0$ to have limiting mass of
polynomial inverse size. To see this,
remove small neighborhoods of the
centers missing the support, of radii
with single exponential inverse, and choose
a remaining component in $[-2,2]$ of
mass at least $1/(J+1)$. Use closed
endpoints and trim inside $(-2,2)$.

Use this interval as $I$. Take a
subsequential limit of a maximizer of
$v$ in $I$. Remove collars
about this point and the two endpoints
of radius $100 exp(-D^(b'))$ for sufficiently
large absolute $b'$. Their total limiting
mass is at most $1/(2(J+1))$ by the
displayed interval bound. One side still
has mass at least $1/(4(J+1))$. Take
the nested subintervals on that side
using the available collars, leaving
space for further fixed shrinkages.
This ensures monotonicity of the envelope
$w$ of page five of the #lt on a
neighborhood of $J_2$.

The bound on $w$ there is single
exponential. It is bounded above,
and its negative part has bounded
integral since $w>=v$. Use monotonicity
on the available longer interval.

#pagebreak()
= The power gain at the cutoff

Now use pages five through eight of
the #lt. We record why the constants
in the gain and the size of the good
set can use single exponential bounds.

In (5) there $C_1$ has such a bound.
Indeed the cost in log modulus in
(8) of the #ae divided by $n$ is
$O(d)$ beyond $A_0$ by pages seven and
eight there, using $h/d<=d$ eventually.
The errors in moving real endpoints by
$O(n^(-3))$ use the inverse distance
to centers and $1/d$. The chord argument
on page eleven there costs an absolute
constant times the nearby mass. This
gives the assertion about (5).

For (6) and (7) of the #lt, use cutoffs
with first derivatives bounded by a
constant times inverse gaps. The
convolutions of the parts away from
the test interval cost at most a fixed
power of inverse gaps by log integrability
and logarithmic growth. In the horizontal
integral use the variation of $w$ on
$J_2$ and the $O(d)$ integral error
from (5), as on page twelve of the
#ae. In the pointwise estimate (7) the
extra conversion from the Poisson
integral of $nu$ to $Re Phi$ costs at
most a polynomial inverse of $gamma$.
Thus all these estimates have single
exponential constants.

Keep the error from (5) split. The
$O(d)$ term costs an additive constant
since $y>=d$. The interval mass in
(5) has an *absolute* coefficient by
the chord argument. Its cost is at
most
$
        C frac(d,y) (P_y ast nu)<=frac(2C,pi gamma) Re Phi
$
by the comparison of Poisson kernels
on shifts of at most $12d$, with $C$
absolute. The main Poisson derivative
has one sign by monotonicity. Thus
for one fixed sign
$
                 plus.minus Im Phi>=-K-D^b Re Phi
$
with $K>=1$ of single exponential size.

#pagebreak()
= Length available for selection

Use $K+Phi$ in place of $1+Phi$.
Its sector has angle at most $pi-lambda$
for some $0<lambda<1$ of *polynomial*
inverse. Take $p=1+lambda/(2 pi)$.
After rotation the real part of
$(K+Phi)^p$ dominates its modulus times
a constant times $lambda$. The area
and contour argument on page seven
of the #lt now gives (8) there with
a single exponential bound. Indeed
the area cost uses $1/(2-p)$ and the
horizontal integral, selecting sides
costs inverse gaps and converting the
real part back costs $O(1/lambda)$.
Write $sigma=1-1/p$, of polynomial
inverse.

The set in our smaller interval within
$d$ of the support has length of single
exponential inverse. In fact the integral
of $P_d ast nu$ there is at least an
inverse polynomial by using the mass
on a still smaller interval. Here
$P_d$ is the Poisson density. Hölder's
inequality with (8) raises single
exponential factors to at most
$1/sigma$, still giving such factors.

The maximal inequality in (9) there
gives a set $E_n$ of length
of single exponential inverse. Its
constant $C_8$ has single exponential
size, by the integral bound and total
tube count at most $n$. In particular
$
       card{i " in tube": abs(t_i-x)<=r}<=C_8 n r
$
for all $x in E_n$, $r>0$. Also a label
with $g_i=0$ has $abs(t_i-x)<=d$.
This supplies page three of the #se.

#pagebreak()
= Quantitative selection

Use the scales $Q,K,L,B,K_+,L_+$ on
page twenty-one of the #se, with
integer $b_0=ceil(11/sigma)$. Thus
$
 Q &= ceil(log_(2)(2 N log n)), quad K=b_0 Q, \
 L &= 2^K, quad B=L/N, quad
             K_+=K+ceil(log_2 Q), quad L_+=2^(K_+).
$
In particular $Q->infinity$. Require
$L_+<=n^(1/100)$ eventually, possible
by $b_0 alpha<1/200$. Put
$
       zeta_n=frac(1+K_++log Q,log n).
$
Then $limsup zeta_n<=D^b alpha$.

We use (4) and the sum in (5) of the
#se for one fixed $P>=1$ of at most
single exponential size. For any
sufficiently small fixed $tau>0$
we can make that sum at most
$
            K_1 (sqrt(tau)+tau^(-b_1) zeta_n)+o(1)          quad (3)
$
provided $limsup zeta_n<tau^3/K_1$.
Here $K_1$ is single exponential, the
upper threshold on $tau$ has single
exponential inverse, and $b_1$ is
absolute. We justify this by keeping
the errors in pages five through
twenty of the #se.

The allowed $b$ still number order
$log n$ since $delta=2^(-b-K_+)$
ranges between $n^(-1/4)$ and $n^(-1/5)$.
In this paragraph $b$ indexes cells.
We have $b> (log_2 n)/6$ for large $n$.
In particular the far shear tail at
the end of page ten still tends to
zero, since $sum_l frac(2^(-2b),r_l)<=2^(1+K_+-b)$.

#pagebreak()
= Errors in the rank selection

The pair estimate (8) there has
error at most a single exponential
times $zeta_n$ by its stated bound.
The same applies to the average mass
of changing gaps on page eleven, by
counting the $b$ with $delta/Q<g_i<=P rho$.
All constants for these estimates and
the sum of the tails (10) have at
most single exponential size. Indeed
the regular cell bounds are linear
in the count constant up to absolute
factors. The comparisons of $U,V$
in (9) use a shift $O(1+log(P+1))$
in their dyadic indices, and otherwise
only powers of $P+1$ by the angle
and shear integrals.

Use the events $A,B$ of pages five
and fifteen there. Take $a_0$ one
eighth of the probability of the
Lebesgue population, so that $a_0$ and
$PP(B)$ have single exponential inverses.
For $0<tau<a_0$ take the smooth cutoff
on page fifteen by fixed rescaling,
with the first two derivatives bounded
by $O(tau^(-2))$. Formula (7) there
costs $O(zeta_n)$ for the mean square
comparison of $p_(k_f)^E$ with $p_b^E$,
and $O(frac(1+K_++D_2,log n))$ for the
sum of the refinement errors before
the derivative factor. Here $D_2$
is fixed once $tau$ is chosen. The
recoloring cost for each step is
bounded absolutely by monotonicity
of eligibility.

Thus the lower bound on the probability
in (13) there is at least
$
    c_0 tau-K_2 tau^(-2) zeta_n-o(1)
$
with $1/c_0,K_2$ at most single
exponential. Under the requirement
in (3) this is at least $c_0 tau/2$.

#pagebreak()
= Neighboring axial cells

Use $D_0=ceil(4 log_(2)(1/tau))$ on page
twenty of the #se. All of $D_1,D_2,D_3$
there are
$
                 O(1+D_0+log(C(P+1))).
$
For the pairs kept in (16) the
coefficient of $d_r$ is bounded by
a constant times the regular cell
bound, independent of these integers.
Consequently the main terms after
conditioning cost at most
$
           K_3 (1+D_0)^2 tau
$
for a single exponential $K_3$. Indeed
each split contributes to at most
$(2D_2+1)(D_0+1)$ comparisons and on
the event in (13) the sum of the $d_r$
is at most $tau$.

The expected comparison error *before*
conditioning, at a single $l,r,w$
summed over $b$, costs at most
$
       K_4 2^(D_3) (1+D_3+D_2+D_0)
$
by pages seventeen through nineteen
there. The mass ratio costs $O(2^(D_3))$
times the regular cell bound, and
(7) and the entropy comparison (14)
cost at most an absolute constant
times the number of intervening levels.
There are at most
$(1+K_+)(2D_2+1)(D_0+1)$ comparisons.
Averaging and conditioning thus costs
at most $K_5 tau^(-b_1) zeta_n$ with
$K_4,K_5$ single exponential and $b_1$
absolute.

The discarded pairs on pages ten to
twelve and seventeen cost at most
a single exponential times
$
            (1+D_0)^2 2^(-D_0)+zeta_n
$
plus $o(1)$ before conditioning. Dividing
by $c_0 tau/2$ and using
$(1+D_0)^2 tau=O(sqrt(tau))$ proves (3).


#pagebreak()
= The analytic scales

Follow pages twenty-one through
twenty-nine of the #se, taking the
sum in its (5) at most a small fixed
$omega$ instead of tending to zero.
We record which losses enter the
choice of $omega$. Put
$
 R&=n delta, quad rho=L_+ delta, quad
        m_l=n rho 2^(-l), quad s_l=2^(-l), \
 d_1&=delta/Q^(b_0), quad u=abs(t_i-x)/delta.
$
In particular
$
           n^(3/4)<=R<=m_0<=n^(81/100), quad d=o(d_1).
$
Here $x$ and the label $*$ are from
(4) of the #se, so $g_*<=delta/Q$
and $abs(t_*-x)<=delta/Q$.

Use the multiplier $G=p_0 P_0$ on
page twenty-two there. In its construction
on pages fifteen to twenty-one of the
#lt use our $gamma,beta_j$ in the smoothed
potential. All the positive real
suppression rates in (23) there and
(18), (21) of the #se may have single
exponential inverses. Indeed the
fixed outer radius can be chosen of
single exponential inverse by the
interval gaps. The exponent budget
$sum_l frac(q_l,r_l)$ including the two extra
factors is at most
$
     C_1 a_4 n (1+1/sigma+b_0)
$
for absolute $C_1$ and the common
multiplier parameter $a_4$, by summing
the geometric and constant parts on
page nineteen of the #lt. The extra
factor at $rho$ fits because $L_+ delta$
tends to zero. The last scale with
$u<=U_0$ also fits since $Q rho->0$.

#pagebreak()
= Dependence of the rates

The Taylor approximation on page
twenty of the #lt therefore permits
$a_4$ with polynomial inverse. Use
(19) there and boundedness of
$r log(1+9/r^2)$ to bound the real
negative log and the log of the
complex upper bound on radius six
by $C_2 a_4 n (1+1/sigma+b_0)$ with
absolute $C_2$. Take this smaller than
$eta n/100$. The Taylor tail on radius
three uses order $floor(eta n/8)$ and
a factor two in radii. In the real
gains use the factor at distance scales
between half the distance and the
distance, or the last indicated factor
for the log tail. This gives the rates
on page twelve up to absolute factors
times $a_4$, since rounding is negligible.

The smoothing error in (21) of the
#lt is still absorbed for every fixed
choice of these constants by
$Q^(-b_0 sigma)->0$. That bound and
the derivative estimate (20) there
use (9) to (11) and (15) to (18)
there with fixed constants. These
arguments on intervals use $d=o(d_1)$,
$Q^(b_0)=n^(o(1))$ and hold unchanged.

For nonlocal tube labels the gain
$e^(-c_2 n)$ in (20) of the #se may
have *any* fixed $c_2>0$ supplied
by compactness. Indeed the proof of
(24) on page twenty-two of the #lt
uses the same real envelope estimates
and absence of atoms already obtained
here. Since $m_0=o(n)$ this term does
not constrain decay rates on scale $m_0$.
The same is true of the Cauchy radius
in that argument since $B->infinity$.

#pagebreak()
= Rotation and harmonic tests

The shear parameter in the orthogonal
map on page twenty-three of the #se
is $O(h/rho)=O(n^(-74/100))$. Consequently
$
 abs(t'_i-t_i)&=O(n^(-148/100)), \
 abs(Y'_i)&<=C_6 (1+u/L_+), quad u=O(n^(1/4))
$
with $C_6$ polynomial. The log change
of the local positive entry on page
twenty-four there is
$
 O(n^(-48/100)(1+u Q^(b_0))^(1-sigma))=o(1).
$
The bound $frac(L^sigma,N)>=2^(9Q)$ is
unchanged. For the angular series
there, $L abs(Y'_i) A_i=O(n^(51/100))=o(R)$
with $A_i=max(1,(u/U_0)^(1-sigma))$.
These inequalities suffice for the
bounds on pages twenty-five and
twenty-six there.

For the harmonic tests on those pages
the row and angular indices are
$O(m_0)$, so each is $o(frac(n,log n))$.
Their absolute coefficient sums, also
in the variables shifted by each
center, are bounded by $exp(D^b n)$.
Indeed $G$ has coefficient sum
$exp(O(n))$ from the bounded roots
and Taylor estimate. The differentiated
coefficients and factorial sums cost
$exp(O(n))$ as on page twenty-four
of the #lt. The angular normalization
$n^m$ costs $exp(o(n))$. Composition
with the affine isometry and any
center translation costs at most a
constant to the power of the degree.
Division by $W=exp(n A_0)$ is covered
as well, by page five here.

#pagebreak()
= Removing the extra labels

The tests have degree below $eta n$.
Before the small translation of the
shifted origins their minimum degree
about every indicated center is at
least $beta_* n/2$. As on page
twenty-seven of the #se the part of
degree below $beta_* n/4$ after composition
has coefficient sum at most
$exp(-c_3 n log n)$ for some $c_3>0$.
Indeed the centers move by at most
$O(n^(-74/100))$ and each such term
uses at least $beta_* n/4$ small constant
factors. This includes the expansion
about zero.

Each homogeneous part is harmonic by
the test construction. For degree $k$
at least $beta_* n/4$ about zero use
(9) of the #at, bounding its weighted
sum by
$
               (2k+1) 2^(k/2) M_k
$
times its supremum on the real unit
sphere. These orders are covered by
(2). Removing the extra labels costs
at most
$
        exp(-c_3 n log n)+exp(D^b n-H beta_* n/4)
$
after adjusting constants, by the
tiny weights or the shifted expansions.
Thus our second use of the moments
gives total error at most $e^(-n)$ by
a polynomial requirement on $H$.

This suffices where page twenty-seven
of the #se used $exp(-c_7 n log n)$.
In particular the other errors in
(22) there, on scale $m_0$, still give
(23) there. There are no further
invocations of the original moment
or extra label assumptions.

#pagebreak()
= The pole budget

We detail the constants for the field
on pages twenty-eight through thirty
of the #se. The vector cutoff fraction
$a_5$ there can be taken a sufficiently
small absolute multiple of the rate
$c_3$ in its (21). The angular cutoff
fraction $a_6$ can also have single
exponential inverse. Indeed for the
outer labels the cost
$m log^+ abs(Y'_i)$ must be absorbed
in half the additional gain (18) there
when $m<=a_6 m_0$. Use
$
 log^+ abs(Y'_i)<= log(2 C_6)+log(u/L_+)
                              quad (u>=L_+).
$
For inner tails absorb $m log(2C_6)$
in half the gain
$floor(a_5 m_0) log 2$. Thus (23) and
the exterior estimate (24) there have
rates with single exponential inverses.
For the latter use $C_8=max(1,2 C_6)$
in its kernel expansion. The losses
$O(L)+o(R)$ in log are negligible and
the high angular tail costs the fraction
$a_6$ times $log 2$ in the rate.

We can therefore use $epsilon$ of
single exponential inverse on page
twenty-nine there. The estimates for
the decreasing lists, including the
artificial component and subharmonic
correction, hold because
$L^2+log n=o(R)$ and $m_0=o(n)$.
The last list $I_(K_+)$ contains $*$
and has at most $Lambda R$ labels for
some $Lambda>=1$ of single exponential
size. Indeed $u>=1$ is excluded by
(21) there with $epsilon<c_3/10$, so
page eight here applies. We have
$v_(*,0)>=exp(-o(R))$.

#pagebreak()
= Carrying a fixed error into the disk

Take $P=8 C_8+4$ on page nine here.
This suffices also for $g_i<=P m_l/n$
in (25) of the #se by the bound
$log v_(i,0)<=-n g_i+o(R)$ and by
decreasing $epsilon$ below one. Denote
its quantities on page thirty by
$e_l$. We require $sum_l e_l<=omega$.
Then (28) there holds with these
$e_l$. The lines on pages thirty and
thirty-three can still miss all disks
of radius $n^(-4)$ since
$L_+^(-2)>=n^(-2/100)$.

Use its strips and estimates (29) to
(32). The constant in (29) can have
single exponential size.
For example, for $abs(t-q)>2s$ its
far tail estimate after convolution
uses $b'/s<=8 C_8$ to replace $b'/s$
by $min(1,b'/s)$ up to this factor.
For (30) we need just a fixed
rectangle about zero. Thus for fixed
$a_7=1/200$, on part of the final disk
$
 z=Y'_*+a_7 w/L, quad abs(w)<=1/4, quad
                  X=Re z-y_*-xi>0
$
we have
$
 V_K<=-p m_0 X/2+o(R)
                 +K_6 omega m_0 X+G_K,                       quad (4) \
                 integral_(abs(w)<=1/4,X>0) G_K dif A(w)
                                    <=K_6 omega m_K.
$
Here $p=epsilon/(100 C_8)$, $K_6$ is
single exponential, $G_K$ is the final
nonnegative strip sum and $A$ denotes
area. These are the two estimates on
page thirty-five there *before* making
the summed cost tend to zero.


#pagebreak()
= A meromorphic log with a deficit

Require $K_6 omega<=p/4$. Use the
meromorphic scalar $f$ for the last
list on $abs(w)<1$ as on page thirty-six
of the #se. In detail, in these coordinates
the field of that list has antiholomorphic
derivative bounded in norm by $a_7$
times its norm off the poles. The
Cauchy integral construction there has
contraction factor at most $4a_7$ and
gives a matrix within $1/10$ of the
identity. After applying it, take
$4 pi a_7$ times entry zero in the
second block. The poles are simple,
at most $Lambda R$ in number, with
positive real parts of residues. The
residue at zero has real part at least
$exp(-o(R))$ by the bound for $*$.

Put $v=frac(log abs(f),R)$. At every radius
$0<r<1$ avoiding poles,
$
                  max_(abs(w)=r) v>=-o(1)                   quad (5)
$
by integration. Also $v<=o(1)$ off
closed disks of total radii $o(1)$ by
the field bound on page twenty-nine
there. The excluded radii in these
coordinates cost $O(L n^(-3))$.

Fix $0<r_0<1/16$. On the sector
$
        r_0<=abs(w)<=1/8, quad Re w>=abs(w)/2
$
we have $X>=a_7 r_0/(4 L)$ eventually.
Thus (4) gives $V_K<=-p a_7 r_0 m_K/32$
except on area at most $K_7 omega/r_0$,
with $K_7$ single exponential, by
Markov's inequality. Since $m_K>=Q R$
and $Q->infinity$, the change of list
on page twenty-nine there gives, off
these exceptions and the disks,
$
                         v<=-epsilon+o(1).                 quad (6)
$

#pagebreak()
= Oscillation on centered circles

We prove the following bound with
an absolute $C_9$, using only the pole
budget, the upper bound off disks
and (5). Write $v_(r)(theta)=v(r e^(ii theta))$.
Then
$
  integral_0^(1/8)
        (max v_r-avg v_r) frac(dif r,r)<= C_9 Lambda .      quad (7)
$
We can omit the finitely many radii
of zeros and poles in the range.

Choose $4/5<b<9/10$ with the whole
circle missing the disks and zeros and
poles. In $abs(w)<b$ use
$
 v(w)=u(w)+frac(1,R) sum_("poles " q) G_(q)(w)
               -frac(1,R) sum_("zeros " q) G_(q)(w), \
      G_(q)(w)=log abs(frac(b^2-overline(q) w,b(w-q))).
$
Use only points in this disk with
multiplicity. The remainder $u$ is
harmonic there by cancellation and
$u<=o(1)$ by the boundary estimate.

Pick $r$ in $[3/10,2/5]$ where the pole
sum divided by $R$ is at most $C Lambda$
on the entire circle. Indeed each
Green function costs at most
$log(2/abs(r-abs(q)))$, with bounded
integral in this interval. At a point
of (5) on this circle we therefore have
$
                    1-u+frac(1,R) sum_("zeros " q) G_q
                               <= C Lambda
$
with an absolute constant. Both terms
are nonnegative for large $n$. Each
zero in $abs(q)<=3/5$ costs at least an
absolute positive constant before
normalization by $R$, by the formula
for $G_q$. Thus the total number of
these zeros is at most $C Lambda R$.

#pagebreak()
= Integrating a single charge

In $abs(w)<3/5$, the positive harmonic
functions $1-u$ and the sums of Green
functions over more distant zeros or
poles divided by $R$ are bounded at
the selected point by $C Lambda$.
By Harnack's inequality and the interior
gradient bound their gradients on
$abs(w)<=1/8$ are bounded by $C Lambda$.
The log numerators from all the closer
points give the same gradient bound
after normalization. Thus up to a
function with this bound, $v$ is a sum
of at most $C Lambda R$ terms
$
                    plus.minus frac(1,R) log abs(w-q).
$

The gradient contribution to the
integrand in (7) before $frac(dif r,r)$
is at most $C Lambda r$. For each
log term with $s=abs(q)>0$ take
$t=min(r/s,s/r)$. The difference
between its maximum and its mean is
at most
$
                     frac(1,R) log frac(1,1-t).
$
Indeed the circle mean of the plain
log is $log max(r,s)$, and
$log(1+t)<=-log(1-t)$. At $q=0$
the difference vanishes. The integral
on the full positive axis of the last
bound is
$
             frac(2,R) integral_0^1 log frac(1,1-t) frac(dif t,t)
                                     <= C/R
$
by integrability at both ends.
The maximum of a sum is at most the
sum of the maxima and means add.
This proves (7). In particular the cost
does not grow with the number of
circles over which we request the
lower bound (5).

#pagebreak()
= Finishing the choice of power

Integrate on $r_0<=r<=1/8$ omitting
all circles meeting the disks of page
eighteen. The omitted log length tends
to zero for fixed $r_0$. By (5), (6)
and the upper bound off disks, the
left side of (7) is at least
$
 frac(epsilon,3) log frac(1,8r_0)
           -K_8 omega/r_0^3-o(1),                          quad (8)
$
with $K_8$ single exponential. Indeed
the angular sector has fraction $1/3$,
and $dif theta frac(dif r,r)$ is at most
$r_0^(-2)$ times area there.

First take $log(1/(8r_0))$ so large
that the first term exceeds $2C_9 Lambda+2$.
It suffices to take a single exponential.
Take $omega$ with $K_8 omega<=r_0^3$
and $K_6 omega<=p/4$. Both $r_0$ and
$omega$ can have double exponential
inverses. In (3) take $tau$ below its
threshold with $K_1 sqrt(tau)<omega/4$,
still with double exponential inverse.
Require
$
 D^b alpha < min(
      frac(tau^3,2K_1),
      frac(omega tau^(b_1),4 K_1))
$
using the bound on $limsup zeta_n$
on page nine. This is a double
exponential inverse requirement.
Now the selection gives the required
sum at most $omega$ for all large $n$.
This contradicts (7).

All fixed choices needed in this order
are uniform. The estimates on the
field before the selection cost use
(4) of the #se and the good set only.
The choice of an absolute $a$ on page
one meeting all requirements therefore
proves Theorem 1.


#pagebreak()
= Other axes at a specified cost

Use at most $n$ labels in the unit ball.
On a chosen list $T$ impose Theorem 1,
including positivity and sum one there.
Let $e_0$ be its axis. Partition the
other labels into $m>=1$ lists $T_j$
of arbitrary complex weights. Put
$W=sum_i abs(w_i)$ over *all* lists,
and use $M_k$ on the full array.
For unit directions $e_j$ write
$
 theta_j=dist(e_j,RR e_0), quad
                  0<theta_1<=dots<=theta_m.
$
Assume for $l_0,...,l_m>0$ that
$
 dist(a_i,RR e_0)&<=theta_1 e^(-l_0) quad (i in T), \
 dist(a_i,RR e_j)&<=theta_j e^(-l_j) quad (i in T_j).
$
Allow $l_j=infinity$ at any exact line.

Use the absolute constant $C_0>=1$
of (13), (14) on pages twelve and
thirteen of the #aj before rounding
the orders, increasing it to include
the circle bounds there. Put
$
 U=(H+2+log C_0)n+log W, \
 r_0=floor(U/l_0), quad S_0=0.
$
Define recursively for $1<=j<=m$
$
 B_j &=r_0 log frac(theta_j,theta_1)
            +sum_(p<j,p>=1) R_p log frac(theta_j,theta_p), \
 r_j&=floor((U+B_j)/l_j), \
 R_j&=2r_j+3S_(j-1)+1, quad S_j=S_(j-1)+R_j .
$
Use zero orders for infinite $l_j$.

#pagebreak()
= The lower bound with other axes

Set
$
 B_* =r_0 log frac(1,theta_1)
            +sum_(j=1)^m R_j log frac(1,theta_j).
$
*Corollary.* If $r_0+S_m<=kappa n/2$,
for some $k$ in the range (1) we have
$
                  M_k>=exp(-(H+1+log C_0)n-B_*).            quad (9)
$
Indeed take $k$ from Theorem 1 on $T$.
The order condition gives (10) in the
#aj. For each test $(z dot x)^k$
use its harmonic interpolant in that
argument. The factor called $E(s)$
there equals $exp(B_j)$ at $s=theta_j$
and $exp(B_*)$ at one. Thus page
twelve there bounds the tested sum
of the interpolant on all labels by
$C_0^k exp(B_*) M_k$.

On the chosen list the error is at
most $C_0^k exp(-(r_0+1)l_0)$ per
label. On a rival list the interpolant
itself costs at most
$C_0^k exp(B_j-(r_j+1)l_j)$ per label.
These follow by the same maximum
principle on the circles there, using
the actual radii. The construction
requires no lower bound on the $theta_j$
other than positivity through these
steps. With weights the errors sum
to at most
$
              W C_0^k exp(-U)<=exp(-(H+2)n).
$
Use the lower bound on $T$ to obtain
(9). When $m=0$ omit the geometry
and order requirements, put $B_*=0$
and use (1) directly.

#pagebreak()
= A uniform order budget

For the geometry on page two of
the #aj take $theta_1>=n^(-A_0)$
and $l_j>=zeta log n$ for all $j$,
including zero, with fixed $A_0>=0$
and $zeta>0$. Set
$
 B=4+2 A_0/zeta, quad V=frac(U,zeta log n).
$
Then
$
 r_0+S_m&<=2B^m (V+1), \
 B_* &<= 2 A_0 B^m (V+1) log n .                          quad (10)
$
Indeed $B_j<=A_0 (r_0+S_(j-1)) log n$.
Hence $r_0+S_j$ is at most $B$ times
the previous bound plus $2V+1$.
Sum the geometric progression starting
at $r_0<=V$.

In particular for bounded $m$ and
$W<=exp(O(n))$ the log cost is $O(n)$,
even for axes separated from the chosen
one by just the stated inverse power.
With $m$ growing, the sufficient
condition
$
                  B^m (n+log W)<=c_1 n log n
$
with $c_1>0$ sufficiently small gives
the required order budget, and can
make $B_(*)/(n log n)$ as small as any
prescribed fixed positive tolerance.
This follows directly from (10) with
fixed data. The number of other axes
can therefore reach
$frac(log log n,log B)-O(1)$ if $W<=exp(O(n))$.

The exact cost can be lower on lines
or for larger angular separations.
The additional tube condition on all
of $T$ relative to the nearest rival
axis is important. It applies also to
the extra labels on that list.


#pagebreak()
= Transport in a scalar chart

We give the input conditions explicitly.
Use pages two and three of the #sl,
replacing only the moment hypothesis.
Take $n$ distinct real sites $p_i$ of
norm at most one in three dimensions,
with nonzero complex strengths and
$max_i abs(q_i)=1$. Fix $A>=1$ and
$0<sigma<=delta$. Take
$
 ell=log(n+2), quad E/ell->infinity, quad E<=n^A, \
 n^(-A)<=R<=1, quad norm(p_i-p_j)>=R quad (i in S)
$
at site $p_j$, with nonempty exterior
list $S$. Use a complex $V_*$ of modulus
at most $n^(A+3)$.

On a compact bordered Riemann surface
with connected interior and nonempty
boundary take holomorphic $X,r_i$,
also near the boundary, with
$
 r_i^2=(X-p_i) dot (X-p_i)!=0, \
 norm(X-p_j)<=R n^(-delta), quad abs(r_j^2)<=e^(-10E), \
                      abs(sum_(i in S) q_i/r_i-V_*)<=e^(-10E).
$
Use the roots positive at $p_j$ continued
on the ball for $i in S$. Require at
most three $abs(r_i)<n^(-A)$ at any
point. A packet prescribes an open
half-plane through zero for each $r_i$.

At a real $x$ with $norm(x-p_j)<=R n^(-sigma)$
take $1/2<=s<=1$ with $d_i=norm(p_i-x)>=s R$
on $S$. Define
$
 a_i=frac(s R (p_i-x),d_i^2), quad c_i=q_i/d_i, \
 M_(k)^x=sup_(norm(z)=1,z dot z=0)
               abs(sum_(i in S) c_i (z dot a_i)^k).
$

#pagebreak()
= A budget for the moment

Choose a fixed exponent $A'$ large
enough for the polynomial bounds in
pages five through thirteen of the
#sl at $A,delta$, including $A'>=2A$.
In particular use there a Taylor
cutoff $ceil(C_delta E/ell)$ with
$C_delta>=2/delta$ sufficiently large
for its page five. Use $C_0>=1$ from
page two of the #dp at $A'$ and two
transverse variables. Set
$
 L=min(1/16,delta/(100 C_0)), quad
                  T=frac(sigma L,2delta).
$

*Theorem 2.* Suppose for some integer
$k>=1$
$
           log^+ frac(1,M_(k)^x)+sigma k ell<=T E .           quad (11)
$
Here zero moment has infinite cost.
Then the sign test on page three of
the #sl holds with the same orders
of loss. Given any input packet there
is a continuous test between zero and
one, subharmonic inside, at least
$
                   exp(-C sqrt(n) ell^(5/2))
$
in this packet. Its positive set is
covered by at most
$
                   exp(C sqrt(n) ell^(7/2))
$
packets common to all these motions
at fixed chart data. These assertions
hold for sufficiently large sizes
along the sequence, with $C$ depending
only on the fixed parameters. The
lower bound therefore applies to the
exit probability of the list from
any matching interior start by submean.

The test also works in the metrizable
space version there. Only continuity
of the data and holomorphicity of $X$
on the test disks are needed.

#pagebreak()
= Moving the origin

To verify the loss in (11) use the
full exterior potential $V_S$ with
the specified branches, holomorphic
on a ball of radius a fixed small
multiple of $R$ about $p_j$. On that
ball, shrinking it by a fixed factor
if necessary, its modulus is at most
$n^C$ by the individual distances.
Write
$
            F(u)=V_(S)(p_j+R u)-V_(S)(p_j).
$
On $norm(u)<=2n^(-sigma)$ we have
$
                       sup abs(F)>=exp(-T E).
$
Indeed use the null line at $x$ of
radius $R n^(-sigma)$ and a maximizing
$z$ for the moment. In the unit disk
parameter the coefficient of order
$k$ has modulus
$
        binom(2k,k) (2s)^(-k) n^(-sigma k) M_(k)^x
                     >=exp(-T E)
$
by the binomial expansion, since
$binom(2k,k)>=2^k$. Now use Cauchy.

The homogeneous Taylor terms $H_l$
of $F$ about zero are harmonic. On
the tested ball they are bounded by
$n^C (C n^(-sigma))^l$. Thus the tail
beyond
$
                   l_* =ceil(frac(2 T E,sigma ell))
$
is at most $exp(-(2T-o(1))E)$ since
$ell=o(E)$ and $sigma,T$ are fixed.
As $F(0)=0$, for some $1<=l<=l_*$
the supremum of $abs(H_l)$ on the
ball of radius $2 n^(-sigma)$ is at
least $exp(-(T+o(1))E)$. We used
$l_*<=n^C$. Also $l_*$ fits the Taylor
cutoff on page twenty-six.

#pagebreak()
= Lower bound on every fiber

The harmonic norm comparison on page
fourteen of the #sl transfers this
supremum to null vectors at cost
$exp(O(l))$. Changing radius to
$16 n^(-delta)$ costs at most
$exp((delta-sigma)l ell)$ by homogeneity.
In particular the polynomial $P$ on
page five there satisfies
$
 sup_(norm(z)=1,z dot z=0) abs(P(z))
                          >=exp(-(L+o(1))E).
$
Indeed along a null line the coefficient
of order $l$ is exactly the corresponding
scaled value of $H_l$. Use Cauchy and
$
 T+(delta-sigma) frac(2 T,sigma)<= L .
$
The subtraction of $V_*$ affects only
the constant.

The bounds on the motion and on the
large polydisk on pages five and six
there do not use the moment. On forming
the product over the two cone roots and
choosing the slope on pages seven through
nine, the lower bound is squared and
the other losses in log are $O(E/ell)=o(E)$.
Thus for the polynomial $p(y,t)$ there,
with nonzero constant leading coefficient
in $y$, we have
$
  inf_(abs(t)<=3) sup_(abs(y)<=4) abs(p(y,t))
                           >=exp(-(2L+o(1))E).              quad (12)
$
The polynomial is nonconstant if there
is an actual point since its modulus
there is at most $e^(-3E)$. Empty actual
data need no test.

The auxiliary point and order only
certify a supremum for $P$. The model
and tests can therefore be chosen in
common even when different motions at
the same chart admit different witnesses
of (11).

#pagebreak()
= Using the local degree

At fixed $abs(t)<=3$ center Jensen's
formula at a maximizing point in (12).
Use radii between $n^(delta/5)$ and
$2 n^(delta/5)$ avoiding roots on the
circle. The upper bound there is
$n^C$ by page six of the #sl, including
after changing slope. Each root
$abs(y_i)<=5$ costs at least
$(delta/6) ell$ for large $n$ since
it is at distance at most nine from
the center.

As on pages ten and eleven there
include *both* vertical values over each
root, with multiplicities. Consequently
the local count bound in the #dp can
be taken with
$
               1<=M<=frac(12(2L+o(1))E,delta ell).
$
Use the actual maximum of local counts
increased to at least one, so $M$ is
at most the total fiber size. This
gives $C_0 M ell<=E$ by the choice
of $L$. The log profile at
the initial precision has
$
      (1-4L-o(1)) E<=D_0<=(1+o(1)) E
$
by (12) and the unit circle mean on
page eleven there. Thus $E/2<=D_0<=2E$.
The estimate $D_(4E)<=0$ on actual data
on page twelve there uses the unchanged
upper and approximation bounds.

This verifies the requirements that
previously used a vanishing fraction.
The algebraic fibers, sector words and
packet tests on pages ten through thirteen
there now give Theorem 2 directly.
The needed precision inequality on page
two of the #dp uses the fixed $C_0$.
No divergence of $E/(M ell)$ is needed.

#pagebreak()
= A fixed power for transport

Suppose $E>=c' n ell$ with fixed $c'>0$.
On the inverse sites on page twenty-five
take a list $T_0 subset.eq S$ with $c_i>0$
there. Write $Z=sum_(i in T_0) c_i>0$.
Choose
$
           0<eta<=min(1,frac(T c',4 sigma)).
$
Apply the hypotheses of Theorem 1
to the list $T_0$ with $w_i=c_i/Z$
and this $eta$. If $T_0!=S$, use the
other axes on page twenty-two, also
with $w_i=c_i/Z$ on the rivals, and
require the order budget on page
twenty-three. In all cases require
$
               log^+ frac(1,Z)+B_*<=T E/2,
$
taking $B_*=0$ without rivals.

Then Theorem 2 holds. Indeed at the
selected order the log cost in (11)
is at most
$
      log^+ frac(1,Z)+B_*+O(n)+sigma eta n ell
                                  <= T E
$
for large $n$ by (9) and the choice of
$eta$. This applies with no count
restriction in the positive tube, whose
radius can be $C n^(-1+alpha)$ for the
fixed $alpha$ of Theorem 1. For example
with no rivals $Z$ may be as small as
$exp(-T E/2)$. The witness lower bound
uses the *normalized* weights on $T_0$.

This result concerns a chart working
throughout a motion. It gives neither a
bound on returns to that chart nor an
unrestricted count of equilibria. Also
the allowed power here depends on the
precision fraction $c'$. Sending that
fraction to zero can send the proved
power to zero.
