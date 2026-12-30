#set document(title: "Positive harmonic moments in tubes without a count restriction")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.65pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let at = link("maxwell-axial-tube.typ")[axial tube theorem]
#let ac = link("maxwell-axial-contact.typ")[axial contact theorem]
#let ae = link("maxwell-axial-entropy.typ")[finite entropy theorem]
#let aj = link("maxwell-axial-jets.typ")[harmonic jets]
#let tw = link("maxwell-transverse-width.typ")[transverse width theorem]
#let sl = link("maxwell-scalar-levels.typ")[scalar level theorem]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let Im = math.op("Im")
#let dist = math.op("dist")
#let card = math.op("card")
#let supp = math.op("supp")
#let db = math.attach(math.partial, br: math.overline($z$))
#let dz = math.attach(math.partial, br: $z$)

= Positive masses in a tube

Can positive point masses in a thin
tube imitate a mass at zero to very
high precision on many harmonic
polynomials? We prove they cannot
when the tube radius is at most
$
                   frac(exp(o((log n)^(1/3))),n),
$
assuming some label of finite exponential
depth stays away from zero. Here $n$ is
an upper bound on the number of labels.

There is no condition on counts inside
the tube, on spacings or on ratios of
weights. In particular this allows
$(log n)^A/n$ for every fixed $A>0$,
as well as some larger radii. The #ac
treated radius $O(1/n)$ without a
count condition.

The #ae gives a test involving groups
of transverse positions in short axial
intervals. Here we use only one real
coordinate of these positions for a
different purpose. We choose a label
of high coordinate in a small interval.
Relative entropy controls the number
of still higher labels in successively
larger intervals. A logarithmic
estimate for an elliptic equation
charges these labels at different rates
according to their heights.

This is a paper argument. We state
the extra populations permitted by
the proof on the next page.

#pagebreak()
= Statement

Take at most $n$ points $a_i$ in the
closed unit ball of real three-space
with positive weights $w_i$ of sum one.
Use moving orthonormal coordinates
$a_i=(t_i,X_i)$ and set
$
 H_i=frac(log w_i,n), quad
                 M_l=sup_(z dot z=0,norm(z)=1)
                         abs(sum_i w_i (z dot a_i)^l)
$
with complex bilinear product and
Hermitian norm.

On a tube list assume
$
 X_i=h Y_i, quad norm(Y_i)<=C, quad
 N=n h>=1, quad (log N)^3=o(log n),                          quad (1)
$
with $C>=1$ fixed. On each remaining
label allow weight at most
$exp(-gamma n log n)$ or distance at
most $n^(-gamma)$ to one of a bounded
number of moving centers $(c_j,0)$,
including zero, with $abs(c_j)<=1$.
Take $gamma>0$ fixed. On at least one
label of either list for each large
$n$ require
$
                 abs(t_i)>=c, quad H_i>=-C'
$
for some fixed $c,C'>0$.

*Theorem.* There are integers
$
                1<=l=o(n), quad M_l>=exp(-o(n log n)).       quad (2)
$

Assume otherwise. On some subsequence
we have a fixed $0<eta<=1$ with
$
       M_l<=exp(-eta n log n) quad (1<=l<=eta n).            quad (3)
$
Indeed success above this threshold
eventually for each $eta$ would give
(2) by decreasing $eta$ slowly. From
here on we use (3).

#pagebreak()
= Three parts of the argument

+ We choose a probability on tube
  labels using the #ae. This gives
  a fixed gap for each label relative
  to an upper bound, with zero gap at
  every label used by the probability.
  We strengthen a local entropy bound
  to a power bound. This lets us change
  the smoothing scale later without
  significantly changing the gaps
  that matter.
+ We use a dyadic axial scale $delta$,
  with $R=n delta$. For an appropriate
  choice of scale and axial location
  the number of nearby labels is
  $O(R)$. For a chosen high label of
  small gap we estimate the counts
  above it in much larger intervals
  too. This step uses only the entropy
  of a finite coloring and the order
  of the heights.
+ We apply an axial multiplier, then
  pass to a field in the transverse
  plane as in the #tw. Write $L$ for
  a parameter of size $n^(o(1))$
  controlling the first order equation
  of the field. On disks of radius
  comparable to $1/L$ the equation can
  be made meromorphic, with residues
  in a common sector.

We propagate an exterior bound down
to this last scale. One fixed field
is used at the end, but at larger
distances the fields include more
labels. Within each strip the gain is
*linear in distance*, with no fixed
factor lost in passing to the next
strip. A Green function controls the
loss due to the higher labels. A
single estimate of all their numbers
at the largest distance would be too
expensive.

#pagebreak()
= The fixed gaps

Set $d=n^(-1/3)$. We use pages six
through fourteen of the #ae with this
$d$. The scale assumptions there hold
since $h=n^(-1+o(1))$, using its lower
scale equal to $d$. We recall the
notation. Fix positive $alpha,beta_j$
with
$
      alpha+sum_j beta_j<eta/16, quad beta_*=min_j beta_j.
$
Call a tube label admissible if its
$t_i$ is at distance at least $d$ from
every $c_j$. Put
$
 D(t)=sum_j beta_j log abs(t-c_j), quad
               K_(s)(t)=log sqrt(t^2+s^2).
$
There is a probability $nu$ supported
at admissible positions and a bounded
real number $A_0$, with
$
 v(t)=D(t)+alpha integral K_(d)(t-y) dif nu(y), \
     g_i=A_0-H_i-v(t_i)>=0 quad ("admissible" i).           quad (4)
$
At every support point there is a label
of gap $g_i=0$. We use $g_i=+infinity$
on other tube labels that are inadmissible.
Here $nu,v,g_i$ can all depend on $n$.

These facts are (6) and page nine of
the #ae, using equality at labels of
positive optimizing weight. We use
there also the absence of atoms of
every weak limit of $nu$. The proof
uses (3) only for the scalar multiplier
estimate (8) there.

Choose simultaneous limits of $nu$
weakly and of the centers. We will use
bounds on intervals separated from the
limiting centers.

#pagebreak()
= The real envelope

Use the intervals
$
             J_0 subset J_1 subset J_2 subset J
$
on pages ten through thirteen of the
#ae, with positive limiting mass in
the interior of $J_0$. Each lies in
the interior of the next. On $J$ put
$
       w(t)=min(max_(s in J,s<=t) v(s),
                           max_(s in J,s>=t) v(s)).
$
We have there by (11) of that proof
$
 0<=w(t)-v(t)<=C_(1)(d+nu([t-12d,t+12d])).                    quad (5)
$
On a neighborhood of $J_2$ the function
$w$ is uniformly bounded and monotone
in one direction after selection.
The intervals and direction are fixed
on our subsequence.

Write $P_(s)(y)=s/(pi(y^2+s^2))$. With
$z=x+ii y$ in the upper half-plane let
$
 Phi(z)=sum_j frac(ii beta_j,z-c_j)+
            alpha integral frac(ii,z+ii d-t) dif nu(t).
$
By page twelve there
$
 Re Phi&>=pi alpha (P_(y+d) ast nu)(x), \
 Im Phi&=partial_(x)(P_y ast v)(x).
$
For $d<=y<=1$ we have the uniform estimate
$
               integral_(J_1) abs(Phi(x+ii y)) dif x<=C_2.   quad (6)
$
Also the set of points of $J_0$ at
distance at most $d$ from some support
point of $nu$ has length bounded below
by a positive constant, by page thirteen.
We will restrict this set further.

#pagebreak()
= A sector gain

Take a smooth nonnegative cutoff $chi$
in the interior of $J_2$ equal to one
near $J_1$. Let $mu=nu+chi abs(w')$
using the variation measure. For
$x in J_1$ and $d<=y<=1$ we have
$
 Im Phi(x+ii y)=
       (P_y ast (chi w'))(x)+O(1+Re Phi(x+ii y)).           quad (7)
$
In fact the part from $(1-chi)v$ costs
$O(1)$ by separation, local log
integrability and growth at infinity,
and the term from $chi' w$ is bounded
as well. For the remaining error use
(5) and $abs(P_y')<=C_3 P_y/y$.
The contribution from $d$ in (5)
is bounded by $C_4 d/y$. That from
the interval mass is at most
$
              C_4 frac(d,y) (P_y ast nu)(x)
$
by Fubini since $P_y$ is comparable
at arguments differing by at most
$12 d$. This gives (7), using
$P_y<=2 P_(y+d)$.

The main term in (7) has one sign.
Thus $1+Phi$ lies in a sector of angle
strictly less than $pi$, independent
of $n$. Indeed its real part is
positive and for one fixed sign its
signed imaginary part is bounded
below by $-C_5$ times its real part.
Take $1<p<2$ close enough to one and
a unit complex $zeta$ such that
$
          Re(zeta (1+Phi)^p)>=c_1 abs(1+Phi)^p
$
throughout this strip, with the right
half-plane branch and $c_1>0$ fixed.

#pagebreak()
= Choosing good locations

The absolute area integral of $(1+Phi)^p$
over $J_1 times [d,1]$ is bounded
uniformly. Indeed $abs(1+Phi)<=C_6/y$
and (6) gives the bound by integration
of $y^(1-p)$. Average to pick two vertical
sides enclosing $J_0$ with bounded
absolute integrals. The contour identity
with top at height one and bottom at
height $d$ gives by the sector bound
$
                  integral_(J_0) (P_d ast mu)^p<=C_7.        quad (8)
$
Here (7) bounds the convolution of
$chi abs(w')$ by $O(1+abs(Phi))$
because the derivative has a single
sign. The $nu$ term uses $P_d<=2P_(2d)$.

Take a fixed smaller interval in the
interior of $J_0$ still carrying positive
limiting mass. There is a set $E_n$
there of length bounded below, where
$x in E_n$ is within $d$ of a support
point and for every $r>0$
$
 integral_(x-r)^(x+r) 1_(J_0)(t) (P_d ast mu)(t)^p dif t
                   &<=C_8 r, \
       card{i " in tube":abs(t_i-x)<=r} &<=C_8 n r.         quad (9)
$
Indeed the length assertion on page five
works also inside the smaller interval,
using positive limiting mass in its
interior. Apply the weak maximal
inequality to the density in (8) and
the tube count divided by $n$, taking
$C_8$ sufficiently large. These
conditions on $x$ are measurable,
using rational radii from above.

Use $sigma=1-1/p>0$ from now on.

#pagebreak()
= Integrals on short intervals

Choose $r_(*)>0$ small enough that
distances at most $20 r_(*)$ from any
$x in E_n$ stay inside $J_0$.
Uniformly for
$
    d<=s<=r<=4 r_(*), quad abs(t-x)<=2r,
$
we have
$
            mu([t-s,t+s])<=C_9 s^sigma r^(1-sigma).          quad (10)
$
Indeed integrate $P_d ast mu$ on the
interval of radius $2s$ about $t$.
It captures a fixed fraction of the mass
on the left since $s>=d$. Use Hölder's
inequality and (9) on radius $4r$.
In particular $mu([x-r,x+r])=O(r)$
for $r>=d$, using bounded mass beyond
the local range.

For all $s>=d$ we also have
$
            abs(integral frac(x-y,(x-y)^2+s^2) dif nu(y))
                                  <= C_(10).                 quad (11)
$
For $2d<=s<=1$ use (7) at height
$s-d$. Both Poisson integrals of
$mu$ there and at height $s$ are
bounded at $x$ by the centered estimate
above and dyadic summation.
The center terms are bounded by
separation. For $d<=s<2d$ compare
with the integral at $2d$ using the
kernel difference bounded by
$
                     C_(11) frac(d^2,(d+abs(x-y))^3).
$
The same summation applies. For $s>1$
boundedness is immediate.

We next specify how much smoothing
and how many strips will be used.
All constants so far are independent
of these choices.

#pagebreak()
= The scales

Write $log_2$ for the logarithm in base
two. Choose an integer $b_0>10/sigma$
fixed. Put
$
 Q&=ceil(log_(2)(2 N log n)), quad K=ceil(b_0 Q), \
 L&=2^K, quad B=L/N, \
 K_+&=K+ceil(log_2 Q), quad L_+=2^(K_+).
$
Thus $Q->infinity$, $Q^3=o(log n)$,
$K_+=O(Q)$ and $L_+=n^(o(1))$.
Use any dyadic length $delta=2^(-k)$ in
$
                 n^(-1/4)<=delta<=n^(-1/5).
$
There are order $log n$ such choices.
Write
$
          R=n delta, quad d_1=delta/Q^(b_0).
$
In particular $d=o(d_1)$, uniformly.

For each $x in E_n$ the tube labels with
$
        abs(t_i-x)<=delta/Q, quad g_i<=delta/Q               quad (12)
$
include an admissible one by (9) and
the support condition, since $d<=delta/Q$
eventually. Choose $*$ among them
maximizing the transverse height
$
                 y_i=Re Y_i .
$
Here and below identify the transverse
plane with $CC$. All choices in a tie
are allowed. The choice of $*$ depends
on $x,delta$ but is made before any
transverse estimates.

We will choose $x$ and $delta$ to bound
a sum counting the labels above
$y_*$ in the windows on the next page.
This selection includes every fixed
multiple of the specified window sizes.

#pagebreak()
= Which higher labels to count

For $0<=j<=K_+$ write
$
                 s_j=2^j/L_+, quad m_j=2^j R.
$
Let $P>=1$ be any fixed integer. Use
the windows
$
 cal(I)_(j)(P)={i " in tube":
   abs(t_i-x)<=P Q 2^j delta, quad g_i<=P 2^j delta}.
$
Put $a=L_+^(-2)$. For real $z$ define
$
 h_(j)(z)=cases(
     min(1,z/s_j) & a<=z<=P s_j,
     0 & "otherwise".
 )
$
These functions may depend on $P$.
We can choose a sequence $x in E_n$
and $delta$ as on page nine such that
for each fixed $P$
$
         sum_(j=0)^(K_+) frac(1,m_j)
                    sum_(i in cal(I)_(j)(P)) h_(j)(y_i-y_*)->0.   quad (13)
$
Only positive differences of size at
least $a$ matter. The upper cutoff and
the linear gain for small differences
mean that each fixed difference pays
at only a bounded total rate in $j$.

To prove (13) average over $x$ with
Lebesgue measure on $E_n$ and over
the equally likely dyadic levels $k$
in the stated range. We show the
average for each fixed $P$ is
$O_(P)(Q^3/log n)$. Since $E_n$ has length
bounded below, selection follows by
taking $P$ to infinity sufficiently
slowly, using monotonicity. Choose
ties by a fixed ordering for
measurability.

#pagebreak()
= The gap cost and a coloring

First count the labels in a given
window with
$
                delta/Q<g_i<=P 2^j delta .
$
At fixed $k$ each such label costs
at most $2P Q/n$ in the integral
including $1/m_j$, by the window length.
For fixed $i,j$ the gap condition holds
at only $O_(P)(Q)$ of the dyadic levels
since $j<=K_+$. Summing in $i,j$ and
averaging in $k$ gives the required
$O_(P)(Q^3/log n)$ for these labels.

For the remaining labels use a coloring
independent of $x,k$. Record for each
tube label

+ the height interval in the mesh
  $[l a/4,(l+1)a/4)$ for integers $l$,
+ the answers to all gap tests
  $g_i<=2^(-k)/Q$ over the allowed $k$.

There are only $O(log n)$ possible
answer strings since the tests are
nested. Including one dummy color,
the number of colors has logarithm
$O(Q)$ by boundedness of the heights.
Call this finite color variable $Z$.

For the probability space put mass
$1/n$ at every tube label with the
indicated color at position $t_i$ and
add length measure on $[-4,4]$ with
the dummy color. Normalize by the
total mass between eight and nine.
We write $T$ for the position. The
dummy part permits averaging over $x$
by estimates under this probability,
even when the count in question is
singular.

#pagebreak()
= A conditional entropy estimate

We give a finite partition fact. Along
a nested sequence of finite partitions
of a probability space let $p_(j,c)$
be the conditional probability of color
$c$ in the part at level $j$ containing
the sampled point. Take levels $u$ to
$v$ in order of refinement. Then
$
 EE sum_(c:p_(v,c)=0) max_(u<=j<=v) p_(j,c)
                       <= C_(12) (cal(H)_u-cal(H)_v),                 quad (14)
$
where $cal(H)_j$ is the expectation of
$-sum_c p_(j,c) log p_(j,c)$ with
$0 log 0=0$.

Work inside one initial part and one
color of positive initial probability
$p_(u,c)$. The ratios $X_j=p_(j,c)/p_(u,c)$
form a nonnegative martingale starting
at one. Write $Y=max_j X_j$ and
$G(t)=t log t-t+1$. We claim
$
                   EE [Y 1_(X_v=0)]<=C_(12) EE G(X_v).
$
On $Y<=8$ use $G(0)=1$. For $s>=8$
the first crossing of $s$ gives
$
 s PP(Y>=s)<=EE [X_v 1_(Y>=s)]
                <=(s/2) PP(Y>=s)+ EE [X_v 1_(X_v>s/2)] .
$
Indeed the conditional expectation of
$X_v$ at each first crossing is the
current value. Integrate the resulting
bound on $PP(Y>=s)$ from eight upward
and include eight times the tail
probability at eight. The cost is
bounded by an absolute constant times
$
          EE [X_v (1+log(X_v/4)) 1_(X_v>=4)],
$
evaluating the product as zero below
four. This is bounded by a constant
times $EE G(X_v)$, as claimed.

#pagebreak()
= Nested intervals

Multiply the claim by $p_(u,c)$ and
sum, discarding zero initial probabilities.
After averaging over initial parts the
right side is $C_(12)(cal(H)_u-cal(H)_v)$ since
conditional means at the start equal
the starting probabilities. This proves
(14). In particular $cal(H)_j$ is
nonincreasing, also by concavity, and
lies between zero and the log of the
number of colors.

Use each of three grids of dyadic
intervals with origins $0,1/3,2/3$.
Use half-open cells of length $2^(-l)$
at level $l$ and the partitions by the
cell containing $T$. Only finitely many
cells matter at any fixed level. For a
given $k$ our fine level is
$
                      v=k+ceil(log_2 Q)
$
so its cell at $x$ lies within distance
$delta/Q$ of $x$. Every color with
$g_i<=delta/Q$ and height interval
containing a value at least $y_*+a$
is absent in this cell by (12).
This holds in all three grids.

For each $j$ an interval of radius
$P Q 2^j delta$ about $x$ lies in a
cell at $x$ of length at most
$24 P Q 2^j delta$ in one of the grids.
Indeed use a dyadic length between
twelve and twenty-four times the radius.
The three sets of boundaries are spaced
at thirds of the length since the level
is positive. All these levels lie
between $u=k-b_1 Q$ and $v$ for some
fixed integer $b_1$ depending on $b_0,P$,
with $u>0$ for large $n$.

By (9) the probability of the covering
cell is $O_(P)(Q 2^j delta)$. Thus its count
of any color divided by $m_j$ is at most
$C_P Q$ times the conditional probability
of that color in the cell.

#pagebreak()
= Summing the height costs

At a fixed color the values of $y_i-y_*$
range over an interval of length $a/4$.
For that interval $I$ we have
$
                  sum_(j=0)^(K_+) sup_(z in I) h_(j)(z)<=C'_P.
$
If it meets $[a,infinity)$ the arguments at least $a$
there differ by a factor at
most $5/4$. For a contribution one
needs $s_j$ at least their minimum
divided by $P$. From there sum a bounded
number of unit terms followed by a
geometric tail. This proves the bound.

The remaining contribution to the
left of (13) for fixed $x,k$ is therefore
bounded by
$
            C''_P Q sum_"grids" sum_(c:p_(v,c)=0)
                               max_(u<=l<=v) p_(l,c)(x).
$
Here the probabilities are functions
of the axial cell alone and we used
the absence on page thirteen. Integrate
in $x$ using the dummy part of our law.
By (14) this costs $O_(P)(Q)$ times the
sum of the three entropy drops.

For each grid the sum of $cal(H)_u-cal(H)_v$
over the allowed $k$ is $O_(P)(Q^2)$.
Indeed each one-step drop is counted
$O_(P)(Q)$ times and their sum is $O(Q)$.
Averaging in $k$ gives $O_(P)(Q^3/log n)$
as required. This proves (13).

From now on fix the chosen $x,delta$
and the corresponding $*$, suppressing
the dependence on $n$. Constants in
what follows need no uniformity in
the parameters of the initial array,
only along this selected sequence.

#pagebreak()
= A change of smoothing

In (4) replace $K_d$ by $K_(d_1)$ and
call the resulting function $v_1$.
For
$
         r=d_1+abs(t-x)<=2 r_(*)
$
we claim
$
            0<=v_(1)(t)-v(t)<=C_(13) d_1^sigma r^(1-sigma).     quad (15)
$
First replace $v(t)$ by its average on
the interval of radius $d_1$ about $t$.
This costs at most the right side up
to a constant, by (5), (10) and the
variation of $w$ on this interval.
Indeed $12 d<=d_1$ eventually.

Compare the new kernel $K_(d_1)(t-y)$
with the average of $K_(d)(s-y)$ on this
interval in $s$. For $abs(y-t)<=2d_1$
the difference is bounded by a constant
by scaling and log integrability. Further
away it is $O(d_1^2/(t-y)^2)$ by the
explicit formulas and Taylor expansion,
with the linear term cancelling in the
average. The centers, unchanged in $v_1$,
cost $O(d_1^2)$ in the comparison.

For the measure $nu$ use (10) on dyadic
intervals about $t$ from radius $d_1$
to $r$, and the centered linear estimate
at $x$ on larger intervals. Thus the
near scales sum to
$O(d_1^sigma r^(1-sigma))$, since the
kernel decreases quadratically. The
larger scales cost $O(d_1^2/r)$.
This proves (15).

We must also suppress labels far away,
where the height selection gives no
control. There it will suffice that
the smoothing error tends to zero.

#pagebreak()
= The error away from the chosen interval

We have $v_1-v=o(1)$ uniformly on every
compact subinterval of $(-2,2)$ avoiding
the limiting centers. Here is a proof
of the needed compactness.

Let $v_infinity$ be the log potential
using the limiting centers, the weak
limit of $nu$ and the unsmoothed kernel
$log abs(t-y)$. It is upper semicontinuous,
using truncation from below, and locally
integrable. Both $v_1$ and $v$ converge to
it locally in $L^1$, since truncation
of a log kernel from below at $log s$
costs at most $2s$ in the integral per
unit mass, and the truncated kernels
give uniform convergence on compact
intervals. Along $t_n->t$ both limsups
are at most $v_(infinity)(t)$ by the same
truncation. Pass to almost everywhere
convergence on a further subsequence.

On the indicated compact intervals the
bound (5) applies to the corresponding
envelopes, by pages ten and eleven of
the #ae. Its error tends uniformly to
zero since the weak limit has no atoms.
In particular for any good endpoints
$p'<q'$ in an interval and all intervening
points we have
$
            v(s)>=min(v(p'),v(q'))-o(1).
$
Thus $v_infinity$ is finite in the
interior by choosing good endpoints
of finite value on either side and
using the limsup bound. This reasoning
can use a slightly larger interval.

At any such $t$ the one-sided real
averages of $v_infinity$ tend to its
value by page nine of the #ac. Hence
we may take good endpoints on both
sides approaching that value. The
last inequality gives $v(t_n)->v_(infinity)(t)$,
and $v_1>=v$ has the same limit.
This proves the uniform error by
compactness on the selected subsequence.

#pagebreak()
= Roots with a common imaginary part

Take the monic real polynomial $p_0$
with center roots $c_j$ of even orders
$k_j$ nearest to $beta_j n$, and pairs
at $y±ii d_1$ from the rule on page
sixteen of the #ae for $alpha nu$.
Thus put a pair at each unit increase
in the integer part of $n/2$ times the
cumulative mass, with multiplicity.
Let $omega$ have mass $2/n$ per pair
at its real coordinate.

The interval discrepancy is at most
$4/n$ from $alpha nu$. On admissible
labels we have $p_(0)(t_i)>0$ and
$
               log p_(0)(t_i)=n v_(1)(t_i)+O(log n)              quad (16)
$
by summation by parts against
$K_(d_1)$ of variation and absolute
supremum $O(log n)$ on bounded intervals.
The center rounding uses distance at
least $d$. We also have
$
 omega([t-s,t+s])&<=C_(14) s^sigma r^(1-sigma) , \
 abs(integral frac(x-y,(x-y)^2+l^2) dif omega(y))&<=C_(14),   quad (17)
$
where the first bound uses the range
in (10), the second $l>=d_1$. This
follows from (10), (11), using variation
$O(1/l)$ in the second bound.
In particular $omega$ has the centered
linear estimate at $x$ down to scale
$d_1$.

For $abs(t-x)<=r_(*)$ and every complex
$z$ we claim
$
 abs(p_(0)(t+z))<=p_(0)(t) exp(C_(15) n abs(z)
                   (1+abs(t-x)/d_1)^(1-sigma)).              quad (18)
$
The exponent strictly below one here
will allow a single normalization of
derivatives over all our strips.

#pagebreak()
= Proof of the growth estimate

Write $r=d_1+abs(t-x)$. The center roots
cost $O(abs(z))$ in the log increase
divided by $n$ since they stay a fixed
distance away. For $abs(y-x)<=4r$
bound the individual log increase by
$
                    frac(abs(z),sqrt((t-y)^2+d_1^2)).
$
Integrating this bound gives
$O(abs(z)(r/d_1)^(1-sigma))$ by (17)
on dyadic intervals about $t$ from
radius $d_1$ up to $r$, then the
centered bound at $x$. Here $sigma<1$.

Set $l=max(r,abs(z))$. For
$4r<abs(y-x)<=4l$ the total cost is
$O(abs(z))$. Indeed if nonempty we
have $l=abs(z)$. On dyadic shells at
distance comparable to $2^(-j) l$,
starting at $j=-2$, use mass
$O(2^(-j) l)$ and log increase at most
$log(1+C_(16) 2^j)$ by direct comparison
to the two roots.

Further away, averaging over each pair,
the log increase is
$
 Re(z) frac(t-y,(t-y)^2+d_1^2)
                           +O(frac(abs(z)^2,(x-y)^2)).
$
Replace the linear coefficient by
$(x-y)/((x-y)^2+l^2)$ with error
$O(l/(x-y)^2)$. The integral of
$1/(x-y)^2$ on this part is $O(1/l)$
by the centered estimate. The remaining
signed integral is bounded by (17)
after removing the inner part at
bounded cost. Both errors are therefore
allowed in (18). This proves the claim.

#pagebreak()
= Factors on the axial scales

Use the entire function
$
 cal(D)(z)=frac(sin(z+ii) sin(z-ii),(1+z^2) sinh(1)^2)
$
with removable singularities. By pages
eight of the #at and eighteen of the #ae,
for real $u$ and complex $z$ we have
$
 frac(1,1+u^2)<=cal(D)(u)<=(1+u^2)^(-c_2), \
 abs(cal(D)(u+z))<=cal(D)(u) exp(C_(17) abs(z))               quad (19)
$
for fixed $c_2>0$ and $C_(17)$.

Take dyadic scales $r_l=2^l delta$ for
$0<=l<=l_1$, ending at the largest
one at most $r_(*)$. Put
$
  l_0=K_+ +ceil(log_2 Q), quad U_0=2^(l_0).
$
Thus $Q L_+<=U_0<2 Q L_+$ and
$l_0<l_1$ eventually. For one small
fixed $a_0>0$ set
$
 q_l&=floor(a_0 n r_l
         (2^(-l sigma/2)+Q^(-1) 1_(l<=l_0))), \
 f(t)&=cal(D)((t-x)/r_(*))^(floor(a_0 n r_(*)))
              product_(l=0)^(l_1) cal(D)((t-x)/r_l)^(q_l).
$
In this formula the separate factor
uses the *fixed* outer radius on
page eight. The product uses the
varying radii $r_l$, beginning with
$delta$. Keep both factors even if
the fixed and last radii coincide.

The total
$floor(a_0 n r_(*))/r_(*)+sum_l q_l/r_l$
is $O(a_0 n)$ since $l_0=O(Q)$. We
use this budget both to replace $f$
by a polynomial and to control its
derivatives.

#pagebreak()
= The polynomial multiplier

From (19) we have for real $t$
$
     abs(f(t+z))<=f(t) exp(C_(18) a_0 n abs(z)), \
 1>=f(t)>=exp(-C_(19)a_0 n) quad (abs(t)<=1)
$
by boundedness of $r log(1+9/r^2)$
on the indicated scales. Take $P_0$
to be the Taylor polynomial at zero
through degree $floor(eta n/8)$.
On $abs(t)<=3$ its error is at most
$exp(-c_3 n)$ for $c_3>0$ by Cauchy's
estimate on radius six. Choose $a_0$
so small that we can also take
$c_3>2 C_(19) a_0$. Thus
$
                  P_(0)(t)=(1+o(1)) f(t)>0
$
on the real interval $[-1,1]$.

Use
$
             G=p_0 P_0, quad W=exp(n A_0).
$
We have $abs(log W)=O(n)$ and $G$ has
degree below $eta n/4$ for large $n$
and coefficient sum $exp(O(n))$ by the
root and Taylor bounds. On the tube put
$
         v_(i,j)=frac(w_i G^((j))(t_i),W (B n)^j)
                                  quad (j>=0).
$
These are new quantities, distinct
from $v$ in (4). We have $v_(i,0)>=0$
and all higher entries are real.
For $abs(t_i-x)<=r_(*)$, with
$u=abs(t_i-x)/delta$, we get
$
 abs(v_(i,j))<=v_(i,0)
     (frac(C_(20),B)(1+u Q^(b_0))^(1-sigma))^j .             quad (20)
$
Indeed for $1<=j<=eta n$ use the
Cauchy radius $j/(n (1+u Q^(b_0))^(1-sigma))$
in (18), (19) and the Taylor bound,
with $j!<=j^j$. Larger derivatives vanish.

#pagebreak()
= Real sizes

For $abs(t_i-x)<=r_(*)$ all labels are
admissible eventually. From (4),
(15) and (16),
$
 log v_(i,0)<=-n g_i+log f(t_i)+O(log n) \
             +O(R Q^(-b_0 sigma) (1+u)^(1-sigma)).            quad (21)
$
At $*$ we have
$
                         log v_(*,0)>=-o(R).                 quad (22)
$
Indeed use $v_1>=v$, $g_*<=delta/Q$,
(16) and (12). In each factor the
negative log costs at most a constant
times its exponent times
$abs(t_*-x)/r$ by the real lower bound
in (19), hence $O(R/Q)$ in all.

For $1<=u<=r_(*)/delta$ we have

$
     -log f(t_i)>=c_4 R u^(1-sigma/2)
$
by using a scale $r_l$ between half
the distance and the distance. The
same factor gives also
$
     -log f(t_i)>=c_4 R u/Q quad (1<=u<=U_0).
$
For $u>=U_0$ in the same local interval
the factor at $l_0$ gives
$
 -log f(t_i)>=c_4 L_+ R (1+log(u/U_0)).
$
All hold for one $c_4>0$, since the
exponents before rounding tend to
infinity uniformly. By (21) we may
therefore use, for $u>=1$ in this range,
$
 log v_(i,0)<=-n g_i-c_5 R (u^(1-sigma/2) + D_(0)(u)),           quad (23)
$
where $c_5>0$ and $D_(0)(u)$ is $u/Q$
through $U_0$, then $L_+(1+log(u/U_0))$.
For $u<1$ use $log v_(i,0)<=-n g_i+o(R)$.

#pagebreak()
= The distant labels

For $abs(t_i-x)>r_(*)$ there are fixed
$c_6,c_7>0$ such that
$
                frac(w_i abs(G(t_i+z)),W)<=exp(-c_6 n)
                             quad (abs(z)<=c_7).             quad (24)
$
First take a small fixed neighborhood
of the limiting centers. On this set
use the center factor of $p_0$, which
can beat any fixed exponential by
choosing the neighborhood small and
then $c_7$ small. All other terms,
including $1/W$, cost at most $exp(O(n))$
uniformly in these choices.

On the remaining compact set separated
from the limiting centers, use (16)
and (4) on the real axis and the
uniform smoothing error on page sixteen.
The fixed outer factor of $f$ contributes
$exp(-c_8 n)$ for some $c_8>0$ by (19).
This bound persists with exponent
$-c_8 n/2$ for complex displacements
of sufficiently small fixed modulus
by the growth bound and Taylor error
on page twenty, decreasing $c_8$ if
necessary.

The log increase of $p_0$ divided by
$n$ on this last set can be made
uniformly small as $c_7$ decreases,
for all large $n$. Indeed its limsup
along $t_i->t$, $z->0$ is at most zero.
For the upper bound truncate the log
from below and use weak convergence
as on page sixteen, now with the
empirical roots and their multiplicities
divided by $n$. Their limit gives
$v_(infinity)(t)$. For the real value
use (16) and convergence on page sixteen.
This proves (24) by compactness.

Consequently at these labels we have
$abs(v_(i,j))<=exp(-c_6 n)$ for all
$j$ by the Cauchy radius $c_7$ and
$B->infinity$.

#pagebreak()
= Cutting the vectors

Since $U_0<=4 Q^2 L$ and
$L^sigma/N>=2^(9Q)$, the base of
the power in (20) is bounded by
$
        1/2 quad (u<=U_0), quad
        (u/U_0)^(1-sigma)/2 quad (u>=U_0)
$
for large $n$. Take a small fixed
$0<a_1<c_5/4$ and use the vector
$v_i$ of entries through
$
                        J=floor(a_1 L_+ R).
$
Here $J=o(n)$, and for this and all
vectors we use Euclidean norms.
For $0<=j<=J$ we will need the sum
$
   sum_(k>=0) frac((frac(L C,2))^(2k),(k!)^2)
                                  abs(v_(i,j+2k)).           quad (25)
$

For (24) this is at most
$exp(-c_6 n+L C)$. For local
$u>=U_0$ use the upper bound
$
     v_(i,0) (u/U_0)^J
                  exp(L C (u/U_0)^(1-sigma)).
$
In fact we can bound the sum of the
squared series terms by the square
of their sum. The last exponential
costs $exp(o(R))$ since $L=n^(o(1))$,
$u=O(n^(1/4))$ and $R>=n^(3/4)$.
By (23) these sums and hence also
$norm(v_i)$ are at most $exp(-c_9 L_+ R)$
for some fixed $c_9>0$, decreasing
$c_9$ for polynomial factors.

At local $u<=U_0$ we have
$norm(v_i)<=2 v_(i,0)<=exp(o(R))$
and the part of (25) with $j+2k>J$
is at most
$
        v_(i,0) 2^(-J) exp(L C)<=exp(-c_9 L_+ R)
$
after decreasing $c_9$. All these
bounds are uniform.

#pagebreak()
= Testing angular powers

Identify $Y$ with $Y_+=Y_1+ii Y_2$
and put $Y_-=Y_1-ii Y_2$. Let
$S$ be the upper shift on the vector,
$(S v)_j=v_(j+1)$ with zero at the end.
Write
$
 T=L^2 S^2, quad V_m^±(Y)=Y_±^m sum_(k>=0)
              frac(m! (-T/4)^k norm(Y)^(2k),k!(m+k)!).
$
We claim, summing over all tube labels,
$
 norm(sum_i V_m^±(Y_i) v_i)<=exp(-c_(10) L_+ R)
                     quad (0<=m<=a_2 L_+ R)                quad (26)
$
for fixed $a_2,c_(10)>0$.

As on pages twenty-two and twenty-three
of the #ae, for $0<=j<=J$ test
$
 frac((X_±/h)^m,(B n)^j) sum_(k>=0)
   frac(m! (-1/4)^k norm(X)^(2k),k!(m+k)!) G^((j+2k))(t).
$
The transverse Laplacian cancels
the preceding axial second derivative.
The degree is below $eta n$ and
in each system $(t-c_l,X)$ the
minimum degree is at least
$k_l-j+m>=frac(beta_* n,2)$. This includes
the original coordinates. The absolute
coefficient sum is at most
$n^m exp(O(n))=exp(O(n))$ by
$m log n=o(n)$, bounded translations
and summing the differentiated
coefficients with the factorials.

By (9) of the #at the weighted sum
of each homogeneous part of degree
$l$ is at most $(2l+1) 2^(l/2) M_l$
times its supremum on the sphere.
Thus (3) bounds the weighted sum
divided by $W$ by $exp(-c_(11) n log n)$
in modulus. The non-tube labels can
be removed at the same type of cost
by tiny weights or shifted minimum
degree, decreasing $c_(11)>0$.

#pagebreak()
= A field with moving cutoffs

Since $h B n=L$, the tube contribution
of each label through $j+2k<=J$ is
the corresponding entry of (26)
before summation. The rest costs at
most $C^m exp(-c_9 L_+ R)$ by (25)
and $m!/(m+k)!<=1/k!$. Taking $a_2$
sufficiently small proves (26).

For any sublist $A$ of the tube take
the real field and its two-block vector
$
 U_(A)(z)=sum_(i in A) G_(T)(z-Y_i) v_i, quad
 F_A=(U_A,L^(-1) dz U_A), \
 G_(T)(z)=frac(1,2 pi) sum_(k>=0)
     frac((-T/4)^k abs(z)^(2k),(k!)^2)
        (log abs(z)-sum_(p=1)^k 1/p)
$
on the complex plane off its sources.
Write $F_"all"$ for the full tube field.
We have for some fixed $c_(12)>0$
$
     norm(F_("all")(z))<=exp(-c_(12) L_+ R)
                                    quad (abs(z)=5 C).       quad (27)
$
Indeed by pages fifteen and sixteen
of the #tw the fundamental solution
of $Delta+T$ used above and its first
derivative expand in $V_m^±(Y)$ for
sources $Y$, with matrix coefficient
norms at most $exp(O(L))(2C)^(-m)$.
Expand the two independent complex
coordinates of the source on the
bidisk of radius $2C$ and recover
the mixed terms by the equation.
The sums in (26) at every order cost
at most $C^m exp(o(R))$ by the series
and page twenty-three, since
$L+log n=o(R)$. Use (26) in the low
orders and sum the geometric tail.
This gives (27).

Everywhere on $abs(z)<=6C$ and
$z!=Y_i$ our series gives
$
 norm(G_(T)(z-Y_i))+norm(dz G_(T)(z-Y_i))
        <=exp(O(L)) (1+1/abs(z-Y_i)).                      quad (28)
$

#pagebreak()
= The lists

Fix $0<epsilon<min(c_5,c_9,c_(12))/10$
and use the nested lists and fields
$
    I_j={i " in tube":v_(i,0)>=exp(-epsilon m_j)}, quad
    F_j=F_(I_j), quad 0<=j<=K_+.
$
In particular $* in I_0$ by (22).
By page twenty-three every included
label is local with $u<=U_0$ and
$norm(v_i)<=2 v_(i,0)$. For one fixed
integer $P>=8C+4$, increased if needed,
we have
$
          I_j subset cal(I)_(j)(P), quad card I_0=O(R).      quad (29)
$
Indeed (21), (23) imply $g_i<=P 2^j delta$
and $u<=P Q 2^j$ on $I_j$.
For $I_0$ we get $u=O(1)$ from the term
$u^(1-sigma/2)$ of (23), so (9)
bounds its size.

Off the disks of radius $n^(-4)$
about *all* transverse positions and
for $abs(z)<=6C$ we have
$
      norm(F_(j)(z))&<=exp(o(R)), \
      norm(F_(j)(z)-F_(l)(z))&<=exp(-epsilon m_j+o(R))
                                      quad (l>=j).          quad (30)
$
The upper list can also be the full
tube. This uses (28), page twenty-three
for the vectors, and $L+log n=o(R)$,
with uniform errors. At $abs(z)=5C$
we thus have
$
                norm(F_(j)(z))<=exp(-epsilon m_j+o(R)).       quad (31)
$

The total number of different fields
can grow. We will allow an error
$o(R)$ at each stage. After dividing
by $m_j$ to measure the loss in slope,
the resulting errors are summable
with sum $o(1)$.


#pagebreak()
= A logarithmic estimate in a strip

Set $V_(j)(z)=log norm((F_(j)(z),exp(-n)))$.
The appended component is harmless
in (30) and (31) since $m_(K_+)=o(n)$.
Away from the sources of $F_j$
$
       db F_j=(overline(dz U_(I_j)),-frac(T U_(I_j),4L)), quad
                     norm(db F_j)<=L norm(F_j).
$
Hence on $abs(z)<6C$ off these
positions, adding a continuous function
of size $O(L+L^2)=o(R)$ to $V_j$ makes it
subharmonic by pages seventeen and
eighteen of the #tw. This uses only
the indicated first derivative bound
and is uniform in the dimension.

At each distinct source $Z$ of $F_j$
$
 lim_(z->Z) (z-Z) F_(j)(z)=frac(1,4 pi L)
                     (0,sum_(i in I_j,Y_i=Z) v_i)           quad (32)
$
by the series. The vector on the
right is nonzero by positivity of
coordinate zero of the sum. Thus we
can add $log abs(z-Z)$ at each such
source and extend the corrected
function continuously and
subharmonically there. This works
even when many labels coincide.

Choose $xi$ between $2a$ and $3a$
so that
$
    X(z)=Re z-y_*-xi, quad abs(X(Y_i))>n^(-4)
$
for every tube label. Here $X(z)$
denotes a real coordinate, separate
from the transverse vector in the
harmonic polynomials. Such a choice
exists by $a=n^(-o(1))$. For sources
with $X(Z)>0$ use the positive Green
function
$
   cal(G)(z,Z)=log abs(frac(z-Z',z-Z)) quad (X(z)>0),
$
where $Z'$ is reflection across
$X=0$. Subtracting it removes the
singularity just as above.

#pagebreak()
= Preserving the slope

We prove by downward induction that
one can choose
$
 d_(K_+)=8C, quad 3 s_j/4<=d_j<=s_j quad (0<=j<K_+),
$
each at distance greater than $n^(-4)$
from all $X(Y_i)$, and constants
$
      p/2<=p_j<=p, quad p=epsilon/(100C),
$
such that on $X(z)=d_j$, $abs(z)<=5C$,
$
                   V_(j)(z)<=-p_j L_+ R d_j .                quad (33)
$
This starts with $p_(K_+)=p$ since the
first line misses the disk.

Suppose (33) holds. Use the strip
$
 D_j={z:0<X(z)<d_j, quad abs(z)<5C}.
$
On its curved boundary, (31) gives
$
            V_(j)(z)<=-p_j L_+ R X(z)+o(R)
$
since $d_j<=8C s_j$ and $L_+ R s_j=m_j$.
On the left edge use (30) and on
the right (33). The nonnegative Green
functions on these boundaries can
only improve the bounds when
subtracted. By the maximum principle
with the correction on page
twenty-seven, throughout $D_j$
off the sources we have
$
 V_(j)(z)<=-p_j L_+ R X(z)+rho_n R
                       +sum_Z cal(G)(z,Z),                  quad (34)
$
where $rho_n>=0$ tends to zero
uniformly and the sum uses distinct
source positions of $F_j$ in $D_j$.
There are no such sources on the
boundary by the line choices and
$abs(Y_i)<=C$.

We next average in the horizontal
direction. This will allow us to
choose the following line with one
charge for all its points.

#pagebreak()
= The cost along the next line

Write $t=X(z)$ and $b=X(Z)>0$.
Then
$
                  cal(G)(z,Z)<=log frac(t+b,abs(t-b)).
$
For fixed $0<c'<C'$ the average of
this last bound over
$[c' s_j,C' s_j]$ is at most
$
                C_(21) min(1,b/s_j)                        quad (35)
$
with constant depending only on the
two endpoints after scaling. Indeed
for $b<=c' s_j/2$ use $O(b/t)$,
for $b>=2 C' s_j$ use $O(t/b)$ and
between them use log integrability.

Set
$
       e_j=frac(1,m_j)
                sum_(i in cal(I)_(j)(P)) h_(j)(y_i-y_*).
$
Every source in (34) has a contributing
label in (29), with
$
      a<=y_i-y_*=b+xi<=8C s_j+3a<=P s_j.
$
Thus (35) gives an average bound
$C_(21) e_j m_j$ for the Green sum
uniform in the imaginary coordinate.
We have $sum_j e_j=o(1)$ by (13).

For $j>=1$ average over
$[3 s_j/8,s_j/2]$. Discard the intervals
of radius $n^(-4)$ about all $X(Y_i)$,
of total length $o(s_j)$. We can
choose $d_(j-1)$ in the remaining
set so that along this whole line
in the disk,
$
 V_(j)(z)<=-p_j L_+ R d_(j-1) + rho_n R
                             +C_(22) e_j m_j .              quad (36)
$
The line is strictly inside the
previous strip apart from its
circular endpoints, where the same
bound holds by continuity.

#pagebreak()
= Changing the field

On this line, by (30),
$
 V_(j-1)(z)<= log 2 + max(V_(j)(z), -epsilon m_(j-1)+rho_n R)
$
enlarging the common $rho_n$ if needed.
We have
$
     p_j L_+ R d_(j-1)<=p m_(j-1)<epsilon m_(j-1).
$
Therefore we may take
$
      p_(j-1)=p_j-C_(23)
            (e_j+2^(-j)(rho_n+frac(log 2,R)))
$
by (36) and $L_+ R d_(j-1)>=3m_j/8$,
for a sufficiently large fixed
$C_(23)$. Since the total decrease is
$o(1)$ this proves (33) for all
$j$ for large $n$, and (34) holds
for all these strips.

Now use coordinates
$
             z=Y_*+a_3 w/L, quad abs(w)<1
$
with $0<a_3<1/100$ fixed. We claim
that on each compact subset of the
open right half of this disk
$
                     frac(V_(0)(z),R)<=-epsilon+o(1)              quad (37)
$
in measure. That is, for every fixed
positive tolerance the area in $w$
violating the bound with this
tolerance tends to zero.

Use the single index
$
   j=ceil(log_2 Q), quad s_j=1/L, quad
                       Q R<=m_j<2 Q R.
$
For the indicated compact set
$X(z)$ is between fixed positive
multiples of $1/L$, since
$a=L_+^(-2)=o(1/L)$. The points
are in $D_j$ for large $n$ by
$d_j>=3 s_j/4$ and the smallness
of $a_3$.

#pagebreak()
= The last transverse scale

By (35), integrating across the
indicated horizontal range and
allowing all imaginary parts in the
unit disk of $w$, the Green sum of
(34) has area integral on this
compact set at most
$
                         O(e_j m_j)=o(Q R).
$
But the first term of (34) there is
at most $-c_(13) Q R$ for a constant
$c_(13)>0$ depending on the compact
set. Thus $V_(j)(z)<=-c_(13) Q R/2$
outside a set of area tending to zero.
The excluded disks from (30) have
total area $O(n^(-7) L^2)=o(1)$ in
the $w$ coordinates. Now $Q->infinity$,
so changing to $F_0$ by (30) proves
(37) with the *same* $epsilon$ for
all compact sets.

In this last estimate we use both
$L$ and $L_+$. Using only $L$ in
the slope would give a gain depending
on the distance of the compact set
from the imaginary axis. We need a
gain that persists as this distance
decreases, after taking the limit in
$n$.

The final field $F_0$ uses at most
$O(R)$ labels, compared with the scale
$R$ of the logarithms in (37). The
remaining proof uses the residues
of this one field only. We recall
the local argument of pages nineteen
through twenty-five of the #at, with
convergence in measure in (37) and
the present changing disk scale.


#pagebreak()
= Positive residues

On $abs(z-Y_*)<a_3/L$ there is a
continuous matrix $M$ with
$norm(M-I)<=1/10$ making $M F_0$
meromorphic with at most simple poles
at the sources. Indeed take the
measurable rank at most one matrix
$D$ sending $F_0$ to $db F_0$ and
vanishing on its orthogonal complement
off the poles, with value zero at
zeros and poles. Then $norm(D)<=L$
by page twenty-seven. Solve
$db M=-M D$ by the Cauchy integral,
starting at the identity. Its operator
norm cost at most $4a_3/L$ gives a
contraction factor below $1/12$ and
the claimed norm bound. The
distributional product rule gives
holomorphicity away from the poles,
and (32) controls each singularity.

Let $f_(0)(w)$ be $4 pi a_3$ times
coordinate zero of the second block
of $M F_0$ at $z=Y_*+a_3 w/L$.
At every source in this disk the
residue in $w$ has real part at least
$
                      frac(4,5) sum_(i in I_0,Y_i=Z) v_(i,0).
$
Indeed the coordinate change gives
$L/a_3$ in the residue and the error
of $M$ from the identity costs at
most one fifth of the sum by (29)
and the norm estimate preceding it.
In particular at $w=0$ this is at
least $exp(-o(R))$ by (22).

Set $u_n=(log abs(f_0))/R$. We have
$u_n<=o(1)$ off the excluded disks of
(30), which have total radii tending
to zero also in $w$. And (37) holds
for $u_n$ in place of $frac(V_0,R)$.
These facts and (29) are all we
need for the contradiction.

#pagebreak()
= Compactness of the logarithms

Form $P(w)$ with one factor
$(w-b)/4$ for each pole $b$ in the
unit disk. The number is $O(R)$
by (29). Since $abs(P)<=1$, on the
closed disk of radius $0.9$ we have
$
                      abs(f_0 P)<=exp(o(R))
$
by taking a slightly larger circle
missing the excluded disks.

On a circle of radius between $0.01$
and $0.02$ we have
$abs(P)>=exp(-O(R))$ throughout.
Average the sum of
$log(4/abs(r-abs(b)))$ in the radius
$r$, at bounded cost per term.
The integral of $f_0$ divided by
$2 pi ii$ has real part at least
$exp(-o(R))$ by the residues, so
$abs(f_0 P)>=exp(-O(R))$ somewhere
on this circle. By Jensen at that
point with radius $0.8$ there are
$O(R)$ zeros of $f_0 P$ in the
central disk of radius $0.7$.

Factor these zeros out with multiplicity
using the same type of linear factors.
The remaining log modulus divided by
$R$ is harmonic on this last disk.
It is bounded below at the chosen
point and above on the central disk
of radius $0.6$ by another circle
between the radii with the product of
zero factors bounded below as before.
Harnack's inequality applied to the
difference from a constant upper bound,
and interior estimates, give local
uniform convergence of a subsequence
of these harmonic terms on the disk
of radius $0.6$.

Take also weak limits of the zero
and pole counts divided by $R$,
with bounded masses. We may pass
to subsequences throughout.

#pagebreak()
= Circle traces

On the disk of radius $0.5$ the
functions $u_n$ now converge locally
in $L^1$ to
$
 u(w)=H(w)+integral log abs(w-b) dif(lambda-mu)(b)
$
with $H$ harmonic and $lambda,mu$
the limiting zero and pole measures
after cancelling their common part.
Constants from the linear factors
are included in $H$.

After further selection the convergence
is also uniform on almost every centered
circle. Indeed truncate the kernel
from below at $log d'$ with $d'>0$.
The bounded continuous kernels give
uniform convergence on compact sets.
For a mass at $b$ the truncation error
on a circle of radius $r$ is at most
$
                    log^+ frac(d',abs(r-abs(b)))
$
per unit mass, with integral at most
$2 d'$ in the radius. Thus the integral
of the supremum error in the traces
tends to zero, giving both assertions.
The same proof gives continuous
traces of both limiting potentials on
almost every circle with the indicated
integral representations.

Consequently $u<=0$ almost everywhere
and $u<=-epsilon$ almost everywhere
in the right half by (37), exhausting
by compact sets. These inequalities
hold on the corresponding portions of
almost every centered circle by Fubini
and continuity. On these circles also
$
                           max u>=0
$
by uniform convergence and the lower
bound from the residues on the circle
integrals of $f_0$, excluding the
countably many radii through a pole.

Moreover $mu({0})=0$. The circle
average of $u$ divided by $log(1/r)$
tends to $mu({0})-lambda({0})$ by
the log mean $log max(r,abs(b))$ and
dominated convergence. This limit
is nonpositive and the two measures
are mutually singular.

#pagebreak()
= Contradiction at zero

For small $r>0$ add to $u$ the term
$
             integral_(abs(b)<=5r)
                    log frac(abs(w-b),10r) dif mu(b).
$
The result is subharmonic in the disk
of radius $5r$ by cancellation of the
negative measure there, using the
potential representation after
cancellation. On a good circle of
radius in $[3r,4r]$ it is at most
zero everywhere and at most
$-epsilon$ on the right half, since
the correction is nonpositive.

By the Poisson bound the sum is at
most $-c_(14) epsilon$ on $abs(w)<=2r$
for an absolute $c_(14)>0$, since the
kernel in units of its central value
has a fixed positive lower bound.
But $max u>=0$ on almost every circle
of radius $t$ in $[r,2r]$. Therefore
$
      c_(14) epsilon<=integral_(abs(b)<=5r)
                 log frac(10r,abs(t-abs(b))) dif mu(b).
$
Averaging in $t$ costs at most a
fixed constant times the mass of
$mu$ in the closed disk of radius
$5r$ by scaling and log integrability.
This contradicts $mu({0})=0$.

This proves (2). In particular it is
unnecessary to restrict the number
of distinct transverse coordinates
at the final scale. In the strip
estimate only the higher labels are
charged and at the end the full
$O(R)$ pole budget is allowed. The
sign condition on the residues rules
out exponential decay on the right
half even in the presence of limiting
atoms of the original pole counts.

#pagebreak()
= Other axes and the scalar input

Allow either regime of the #aj,
page two, under its geometry and
weight conditions, imposing page two
here on its chosen positive list
with the specified normalization and
axis. Then (2) holds on the full
array, even with the allowed complex
weights on the other axes.

Indeed failure gives on the chosen
list the estimates (7) or (8) there
for all degrees from a sufficiently
small fixed multiple of $n$ through
$eta n$. Choose this starting
multiple below $beta_(*)/2$. In place
of the contour on page eight of the
#ae take (15) of the #aj, subtracting
the low Laurent terms below this
starting degree. The polynomial has
at least that order of vanishing at
zero, the rectangles avoid zero and
the scalar errors still beat every
fixed exponential. The other use of
moments on page twenty-four already
involves only high degrees with
coefficient cost $exp(O(n))$, absorbed
even by the error $exp(-c n sqrt(log n))$
for any fixed $c>0$. Hence the same
contradiction follows.

For the #sl apply (2) to the inverse
positions with positive weights
proportional to $q_i/d_i$. If the
normalizing sum is at least
$exp(-o(n log n))$, the needed
moment is obtained for the scale
$E=c' n log(n+2)$ with every fixed
$c'>0$. This leaves all other chart
and branch assumptions in force.

The witness assumption remains
essential to the argument. Also (1)
is considerably narrower than
$h=o(1/sqrt(n))$. In particular this
proof does not give the unrestricted
scalar input or a general bound on
physical roots.
