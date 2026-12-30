#set document(title: "Radial quantiles and null excursions on Coulomb curves")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.71in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.92em)
#show heading: set text(fill: rgb("#18494a"))
#let gc = link("maxwell-green-charts.typ")[Green domain estimate]
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let ex = link("maxwell-exit-exceptions.typ")[exceptional ball theorem]
#let ct = link("maxwell-contact-transfers.typ")[cyclic order estimate]
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let card = math.op("card")
#let arg = math.op("arg")
#let ii = math.upright("i")
#let pr = math.op("Pr")
#let EE = math.bb("E")

= Excursions towards the null cone

Consider the real equilibria of signed Coulomb
charges in three dimensions with inverse polynomial
margins on four site columns. Allow arbitrary
strength ratios. We study Brownian motion from
the physical starts on the curve of the #pa.

In inversion coordinates use a real center $p$
and compare two radii
$
  Z=z-p, quad A=norm(Z), quad B=sqrt(abs(Z dot Z)).
$
Thus $A$ uses the Hermitian norm and the square
in $B$ is complex bilinear.

+ At an exponential count, from most starts one
  can reach $B<=n^(-delta) A$ after moving far
  beyond a fixed positive fraction of the sites
  about the center. This can be done at extremely
  small field with few changes in the sign word,
  and with probability bounded below.
+ We also study the two *running maxima* up to
  successive Green levels. On their limiting
  logarithmic scales, wherever the first grows
  at positive derivative, the second must
  be strictly smaller almost everywhere. The
  instantaneous value of $B$ is typically small
  relative to the running maximum of $A$.

The first assertion follows by forcing growth
of $B$ in steps and charging each group of sites
for only a bounded number of these steps. The
second uses the #ex and first crossings of
radial bins. These are paper estimates. We
do not rule out motion close to the null cone.

#pagebreak()
= Graph and levels

Take $n>=4$ distinct sites $p_i$ in the real
unit ball. Assume that any four distinct columns
among $(1,p_i,norm(p_i)^2),(0,0,1)$ have least
singular value at least $n^(-C_0)$ with $C_0>=1$
fixed. Use nonzero real or complex charges
normalized by $max_i abs(q_i)=abs(q_1)=1$.
For the off-site real zeros $x$ of
$
               sum_i q_i frac(x-p_i,norm(x-p_i)^3)=0
$
use the marked branches and the normalized
polar curve of the #gc. Write
$
 b_i=p_i-p_1, quad u=z dot z, quad v_1=1, \
 v_i^2=G_i=1-2b_i dot z+norm(b_i)^2 u!=0, \
 H=sum_i q_i frac((z-u b_i,z times b_i),v_i^3) .
$
At the start $P$ for $x$ the roots are positive
and $z(P)=(x-p_1)/norm(x-p_1)^2$.

With $1<r_*<2$ regular on the curve take
$Omega={norm(H)<r_*}$ and the sum $g$ of the
positive Green functions in $Omega$ with unit
logarithmic poles at the starts. Use $V_F={g>F}$
for regular $F>0$. On its closure
$norm(H)<=2e^(-F)$. For any packet $Pi$, prescribing
one open half-plane through zero for each $v_i$,
the harmonic measures in $V_F$ satisfy
$
         sum_P omega_P (Pi)<=(1+F) n^C.                    quad (1)
$
These are (3), (5) of the #gc. All Brownian
motions use a smooth conformal metric, with
finite exit time almost surely by compactness
and smooth boundary. Constants $C$ can depend
on $C_0$ and can change.

#pagebreak()
= Inverse sites and centers

For $2<=i<=n$ put
$
   c_i=frac(b_i,norm(b_i)^2), quad w_i=frac(v_i,norm(b_i)), \
   w_i^2=(z-c_i) dot (z-c_i).
$
The $c_i$ are real. Their norms have polynomial
upper bounds and their mutual distances have
inverse polynomial lower bounds. Indeed the
column condition bounds pair distances below
by $c n^(-C_0)$ by subtracting columns.
Inversion changes each distance between two
nonzero $b_i$ by the factor $1/(norm(b_i) norm(b_j))$.
Also $norm(z)<=n^C$ on $overline(Omega)$ by the
#pa.

Take any integer $2<=m<=n-1$. At a physical
start $P$ allow *any* real center $p$ satisfying
$
  norm(z(P)-p)<= r/8, quad r=r_((m)),
   quad r_i=norm(c_i-p)                                    quad (2)
$
where $r_((m))$ is entry $m$ in the increasing
list of the $r_i$ for $2<=i<=n$, counting ties. In
particular $p=z(P)$ works. This definition
gives $norm(p)<=n^C$ by the triangle inequality,
and $n^(-C)<=r<=n^C$ by separation. The single
closest site can have arbitrarily small distance
to the center. Zero distance is also allowed.
We keep the notation $Z,A,B$ of page one.

Use one cyclic order on $2,...,n$ specified
below, with the signs given by
$
 w_i=epsilon_i abs(w_i) exp(ii theta_i), quad
        theta_i=frac(arg(w_i^2),2) in [0,pi).
$
The switch count is the number of changes of
$epsilon_i$ on cyclic edges. On sublists use
the inherited order, giving count zero for
lists of size zero or one.

#pagebreak()
= A count by radial excursions

Fix $0<delta<=10^(-4)$ and take $n$ sufficiently
large depending on $C_0,delta$. Let
$
   Q=n^delta, quad k=min(n,ceil(2m+C_1 delta n)), \
             cal(A)(k)=sum_(j=0)^k binom(n,j)
$
with $C_1$ sufficiently large. We use Brownian
motion up to exit from $V_F$.

*Theorem 1.* Except for at most
$
                  e^(C/delta)(1+F)n^C cal(A)(k)            quad (3)
$
starts, the following holds for every (2).
With probability at least $e^(-C/delta)$ there
is a stop strictly before exit with
$
              A>=Q^3 r, quad B<=A/Q,                        quad (4)
$
and at most $k$ switches all the way to that
stop. One can use the explicit stopping rule
on pages eight and nine with failure allowed.

The threshold $m$ in (2) can thus be a fixed
small positive fraction of $n$ when the
number of equilibria is at least $exp(c n)$.
Choose that fraction and then $delta$ small
in terms of $c,C_0$, using
$log cal(A)(k)<=k log(e n/k)$ for $1<=k<=n/2$.
For example take regular $F$ between
$exp(c n/4)$ and twice that value. The number
of exceptions is then exponentially small
relative to the count.

At (4) at least $m$ inverse sites are within
$A/Q^3$ of the center. If all such excursions
are impossible on the component of each start,
(3) bounds the entire count. No bound on
the depth of a small charge enters (3).

#pagebreak()
= One cyclic order

Use an order with $C n^(2/3)$ crossings of
every threshold of any of
$
          r_i, quad abs(w_i), quad theta_i,
$
uniformly in $p,z$. For vanishing arguments
in prescribing the order take angle zero.
This is the construction on page five of the
#ct applied to the real vectors $c_i$.
In fact all the tests are Boolean combinations
of a bounded number of polynomial inequalities
of bounded degree in the three real coordinates.
For angles use half-planes and rays for the
squares. The dual shatter function on $k'$
tests is $O((1+k')^3)$, giving the same crossing
bound by the cited argument. Deletion and
shortcutting do not increase the bound.

In particular the total variation of $theta_i$
on any sublist is $O(n^(2/3))$, by integrating
the crossings. Where all moduli on the list
are at most $M$, their total variation is
$O(M n^(2/3))$.

The sign words with at most $k$ switches for
the whole cycle cost at most
$
                         n^C cal(A)(k)                       quad (5)
$
packets. Use the first bit and the changing
edges. The lists of eight equal half-open
angular sectors for $w_i^2$ have only $n^C$
possibilities by the polynomial sign-condition
bound in the six real coordinates of $z$.
Given the bits, each choice fits in one
open half-plane per label, also taking the
fixed root $v_1$ into account.

These packets work simultaneously for
arbitrary centers and paths. The dependence
of the partition into radial groups on the
start will cause no additional factor.

#pagebreak()
= A short radial range

Here and below use $log_n t=frac(log(t),log n)$.
Let $I$ be any sublist with
$
     R<=r_i<=n^h R, quad n^h>=2, quad 0<h<=1/100
$
where $R>0$. Start a motion on the curve with
$A<=R/4$ and the $w_i$ continued from their
positive real choices in this ball. Precisely,
use the square root with positive real part
there. Indeed
$
       abs(w_i^2-r_i^2)<=2 r_i A+A^2<=9r_i^2/16 .
$
Stop no later than exit from $V_F$ or reaching
$A=n^h R$.

The expected maximum number of switches on
$I$ up to the stop is at most
$
               C h card(I)+C n^(5/6) .                     quad (6)
$
Use an upper bound by a measurable majorant
if needed. This also applies after any stopping
time with the specified initial data, conditional
on the past.

To see this, take the nonnegative superharmonic
sum
$
 W=sum_(i arrow.r j) log frac(8 n^h R,abs(w_i+w_j)) .
$
Use zero for lists of size at most one. Each
term is bounded above initially by $h log n+C$.
The expectation of $W$ at the final time has
this same total bound by stopping. One can first
truncate each summand above and then pass to
the limit. For the maximum assertion one
needs an extra argument, given next.

#pagebreak()
= Counting losses without a maximal factor

A nonexceptional switching edge has
$
             abs(w_i+w_j)<=4 n^(-1/12) R.                  quad (7)
$
Indeed set aside edges where the ordinary
angle difference exceeds $n^(-1/12-h)$ or
the moduli differ by more than $n^(-1/12)R$.
By the variations on page five and
$abs(w_i)<=2 n^h R$, these cost at most
$C n^(2/3+1/12+h)<=C n^(5/6)$ at every point.
For remaining edges with opposite signs
the triangle inequality proves (7).

For each individual edge keep a record of
whether (7) ever occurs before or at the
stop. Stop its own logarithm at the first such
occurrence, using the original stop if none.
The conditional probability of a record is
at most $C(h+frac(1,log n))<=C' h$ by nonnegativity
and the starting bound. Thus
$
          C n^(5/6)+"number of recorded edges"
$
is a single simultaneous majorant with the
claimed expectation. We will also use
the identical reasoning with arbitrary
stopping rules restricted just by the two
upper limits on page six. All constants
in (6) are independent of $h,R$.

If a group is followed before it becomes
active, still in $A<=R/4$ with its positive
choices, it has at most $O(n^(2/3))$ switches.
Indeed the arguments of its roots stay in
$(-pi/4,pi/4)$. A switch requires a large
difference of the principal half angles.
This uses ordinary variation across the cut.

#pagebreak()
= Steering the bilinear radius

Discard the first $m-1$ labels in the distance
ranking for (2), resolving ties arbitrarily.
Divide the others into groups
$
               I_j={i: Q^j r<=r_i<Q^(j+1)r}, quad j>=0 .
$
Only $C/delta$ groups are needed by page
three. Restore the discarded labels at the
end.

Initially run until actual exit or $A=Q^4 r$.
Throughout give priority to actual exit in a
tie and regard it as a successful termination.
If still inside, terminate successfully at
once if $A>=Q B$. Otherwise
$
                    Q^3 r < B <= Q^4 r.
$
Use a preliminary step towards $B=Q^4 r$,
with lower wall $Q^2 r$, skipping this step
if already at the target. Then from each
$B=Q^l r$, $l>=4$, take a step with lower
wall $Q^(l-1) r$ and target $Q^(l+1)r$.

In every step stop at first contact with a
wall or the target, at actual exit or when
$A=Q B$. The latter event terminates
successfully with (4), taking priority
over the lower wall or target. Reaching a
target passes the step. Only an unaccompanied
lower hit fails. All rules are first hits
with fixed choices at ties.

There are at most $C/delta$ steps including
the preliminary one. Indeed $B<=A<=n^C$
and $r>=n^(-C)$. A run passing every step
must terminate successfully.

#pagebreak()
= Law of the successful run

At each step the probability of passing or
terminating successfully is at least $1/2$
conditionally on the past. Indeed $log B$
is bounded harmonic between these walls,
since $Z dot Z$ is holomorphic and nonzero
there. Its initial value is at least the
midpoint of the logarithmic interval.
This comparison includes constant maps.

Consider the probability law obtained by
conditioning each step on this local success
when the step starts. Leave the initial run
unchanged. These are ordinary stopped Brownian
kernels restricted and normalized at their
starting points. Equivalently multiply the
original law by the product of the success
indicators divided by their conditional
probabilities, putting the factor one after
termination. Each factor is at most two
and has conditional mean one. Thus an event
of probability at least $1/2$ in this new law
costs at most $exp(C/delta)$ in inverse
probability in the original law.

For group $j$ start its accounting at the
beginning of the initial run if $j<=6$.
Otherwise start on reaching the target
$B=Q^(j-2)r$. Until this time
$A<=Q^(j-1)r$, so the group still has the
positive choices and is in the starting ball
of page six with $R=Q^j r$. If termination
was earlier this group needs no accounting.

End its accounting on first reaching
$B=Q^(j+4)r$ or at termination, whichever
comes first. This includes reaching the indicated
level at the end of the initial run. Only
a bounded number of step kernels occur in any
one accounting interval, also for $j<=6$.

#pagebreak()
= The cost of all groups

During this interval $A<=Q^(j+5)r$ by the
initial cap and $A<=Q B$ thereafter. Apply
(6) with $h=5delta$ conditionally at the
beginning of the interval. With the original
kernels also stop at any failure. Under the
new law, conditional expectations of nonnegative
quantities through the end of the interval
increase by at most an absolute factor,
by the bounded number of kernels. Therefore
the expected simultaneous switch bound there
is
$
                      C delta card(I_j)+C n^(5/6) .
$
An endpoint at termination needs no further
test. If the accounting ended by reaching
its target and motion continues, we have
$B>=Q^(j+3)r$ subsequently on the successful
run. Hence
$
 abs(frac(w_i^2,Z dot Z)-1)
 <=frac(2 r_i A+r_i^2,B^2)<=3/Q
                      quad (i in I_j).                      quad (8)
$
From this endpoint onwards choose a continued
square root of $Z dot Z$ along the path.
Each $w_i$ differs from this root by a fixed
sign and a factor within $C/Q$ of one.

Thus subsequent switch counts on the group
are bounded by the endpoint count plus
$C n^(2/3)$. To verify this, discard edges
where the two half angles differ by more
than $1/4$ at the endpoint or the current
time. All other pairs have unchanged relative
sign by (8), since their continued root ratios
change in argument by $O(1/Q)$. Use the same
bound for the dormant period on page seven.

#pagebreak()
= Completing Theorem 1

Add the group bounds and allow $C n^(2/3)$
more edges per group. Indeed each edge of the
retained cycle within one group occurs on the
group cycle. Edges between groups cross
thresholds of $r_i$. Restore the discarded
labels at a cost of at most $2m$ edges.
Consequently in the new law we have a
simultaneous upper bound for all switch
counts of the form
$
          2m+X, quad X>=0, quad
          EE X<=C delta n+C n^(5/6)/delta .
$
For $n$ sufficiently large the last term is
at most $delta n$. Take $C_1$ large so with
probability at least $1/2$ the count is
always at most $k$. For $k=n$ use the trivial
bound. Return to the original law on page nine.

If the claimed probability of reaching (4)
strictly before exit fails, with the constant
sufficiently enlarged, actual exit with at
most $k$ switches has probability at least
$exp(-C/delta)$. By (5) and (1) this costs
at most (3) starts. The same packet list works
if for each exceptional start we select just
one center where the assertion fails.

A useful variation is to impose, for
$F>=n$, a potential constraint throughout
the successful motion. Put
$
               U=sum_i q_i/v_i, quad cal(B)=u U^2 .
$
We can require
$abs(cal(B)-cal(B)(P))<=e^(-F/2)$
throughout, decreasing the probability constant
if necessary. Here and below statements for
large $n$ use fixed $delta$.

#pagebreak()
= Potential along the excursion

For clarity, use (11) of the #po, writing
$H=(H_1,H_2)$ in blocks of three rows.
It gives the holomorphic identity
$
         dif cal(B)=2 U(H_1-2 z times H_2) dot dif z.
$
There is no division by $u$. We have
$abs(U)<=n^C$ on $overline(Omega)$ even here.
Indeed page five of the #ct gives
$
            -log abs(G_i)<=-log abs(q_i)+C log n ,
$
so $abs(q_i/v_i)<=n^C abs(q_i)^(1/2)$.
Before exit the field has norm at most
$2e^(-F)$. The expected quadratic variation
of each component of $z$, adding real and
imaginary parts, is at most $n^C$ by the
martingale square identity. Hence for
$cal(B)$ the sum of the expected variations
is at most $n^C e^(-2F)$. The maximal
inequality bounds the chance of violating
the extra condition by $n^C e^(-F)$.
Subtract it in the original law. This proves
the variation on page eleven.

== Two different maxima

We now pass to the second result. It
compares radial records and the position
at a given Green level, using the ordinary
Brownian law throughout. The first result
concerns the existence of a part of that
law with specified behavior. In particular
one cannot use Theorem 1 to infer a typical
ratio $B/A$ at exit.

#pagebreak()
= Time measured by Green levels

Fix $lambda>0$. From any one physical start
use the same Brownian path up to the first
exit at each of the levels
$
           F(t)=exp((2-t) lambda n), quad 0<=t<=1 .
$
Use first hit of $g=F(t)$ also at nonregular
levels. These stopping times $tau_t$ are finite
and nondecreasing. For integration in $t$ one
can ignore the null set of nonregular levels
by Sard's theorem. The first hitting times
are jointly measurable by continuity before
exit, or by the running minimum of $g$. Use
$
 A_t=max_(s<=tau_t) A(s), quad
 B_t=max_(s<=tau_t) B(s), quad
 B_t^*=B(tau_t) .
$
Here $s$ is Brownian time. Fix a sufficiently
large $M$ in terms of $C_0$ so that
$A_t<=n^(M-2)$ and the separation on page
three is at least $n^(-M+2)$. Allow any fixed
real center with
$
                     norm(z(P)-p)<=n^(-M-3).
$
This includes $z(P)$ itself. Put
$
    R(t)=log_n max(n^(-M),A_t),
    quad S(t)=log_n max(n^(-M),B_t).                        quad (9)
$
Thus $-M<=S<=R<=M$. Both are nondecreasing
functions. For an event depending on the path
and $t$, write $mu$ for probability integrated
against Lebesgue measure in $t$ on $[0,1]$.

We first make estimates only where
$A_t>=n^(-M)$. With many marks this takes
care of almost the whole measure.

#pagebreak()
= Estimates for two kinds of records

Take small fixed
$
   0<a<1/4, quad 0<10 b<d<=1/1000,
   quad l(a)=frac(a,log(2/a)) .
$
Use $0<=t<=1-a$, requiring
$
  A_t>=n^(-M), quad R(t+a)<=R(t)+b.                        quad (10)
$
Let $E$ mean (10) together with
$B_t>=n^(-b) A_t$. Use $E_*$ with $B_t^*$
in place of $B_t$. Define remaining occupation
by
$
   J_(b)(t)=integral_t^1 bold(1)_{R(s)<=R(t)+2 b} dif s .
$

*Theorem 2.* For every start and center on
page thirteen, uniformly as $n$ grows with
the parameters fixed, we have
$
 mu(E_* ) &<=C ( frac(b,d)+frac(d^2,b l(a)) )+o(1), \
 mu(E, J_(b)(t)<=h)
 &<=C h ( frac(1,d)+frac(d^2,b l(a)) )+o(1)                   quad (11)
$
for fixed $0<h<=1$. Constants depend only
on $C_0,lambda,M$. The first estimate holds
even in probability at a single $t$ for
regular end levels. The second needs the
occupation constraint. It uses the running
record of the smaller radius, which can
have occurred long before $tau_t$.

For example, in the second estimate take
$b=a^(5/6)$, $d=a^(2/3)$ and $h=K b$ for
fixed $K$. The right side after passing to
a limit in $n$ tends to zero with $a$.
The first estimate is useful for a much
narrower radial interval.

#pagebreak()
= A consequence without growth rates

*Corollary.* For every $epsilon>0$ there is
$gamma>0$ depending on $epsilon,C_0,lambda,M$
such that, uniformly in the choices on page
thirteen,
$
 limsup_(n->infinity)
  mu(A_t>=n^(-M), B_t^*>=n^(-gamma) A_t)<=epsilon .         quad (12)
$
In fact take small $a$ and $b=a^(6/5)$.
On $R(t+a)-R(t)<=b$ use the first estimate
of (11) with $d=a^(23/20)$, ignoring $t>1-a$.
On the remaining part use
$
        a'=a^(3/2), quad b'=a^(13/10), quad d'=a^(19/20).
$
Apart from measure $2 M a'/b'$ we have
$R(t+a')-R(t)<=b'$, by integrating the
increment of a bounded nondecreasing function.
Since $2 b'<b$ for small $a$, the condition
$R(t+a)-R(t)>b$ gives $J_(b')(t)<=a$.
Use the second estimate in (11) at the primed
parameters with $h=a$. In the limit the two
terms in the first use of (11)
are of orders $a^(1/20)$ and $a^(1/10)log(2/a)$.
In the second use they are again of those
orders, since $1+2(19/20)-13/10-3/2=1/10$.
Take $a$ sufficiently small and choose
$gamma=b'$. Now apply both estimates using
$B_t>=B_t^*$.

Thus with high probability at a random level
the instantaneous bilinear radius is small
relative to the largest Hermitian radius so
far. This includes two possibilities, approach
to the null cone at comparable radius, and
retreat in ordinary radius.

#pagebreak()
= Many physical starts

Suppose the count is at least $exp(4 lambda n)$.
For all but $exp(3 lambda n)$ starts we have
$
                  pr[A_0<n^(-M)]<=e^(-lambda n/2)             quad (13)
$
for all sufficiently large $n$, with a common
set of exceptions for all admissible centers.
If necessary use also a regular level slightly
above $F(0)$ to prove this. Indeed a path
in this event up to $tau_0$ stays in the
ball of radius $2 n^(-M)$ about $z(P)$.
Except possibly for one inverse site, all
$w_i$ stay within a fixed small angle of the
positive ray by separation and the positive
initial roots. Thus a common polynomial list
of packets suffices at the earlier exit, even
allowing all four standard half-planes on the
exceptional label. Use (1) and Markov's
inequality, taking the higher regular level
less than $2 F(0)$. When centers vary, use
the same enlarged ball event.

So for most physical starts (12) applies
with the lower bound on $A_t$ removed. One
can also take the following interpretation
of the second estimate of (11). Along a
subsequence where the joint laws of $R,S$
converge as random nondecreasing functions
in $L^1[0,1]$, the limit satisfies almost
surely
$
        S(t)<R(t) quad "at almost every" t "with" R'(t)>0.  quad (14)
$
Use starts as in (13). Such subsequences
always exist by compactness of the bounded
monotone functions in $L^1$ and weak
compactness of laws on a compact metric
space.

#pagebreak()
= Checking the limiting assertion

Use the Skorokhod representation theorem
to take almost sure $L^1$ convergence in
(14), retaining the same joint laws for
$R,S$. Denote the approximating pair by
$R_n,S_n$. Use their intrinsic versions
$S_n>=R_n-b$ and $R_n>-M+b$ in place of
$B_t>=n^(-b) A_t$ and $A_t>=n^(-M)$.
These two conditions together imply the
original two conditions, so we can still use
(11). All tests involving functions are taken
up to null sets in $t$.

Suppose $R'(t)>1/k$ is finite and $S(t)=R(t)$
at an interior point with $R(t)>-M$. For
$b=a^(5/6)$, $h=5 k b$ we have for all
sufficiently small $a$
$
   R(t+a)<R(t)+b/2, quad R(t+h)>R(t)+3 b.
$
Take a countable sequence of $a$ decreasing
to zero. Almost surely the functions converge
pointwise at almost every such $t$, also at
the indicated translates, by monotonicity
and convergence at continuity points.
Eventually in $n$ we have the two intrinsic
conditions above, (10), and $J_(b)(t)<=h$ for
the approximants. The last condition follows
already by the increase at $t+h$.

Apply Fatou's lemma first in $n$ and then
along the chosen $a$, using the second
estimate with $d=a^(2/3)$. The set under
consideration has measure zero. Use all
positive integers $k$ and almost everywhere
differentiability of $R$. At a point of
positive derivative in the interior one
automatically has $R(t)>-M$. This proves
(14).

#pagebreak()
= Proof of Theorem 2

Fix a regular pair of levels $F(t), F(t+a)$.
At any point with $g>=F(t)$ outside an
exceptional set, each packet on exiting
$V_(F(t+a))$ has probability less than
$
                     exp(-lambda a n/2) .                  quad (15)
$
Indeed use the #ex, Theorem 1 with radius
exponent one. The ratio
$(F(t)-F(t+a))/(1+F(t+a))$ is at least
$e^(lambda a n)/3$ for large $n$. In the
bounded holomorphic observable $Z dot Z$
the exceptional set has a cover by disks
of total radii at most
$
                  exp(-exp(lambda a n/4)).
$
Here the polynomial bound on the observable
absorbs into the estimate. Taking moduli
costs at most twice this sum in lengths.
In particular any fixed open interval of
logarithmic radii in $[-M-1,M+1]$ contains
choices of $log_n B$ avoiding all exceptions.

Partition $[-M,M]$ into bins $[s,s+b)$,
starting at $-M$ and extending the last
bin if needed. Use a full bin at the right
endpoint if necessary. Only $O(1/b)$ bins
are needed. For each bin choose a good launch
level
$
        B=n^v, quad s-3b<v<s-2b                              quad (16)
$
avoiding the exceptional set as above. The
choices may be made afresh for each fixed
$t$. In both estimates we use (15) at true
stopping times. We will only integrate bounds
independent of these choices.

#pagebreak()
= The middle group of sites

Throughout the proof for the bin use an
upper cap and a lower wall
$
                A=n^(s+3 b), quad B=n^(s-d).               quad (17)
$
Where (10) holds with $R(t)$ in the bin,
the cap is never reached up to $tau_(t+a)$,
since $A_(t+a)<=n^(s+2b)$. Use three groups
of the inverse sites. The middle one is
$
         I_s={i:n^(s-3d)<=r_i<=n^(s+d)} .
$
The inner group has smaller $r_i$ and the
outer group larger $r_i$. Each site belongs
to at most $C d/b$ middle groups.

Take the original motion from the physical
start, stopped at the cap or at exit from
$Omega$. By (6) the middle group has a
simultaneous switch bound with expectation
$
                 C d card(I_s)+C n^(5/6).                  quad (18)
$
Indeed take $R=n^(s-3d)$ and $h=5d$ in
that proof. The starting radius on page
thirteen is within $R/4$, the roots are
positive at the start, and stopping on
$overline(Omega)$ gives the same proof as
stopping on a Green domain. The majorant
in (18) depends on the bin and the Brownian
path, independently of $t$.

Call the middle group bad for this path
if that majorant exceeds
$
             k'=floor(c_1 l(a) n)
$
for a sufficiently small fixed $c_1>0$
depending on $lambda$. By Markov's inequality
the probabilities of bad middle groups, summed
over the bins, are at most
$
                     C frac(d^2,b l(a))+o(1) .             quad (19)
$

#pagebreak()
= The packet list at a launch

Consider a stopping time no later than
$min(tau_t,tau_"cap")$ at which (16) holds.
As usual it is enough to consider the event
on which this launch is made. From here count
paths which stay between the two restrictions
$
                  A<=n^(s+3 b), quad B>=n^(s-d)
$
through $tau_(t+a)$ and end with at most
$k'$ middle switches.

For the inner group we have throughout this
segment
$
      abs(frac(w_i^2,Z dot Z)-1)
           <=2 n^(-d+3b)+n^(-4d) .
$
Thus all those roots have fixed signs
relative to a continued square root of
$Z dot Z$, up to factors tending to one.
At the launch the signs are determined
by the point and an initial choice of that
root. Four open half-planes covering its
possible final directions with angular
slack give four packets on the inner group.
For the outer group the squared roots stay
close to $r_i^2$ in relative terms since
$A/r_i<=n^(3b-d)$. One packet suffices
with the signs at launch.

On the middle group use (5) restricted to
its inherited cyclic order. Its packet cost
is at most $n^C cal(A)(k')$. Take $c_1$ small
so that the full list costs at most
$exp(lambda a n/4)$ for all large $n$, using
$l(a)=frac(a,log(2/a))$ and the binomial estimate.
All lists can depend on the launch point.
By (15) the conditional probability of the
specified paths is at most
$
                         exp(-lambda a n/4) .              quad (20)
$
In particular the bound allows an arbitrary
history of the inner signs before the launch.

#pagebreak()
= Running records

Suppose $E$ holds with $R(t)$ in the bin.
Then
$
       B_t>=n^(s-b), quad A_(t+a)<=n^(s+2b).
$
Take the first hit of (16) from the physical
start. It must have occurred by $tau_t$.
If the middle group is good and $B$ does
not fall to the wall before $tau_(t+a)$,
we have the event just bounded in (20).

For the other possibility we use one event
per bin *independently of* $t$. After first
reaching $B=n^(s-3b)$ before the cap there is
a fall to the wall before reaching the cap
or exiting $Omega$. This is necessary for a
fall after the chosen launch on the paths
under consideration. The probability of
this event is bounded by
$
                  frac(6b,d+3b) .                          quad (21)
$
Indeed $log_n B$ is bounded harmonic between
the two stops and at most $s+3b$. Apply
optional stopping starting at $s-3b$.

On every path the set of times with $R(t)$ in
one bin and $J_(b)(t)<=h$ has length at most
$h$. From each such time the remaining duration
in the bin is at most $h$ by monotonicity.
Therefore the bad groups in (19) cost at most
$
                      C h frac(d^2,b l(a))+o(1)
$
in integrated probability. The falls in
(21) likewise cost $C h/d$ after summation.
The bound (20) summed over bins is negligible
for each $t$. This proves the second estimate
in (11).

#pagebreak()
= The instantaneous radius

For $E_*$ the fall estimate can be made from
$tau_t$ itself. On the event
$
 A_t>=n^(-M), quad s<=R(t)<s+b, quad B_t^*>=n^(-b) A_t
$
start at $tau_t$ and use the wall and cap
of (17), also stopping on actual exit from
$Omega$. Now $log_n B$ starts at least at
$s-b$ so the chance of hitting the wall is
at most $4b/(d+3b)$. The choice of bin is
known at $tau_t$, so there is no factor
counting bins here. Exclude also the event
of any bad middle group, at cost (19).

It remains to treat the paths in $E_*$ where
no fall occurs after $tau_t$. The point at
$tau_t$ may lie in the exceptional balls.
It suffices instead to use the last upcrossing
before $tau_t$, as follows.

Starting at the physical point, record every
completed upcrossing from $B=n^(s-d)$ to
$B=n^v$, beginning with the first reach of
$n^v$. Wait for a return to $n^(s-d)$ before
counting again. Stop recording at $tau_t$
or the cap, including a final reach at the
stopping time. The initial position is below
the wall. The expected number of records
is at most
$
                       1+frac(6 b,d-3 b).                  quad (22)
$
Indeed on each descent from $n^v$ to the
wall the truncated logarithm
$max(s-d,log_n B)$ is a bounded submartingale.
A completed descent loses at least $d-3b$.
An unfinished one gains at most $6 b$.

#pagebreak()
= Selecting the launch

For (22) sum the submartingale inequalities
for the first finitely many descents, using
zero increments if a descent never starts.
There is at most one unfinished descent.
Let the number considered tend to infinity
to get (22), counting at most one more
upcrossing than completed descents.

Since $B_t^*>=n^(s-b)$ in our event, there is
at least one record. From the last such
launch through $tau_t$ there is no fall to
the wall. By the test on page twenty-two,
there is none after that either through
$tau_(t+a)$, outside the excluded events.
We also stay below the cap by (10), and
the middle switches at the end are at most
$k'$. The event is thus included in the
union over the recorded launches of the
events in (20).

Each recorded launch is a stopping time,
including the condition that it occurs before
or at the recording deadline. Apply (20)
conditionally there and sum using (22).
Over all bins this costs at most
$
                     C b^(-1) exp(-lambda a n/4) .
$
This proves the first estimate of (11).
The proof never treats the last record
itself as a stopping time.

== Remaining case

The bounds use actual squared distances on
the field curve. They permit repeated deep
approaches to the null cone, as well as
returns to smaller scales. In particular
(12) does not imply that the Hermitian
radius at a typical level is comparable
to its running record. Controlling the
signs through these motions is still
necessary to deduce a general
subexponential bound by this method.
