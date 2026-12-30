#set document(title: "Confinement by a subharmonic trace")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.5pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.95em)
#show heading: set text(fill: rgb("#18494a"))
#show raw: set text(size: 9pt)
#let core = link("maxwell-weak-core.typ")[the small perturbation argument]
#let diff = link("maxwell-diffuse.typ")[the averaged denominator criterion]
#let ann = link("maxwell-annulus.typ")[the annulus argument]
#let pm = "../proofs/Max/Hypotheses/PolyMax/"
#let tr = math.op("tr")
#let avg = math.op("Avg")
#let re = math.op("Re")

= Confinement by a subharmonic trace

Consider a finite family of holomorphic branches over a ball,
possibly with monodromy. Suppose the sum of their nonnegative
subharmonic weights is bounded. How far can the branches
of appreciable weight move inside a much smaller ball?

We give an estimate independent of the total number of branches.
The relevant number is the trace bound divided by the threshold
for appreciable weight. In particular, the weights can be
constructed with cutoffs and need not be squared moduli of
holomorphic functions.

Our application concerns the number of isolated real equilibria
of signed Coulomb charges in three dimensions. The small
perturbation argument #link("maxwell-weak-core.typ")[for a core of large charges]
uses a holomorphic product to select certain branches before
forming a projection polynomial. Here we can use a subharmonic
sign test directly, even when its level sets cannot be isolated
by that polynomial argument.

*Consequence.* Under polynomial four-column margins, a
positive fraction of the sites may form an arbitrarily clustered
group of very weak charges. On the remaining sites it suffices
to have the averaged criterion, which can itself allow almost
all those charges to have unrestricted nonzero magnitudes.
We obtain a subexponential bound when the first group's
logarithmic strength loss is at least $exp(epsilon n)$ for any
fixed $epsilon>0$. The precise conditions are on page nine.

These are paper arguments. The scale condition still leaves
intermediate sizes of the weak charges open.

#pagebreak()
= The estimate

Write $bb(B)$ for the Euclidean unit ball of $CC^d$, $d>=1$,
and let $G$ be what remains after deleting a proper complex
algebraic set.
Over $G$ let $rho:X->G$ be a finite unramified holomorphic
covering. Let $f:X->CC$ be holomorphic, $abs(f)<=1$, and let
$V:X->[0,infinity)$ be continuous and plurisubharmonic, so
its restriction to every holomorphic disk is subharmonic.
Suppose
$
                 sum_(P in rho^(-1)(a)) V(P)<=S quad (a in G).
$
For $tau>0$, $0<delta<=1/4$ put
$
             M=max(1,S/tau), quad L=log(4/delta).
$

*Confinement theorem.* Suppose
$
          B>=10^8 M log(16M) L + 10 log(2d). quad (1)
$
Then the set
$
  { f(P) : norm(rho(P))<=exp(-B), quad V(P)>=tau }
$
is covered by at most $8M$ disks of radius $delta$.

In particular the diameter of each connected component is
at most $16M delta$. There need not be any single labeling of
the branches on the small ball. Taking the closure of the set
also causes no problem if we use closed disks.

*Proof idea.* Set $h=V/tau$. Start with a point of weight
$h>=1$. In each complex direction look at intermediate circles
about its parameter, much larger than the starting ball. Most
of these circles will have, at *every* angle, a branch with
$h>=1/4$ and value of $f$ close to the starting value. This
will give a lower bound on the proportion of a common shell
covered by each target. At most $4M$ separated targets can
be served at the same parameter.

#pagebreak()
= Reduction to a disk

Take $a_0 in G$ of norm at most $exp(-B)$ and a unit vector
$u in CC^d$. Work on the parameter disk
$
                     a=a_0 + (lambda/2) u, quad abs(lambda)<1 .
$
The excluded parameters are finite, since the line contains
$a_0$. Complete the pulled-back cover over each puncture by
ramification. Indeed each cycle of the monodromy of length $k$
gives a punctured disk with the map $zeta mapsto zeta^k$ in
centered coordinates. This follows by continuing the local
branches on the punctured disk with a radial cut, then gluing
the $k$ copies cyclically.

Thus we work on a Riemann surface proper and finite over the
disk. The function $f$ extends holomorphically by boundedness.
The bounded subharmonic function $h$ extends by its upper
limit. We need continuity only away from these finitely many
fibers. We keep the notation $f,h$ on this surface.

Fix a starting point $P$ over $lambda=0$ with $h(P)>=1$.
Write $z=f(P)$ and
$
       v=max(0, 1+frac(log(abs(f-z)/2),4L)).
$
Use $v=0$ when $f=z$. This is a continuous subharmonic
function with values in $[0,1]$.

We will control the variation of $h$ and $v$ over the disk.
Variation in $v$ measures movement of $f$ on logarithmic
scales. This is what makes the cost in (1) logarithmic in
$1/delta$.

For a function on the cover write $tr$ for its sum over the
branches in a regular fiber. A bounded subharmonic function
has subharmonic trace, extended by upper limits through the
finitely many exceptional values. We will use bounds on the
trace at regular parameters, which persist for this extension.

#pagebreak()
= An energy estimate

Use the nonnegative function
$
 Psi(h,v)=max(0,h log(16h)+h v^2/4),
$
with value zero at $h=0$. It is convex and nondecreasing in
both variables on $[0,infinity) times [0,1]$. In fact the smooth
expression has nonnegative first derivatives wherever it is
positive. Its Hessian on $h>0$ has quadratic form
$
   frac(a^2,h)+v a b+frac(h b^2,2)
             >= frac(a^2,4h)+frac(h b^2,8).
$
For example use $abs(a b)<= 3a^2/(4h)+h b^2/3$.
Thus $s=tr Psi(h,v)$ is subharmonic, and
$
        0<=s<= M (log(16 M)+1).
$
Write $D$ for $abs(lambda)<exp(-B/4)$. Integrals on its
preimage use the ordinary planar gradient and area on the
regular sheets, summed over the sheets. We claim
$
  integral_(rho^(-1) D inter {h>1/8})
   (frac(norm(nabla h)^2,h)+h norm(nabla v)^2) dif A
        <= frac(128 pi M (log(16M)+1),B)=:E. quad (2)
$
Here $rho$ also denotes projection to the parameter disk.

On $h>1/8$ the smooth expression is active. Its Laplacian
dominates one eighth of the integrand. For continuous
subharmonic inputs this local assertion follows by smoothing
on regular sheets, as detailed next. The trace sums the
inequalities, and the Laplacian measure is nonnegative also
across the excluded points. Finally Green's formula on the
disk of radius $1/2$ bounds
$
       integral_D log(1/(2 abs(lambda))) dif(Delta s)
          <= 2 pi M(log(16M)+1).
$
The logarithm is at least $B/8$ on $D$, proving (2).

#pagebreak()
= Regularity and a boundary witness

Here are details on the use of weak derivatives in (2).
On any relatively compact coordinate patch in $h>1/8$ away
from the exceptional fibers, convolve the continuous inputs
with smooth nonnegative approximate identities. On a slightly
smaller patch they converge uniformly, remain subharmonic
and satisfy the same range restrictions. Test the smooth
Laplacian inequality against a compactly supported nonnegative
smooth function. The left side converges by integration by
parts. The positive bounds on $h$ give local square integrable
weak derivatives by weak compactness on smaller patches.
Lower semicontinuity gives the asserted estimate with the
limiting weights, since these converge uniformly. Exhaustion
proves the local assertion on all regular sheets. Green's
inequality for $s$ follows in the same way by smoothing the
subharmonic function and approximating the positive logarithmic
kernel from below.

*Boundary witness.* Let $B/4<t<B/2$ and suppose the circle
$abs(lambda)=exp(-t)$ misses the exceptional values. We claim
that somewhere over this circle
$
                 h>=1/2, quad abs(f-z)<exp(-2L). quad (3)
$
Suppose otherwise. On the preimage of the closed disk it
bounds, put $w=(h-1/2)_+$. Over the target disk
$abs(xi-z)<exp(-2L)$ consider the sum of $w$ over the points
with $f=xi$. This sum, counted with multiplicity, defines a
subharmonic function $W(xi)$ there. On any component with $f$
constant in that target disk, $w$ vanishes by the boundary
condition and maximum principle, so omit it.

To justify the assertion, for any compact subdisk the support
of the contributing terms stays away from the parameter
boundary. Indeed $h<1/2$ at boundary points with image in
the target disk, and $h$ is continuous there. The parameter
preimage is compact. Only finitely many inverse disks for
the nonconstant maps are needed locally, allowing ramified
coordinates as above.

#pagebreak()
= Cost of missing a target

For clarity, at a ramification point of order $k$ the local
sum of the $k$ branches of $w$ extends with value $k w$ at
the point. The upper bound follows by upper semicontinuity.
The reverse bound follows by taking circular means on the
$k$th-root disk and using subharmonicity of $w$ there.
These observations give the asserted $W$, including at
the center. We have $W(z)>=1/2$ by the starting point.

On $exp(-3L)<abs(f-z)<exp(-2L)$ the formula for $v$ is
untruncated. The change of variables by $f$ and the circular
mean inequality for $W$ now give
$
 E &>= integral w norm(nabla v)^2 dif A \
   &=frac(1,16L^2)
       integral_(exp(-3L)<abs(xi-z)<exp(-2L))
              frac(W(xi),abs(xi-z)^2) dif A(xi) \
   &>=frac(pi,16L).
$
The first integral here is taken inside the chosen parameter
circle and on the indicated preimage annulus. Critical points
and the exceptional fibers have area zero. The equality follows
on each inverse sheet because the squared complex derivative
is the area Jacobian. This contradicts (1) and (2), proving (3).

The logarithmic transition through the annulus is important.
A test measuring Euclidean distance alone would have charged
an energy proportional to the square of its radius.

#pagebreak()
= From a witness to the whole circle

On almost every intermediate circle as on page five, the
functions have absolutely continuous restrictions on the
open arcs where $h>1/8$. Here and below absolute continuity
is local on these arcs. This follows by polar coordinates and
Fubini for the weak derivatives on the regular sheets. On a
rectangle in these coordinates, almost every angular slice
has the given integrable weak derivative by testing against
products of smooth functions. It thus agrees with an integral
of that derivative plus a constant, and continuity fixes the
representative. Countably many patches suffice.

Suppose an angle has no point over it with
$
                    h>=1/4, quad abs(f-z)<exp(-L). quad (4)
$
Start at a witness (3), continuing along the circle to that
angle in at most one turn. Either $h$ drops to $1/4$, or $v$
changes by at least $1/4$ while $h>=1/4$. In the first case
the angular integral of
$
     frac(abs(partial_theta h)^2,h)=4 abs(partial_theta sqrt(h))^2
$
is at least $4 (sqrt(1/2)-1/2)^2/(2 pi)$. In the second case
the angular integral of $h abs(partial_theta v)^2$ is at least
$1/(128 pi)$. Both estimates follow by Cauchy–Schwarz.

In the logarithmic radial coordinate $t$ the angular energy
integrates against $dif t$ in (2). Therefore the set of $t$
in $(B/4,B/2)$ for which (4) fails at some angle has length at
most $128 pi E$, up to null sets. This is less than $1/8$
of the length of the interval by (1). No control of the degree
of any one boundary circle has entered.

#pagebreak()
= A common distribution of parameters

Sample the displacement $Y=exp(-t) u / 2$, where $u$ is uniform
on the unit sphere of $CC^d$ and $t$ is uniform on $(B/4,B/2)$
independently. For each direction the preceding conclusion
applies in particular at angle zero. Thus $a_0+Y$ has probability
at least $7/8$ of being a parameter admitting (4).
These events are measurable by using the local sheets on $G$,
and we may exclude its null complement inside the ball.

On its supporting shell the density of $Y$ is proportional to
$norm(Y)^(-2d)$. Write $r=exp(-B/2)/2$ for the inner radius.
For every displacement in the shell
$
          norm(a_0)/norm(Y) <= 2 exp(-B/2)=:b.
$
Discard the log-radius intervals of width $2b$ at both ends.
This costs probability at most $16b/B$. On the rest, $Y+a_0$
remains inside the shell, and the unshifted density there
divided by the density translated by $a_0$ is at least
$
               (1+b)^(-2d)>=exp(-2d b)>=3/4
$
by (1). Consequently the probability of admitting (4) under
the *unshifted* law is at least $1/2$. This law is independent
of the starting point and target.

For any finite collection of targets at mutual distances at
least $delta$, the disks in (4) are disjoint. At any one
parameter at most $4M$ targets can satisfy (4), by the trace
bound. Taking expectations bounds their total number by $8M$.
Greedily taking separated targets until none can be added
proves the confinement theorem.

#pagebreak()
= A signed Coulomb application

Let $n$ tend to infinity. At distinct sites $p_i in RR^3$,
$norm(p_i)<=1$, take arbitrary nonzero real strengths $q_i$
normalized by $max_i abs(q_i)=1$. As in #diff, assume least
singular value at least $n^(-A)$ for every four distinct columns
among
$
             P_i=(1,p_i,norm(p_i)^2), quad P_infinity=(0,0,1)
$
for a fixed $A>=1$. Choose $T$ of size $m>=theta n$ with fixed
$theta>0$, containing a strongest label $o$. Assume
$
 abs(q_i)<=eta:=exp(-exp(epsilon n)) quad (i in.not T) quad (5)
$
for some fixed $epsilon>0$. There is no lower bound on $T$
apart from the requirements on the weights below.

Use $B_(0)((s,y,t),(u,v,w))=s w+t u-2y dot v$ over $CC$ and
write $g_i=B_(0)(Z,P_i)$ for a nonzero null vector $Z$.
Put $b_i=log(1/abs(q_i))$, $H=20(A+2)$ and
$
 ell_i=min(log(16 norm(Z)/abs(g_i)), H log n).
$
Use the second entry if $g_i=0$. Assume probability weights
$w_i$ on $T$ with $max w_i=o(1)$ and $max w_i b_i=o(log n)$.
For $P(Z)=m^(-1) sum_(i in T) ell_i -sum_(i in T) w_i ell_i$ require
$
              sup_(Z "complex") (-P(Z))<=o(log n),
      quad    sup_(Z "real") P(Z)<=o(log n). quad (6)
$

*Theorem.* The number of isolated off-site zeros of
$
           sum_i q_i frac(x-p_i,norm(x-p_i)^3)
$
is at most $exp(o(n))$. In (6) only the core $T$ is tested.

#pagebreak()
= What changes with the extra sites

For example, let the sites of $T$ tend in empirical distribution
to an atomless probability. Let some nonempty subsets of $T$,
on which $b_i=O(log n)$, tend in empirical distribution to a
probability giving zero mass to every circle and line. Uniform
weights on those subsets work, by page three of #diff. The
relative size of the subsets may tend to zero. In particular,
(5) is compatible with a second group of very small charges
inside $T$ itself.

The extra sites outside $T$ can cluster near one point. If a
positive fraction do so within a ball of radius $n^(-c)$, for
fixed $c>0$, the real inequality in (6) for the *full* array
can fail for every choice of weights. Indeed take the real null
test at the cluster center. Its unweighted mean is of order
$log n$. The extra sites can carry only $o(1)$ weight by (5).
For instance let all of $T$ stay at fixed positive distance
from that center. The weighted mean is then $o(log n)$.
For a concrete example use $(t,t^2,t^3)/2$ at
$t=i/(2n)$, $1<=i<=floor(n/2)$ on the core, and at
$t=3/4+j/(4n^2)$, $1<=j<=n-floor(n/2)$ outside it. The first
four rows give a Vandermonde determinant up to a fixed factor.
With the infinity column use the first three and the last row.
Thus the margin holds for some fixed $A$. The limiting core
measure gives zero mass to circles and lines since no plane
contains an arc of this cubic.

We prove the theorem first for finite selections of regular
roots with the sites affinely spanning space, allowing norms
up to two and margins $n^(-A-1)$. We can discard weights less
than $1/(n log n)$ and renormalize. This changes each weighted
profile by $o(log n)$ uniformly. On the support of the remaining
weights,
$
                          b_i=o(n log^2 n).
$
Consequently an *absolute* perturbation of size $exp(-n^2)$
leaves these magnitudes within a factor two. The many labels
of weight zero need no such protection.

We next describe the test we use on any subsystem of size
$s$ containing $T$, in particular on the full array.

#pagebreak()
= A single test on the core

Use the complex lifts
$
  Z=(1,x,x dot x), quad r_i^2=g_i!=0,
  quad sum_i a_i (x-p_i)/r_i^3=0 . quad (7)
$
Assume $abs(a_i)<=2$, $abs(a_o)>=1/2$ and
$abs(a_i)>=abs(q_i)/2$ for each $i$ with positive weight.
There is a constant $C_A$ such that on all lifts
$
                         abs(g_i/g_o)<= n^(C_A).
$
This is the #link(pm+"Annulus/Distance.lean")[marked comparison]
at $o$. Missing labels of a subsystem need not be tested.

Choose small fixed $gamma>0$ and a large fixed integer $k$.
Use the construction on pages five to eight of #diff on $T$
alone with tolerance $gamma$, $L_0=(log n)/20$. Its proof is
unchanged with $m>=theta n$ labels in place of $n$ and the
same powers of $n$. In particular the bounds on the number
of coordinate boxes and on the number of frame changes still
give $o(m)$ singleton exceptions.

This partitions the core into groups of size $k$ and singletons.
It gives norms $N_i$ of holomorphic linear vectors in $Z$
with $N_i>=max(abs(g_i),16 n^(-H) norm(Z))$. Mark a group by
$s_i=1$ if all its radius ratios to its representative have
positive real part, and by zero otherwise. Put
$
 U &= frac(1,m) sum_(i in T) log N_i - sum_(i in T) w_i log abs(g_i), \
 W &= frac(1,m) sum_(i in T) s_i (1-log(N_i/abs(g_i))/L_0)_+, \
 V &=(W+U/L_0-1+3 gamma)_+ .
$
In particular extra sites play no role in this formula.

#pagebreak()
= Trace bound and robustness

The test $V$ is continuous and plurisubharmonic on the lifts.
It is subharmonic on every holomorphic disk by the local
maximum formula on page seven of #diff. The trace over the
generic complex solutions is bounded by
$
              2^(s-m) exp(lambda n+o(n)),
              quad lambda=(5 gamma+2/k) log 2. quad (8)
$
Indeed the proof on pages four to nine of that note uses at
most three very small core distances, the depth bound
$O_(A)(log n+b_i)$ at positive weights and the profiles (6).
These bounds hold on the whole product of annuli obtained
by varying the core magnitudes by factors from $1/n$ to $n$.
One may use $2n$ as the common upper bound on magnitudes.
The sign estimate costs $2^(-m+(5 gamma+2/k)m+o(m))$, the
comparison costs at most $exp(4)$, and the generic lift budget
is $O(s^3 2^s)$ by #ann. This proves (8).

We also need a lower bound near a real reference point $y$
off the sites. Write $Z_⋆=(1,y,norm(y)^2)$ and $g_i^⋆=B_(0)(Z_⋆,P_i)$.
Choose a nearest label $e$ among *all* sites. For $i!=e$ we have
$
         ell_(i)(Z_⋆)=log(16 norm(Z_⋆)/g_i^⋆),
                   quad g_i^⋆/g_o^⋆ >=n^(-H).
$
Indeed distinct sites have separation at least $n^(-A-2)$ by
testing their column difference. Use half that separation on
$norm(y)<=4$ and the triangle inequality outside.

Suppose $V$ is evaluated at a lift with
$
   abs(g_i/g_o-g_i^⋆/g_o^⋆)<=n^(-2H) quad (i in T),
$
$
         re(r_i/r_o)>0 quad (i in T, i!=e). quad (9)
$
We claim $V>=gamma$ for all sufficiently large $n$.

#pagebreak()
= Why one ambiguous label is harmless

Let $I$ consist of the labels of $T$ outside the group containing
$e$, or all of $T$ if $e in.not T$. For $i in I$ the square
$r_i^2/r_o^2$ has argument $o(1)$ by (9). Thus $r_i/r_o$ has
argument $o(1)$ too. These groups pass, and
$
       log abs(g_i/g_o)=log(g_i^⋆/g_o^⋆)+o(1) quad (i in I).
$
On $I$ drop the positive part in the definition of $W$ for a
lower bound. Use zero elsewhere. We obtain
$
 W+U/L_0 >= frac(abs(I),m) + frac(1,L_0) (
    frac(1,m) sum_(i in T) A_i - sum_(i in T) w_i B_i ),
$
where $B_i=log abs(g_i/g_o)$, $A_i=B_i$ on $I$, and
$A_i=log(N_i/abs(g_o))$ off $I$.

Compare both lists with
$
         C_i=log(16 norm(Z_⋆)/g_o^⋆)-ell_(i)(Z_⋆).
$
On $I$ this agrees with both up to $o(1)$. Everywhere
$B_i<=O_(A)(log n)$ and $A_i>=-O_(A)(log n)$ off $I$.
Also $abs(C_i)=O_(A)(log n)$, since (9) and the ratio
bound applied at any $i in I$ give $g_i^⋆/g_o^⋆<=2n^(C_A)$
while $ell_(i)(Z_⋆)<=H log n$.

The omitted group has at most $k$ labels and weight $o(1)$.
Thus the parentheses are at least $-P(Z_⋆)-o(log n)$.
By (6) and $abs(I)>=m-k$, we have $W+U/L_0>=1-o(1)$.
This proves the claim, also when the nearest label is $o$.

#pagebreak()
= Compression and confinement

Fix $gamma,k$ so that $lambda<epsilon/4$. Use generic full
coefficients within distance $eta$ in maximum norm of the
normalized array. For any lift and any test label $j$, retain
$T$, $j$ and a triple maximizing the modulus of the determinant
of the columns $(x-p_i)/r_i^3$. Fix a fourth label completing
those three to an affine basis. As on page three of #core,
Cramer's rule absorbs every omitted column into the triple
with coefficients of modulus at most one.

Thus the position and retained radii solve (7) on a subsystem
of size $s<=m+5$. Its new coefficient vector lies within
Euclidean distance $4n^2 eta$ of $a^⋆$, equal to $q$ on $T$
and zero on the extra labels. At most $n^3$ subsystems are used
per $j$. No continuity of frame choices is required.

On the coefficient ball of radius $exp(-n^2)$ about $a^⋆$ use
the generic finite cover of solutions of this subsystem.
It exists by affine span and #ann. Rescale the ball to unit
radius. Apply the confinement theorem with
$
   f=n^(-C_A) g_j/g_o, quad tau=gamma/2, quad
   delta=exp(-epsilon n/2), quad B=exp(epsilon n)/2 .
$
Here $d=s$ and $M<=exp(lambda n+o(n))$ by (8). Consequently
(1) holds, and $4n^2 eta exp(n^2)<exp(-B)$.

This covers the ratios of all the compressed lifts with
$V>=gamma$ by at most $8M$ closed disks of radii
$n^(C_A) delta$ per subsystem. Indeed even if the coefficient
is exceptional, every actual solution is a limit of generic
ones by the incidence approximation on page five of #core.
The core test is continuous at the actual lift and the excess
over $tau$ allows approximation.

#pagebreak()
= Transport and the count

Start at any finite selection of regular real zeros. Their
positive lifts are simple by #link(pm+"Annulus/Physical.lean")[the
physical lift]. Choose generic coefficients as close as needed
within the previous $eta$-box so that they persist, with all
radius ratios to $o$ having positive real parts and each
squared ratio within $n^(-2H)/4$ of its reference value.

For each choice of signs outside $T$, continue the solutions
to the sign-changed coefficients, keeping the core coefficients
fixed. As on page seven of #core, we may use paths inside the
weak polydisk of coordinate radii $2 eta$ around zero on a
sign-invariant generic open set. The compression estimate
still holds since it uses only that upper bound on the weak
coefficients and the core proximity to $q$.

As long as (9) holds, $V>=gamma$, unchanged by compression.
For each $j$ the ratio stays in the finite union of disks of
page fourteen. Each connected component has diameter at most
$
        16 n^3 M n^(C_A) delta=o(n^(-2H)).
$
Hence no ratio can first reach the error $n^(-2H)$.
Throughout this range the signs in (9) cannot fail either,
since for every $i!=e$ the square stays near a positive number
at least $n^(-H)$. This proves the assertion along the entire
path, including the stronger proximity for *all* labels.

Change the corresponding radius signs at the end, returning
to the starting coefficients. The core test is still at least
$gamma$. For every label outside $T$ except possibly $e$ the sign
change is recovered from the real part of its ratio to $r_o$.
Even without knowing $e$, at most $n+1$ patterns are possible
per final lift. For a fixed pattern continuation was injective.

#pagebreak()
= Conclusion and limitations

If $N$ is the size of the initial selection, we have
$
          N 2^(n-m) <= (n+1) gamma^(-1) 2^(n-m)
                              exp(lambda n+o(n))
$
by (8) on the full system. Taking $gamma$ arbitrarily small
and $k$ arbitrarily large proves the desired estimate.

For the original arrays, the #link(pm+"Challenge/Bound.lean")[regularization
theorem] moves a site arbitrarily little, preserving the
isolated count as a lower bound for the new regular count.
We may then further perturb the sites to affine span while
keeping any chosen finite set of regular roots. Both
perturbations may keep the relaxed margins. They can also
preserve (6), because the truncated profiles are continuous
uniformly on the compact unit null vectors at each fixed $n$.
The strengths are unchanged.

*Range of the argument.* The new confinement theorem uses
only a trace bound and subharmonicity on disks, so it works
also for the holomorphic product tests of #core. The application
above uses the cutoffs of #diff. These need not select a constant
number of branches at the tiny scale. Instead we ensure that the
test remains large by monitoring the distance ratios themselves.

The price of transport is visible in (1). An exponentially large
trace bound can require a doubly exponentially small perturbation.
Even with the subexponential trace in (8) obtained by varying
the fixed tolerances, this argument supplies no bound for a
general sequence of intermediate gaps. In particular, the
application on page nine does not remove the strength restriction
for an arbitrary array with polynomial four-column margins.

#pagebreak()
= A polynomial count at a smaller gap

We give a second application with a smaller core. Keep the
site and strength normalization of page nine and the full
margin $n^(-A)$. This time take any core $T$ of size $m>=4$
containing a strongest label $o$. Instead of the profile
conditions and (5), assume

+ the four-column lists formed from $T$ and the infinity
  column have least singular value at least $m^(-A)$,
+ $abs(q_i)>=n^(-A)$ on $T$, and
+ $abs(q_i)<=exp(-n^alpha)$ outside $T$, for a fixed $alpha>0$.

*Theorem.* For every $kappa>0$ there is $nu>0$ depending only
on $A,alpha,kappa$ such that, for all sufficiently large $n$,
$
       m<=(log n)^(1+nu) quad ==> quad N<=n^(3+kappa). quad (10)
$
Here $N$ is the number of isolated real equilibria. In particular
$m<=(log n)^(1+o(1))$ gives $N<=n^(3+o(1))$.

The additional margin is intrinsic to the core. It does not
involve combinations of core sites with the extra sites.
For example take the core and the extras on separate subarcs
of the cubic on page ten, with spacing comparable to $1/m$
on the first arc and at least a fixed power of $1/n$ on the
second. The same determinant calculation gives the margins
for sufficiently large $A$.

For $m$ near the upper end of (10), $2^m$ exceeds every
fixed power of $n$. The total degree of the compressed systems
then gives too expensive a scale in the projection argument.
We will bound a fractional moment of a holomorphic function
instead. The power can be arbitrarily small but is fixed before
sending $n$ to infinity.

#pagebreak()
= Variation of modulus and argument

As before it suffices to handle regular roots at spanning
sites. We relax the margins to $n^(-A-1)$ and $m^(-A-1)$
respectively and the site norm bound to two.

Choose a single cyclic ordering of the $m$ core labels with
$O(m^(2/3))$ crossings for each of the following ranges over
all null $Z$ from (7)
$
  {i : abs(g_i)<=t}, quad
  {i : re(exp(upright(i) phi) g_i)>=0}
          quad (t>=0, phi in RR).
$
This follows from the ordering proof on page four of #ann.
The additional ranges also use polynomial inequalities of
bounded degree in three real variables. Thus the same bound
on the number of membership patterns holds for the combined
family. Adding a closing edge costs at most one crossing.

On any subsystem of size $s$ containing $T$, take coefficients
within a factor two in magnitude of the core strengths on
$T$ and bounded by two elsewhere. Allow further changes in
the core by factors of modulus in $[1/n,n]$.
On every lift the full marked comparison at each core label
gives
$
                 abs(log abs(g_i/g_j))<=C_A log n
                            quad (i,j in T).
$
In addition, all but at most three of the numbers
$d_i=log(16 norm(Z)/abs(g_i))$ on $T$ are bounded by $C_A log m$.
Indeed use the geometric four-column exclusion of #ann on
the core alone with its own margin. The exclusion holds for
any null vector, without requiring a solution on the core
alone. Constants here and below may be enlarged for bounded
$m$.

#pagebreak()
= A fractional power

For each cyclic edge put
$
 A_(i j)=abs(d_i-d_j), quad
 B_(i j)=abs(arg(g_i/g_j)) in [0,pi].
$
The sum of the $B_(i j)$ is $O(m^(2/3))$, by integrating the
second crossing count over uniform angles $phi$. For two
directions with angular distance $B_(i j)$ the probability
of opposite half-planes is $B_(i j)/pi$.

Clip the $d_i$ at $C_A log m$. Integrating the first crossing
count over the levels gives $O_(A)(m^(2/3) log m)$ total variation
for the clipped values. At most six edges meet a changed
label. Consequently
$
  sum A_(i j) &<= C_A (m^(2/3) log m + log n), \
  sum min(1,A_(i j)+B_(i j)) &<= C_A m^(2/3) log m .
$

Form the cyclic product
$
           Q(r)=product_(i arrow.r j) frac(1+r_i/r_j,2).
$
Take $0<p<=1$. On one edge let $z=r_i/r_j$, $a=A_(i j)$
and $b=B_(i j)$. The larger of $abs(1 plus.minus z)/2$ is
at most $exp(a/2)$. The smaller is at most
$exp(a/2) min(1,a+b)$, by giving $z$ the sign with absolute
argument $b/2$ and using
$abs(abs(z)-1)<=exp(a/2) a/2$.

Thus the average of the $p$th powers on that edge is at most
$
             frac(1,2) exp(p a/2+min(1,a+b)^p).
$
The sign ratios on the open path are independent under
uniform signs. For the closing edge use just $exp(p a/2)$.

#pagebreak()
= The effective number of branches

Apply concavity to the second variation estimate on page
nineteen. The sum of the $p$th powers there is at most
$C_A m^(1-p/3) (log m)^p$. Hence the sign average of
$abs(Q)^p$ is at most
$
 2^(1-m) exp(C_A p log n +
      C_A (m^(2/3) log m + m^(1-p/3) (log m)^p)).
$
Here $C_A$ may be chosen independently of $p in (0,1]$.

This nonnegative continuous weight is plurisubharmonic
since $Q$ is holomorphic. Apply the same annulus comparison
as on page twelve and the same algebraic budget. Before
the further changes of magnitudes on page eighteen, the
trace on generic fibers is at most
$
 C s^3 2^(s-m) exp(C_A p log n +
      C_A (m^(2/3) log m + m^(1-p/3) (log m)^p)). quad (11)
$
The constants are uniform over the subsystems.

Choose $0<xi<min(alpha,kappa)/4$ and fix $p>0$ so small that
$C_A p<xi/2$ and $p<=1$. We may take $nu=p/8$.
Indeed $(1+p/8)(1-p/3)<1$ and $(1+p/8) 2/3<1$, so
both terms in parentheses in (11) are $o(log n)$ throughout
the asserted core range.

On the full system the trace is therefore at most
$2^(n-m) n^(3+xi)$. On each compressed system of page
fourteen, $s<=m+5$ and the trace is at most $n^xi$.
It is this last estimate that pays for the projection scale.

#pagebreak()
= Transfer for the fractional test

Repeat the compression on page fourteen, now with
$eta=exp(-n^alpha)$ and a coefficient ball of radius $n^(-A)/4$
about the same $a^⋆$. Its core magnitudes satisfy page
eighteen. Every full or compressed lift in the respective
neighborhoods satisfies
$
     abs(g_j/g_o)<=n^D quad "for all retained labels",
     quad abs(g_i/g_o)>=n^(-D) quad (i in T),
$
with $D>=H$ depending only on $A$. This uses the marked
estimate at $o$ and at each $i in T$.

Apply confinement on each compressed cover with
$
   V=abs(Q)^p, quad tau=1/4, quad f=n^(-D) g_j/g_o,
$
$
     delta=exp(-n^(alpha/2)), quad B=n^alpha/2.
$
Condition (1) holds since $M<=4 n^xi$ and $xi<alpha/4$.
Also $4n^2 eta$ divided by the new coefficient radius is
smaller than $exp(-B)$ for large $n$.

At a real reference root the core ratio squares are at least
$n^(-D)$. While all ratio squares differ from their reference
values by at most $n^(-2D)$ and the core ratios to $r_o$
have positive real parts, each cyclic ratio has absolute
argument $O(n^(-D))$. Thus $abs(Q)^p>=1/2$ for large $n$.
Indeed
$
           abs((1+z)/2)>=sqrt(abs(z)) cos(arg(z)/2)
$
and the moduli telescope. This lower bound persists through
compression because $Q$ uses only core labels.

#pagebreak()
= The resulting power of the site count

As on page fourteen, approximation at exceptional coefficients
is allowed by the gap between $1/2$ and $tau$. For fixed $j$
the union of all the disks covering $g_j/g_o$ has connected
components of diameter at most
$
              16 n^3 M n^D delta=o(n^(-2D)).
$
Start sufficiently close to the original positive lifts and
continue to any choice of signs outside $T$ as on page fifteen.
The same first-exit argument proves the claimed proximity
and positivity on the core throughout the continuation.

Outside $T$, every ratio square except possibly that of the
nearest site was originally at least $n^(-H)$ by page twelve.
The signs at the end therefore recover all the chosen changes
except possibly one. As before we can pay $n+1$ for this
ambiguity. In fact here we may pay just two. Any final
squared ratio of modulus at least $n^(-H)/2$ has stayed
within $n^(-2D)$ of an original positive number at least
$n^(-H)/3$, so the real part of its radius ratio after the
last sign change recovers that sign. There is at most one
other label, detectable from the final lift alone.

Consequently a finite initial selection of $N$ regular
equilibria satisfies
$
       N 2^(n-m) <= 4 dot 2^(n-m) n^(3+xi).
$
Here two accounts for the ambiguity and two for the lower
bound on $V$ at the returned lifts. This proves (10) after
the perturbations of page sixteen, keeping both relaxed
margins. The argument gives no corresponding polynomial
estimate with a core of arbitrary size.
