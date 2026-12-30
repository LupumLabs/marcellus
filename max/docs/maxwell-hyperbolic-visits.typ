#set document(title: "Deep visits and the critical points of a Green function")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 14pt, lang: "en")
#set par(leading: 0.68em, spacing: 0.90em)
#show heading: set text(fill: rgb("#18494a"))
#let de = link("maxwell-disk-exchange.typ")[disk construction]
#let fx = link("maxwell-flat-exchange.typ")[flat example]
#let pa = link("maxwell-polar-area.typ")[polar area theorem]
#let gc = link("maxwell-green-charts.typ")[Green domains]
#let ee = link("maxwell-exit-exceptions.typ")[sweeping estimate]
#let gl = link("maxwell-green-levels.typ")[Green levels]
#let uni = link("https://people.math.harvard.edu/~lurie/937notes/937Lecture34.pdf")[uniformization theorem]
#let DD = math.bb("D")
#let EE = math.bb("E")
#let RR = math.bb("R")
#let ii = math.upright("i")
#let Re = math.op("Re")
#let osc = math.op("osc")
#let grad = math.nabla
#let card = math.op("card")
#let difA = $dif A$

= Distinct visits to small distances

On a single disk one can spread almost
all the signs of the Coulomb distance
ratios, even at small field. What degree
does this need?

*Result.* Under the polynomial size bounds
of the #de, if the chance of each packet
of signs at exit is exponentially small,
the degree of the disk is at least
$
                 exp(c n log log log n) .
$
This holds also for rational disks and the
#fx. There is no lower bound required on
the smallest distance.

On a general surface the same argument
uses a weighted count of critical points of
the Green function. We obtain a necessary
lower bound for this count on the actual
polar curve through the physical zeros.

The main observation concerns disks of
growing hyperbolic radius. Of $n$ squared
distance ratios, at most fifteen can make
even *separate* visits to sufficiently small
modulus there. This is a paper proof.

#pagebreak()
= A list of holomorphic functions

Let $U$ be the interior of a compact
connected bordered Riemann surface with
nonempty analytic boundary. Take $n$
holomorphic functions $f_i$ with prescribed
roots $v_i^2=f_i$, all holomorphic and
nonvanishing on the closed surface. Write
$
 L=log n, quad R=1/2 log log L .
$
Use large $n$ and fixed $A>=1$ and integers
$d,b>=1$. Assume
$
 dim_CC "span"{f_i}<=d, quad abs(f_i)<=n^A, \
                card{i:abs(f_i)<n^(-A)}<=b                  quad (1)
$
everywhere. For $Q in U$ use harmonic
measure from $Q$ at exit. A packet chooses
an open half-plane through zero for each
$v_i$.

Let $g$ be the positive Green function on
$U$ with pole $Q$, normalized by $-log abs(z)$
in a centered chart. Put
$
 cal(E)=2+sum_i integral_U norm(grad f_i)^2 difA, \
 T=(4A+20)L, quad
 cal(C)_Q=sum_c m_c min(T,g(c)) .                         quad (2)
$
Take any smooth conformal metric for
Dirichlet energies. Sum over interior
critical points of $g$ with the orders
$m_c$ of the zeros of its complex
differential. This list is finite by
analytic continuation and the nonzero
normal derivative at the boundary.

#pagebreak()
= The bounds

*Theorem.* Run Brownian motion from $Q$ to
exit and let $N$ count the distinct labels
that ever reach $abs(f_i)<=n^(-A-4)$, including
at the two endpoints. Then
$
 EE N<=C lr((1+frac(L+log cal(E)+cal(C)_Q,R))) .      quad (3)
$
Constants in the theorem can depend on
$A,b,d$. If for some fixed $epsilon>0$
every packet has probability at most
$e^(-epsilon n)$, then
$
            log cal(E)+cal(C)_Q>=c_epsilon n R .     quad (4)
$
In particular if the left side is $o(n R)$,
a list of $exp(o(n))$ packets captures
probability $1-o(1)$. When the roots start
positive there is a common list, using the
same functions and any such starts under a
common bound.

On the disk the Green function has no
critical points. If the $f_i$ are rational
of degree at most $D$, change of area gives
$
              cal(E)<=2+2pi n^(2A+1) D .
$
For distance ratios on a polynomial or
rational disk in three dimensions, $D$ can
be taken at most a constant times the maximum
coordinate degree. The $f_i$ are linear in
a common list of five functions. The result
on page one follows.

#pagebreak()
= A disk in the universal cover

We prove the local assertion directly on
$DD$ with its curvature $-1$ metric. Use
only (1) and the absence of zeros on $DD$.
Write
$
      B_s={z: abs(z)<=r_s}, quad r_s=tanh(s/2).
$
This is the closed disk of hyperbolic
radius $s$ about zero.

*Lemma.* For all large $n$ at most $d b$
distinct indices have
$
                     min_(B_R) abs(f_i)<=n^(-A-4).             quad (5)
$
The threshold on $n$ depends just on
$A,d,b$. Thus any change of center works.

Discard the indices with $abs(f_i)<n^(-A)$
throughout $B_R$. If their number is $q$,
at most $b-q$ other labels can be below
$n^(-A)$ at one point of that disk.
Among the remaining indices satisfying
(5) choose a maximal subset for which
$
             osc_(B_R) log abs(f_i/f_j)>=L                   quad (6)
$
for all distinct pairs. Assign each other
remaining index satisfying (5) to a chosen
one for which the oscillation is less
than $L$. Include each chosen index in
its own group.

#pagebreak()
= Oscillations and a relation

In a group all pair oscillations are
less than $2L$. Take a member with largest
modulus at zero. At its visit in (5)
every member has modulus at most
$n^(-A-2)$. Thus each group has size at
most $b-q$. It remains to show that at
most $d$ indices can be chosen.

Suppose we have $d+1$. On $B_(R+2)$ they
satisfy
$
                  abs(log abs(f_i))<=C L e^(2R) .            quad (7)
$
Indeed $A L-log abs(f_i)$ is nonnegative
harmonic and at most $2 A L$ somewhere
in $B_R$. The Harnack factor between two
points is at most the exponential of their
hyperbolic distance, by the disk formula.

Take a nontrivial complex linear relation
$
                         sum_i a_i f_i=0
$
on these indices, dropping terms with zero
coefficient. At each point the largest
term in modulus is at most $d$ times the
second largest. Thus on a fraction at
least $1/binom(d+1,2)$ of any small Euclidean
disk about zero there is a *fixed* pair
with
$
                  abs(h)<=log d, quad
 h=log abs(frac(a_i f_i,a_j f_j)) .                           quad (8)
$
We choose the disk next.

#pagebreak()
= Propagating a bound from positive area

Use radius $a<1/20$ depending just on $d$.
The harmonic function $h$ in (8) satisfies
$
                    abs(h)<=B=C L e^(2R)
$
on $B_(R+2)$, by (7) and one point of (8).
For sufficiently small fixed $a$ we have
$
         max_(abs(z)<=a) abs(h)<=C B^(1-theta)                quad (9)
$
for some fixed $theta>0$. Here are details.

On the small disk truncate the harmonic
expansion at degree $k>=1$. By Fourier
coefficients on radius $1/2$ the uniform
error is at most $C B(2a)^k$. From any
point $z$ of the small disk some ray meets
the good set in (8) in length at least
$c_d a$, by integrating in polar coordinates
up to radius $2a$.

On that ray choose $k+1$ good points at
mutual distances at least $c_d a/(4k)$
by successive deletion of intervals. The
polynomial restricted to the ray has
degree at most $k$. Lagrange interpolation
at $z$ costs at most
$
        sum_(j=0)^k frac((8k/c_d)^k,j! (k-j)!)<=C_1^k ,
$
ordering by distance on the ray. Use
$C_1>=2$. Thus the bound for $h$ at $z$
is $C C_1^k (1+B(2a)^k)$. Take
$2a C_1<=1/2$ and
$k=floor(log B/(2 log C_1))$ to get (9).

#pagebreak()
= The growing disk

Use the holomorphic derivative
$H=h_x-ii h_y$ in Euclidean coordinates.
By (9) on $abs(z)<=a/2$ we have
$abs(H)<=C B^(1-theta)$. On $B_(R+1)$ the
bound is $C B e^R$ since the gap to
radius $r_(R+2)$ is at least $c e^(-R)$.

At radius $r_R$ the three circles inequality
gives the inner log bound weight
$
              frac(log(r_(R+1)/r_R),log(2r_(R+1)/a))
                            >=c e^(-R) .
$
Hence on $B_R$
$
  abs(H)<=C L exp(3R-c' e^(-R) log L)=o(L) .                 quad (10)
$
Here $e^R=sqrt(log L)$. A zero derivative
causes no problem. Since the Euclidean
diameter is at most two, (10) contradicts
(6). This proves the lemma, using
$q+d(b-q)<=d b$.

No lower bound on determinants of the
rows was used. Even the shift by
$log abs(a_i/a_j)$ could be estimated
after selecting a single pair.

#pagebreak()
= Area above a Green level

Equip $U$ with its complete conformal
metric of curvature $-1$, written
$rho abs(dif z)$. Indeed by the #uni its
universal cover is the disk. The existence
of a nonconstant bounded harmonic function
rules out the other cases. We use the
disk metric $2 abs(dif z)/(1-abs(z)^2)$
on the cover.

For $t>0$ put
$
 alpha(t)=frac(1,2pi) integral_(g>t) rho^2 dif x dif y,
 quad K(t)=sum_(g(c)>t) m_c .
$
We claim
$
              alpha(t)<=K(t/2)+C(1+1/t) .                    quad (11)
$
We include a proof to keep the weights at
small critical values explicit.

For regular $t$ let $nu_t$ be harmonic
measure from $Q$ on $g=t$, with density
$abs(grad g)/(2pi)$ against arc length, by
Green's formula. Write
$
   v=log frac(rho,abs(grad g)), quad Y(t)=nu_t (v) .
$
Here the gradient and arc length use the
Euclidean chart, giving intrinsic formulas.
On the cover there is a holomorphic map
to the disk with modulus $e^(-g)$. Use a
harmonic conjugate off the lifts of the
pole. Periods are multiples of $2pi$ and
each lift gives a simple zero. Schwarz-Pick
then gives $abs(grad g)<=rho sinh g$, so
$
                     Y(t)>=-log sinh t .                    quad (12)
$

#pagebreak()
= The area differential inequalities

We have almost everywhere
$
      Y'(t)=K(t)-1-alpha(t), quad
                   -alpha'(t)>=e^(2Y(t)) .                  quad (13)
$
Both functions are locally absolutely
continuous on $0<t<infinity$.

Indeed on regular intervals $Y'(t)$ is
minus the outward flux of $grad v$ from
$g>t$, divided by $2pi$. This follows in
the coordinates $g$ and a conjugate, where
$nu_t$ is length in the conjugate divided
by $2pi$. In Euclidean charts
$
 Delta v=rho^2+2pi delta_Q-2pi sum_c m_c delta_c
$
as densities, using curvature $-1$ and
the divisor of the differential of $g$.
The flux formula gives the first identity.
At a critical value the integrals defining
$Y$ are continuous. In a coordinate with
$g=g(c)+Re(z^(m_c+1))$ use $w=z^(m_c+1)$.
The singular part of $v$ is a constant
multiple of $log abs(w)$, with uniformly
integrable restrictions to parallel lines.
The rest is continuous on each lifted
piece. A partition of unity gives the
assertion. The derivative is bounded on
compact intervals away from zero, piecewise
across finitely many critical values.

Coarea gives absolute continuity for
$alpha$ since the critical set has zero
area. It also gives
$-alpha'(t)=nu_t (e^(2v))$, proving (13).

#pagebreak()
= Bounding the area

For $0<=s<=t/2$ put
$
        Z(s)=alpha(t-s)-K(t/2), quad V(s)=Y(t-s).
$
We have $V'>=Z$ and $Z'>=e^(2V)$ almost
everywhere. Suppose
$
                        Z(0)>40(1+1/t).
$
At $s_0=t/4$ we have by (12)
$
        V_0=V(s_0)>=-log sinh t+10(t+1).
$
In particular $(pi/2)e^(-V_0)<t/4$, since
$sinh t<=t e^t$.

For $0<=u<=t/4$ integration twice yields
$
 V(s_0+u)>=V_0+integral_0^u (u-r)e^(2V(s_0+r)) dif r .
$
Thus $V(s_0+u)$ dominates the solution
with equality up to its first blowup,
$
                 V_0-log cos(e^(V_0) u) .
$
For instance iterate from the constant
$V_0$ on any shorter closed interval. The
iterates increase, are bounded above by
both functions and tend to the equality
solution by integration and uniqueness.
Blowup before $t/4$ contradicts continuity
of $V$. This proves (11).

Only critical values above half the level
entered the estimate. In particular
arbitrarily small heights can be discarded
when stopping short of the boundary.

#pagebreak()
= Stopping near the boundary

Use Brownian motion with generator one
half the Laplacian in the complete metric.
For harmonic measure and the full exit
path one may equivalently use a smooth
metric on the closed surface, by time
change. Choose a regular level
$
      frac(n^(-6A-30),2cal(E))<s<frac(n^(-6A-30),cal(E)) .
$
Stop first at $g=s$ at time $tau$. The
expected time up to $tau$ in $g<=2T$ is
at most
$
 frac(1,pi) integral_(s<g<=2T) (g-s) rho^2 dif x dif y
      <=2 integral_s^(2T) alpha(t) dif t \
      <= C (L+log cal(E)+cal(C)_Q) .                          quad (14)
$
The occupation formula follows from
Green's formula on $g>s$ with Green
function $g-s$, or by solving the Poisson
equation for the expected integral. The
last inequality uses (11), integrating
each critical point only up to twice
its height. The pole contributes no time
singularity on this region.

After $tau$ we can ignore all visits but
$O(1)$ in expectation. In fact
$
 sum_i EE abs(f_i ("exit")-f_i (tau))^2
                             <=C s cal(E) .                  quad (15)
$
Use the difference of second moments by
the martingale property. Green's formula
gives the energy with weight
$min(g,s)/pi$ by subtracting the formula
at the stop from that at exit.

#pagebreak()
= Counting disks along the path

By the maximal inequality after $tau$ the
chance that any $f_i$ changes by at least
$n^(-A)/2$ from its stopped value is
$O(n^(2A)s cal(E))$. Off that event at
most $b$ labels can visit (5) afterward.
On the event count all $n$.

Before $tau$ no $f_i$ can visit (5) in
$g>=T$ except possibly the $b$ labels
small at $Q$. Indeed
$
             abs(f_i-f_i (Q))<=2n^A e^(-g)
$
by the maximum principle applied to the
logarithm plus $g$.

Run episodes starting on the first hit
of $T$, ending on reaching $s$ or $2T$.
In the latter case wait for return to
$T$ and repeat. We may take $T,2T$ regular
by increasing $T$ by at most one, changing
(14) only by a constant factor. The chance
to reach $2T$ in each episode is
$(T-s)/(2T-s)<1/2$ by optional stopping of
$g$. Thus the expected number of episodes
is at most two. The sum of their expected
durations is bounded by (14).

Lift each episode to the disk. Break it
into steps from the current point to
hyperbolic distance $R$ from that point,
stopping also at the end of the episode.
This uses displacement on the cover even
if the disk projects with self-overlap.

#pagebreak()
= The number of steps

In the disk with the start of one step
as origin, write $r$ for hyperbolic distance
to the origin. The smooth radial function
$
                 p(r)=4 log cosh(r/2)
$
has Laplacian two since the radial operator
is $partial_r^2+coth(r)partial_r$. Thus at
the end of the step the expected value
of $p$ equals its expected duration. Use
the stopped martingale, first with a
bounded time cutoff. The lifted Brownian
motion has the disk generator by local
isometry.

Each completed displacement pays
$p(R)>=c R$ for large $n$. Summing by the
strong Markov property and (14) bounds
the expected number of such displacements
by
$
                 C frac(L+log cal(E)+cal(C)_Q,R) .
$
At most one extra step per episode is
needed. The lemma bounds the number of
distinct visits in each step by $d b$,
including the final partial step. Together
with the two end estimates this proves
(3). We never charge repeated winding
at a very small modulus separately.

We turn to packet probability. Even a
single surviving extremely small modulus
at exit could spoil a bound using the
whole cyclic product without stopping.

#pagebreak()
= Individual edge stops

Rotate each root by a constant phase to
make its initial value positive. This
rotates the squared functions by constant
phases and preserves rank. We keep the
same notation. Discard initially all
$abs(f_i (Q))<n^(-A)$. Use a cyclic order
on the remaining labels as on pages
twenty-five and twenty-six of the #de.
At any point each real threshold test
on the modulus, real part or imaginary
part changes at most $O(n^(1-gamma))$
times in that order. Here $gamma>0$
depends only on $d$.

For each directed edge $(i,j)$ use
$
                       W_(i j)=frac(1+v_i/v_j,2).
$
The sum of their log moduli at $Q$ is
nonnegative by the arithmetic-geometric
mean inequality and telescoping.
Stop *each edge separately* at the first
visit in (5) by either end, or at exit.
Write $Z_(i j)$ for $log abs(W_(i j))$
at its own stop. Then
$
                     sum_(i,j) EE Z_(i j)>=0 .                quad (16)
$
Indeed apply optional sampling to the
subharmonic log modulus truncated from
below and then decrease the truncation
level to minus infinity. There is an
upper bound $C L$ up to this stop, even
for an edge stopped on a visit.

#pagebreak()
= Remaining edges

At most $2N$ edges stop on visits. On all
remaining edges use the exit values. Put
$a=gamma/4$. Apart from $O(n^(1-2a))$
edges among these, we have
$
                     abs(f_i/f_j-1)<=C n^(-a) .              quad (17)
$
Indeed group the moduli of $f_j$ by dyadic
bands $[r,2r]$ from $n^(-A-4)$ to $n^A$.
Use thresholds spaced by $r n^(-a)$
in both real coordinates, covering at
least $[-3r,3r]$. If the edge crosses
none of these thresholds then (17)
holds. Counting changes for
$O(n^a L)$ thresholds proves the claim.

On the good edges $v_i/v_j$ is within
$C' n^(-a)$ of one or minus one by
factoring the difference of squares.
Let $B_-$ count those near minus one.
They give $Z_(i j)<=-a L/2$ for large
$n$. Those near one cost $O(n^(-a))$
each. All other edges cost $O(L)$ each.
Thus (16) gives
$
                    EE B_-<=C (n^(1-a)+EE N) .               quad (18)
$
The expected sum of the shortest angular
distances of successive roots at exit
has the same bound. Indeed a stopped
edge costs at most $pi$ in that sum,
regardless of its later behavior.

#pagebreak()
= Reading the exits

With probability at least one half the
sum of angles is at most
$
               J=C lr((n^(1-a)+frac(L+log cal(E)+cal(C)_Q,R)))   quad (19)
$
by (3), (18) and Markov's inequality. A
linear traversal of the cycle then splits
into at most $1+4J/pi$ successive intervals
with internal variation at most $pi/4$.
Make cuts greedily, charging each to the
preceding interval including the outgoing
edge.

For each interval choose one of eight
directions within $pi/8$ of its first
root. The open half-plane centered at that
direction contains all the roots in the
interval. Give the initially discarded
labels individual directions. Undo the
initial rotations to get a list of at most
$
                  8^b sum_(j<=1+4J/pi) binom(n,j) 8^j
$
packets, using an integer part in the
sum. If the initial roots are positive,
one may take the union over the possible
initial deletions for all such $Q$, at a
factor $O(n^b)$. All other choices of the
order can be fixed once per deletion.

For sufficiently small fixed $c_epsilon$
the failure of (4) gives a list of size
less than $e^(epsilon n/2)$ by the binomial
estimate. This proves (4). When $J=o(n)$
replace $J$ by $sqrt(n J)$ to get the
stated high probability result.

#pagebreak()
= Application to the polar curve

Take $n$ distinct sites in the real unit
ball in three dimensions, with nonzero
charges $0<abs(q_i)<=abs(q_1)=1$. The least
singular value of any four different
columns from
$
                  (1,p_i,norm(p_i)^2), quad (0,0,1)
$
is at least $n^(-A_0)$ for fixed $A_0$,
using the zero middle block at infinity.
Use the #pa, with
$
 b_i=p_i-p_1, quad u=z dot z, \
 G_i=1-2 b_i dot z+norm(b_i)^2 u=v_i^2 , \
 H=sum_i frac(q_i,v_i^3)(z-u b_i,z times b_i)
$
in complex inversion coordinates. Take
$Omega={norm(H)<r}$ on the normalized curve
of the two rows there, with $1<r<2$ regular.
Take one mark for each real equilibrium,
as in the #gc, so that every $v_i$ starts
positive there.

For any marked component $U$ take $f_i=G_i$.
Then (1) holds with $d=5,b=3$ and fixed
$A$ by the norm and four-column bounds.
The rank bound uses $(1,z,u)$. Also
$
                          log cal(E)=O(n) .                  quad (20)
$
Indeed cover the choices of directions
by at most $4^n$ packets. Apply (1) in
the #pa on each and sum. The same bounds
hold on any smooth subdomain.

#pagebreak()
= A necessary amount of branching

Fix $epsilon>0$. At all but $exp(epsilon n)$
marks $Q$ we must have
$
                         cal(C)_Q>=c_epsilon n R .           quad (21)
$
Use (2) on their respective components.
In fact choose the constant sufficiently
small. By (19), (20) those failing (21)
each send at least half the exit mass
into a common list of fewer than
$exp(epsilon n/2)$ packets. The rows on
$(1,z,u)$ are the same in all components,
so the orders on page fourteen are common. The sum of
harmonic measures of all marks on each
packet is polynomial by the #pa. This
proves the assertion, including for
singular physical zeros.

For example it suffices for a subexponential
count that each marked component have
$
               2 "genus" + "boundary count" -1
                              =o(n R/L) .
$
Indeed this expression counts critical
points with multiplicity, by doubling
across the boundary. The Green differential
reflects to a meromorphic differential
with two simple poles on the double. Its
zeros come in pairs and it has none on
the boundary. The degree of its divisor
gives the formula. Now use the cap $T$
in (2).

The weighted condition can allow many
more critical points close to the boundary.

#pagebreak()
= Complex launches

Let $g_*$ be the sum of the Green functions
in $Omega$ from the marks, zero on components
without marks. Take regular $F>=0$ and use
$U$ a component of ${g_*>F}$, with $Omega$
itself as the region when $F=0$. Take
$g_* (Q)>=F'$ with
$
                       frac(F'-F,1+F)>=e^(epsilon n).
$
The Green function in (2) is still the
single-pole function in $U$ from $Q$.

Then (21) holds also at these complex
launches, outside balls in $z$ of sum of
radii at most
$
                         exp(-exp(epsilon n/4)).
$
Indeed by the #ee any packet there has
probability at most $e^(-epsilon n/2)$.
Apply (4) and (20), decreasing the constant
in (21) if needed. No common rotation of
roots is required here.

The #gl use energy on an auxiliary
surface without charging critical points,
at a cost that can be linear or larger
when the log energy has order $n$. Here
we allow that log energy, charging instead
for the critical points of the surface
on which the functions are given. We do
not have an upper bound of the required
size on the actual polar components.
