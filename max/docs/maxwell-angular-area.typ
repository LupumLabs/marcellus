#set document(title: "Angular area and the law at a radial field threshold")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.7pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.94em)
#show heading: set text(fill: rgb("#18494a"))
#let ad = link("maxwell-angular-degree.typ")[angular degree argument]
#let po = link("maxwell-pair-omission.typ")[pair omission argument]
#let pa = link("maxwell-polar-area.typ")[polar area estimate]
#let pv = link("maxwell-packet-curves.typ")[packet count on curves]
#let pw = link("maxwell-pair-windings.typ")[pair winding estimate]
#let ii = math.upright("i")
#let dc = $dif dif^c$
#let EE = math.bb("E")
#let pr = math.op("Pr")
#let card = math.op("card")
#let vol = math.op("vol")
#let calU = math.cal("U")
#let calC = math.cal("C")

= Angular area and the exit signs

For a signed Coulomb count in three dimensions
the #ad gives a necessary condition on the degree
of a curve over a small disk. Here we use harmonic
measure on that curve. We prove a necessary
condition on the distribution of signs, allowing
the degree of a connected component to be very
large.

In brief, suppose exponentially many equilibria
occur. At a linear number of weak sites there are
points on the angular curve where the remaining
radial equation is extremely small. From any such
point one can try to reach a specified field
threshold by Brownian motion while the radius
stays small. The probability of success is at
least inverse polynomial. Mixing the starting
radius over an interval, the successful exits
must have linear entropy in their distance signs.

We use two estimates. The first controls the
ordinary spatial area of the angular curve in
one packet of signs. The second uses a Green
potential with sources at moderate radial field.
A convex function of this potential allows a
test over many different starting points at once.

The proofs are on paper. We retain polynomial
bounds on logarithmic strength ratios and inverse
polynomial site margins. We state the averaging
and the precise exit event below.

#pagebreak()
= The curve and the disk

Use the hypotheses and notation of pages two
to four of the #ad. In particular $N=n+2$,
$L=A log N$, $T=n^beta$, with fixed $A>=1$,
$2/3<beta<1$. Every four distinct site columns
including the option of infinity have least
singular value at least $e^(-L)$. The original
charges have maximum modulus one at label one,
minimum at least $exp(-N^A)$, and can be complex.
Fix the value $v=sum_i q_i/norm(x-p_i)$ of a
real equilibrium and a label $l in W$, so
$-log abs(q_l)>=10T$.

Invert about site one and center at the inverted
site $l$. Use the normalized charges $lambda_j$
and exterior sites $P_j$ there, including the
auxiliary site with original inverted charge
$-v$ if $v!=0$. On the normalized reduced curve
$calC$ use
$
  Y=(X,tau), quad X dot X=s tau^2, \
  G'_j=(s+norm(P_j)^2)tau-2P_j dot X=w_j^2!=0, \
  w_m=1, quad r^2=s tau, quad
  Z=sum_j frac(lambda_j P_j,w_j^3), quad F=X times Z=0 .       quad (1)
$
Here $m$ is a maximum exterior label, and $j$
runs over exterior labels. Work over a disk
$
               abs(s)<S, quad S_l<=S<=e^(-T/2),
       quad S_l=frac(8e^(1-T),norm(p_l-p_1)^2).               quad (2)
$
The curve is proper and finite over even a
slightly larger disk by pages five to seven
there. We take all components. A packet specifies
one half-plane for each $w_j$ with the open or
half-open convention there. A partition into
words uses two complementary half-open choices
per label. The root $r$ is free.

#pagebreak()
= Radial equation and depths

On (1) for $s!=0$ put $Z=alpha X$,
$
       A_0=sum_j frac(lambda_j,w_j^3), quad
       R=lambda_l+r^3 (A_0-tau alpha).
$
By (8) of the #ad, $R$ extends holomorphically
with $R=lambda_l!=0$ above zero. We have
$abs(R-lambda_l)<=e^(C L) abs(s)$, and
$abs(log abs(lambda_l))<=N^C$. Put
$
   M=e^(N^(C_0)), quad k=log frac(M,abs(R)),
   quad J=exp(n^(2/3) log^2 N), quad B=J^3 .
$
Choose $C_0$ fixed sufficiently large for $k>=1$.
Then for another fixed $C_1$ sufficiently large,
$
           k<=B/2 quad "if" quad abs(s)<=e^(-N^(C_1)).       quad (3)
$
We use $k=+infinity$ at its isolated poles, the
zeros of $R$.

Monitor two depths
$
      d_tau=-log abs(tau), quad d_*=-log abs(G'_*) .
$
Even for $v=0$ we use the linear form $G'_*$ of
the omitted site here, without a root in (1).
In the notation there $P_*=-a_l$. Put $d=max(d_tau,d_*)$.
Use $+infinity$ at zeros. The two depths are
superharmonic with geometric lower bound $-C L$
where the corresponding functions are not
identically zero. The estimates follow from
(6) there.

Write
$
                   E=exp(C n^(2/3) log^4 N)
$
with increasing constants, as there. All constants
may depend on the fixed parameters.

#pagebreak()
= Area and probability statements

Use $dif^c=ii(overline(partial)-partial)/(2pi)$.
Define the area form on the normalization
$
                sigma=dc (norm(Y)^2+abs(s/S)^2).
$
*Area theorem.* On any packet,
$
        integral_(abs(s)<S, d<=J^2, abs(s)>=e^(-J^2))
                           sigma <= E .                      quad (4)
$
In particular there is no factor exponential in
$J$. The lower cutoff for $abs(s)$ in (4) can
be much smaller than in (3).

Write $I=[1/(8e),1/8]$. Start Brownian motion
in any smooth conformal metric on $calC$ at $Q$
with
$
           abs(s)/S_l in I, quad d<=C_2 J, quad k>B          quad (5)
$
for any fixed $C_2$. Stop upon first reaching
one of
$
     k=B, quad abs(s)=S/2, quad d=J^2/10 .                     quad (6)
$
Call the first event a success, including ties.
Write $eta_(calU)(Q)$ for the probability of success
with the endpoint in any prescribed finite list
$calU$ of packets.

*Probability theorem.* Success has probability
at least $c(1+log(S/S_l))/N^(C_3)$ for a fixed
$C_3$. For each list there exists a measurable
majorant $m_(calU)(t)>=0$ on $I$ with
$
  k(Q) eta_(calU)(Q)^2 <= m_(calU)(t), quad
              t=abs(s(Q))/S_l, \
          integral_I m_(calU)(t) dif t <= E card(calU).      quad (7)
$
Use $0 dot infinity=0$ and allow any finite
truncation of $k$ on the left. Thus one majorant works
for *all* the starting points at each modulus.

#pagebreak()
= Scope and consequences

The estimate (7) excludes exits at the radial
boundary $abs(s)=S/2$ with $k>B$. One may cross any smaller
radius before success. Reaching the depth wall
in (6) has probability at most $C/J$ from (5)
by optional stopping. Thus if that wall is
also accepted, the bound for the probability
at finite $k$ is $sqrt(frac(m_(calU)(t),k(Q)))+C/J$. This additive
error can be larger than an exponentially small
packet probability.

Suppose for $t$ in a measurable part of $I$ of
length at least $c>0$ we can start with
$
                        k(Q)>=P/E>B .
$
Sample $t$ uniformly on that part, with any
measurable choice among these starts. The law
of the exit packet conditioned on success satisfies
$
       pr["word in" calU space bar.v space "success"]
                  <=sqrt(frac(E card(calU),P))               quad (8)
$
for any list of words. The same bound holds if
we first condition on success separately at each
$t$, then mix. Indeed apply (7), Cauchy and the
polynomial success bound. Consequently the Shannon
entropy of either mixture is at least
$
                          log(P/E)-2 .
$
For if $p$ is the mass of the sampled word, the
chance of $-log p<=u$ is at most
$sqrt(E e^u/P)$ by (8). Integrate to $log(P/E)$
when positive. These are claims about mixtures.
They do not assert a lower bound at each start.

We give the application to many equilibria at
the end. In particular the required large values
of $k$ will follow from motions at the *original*
charges. The auxiliary charge has no lower bound.

#pagebreak()
= Area in bounded graph coordinates

We prove (4). Its term from $s/S$ follows by
the area formula and the packet count of the
#ad, using (2) and the small radius range of
pages twelve to twenty there. For the spatial
term we adapt the #pa. Work without the root
$r$ for now. Restoring it costs at most two.
In the threefold defined by the sphere, the roots
and $w_m=1$ with $s!=0$, the bounded range
of interest has
$
       norm(Y)<=e^(C L), quad abs(s)<=e^(-T/2),
                 quad abs(G'_j)>=e^(-2J^2) .
$
This holds on the specified part of the curve by
(6) of the #ad and the polynomial depths except
at the auxiliary. Fix balls in $(Y,s)$ covering
this part, of radii $e^(-C L)$ with constants
as follows.

By the geometry on pages five and six there,
at most two $G'_j$ need to be set aside at a
center. On the fourfold balls, all other forms
vary by at most a hundredth of their central
moduli and have geometric inverse bounds. We
keep $m$ among the ordinary labels since
$G'_m=1$. Take the radii small enough to stay
in the small radius range on page twelve there.
At most $e^(C L)$ balls suffice by packing.
All such uses of a geometric bound mean $e^(C L)$.

Fix ordinary roots on the enlarged ball, using
half-planes containing the small variations.
For a given packet at most $N^C$ ordinary choices
are required. Indeed the choice relative to
reference roots is decided by bounded degree
semialgebraic tests in $Y,s$, using one root
per test, as on page fifteen of the #pa. The
sign condition bound in fixed dimension applies
also to points on the rays.

#pagebreak()
= The extra coordinates

Use $D_0=4J^2$. For the at most two labels set
aside use $w_j$ itself and the extra coordinate
$z_j=e^(-D_0)/w_j$. Include $z_s=e^(-D_0)/s$.
Write $xi$ for the resulting coordinates including
$Y,s$. The graph in the ball is smooth of complex
dimension three and bounded algebraic degree.
Indeed use the polynomial relations for these
coordinates, with $G'_m=1$ and the sphere equation.
At $s!=0$ the projective quadric for fixed $s$
is smooth and the section is transverse by
homogeneity. The extra coordinates force the
required nonvanishing. All remaining ordinary
roots are analytic functions as above.

On the desired range the $z$ coordinates are
at most one in modulus, and the $w_j$ geometrically
bounded. Use fixed enlargements in these variables
and in the balls of page six. Smooth cutoffs
between the ranges have compact support on the
graph with first two ambient derivatives at
most $e^(C L)$. On the enlarged sets
$
        abs(s)>=e^(-2D_0), quad min_j abs(G'_j)>=e^(-3D_0),
                  quad norm(F)<=e^(C D_0).                  quad (9)
$
On bounded ranges of the additional variables
the maps back to the root graph have bounded
derivatives for each fixed array. In the other
direction derivatives may cost $e^(C D_0)$.
We only use that latter cost inside a logarithm.

Take a generic complex unit row $a$ on the three
entries of $F$. On $V={a F=0}$ the part off
$F=0$ is smooth with nonvanishing defining
differential by the incidence argument and Sard's
theorem. The base $F=0$ has dimension one, so
the hypersurface has pure dimension two throughout.

#pagebreak()
= A tail on the scalar hypersurface

On the smooth part of $V$ in one such enlarged
chart the induced four-volume satisfies
$
                   vol_4 (V inter B_r)<=N^C r^4              quad (10)
$
for any ambient ball. As on page eight of the
#pa, project onto two complex coordinates of $xi$.
At every regular preimage on the smooth part off
the base, the fiber in the threefold is a smooth
curve locally and the scalar row has a simple zero
on it. On the projective normalizations of the
algebraic fiber curves the degrees, genera and
degrees of single radicands are bounded by
absolute constants, by the graph equations and
generic plane projection. The ordinary roots stay
in one packet. Thus the #pv gives $N^C$ regular
preimages since the coefficient poles and degree
sums cost $O(N)$ after restoring rational factors.
Use the area formula and sum over coordinate pairs.
The base has zero four-volume.

We claim
$
        integral_V abs(log norm(F)) dif vol_4<= E             quad (11)
$
in this chart. We will use closeness to an algebraic curve,
allowing exponential degree.

For $norm(F)<=e^(-P)$, $P>=E$, a point of
$V$ in the enlarged chart lies within $e^(-P/E)$
of the curve $F=0$ in the $xi$ coordinates.
Here and below the varying constants can use
a larger threshold for $P$ than the one in a
denominator. To check this assertion use (11)
of the #ad with the following change of scales.
We have (9) instead of its lower bounds on the
squared radius and the radicands.

#pagebreak()
= Closeness with the new cutoffs

Use $H=C J^2$ in the chart construction on
page twelve there. This suffices since $norm(Y)$
is geometrically bounded with inverse on our
charts and
$norm(X)>=abs(s)^(1/2) abs(tau)$. Use the box
argument there with $a=C H$ in its scale notation.
For auxiliary depth at most $J^8$, or no auxiliary
site, the boundary precision $C E a$ is still at
most an enlarged $E$. For larger depth omit the
auxiliary in choosing the box. The boundary test
depth $J^3$ still suffices since
$E_0<=J^(1/10)$ there and $a<=C J^2$.
The comparison error is now $e^(-J^8+C J^2)$,
still negligible. The same degree and product
argument therefore works. The $e^(C D_0)$ factors
for restoring the extra coordinates are absorbed
since $P/E$ may be required larger than $C D_0$
at this step. This proves the claimed closeness.

All the relevant exact curves in the ambient
coordinates $xi$ are contained in algebraic
curves of total degree at most $N^C 2^n$.
Indeed adjoin all root quadrics before the linear
projection that forgets ordinary roots. As on
page seven there, clear two independent field
entries per chart, of degrees $O(N)$, and use
the degree inequality of Bézout. Keep components
through the open set in question, where $s$
is small and nonzero and all radicands nonzero.
There the fibers over $s$ are finite, so these
components have dimension one. The extra coordinate
equations cost only an absolute factor in degree.
The linear projection has finite fibers on the
open set and does not increase degree after
taking closures.

#pagebreak()
= Paying only for the logarithm of degree

In a geometrically bounded ball these curves have
area at most $e^(C n)$ by projection to the
coordinate axes. Set $r=e^(-P/E)$ with the
constant in the closeness estimate. At most
$e^(C n) r^(-2)$ balls of radius $3r$ suffice
to cover the $r$-neighborhood on our charts,
by taking disjoint balls centered on the curves
and using area monotonicity. One may enlarge
the ambient ball by two for this argument.
Together with (10) we obtain
$
     vol_4 (V inter {norm(F)<=e^(-P)})
                     <= exp(C n-2P/E)
$
for sufficiently large $P>=E$, adjusting constants.
For smaller $P$, or up to a further $C n E$ if
needed, use the total volume from (10). Integrate
the tail and use (9) for the positive logarithm.
This proves (11).

Choose a second row $b$ so that on each enlarged
chart with fixed ordinary roots
$
            integral_V abs(log abs(b F)) dif vol_4<=E .      quad (12)
$
Indeed at each point with $F!=0$ the expectation
of $norm(F)/abs(b F)$ for a uniform complex unit
row is bounded absolutely. Use Jensen and Fubini
with normalized volume on $V$ in any chart of
positive volume. The average of the logarithm of
that ratio therefore has an exponential tail.
There are at most $e^(C n)$ charts even with
all ordinary signs. A union bound costs $O(n)$
in the averages, proving (12) as on page thirteen
of the #pa. In particular no open part of $V$
in the chart has $b F$ identically zero.

#pagebreak()
= Slices through the base curve

We detail the slicing since $V$ can be singular
all along the curve we want. Take one coordinate
$xi_j$ and almost every complex value $z_0$.
The slice $xi_j=z_0$ on $V$ is smooth off the
base by Sard. It meets the reduced base in a
discrete set, transversely on its smooth part,
and misses its singularities. These assertions
follow by discarding exceptional values for the
coordinate on the base curves, including constant
values. Likewise discard values giving a curve
in the slice on which $b F$ vanishes identically.
Indeed its zero set on $V$ has dimension one by
(12) and purity, and only countably many such
components occur. Use charts slightly larger
than the cutoff supports.

At a point of the sliced base there is at least
one branch of the slice through that point, by
dimension. On the normalization of the reduced
slice, $dc log abs(b F)$ counts zeros with
positive multiplicity, so that each such point
costs at least one. Test with a smooth nonnegative
ambient cutoff equal to one on the smaller box.
Its pulled back Hessian is bounded in absolute
value by $e^(C L)$ times induced area, even at
a ramification point by holomorphic pullback.
Integration by parts therefore bounds the count
in the smaller box by
$
                e^(C L) integral_"slice" abs(log abs(b F)) dif A
$
on the enlarged one. Integrate in $z_0$.
The coarea Jacobian of a coordinate on the smooth
part of $V$ is at most one, and the isolated
points on a slice have zero area. Thus (12)
bounds the integral by $E$. Summing in $j$
and using the area formula on the reduced base
curve bounds its area in $xi$. This controls
the $Y$ term of (4) after summing over the charts
meeting the packet and restoring $r$.

#pagebreak()
= The probability of reaching the field level

Return to the normalized curve with $r$.
The coordinate $s$ is holomorphic and nonconstant
on each component. Brownian motion projects to
planar Brownian motion up to time change, by the
equal quadratic variations and zero cross variation
of harmonic conjugates. Use a slightly larger
regular disk if necessary for stopping. Exit is
almost surely finite by compactness up to a smooth
boundary, and individual points are polar.
All comparisons also follow from harmonic measure
and the Dirichlet problem.

From (5) the probability of reaching
$abs(s)=e^(-N^(C_1))$ before $abs(s)=S/2$ is
$
                 frac(log(S/(2 abs(s(Q)))),log(S/2)+N^(C_1))
$
by the harmonic logarithm. The quotient is at
least $c(1+log(S/S_l))/N^(C_1)$ by (5).
On the inner circle (3) holds. Meanwhile
$d_tau+C L$ and $d_*+C L$ are nonnegative
superharmonic functions on this component for a
large fixed $C$, even when the latter site has
been omitted. Neither monitored function vanishes
identically since (5) holds at the start. The
chance to reach $d=J^2/10$ before the outer
stop is at most $C/J$ by optional stopping of
each depth. One can first truncate the nonnegative
superharmonic functions from above. This proves
the success lower bound.

The same argument rules out a large loss from
the depth cutoff under conditioning on success,
at the cost of a polynomial factor. We next
estimate the probability for *selected* packets.
The term $k(Q)$ in (7) can greatly exceed all
the logarithmic depths appearing in this step.

#pagebreak()
= An area source after the stop

Choose $S'$ between $9S/10$ and $S$ avoiding all
critical moduli there. Work on all components
over $abs(s)<S'$ with zero boundary Green kernel,
using the normalization $-dc$ for the positive
Green potential. Boundaries are smooth and
compactness holds over the closed disk.

Enlarge the list $calU$ by a factor $N^C$ so
that the following source works. At an endpoint
in that list, meaning the original list, use (6)
of the #ad to set aside the at most two radicands
below a sufficiently small geometric threshold.
Under motion with
$
    norm(Y-Y("end"))^2+abs((s-s("end"))/S)^2<=delta^2 ,
                  quad delta=e^(-C_4 L),                     quad (13)
$
every other root stays within $1/50$ in angle
of its value by continuity. Here $C_4$ is large
enough for all these labels. Allow arbitrary signs
at the two exceptions, including the choices of
labels. Subdivide the initial half-planes into
sectors and use their polynomial list as on
page fourteen there. Thus throughout (13) on a
path from that endpoint, we stay in the enlarged
list $calU'$.

Let $h$ be the Green potential of the measure
$
  mu=bold(1)_Omega sigma, \
  Omega={k<=4 B, d<=J^2, e^(-J^2)<=abs(s)<=3 S/4}
                      inter union.big calU' .                 quad (14)
$
Use the empty list if necessary. This measure has
bounded density for each fixed set of data and
is compactly supported in the interior.
By (4)
$
                integral k dif mu <=E card(calU).            quad (15)
$
In particular we need the area bound only away
from extremely small $s$.

#pagebreak()
= A uniform lower bound after success

At an endpoint of success in the original list,
$h>=c delta^2$. To see this use Brownian motion
from that endpoint to the boundary of (13),
meaning the first time the squared distance on
the left reaches $delta^2$. It reaches this
level before leaving the larger disk since the
endpoint has $abs(s)<=S/2$ and (13) controls
$s/S$. Put $A_t$ equal to the sum of the quadratic
variations of the real and imaginary parts of
$(Y,s/S)$ up to time $t$. The potential $h$ is
an absolute positive constant times the expected
integral of $bold(1)_Omega dif A_t$ until exit
from the larger disk. This follows from the
Green representation for occupation time, since
$dc$ of the squared norm has density proportional
to the sum of the squared gradients in a conformal
chart. The identity holds for bounded measurable
densities by integration of the Green kernel.

For $0<a<=delta^2/20$ stop at the first of
$A_t=a$ or this distance boundary. The probability
of reaching the boundary first, including ties,
is at most $a/delta^2$ by the martingale square
identity for the coordinate increments. At the
stop, by nonnegative superharmonicity,
$
             pr[k>4 B]<=1/4, quad pr[d>J^2]<=1/4 .
$
For the second inequality use the sum of the
two shifted depths with the initial bound
$2(J^2/10+C L)$. Also
$pr[abs(s)<e^(-J^2)]<=C N^(C_1)/J^2$ by stopping
$log(S/abs(s))$, since (3) gives the lower bound
for the initial radius. All these tests may be
truncated first.

#pagebreak()
= Testing the remaining radial logarithm

Thus at each such clock time we have probability
at least $1/3$ of being in $Omega$ and reaching
that clock value before the distance boundary.
Integrate over $a$ and use the change of variable
for the continuous increasing clock. This proves
the lower bound at an endpoint. By the strong
Markov property,
$
              h(Q)>=c delta^2 eta_(calU)(Q)                  quad (16)
$
at every start. The argument uses the curve after
the stop as well as before. Although the field
may continue to change, the small ball keeps the
ordinary signs controlled.

For a smooth subharmonic $phi$ on the unit disk
with $-1<=phi<=0$ put $pi_0=s/S$, $w=phi compose pi_0$
and
$
                      H=frac(h^2,2-w+h).
$
The map $(a,b) mapsto a^2/b$ is convex on $b>0$,
as seen by completing a square in its second
differential. Thus the composition here is convex
in $(h,w)$. Its $h$ derivative is
$1-(2-w)^2/(2-w+h)^2$ between zero and one, and
its $w$ derivative is $h^2/(2-w+h)^2$. Hence
$
                dc H>=frac(h^2,(3+h)^2) dc w - mu .          quad (17)
$
Both $H$ and its first derivatives vanish at the
outer boundary since $h$ vanishes there. Using
$dc k<=0$ and (15) gives
$
            integral k frac(h^2,(3+h)^2) dc w
                                    <= E card(calU).         quad (18)
$
We include details of this comparison to allow
a singular $k$ and a Borel source.

#pagebreak()
= Transferring the derivatives

First take a smooth nonnegative approximation to
the density in (14) on the fixed compact bordered
surface. Use compact support in $k<5 B$, convergence
in $L^1$ and a common upper bound for the fixed
problem. This is possible by local convolution
since the closure of the support is in that open
set. The potentials converge uniformly, by the
local integrability of the logarithmic Green
kernel with uniformly small integral over small
disks and boundedness away from them. These facts
also follow by the local logarithmic formula and
compactness, with sources in a fixed interior set.

For smooth sources (17) is the ordinary Hessian
inequality. Integrate it against $min(k,b)$
for a positive constant $b$. This truncated
function is nonnegative and superharmonic.
Transfer the derivatives on $H$ to the truncation.
The result is nonpositive. One can use smooth
concave nondecreasing truncations constant near
the poles and converging to this minimum, since
$k$ is smooth away from the poles. There is no
boundary term by the two vanishing conditions,
and $k$ extends as a superharmonic logarithm
across the chosen boundary. Pass to the original
source using uniform convergence of potentials
and $L^1$ convergence of the densities. Finally
let $b$ increase to infinity. This proves (18).

The measured term in (18) has the benefit of
both the large $k$ at the launches and the square
of a probability. There is no sum over the
degrees of the components on the right. That
would be costly if, for example, one used an
unweighted product of the radial field over a
whole angular fiber.

#pagebreak()
= A test on each modulus

Write $a=S_l/S$. For each $t in I$ choose
measurably a point $z(t)$ with $abs(z(t))=a t$.
For $0<epsilon<1/4$ take
$
 phi_(epsilon)(z)=frac(c,1+log(1/a))
     integral_I log frac(sqrt(abs(z-z(t))^2+epsilon^2),2)
                         dif t .
$
These are smooth subharmonic functions on the unit
disk with values between $-1$ and zero for an
absolute $c>0$. Indeed
$abs(z-z(t))>=a abs(abs(z)/a-t)$ and the negative
logarithmic singularity is integrable uniformly
over its position on an interval. Their Hessian
measures converge locally to the image of
$c dif t/(1+log(1/a))$ under $z(t)$ by the
logarithmic pole formula or its smooth kernel.

First use a finite truncation $k_b=min(k,b)$.
The sum over the fibers of $pi_0$ of
$
                    k_b frac(h^2,(3+h)^2)
$
counting multiplicity is continuous near the
test circles, by properness and local power
coordinates. Apply (18) with $phi_epsilon$ and
use the area formula. Passing to the limit yields
$
 integral_I sum_(Q:pi_(0)(Q)=z(t))
        k_(b)(Q) frac(h(Q)^2,(3+h(Q))^2) dif t
                                <= E card(calU) .             quad (19)
$
For this step use a compact cutoff in the base
equal to one near all these circles. The factor
$1+log(1/a)<=1+T+C L$ has been absorbed into $E$.
All estimates allow arbitrarily many components
of the finite covering.

#pagebreak()
= The majorant and the physical application

We can maximize the fiber sum in (19) on each
circle. For example first use finite grids of
angles with mesh tending to zero, selecting a
maximizer and breaking ties by the first index.
Pass to the limit by continuity and Fatou.
Multiply that maximum by $C delta^(-4)$ and
then take the increasing limit in $b$. This
is a measurable majorant as in (7), by (16)
and $0<=eta_(calU)<=1$. The integral bound
there follows from (19) and monotone convergence.
This proves the probability theorem.

== Many real equilibria

Let the number of real equilibria be at least
$exp(epsilon n)$ for fixed $epsilon>0$. There is
a $gamma>0$ depending only on $epsilon,A,beta$
such that all but at most $exp(epsilon n/2)$
of them have the following property.

At their physical value $v$, for at least
$gamma n$ distinct $l in W$, one can make the
starts for (8) with
$
                         P>=exp(gamma n).
$
Use any $S$ as in (2). In fact the moduli $t$
available have complement of length $o(1)$
in $I$, uniformly. The starts may be obtained
by the angular projection of the #ad. Thus (8)
gives Shannon entropy at least $gamma n-o(n)$
for the successful exit mixture. For any common
list of $exp(o(n))$ words the probability in (8)
is at most $exp(-gamma n/2+o(n))$.

We explain both the selection and a further link
to the original field. The purpose of the link
is to specify which small-field information is
available along the paths before (6).

#pagebreak()
= Obtaining the starts

Use Theorem 2 of the #po with $b=floor(2 gamma n)$
and a regular level $P$ between $e^(gamma n)$ and
$e^(gamma n)+1$. Choose $gamma$ sufficiently small
by the binomial estimate there. Its (10) leaves
at most $exp(epsilon n/2)$ starts without the
required $b^2$ edges. As on page twenty-seven
of the #ad, except for at most one endpoint
label per start, the incident labels admit the
motions of (14) there through depths $[T-1,T]$.
Indeed their stopping probabilities allow imposing
the small change in potential throughout. This
gives at least $gamma n$ different labels for
all sufficiently large $n$.

Use the original inversion variables
$
 b_i=p_i-p_1, quad rho_i=norm(b_i), quad u=z dot z, \
 v_i^2=G_i=1-2 b_i dot z+rho_i^2 u, quad v_1=1, \
 U=sum_i q_i/v_i, quad
 H=sum_i frac(q_i (z-u b_i,z times b_i),v_i^3).
$
On these motions $norm(H)<=2e^(-P)$,
$abs(u U^2-v^2)<=e^(-P/2)$.
The squared radius $s=G_l/rho_l^2$ covers the
required moduli. By pages twenty-four and
twenty-five there, the part with $abs(u)<e^(-J)$
has image in $t=abs(s)/S_l$ covered by intervals
of total length $o(1)$. Use the other part.

Pages twenty-two and twenty-three there produce
an angular lift $Q$ at each remaining modulus
with $abs(R)<=e^(-P/E)$, hence $k>=P/E$.
We check the other launch bounds explicitly.

#pagebreak()
= The scales at the launches

Before exact angular projection write
$delta_i=v_i/rho_i$ for $i!=1$ and
choose $delta_*^2=u$ with
$abs(delta_* U-v)<=e^(-P/4)$. The data used are
$
 tau=1/delta_m^2, quad X=tau(z-a_l), quad
 w_j=delta_j/delta_m, quad r=delta_l/delta_m .
$
The auxiliary form equals $tau u$ even if it
is omitted. Here $abs(tau)>=e^(-C L)$ since
$norm(z)<=e^(C L)$ and the inverted sites have
geometric bounds, while
$abs(G'_*)>=e^(-J-C L)$. The ordinary distance
roots have modulus at least $e^(-N^C)$ before
scaling by $1/delta_m$. The projection changes
these coordinates by at most $e^(-P/E)$ with
an enlarged $E$, including the change of the
signed $r$. Thus (5) holds with a fixed $C_2$.

If $t$ is being sampled, the projected points
can be selected measurably. For instance work
with one compact path for this label, restricting
to its closed set of times at the indicated
depths with $abs(u)>=e^(-J)$. The available
moduli are a compact set. Use the first time
in each fiber, a Borel choice since the image
of any closed initial interval under the
restricted map is compact. Choose the initial
sign of $delta_*$ by minimizing the error with
a fixed tie rule. For the angular projection
use a Borel enumeration of the finite fibers
over this closed annulus and choose the first
point satisfying the estimates. Such enumerations
follow from local inverse branches away from
the finite branch values and a countable cover.
Brownian stopping probabilities in (6) are
measurable by the continuous path construction.

#pagebreak()
= Returning to the original variables

At the projected launch and up to (6) use the
inverse substitutions
$
 z=a_l+X/tau, quad delta_m=tau^(-1/2), \
 delta_j=delta_m w_j, quad delta_l=delta_m r,
          quad v_i=rho_i delta_i quad (i!=1).
$
Choose the launch sign of $delta_m$ close to
the one on the preceding page. Continue on
the double cover for this root, which preserves
the projected Brownian law. If $v=0$, use a
further double cover for $delta_*^2=u$ if needed.
All these roots exist locally through the stop
since the monitored functions are nonzero.
Substitution gives the original distance equations
and $delta_*^2=u=frac(G'_*,tau)$. The bounds throughout
the stopped motion include
$
 abs(s)>=e^(-N^(C_1)), quad
 norm(z)+abs(u)^(-1)+abs(delta_m)+abs(delta_m)^(-1)
                                      <=e^(C J^2).
$
Use (3), (6) and the compact range (6) of the
#ad, with $N^(C_1)<=J$ for large $n$.

Write
$
             Psi=U-q_1-v/delta_*, quad
             H'=-frac(nabla_z Psi,abs(c_m)).
$
Here $c_m$ is the exterior charge before dividing
by the maximum modulus, as on page three of
that argument. This is (16) there as a function
of the moving point. By (17) there, on our
exact angular curve
$
                delta_m H'=frac(R,r^3) X .
$
Since $abs(r)^2=abs(s tau)$ and $k>=B$,
$norm(H')<=exp(-B+C J^2)$ up to (6). The
unscaled constants $log M$ and $abs(log abs(c_m))$
are at most $N^C$, absorbed here.

#pagebreak()
= The field during motion

At the launch $abs(Psi+q_1)<=e^(-P/E)$, with
an enlarged $E$. Indeed before projection this
follows by dividing the bound for $delta_* U-v$
by $delta_*$, of modulus at least $e^(-J/2)$.
The changes on the preceding page at launch
cost at most $e^(C J)$ times the projection
error, by the denominator bounds there.

Along the stopped motion
$
                   dif Psi=-abs(c_m) H' dot dif z .
$
The expected total quadratic variations of the
coordinates of $z$ are at most $e^(C J^2)$ by
their boundedness and the martingale square
identity. By the displayed formula the expected
quadratic variation of $Psi$ is at most
$exp(-2 B+C J^2)$. The maximal inequality gives,
except for probability $e^(-B/2)$, throughout
the motion
$
                         abs(Psi+q_1)<=e^(-B/2).
$
These estimates can first be applied with compact
localization and passed to the stop. All the
initial errors are negligible here since
$P>=exp(gamma n)$.

Write $H=(H_1,H_2)$. By page twenty-two of the
#ad and the definitions,
$
  H_1-2 z times H_2 = u nabla_z Psi+(Psi+q_1) z ,
       quad z times H_1=-u H_2 .
$
Thus the first left side is
$(2 z z^top/u-I_3)H_1$, and this matrix is an
involution. Its norm is at most $e^(C J^2)$.
Consequently $norm(H)<=e^(-B/3)$ throughout the
same good event. In particular the compact range
(4) of the #pa applies in the original variables. The depth
$-log abs(G_l)$ stays at least $T/2-C L$ by (2)
and $G_l=rho_l^2 s$.

#pagebreak()
= An exit criterion on the original graph

For the projected launches from page nineteen
one may therefore require the original small
field bound $norm(H)<=e^(-B/3)$ throughout (6),
losing at most $e^(-B/2)$ in the unconditional
success probability. In particular success with
this requirement still has inverse polynomial
probability.

For any common list of packets of the original
$v_i$, the probability bound (8) holds for the
recovered exits as well, with an enlarged $E$.
Indeed the angular endpoints corresponding to
one such packet need only $N^C$ angular packets.
Use sectors of width at most $pi/8$ on the
original packet. Their possible lists number
at most $N^C$ by the ray tests on $G_i$, which
are affine in $(z,u)$. Record also the phase
of $delta_m$ in sectors of the same width.
Since $w_j=v_j/(rho_j delta_m)$ at ordinary
exterior labels, the resulting ranges fit in
one half-plane per label. Allow any auxiliary
sign and direction with a bounded number of
choices. Apply (7) and use the same polynomial
lower bound for conditioning. The entropy argument
on page five applies to these original words.

Thus a way to preclude exponential counts would
be to show that a common list of $exp(o(n))$
packets captures conditional probability at
least $exp(-o(n))$ on a positive fraction of
the available moduli, for at least one of the
indicated centers and the selected motions.
Here the small field and one deep label persist.
The #pw also needs a second deep label during
its application. Our area and probability bounds
do not ensure that condition, or bound the
number of returns to it. They give no corresponding
estimate for an exit through the outer radius
while the radial equation is still extremely small.
