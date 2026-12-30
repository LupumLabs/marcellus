#set document(title: "Sign packets on a surface of transverse root groups")
#set page(paper: "us-letter", margin: (x: 0.82in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.69em, spacing: 0.93em)
#show heading: set text(fill: rgb("#18494a"))
#let gl = link("maxwell-green-levels.typ")[Green level estimate]
#let tr = link("maxwell-majority-transfer.typ")[majority transfer]
#let pr = link("maxwell-projection-disks.typ")[projection disks]
#let rm = link("maxwell-root-mass.typ")[root mass estimate]
#let grad = math.nabla
#let dbar = math.overline(math.partial)
#let intt = math.op("int")

= Sign packets on a surface of root groups

We verify the two surface estimates needed by
the #tr for a Coulomb field. They concern a
group of points in a fiber of an auxiliary
algebraic curve. Along a path on the surface
the group can acquire and lose members. We do
not assume any one point of the curve can be
followed along the path.

+ A scalar upper bound on the number of very
  close roots has to descend in the superharmonic
  direction. We use the #rm on local holomorphic
  representatives and take a corrected minimum.
+ The signs of many square roots have to be tested
  at once on this same surface. We construct one
  smooth approximation to all the squared values.
  The functions need not be holomorphic. We check
  the Green integrals for this approximation and
  give the corresponding change to the #gl.

Both arguments use the #pr. On each disk we can
replace a moving group by one representative.
The disks can be very small. Their number enters
the errors in the proof, but the main area bound
uses only their *overlap*. This distinction allows
an algebraic curve of exponential degree in the
number of sites.

The results are paper estimates. They refer to
the auxiliary objects of the #tr. No condition on
derivatives at actual equilibria enters here.

#pagebreak()
= Common data

Use the strong graph, $A_0,W,B_0,L,H,n,m$, a
frame and the tested transverse pair of the #pr.
Coordinates on a sheet are $z=(y,t)$, with
$y in CC^2$. Write $Z=(z,v_2,...,v_m)$ including
the strong radicals. As in the #tr, we also use
$Y=(y,t)$ to denote a point with its sheet understood.

Take $B>=B_0$ and a cutoff $0<=Gamma<=1$ with
$log Gamma$ plurisubharmonic as there. Use
$U,K,Q,D,J,c$ from that argument, in particular
$
             Q=1+log K, quad D=1000Q.
$
Here $U$ is the cutoff parameter. Denote by $T$
the parameter called $U$ in the #pr, controlling
the small affine perturbation. Choose one model
as there with $T>=A$, where $A$ is a common
enlarged bound for the local data in the two
arguments. Require
$
 A>=U+K+10, quad
 cal(T)={norm(A_0)<=5/2, Gamma>=e^(-U/5)}
$
with $cal(T)$ in the tested region (3) of the
#pr. On $cal(T)$ assume
$
       W>=e^(-B/2), quad abs(G_j)>=Gamma                      quad (1)
$
for every tested weak label $j$. The first
inequality is independent of $j$. Require the
local branch and Lipschitz estimates of page
two of the #tr, increasing $A$ as necessary.
In particular we take $A$ large enough for the
branch bounds on page two of the #pr.

Take $K$ large enough to bound the local degrees,
including the one-variable counts in the #rm.
For the masses $M_s$ use that result with error
$10^(-6)$. We will take the initial precision
$P$ at least $K^C A$, increasing the absolute
constant $C$ as needed.

#pagebreak()
= Surface estimates

Use the scales $P_s=1000^s P$ of the #tr. At each
band and scale use its witness surface $cal(W)$,
compact parts $K_1,K_0$ and domain $Omega$ with
analytic boundary as in (9) there. One can use
$
                      V_s=10^4 A^2 P_s
$
in the buffer of page nine there, increasing the
numerical factor if needed, by the terminal
estimate on page sixteen of the #pr.

*Theorem.* The two analytic inputs (10), (12)
and (13) of the #tr hold. In (13) take
$
   B_1=B+log T, quad p=1/(100 Q), \
   E=C(1+b B_1+frac(1+n L^2/b,p))log(n+2)                  quad (2)
$
for any integer $b>=2$. Here we take
$log P_J<=C_0 B_1$ for a fixed $C_0$, allowing
the constant in (2) to depend on it. Without
this convention add $log P_J$ to $B_1$. The
lists of output packets can be common to all
components and all domains with these data and
the same input packet.

For instance one can take
$b=max(2,ceil(L sqrt(n Q/B_1)))$. Then
$
             E<=C(B_1+L sqrt(n Q B_1))log(n+2) .
$
Indeed $Q<=1+log A<=C B_1$. This use of $Q$
will only be logarithmic in the transverse
degree. The #tr costs another factor $O(Q)$
in the logarithm of the count.

For the proof fix the scale and the band.
Write $P'=P_s$ and use $a$ for the band endpoint
called $b$ there. All estimates below are on
$intt K_0$ or on the indicated closed domain
inside it. Empty domains require no construction.

#pagebreak()
= Choosing a block on each disk

Take the #pr at precision $P'$ with $A_1=A$.
Over the center of each disk $I$ consider the
whole model fiber. Join two points at distance
at most $e^(-7 P')$ in $Z$. Use maximum norm.
Call a connected component of this finite graph
a block. The entire fiber has at most
$
                        e^(C A)<=e^(P'/10)
$
points, also at the exceptional values, by
the degree bound and absence of vertical
components. Each block has diameter at most
$e^(-6.9 P')$.

Take $q in intt K_0$ with $t(q) in I$, and
a witness $Y in W_q$ as on page seven of the
#tr. It has a root within $e^(-8P')$ in $y$
on the same sheet. Over a regular disk follow
that root to the disk center. Over a terminal
disk choose a root there in the matching group
in the rectangle of $Y$. Use its block.

This block is independent of the choices. In
fact any two such witnesses differ by less than
$2 e^(-8P')$ in $y$ on the same local sheet.
Thus the two initial roots differ by at most
$e^(-7.9P')$ in $Z$ by the chart bounds. In
the regular case apply (6) of the #pr to
reach the disk center. In the terminal case
each matching moves a root by at most
$e^(-40P')$ in $Z$. Both comparisons give
a single block.

The assignment is locally constant on the
surface over $I$. Move a witness for a short
time by varying $t$ alone. The strict witness
tests persist. A nearby root can still be used,
by continuity of the local finite family. On
a regular disk follow its branch. On a terminal
disk any new matching gives the same block by
the distance estimate at the center.

#pagebreak()
= Holomorphic representatives

In every used block choose one point once
and for all. For regular $I$ take its branch
$Y_I (t)$ over $2I$. For terminal $I$ keep
its $y$ coordinate and vary $t$, continuing
the same local strong radicals. This last
section exists over $2I$ by proximity to a
witness and the terminal diameter of the disk.
It need not consist of roots of the model.
With the assigned blocks understood we have
$
              norm(Z_I (t)-Z(Y))_infinity <= e^(-6P')          quad (3)
$
for every witness of $q$ over $t in I$.
Indeed for a regular disk (6) of the #pr
keeps the two members of a block within
$e^(-6.8P')$ everywhere. On a terminal disk
the change from varying $t$ alone costs at
most $e^(-40P')$, by its radius and the local
branch bounds. Now use the matching and page
four. All sufficiently close points here use
the same strong branches since different
choices over one point are separated by
$e^(-C H)$ in $Z$ in the region in question.

In particular two different surface points over
one $t in I$ cannot use the same block. Otherwise
their witnesses would be equivalent. Thus the
surface has at most $e^(P'/10)$ points over
each $t$ on the part used here.

All representatives at the assigned points
satisfy
$
         norm(A_0)<=2, quad Gamma>=e^(-U/5), quad W>=e^(-B) .
$
Indeed take a witness in $W_q^0$, which has
$norm(A_0)<=1.5$, $Gamma>=e^(-U/15)$ and (1).
Use (3), the Lipschitz estimates and the
derivative bound on $log W$. In particular
the #rm applies at these representatives.

#pagebreak()
= Descent of the mass

On the part of the surface over $I$ put
$
       S_I=log(c^s M_s (Y_I (t)))-frac(D,U) log Gamma(Y_I (t)).
$
This is continuous and superharmonic. Indeed
$Y_I$ is holomorphic on each piece, the mass is
positive plurisuperharmonic near the tested
points, and the logarithm is increasing and
concave. For every $Y in W_q^0$,
$
                   abs(S_I (q)-S_s (Y)) <= e^(-1.8 P') .      quad (4)
$
Here $S_s$ is (4) of the #tr. Apply (3) of
the #rm in the same $t$ fiber. The witness
mass is at least $0.99$ and (3) above controls
the change in $log Gamma$ by the Lipschitz and
lower bounds. This is why the representative
for a terminal disk has to vary with $t$.

For each base disk $I$ of center $t_I$ and
radius $r_I$ let $zeta_I$ be a rescaled smooth
bump between zero and one, equal to one on
$I/3$ and zero outside $2I/3$. Put
$
            Lambda_I=log(abs(t-t_I)^2+r_I^2) .
$
In $I$ its Laplacian is
$
      frac(4 r_I^2,(abs(t-t_I)^2+r_I^2)^2)>=1/r_I^2 .
$
It is subharmonic everywhere. On this bounded
range of $t$, $abs(Lambda_I)<= (P')^C$ by
the radius bounds. The bumps have derivatives
of order $k=1,2$ bounded by $C r_I^(-k)$.

#pagebreak()
= A corrected minimum

Use once per base disk the common correction
$
   hat(S)=min_(I: t in I) (S_I-e^(-P') zeta_I)
                -C e^(-P') sum_I Lambda_I .                 quad (5)
$
This is a continuous superharmonic function.
Indeed, by the concentric third cover and (4),
a disk with vanishing bump cannot be minimizing.
This excludes a change at the edge of a disk
and reduces (5) locally to a finite minimum.
The correction makes each competing function
superharmonic by page six, with an absolute $C$.
Here and below $t$ is the coordinate on the
surface, so the Laplacian estimates pull back
without any inverse derivative cost.

There are at most $e^(P'/10)$ disks. By (4) and
page six the error compared with $S_s (Y)$
for each $Y in W_q^0$ is less than $e^(-P'/2)$.
This proves input (10), including the boundary.

== Representatives for signs

We use different coordinates for the next part.
On a regular disk use the five-vector
$
            C_I (t)=(1,z_I (t),z_I (t) dot z_I (t)).
$
On a terminal disk use the *constant* five-vector
evaluated at the chosen center point. Thus a
terminal disk will have zero derivative cost for
these representatives. For every assigned point
these vectors differ from the corresponding
vector of a witness by at most $e^(-5.8P')$.
This follows from (3) and $norm(z)<=e^(C L)$.
The constant choice on a terminal disk changes
this estimate by at most $e^(-30P')$.

#pagebreak()
= Overlap derivatives

Suppose $q$ assigns representatives for two
disks $I,H'$ and $t=t(q)$ is in the support
of both bumps. With $r=min(r_I,r_(H'))$,
$
              norm(dot(C)_I (t)-dot(C)_(H') (t)) <= e^(-5P')/r .      quad (6)
$
Dots on the vectors denote derivatives.
For the Cauchy estimate we work on the disk
of radius $r/4$ about $t$ in the base plane.
There need be no witnesses for the chosen
blocks at all points of this disk.

For two regular disks, continue both branches
on the double of the smaller disk using the
full unramified model there. They agree with
the chosen branches on the common small disk
by uniqueness. At $t$ their distance in $Z$
is at most $2e^(-6P')$, so throughout this
small disk it is at most $e^(-5.8P')$ by
(6) of the #pr. Both branches stay bounded
by $e^(C L)$ in $z$ by the oscillation estimate.

For a regular and a terminal disk, take a
witness over $t$ and its transverse rectangle.
The regular representative at $t$ is in its
interior by (3), since the rectangle radii
are at least $e^(-A)$. The branch stays in
it on the small disk because the boundary has
no roots. It stays in one terminal group by
the separated neighborhoods in the proof of
the terminal estimate. Its oscillation is
therefore at most $e^(-40P')$ in $Z$.
The other vector is constant.

These give oscillation bounds for the
differences of the five-vectors and prove
(6) by Cauchy's formula. Two terminal disks
require no estimate.

#pagebreak()
= One smooth list of squared ratios

Normalize the bumps on the base, writing
$psi_I=frac(zeta_I,sum_(I') zeta_(I'))$. Put
$
        C_* = sum_I psi_I C_I, quad
        hat(G)_j=(1,-2 b_j,norm(b_j)^2) dot C_* .            quad (7)
$
These are smooth on $intt K_0$ since the block
choices are locally constant over open disks.
For every witness of (7) in the #tr,
$
            abs(hat(G)_j-G_j (Y)) <= e^(-5.6P') .
$
Consequently (12) there follows by (1).
For a sufficiently large absolute constant
put $L_*=C L$. On our domain
$
           e^(-U)<=abs(hat(G)_j)<=e^(L_*), \
             sharp {j:abs(hat(G)_j)<e^(-L_*)}<=3.           quad (8)
$
Use the four-column estimate on the strong
graph with slack. The sector words of these
functions as in the #gl lie in a polynomial
size list since (7) consists of fixed linear
forms in one complex five-vector. A separate
smoothing of each modulus or argument would
require another proof of this fact.

Choose smooth cutoffs $xi_I$ on the base equal
to one on $2I/3$, supported in $I$, between
zero and one. Write
$
                        R=sum_I xi_I / r_I^2 .
$
All the derivatives below are in the $t$ chart.
By bounded overlap and comparability of radii
at an overlap, the first two derivatives of
$psi_I$ are bounded as for $zeta_I$. The radii
are within a factor two by the construction on
page fourteen of the #pr.

#pagebreak()
= Errors and area

For $G=hat(G)_j$ the following estimates hold,
using ordinary real gradients and the complex
derivative $dbar=frac(partial,partial overline(t))$,
$
     abs(dbar G)^2+abs(Delta G) &<= e^(-4P') R ,             quad (9) \
     norm(grad G)^2 &<= C sum_(I: t in I) norm(dot(C)_I (t))^2
                                        + e^(-4P') R .
$
Indeed the derivatives falling on the partition
sum to zero. One can subtract one common value
in these terms. For the mixed terms in the
Laplacian subtract its derivative as well.
Now use pages seven and eight, holomorphy of
the representatives and bounded overlap.

On $Omega$, integrating with Euclidean area
in $t$ and using its sheets, we have
$
                   integral_Omega R <= C e^(P'/5) .          quad (10)
$
Indeed each base disk costs a constant per
sheet by scaling, and both the fiber and disk
counts are at most $e^(P'/10)$. For the principal
term in (9) constant representatives cost zero.
For a regular disk we use the area on the chosen
model branches. The same point of the curve
is used at most once per disk, by page five.
Throughout this use $norm(A_0)<=2$, $W>=e^(-B)$.
Thus (4) of the #pr and bounded overlap give
$
         sum_j integral_Omega norm(grad hat(G)_j)^2
                                     <= exp(C B_1) .         quad (11)
$
Here the derivative of the five-vector costs
at most $e^(C L)$ times that of $Z$.

If $g$ is the positive Green function from any
interior pole on its component, then
$
            integral g R <= C (P')^C e^(P'/10) .             quad (12)
$
Apply Green's formula to each $Lambda_I$ from
page six, using its oscillation. This estimate
involves no count of sheets.

#pagebreak()
= Energy with a Green weight

We give the details for the use of the #gl
with smooth functions. All integrals with $g$
are on the component of its pole. Write
$
   delta=e^(-L_*), quad x=log abs(G), quad eta=e^(-4P') R .
$
We claim
$
       integral_(abs(G)>=delta/5)
                       g frac(norm(grad G)^2,abs(G)^2)
                                          <= C L_*^2 .       quad (13)
$
Indeed by (9) and the local complex logarithm,
$
   abs(Delta x) &<= C (frac(eta,abs(G))+
                      frac(norm(grad G) sqrt(eta),abs(G)^2)), \
   frac(norm(grad G),abs(G)) &<= C (norm(grad x)
                                  +frac(sqrt(eta),abs(G))) .
$
For the second inequality use
$2 partial_t x=frac(partial_t G,G)+overline(frac(dbar G,G))$.

Take $Phi$ to be $(x+L_*+3)_+^2$ convolved in
the real variable with a nonnegative smooth
probability density supported in $[-1/4,1/4]$.
It satisfies $Phi''=2$ where $abs(G)>=delta/5$
and $abs(Phi')^2<=C L_*^2 Phi''$ for $x<=L_*$,
the latter by Cauchy–Schwarz under the integral.
Where its derivatives can contribute one has
$abs(G)>=e^(-4)delta$. Hence
$
 Delta Phi(x) >= frac(1,2) Phi''(x) norm(grad x)^2
                                    - e^(C L_*) eta .
$
Use the two derivative inequalities and absorb
the mixed term by the square. Apply Green's
formula, (12) and the bound $0<=Phi<=C L_*^2$.
The second derivative inequality for $G$ now
gives (13), paying once more for the negligible
error in (12).

#pagebreak()
= The lifted band penalty

Use the sign cover $v_j^2=hat(G)_j$ of the
closed domain. It is unramified by (8), with
the complex structure from the base. The $v_j$
themselves need only be smooth. With $phi,chi$
as on page six of the #gl set
$
          Z_j^*=phi(e^((L_*)/2)v_j), quad
                   K_* = sum_j abs(Z_j^*-c_j)^2
$
for arbitrary constants $abs(c_j)<=1$. One
has $abs(Delta K_*)<=F$ where
$
 F=C sum_j frac(chi(abs(hat(G)_j)/delta)
           norm(grad hat(G)_j)^2,(abs(hat(G)_j)+delta)^2)
                        + C n eta/delta .
$
Indeed as a local function of a square the
squared difference has first and second real
derivatives bounded by $C/abs(G)$ and
$C/abs(G)^2$. Both vanish for $abs(G)<=delta/4$.
Apply (9) to the first derivative term. This
gives a smooth nonnegative density on the base,
with
$
      integral F <=exp(C B_1), quad
                integral g F<=C n L_*^2 ,                   quad (14)
$
by (10) through (13). These are the two
integral bounds on page six of the #gl.

In particular on any regular Green band use the
same solution of $-Delta P_D=F$ with zero boundary
data. The lifted function $K_*+P_D$ is
superharmonic, just as in (10) there. No
holomorphy of the sign coordinates is used for
this conclusion. One further comparison, at the
pole itself, needs a separate argument.

#pagebreak()
= The upper region at a pole

Take the pole $q_0 in Omega$ and write
$t_0=t(q_0)$. By comparison with the disk
Green function in the coordinate $t$,
$
        abs(t-t_0)<= 6 R_0 exp(-g).
$
Indeed compare $g$ with $log(frac(6R_0,abs(t-t_0)))$.
The poles at $q_0$ cancel since $t$ is a chart
coordinate. The latter function is nonnegative
on the boundary and can only have additional
positive poles.

Choose a regular initial level $S$ between
$2V_s$ and $2V_s+1$. Then the closed region
$g>=S$ stays in the coordinate disk over
$abs(t-t_0)<e^(-V_s)$ from page nine of the
#tr. More explicitly, this region is connected
by the maximum principle, since every component
of $g>S$ has to contain the pole. The section
through $q_0$ in the stated base disk agrees
with each point of this region. Agreement is
both open and closed there by local coordinates
and the Hausdorff property.

The section uses a witness with $y$ fixed.
Estimate (3) and the approximation in (7)
hold also for this witness, since it belongs
to $W_q$ even if no longer to $W_q^0$. Thus
on the whole upper region
$
          abs(hat(G)_j (q)-hat(G)_j (q_0)) <= e^(-3P') .
$
Use the derivative bounds in the original
chart over the disk, then page nine. The squares
stay in small disks avoiding zero by (8).
Every lift through a given sign choice has
directions within $0.01$ radians of its initial
directions. This gives the upper records of
page nine of the #gl, with up to three arbitrary
input exceptions as in the #tr.

#pagebreak()
= The cost of the sign test

Use the proof on pages eight to thirteen of the
#gl with $L_*$, with a sufficiently large multiple
of $B_1$ for its area exponent, and with the
initial height just chosen. We spell out why
this change of height suffices.

Take the same levels $S(1-1/b)^i$ down to the
first below $exp(-C B_1-10)$, with the last
jump to the boundary. Choose $S$ in the stated
interval so all levels used are regular. The
number of jumps is still $O(b B_1)$ because
$log V_s<=C B_1$. The band weights are at most
$2g/b$ before the last jump and the overlap is
bounded. Thus (14) gives the summed penalty
$O(1+n L_*^2/b)$ in (11) there, the last jump
using the first bound in (14). With penalty
budget $C(1+n L_*^2/b)/p$, the base recursion
retains at least $p/2$ on average at level $S$.

Use the same maxima over histories on the
lifted bands, using page twelve for their
subharmonicity and page thirteen at the start.
The sector prediction and the common list
argument use only (7), (8), the jump count
and the penalty budget. The boundary construction
and finite maximum over starts use continuity
and local lifts. Thus the resulting test is
continuous, nonnegative, at most one and
subharmonic inside, with the required boundary
majorant. At all prescribed starts it is at
least $p exp(-C b B_1)$. Its positive set has
the output packets at tolerance $pi/8$ with at
most $exp(E)$ choices, specifying up to three
exceptional labels at an extra polynomial cost
absorbed in (2).

This proves (13) of the #tr and finishes the
two surface estimates. In particular the initial
height can be polynomial in the precision even
when the area exponent is much smaller.
