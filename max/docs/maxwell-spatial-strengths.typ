#set document(title: "Arbitrary fixed strengths for one spatial Coulomb probe")
#set page(paper: "us-letter", margin: (x: 0.83in, y: 0.72in), numbering: "1")
#set text(size: 13.45pt, lang: "en")
#set par(leading: 0.7em, spacing: 0.9em)
#show heading: set text(fill: rgb("#18494a"))
#let wp = link("maxwell-weak-probe.typ")[weak charge probe]
#let wc = link("maxwell-weak-collars.typ")[angular sign test]
#let wr = link("maxwell-uniform-radii.typ")[radius estimate]
#let cw = link("maxwell-critical-windings.typ")[stationary value argument]
#let rp = link("maxwell-robust-probe.typ")[robust count]
#let ii = math.upright("i")
#let Re = math.op("Re")
#let dist = math.op("dist")
#let dc = $dif dif^c$
#let grad = math.nabla
#let poly = math.op("poly")

= One spatial probe with arbitrary fixed strengths

Put a variable charge at zero in real three-space.
Take $n$ fixed sites of norm at most two with arbitrary
real strengths of modulus at most one. Assume inverse
polynomial gaps, triangle double areas and volumes
of tetrahedra formed by the probe and three fixed
sites. For gaps and triangles include the probe
as an available site.

Sample the charge uniformly on an interval in
$[-1,1]$ of length $exp(-H)$ with $H$ polynomial
in $n$. We obtain the expected count
$
                       exp(O(n^(5/6) log^5 n))
$
of *all* distinct equilibria off the sites. There
is no lower bound on any nonzero strength. We
also obtain a tail bound robust to changes in
the entire array and give a more general geometry
condition below.

The #wp can give a smaller exponent with some
control of the weakest charge. We replace the
angular estimate used there by a version of the
#wc. This requires changing its dependence on
the radius margins. The main difficulty is to
retain the sign information when a level surface
is close to a pole where one distance vanishes
to second order.

These are paper estimates. One charge is still
sampled. In particular we do not control the
count before that sampling, even if the interval
is centered at a given charge.

#pagebreak()
= Parameters and theorem

Take $n>=1$, $N=n+2$, $L>=log N$. Use sites
$p_0=0,p_1,...,p_n$ of norm at most two, with all
gaps at least $e^(-L)$ and strengths $abs(q_i)<=1$
for $1<=i<=n$. Use the list of active fixed sites
with $q_i!=0$ for the remaining hypotheses.

+ Triangle double areas are at least $e^(-L)$, also
  allowing zero as a vertex.
+ For each active triple with circumcenter $c$,
  circumradius $R_0$ and real unit normal $v$,
  put $z=c plus.minus ii R_0 v$. Require
  $
                   dist(z dot z,[0,infinity))>=e^(-L).        quad (1)
  $
  Use both signs and the bilinear dot product.

Use
$
                A(J)=N^(5/6) L^2 log N log^2 (N+J)
                                quad (J>=L).
$
Sample $t$ as on page one, now for any $H>=0$.
Take $u>=0$, $B=L+H+u$.

*Theorem.* Except with probability at most $e^(-u)$,
simultaneously for all new real data with
$
 abs(q'_0-t)&<=exp(-C(A(B)+B)), \
 max_(0<=i<=n) norm(p'_i-p_i)+max_(1<=i<=n) abs(q'_i-q_i)
                                    &<=exp(-exp(C A(B))),
$
the number of distinct real zeros off the new sites of
$
                   sum_(i=0)^n q'_i frac(x-p'_i,norm(x-p'_i)^3)
$
is finite and at most $exp(C A(B))$. Before the
changes its expectation is at most $exp(C A(L+H))$.
The constants $C$ are absolute and may increase.

#pagebreak()
= The angular estimate we need

As in the #wp the volume hypothesis on page one
gives (1) by the imaginary parts. Thus page two
implies the example, with $L=O(log N)$. In fact
the bound there is subexponential whenever
$
           L sqrt(log N) log(N+L+H+u)=o(n^(1/12)).
$

We prove the projection lemma on page four of
the #wp with
$
                        E=exp(C A(H_0))                      quad (2)
$
using $A$ of the present paper. For that purpose
retain only the active sites, suppose this list is
nonempty and normalize their strengths to maximum
modulus one at a site $m$. We continue to use $N$
as an upper size bound.

Write $J_0>=L$, $H_0>=J_0$, and first take a real
squared radius $s$ with
$
   e^(-J_0)<=s<=1, quad abs(s-norm(p_i)^2)>=e^(-H_0)
                                          quad (i " active").
$
Use
$
             J=L+H_0, quad M=N+J .
$
Keep the two scales apart. We will allow chart
radii down to $e^(-poly(M))$ in the local analytic
constructions. Here $poly(M)$ denotes changing
polynomial bounds with absolute exponents. But
a factor of $e^(C J)$ in a count or in the *number*
of successive steps could destroy the conclusion.
A bounded quantity in estimates concerning only
the larger geometric scale will mean a quantity
of size at most $e^(C L)$.

The following pages give the required changes
in the proof of the #wc. We retain its equation
numbers when referring to that argument.

#pagebreak()
= A separated part of the sphere

Use the notation of the #wc,
$
  Y=(X,tau), quad X dot X=s tau^2, \
  G_j=(s+norm(p_j)^2) tau-2p_j dot X, quad
       C_j=X times p_j, quad w_j^2=G_j!=0, quad w_m=1, \
  F=sum_j frac(q_j C_j,w_j^3), quad d_j=-log abs(G_j).
$
Use Hermitian norms. The estimates on this page
hold under
$
                       sqrt(norm(Y)) norm(F)<=5 .            quad (3)
$
The same discussion will apply with any subarray
containing $m$, using its field. As on page three
of the #wc, $e^(-C L)<=norm(Y)<=e^(C J)$.

On unit representatives no three $abs(G_j)$ can
be below $e^(-C L)$ together. For two such forms
the corresponding $C_j$ have least singular value
at least $e^(-C L)$. Use page four of the #wr for
ordinary $s$ and page five of the #wp for
$s<e^(-C_1 L)$, with $C_1$ large. In particular
there is an absolute $C_2$ such that when
$norm(Y)>e^(C_2 L)$ all forms other than $G_m$
at the unit representative have modulus at least
$e^(-C L)$. Indeed (3) bounds the norm of the sum
in that representative. A second small form
would bound $norm(Y)^(3/2)$ by inversion on the
two columns. This works also with an omitted
second site, using coefficient zero.

For small $s$ page five of the #wp bounds $norm(Y)$
unconditionally under (3) by $e^(C_2 L)$ after
increasing $C_2$. For ordinary $s$ we next show
that a much larger norm forces all signs into a
region where they can be followed directly.

#pagebreak()
= Near the marked site

Suppose $s>=e^(-C_1 L)$ and put $l=1/norm(Y)$,
$Y'=l Y$. For $l<=e^(-C_3 L)$, $C_3$ sufficiently
large after page four, (3) and $abs(q_m)=1$ give
$
                    norm(C_m (Y'))<=e^(C L) l^(3/2).
$
Indeed the remaining terms are bounded there.
Take axes with $p_m=r_m e_3$, $r_m=norm(p_m)$.
Writing $Y'=(X',tau')$, we have $abs(tau')>=e^(-C L)$.
This follows from the small transverse components,
$G_m (Y')=l$ and normalization. Thus $x=X'/tau'$
satisfies
$
 norm(x-(x dot e_3)e_3)<=e^(C L)l^(3/2), \
 x dot e_3=frac(s+r_m^2,2r_m)+O(e^(C L) l).
$
The sphere equation and the positive real part
of the last component give
$
           x dot e_3=sqrt(s)+O(e^(C L) l^3).
$
Writing $Q_j (x)=(x-p_j) dot (x-p_j)$, we obtain
$
        l/tau'=Q_m (x)=(sqrt(s)-r_m)^2+O(e^(C L) l^3).
$
Consequently, with $d=(sqrt(s)-r_m)^2$,
$
              e^(-C_4 L) l<=d<=e^(C_4 L) l .                quad (4)
$
The constants in these estimates may be fixed
before $C_3$. By the site gaps $Q_j (sqrt(s)e_3)$
for $j!=m$ are positive and at least $e^(-C L)$.
All $G_j=Q_j (x)/Q_m (x)$, $j!=m$, are within
relative error $1/1000$ of
$Q_j (sqrt(s)e_3)/d$ by increasing $C_3$.

#pagebreak()
= Two pieces of the small field region

Choose a number $T$ with $log T$ one of two fixed
large multiples of $L$ so that (3) implies
$
                        norm(Y)<T/100
                  quad "or" quad norm(Y)>100 T .             quad (5)
$
Indeed in the ordinary radius range use (4).
Both candidate intervals $[T/100,100T]$ can
be taken beyond $e^(C_3 L)$ and with log spacing
greater than $2 C_4 L+20$. Thus at most one is
possible for our value of $d$. For small $s$ use
page four directly.

Keep this $T$ for all subarrays containing $m$.
We call the first part of (5) the inner piece.
On it all $abs(G_j)$ are bounded and at most
two are below $e^(-C L)$, including omitted forms.

Recall the regularized logarithm
$
       f=frac(1,2) log lr((
          norm(Y)(norm(F)^2+e^(-2P) sum_j abs(w_j)^(-2)))) .
$
On $f<=1$ condition (3) holds. As in the #wc,
for any specified packet we want a continuous
nonnegative plurisubharmonic test on $f< -T_0$,
at least one on starts in the packet with
$d_j<=100 J$ for every $j$. The precision $T_0$,
supremum and number of packets covering its
positive set must be at most (2).

On the second piece of (5) take the function one
on components meeting the packet, zero on the
rest. This works since all roots are within
small relative error of fixed choices along each
component by page five. Components meeting the
packet together require only $N^C$ packets by
the initial sector subdivision on page fourteen
of the #wc. There is no interface between the
pieces within $f< -T_0$.

#pagebreak()
= The inner piece

Here are the details of the parameter changes in
the #wc. Take
$
      B_0=N^(2/3) L^2 log M, quad
      k=C_5 (sqrt(N)+log^8 N) L .
$
We have $k<=C B_0$ since $log^8 N<=C N^(2/3)$.
Use the sparse intervals in (10) there with
$M=N+J$ as in the present paper. This gives the
visible list $I$, the retained list $S_0$ and
the omitted list $U_0$, with
$
 m in I subset.eq S_0, quad
           sharp (S_0 without I)<=C N^(2/3), \
 M^c<=R, quad log R<= C_c N^(1/3) log M<=C_c B_0 .
$
Here $c$ is any sufficiently large *fixed* power
and $R$ is the depth scale in that construction.

Keep the single variable estimates on its pages
five to fourteen with full $J$. Indeed our data
satisfy the hypotheses there with $H=H_0$.
This includes transverse valence $k_0=N^C$,
analytic chart estimates with log costs $poly(M)$
at polynomial depths, and confinement on a deep
pole at depth $a_0=poly(M)$. The intermediate
cover by $exp(C(N+J))$ disks in that confinement
argument only enters a diameter bound. The
packet cost in its conclusion is $N^C$.

In the visible region (11) there replace the
upper bound on $norm(Y)$ by $4 T$. Use slightly
larger regions with upper bound $8T$ in the disk
and smoothing arguments. Both retained and visible
fields satisfy (3) throughout by its (12) with
slack. In the size $A_0$ on page twenty-three
there take $norm(Y)/T$ as the last entry. Thus
$A_0<=3$ still implies the required compact
inclusion, and actual inner points of its (18)
still have $A_0<=1/100$ by (5).

#pagebreak()
= The visible packet test

Use the winding argument for analytic disk chains
on pages seventeen and eighteen there with depth
$k$ of page seven here. In place of the exit proof
in the #cw use pages five to fourteen of the #wr
for ordinary radii, and pages six and seven of
the #wp for small radii. All pencil estimates
now cost only $e^(C L)$, on the passages where
used. In the tubes for visible labels the visible
field satisfies (3). In particular the lower
bound on $norm(X)$ for the potential estimate
is available, including on small spheres.

For precision recall that the visible strengths
are at least $e^(-W)$, $R<=W<=2R$. The tolerance
$exp(-W-R/(8N))$ in the #wc is at most
$e^(-2k)$ times the smallest visible strength.
Thus the same critical value comparison applies.
For failure probability $M^(-C_6)$ with any
fixed $C_6$, the packet cost is at most
$
                         exp(C L^2 log N log M).
$
Indeed the passage count and the sum of the
integer records on page fourteen of the #wr
cost $O(log M)$ with constants depending on
$C_6$. The stopped projections used there are
time changes of Brownian motions also on the
finite disk chains. Within a passage use the
same projection across joins as on page eighteen
of the #wc. Its martingale bounds hold after
restarting at passage times. The estimate is
independent of the length of the chain.

This cost is at most $exp(C B_0)$. In (14) of
the #wc use $X_0=N^(2/3) L+k$, since on the
inner piece only two depths can exceed $C L$
and none is below $-C L$. Thus the support of
the cyclic test after the two slope corrections
also has packet cost at most $exp(C B_0)$.

#pagebreak()
= The surface of transverse roots

The rest of the visible construction on pages
nineteen to twenty-three of the #wc uses its
original $J$ for the analytic charts, smoothing
and penalty. The visible test has supremum
$poly(M)$, independent of the larger omitted
pole cutoff $a_1$, and its Lipschitz log cost
is $poly(M) R$. The larger cutoff itself is
$poly(M)$.

Use its pages twenty-four to thirty to construct
the surface of transverse roots and the domains
$Omega$ on it. In particular the transverse
mass comparisons use charts at the full $J$,
with polynomial log costs. The priority bands
number $O(log M)$. Every scale $P'$ used there
and the final depth $T_0$ satisfy
$
                R<=P'<=T_0<=poly(M) R, quad
                 log T_0<=C B_0 .
$
These follow from its page twenty-six, since the
number of scales is $O(log N)$ and the ratio
fixed. The power $c$ on page seven here can
still be taken last.

For clarity, (20) of the #wc, the bound
$exp(C B_0)$ on the area of $Y$ for selected
branches of the retained model, uses only
the following inputs.

+ There are at most $exp(C B_0)$ retained
  packets by the visible test and the bound
  on $S_0 without I$.
+ Almost every fiber of each coordinate projection
  costs at most $N^C$ per packet by the packet
  count on a plane section.
+ The coordinate ranges are bounded by $4T$
  since $A_0<=3$.

This avoids a factor $e^(C J)$ in the area.
The disk subdivision and representatives on
its pages thirty-one to thirty-five still use
full $J$ for the chart and degree estimates.

#pagebreak()
= A smaller Green function correction

There is a further occurrence of $e^(C J)$ in
(30) of the #wc. It enters the ratio of first to
last Green levels, so its logarithm could cost $J$
in the number of jumps. We prove instead
$
           g_x<=-log dist_"ch" (t,t(x))+C J .                quad (6)
$
Here $g_x$ is the ordinary positive Green function
on $Omega$ with pole $x$, and $t$ is the holomorphic
local coordinate with values on the projective line.

Recall the smoothed representative $Y_*$ on that
surface, a real partition of unity applied to
holomorphic representatives $Y_D$. On each disk
of this partition, including terminal disks, the
column line of the matrix
$
      Phi(Y_D)=mat(sqrt(s) tau+X_3,X_1+ii X_2;
                     X_1-ii X_2,sqrt(s) tau-X_3)
$
is precisely $t$. Thus $Phi(Y_*)$ has the same
column line, since $Phi$ is linear and $G_m (Y_*)=1$.
Take Frobenius norms. Then
$
           e^(-C J)<=norm(Phi(Y_*))<=e^(C J)
$
by the linear change and the bounds on $Y_*$.
The key is to use the logarithm of this norm.

Write $P'$ for the current precision as there.
We retain the error density $R_*$ and the
potential $Lambda$ of (22) to (24) there.
Those estimates apply with our $B_0$. Indeed the
regular branch area was checked on page nine.
Terminal representatives have derivative at most
$e^(C J)$, but their disks are of radius
$e^(-(P')^C)$ with large exponent. Even the full
multiplicity and disk count $e^(P'/5)$ is harmless.
The factors $e^(C J)$ in proving the auxiliary
potential bound (24) are absorbed by $e^(P'/4)$,
since $P'$ is at least a large polynomial in $M$.

#pagebreak()
= A logarithmic potential for the column line

Use a unitary chart with local parameter $t$ centered
at the point of differentiation. We have
$
    Phi(Y_*)=vec(1,t) l(t), quad
    log norm(Phi(Y_*))=frac(1,2) log(1+abs(t)^2)+log norm(l).
$
Here $l$ is a smooth row and need not be holomorphic.
At the chart center,
$
              Delta log norm(Phi(Y_*))
                        >= c_1-e^(-P') R_*                  quad (7)
$
for an absolute $c_1>0$ in the spherical metric.

Indeed the first term has constant positive
spherical Laplacian. In the second term the pure
holomorphic-map contribution from the complex
Hessian of $log norm(l)$ is nonnegative. The
remaining error in the chain rule is bounded by
$
 e^(C J) (norm(Delta l)+norm(overline(partial) l)
                              norm(grad l))
$
since $norm(l)>=e^(-C J)$ at the center. By (22)
there, $norm(Delta l)<=e^(-4P') R_*$ and
$norm(overline(partial) l)<=e^(-2P') sqrt(R_*)$.
Also $norm(grad l)<=e^(C J) sqrt(R_*)$. For
the last estimate differentiate the partition
and use Cauchy on the representative disks. Each
used radius $r_D$ contributes $1/r_D^2$ to $R_*$
and overlaps are bounded. The estimates are
unchanged by the fixed unitary choice of frame
and the chart constants. This proves (7).

Add $C e^(-P') Lambda$ to this log norm using
(24) there. The result has modulus at most $C J$
and Laplacian at least $c_1$. Subtract a fixed
large multiple of it from the negative log distance
in (6) and add a constant of size $C J$. This
is a nonnegative superharmonic majorant with the
required log pole. The maximum principle as on
page forty there gives (6).

#pagebreak()
= The number of sign choices

In (25) to (33) of the #wc use the following
bounds. The probability lower bound $p=1/poly(M)$
is unchanged. The smoothed squared ratios have
moduli at most $e^l$ with at most two below
$e^(-l)$ for
$
                            l=C L .
$
Use the inner piece bounds on page six and
the representative comparison (21) there in
the #wc. The lower bound $e^(-2a_1)$ for all
these moduli uses the original larger scale $M$.

Thus in the tilted Green estimates the ordinary
area of the sign penalty density $F_*$ is at most
$exp(C B_0)$ by (23) there. Its tilted Green
integral is at most $C N L^2 log(4/p)$ by (29)
there. This uses the cutoff at $e^(-l)$ and
does not use $a_1$ in the log variation.
By (6) the first level in the tilted Green
function can be taken at height at most
$(P')^C/p^2$. This suffices for the same buffer
disk of radius $exp(-poly(P'))$, by its page
forty. The final jump can still start at height
comparable with $exp(-C B_0)$.

Use $b'=max(2,ceil(N^(1/6)))$ as there. The
log ratio of heights is $O(B_0)$, giving
$O(b' B_0)$ jumps. Thus its (33) holds with
$
 E_1=C (b' B_0+1+N L^2 log(4/p)/b') log N
                      <= C N^(5/6) L^2 log M log N .
$
Here one can use $log N$ outside the parentheses.
Each sector list costs $N^C$ by the ray tests
in the common four complex coordinates, and
each final wrong bit uses only a label index.
Summing also over history lengths costs at most
an exponential in the jump bound.

#pagebreak()
= Reassembling the sign test

Now apply pages forty-four to forty-six of the
#wc with this $E_1$. The number of scales is
$O(log N)$. Each band costs at most $exp(C E_1)$
in size and packet support, including retained
signs. Over $O(log M)$ priority bands this gives
$exp(C E_1 log M)$, at most (2). These bounds
absorb $poly(M) R$ as well. Thus the final
extension on components near retained poles
has the same costs. In that step use (4) of
the #wc with full $J$ to bound the depths of
retained labels. In fact the lower bounds on
their charges give
$
                        d_i<=C (J+M^c R)
$
there, exactly as in that extension. All these
constructions are internal to the first piece
of (5) for the actual field.

With page six this gives the claimed test on
$f< -T_0$. In particular it is bounded and
plurisubharmonic and its positive set is covered
by at most $E$ packets. The depth bound on the
*starts* is still $100 J$. It is essential that
the number of sectors and jumps above used
the smaller geometric scale but the depth
cutoffs for the analytic charts could use $J$.

== The final mass estimate

We verify the remaining change needed in the
integration. In the notation of the #wc, with
its forms $beta$, $T$ and $S$, we require
$
 integral_(-4T_0<=f<=1)
           (S+dif f dif^c f) S<=e^(C L) T_0^C               quad (8)
$
in each packet, uniformly in the regularization
and in the choice of projective metric. Here
the form $T=dc f$ is unrelated to the number in
(5). A scalar $q_i/w_i^3$ alone need not have
size at most $e^(C L)$ near a tangency.

#pagebreak()
= Graphs of the individual angular terms

As on page fifteen of the #wr choose a projective
chart by dividing $Y$ by a largest coordinate.
Use the bounded representative $Y_0$ and roots
$v_j^2=G_j (Y_0)$ with $w_j=v_j/v_m$. By the
triple margin, at most $e^(C L)$ balls suffice,
each with at most two labels set aside. On a
fourfold enlargement all other forms stay
within a tenth of their central values of modulus
at least $e^(-C L)$. Take the fixed thresholds
in this argument as small as necessary for page
four, including the pair estimate.

For labels set aside keep $v_j$ and the variables
$
        U_j v_j^3=q_j C_j (Y_0), quad z_j v_j=e^(-P)
$
where $U_j$ is a three-vector. They are bounded
on the relevant set. Indeed $z_j$ and the full
sum of angular terms are bounded by the formula
for $f$, and the exterior terms by the form
bounds. For one label this bounds $U_j$ directly.
For two labels their columns at the center are
quantitatively independent, with least singular
value at least $e^(-C L)$, and the bound persists
in the ball after shrinking. This bounds both
terms. Thus even on the second piece of (5)
all additional graph coordinates cost only $e^(C L)$.

Use pages forty-seven and forty-eight of the
#wc on these graphs. They are smooth over the
nonzero forms on the quadric, of uniformly
bounded algebraic degree. In enlarged cutoffs
$f<=C L$ by evaluating the sum with the $U_j$.
There are at most $N^C$ exterior sign choices per
packet, including when $m$ is set aside, as on
page sixteen of the #wr. Coordinate projections
and hyperplane sections therefore bound all the
needed mixed masses by $e^(C L)$ before the
integrations by parts. The remaining derivative
transfers cost $e^(C L) T_0^2$ per factor. This
proves (8).

#pagebreak()
= The two-variable projection

Apply the integration by parts on page forty-nine
of the #wc using (8). The metric denominator there
may still cost $U+J$ for the parameter $U>=1$
of the chosen projective form. Since
$(U+J)<=U(1+J)$, all losses beyond $U$ are
absorbed by (2). We obtain on each packet
$
 integral_({f<=0, max_j d_j<=100 J})
            ((1-f) beta+T) S <=U E .                         quad (9)
$
Here we used the support bound of page thirteen,
$log T_0<=C B_0$ and positivity of the forms.

For the projection lemma use pages four and
eight of the #wp with $J_0$ as center parameter.
The tangent chart of radius $r=e^(-R')$, $R'>=C J_0$,
has squared distances within relative error
$1/(100N)$ of their central values. Since
$Q_j (x_0)>=e^(-J_0)$ and $s<=1$, the normalized
ratios $Q_j/Q_m$ have depths at most $100 J$
throughout. Thus (9) gives exactly the integral
needed there. For $P>=E R'$ the real or imaginary
coordinate projections in its lemma contain no
interval of length greater than
$
                         r exp(-P/(E R')) .
$

For $s>1$ use the inversion on pages eight and
nine there. It preserves (1), the site bounds,
the single radius gaps and the center tests up
to absolute constant factors in $L,H_0,J_0$.
After normalizing the new strengths the cost
remains (2), with enlarged constants, independently
of the new strength ratios. This finishes the
proof of the projection lemma for both ranges.

#pagebreak()
= Returning to the probe

With the new lemma, pages ten to fourteen of the
#wp apply with $A$ from page two here. Indeed
for $J'>=L$ the jet orders and log sizes before
selecting the sphere are at most $(N J')^C$.
This part needs only the strongest amplitude of
the normalized list. For the required choice
$H_0<=(N J')^C$ we have $A(H_0)<=C' A(J')$.
Thus after (9) the remaining orders and log
precisions are at most $exp(C A(J'))$. As there
one first uses the #rp to handle the poles and
exterior, and the case where the strongest fixed
amplitude is below $exp(-C J')$. This last step
also covers an entirely inactive list.

In detail take $N_*=ceil(exp(C_7 A(J')))$ with
$C_7$ sufficiently large and $J'>=log N_*$.
There is a list of at most $(N_* J')^C$ real
numbers outside whose $e^(-J')$ neighborhoods
the count at every $q'_0 in [-2,2]$ is at most
$N_*^C J'$. Allow changes in sites and other
strengths as on page two up to $exp(-N_*^C J')$.
This is the deterministic assertion on page
thirteen there. Its proof uses no ratio bound
once the angular jet is available.

Use $J'=C_8 (B+A(B))$. Since $A(B)$ is at most
an absolute polynomial in $N+B$,
$
            A(J')<=C(1+log^2 C_8) A(B).
$
Thus for sufficiently large $C_8$ we have both
$J'>=log N_*$ and
$
                  4 (N_* J')^C e^(H-J')<=e^(-u).
$
The latter bounds the probability of hitting the
doubled neighborhoods. This proves the simultaneous
bound since $N_*^C J'<=exp(C' A(B))$.

#pagebreak()
= The expectation

Write $B_1=L+H$, $Z=N+B_1$,
$p=C N^(5/6) L^2 log N$. The count is measurable
as on the last page of the #wp by testing for
any finite number of distinct real roots. The
tail just proved gives an expectation bound
$
   exp(p log^2 Z)+
     sum_(j>=0) e^(-j) exp(p log^2 (Z+j+1)).
$
We check the effect of summation because the
growth in $H$ differs from the estimate there.

For $j>=0$ use $Z+j+1<=Z(j+2)$ and the square
inequality. The tail is bounded by
$
      exp(2p log^2 Z)
          sum_(j>=0) e^(-j) exp(2p log^2 (j+2)) .
$
For $j<=(2+p)^4$ the last positive exponent is
at most $C p log^2 (2+p)$. For larger $j$ use
$log^2 (j+2)<=C sqrt(j)$, so the exponent is at
most $j/2$ after enlarging the absolute constant
in the splitting threshold. Summing gives a cost
at most $exp(C p log^2 (2+p))$. Since $p$ is at
most an absolute polynomial in $Z$, the claimed
expectation follows.

The count allows fixed sites with zero or
arbitrarily small strengths, and the changes may
alter which sites are active. In particular no
precision in the theorem is determined by the
smallest nonzero strength. The geometric cost
in (1) and the need for one sample remain.
